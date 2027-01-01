/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.CentralSubgroup
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.CuspForm
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Center
public import TauCeti.RepresentationTheory.Automorphic.CentralCharacter.Generalized
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.MultiplicativeType
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
import TauCeti.RepresentationTheory.Automorphic.CentralCharacter.Translation
import TauCeti.RingTheory.WeilRestriction.Basic
import TauCeti.Topology.Algebra.PointTopology.RealComponents
import TauCeti.Topology.Connected.Pi

/-!
# Central translates of automorphic forms

Let `G` be a connected reductive group over a number field `K`, with centre `Z`. The group `Z(𝔸_K)`
acts on the automorphic forms on `G(K)\G(𝔸_K)` by right translation. This file shows that the
translates of an automorphic form under `Z(𝔸_K)` span a finite-dimensional space, and so that every
automorphic form is a finite sum of automorphic forms with generalized central characters. The
characters that occur are continuous and trivial on `Z(K)`. The same holds for cusp forms.

One cannot do without generalized characters. Already for `GL₁` the automorphic form `log |x|` is
not a sum of functions on which the ideles act through characters
(`TauCeti.hasGeneralizedCentralCharacter_one_of_map_mul_eq_add`).

For the proof, only the invariance under `G(K)` and the finiteness under the centre of the
enveloping algebra are needed, and the finiteness theorem of Harish-Chandra is not used. By
`TauCeti.adelicSmoothFunctions.isGFinite_rightTranslate_prodMap_of_isCenterFinite` it is enough that

* the group `Z(K_∞)` has finitely many connected components, which holds for the points of every
  affine group of finite type;
* for every open subgroup `U` of `Z(𝔸_{K,f})` the subgroup `Z(K) U` has finite index. Since `G` is
  reductive, `Z` is of multiplicative type, and this is the finiteness of its class number
  (`TauCeti.AdelicPoints.finiteIndex_range_finiteDiagonal_sup`). The centre need not be connected,
  so the statement for tori would not suffice.

The functions are written on `∏_{w | ∞} G(K_w) × G(𝔸_{K,f})`, as in
`AutomorphicData.automorphicForms`, and their generalized central characters are those of the
corresponding functions on `G(𝔸_K)`.

## Main definitions

* `TauCeti.AdelicPoints.centerPointsRightTranslate`: the action of `Z(𝔸_K)` by right translation on
  the smooth functions of finite level.

## Main results

* `TauCeti.AdelicPoints.isGFinite_centerPointsRightTranslate`: if `Z` is of multiplicative type, a
  left `G(K)`-invariant function that is finite under the centre of the enveloping algebra is finite
  under `Z(𝔸_K)`.
* `TauCeti.AdelicPoints.exists_finsupp_mem_hasGeneralizedCentralCharacter`: the decomposition of the
  functions in a space stable under `Z(𝔸_K)`.
* `AutomorphicData.isGFinite_centerPointsRightTranslate_of_mem_automorphicForms`
  and `AutomorphicData.exists_finsupp_mem_automorphicForms_hasGeneralizedCentralCharacter`: the two
  statements for automorphic forms on a reductive group.
* `AutomorphicData.exists_finsupp_mem_cuspForms_hasGeneralizedCentralCharacter`: the decomposition
  of cusp forms.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.CommHopfAlgCat TauCeti.PointTopology
open scoped ContDiff Manifold TensorProduct NumberField.InfinitePlace.Completion Pointwise
open TauCeti.UniversalEnvelopingAlgebra (IsCenterFinite)

universe u

namespace TauCeti.AdelicPoints

/-- For a totally real field `F` contained in `K`, restriction of scalars from `K` to `F` identifies
the points over the completions at the infinite places of `K` with real points, so they have
finitely many connected components. -/
private theorem finite_connectedComponents_of_isTotallyReal (F K H : Type*) [Field F]
    [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Algebra F K] [CommRing H]
    [HopfAlgebra K H] [Algebra.FiniteType K H] :
    Finite (ConnectedComponents (∀ w, InfiniteLocalPoints K H w)) := by
  let R := Algebra.WeilRestriction F K H
  have : FiniteDimensional F K := .of_restrictScalars_finite ℚ F K
  have : Algebra.FiniteType F R := Algebra.WeilRestriction.instFiniteType
  have (w : InfinitePlace F) : Finite (ConnectedComponents (InfiniteLocalPoints F R w)) := by
    have hw := IsTotallyReal.isReal w
    let _ : Algebra F ℝ := (InfinitePlace.embedding_of_isReal hw).toAlgebra
    let e := (InfinitePlace.Completion.realContinuousAlgEquiv hw rfl).mapValueContinuousMulEquiv
      (H₁ := R)
    exact e.continuous.finite_connectedComponents_of_surjective e.surjective
  have : Finite (ConnectedComponents (∀ w, InfiniteLocalPoints F R w)) :=
    .of_equiv _ ConnectedComponents.piEquiv.symm
  let e := ((infinitePointsContinuousMulEquiv F R).symm.trans
    (Algebra.WeilRestriction.infinitePointsContinuousMulEquiv F K H)).trans
      (infinitePointsContinuousMulEquiv K H)
  exact e.continuous.finite_connectedComponents_of_surjective e.surjective

variable {K : Type u} [Field K] [NumberField K] {G : FiniteTypeCommHopfAlgCat.{u, u} K}

local notation "φ" => infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G

omit [NumberField K] in
/-- The image of a point of the centre of `G` is central in the group of points of `G`, for every
algebra of coefficients. -/
private theorem mapDomain_mkQuotient_center_mem_center {A : Type*} [CommRing A] [Algebra K A]
    (x : WithConv (CommHopfAlgCat.quotient G.obj (centerDefiningIdeal G.obj) →ₐ[K] A)) :
    BialgHom.mapDomain (CommHopfAlgCat.mkQuotient G.obj (centerDefiningIdeal G.obj)).hom x ∈
      Subgroup.center (WithConv (G →ₐ[K] A)) := by
  refine HopfAlgebra.center_le_center <| HopfAlgebra.mem_center.mpr <|
    isCentralPoint_of_mem_quotientPointsSubgroup G.obj _ (isCentral_centerDefiningIdeal G.obj)
      (CommAlgCat.of K A) ?_
  rw [← SetLike.mem_coe, ← CommHopfAlgCat.range_mapDomain_mkQuotient]
  exact ⟨x, rfl⟩

/-! ### Right translation by the centre -/

section

variable [Algebra.Smooth K G]

variable (G) in
/-- **Right translation by `Z(𝔸_K)`** on the smooth functions of finite level on
`∏_w G(K_w) × G(𝔸_{K,f})`. -/
def centerPointsRightTranslate :
    Representation ℂ (centerPoints (𝓞 K) K G.obj) (smoothFunctions K G) :=
  (adelicSmoothFunctions.rightTranslate (infinitePointsModel K G) (∀ w, InfiniteLocalPoints K G w)
    (FiniteAdelicPoints (𝓞 K) K G)).comp ((φ : _ →* _).comp (centerPoints (𝓞 K) K G.obj).subtype)

/-- Translation by `z` is right translation by the two components of `z`. -/
theorem centerPointsRightTranslate_apply (z : centerPoints (𝓞 K) K G.obj)
    (f : smoothFunctions K G) :
    centerPointsRightTranslate G z f = adelicSmoothFunctions.rightTranslate
      (infinitePointsModel K G) (∀ w, InfiniteLocalPoints K G w)
        (FiniteAdelicPoints (𝓞 K) K G) (φ z) f :=
  (rfl)

/-- On `G(𝔸_K)`, the translate of `f` by `z` is the function `x ↦ f (x z)`. -/
@[simp]
theorem centerPointsRightTranslate_apply_apply (z : centerPoints (𝓞 K) K G.obj)
    (f : smoothFunctions K G) (x : AdelicPoints (𝓞 K) K G) :
    (centerPointsRightTranslate G z f).val (φ x) = f.val (φ (x * z)) := by
  rw [centerPointsRightTranslate_apply, adelicSmoothFunctions.rightTranslate_apply, map_mul,
    Prod.mul_def]

/-- **Finiteness under central translations.** Suppose that the centre `Z` of `G` is of
multiplicative type, as it is for reductive `G`. If a smooth function of finite level on
`G(K)\G(𝔸_K)` is finite under the centre of the enveloping algebra, then its right translates by
`Z(𝔸_K)` span a finite-dimensional space. -/
theorem isGFinite_centerPointsRightTranslate
    (hZ : multiplicativeTypeCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient G (centerDefiningIdeal G.obj)))
    {f : smoothFunctions K G}
    (hf : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K G)
      (∀ w, InfiniteLocalPoints K G w)) f)
    (hfΓ : f ∈ adelicSmoothFunctions.leftInvariant (infinitePointsModel K G)
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G)) :
    (centerPointsRightTranslate G).IsGFinite f := by
  let Q := FiniteTypeCommHopfAlgCat.quotient G (centerDefiningIdeal G.obj)
  let π : G →ₐc[K] Q := (CommHopfAlgCat.mkQuotient G.obj (centerDefiningIdeal G.obj)).hom
  let z₁ : (∀ w, InfiniteLocalPoints K Q w) →* ∀ w, InfiniteLocalPoints K G w :=
    MonoidHom.piMap fun w ↦ BialgHom.mapDomain π
  let z₂ : FiniteAdelicPoints (𝓞 K) K Q →* FiniteAdelicPoints (𝓞 K) K G := BialgHom.mapDomain π
  let φQ := infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K Q
  have hφ (x : AdelicPoints (𝓞 K) K Q) : z₁.prodMap z₂ (φQ x) = φ (BialgHom.mapDomain π x) := by
    refine Prod.ext (funext fun w ↦ WithConv.ext (AlgHom.ext fun h ↦ ?_))
      (WithConv.ext (AlgHom.ext fun h ↦ ?_)) <;>
    simp [z₁, z₂, φQ]
  have := finite_connectedComponents_of_isTotallyReal ℚ K Q
  have h := adelicSmoothFunctions.isGFinite_rightTranslate_prodMap_of_isCenterFinite
    (z₁ := z₁) (z₂ := z₂)
    (continuous_pi fun w ↦ (BialgHom.continuous_mapDomain π).comp (continuous_apply w))
    (BialgHom.continuous_mapDomain π)
    (fun a ↦ Subgroup.mem_center_iff.2 fun b ↦ funext fun w ↦
      Subgroup.mem_center_iff.1 (mapDomain_mkQuotient_center_mem_center (a w)) (b w))
    (fun b ↦ mapDomain_mkQuotient_center_mem_center b) (fun U hU ↦ ?_) hf hfΓ
  · let e := quotientPointsSubgroupContinuousMulEquiv (AdeleRing (𝓞 K) K) G.obj
      (centerDefiningIdeal G.obj)
    have he : centerPointsRightTranslate G = ((adelicSmoothFunctions.rightTranslate
        (infinitePointsModel K G) (∀ w, InfiniteLocalPoints K G w)
        (FiniteAdelicPoints (𝓞 K) K G)).comp (z₁.prodMap z₂)).comp
          ((φQ : _ →* _).comp e.symm.toMulEquiv.toMonoidHom) := by
      refine MonoidHom.ext fun z ↦ ?_
      obtain ⟨x, rfl⟩ := e.surjective z
      have hx : ((e x : centerPoints (𝓞 K) K G.obj) : AdelicPoints (𝓞 K) K G) =
          BialgHom.mapDomain π x := coe_quotientPointsSubgroupContinuousMulEquiv_apply _ _ _ x
      refine LinearMap.ext fun f ↦ ?_
      rw [centerPointsRightTranslate_apply, hx, ← hφ]
      simp
    rw [he]
    exact h.comp _
  · have := finiteIndex_range_finiteDiagonal_sup (𝓞 K) hZ hU
    refine Subgroup.finiteIndex_of_le (H := (finiteDiagonal (𝓞 K) K Q).range ⊔ U)
      (sup_le_sup_right ?_ U)
    rintro _ ⟨g, rfl⟩
    refine ⟨φQ (diagonal (𝓞 K) K Q g), ?_, by simp [φQ]⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, hφ, mapDomain_diagonal]
    exact infinitePlacesFiniteContinuousMulEquiv_diagonal_mem _

/-- **Decomposition by generalized central characters.** Suppose that the centre `Z` of `G` is of
multiplicative type, as it is for reductive `G`. Let `p` be a space of smooth functions of finite
level on `G(K)\G(𝔸_K)` that is stable under right translation by `Z(𝔸_K)` and whose elements are
finite under the centre of the enveloping algebra. Then every element of `p` is a finite sum of
elements of `p` with generalized central characters, and the characters that occur are continuous
and trivial on `Z(K)`. -/
theorem exists_finsupp_mem_hasGeneralizedCentralCharacter
    (hZ : multiplicativeTypeCommHopfAlgProperty K
      (FiniteTypeCommHopfAlgCat.quotient G (centerDefiningIdeal G.obj)))
    {p : Submodule ℂ (smoothFunctions K G)}
    (hp : ∀ z, ∀ f ∈ p, centerPointsRightTranslate G z f ∈ p)
    (hpc : ∀ f ∈ p, IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel K G)
      (∀ w, InfiniteLocalPoints K G w)) f)
    (hpΓ : p ≤ adelicSmoothFunctions.leftInvariant (infinitePointsModel K G)
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G))
    {f : smoothFunctions K G} (hf : f ∈ p) :
    ∃ F : (centerPoints (𝓞 K) K G.obj →* ℂˣ) →₀ smoothFunctions K G,
      (∀ χ, F χ ∈ p ∧ HasGeneralizedCentralCharacter (centerPoints (𝓞 K) K G.obj) χ
        fun x ↦ (F χ).val (φ x)) ∧
      (∀ χ ∈ F.support, Continuous χ ∧
        ∀ z : centerPoints (𝓞 K) K G.obj, (z : AdelicPoints (𝓞 K) K G) ∈
          (diagonal (𝓞 K) K G).range → χ z = 1) ∧
      F.sum (fun _ f ↦ f) = f := by
  let Z := centerPoints (𝓞 K) K G.obj
  have : IsMulCommutative Z := isMulCommutative_anti (centerPoints_le_center _ _ _)
  let L : smoothFunctions K G →ₗ[ℂ] (AdelicPoints (𝓞 K) K G → ℂ) :=
    (LinearMap.funLeft ℂ ℂ φ).comp (smoothFunctions K G).val.toLinearMap
  -- `L` restricts `f` along `φ`, by definition of `LinearMap.funLeft`.
  have hL (f : smoothFunctions K G) (x) : L f x = f.val (φ x) := rfl
  have hLinj : Function.Injective L := fun f g h ↦ Subtype.ext <| funext fun y ↦ by
    obtain ⟨x, rfl⟩ := (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G).surjective y
    exact congrFun h x
  have hLz (z : Z) (f) : Representation.rightRegular ℂ _ ℂ (z : AdelicPoints (𝓞 K) K G) (L f) =
      L (centerPointsRightTranslate G z f) := funext fun x ↦ by
    rw [Representation.rightRegular_apply, hL, hL, centerPointsRightTranslate_apply_apply]
  have hfin {f} (hf : f ∈ p) : Representation.IsGFinite
      ((Representation.rightRegular ℂ (AdelicPoints (𝓞 K) K G) ℂ).comp Z.subtype) (L f) :=
    (isGFinite_centerPointsRightTranslate hZ (hpc _ hf) (hpΓ hf)).map
      ⟨L, fun z ↦ LinearMap.ext fun f ↦ (hLz z f).symm⟩
  have h := iSup_inf_generalizedCentralCharacterSubmodule_eq (Z := Z) (p := p.map L)
    (by rintro z _ ⟨f, hf, rfl⟩; exact ⟨_, hp z f hf, (hLz z f).symm⟩)
    (by rintro _ ⟨f, hf, rfl⟩; exact hfin hf)
  obtain ⟨F', hF', hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ (L f)).1
    (h.ge (Submodule.mem_map_of_mem hf))
  choose g hgp hg using fun χ ↦ (hF' χ).1
  have hg0 (χ) (h : g χ ≠ 0) : χ ∈ F'.support := Finsupp.mem_support_iff.2 fun h0 ↦
    h (hLinj (by rw [hg, h0, map_zero]))
  refine ⟨Finsupp.onFinset F'.support g hg0, fun χ ↦ ⟨hgp χ, ?_⟩, fun χ hχ ↦ ?_, hLinj ?_⟩
  · have := mem_generalizedCentralCharacterSubmodule.1 (hF' χ).2
    rwa [← hg] at this
  · have hχ0 : L (g χ) ≠ 0 := fun h ↦
      Finsupp.mem_support_iff.1 hχ (hLinj (h.trans (map_zero L).symm))
    have hgen := mem_generalizedCentralCharacterSubmodule.1 (hF' χ).2
    rw [← hg] at hgen
    refine ⟨hgen.continuous hχ0 (hfin (hgp χ)) ?_, fun z hz ↦ ?_⟩
    · exact (adelicSmoothFunctions.continuous (g χ)).comp
        (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G).continuous
    · refine hgen.eq_one_of_leftInvariant (centerPoints_le_center _ _ _) ?_ hχ0 hz
      rintro _ ⟨γ, rfl⟩ x
      exact (forall_mem_rationalSubgroupOfInfinitePlacesFinite_mul_eq_iff _).1
        (adelicSmoothFunctions.mem_leftInvariant_iff.1 (hpΓ (hgp χ))) γ x
  · rw [← hsum, Finsupp.onFinset_sum _ fun _ ↦ rfl, map_sum]
    exact Finset.sum_congr rfl fun χ _ ↦ hg χ

/-! ### Automorphic forms and cusp forms on a reductive group -/

namespace AutomorphicData

variable (d : AutomorphicData K G) {f : smoothFunctions K G}

omit [Algebra.Smooth K G] in
/-- Conjugation by the archimedean component of an element of `Z(𝔸_K)` does not change the maximal
compact subgroups. -/
private theorem conj_centerPoints_smul_compactSubgroup (z : centerPoints (𝓞 K) K G.obj)
    (w : InfinitePlace K) :
    d.compactSubgroup w = MulAut.conj ((φ z).1 w) • d.compactSubgroup w := by
  classical
  have h : MulAut.conj ((φ z).1 w) = 1 := MulEquiv.ext fun b ↦ by
    -- The element `b` of `G(K_w)` is the component at `w` of a point `x` of `G(𝔸_K)`.
    obtain ⟨x, hx⟩ := (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G).surjective
      (Pi.mulSingle w b, 1)
    have := congrArg (fun y ↦ (φ y).1 w)
      (Subgroup.mem_center_iff.1 (centerPoints_le_center _ _ _ z.property) x)
    simp only [map_mul, hx, Prod.fst_mul, Pi.mul_apply, Pi.mulSingle_eq_same] at this
    rw [MulAut.conj_apply, ← this, mul_inv_cancel_right, MulAut.one_apply]
  rw [h, one_smul]

/-- Right translation by `Z(𝔸_K)` preserves the space of automorphic forms. -/
theorem centerPointsRightTranslate_mem_automorphicForms (z : centerPoints (𝓞 K) K G.obj)
    (hf : f ∈ d.automorphicForms) : centerPointsRightTranslate G z f ∈ d.automorphicForms :=
  (map_rightTranslate_automorphicForms (φ z) (d.conj_centerPoints_smul_compactSubgroup z)).le
    (Submodule.mem_map_of_mem hf)

/-- Right translation by `Z(𝔸_K)` preserves the space of cusp forms. -/
theorem centerPointsRightTranslate_mem_cuspForms (z : centerPoints (𝓞 K) K G.obj)
    (hf : f ∈ d.cuspForms) : centerPointsRightTranslate G z f ∈ d.cuspForms :=
  (map_rightTranslate_cuspForms (φ z) (d.conj_centerPoints_smul_compactSubgroup z)).le
    (Submodule.mem_map_of_mem hf)

variable {d}

/-- **Finiteness of the central translates of an automorphic form.** For a reductive group `G` with
centre `Z`, the right translates of an automorphic form by `Z(𝔸_K)` span a finite-dimensional
space. -/
theorem isGFinite_centerPointsRightTranslate_of_mem_automorphicForms
    (hG : reductiveCommHopfAlgProperty K G) (hf : f ∈ d.automorphicForms) :
    (centerPointsRightTranslate G).IsGFinite f :=
  have h := mem_automorphicForms.1 hf
  isGFinite_centerPointsRightTranslate hG.multiplicativeType_center h.centerFinite h.left

/-- **Decomposition of automorphic forms by generalized central characters.** On a reductive group
with centre `Z`, every automorphic form is a finite sum of automorphic forms with generalized
central characters. The characters of `Z(𝔸_K)` that occur are continuous and trivial on `Z(K)`. -/
theorem exists_finsupp_mem_automorphicForms_hasGeneralizedCentralCharacter
    (hG : reductiveCommHopfAlgProperty K G) (hf : f ∈ d.automorphicForms) :
    ∃ F : (centerPoints (𝓞 K) K G.obj →* ℂˣ) →₀ smoothFunctions K G,
      (∀ χ, F χ ∈ d.automorphicForms ∧
        HasGeneralizedCentralCharacter (centerPoints (𝓞 K) K G.obj) χ
          fun x ↦ (F χ).val (φ x)) ∧
      (∀ χ ∈ F.support, Continuous χ ∧
        ∀ z : centerPoints (𝓞 K) K G.obj, (z : AdelicPoints (𝓞 K) K G) ∈
          (diagonal (𝓞 K) K G).range → χ z = 1) ∧
      F.sum (fun _ f ↦ f) = f :=
  exists_finsupp_mem_hasGeneralizedCentralCharacter hG.multiplicativeType_center
    (fun z _ ↦ d.centerPointsRightTranslate_mem_automorphicForms z)
    (fun _ h ↦ (mem_automorphicForms.1 h).centerFinite)
    (fun _ h ↦ (mem_automorphicForms.1 h).left) hf

/-- **Decomposition of cusp forms by generalized central characters.** On a reductive group with
centre `Z`, every cusp form is a finite sum of cusp forms with generalized central characters. The
characters of `Z(𝔸_K)` that occur are continuous and trivial on `Z(K)`. -/
theorem exists_finsupp_mem_cuspForms_hasGeneralizedCentralCharacter
    (hG : reductiveCommHopfAlgProperty K G) (hf : f ∈ d.cuspForms) :
    ∃ F : (centerPoints (𝓞 K) K G.obj →* ℂˣ) →₀ smoothFunctions K G,
      (∀ χ, F χ ∈ d.cuspForms ∧
        HasGeneralizedCentralCharacter (centerPoints (𝓞 K) K G.obj) χ
          fun x ↦ (F χ).val (φ x)) ∧
      (∀ χ ∈ F.support, Continuous χ ∧
        ∀ z : centerPoints (𝓞 K) K G.obj, (z : AdelicPoints (𝓞 K) K G) ∈
          (diagonal (𝓞 K) K G).range → χ z = 1) ∧
      F.sum (fun _ f ↦ f) = f := by
  have h {f} (hf : f ∈ d.cuspForms) :=
    (mem_cuspForms_iff_forall_isParabolic_constantTerm_eq_zero.1 hf).1
  exact exists_finsupp_mem_hasGeneralizedCentralCharacter hG.multiplicativeType_center
    (fun z _ ↦ d.centerPointsRightTranslate_mem_cuspForms z)
    (fun _ hf ↦ (h hf).centerFinite) (fun _ hf ↦ (h hf).left) hf

end AutomorphicData

end

end TauCeti.AdelicPoints
