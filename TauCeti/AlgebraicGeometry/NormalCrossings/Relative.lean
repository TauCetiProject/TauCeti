/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.NormalCrossings.Strict
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

/-!
# Relative strict normal crossings divisors

Let `f : X ⟶ S` be a smooth morphism of schemes. A finite family of ideal sheaves `C = (D_i)` on
`X` is *relatively transverse over `S`* (`AlgebraicGeometry.Scheme.SNCData.IsRelativeTransverse`)
if for every nonempty finite subset `J` of components, the partial intersection
`D_J = ⨆_{j ∈ J} D_j` is smooth over `S`, and near every point of `D_J` the morphisms `f` and
`D_J ⟶ S` are smooth of relative dimensions `n` and `m` with `n = m + #J` (so `D_J` is empty
where `#J` exceeds the local relative dimension). An ideal sheaf `D` is a *relative strict normal
crossings divisor* (`AlgebraicGeometry.Scheme.IdealSheafData.IsRelativeStrictNormalCrossings`) if
`f` is smooth and `D` is the divisor `∏ D_i` of a global finite relatively transverse family
`C : X.SNCData`. Matching `IsStrictNormalCrossings`, this requires a single global finite
decomposition into components (bounding local branch counts by `Fintype.card C.ι`); on
non-quasi-compact schemes it is strictly stronger than being locally strict normal crossings, and
local chart equivalences apply to a given finite family `C : X.SNCData`.

Relative transversality is stable under smooth morphisms `Y ⟶ X` (replacing `f` by `Y ⟶ S`),
under arbitrary base change `S' ⟶ S` without flatness hypotheses, and under étale surjections on
the source. Coordinate hyperplanes on `𝔸(Fin n; S)` form a model relatively strict normal crossings
divisor over any base scheme `S`.

Over a regular scheme `S`, relative strict normal crossings implies the absolute notion
`AlgebraicGeometry.Scheme.IdealSheafData.IsStrictNormalCrossings`. Over a perfect field `k`, the
two notions coincide on regular schemes locally of finite type over `k`.

## Main declarations

* `AlgebraicGeometry.AffineSpace.coordHyperplane`,
  `AlgebraicGeometry.AffineSpace.coordHyperplaneSNCData`: coordinate hyperplanes on affine space
  over a scheme `S`, with `coordStratumIso` identifying their partial intersections with smaller
  affine spaces over `S`.
* `AlgebraicGeometry.AffineSpace.isRelativeStrictNormalCrossings_prod_coordHyperplane`: products of
  distinct coordinate hyperplanes are relatively strict normal crossings over `S`.
* `AlgebraicGeometry.Scheme.SNCData.IsRelativeTransverse` and
  `AlgebraicGeometry.Scheme.IdealSheafData.IsRelativeStrictNormalCrossings`: relative
  transversality and relative strict normal crossings divisors over a base scheme.
* `AlgebraicGeometry.Scheme.SNCData.IsRelativeTransverse.comap`, `.baseChange`, and
  `.of_etale_surjective`: stability and étale descent of relative transversality.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsRelativeStrictNormalCrossings.isStrictNormalCrossings`
  and `isRelativeStrictNormalCrossings_iff_isStrictNormalCrossings_of_perfectField`.

## References

* [Stacks Project, Definition 41.21.1 (0BI9)](https://stacks.math.columbia.edu/tag/0BI9).
* [Stacks Project, Lemmas 10.163.10 (07NF) and 10.106.3 (00NQ)](
  https://stacks.math.columbia.edu/tag/07NF).
* H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20 (1992), §2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite Order Topology TopologicalSpace

universe u

/-! ### Coordinate hyperplanes on affine space -/

namespace AlgebraicGeometry.AffineSpace

section CoordHyperplane

variable (S : Scheme.{u})

/-- The coordinate hyperplane `V(x_i)` on affine space `𝔸(σ; S)` over `S`. -/
noncomputable def coordHyperplane {σ : Type u} (i : σ) : (𝔸(σ; S)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {AffineSpace.coord S i})

theorem coordHyperplane_def {σ : Type u} (i : σ) :
    coordHyperplane S i = Scheme.IdealSheafData.ofIdealTop (Ideal.span {AffineSpace.coord S i}) :=
  (rfl)

/-- Pulling back a coordinate hyperplane along base change `𝔸(σ; S) ⟶ 𝔸(σ; T)` gives the
corresponding coordinate hyperplane over `S`. -/
@[simp]
theorem comap_coordHyperplane {T : Scheme.{u}} (f : S ⟶ T) {σ : Type u} (i : σ) :
    (coordHyperplane T i).comap (AffineSpace.map σ f) = coordHyperplane S i := by
  rw [coordHyperplane_def, coordHyperplane_def, Scheme.IdealSheafData.comap_ofIdealTop,
    Ideal.map_span, Set.image_singleton, AffineSpace.map_appTop_coord]

/-- The strict normal crossings datum on `𝔸(ULift (Fin n); S)` formed by the first `r` coordinate
hyperplanes, for `r ≤ n`. -/
-- Expose the body so the index type `ULift (Fin r)` and components are accessible.
@[expose] noncomputable def coordHyperplaneSNCData (n r : ℕ) (hr : r ≤ n) :
    (𝔸(ULift.{u} (Fin n); S)).SNCData where
  ι := ULift.{u} (Fin r)
  comp i := coordHyperplane S ⟨Fin.castLE hr i.down⟩

@[simp]
theorem coordHyperplaneSNCData_comp (n r : ℕ) (hr : r ≤ n) (i : ULift.{u} (Fin r)) :
    (coordHyperplaneSNCData S n r hr).comp i = coordHyperplane S ⟨Fin.castLE hr i.down⟩ :=
  rfl

section Stratum

variable {σ : Type u} [DecidableEq σ] (J : Finset σ)

omit [DecidableEq σ] in
private theorem ker_killCompl_notMem :
    RingHom.ker ((MvPolynomial.killCompl (R := ULift.{u} ℤ)
        (Subtype.val_injective (p := (· ∉ J)))).toRingHom) =
      Ideal.span (MvPolynomial.X '' (J : Set σ)) := by
  classical
  rw [MvPolynomial.span_X_image_eq_ker_aeval_ite_mem (J : Set σ),
    ← RingHom.ker_comp_of_injective _
      (MvPolynomial.rename_injective _ Subtype.val_injective)]
  congr 1
  refine MvPolynomial.ringHom_ext (fun c ↦ by simp [MvPolynomial.killCompl]) fun x ↦ ?_
  by_cases hx : x ∈ J
  · simp [MvPolynomial.killCompl, hx]
  · have h₁ : x ∈ Set.range (Subtype.val : {i : σ // i ∉ J} → σ) := ⟨⟨x, hx⟩, rfl⟩
    have h₃ : (Equiv.ofInjective (Subtype.val : {i : σ // i ∉ J} → σ)
        Subtype.val_injective).symm ⟨x, h₁⟩ = ⟨x, hx⟩ := (Equiv.symm_apply_eq _).mpr rfl
    simp [MvPolynomial.killCompl, hx, h₃]

/-- The inclusion of the coordinate subspace `𝔸({i // i ∉ J}; S) ⟶ 𝔸(σ; S)` setting the
coordinates in `J` to zero. -/
private noncomputable def coordStratumι : 𝔸({i : σ // i ∉ J}; S) ⟶ 𝔸(σ; S) :=
  AffineSpace.homOfVector (𝔸({i : σ // i ∉ J}; S) ↘ S)
    (fun i ↦ if hi : i ∈ J then 0 else AffineSpace.coord S ⟨i, hi⟩)

private theorem coordStratumι_over :
    coordStratumι S J ≫ 𝔸(σ; S) ↘ S = 𝔸({i : σ // i ∉ J}; S) ↘ S :=
  AffineSpace.homOfVector_over _ _

private theorem isPullback_coordStratumι :
    IsPullback (coordStratumι S J) (AffineSpace.toSpecMvPoly _ S)
      (AffineSpace.toSpecMvPoly _ S)
      (Spec.map (CommRingCat.ofHom
        (MvPolynomial.killCompl (R := ULift.{u} ℤ)
          (Subtype.val_injective (p := (· ∉ J)))).toRingHom)) := by
  let φ : MvPolynomial σ (ULift.{u} ℤ) →+* MvPolynomial {i : σ // i ∉ J} (ULift.{u} ℤ) :=
    (MvPolynomial.killCompl (Subtype.val_injective (p := (· ∉ J)))).toRingHom
  have hcomm : AffineSpace.toSpecMvPoly {i : σ // i ∉ J} S ≫ Spec.map (CommRingCat.ofHom φ) =
      coordStratumι S J ≫ AffineSpace.toSpecMvPoly σ S := by
    apply (AffineSpace.toSpecMvPolyIntEquiv σ).injective
    ext i
    rw [AffineSpace.toSpecMvPolyIntEquiv_comp, AffineSpace.toSpecMvPolyIntEquiv_comp,
      AffineSpace.toSpecMvPolyIntEquiv_apply, AffineSpace.toSpecMvPolyIntEquiv_apply]
    change (AffineSpace.toSpecMvPoly {i : σ // i ∉ J} S).appTop
        ((Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso _).inv (.X i))) =
      (coordStratumι S J).appTop (AffineSpace.coord S i)
    rw [coordStratumι, AffineSpace.homOfVector_appTop_coord]
    have hnat : (Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso _).inv (.X i)) =
        (Scheme.ΓSpecIso _).inv (φ (.X i)) := by
      rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
      rfl
    rw [hnat]
    dsimp [φ, MvPolynomial.killCompl]
    rw [MvPolynomial.aeval_X]
    split_ifs with hran hi hi
    · obtain ⟨⟨j, hj⟩, hj'⟩ := hran
      have : i = j := hj'.symm
      subst this
      simp [hi] at hj
    · have : (Equiv.ofInjective Subtype.val Subtype.val_injective).symm ⟨i, hran⟩ = ⟨i, hi⟩ :=
        (Equiv.symm_apply_eq _).mpr rfl
      rw [this]
      rfl
    · simp only [map_zero]
    · exact False.elim (hran ⟨⟨i, hi⟩, rfl⟩)
  have hs : IsPullback (coordStratumι S J ≫ 𝔸(σ; S) ↘ S) (AffineSpace.toSpecMvPoly _ S)
      (terminal.from S) (Spec.map (CommRingCat.ofHom φ) ≫ terminal.from _) := by
    rw [coordStratumι_over, terminal.comp_from]
    exact IsPullback.of_hasPullback (terminal.from S) _
  exact IsPullback.of_right hs hcomm.symm (IsPullback.of_hasPullback (terminal.from S) _)

private theorem isClosedImmersion_coordStratumι : IsClosedImmersion (coordStratumι S J) :=
  let φ : MvPolynomial σ (ULift.{u} ℤ) →+* MvPolynomial {i : σ // i ∉ J} (ULift.{u} ℤ) :=
    (MvPolynomial.killCompl (Subtype.val_injective (p := (· ∉ J)))).toRingHom
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ)) :=
    IsClosedImmersion.spec_of_surjective _
      (Function.RightInverse.surjective (MvPolynomial.killCompl_rename_app _))
  MorphismProperty.of_isPullback (isPullback_coordStratumι S J).flip inferInstance

private theorem ofIdealTop_span_coord_eq_iSup {σ : Type u} (J : Finset σ) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span ((AffineSpace.coord S) '' (J : Set σ))) =
      ⨆ i ∈ J, coordHyperplane S i := by
  refine le_antisymm (Scheme.IdealSheafData.le_def.mpr fun U ↦ ?_) (iSup₂_le fun i hi U ↦ ?_)
  · rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hle : coordHyperplane S i ≤ ⨆ j ∈ J, coordHyperplane S j :=
      le_iSup_of_le i (le_iSup_of_le hi le_rfl)
    have hU := hle U
    rw [coordHyperplane_def, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span,
      Set.image_singleton, Ideal.span_singleton_le_iff_mem] at hU
    exact hU
  · rw [coordHyperplane_def, Scheme.IdealSheafData.ofIdealTop_ideal,
      Scheme.IdealSheafData.ofIdealTop_ideal]
    exact Ideal.map_mono ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨i, hi, rfl⟩))

private theorem ker_coordStratumι :
    (coordStratumι S J).ker = ⨆ i ∈ J, coordHyperplane S i := by
  let φ : MvPolynomial σ (ULift.{u} ℤ) →+* MvPolynomial {i : σ // i ∉ J} (ULift.{u} ℤ) :=
    (MvPolynomial.killCompl (Subtype.val_injective (p := (· ∉ J)))).toRingHom
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ)) :=
    IsClosedImmersion.spec_of_surjective _
      (Function.RightInverse.surjective (MvPolynomial.killCompl_rename_app _))
  have hker : (coordStratumι S J).ker =
      (Spec.map (CommRingCat.ofHom φ)).ker.comap (AffineSpace.toSpecMvPoly σ S) := by
    have := Scheme.IdealSheafData.ker_fst_of_isClosedImmersion
      (Spec.map (CommRingCat.ofHom φ)) (AffineSpace.toSpecMvPoly σ S)
    rw [← (isPullback_coordStratumι S J).isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
    exact this
  rw [hker, Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, ker_killCompl_notMem,
    Scheme.IdealSheafData.comap_ofIdealTop, Ideal.map_map, Ideal.map_span, Set.image_image]
  have himg : (fun x ↦ ((AffineSpace.toSpecMvPoly σ S).appTop.hom.comp
      (Scheme.ΓSpecIso (.of (MvPolynomial σ (ULift ℤ)))).inv.hom) (MvPolynomial.X x)) ''
      (J : Set σ) = (AffineSpace.coord S) '' (J : Set σ) := by
    ext x
    simp only [Set.mem_image, RingHom.comp_apply]
    constructor <;> rintro ⟨i, hi, rfl⟩ <;> exact ⟨i, hi, rfl⟩
  rw [himg, ofIdealTop_span_coord_eq_iSup]

/-- **Coordinate strata are smaller affine spaces.** The closed subscheme cut out by the
coordinate hyperplanes `V(x_i)` for `i ∈ J` in `𝔸(σ; S)` is isomorphic over `S` to
`𝔸({i : σ // i ∉ J}; S)`. -/
noncomputable def coordStratumIso :
    (⨆ i ∈ J, coordHyperplane S i).subscheme ≅ 𝔸({i : σ // i ∉ J}; S) :=
  letI := isClosedImmersion_coordStratumι S J
  let hker : (coordStratumι S J).ker = (⨆ i ∈ J, coordHyperplane S i).subschemeι.ker :=
    (ker_coordStratumι S J).trans (Scheme.IdealSheafData.ker_subschemeι _).symm
  haveI : IsIso (IsClosedImmersion.lift (coordStratumι S J)
      (⨆ i ∈ J, coordHyperplane S i).subschemeι hker.le) :=
    IsClosedImmersion.isIso_lift _ _ hker
  asIso (IsClosedImmersion.lift (coordStratumι S J)
    (⨆ i ∈ J, coordHyperplane S i).subschemeι hker.le)

@[reassoc (attr := simp)]
theorem coordStratumIso_hom_over :
    (coordStratumIso S J).hom ≫ 𝔸({i : σ // i ∉ J}; S) ↘ S =
      (⨆ i ∈ J, coordHyperplane S i).subschemeι ≫ 𝔸(σ; S) ↘ S := by
  let := isClosedImmersion_coordStratumι S J
  dsimp [coordStratumIso]
  rw [← coordStratumι_over S J, IsClosedImmersion.lift_fac_assoc]

@[reassoc (attr := simp)]
theorem coordStratumIso_inv_over :
    (coordStratumIso S J).inv ≫ (⨆ i ∈ J, coordHyperplane S i).subschemeι ≫ 𝔸(σ; S) ↘ S =
      𝔸({i : σ // i ∉ J}; S) ↘ S := by
  rw [← coordStratumIso_hom_over, Iso.inv_hom_id_assoc]

/-- The intersection of `#J` coordinate hyperplanes in `𝔸(Fin n; S)` is smooth of relative
dimension `n - #J` over `S`. -/
theorem smoothOfRelativeDimension_coordStratum {n : ℕ} (J : Finset (ULift.{u} (Fin n))) :
    SmoothOfRelativeDimension (n - J.card)
      ((⨆ i ∈ J, coordHyperplane S i).subschemeι ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S) := by
  rw [← coordStratumIso_hom_over S J]
  have hcard : Nat.card {i : ULift.{u} (Fin n) // i ∉ J} = n - J.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_ulift, Fintype.card_fin,
      Fintype.card_coe]
  have hsm := AffineSpace.smoothOfRelativeDimension_of_card_eq S hcard
  exact (MorphismProperty.cancel_left_of_respectsIso
    (P := @SmoothOfRelativeDimension (n - J.card)) (coordStratumIso S J).hom
    (𝔸({i : ULift.{u} (Fin n) // i ∉ J}; S) ↘ S)).mpr hsm

end Stratum

end CoordHyperplane

end AlgebraicGeometry.AffineSpace

/-! ### Relative transversality and relative strict normal crossings -/

namespace AlgebraicGeometry.Scheme

namespace SNCData

variable {X S : Scheme.{u}} (C : X.SNCData)

/-- A finite family of ideal sheaves `C` on `X` is *relatively transverse over `S`* along
`f : X ⟶ S` if every nonempty partial intersection `C.stratum J` is smooth over `S` and, near each
point of `C.stratum J`, `f` and `C.stratum J ⟶ S` are smooth of relative dimensions `n` and `m`
with `n = m + #J` (so `C.stratum J` is empty where `#J` exceeds the local relative dimension). -/
def IsRelativeTransverse (f : X ⟶ S) : Prop :=
  ∀ J : Finset C.ι, J.Nonempty →
    Smooth ((C.stratum J).subschemeι ≫ f) ∧
    ∀ y : (C.stratum J).subscheme,
      ∃ (U : X.Opens) (n m : ℕ),
        (C.stratum J).subschemeι y ∈ U ∧
        SmoothOfRelativeDimension n (U.ι ≫ f) ∧
        SmoothOfRelativeDimension m
          (((C.stratum J).subschemeι ⁻¹ᵁ U).ι ≫ (C.stratum J).subschemeι ≫ f) ∧
        n = m + J.card

theorem isRelativeTransverse_iff (f : X ⟶ S) :
    C.IsRelativeTransverse f ↔
      ∀ J : Finset C.ι, J.Nonempty →
        Smooth ((C.stratum J).subschemeι ≫ f) ∧
        ∀ y : (C.stratum J).subscheme,
          ∃ (U : X.Opens) (n m : ℕ),
            (C.stratum J).subschemeι y ∈ U ∧
            SmoothOfRelativeDimension n (U.ι ≫ f) ∧
            SmoothOfRelativeDimension m
              (((C.stratum J).subschemeι ⁻¹ᵁ U).ι ≫ (C.stratum J).subschemeι ≫ f) ∧
            n = m + J.card :=
  Iff.rfl

namespace IsRelativeTransverse

variable {C} {f : X ⟶ S}

/-- The partial intersections of a relatively transverse datum are smooth over the base. -/
theorem smooth_stratum (hC : C.IsRelativeTransverse f) {J : Finset C.ι} (hJ : J.Nonempty) :
    Smooth ((C.stratum J).subschemeι ≫ f) :=
  (hC J hJ).left

private theorem stratum_transverse_of_eq {X S : Scheme.{u}} {f : X ⟶ S}
    {I₁ I₂ : X.IdealSheafData} (h : I₁ = I₂) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (hI : Smooth (I₁.subschemeι ≫ f) ∧
      ∀ y : I₁.subscheme, ∃ (U : X.Opens) (n m : ℕ), I₁.subschemeι y ∈ U ∧
        SmoothOfRelativeDimension n (U.ι ≫ f) ∧
        SmoothOfRelativeDimension m ((I₁.subschemeι ⁻¹ᵁ U).ι ≫ I₁.subschemeι ≫ f) ∧
        n = m + k₁) :
    Smooth (I₂.subschemeι ≫ f) ∧
      ∀ y : I₂.subscheme, ∃ (U : X.Opens) (n m : ℕ), I₂.subschemeι y ∈ U ∧
        SmoothOfRelativeDimension n (U.ι ≫ f) ∧
        SmoothOfRelativeDimension m ((I₂.subschemeι ⁻¹ᵁ U).ι ≫ I₂.subschemeι ≫ f) ∧
        n = m + k₂ := by
  subst h hk
  exact hI

/-- The components of a relatively transverse datum are smooth over the base. -/
theorem smooth_comp (hC : C.IsRelativeTransverse f) (i : C.ι) :
    Smooth ((C.comp i).subschemeι ≫ f) :=
  (stratum_transverse_of_eq (C.stratum_singleton i) rfl
    (hC {i} (Finset.singleton_nonempty i))).left

/-- **A repeated component is empty.** If two distinct indices of a relatively transverse datum
carry the same ideal sheaf, its support is empty. -/
theorem support_eq_bot_of_comp_eq (hC : C.IsRelativeTransverse f) {i j : C.ι} (hij : i ≠ j)
    (h : C.comp i = C.comp j) : (C.comp i).support = ⊥ := by
  classical
  refine eq_bot_iff.mpr fun x hx ↦ (?_ : False).elim
  have hpair : C.stratum {i, j} = C.stratum {i} := by
    rw [stratum_pair, stratum_singleton, h, sup_idem]
  have hx₁ : x ∈ Set.range (C.stratum {i}).subschemeι := by
    rwa [IdealSheafData.range_subschemeι, stratum_singleton]
  obtain ⟨y₁, rfl⟩ := hx₁
  obtain ⟨U₁, n₁, m₁, hyU₁, hn₁, hm₁, hdim₁⟩ := (hC {i} (Finset.singleton_nonempty i)).right y₁
  obtain ⟨U₂, n₂, m₂, hyU₂, hn₂, hm₂, hdim₂⟩ :=
    (stratum_transverse_of_eq hpair rfl (hC {i, j} (Finset.insert_nonempty i {j}))).right y₁
  let U := U₁ ⊓ U₂
  have hyU : (C.stratum {i}).subschemeι y₁ ∈ U := ⟨hyU₁, hyU₂⟩
  have : Nonempty U := ⟨⟨_, hyU⟩⟩
  have hn1' : SmoothOfRelativeDimension n₁ (U.ι ≫ f) := by
    rw [← X.homOfLE_ι (U := U) inf_le_left, Category.assoc]
    exact IsZariskiLocalAtSource.comp hn₁ _
  have hn2' : SmoothOfRelativeDimension n₂ (U.ι ≫ f) := by
    rw [← X.homOfLE_ι (U := U) inf_le_right, Category.assoc]
    exact IsZariskiLocalAtSource.comp hn₂ _
  have hn : n₁ = n₂ := TauCeti.AlgebraicGeometry.PureRelativeDimension.unique (U.ι ≫ f)
  let V := (C.stratum {i}).subschemeι ⁻¹ᵁ U
  have : Nonempty V := ⟨⟨y₁, hyU⟩⟩
  have hm1' : SmoothOfRelativeDimension m₁ (V.ι ≫ (C.stratum {i}).subschemeι ≫ f) := by
    rw [← (C.stratum {i}).subscheme.homOfLE_ι (U := V)
      (Scheme.Hom.preimage_mono _ inf_le_left), Category.assoc]
    exact IsZariskiLocalAtSource.comp hm₁ _
  have hm2' : SmoothOfRelativeDimension m₂ (V.ι ≫ (C.stratum {i}).subschemeι ≫ f) := by
    rw [← (C.stratum {i}).subscheme.homOfLE_ι (U := V)
      (Scheme.Hom.preimage_mono _ inf_le_right), Category.assoc]
    exact IsZariskiLocalAtSource.comp hm₂ _
  have hm : m₁ = m₂ :=
    TauCeti.AlgebraicGeometry.PureRelativeDimension.unique (V.ι ≫ (C.stratum {i}).subschemeι ≫ f)
  rw [Finset.card_singleton] at hdim₁
  rw [Finset.card_pair hij] at hdim₂
  omega

/-- Over an étale morphism, every component of a relatively transverse family is empty. -/
theorem comp_eq_top_of_etale (hC : C.IsRelativeTransverse f) [Etale f] (i : C.ι) :
    C.comp i = ⊤ := by
  rw [← IdealSheafData.support_eq_bot_iff, eq_bot_iff]
  intro x hx
  have hx₁ : x ∈ Set.range (C.stratum {i}).subschemeι := by
    rwa [IdealSheafData.range_subschemeι, stratum_singleton]
  obtain ⟨y, rfl⟩ := hx₁
  obtain ⟨U, n, m, hyU, hn, -, hnm⟩ := (hC {i} (Finset.singleton_nonempty i)).right y
  have : Nonempty U := ⟨⟨_, hyU⟩⟩
  have : SmoothOfRelativeDimension 0 (U.ι ≫ f) :=
    IsZariskiLocalAtSource.comp (inferInstanceAs (SmoothOfRelativeDimension 0 f)) _
  have hn0 : n = 0 := TauCeti.AlgebraicGeometry.PureRelativeDimension.unique (U.ι ≫ f)
  rw [Finset.card_singleton] at hnm
  omega

end IsRelativeTransverse

/-- A subfamily of a relatively transverse datum is relatively transverse. -/
theorem IsRelativeTransverse.restrict {C : X.SNCData} {f : X ⟶ S}
    (hC : C.IsRelativeTransverse f) (K : Finset C.ι) :
    (C.restrict K).IsRelativeTransverse f := fun J hJ ↦
  stratum_transverse_of_eq (C.stratum_restrict K J).symm (Finset.card_map _)
    (hC (J.map (.subtype (· ∈ K))) hJ.map)

/-- When `f` is smooth of fixed relative dimension `n`, relative transversality simplifies to every
nonempty partial intersection `C.stratum J` being smooth over `S`, with every point of
`C.stratum J` having an open neighbourhood on which `C.stratum J` is smooth of relative dimension
`m` satisfying `n = m + #J` (so in particular `C.stratum J` is empty whenever `#J > n`). -/
theorem isRelativeTransverse_iff_smoothOfRelativeDimension {C : X.SNCData} {f : X ⟶ S} (n : ℕ)
    [SmoothOfRelativeDimension n f] :
    C.IsRelativeTransverse f ↔
      ∀ J : Finset C.ι, J.Nonempty →
        Smooth ((C.stratum J).subschemeι ≫ f) ∧
        ∀ y : (C.stratum J).subscheme,
          ∃ (U : X.Opens) (m : ℕ),
            (C.stratum J).subschemeι y ∈ U ∧
            SmoothOfRelativeDimension m
              (((C.stratum J).subschemeι ⁻¹ᵁ U).ι ≫ (C.stratum J).subschemeι ≫ f) ∧
            n = m + J.card := by
  refine ⟨fun hC J hJ ↦ ⟨(hC J hJ).left, fun y ↦ ?_⟩, fun hC J hJ ↦ ⟨(hC J hJ).left, fun y ↦ ?_⟩⟩
  · obtain ⟨U, n', m, hyU, hn', hm, hnm⟩ := (hC J hJ).right y
    have : Nonempty U := ⟨⟨_, hyU⟩⟩
    have : SmoothOfRelativeDimension n (U.ι ≫ f) := IsZariskiLocalAtSource.comp ‹_› U.ι
    have hn : n' = n := TauCeti.AlgebraicGeometry.PureRelativeDimension.unique (U.ι ≫ f)
    exact ⟨U, m, hyU, hm, hn ▸ hnm⟩
  · obtain ⟨U, m, hyU, hm, hnm⟩ := (hC J hJ).right y
    have : SmoothOfRelativeDimension n (U.ι ≫ f) := IsZariskiLocalAtSource.comp ‹_› U.ι
    exact ⟨U, n, m, hyU, inferInstance, hm, hnm⟩

/-- Restriction of `subschemeMap` to open neighbourhoods `W' ≤ u ⁻¹ᵁ U` forms a pullback square
with `u.resLE U W' hWU`. -/
private theorem isPullback_resLE_subschemeMap {Y : Scheme.{u}} (I : X.IdealSheafData) (u : Y ⟶ X)
    (U : X.Opens) (W' : Y.Opens) (hWU : W' ≤ u ⁻¹ᵁ U) :
    let v := IdealSheafData.subschemeMap (I.comap u) I u (I.le_map_comap u)
    let Z := (I.comap u).subschemeι ⁻¹ᵁ W'
    let Z₀ := I.subschemeι ⁻¹ᵁ U
    have hZ : Z ≤ v ⁻¹ᵁ Z₀ := fun _ hz ↦ by
      change I.subschemeι (v _) ∈ U
      rw [← Scheme.Hom.comp_apply, IdealSheafData.subschemeMap_subschemeι]
      exact hWU hz
    IsPullback ((I.comap u).subschemeι.resLE W' Z le_rfl) (v.resLE Z₀ Z hZ)
      (u.resLE U W' hWU) (I.subschemeι.resLE U Z₀ le_rfl) := by
  intro v Z Z₀ hZ
  have hpbZ : IsPullback ((I.comap u).subschemeι.resLE W' Z le_rfl) Z.ι W'.ι
      (I.comap u).subschemeι :=
    (I.comap u).subschemeι.isPullback_resLE_of_eq W' rfl
  have hpbZ₀ : IsPullback (I.subschemeι.resLE U Z₀ le_rfl) Z₀.ι U.ι I.subschemeι :=
    I.subschemeι.isPullback_resLE_of_eq U rfl
  have hZc : IsClosedImmersion ((I.comap u).subschemeι.resLE W' Z le_rfl) :=
    MorphismProperty.of_isPullback hpbZ.flip inferInstance
  have hZ₀c : IsClosedImmersion (I.subschemeι.resLE U Z₀ le_rfl) :=
    MorphismProperty.of_isPullback hpbZ₀.flip inferInstance
  have hcomm : (I.comap u).subschemeι.resLE W' Z le_rfl ≫ u.resLE U W' hWU =
      v.resLE Z₀ Z hZ ≫ I.subschemeι.resLE U Z₀ le_rfl := by
    rw [← cancel_mono U.ι]
    simp [v, Scheme.Hom.resLE_comp_ι_assoc]
  refine isPullback_of_isClosedImmersion _ _ _ _ hcomm ?_
  rw [← hpbZ₀.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← hpbZ.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    IdealSheafData.ker_subschemeι, IdealSheafData.ker_subschemeι,
    ← IdealSheafData.comap_comp, ← IdealSheafData.comap_comp, Scheme.Hom.resLE_comp_ι]

private theorem smoothOfRelativeDimension_resLE {Y X : Scheme.{u}} {k : ℕ} (u : Y ⟶ X)
    [SmoothOfRelativeDimension k u] (U : X.Opens) (W : Y.Opens) (hWU : W ≤ u ⁻¹ᵁ U) :
    SmoothOfRelativeDimension k (u.resLE U W hWU) := by
  have hres : Y.homOfLE hWU ≫ (u ∣_ U) = u.resLE U W hWU := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι]
  have hU : SmoothOfRelativeDimension k (u ∣_ U) := IsZariskiLocalAtTarget.restrict ‹_› U
  rw [← hres]
  exact IsZariskiLocalAtSource.comp hU _

private theorem smoothOfRelativeDimension_resLE_of_ι_comp {Y X : Scheme.{u}} {k : ℕ}
    (u : Y ⟶ X) (U : X.Opens) (W : Y.Opens) (hWU : W ≤ u ⁻¹ᵁ U)
    (hk : SmoothOfRelativeDimension k (W.ι ≫ u)) :
    SmoothOfRelativeDimension k (u.resLE U W hWU) := by
  have hpb : IsPullback (𝟙 W.toScheme) (u.resLE U W hWU) (W.ι ≫ u) U.ι :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk
      ((Category.id_comp _).trans (u.resLE_comp_ι hWU).symm)
      (fun s ↦ s.fst) (fun s ↦ Category.comp_id _)
      (fun s ↦ by rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
        ← s.condition])
      (fun _ _ hm _ ↦ by simpa using hm))
  exact MorphismProperty.of_isPullback hpb hk

private theorem eq_of_etale_resLE {Y X S : Scheme.{u}} {n₁ n₂ : ℕ} (u : Y ⟶ X) (g : X ⟶ S)
    [Etale u] {U₁ : X.Opens} {W₂ : Y.Opens} (hn₁ : SmoothOfRelativeDimension n₁ (U₁.ι ≫ g))
    (hn₂ : SmoothOfRelativeDimension n₂ (W₂.ι ≫ u ≫ g)) {z : Y} (hzW : z ∈ W₂)
    (hzU : u z ∈ U₁) : n₁ = n₂ := by
  let W := W₂ ⊓ u ⁻¹ᵁ U₁
  have : Nonempty W := ⟨⟨z, hzW, hzU⟩⟩
  have hnW2 : SmoothOfRelativeDimension n₂ (W.ι ≫ u ≫ g) := by
    rw [← Y.homOfLE_ι (U := W) inf_le_left, Category.assoc]
    exact IsZariskiLocalAtSource.comp hn₂ _
  have hcomp : u.resLE U₁ W inf_le_right ≫ U₁.ι ≫ g = W.ι ≫ u ≫ g := by
    simp [Scheme.Hom.resLE_comp_ι_assoc]
  have : SmoothOfRelativeDimension 0 (u.resLE U₁ W inf_le_right) :=
    smoothOfRelativeDimension_resLE u U₁ W inf_le_right
  have h0 : SmoothOfRelativeDimension (0 + n₁) (u.resLE U₁ W inf_le_right ≫ U₁.ι ≫ g) :=
    inferInstance
  have hnW1 : SmoothOfRelativeDimension n₁ (W.ι ≫ u ≫ g) := by
    rw [← hcomp, ← zero_add n₁]
    exact h0
  exact TauCeti.AlgebraicGeometry.PureRelativeDimension.unique (W.ι ≫ u ≫ g)

/-- **Relative transversality pulls back along smooth morphisms.** For any smooth `u : Y ⟶ X`,
the inverse image of a relatively transverse datum is relatively transverse over `S`. -/
theorem IsRelativeTransverse.comap {Y : Scheme.{u}} {C : X.SNCData} {f : X ⟶ S}
    (hC : C.IsRelativeTransverse f) (u : Y ⟶ X) [Smooth u] :
    (C.comap u).IsRelativeTransverse (u ≫ f) := by
  intro J hJ
  refine stratum_transverse_of_eq (C.stratum_comap u J).symm rfl ?_
  let I := C.stratum J
  let v := IdealSheafData.subschemeMap (I.comap u) I u (I.le_map_comap u)
  have hpb : IsPullback (I.comap u).subschemeι v u I.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _ (by simp [v]) (by simp)
  have hv : Smooth v := MorphismProperty.of_isPullback hpb inferInstance
  obtain ⟨hs, hdim⟩ := hC J hJ
  refine ⟨?_, fun y ↦ ?_⟩
  · have hcomp : (I.comap u).subschemeι ≫ u = v ≫ I.subschemeι :=
      (IdealSheafData.subschemeMap_subschemeι _ _ _ _).symm
    rw [← Category.assoc _ u f, hcomp, Category.assoc]
    infer_instance
  · obtain ⟨U, n₀, m₀, hyU, hn₀, hm₀, hnm₀⟩ := hdim (v y)
    have hxU : u ((I.comap u).subschemeι y) ∈ U := by
      rw [← Scheme.Hom.comp_apply, ← IdealSheafData.subschemeMap_subschemeι,
        Scheme.Hom.comp_apply]
      exact hyU
    obtain ⟨W, k, hyW, hk⟩ :=
      u.exists_smoothOfRelativeDimension_ι_comp_of_smooth ((I.comap u).subschemeι y)
    let W' := W ⊓ u ⁻¹ᵁ U
    have hW'U : W' ≤ u ⁻¹ᵁ U := inf_le_right
    have hk' : SmoothOfRelativeDimension k (W'.ι ≫ u) := by
      rw [← Y.homOfLE_ι (U := W') inf_le_left, Category.assoc]
      exact IsZariskiLocalAtSource.comp hk _
    have hu_res := smoothOfRelativeDimension_resLE_of_ι_comp u U W' hW'U hk'
    have hW'f : SmoothOfRelativeDimension (k + n₀) (W'.ι ≫ u ≫ f) := by
      rw [← Category.assoc W'.ι u f, ← u.resLE_comp_ι hW'U, Category.assoc]
      infer_instance
    refine ⟨W', k + n₀, k + m₀, ⟨hyW, hxU⟩, hW'f, ?_, by omega⟩
    let Z := (I.comap u).subschemeι ⁻¹ᵁ W'
    let Z₀ := I.subschemeι ⁻¹ᵁ U
    have hZ : Z ≤ v ⁻¹ᵁ Z₀ := fun z hz ↦ by
      change I.subschemeι (v z) ∈ U
      rw [← Scheme.Hom.comp_apply, IdealSheafData.subschemeMap_subschemeι]
      exact hW'U hz
    have hv' : SmoothOfRelativeDimension k (v.resLE Z₀ Z hZ) :=
      MorphismProperty.of_isPullback (isPullback_resLE_subschemeMap I u U W' hW'U) hu_res
    have hcomp : v.resLE Z₀ Z hZ ≫ Z₀.ι ≫ I.subschemeι ≫ f =
        Z.ι ≫ (I.comap u).subschemeι ≫ u ≫ f := by
      simp [v, Z, Z₀, Scheme.Hom.resLE_comp_ι_assoc]
    rw [← hcomp]
    infer_instance

/-- **Relative transversality is stable under arbitrary base change.** For any morphism
`g : S' ⟶ S`, the pullback of a relatively transverse datum on `X ⟶ S` to `X ×_S S' ⟶ S'` is
relatively transverse. -/
theorem IsRelativeTransverse.baseChange {S' : Scheme.{u}} {C : X.SNCData} {f : X ⟶ S}
    (hC : C.IsRelativeTransverse f) (g : S' ⟶ S) :
    (C.comap (pullback.fst f g)).IsRelativeTransverse (pullback.snd f g) := by
  intro J hJ
  refine stratum_transverse_of_eq (C.stratum_comap (pullback.fst f g) J).symm rfl ?_
  let p := pullback.fst f g
  let f' := pullback.snd f g
  let I := C.stratum J
  let v := IdealSheafData.subschemeMap (I.comap p) I p (I.le_map_comap p)
  have hpb_I : IsPullback (I.comap p).subschemeι v p I.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _ (by simp [v]) (by simp)
  have hpb_S : IsPullback v ((I.comap p).subschemeι ≫ f') (I.subschemeι ≫ f) g :=
    hpb_I.flip.paste_vert (IsPullback.of_hasPullback f g)
  obtain ⟨hs, hdim⟩ := hC J hJ
  refine ⟨MorphismProperty.of_isPullback hpb_S inferInstance, fun y ↦ ?_⟩
  obtain ⟨U, n, m, hyU, hn, hm, hnm⟩ := hdim (v y)
  have hyU' : (I.comap p).subschemeι y ∈ p ⁻¹ᵁ U := by
    change p ((I.comap p).subschemeι y) ∈ U
    rw [← Scheme.Hom.comp_apply, ← IdealSheafData.subschemeMap_subschemeι,
      Scheme.Hom.comp_apply]
    exact hyU
  refine ⟨p ⁻¹ᵁ U, n, m, hyU',
    MorphismProperty.of_isPullback (f.isPullback_pullback_fst_preimage U g) hn, ?_, hnm⟩
  let Z := (I.comap p).subschemeι ⁻¹ᵁ (p ⁻¹ᵁ U)
  let Z₀ := I.subschemeι ⁻¹ᵁ U
  have hZ : Z ≤ v ⁻¹ᵁ Z₀ := fun z hz ↦ by
    change I.subschemeι (v z) ∈ U
    rw [← Scheme.Hom.comp_apply, IdealSheafData.subschemeMap_subschemeι]
    exact hz
  have hpb_res : IsPullback ((I.comap p).subschemeι.resLE (p ⁻¹ᵁ U) Z le_rfl)
      (v.resLE Z₀ Z hZ) (p ∣_ U) (I.subschemeι.resLE U Z₀ le_rfl) := by
    rw [← Scheme.Hom.resLE_eq_morphismRestrict]
    exact isPullback_resLE_subschemeMap I p U (p ⁻¹ᵁ U) le_rfl
  have hpb_Z : IsPullback (v.resLE Z₀ Z hZ)
      (Z.ι ≫ (I.comap p).subschemeι ≫ f') (Z₀.ι ≫ I.subschemeι ≫ f) g := by
    have hpb := hpb_res.flip.paste_vert (f.isPullback_pullback_fst_preimage U g)
    simpa [Z, Z₀, p, f', Scheme.Hom.resLE_comp_ι_assoc] using hpb
  exact MorphismProperty.of_isPullback hpb_Z hm

/-- **Étale descent of relative transversality.** If `u : Y ⟶ X` is étale and surjective,
`f : X ⟶ S` is smooth, and `C.comap u` is relatively transverse over `S`, then `C` is relatively
transverse over `S`. -/
theorem IsRelativeTransverse.of_etale_surjective {Y : Scheme.{u}} {C : X.SNCData} {f : X ⟶ S}
    (u : Y ⟶ X) [Etale u] [Surjective u] [Smooth f]
    (hC : (C.comap u).IsRelativeTransverse (u ≫ f)) : C.IsRelativeTransverse f := by
  intro J hJ
  let I := C.stratum J
  let v := IdealSheafData.subschemeMap (I.comap u) I u (I.le_map_comap u)
  have hpb : IsPullback (I.comap u).subschemeι v u I.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _ (by simp [v]) (by simp)
  have hv_et : Etale v := MorphismProperty.of_isPullback hpb inferInstance
  have hv_surj : Surjective v := MorphismProperty.of_isPullback hpb inferInstance
  obtain ⟨hs, hdim⟩ := stratum_transverse_of_eq (C.stratum_comap u J) rfl (hC J hJ)
  have hcomp_sm : Smooth (v ≫ I.subschemeι ≫ f) := by
    have hcomp : v ≫ I.subschemeι ≫ f = (I.comap u).subschemeι ≫ u ≫ f := by simp [v]
    exact hcomp ▸ hs
  have : LocallyOfFinitePresentation (I.subschemeι ≫ f) :=
    LocallyOfFinitePresentation.of_comp_surjective v (I.subschemeι ≫ f)
  have : Smooth (I.subschemeι ≫ f) := Smooth.of_comp_surjective v (I.subschemeι ≫ f)
  refine ⟨‹_›, fun y ↦ ?_⟩
  obtain ⟨U₁, n₁, hyU₁, hn₁⟩ := f.exists_smoothOfRelativeDimension_ι_comp_of_smooth (I.subschemeι y)
  obtain ⟨V₁, m₁, hyV₁, hm₁⟩ :=
    (I.subschemeι ≫ f).exists_smoothOfRelativeDimension_ι_comp_of_smooth y
  obtain ⟨U₂s, hU₂o, hU₂pre⟩ := I.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.mp V₁.isOpen
  let U₂ : X.Opens := ⟨U₂s, hU₂o⟩
  have hyU₂ : I.subschemeι y ∈ U₂ := (Set.ext_iff.mp hU₂pre y).mpr hyV₁
  obtain ⟨y', rfl⟩ := v.surjective y
  obtain ⟨W₂, n₂, m₂, hyW₂, hn₂, hm₂, hnm₂⟩ := hdim y'
  have hn : n₁ = n₂ := eq_of_etale_resLE u f hn₁ hn₂ hyW₂ (by
    change u ((I.comap u).subschemeι y') ∈ U₁
    rw [← Scheme.Hom.comp_apply, ← IdealSheafData.subschemeMap_subschemeι]
    exact hyU₁)
  have hm : m₁ = m₂ := eq_of_etale_resLE v (I.subschemeι ≫ f) hm₁ (by simpa [v] using hm₂)
    (show y' ∈ (I.comap u).subschemeι ⁻¹ᵁ W₂ from hyW₂) hyV₁
  refine ⟨U₁ ⊓ U₂, n₁, m₁, ⟨hyU₁, hyU₂⟩, ?_, ?_, by omega⟩
  · rw [← X.homOfLE_ι (U := U₁ ⊓ U₂) inf_le_left, Category.assoc]
    exact IsZariskiLocalAtSource.comp hn₁ _
  · have hle : I.subschemeι ⁻¹ᵁ (U₁ ⊓ U₂) ≤ V₁ := fun z hz ↦ (Set.ext_iff.mp hU₂pre z).mp hz.right
    rw [← I.subscheme.homOfLE_ι hle, Category.assoc]
    exact IsZariskiLocalAtSource.comp hm₁ _

end SNCData

namespace IdealSheafData

variable {X S : Scheme.{u}}

/-- An ideal sheaf `D` on `X` is a *relative strict normal crossings divisor* over `f : X ⟶ S` if
`f` is smooth and `D` is the product `∏ D_i` of a global finite relatively transverse family
`C : X.SNCData` over `S`.

In alignment with `IsStrictNormalCrossings`, this requires a single global finite decomposition
into components, globally bounding the number of branches by `Fintype.card C.ι`. On
non-quasi-compact schemes this is strictly stronger than being locally strict normal crossings;
local coordinate-hyperplane chart equivalences apply to a given finite family `C : X.SNCData`. -/
def IsRelativeStrictNormalCrossings (D : X.IdealSheafData) (f : X ⟶ S) : Prop :=
  Smooth f ∧ ∃ C : X.SNCData, D = C.divisor ∧ C.IsRelativeTransverse f

/-- Unfolding characterization of `IsRelativeStrictNormalCrossings`: `f` is smooth and `D` is the
divisor of a global finite relatively transverse family `C : X.SNCData`. -/
theorem isRelativeStrictNormalCrossings_iff {D : X.IdealSheafData} (f : X ⟶ S) :
    D.IsRelativeStrictNormalCrossings f ↔
      Smooth f ∧ ∃ C : X.SNCData, D = C.divisor ∧ C.IsRelativeTransverse f :=
  Iff.rfl

theorem IsRelativeStrictNormalCrossings.smooth {D : X.IdealSheafData} {f : X ⟶ S}
    (hD : D.IsRelativeStrictNormalCrossings f) : Smooth f :=
  hD.left

/-- Over an étale morphism, the only relative strict normal crossings divisor is the empty
divisor. -/
theorem IsRelativeStrictNormalCrossings.eq_top_of_etale {D : X.IdealSheafData} {f : X ⟶ S}
    (hD : D.IsRelativeStrictNormalCrossings f) [Etale f] : D = ⊤ := by
  obtain ⟨-, C, rfl, hC⟩ := hD
  rw [SNCData.divisor_def]
  exact Finset.prod_eq_one fun i _ ↦ hC.comp_eq_top_of_etale i

/-- **The empty divisor is relatively strict normal crossings** along any smooth morphism. -/
theorem isRelativeStrictNormalCrossings_top (f : X ⟶ S) [Smooth f] :
    (⊤ : X.IdealSheafData).IsRelativeStrictNormalCrossings f :=
  ⟨‹_›, ⟨PEmpty, PEmpty.elim⟩, by simp [SNCData.divisor_def],
    fun J hJ ↦ (hJ.ne_empty (Subsingleton.elim _ _)).elim⟩

/-- **A smooth divisor of relative codimension one is relatively strict normal crossings.** -/
theorem isRelativeStrictNormalCrossings_of_smooth {D : X.IdealSheafData} (f : X ⟶ S) [Smooth f]
    [Smooth (D.subschemeι ≫ f)]
    (hdim : ∀ y : D.subscheme, ∃ (U : X.Opens) (n m : ℕ), D.subschemeι y ∈ U ∧
      SmoothOfRelativeDimension n (U.ι ≫ f) ∧
      SmoothOfRelativeDimension m ((D.subschemeι ⁻¹ᵁ U).ι ≫ D.subschemeι ≫ f) ∧ n = m + 1) :
    D.IsRelativeStrictNormalCrossings f := by
  refine ⟨‹_›, ⟨PUnit, fun _ ↦ D⟩, by simp [SNCData.divisor_def], fun J hJ ↦ ?_⟩
  obtain ⟨⟨⟩, hJ⟩ := hJ
  obtain rfl : J = {PUnit.unit} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hJ, fun _ _ ↦ rfl⟩
  exact SNCData.IsRelativeTransverse.stratum_transverse_of_eq
    ((⟨PUnit, fun _ ↦ D⟩ : X.SNCData).stratum_singleton PUnit.unit).symm
    (Finset.card_singleton _).symm ⟨inferInstance, hdim⟩

/-- **Relative strict normal crossings divisors pull back along smooth morphisms.** -/
theorem IsRelativeStrictNormalCrossings.comap {Y : Scheme.{u}} {D : X.IdealSheafData} {f : X ⟶ S}
    (hD : D.IsRelativeStrictNormalCrossings f) (u : Y ⟶ X) [Smooth u] :
    (D.comap u).IsRelativeStrictNormalCrossings (u ≫ f) := by
  have := hD.smooth
  obtain ⟨-, C, rfl, hC⟩ := hD
  exact ⟨inferInstance, C.comap u, (C.divisor_comap u).symm, hC.comap u⟩

/-- **Relative strict normal crossings divisors are stable under arbitrary base change.** -/
theorem IsRelativeStrictNormalCrossings.baseChange {S' : Scheme.{u}} {D : X.IdealSheafData}
    {f : X ⟶ S} (hD : D.IsRelativeStrictNormalCrossings f) (g : S' ⟶ S) :
    (D.comap (pullback.fst f g)).IsRelativeStrictNormalCrossings (pullback.snd f g) := by
  have := hD.smooth
  obtain ⟨-, C, rfl, hC⟩ := hD
  exact ⟨inferInstance, C.comap (pullback.fst f g), (C.divisor_comap _).symm, hC.baseChange g⟩

end IdealSheafData

end AlgebraicGeometry.Scheme

/-! ### Coordinate hyperplanes are relatively strict normal crossings -/

namespace AlgebraicGeometry.AffineSpace

/-- **The coordinate hyperplanes in affine space are relatively transverse over the base.** -/
theorem isRelativeTransverse_coordHyperplaneSNCData (S : Scheme.{u}) (n r : ℕ) (hr : r ≤ n) :
    (coordHyperplaneSNCData S n r hr).IsRelativeTransverse (𝔸(ULift.{u} (Fin n); S) ↘ S) := by
  rw [Scheme.SNCData.isRelativeTransverse_iff_smoothOfRelativeDimension n]
  intro J _
  let J' : Finset (ULift.{u} (Fin n)) := J.map ⟨fun i ↦ ⟨Fin.castLE hr i.down⟩,
    fun a b h ↦ by cases a; cases b; congr; exact Fin.castLE_injective hr (congrArg ULift.down h)⟩
  have hstr : (coordHyperplaneSNCData S n r hr).stratum J = ⨆ i ∈ J', coordHyperplane S i := by
    rw [Scheme.SNCData.stratum_def]
    refine le_antisymm (iSup_le fun i ↦ iSup_le fun hi ↦ ?_)
      (iSup_le fun j ↦ iSup_le fun hj ↦ ?_)
    · exact le_iSup_of_le ⟨Fin.castLE hr i.down⟩
        (le_iSup_of_le (Finset.mem_map.mpr ⟨i, hi, rfl⟩) le_rfl)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact le_iSup_of_le i (le_iSup_of_le hi le_rfl)
  have hcard : J'.card = J.card := Finset.card_map _
  have hsm := smoothOfRelativeDimension_coordStratum S J'
  have hsmJ : SmoothOfRelativeDimension (n - J.card)
      (((coordHyperplaneSNCData S n r hr).stratum J).subschemeι ≫
        𝔸(ULift.{u} (Fin n); S) ↘ S) := by
    rw [hstr, ← hcard]
    exact hsm
  have hle : J.card ≤ n := (Finset.card_le_univ J).trans <| by
    change Fintype.card (ULift.{u} (Fin r)) ≤ n
    simpa using hr
  refine ⟨SmoothOfRelativeDimension.smooth (n - J.card) _, fun y ↦ ?_⟩
  exact ⟨⊤, n - J.card, by simp, IsZariskiLocalAtSource.comp hsmJ
    (((coordHyperplaneSNCData S n r hr).stratum J).subschemeι ⁻¹ᵁ ⊤).ι, by omega⟩

/-- **A product of distinct coordinate hyperplanes is relatively strict normal crossings** over the
base. -/
theorem isRelativeStrictNormalCrossings_prod_coordHyperplane (S : Scheme.{u}) (n r : ℕ)
    (hr : r ≤ n) :
    (∏ i : Fin r, coordHyperplane S ⟨Fin.castLE hr i⟩).IsRelativeStrictNormalCrossings
      (𝔸(ULift.{u} (Fin n); S) ↘ S) := by
  refine ⟨inferInstance, coordHyperplaneSNCData S n r hr, ?_,
    isRelativeTransverse_coordHyperplaneSNCData S n r hr⟩
  rw [Scheme.SNCData.divisor_def, coordHyperplaneSNCData]
  exact (Fintype.prod_equiv Equiv.ulift _ _ fun _ ↦ rfl).symm

end AlgebraicGeometry.AffineSpace

/-! ### Comparison with absolute strict normal crossings -/

namespace AlgebraicGeometry.Scheme

open TauCeti TauCeti.AlgebraicGeometry

private theorem coheight_add_trdeg_eq_of_smoothOfRelativeDimension {k : Type u} [Field k]
    {F : Scheme.{u}} [F.Over (Spec (.of k))] (n : ℕ)
    [SmoothOfRelativeDimension n (F ↘ Spec (.of k))] (x : F) :
    coheight x + (Algebra.trdeg k (F.residueField x)).toNat = n := by
  have hsm : Smooth (F ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth n _
  have huniv : (F ↘ Spec (.of k)) ⁻¹' {(F ↘ Spec (.of k)) x} = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ Subsingleton.elim _ _
  have hPure : IsPureDimensional n F :=
    ((Homeomorph.Set.univ F).symm.trans
      (Homeomorph.setCongr huniv.symm)).isPureDimensional_iff.mpr
      (TauCeti.AlgebraicGeometry.PureRelativeDimension.isPureDimensional_preimage
        (f := F ↘ Spec (.of k)) ((F ↘ Spec (.of k)) x))
  have hdim := topologicalKrullDimAt_eq_ringKrullDim_stalk_add_toNat_trdeg_residueField k x
  rw [topologicalKrullDimAt_eq_of_isPureDimensional k hPure x,
    ringKrullDim_stalk_eq_coheight] at hdim
  exact_mod_cast hdim.symm

private theorem coheight_fiber_asFiber {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    coheight (⟨x, rfl⟩ : f ⁻¹' {f x}) = coheight (f.asFiber x) := by
  rw [← specializationPreorder_subtype]
  have he := (f.fiberHomeo (f x)).isInducing.coheight_apply_eq_coheight
    (f.fiberHomeo (f x)).isOpenEmbedding.generalizingMap (f.asFiber x)
  rwa [show (f.fiberHomeo (f x)) (f.asFiber x) = ⟨x, rfl⟩ from
    Subtype.ext (f.fiberι_asFiber x)] at he

private theorem coheight_subschemeι_eq_add_of_smoothOfRelativeDimension {Z X S : Scheme.{u}}
    (ι : Z ⟶ X) (f : X ⟶ S) [IsClosedImmersion ι] [IsLocallyNoetherian S] {n m k : ℕ}
    [SmoothOfRelativeDimension n f] [SmoothOfRelativeDimension m (ι ≫ f)] (hnm : n = m + k)
    (y : Z) : coheight (ι y) = coheight y + k := by
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  have : Smooth (ι ≫ f) := SmoothOfRelativeDimension.smooth m (ι ≫ f)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (ι ≫ f)
  have hfX := f.coheight_eq_coheight_add_coheight_preimage (Flat.generalizingMap f) (ι y)
  have hfZ := (ι ≫ f).coheight_eq_coheight_add_coheight_preimage (Flat.generalizingMap _) y
  rw [coheight_fiber_asFiber f (ι y)] at hfX; rw [coheight_fiber_asFiber (ι ≫ f) y] at hfZ
  let K := S.residueField (f (ι y))
  let F := f.fiber (f (ι y))
  let F' := (ι ≫ f).fiber ((ι ≫ f) y)
  let : F.Over (Spec (.of K)) := ⟨f.fiberToSpecResidueField (f (ι y))⟩
  let : F'.Over (Spec (.of K)) := ⟨(ι ≫ f).fiberToSpecResidueField ((ι ≫ f) y)⟩
  have : SmoothOfRelativeDimension n (F ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f (S.fromSpecResidueField _)) ‹_›
  have : SmoothOfRelativeDimension m (F' ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (ι ≫ f) _) ‹_›
  have hdX := coheight_add_trdeg_eq_of_smoothOfRelativeDimension (k := K) n (f.asFiber (ι y))
  have hdZ := coheight_add_trdeg_eq_of_smoothOfRelativeDimension (k := K) m ((ι ≫ f).asFiber y)
  let j : F' ⟶ F := pullback.lift ((ι ≫ f).fiberι _ ≫ ι) (F' ↘ Spec (.of K))
    (by rw [Category.assoc]; exact (ι ≫ f).fiber_fac _)
  have hj_fst : j ≫ f.fiberι _ = (ι ≫ f).fiberι _ ≫ ι := pullback.lift_fst _ _ _
  have : j.IsOver (Spec (.of K)) := ⟨pullback.lift_snd _ _ _⟩
  have : SurjectiveOnStalks j :=
    have : SurjectiveOnStalks (j ≫ f.fiberι _) := hj_fst ▸ inferInstance
    SurjectiveOnStalks.of_comp j (f.fiberι _)
  have hj_apply : j ((ι ≫ f).asFiber y) = f.asFiber (ι y) := (f.fiberι _).isEmbedding.injective <|
    by rw [← Scheme.Hom.comp_apply, hj_fst, Scheme.Hom.comp_apply,
      Scheme.Hom.fiberι_asFiber, Scheme.Hom.fiberι_asFiber]
  have htr : Algebra.trdeg K (F'.residueField ((ι ≫ f).asFiber y)) =
      Algebra.trdeg K (F.residueField (f.asFiber (ι y))) :=
    hj_apply ▸ j.trdeg_residueField_eq_of_isIso_residueFieldMap ((ι ≫ f).asFiber y)
  have hfib : coheight (f.asFiber (ι y)) = coheight ((ι ≫ f).asFiber y) + k := by
    refine ENat.add_left_injective_of_ne_top
      (ENat.natCast_ne_top (Algebra.trdeg K (F.residueField (f.asFiber (ι y)))).toNat) ?_
    dsimp only
    change coheight (f.asFiber (ι y)) + _ = _ at hdX
    rw [htr] at hdZ; rw [hdX, add_right_comm, hdZ, hnm]; norm_cast
  rw [hfX, hfZ, hfib, add_assoc]
  rfl

namespace SNCData

variable {X S : Scheme.{u}}

/-- **Relative transversality implies absolute transversality** when the base scheme `S` is
regular. -/
theorem IsRelativeTransverse.isTransverse {C : X.SNCData} {f : X ⟶ S}
    [TauCeti.AlgebraicGeometry.IsRegular S] (hC : C.IsRelativeTransverse f) :
    C.IsTransverse := by
  rw [SNCData.isTransverse_iff]
  intro J hJ
  have hsm := hC.smooth_stratum hJ
  refine ⟨IsRegular.of_smooth ((C.stratum J).subschemeι ≫ f), fun y ↦ ?_⟩
  obtain ⟨U, n, m, hyU, hn, hm, hnm⟩ := (hC J hJ).right y
  let ιU := (C.stratum J).subschemeι.resLE U ((C.stratum J).subschemeι ⁻¹ᵁ U) le_rfl
  have hpbU : IsPullback ιU ((C.stratum J).subschemeι ⁻¹ᵁ U).ι U.ι (C.stratum J).subschemeι :=
    (C.stratum J).subschemeι.isPullback_resLE_of_eq U rfl
  have : IsClosedImmersion ιU := MorphismProperty.of_isPullback hpbU.flip inferInstance
  have hcomp : ιU ≫ U.ι ≫ f =
      ((C.stratum J).subschemeι ⁻¹ᵁ U).ι ≫ (C.stratum J).subschemeι ≫ f := by
    simp [ιU, Scheme.Hom.resLE_comp_ι_assoc]
  have : SmoothOfRelativeDimension m (ιU ≫ U.ι ≫ f) := hcomp ▸ hm
  let y' : ((C.stratum J).subschemeι ⁻¹ᵁ U).toScheme := ⟨y, hyU⟩
  have hcoh := coheight_subschemeι_eq_add_of_smoothOfRelativeDimension ιU (U.ι ≫ f) hnm y'
  have hy_eq : U.ι (ιU y') = (C.stratum J).subschemeι y := by
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι]
    rfl
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, ← hy_eq,
    coheight_eq_of_isOpenImmersion U.ι, hcoh,
    ← coheight_eq_of_isOpenImmersion ((C.stratum J).subschemeι ⁻¹ᵁ U).ι]
  rfl

end SNCData

namespace IdealSheafData

variable {X S : Scheme.{u}}

/-- The source of a relative strict normal crossings divisor over a regular scheme is regular. -/
theorem IsRelativeStrictNormalCrossings.isRegular {D : X.IdealSheafData} {f : X ⟶ S}
    [TauCeti.AlgebraicGeometry.IsRegular S] (hD : D.IsRelativeStrictNormalCrossings f) :
    TauCeti.AlgebraicGeometry.IsRegular X :=
  have := hD.smooth
  IsRegular.of_smooth f

/-- **Relative strict normal crossings implies absolute strict normal crossings** when the base
scheme is regular. -/
theorem IsRelativeStrictNormalCrossings.isStrictNormalCrossings {D : X.IdealSheafData}
    {f : X ⟶ S} [TauCeti.AlgebraicGeometry.IsRegular S]
    (hD : D.IsRelativeStrictNormalCrossings f) : D.IsStrictNormalCrossings := by
  have := hD.isRegular
  obtain ⟨-, C, rfl, hC⟩ := hD
  exact IdealSheafData.isStrictNormalCrossings_iff.mpr
    ⟨C, rfl, fun x _ ↦ inferInstance, hC.isTransverse⟩

end IdealSheafData

section PerfectField

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [LocallyOfFiniteType f]

private theorem eq_add_of_field_stalk {Z : Scheme.{u}} (ι : Z ⟶ X) (f : X ⟶ Spec (.of k))
    [IsClosedImmersion ι] {U₁ : X.Opens} {V₁ : Z.Opens} {n m card : ℕ} (y : Z)
    (hyU₁ : ι y ∈ U₁) (hyV₁ : y ∈ V₁) (hn : SmoothOfRelativeDimension n (U₁.ι ≫ f))
    (hm : SmoothOfRelativeDimension m (V₁.ι ≫ ι ≫ f))
    (hdim : ringKrullDim (X.presheaf.stalk (ι y)) = ringKrullDim (Z.presheaf.stalk y) + card) :
    n = m + card := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  let : Z.Over (Spec (.of k)) := ⟨ι ≫ f⟩
  have : ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : U₁.ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : V₁.ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : SmoothOfRelativeDimension n (U₁.toScheme ↘ Spec (.of k)) := hn
  have : SmoothOfRelativeDimension m (V₁.toScheme ↘ Spec (.of k)) := hm
  let x₁ : U₁.toScheme := ⟨ι y, hyU₁⟩
  let y₁ : V₁.toScheme := ⟨y, hyV₁⟩
  have hn' := coheight_add_trdeg_eq_of_smoothOfRelativeDimension (F := U₁.toScheme) (k := k) n x₁
  have hm' := coheight_add_trdeg_eq_of_smoothOfRelativeDimension (F := V₁.toScheme) (k := k) m y₁
  have hcoX := (coheight_eq_of_isOpenImmersion U₁.ι (x := x₁)).symm
  have hcoZ := (coheight_eq_of_isOpenImmersion V₁.ι (x := y₁)).symm
  have : IsIso (U₁.ι.residueFieldMap x₁) :=
    Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks U₁.ι x₁
  have : IsIso (V₁.ι.residueFieldMap y₁) :=
    Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks V₁.ι y₁
  have htrU := U₁.ι.trdeg_residueField_eq_of_isIso_residueFieldMap (k := k) x₁
  have htrV := V₁.ι.trdeg_residueField_eq_of_isIso_residueFieldMap (k := k) y₁
  have htrι := ι.trdeg_residueField_eq_of_isIso_residueFieldMap (k := k) y
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at hdim
  have hcoh : coheight (ι y) = coheight y + card := by exact_mod_cast hdim
  rw [hcoX, htrU, show U₁.ι x₁ = ι y from rfl, hcoh] at hn'
  rw [hcoZ, htrV, show V₁.ι y₁ = y from rfl, htrι] at hm'
  have : (n : ℕ∞) = (m + card : ℕ) := by
    rw [← hn', add_right_comm, hm']; norm_cast
  exact_mod_cast this

/-- Over a perfect field, a family on a regular scheme locally of finite type is relatively
transverse if and only if it is absolutely transverse. -/
theorem SNCData.isRelativeTransverse_iff_isTransverse_of_perfectField [PerfectField k]
    (C : X.SNCData) [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)] :
    C.IsRelativeTransverse f ↔ C.IsTransverse := by
  refine ⟨fun hC ↦ ?_, fun hC J hJ ↦ ?_⟩
  · have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    have : TauCeti.AlgebraicGeometry.IsRegular X := ⟨‹_›⟩
    exact hC.isTransverse
  · have hf : Smooth f := f.smooth_of_isRegularLocalRing_stalk
    have := hC.isRegular hJ
    have hj : Smooth ((C.stratum J).subschemeι ≫ f) :=
      ((C.stratum J).subschemeι ≫ f).smooth_of_isRegularLocalRing_stalk
    refine ⟨hj, fun y ↦ ?_⟩
    obtain ⟨U₁, n, hyU₁, hn⟩ :=
      f.exists_smoothOfRelativeDimension_ι_comp_of_smooth ((C.stratum J).subschemeι y)
    obtain ⟨V₁, m, hyV₁, hm⟩ :=
      ((C.stratum J).subschemeι ≫ f).exists_smoothOfRelativeDimension_ι_comp_of_smooth y
    obtain ⟨U₂s, hU₂o, hU₂pre⟩ :=
      (C.stratum J).subschemeι.isClosedEmbedding.isInducing.isOpen_iff.mp V₁.isOpen
    let U₂ : X.Opens := ⟨U₂s, hU₂o⟩
    have hyU₂ : (C.stratum J).subschemeι y ∈ U₂ := (Set.ext_iff.mp hU₂pre y).mpr hyV₁
    have hnm := eq_add_of_field_stalk (C.stratum J).subschemeι f y hyU₁ hyV₁ hn hm
      (((SNCData.isTransverse_iff C).mp hC J hJ).right y)
    refine ⟨U₁ ⊓ U₂, n, m, ⟨hyU₁, hyU₂⟩, ?_, ?_, hnm⟩
    · rw [← X.homOfLE_ι (U := U₁ ⊓ U₂) inf_le_left, Category.assoc]
      exact IsZariskiLocalAtSource.comp hn _
    · have hle : (C.stratum J).subschemeι ⁻¹ᵁ (U₁ ⊓ U₂) ≤ V₁ := fun z hz ↦
        (Set.ext_iff.mp hU₂pre z).mp hz.right
      rw [← (C.stratum J).subscheme.homOfLE_ι hle, Category.assoc]
      exact IsZariskiLocalAtSource.comp hm _

/-- **Over a perfect field, relative and absolute strict normal crossings coincide** on regular
schemes locally of finite type. -/
theorem IdealSheafData.isRelativeStrictNormalCrossings_iff_isStrictNormalCrossings_of_perfectField
    [PerfectField k] (D : X.IdealSheafData)
    [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)] :
    D.IsRelativeStrictNormalCrossings f ↔ D.IsStrictNormalCrossings := by
  refine ⟨fun hD ↦ ?_, fun hD ↦ ?_⟩
  · have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    exact hD.isStrictNormalCrossings
  · obtain ⟨C, rfl, -, hC⟩ := IdealSheafData.isStrictNormalCrossings_iff.mp hD
    exact ⟨f.smooth_of_isRegularLocalRing_stalk, C, rfl,
      (C.isRelativeTransverse_iff_isTransverse_of_perfectField f).mpr hC⟩

end PerfectField

end AlgebraicGeometry.Scheme
