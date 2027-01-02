/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Linear
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
public import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.Topology.Algebra.Module.Equiv.Basic

/-!
# Local orientations of oriented vector spaces

An orientation `ω` of a real normed space `F` of dimension `n + 1` selects a local orientation of
`F` at the origin, a generator of `Hₙ₊₁(F, F ∖ {0}; ℤ)`
(`Orientation.localOrientation`). It is the oriented-chart generator
(`OpenPartialHomeomorph.localOrientationOfOrientedChart`) of the Euclidean model
`EuclideanSpace ℝ (ULift (Fin (n + 1)))`, carried to `F` by any continuous linear equivalence
`L : F ≃L[ℝ] EuclideanSpace ℝ (ULift (Fin (n + 1)))` together with the orientation `ω.map L` of the
model. It does not depend on the choice of `L`: two choices differ by a linear automorphism of the
model, which acts on its local homology by the sign of its determinant
(`TauCeti.singularHomologyMap_continuousLinearMap_compl_zero`), exactly as it acts on its
orientations.

The selected local orientations are natural: a continuous linear equivalence `f : F ≃L[ℝ] G`
carries the local orientation of `ω` to that of `ω.map f`
(`Orientation.localOrientation_map`), by transport (`TauCeti.LocalOrientation.map`) along the
isomorphism of pairs `(F, F ∖ {0}) ≅ (G, G ∖ {0})` it induces
(`ContinuousLinearEquiv.complZeroPairIso`). The opposite
orientation selects the opposite local orientation (`Orientation.localOrientation_neg`).
Since `Hₙ₊₁(F, F ∖ {0}; ℤ)` is a copy of `ℤ`, it has exactly two generators, so the selection is a
bijection between the two orientations of `F` and its two local orientations at the origin
(`Orientation.localOrientationEquiv`).

**Arbitrary coefficients.** The same recipe selects a local homology isomorphism
`Hₘ(F, F ∖ {0}; R) ≅ R`, `m = dim F`, for every coefficient object `R` of an abelian category with
coproducts (`Orientation.localHomologyIso`): for `m = n + 1` the map of pairs induced by any
continuous linear equivalence `L` with the model, followed by the oriented-chart isomorphism of the
model for `ω.map L` (`Orientation.localHomologyIso_eq`, which shows that `L` does not matter), and
for `m = 0` the augmentation of the point `F`, negated for the negative orientation
(`Orientation.localHomologyIso_positiveOrientation`). The opposite orientation selects the
opposite isomorphism (`Orientation.localHomologyIso_neg_hom`). The local orientation of `ω` is
defined as the preimage of `1` under the isomorphism of `ω` with integral coefficients
(`Orientation.localHomologyIso_inv_one`), so the two constructions share the choice of `L` and
the proof that it does not matter.

These are the fibrewise normalizations of the Thom class of an oriented real vector bundle: the
fibres of the bundle are identified with a model fibre by linear equivalences, an orientation of
the bundle orients every fibre, and by naturality the selected generator of a fibre does not depend
on the identification used.

## Main definitions

* `Orientation.localOrientation`: the local orientation at the origin selected by an orientation.
* `Orientation.localOrientationEquiv`: orientations correspond bijectively to local orientations
  at the origin.
* `Orientation.localHomologyIso`: the local homology isomorphism selected by an orientation,
  for every coefficient object.
* `TauCeti.orientationModule`: the integral local homology at the origin in the dimension of
  the space.
* `TauCeti.singularHomologyComplZeroIso`: the integral local homology of `F` at the origin in
  the top degree is one copy of `ℤ`.
* `TauCeti.orientationModuleBasis`: the generator of the orientation module selected by the
  identity chart, in every finite dimension.
* `TauCeti.dualOrientationModuleEquiv`: over a commutative ring `k`, evaluation at that generator
  identifies the dual orientation line `(k ⊗ o_E)^∨` with `k`.

## Main results

* `TauCeti.orientationModule.instInvertible`, `TauCeti.finrank_orientationModule`: in finite
  dimension the orientation module is invertible and has rank one, including in dimension zero.
* `Orientation.localOrientation_map`: continuous linear equivalences carry the selected local
  orientations to each other.
* `Orientation.localOrientation_neg`: reversing the orientation reverses the local orientation.
* `Orientation.localOrientation_injective`, `Orientation.localOrientation_surjective`: the
  selection is a bijection; `Orientation.localOrientation_inj` is the injectivity as an iff.
* `Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl`: in a real inner product
  space it is the oriented-chart generator of the identity chart, by comparison with the Euclidean
  model through a linear isometry
  (`LinearIsometryEquiv.localHomologyMap_localOrientationOfOrientedChart_refl`).
* `OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart`: an oriented
  chart, centred at a point and followed by a continuous linear equivalence `L`, carries the local
  orientation it selects to the local orientation selected by the transported orientation.
* `OpenPartialHomeomorph.preimage_sub_zero_subset`: the centred chart `x ↦ φ x - φ z` on the
  source of `φ` vanishes only at `z`, so it is a map of pairs into `(F, F ∖ {0})`.
* `OpenPartialHomeomorph.localHomologyMap_chart_sub_localOrientationOfOrientedChart`: the centred
  chart `x ↦ φ x - φ z` of an oriented chart `φ` carries the local orientation it selects to the
  local orientation of the model selected by the same orientation.
* `OpenPartialHomeomorph.localHomologyMap_of_eqOn_continuousLinearEquiv_comp`,
  `OpenPartialHomeomorph.localHomologyMap_transHomeomorph_continuousLinearEquiv`,
  `OpenPartialHomeomorph.localHomologyMap_localOrientationEquiv_symm_neg`: if the centred chart
  `x ↦ φ x - φ z` carries a local orientation `o` of `M` at `z` to the local orientation selected
  by `ω`, then any chart with the same source agreeing with `φ` followed by `L` there, such as
  `φ.transHomeomorph L`, carries `o` to the one selected by `ω.map L`, and `φ` carries `-o` to the
  one selected by `-ω`.
* `OpenPartialHomeomorph.exists_localHomologyMap_eq_localOrientation`: a centred chart carries
  every local orientation to the local orientation selected by some orientation of the model.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (local orientations).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 and §10 (orientations of vector spaces and the fibre normalization of the
  Thom class).
-/

public section

noncomputable section

open CategoryTheory Module TauCeti
open scoped TensorProduct

universe w v u

namespace TauCeti

variable (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral orientation module of a real normed space: its local homology at the origin
in degree `dim E`. -/
abbrev orientationModule :=
  localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({0} : Set E)
    (finrank ℝ E)

instance orientationModule.instInvertible [FiniteDimensional ℝ E] :
    Module.Invertible ℤ (orientationModule E) :=
  Module.Invertible.congr (localHomologySingletonLinearEquiv (ModuleCat.of ℤ (ULift.{w} ℤ))
    rfl ULift.moduleEquiv (0 : E)).symm

/-- The integral orientation module has rank one, also for a zero-dimensional space. -/
@[simp]
theorem finrank_orientationModule [FiniteDimensional ℝ E] :
    finrank ℤ (orientationModule E) = 1 :=
  Module.Invertible.finrank_eq_one ℤ (orientationModule E)

/-- The basis of the integral orientation module selected by the identity chart of `E`: its vector
is the class corresponding to `1` under the identification of the top local homology of `E` at
the origin with `ℤ` in the identity chart (`TauCeti.localHomologySingletonLinearEquiv`). This
includes a zero-dimensional `E`, where the orientation module is `H₀(E, ∅; ℤ)`. -/
def orientationModuleBasis [FiniteDimensional ℝ E] : Basis Unit ℤ (orientationModule E) :=
  (Basis.singleton Unit ℤ).map (localHomologySingletonLinearEquiv
    (ModuleCat.of ℤ (ULift.{w} ℤ)) rfl ULift.moduleEquiv (0 : E)).symm

/-- The vector of the basis of the orientation module selected by the identity chart corresponds
to `1` under the identification of the top local homology with `ℤ` in that chart. -/
@[simp]
theorem localHomologySingletonLinearEquiv_orientationModuleBasis [FiniteDimensional ℝ E]
    (i : Unit) :
    localHomologySingletonLinearEquiv (ModuleCat.of ℤ (ULift.{w} ℤ)) rfl ULift.moduleEquiv
      (0 : E) (orientationModuleBasis E i) = 1 := by
  simp [orientationModuleBasis]

variable (k : Type*) [CommRing k]

/-- **The pairing of the dual orientation line with the orientation line.** Over a commutative
ring `k`, evaluation at the generator `1 ⊗ g` of the scalar extension `k ⊗ o_E` of the orientation
module, for the generator `g` selected by the identity chart of `E`
(`TauCeti.orientationModuleBasis`), identifies the dual orientation line `o_E^∨` with `k`. -/
def dualOrientationModuleEquiv [FiniteDimensional ℝ E] :
    Dual k (k ⊗[ℤ] orientationModule E) ≃ₗ[k] k :=
  ((orientationModuleBasis E).baseChange k).dualBasis.equivFun.trans
    (LinearEquiv.funUnique Unit k k)

/-- The pairing of the dual orientation line with the orientation line evaluates a functional at
`1 ⊗ g`, for the generator `g` of the orientation module selected by the identity chart. -/
@[simp]
theorem dualOrientationModuleEquiv_apply [FiniteDimensional ℝ E]
    (φ : Dual k (k ⊗[ℤ] orientationModule E)) :
    dualOrientationModuleEquiv E k φ = φ (1 ⊗ₜ orientationModuleBasis E ()) := by
  simp [dualOrientationModuleEquiv]

/-- The functional of the dual orientation line corresponding to `c : k` sends the generator
`1 ⊗ g` selected by the identity chart to `c`. -/
@[simp]
theorem dualOrientationModuleEquiv_symm_apply_tmul [FiniteDimensional ℝ E] (c : k) :
    (dualOrientationModuleEquiv E k).symm c (1 ⊗ₜ orientationModuleBasis E ()) = c := by
  rw [← dualOrientationModuleEquiv_apply, LinearEquiv.apply_symm_apply]

variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The integral local homology of a real normed space `F` of dimension `n + 1` at the origin in
degree `n + 1` is one copy of `ℤ`, computed in the identity chart. -/
def singularHomologyComplZeroIso (hF : finrank ℝ F = n + 1) :
    localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) ({0} : Set F) (n + 1) ≅
      ModuleCat.of ℤ (ULift.{w} ℤ) :=
  singularHomologyComplSingletonIsoOfFinrankEq _ (OpenPartialHomeomorph.refl F)
    (Set.mem_univ (0 : F)) hF

end TauCeti

namespace Orientation

/-- The Euclidean model `EuclideanSpace ℝ (ULift (Fin (n + 1)))` of an `(n + 1)`-dimensional real
normed space in the universe `w`. -/
private abbrev Model (n : ℕ) : Type w :=
  EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))

variable {F G : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

section Coefficients

variable {C : Type u} [Category.{v} C] [Limits.HasCoproducts.{w} C] [Abelian C] (R : C)

/-- A linear automorphism `g` of the model acts on its local homology by the sign of its
determinant, and changes the orientation by the same sign: the oriented isomorphism of `ω.map g`
after `g` is that of `ω`. -/
private theorem singularHomologyMap_comp_singularHomologyComplSingletonIsoOfOrientation_map
    {n : ℕ} (g : Model.{w} n ≃L[ℝ] Model.{w} n) (ω : Orientation ℝ (Model.{w} n) (Fin (n + 1))) :
    TopPair.singularHomologyMap g.complZeroPairIso.hom R (n + 1) ≫
        (singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl _)
          (OpenPartialHomeomorph.mem_refl_source (0 : Model.{w} n)) (ω.map _ g.toLinearEquiv)
          (finrank_euclideanSpace_ulift_fin (n + 1))).hom =
      (singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl _)
        (OpenPartialHomeomorph.mem_refl_source (0 : Model.{w} n)) ω
        (finrank_euclideanSpace_ulift_fin (n + 1))).hom := by
  have hcard : Fintype.card (Fin (n + 1)) = finrank ℝ (Model.{w} n) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_ulift_fin]
  rw [g.complZeroPairIso_hom, singularHomologyMap_continuousLinearMap_compl_zero R
    (g : Model.{w} n →L[ℝ] Model.{w} n) g.mapsTo_compl_zero (n + 1)]
  have hdet : LinearMap.det (g.toLinearEquiv : Model.{w} n →ₗ[ℝ] Model.{w} n) ≠ 0 :=
    (LinearEquiv.isUnit_det' g.toLinearEquiv).ne_zero
  rcases hdet.lt_or_gt with hneg | hpos
  · rw [(ω.map_eq_neg_iff_det_neg _ hcard).2 hneg,
      singularHomologyComplSingletonIsoOfOrientation_neg_hom]
    simp [ContinuousLinearMap.det, sign_neg hneg]
  · rw [(ω.map_eq_iff_det_pos _ hcard).2 hpos]
    simp [ContinuousLinearMap.det, sign_pos hpos]


section FiniteDimensional

variable [FiniteDimensional ℝ F]

/-- The oriented local homology isomorphism of `F` at the origin, read through a continuous linear
equivalence `L` with the Euclidean model and the identity chart of the model oriented by
`ω.map L`. -/
private def localHomologyIsoVia (ω : Orientation ℝ F (Fin (n + 1)))
    (L : F ≃L[ℝ] Model.{w} n) :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomology R (n + 1) ≅ R :=
  TopPair.singularHomologyMapIso R L.complZeroPairIso (n + 1) ≪≫
    singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl _)
      (OpenPartialHomeomorph.mem_refl_source (0 : Model.{w} n)) (ω.map _ L.toLinearEquiv)
      (finrank_euclideanSpace_ulift_fin (n + 1))

omit [FiniteDimensional ℝ F] in
/-- The oriented local homology isomorphism read through `L` does not depend on `L`. -/
private theorem localHomologyIsoVia_eq (ω : Orientation ℝ F (Fin (n + 1)))
    (L L' : F ≃L[ℝ] Model.{w} n) : localHomologyIsoVia R ω L = localHomologyIsoVia R ω L' := by
  -- `L'` is `L` followed by the automorphism `g = L⁻¹ ≫ L'` of the model.
  set g := L.symm.trans L'
  have hL : L' = L.trans g := by
    ext x
    simp [g]
  have hω : ω.map _ L'.toLinearEquiv = (ω.map _ L.toLinearEquiv).map _ g.toLinearEquiv := by
    rw [hL, ← Orientation.map_trans, ContinuousLinearEquiv.trans_toLinearEquiv]
  ext : 1
  simp only [localHomologyIsoVia, Iso.trans_hom, TopPair.singularHomologyMapIso_hom]
  rw [hω, hL, ContinuousLinearEquiv.complZeroPairIso_trans, Iso.trans_hom,
    TopPair.singularHomologyMap_comp, Category.assoc,
    singularHomologyMap_comp_singularHomologyComplSingletonIsoOfOrientation_map]

/-- The augmentation isomorphism `H₀(F, F ∖ {0}; R) ≅ R` of a zero-dimensional space, a point. -/
private def localHomologyIsoZero (hF : finrank ℝ F = 0) :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomology R 0 ≅ R :=
  singularHomologyComplSingletonIsoOfFinrankEqZero R (OpenPartialHomeomorph.refl F)
    (OpenPartialHomeomorph.mem_refl_source 0) hF

open Classical in
/-- **The local homology isomorphism selected by an orientation.** An orientation `ω` of a
finite-dimensional real normed space `F` of dimension `d` identifies the local homology
`H_d(F, F ∖ {0}; R)` at the origin with `R`, for every coefficient object `R` of an abelian
category with coproducts. For `d = n + 1` it is read through any continuous linear equivalence `L`
with the Euclidean model `EuclideanSpace ℝ (ULift (Fin (n + 1)))`, as the oriented-chart
isomorphism of the identity chart of the model for `ω.map L`; it does not depend on `L`
(`Orientation.localHomologyIso_eq`). For `d = 0` it is the augmentation of the point `F`, negated
(composed with `-𝟙 R`) for the negative orientation. -/
def localHomologyIso {d : ℕ} (ω : Orientation ℝ F (Fin d)) (hF : finrank ℝ F = d) :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomology R d ≅ R :=
  match d, ω, hF with
  | 0, ω, hF =>
    if ω = positiveOrientation then localHomologyIsoZero R hF
    else localHomologyIsoZero R hF ≪≫ { hom := -𝟙 R, inv := -𝟙 R }
  | n + 1, ω, hF =>
    localHomologyIsoVia R ω
      (ContinuousLinearEquiv.ofFinrankEq (hF.trans (finrank_euclideanSpace_ulift_fin (n + 1)).symm))

/-- **The oriented local homology isomorphism through any linear chart.** For `F` of dimension
`n + 1` and any continuous linear equivalence `L` with the Euclidean model, the isomorphism
selected by `ω` is the map of pairs induced by `L` followed by the oriented-chart isomorphism of
the identity chart of the model for the orientation `ω.map L`. -/
theorem localHomologyIso_eq (ω : Orientation ℝ F (Fin (n + 1)))
    (hF : finrank ℝ F = n + 1) (L : F ≃L[ℝ] EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) :
    localHomologyIso R ω hF =
      TopPair.singularHomologyMapIso R L.complZeroPairIso (n + 1) ≪≫
        singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl _)
          (OpenPartialHomeomorph.mem_refl_source _) (ω.map _ L.toLinearEquiv)
          (finrank_euclideanSpace_ulift_fin (n + 1)) :=
  localHomologyIsoVia_eq R ω _ L

/-- **The opposite orientation selects the opposite isomorphism**, in every dimension. -/
theorem localHomologyIso_neg_hom {d : ℕ} (ω : Orientation ℝ F (Fin d)) (hF : finrank ℝ F = d) :
    (localHomologyIso R (-ω) hF).hom = -(localHomologyIso R ω hF).hom := by
  match d, ω, hF with
  | 0, ω, hF =>
    have hcard : Nat.card (Fin 0) = finrank ℝ F := by simp [hF]
    have hne : -(positiveOrientation : Orientation ℝ F (Fin 0)) ≠ positiveOrientation :=
      (Module.Ray.ne_neg_self _).symm
    rcases ω.eq_or_eq_neg positiveOrientation hcard with rfl | rfl
    · simp [localHomologyIso, hne]
    · rw [neg_neg (positiveOrientation : Orientation ℝ F (Fin 0))]
      simp [localHomologyIso, hne]
  | n + 1, ω, hF =>
    simp only [localHomologyIso, localHomologyIsoVia, Iso.trans_hom, Orientation.map_neg,
      singularHomologyComplSingletonIsoOfOrientation_neg_hom, Preadditive.comp_neg]

/-- In dimension `0` the positive orientation selects the augmentation isomorphism of the point
`F`, which sends the class of the point to `1`. -/
theorem localHomologyIso_positiveOrientation (hF : finrank ℝ F = 0) :
    localHomologyIso R positiveOrientation hF =
      singularHomologyComplSingletonIsoOfFinrankEqZero R (OpenPartialHomeomorph.refl F)
        (OpenPartialHomeomorph.mem_refl_source 0) hF := by
  simp [localHomologyIso, localHomologyIsoZero]

/-- The opposite orientation selects the opposite inverse isomorphism. -/
theorem localHomologyIso_neg_inv {d : ℕ} (ω : Orientation ℝ F (Fin d)) (hF : finrank ℝ F = d) :
    (localHomologyIso R (-ω) hF).inv = -(localHomologyIso R ω hF).inv := by
  rw [← cancel_mono (localHomologyIso R (-ω) hF).hom, Iso.inv_hom_id,
    localHomologyIso_neg_hom, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
    Iso.inv_hom_id]

end FiniteDimensional

end Coefficients

/-- **The local orientation selected by an orientation.** An orientation `ω` of a real normed
space `F` of dimension `n + 1` selects the generator of `Hₙ₊₁(F, F ∖ {0}; ℤ)` that the integral
local homology isomorphism of `ω` (`Orientation.localHomologyIso`) sends to `1`: the
oriented-chart generator (`OpenPartialHomeomorph.localOrientationOfOrientedChart`) of the model
`EuclideanSpace ℝ (ULift (Fin (n + 1)))`, oriented by `ω.map L`, carried to `F` along any
continuous linear equivalence `L` from `F` to the model (`Orientation.localHomologyIso_eq`). -/
def localOrientation (ω : Orientation ℝ F (Fin (n + 1))) (hF : finrank ℝ F = n + 1) :
    LocalOrientation F 0 (n + 1) :=
  haveI := FiniteDimensional.of_finrank_eq_succ hF
  ⟨(localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) ω hF).inv 1, isLocalOrientation_inv_one _⟩

/-- **With integral coefficients, the isomorphism selected by `ω` sends the local orientation
selected by `ω` to `1`.** -/
theorem localHomologyIso_inv_one [FiniteDimensional ℝ F] (ω : Orientation ℝ F (Fin (n + 1)))
    (hF : finrank ℝ F = n + 1) :
    (localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) ω hF).inv 1 = (ω.localOrientation hF).val :=
  -- This is the definition of `Orientation.localOrientation`.
  (rfl)

/-- On the Euclidean model `EuclideanSpace ℝ (ULift (Fin (n + 1)))`, the local orientation
selected by `ω` is the oriented-chart generator of the identity chart. -/
private theorem localOrientation_euclideanSpace
    (ω : Orientation ℝ (EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) (Fin (n + 1)))
    (hE : finrank ℝ (EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) = n + 1) :
    ω.localOrientation hE = (OpenPartialHomeomorph.refl _).localOrientationOfOrientedChart
      (OpenPartialHomeomorph.mem_refl_source _) ω hE := by
  have hω : ω.map _ (ContinuousLinearEquiv.refl ℝ (Model.{w} n)).toLinearEquiv = ω := by
    have hrefl : (ContinuousLinearEquiv.refl ℝ (Model.{w} n)).toLinearEquiv =
        LinearEquiv.refl ℝ _ := by
      ext x
      simp
    rw [hrefl, Orientation.map_refl, Equiv.refl_apply]
  apply Subtype.ext
  -- Read the local orientation through the identity of the model, whose map of pairs is the
  -- identity.
  rw [← localHomologyIso_inv_one, localHomologyIso_eq _ ω hE (ContinuousLinearEquiv.refl ℝ _), hω]
  simp [ContinuousLinearEquiv.complZeroPairIso_refl,
    OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]

/-- **Naturality of the selected local orientations.** A continuous linear equivalence
`f : F ≃L[ℝ] G` carries the local orientation selected by `ω` to the local orientation selected by
the transported orientation `ω.map f`. -/
theorem localOrientation_map (f : F ≃L[ℝ] G) (ω : Orientation ℝ F (Fin (n + 1)))
    (hF : finrank ℝ F = n + 1) (hG : finrank ℝ G = n + 1) :
    (ω.map _ f.toLinearEquiv).localOrientation hG =
      (ω.localOrientation hF).map f.complZeroPairIso := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  have := FiniteDimensional.of_finrank_eq_succ hG
  let L : F ≃L[ℝ] (Model.{w} n) :=
    ContinuousLinearEquiv.ofFinrankEq (hF.trans (finrank_euclideanSpace_ulift_fin (n + 1)).symm)
  -- Read both local orientations through `L`, and through `f⁻¹ ≫ L` on `G`.
  have hω : (ω.map _ f.toLinearEquiv).map _ (f.symm.trans L).toLinearEquiv =
      ω.map _ L.toLinearEquiv := by
    have hL : f.toLinearEquiv.trans (f.symm.trans L).toLinearEquiv = L.toLinearEquiv := by
      ext x
      simp
    rw [← Orientation.map_trans, hL]
  apply Subtype.ext
  rw [LocalOrientation.coe_map, ← localHomologyIso_inv_one, ← localHomologyIso_inv_one,
    localHomologyIso_eq _ _ hG (f.symm.trans L), localHomologyIso_eq _ ω hF L, hω,
    ContinuousLinearEquiv.complZeroPairIso_trans]
  simp only [Iso.trans_inv, TopPair.singularHomologyMapIso_inv, Iso.symm_inv,
    ContinuousLinearEquiv.complZeroPairIso_symm, TopPair.singularHomologyMap_comp,
    ConcreteCategory.comp_apply]

/-- A continuous linear equivalence preserving an orientation carries its selected
local homology generator to the generator of the target, in every dimension. -/
theorem singularHomologyMap_complZeroPairIso_inv_of_orientation {F G : Type w}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {d : ℕ} (ω : Orientation ℝ F (Fin d)) (ω' : Orientation ℝ G (Fin d))
    (hF : finrank ℝ F = d) (hG : finrank ℝ G = d) (f : F ≃L[ℝ] G)
    (hω : ω.map _ f.toLinearEquiv = ω') :
    (TopPair.singularHomologyMap f.complZeroPairIso.hom
      (ModuleCat.of ℤ (ULift.{w} ℤ)) d).hom
      ((Orientation.localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) ω hF).inv 1) =
      (Orientation.localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) ω' hG).inv 1 := by
  cases d with
  | succ d =>
    have h := Orientation.localOrientation_map f ω hF hG
    rw [hω] at h
    have hh := congrArg Subtype.val h.symm
    rw [LocalOrientation.coe_map] at hh
    rw [Orientation.localHomologyIso_inv_one, Orientation.localHomologyIso_inv_one]
    exact hh
  | zero =>
    have hpos :
        (TopPair.singularHomologyMap f.complZeroPairIso.hom
          (ModuleCat.of ℤ (ULift.{w} ℤ)) 0).hom
          ((Orientation.localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ))
            (positiveOrientation : Orientation ℝ F (Fin 0)) hF).inv 1) =
          (Orientation.localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ))
            (positiveOrientation : Orientation ℝ G (Fin 0)) hG).inv 1 := by
      rw [Orientation.localHomologyIso_positiveOrientation,
        Orientation.localHomologyIso_positiveOrientation,
        singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass_apply,
        singularHomologyComplSingletonIsoOfFinrankEqZero_inv_eq_localHomologyPointClass_apply]
      rw [ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap]
      simpa using localHomologyPointClass_map_apply (ModuleCat.of ℤ (ULift.{w} ℤ))
        (ContinuousMap.ofClass (f : F →L[ℝ] G)) (S := {0}) (T := {0})
        (fun x hx ↦ f.map_eq_zero_iff.1 (show f x = 0 from hx)) (0 : F) 1
    rcases Orientation.eq_or_eq_neg_of_isEmpty ω with h | h
    · subst ω
      rw [Orientation.map_positiveOrientation_of_isEmpty] at hω
      subst ω'
      exact hpos
    · subst ω
      rw [Orientation.map_neg, Orientation.map_positiveOrientation_of_isEmpty] at hω
      subst ω'
      rw [Orientation.localHomologyIso_neg_inv, Orientation.localHomologyIso_neg_inv]
      simpa using congrArg Neg.neg hpos

/-- Reversing an orientation reverses the local orientation it selects. -/
@[simp]
theorem localOrientation_neg (ω : Orientation ℝ F (Fin (n + 1))) (hF : finrank ℝ F = n + 1) :
    (-ω).localOrientation hF = -ω.localOrientation hF := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  apply Subtype.ext
  rw [LocalOrientation.coe_neg, ← localHomologyIso_inv_one, ← localHomologyIso_inv_one,
    localHomologyIso_neg_inv]
  simp only [ModuleCat.hom_neg, LinearMap.neg_apply]

/-- Distinct orientations select distinct local orientations. -/
theorem localOrientation_injective (hF : finrank ℝ F = n + 1) :
    Function.Injective fun ω : Orientation ℝ F (Fin (n + 1)) ↦ ω.localOrientation hF := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  intro ω ω' h
  simp only at h
  rcases ω.eq_or_eq_neg ω' (by rw [Nat.card_fin, hF]) with h' | h'
  · exact h'
  · rw [h', localOrientation_neg] at h
    exact absurd (congrArg Subtype.val h)
      ((ω'.localOrientation hF).property.neg_ne (singularHomologyComplZeroIso hF))

/-- Two orientations select the same local orientation exactly when they are equal. -/
@[simp]
theorem localOrientation_inj {ω ω' : Orientation ℝ F (Fin (n + 1))} (hF : finrank ℝ F = n + 1) :
    ω.localOrientation hF = ω'.localOrientation hF ↔ ω = ω' :=
  (localOrientation_injective hF).eq_iff

/-- Every local orientation of `F` at the origin is selected by an orientation of `F`. -/
theorem localOrientation_surjective (hF : finrank ℝ F = n + 1) :
    Function.Surjective fun ω : Orientation ℝ F (Fin (n + 1)) ↦ ω.localOrientation hF := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  intro z
  let ω : Orientation ℝ F (Fin (n + 1)) := (Module.finBasisOfFinrankEq ℝ F hF).orientation
  rcases LocalOrientation.eq_or_eq_neg (singularHomologyComplZeroIso hF) z (ω.localOrientation hF)
    with h | h
  · exact ⟨ω, h.symm⟩
  · exact ⟨-ω, by simp [h]⟩

/-- **Orientations and local orientations of a vector space.** For a real normed space `F` of
dimension `n + 1`, `Orientation.localOrientation` is a bijection between the orientations of `F`
and the generators of `Hₙ₊₁(F, F ∖ {0}; ℤ)`. -/
def localOrientationEquiv (hF : finrank ℝ F = n + 1) :
    Orientation ℝ F (Fin (n + 1)) ≃ LocalOrientation F 0 (n + 1) :=
  Equiv.ofBijective _ ⟨localOrientation_injective hF, localOrientation_surjective hF⟩

@[simp]
theorem localOrientationEquiv_apply (hF : finrank ℝ F = n + 1)
    (ω : Orientation ℝ F (Fin (n + 1))) :
    localOrientationEquiv hF ω = ω.localOrientation hF :=
  (rfl)

@[simp]
theorem localOrientation_localOrientationEquiv_symm (hF : finrank ℝ F = n + 1)
    (z : LocalOrientation F 0 (n + 1)) :
    ((localOrientationEquiv hF).symm z).localOrientation hF = z :=
  (localOrientationEquiv hF).apply_symm_apply z

@[simp]
theorem localOrientationEquiv_symm_localOrientation (hF : finrank ℝ F = n + 1)
    (ω : Orientation ℝ F (Fin (n + 1))) :
    (localOrientationEquiv hF).symm (ω.localOrientation hF) = ω :=
  (localOrientationEquiv hF).symm_apply_apply ω

end Orientation

namespace TauCeti

section InnerProduct

variable {X Y : Type w} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {n : ℕ}

/-- A linear isometry carries the local orientation at the origin selected by `ν` in the identity
chart to the one selected by the transported orientation in the identity chart: both are read
through the connecting morphism, radial projection, and the sphere generators, which the isometry
preserves. -/
theorem _root_.LinearIsometryEquiv.localHomologyMap_localOrientationOfOrientedChart_refl
    (f : X ≃ₗᵢ[ℝ] Y) (ν : Orientation ℝ X (Fin (n + 1))) (hX : finrank ℝ X = n + 1)
    (hY : finrank ℝ Y = n + 1)
    (h : (⟨f, f.continuous⟩ : C(X, Y)) ⁻¹' {0} ⊆ {0}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (⟨f, f.continuous⟩ : C(X, Y)) h (n + 1)
        ((OpenPartialHomeomorph.refl X).localOrientationOfOrientedChart
          (OpenPartialHomeomorph.mem_refl_source _) ν hX).val =
      ((OpenPartialHomeomorph.refl Y).localOrientationOfOrientedChart
        (OpenPartialHomeomorph.mem_refl_source _)
        (ν.map _ f.toLinearEquiv) hY).val := by
  set R := ModuleCat.of ℤ (ULift.{w} ℤ)
  let eX := singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl X)
    (OpenPartialHomeomorph.mem_refl_source 0) ν hX
  let eY := singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl Y)
    (OpenPartialHomeomorph.mem_refl_source 0) (ν.map _ f.toLinearEquiv) hY
  -- Radial projection onto the unit spheres commutes with the isometry.
  have hsq : TopPair.Hom.snd (TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of Y)
        (TopCat.ofHom (⟨f, f.continuous⟩ : C(X, Y))) (B := {0}ᶜ) (B' := {0}ᶜ)
        ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 h))) ≫
      TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : Y)).toFun =
      TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : X)).toFun ≫
        TopCat.ofHom ⟨f.toLinearIsometry.unitSphereMap,
          f.toLinearIsometry.continuous_unitSphereMap⟩ := by
    exact f.snd_ofSubsetMap_comp_complSingletonHomotopyEquivSphere 0 0 f.map_zero
  have key : localHomologyMap R (⟨f, f.continuous⟩ : C(X, Y)) h (n + 1) ≫ eY.hom = eX.hom := by
    simp only [eX, eY, singularHomologyComplSingletonIsoOfOrientation_refl_hom]
    rw [localHomologyMap_def, ← TopPair.reducedSingularHomologyδ_naturality_assoc]
    congr 1
    -- The composite is only type-correct after unfolding the subspace of the pair.
    erw [← Functor.map_comp_assoc, hsq, Functor.map_comp_assoc]
    exact congrArg _ (reducedSingularHomologySphereIsoOfOrientation_hom_naturality R ν
      (ν.map _ f.toLinearEquiv) f rfl hX)
  rw [OpenPartialHomeomorph.coe_localOrientationOfOrientedChart,
    OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
  apply (ConcreteCategory.bijective_of_isIso eY.hom).1
  rw [← ConcreteCategory.comp_apply, key]
  exact (eX.inv_hom_id_apply 1).trans (eY.inv_hom_id_apply 1).symm

end InnerProduct

end TauCeti

namespace Orientation

variable {X : Type w} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {n : ℕ}

/-- **The local orientation of an orientation in the identity chart.** In a real inner product
space `X` of dimension `n + 1`, the local orientation at the origin selected by an orientation `ν`
(`Orientation.localOrientation`) is the one selected by `ν` in the identity chart of `X`. -/
theorem localOrientation_eq_localOrientationOfOrientedChart_refl
    (ν : Orientation ℝ X (Fin (n + 1))) (hX : finrank ℝ X = n + 1) :
    ν.localOrientation hX = (OpenPartialHomeomorph.refl X).localOrientationOfOrientedChart
      (OpenPartialHomeomorph.mem_refl_source _) ν hX := by
  have := FiniteDimensional.of_finrank_eq_succ hX
  -- Compare both with the Euclidean model through a linear isometry.
  let f : X ≃ₗᵢ[ℝ] Model.{w} n :=
    ((stdOrthonormalBasis ℝ X).reindex ((finCongr hX).trans Equiv.ulift.symm)).repr
  have hM : finrank ℝ (Model.{w} n) = n + 1 := finrank_euclideanSpace_ulift_fin (n + 1)
  have hmap := localOrientation_map f.toContinuousLinearEquiv ν hX hM
  rw [localOrientation_euclideanSpace] at hmap
  apply Subtype.ext
  apply (ConcreteCategory.bijective_of_isIso (TopPair.singularHomologyMap
    f.toContinuousLinearEquiv.complZeroPairIso.hom (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1))).1
  rw [← LocalOrientation.coe_map, ← hmap,
    ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap]
  exact (f.localHomologyMap_localOrientationOfOrientedChart_refl ν hX hM
    (fun x hx ↦ by simpa using hx)).symm

end Orientation

namespace TauCeti

section Chart

variable {M X F : Type w} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- **An oriented chart, followed by a linear equivalence, reads the local orientation it selects
as the local orientation of the transported orientation.** Let `φ` be a chart of `M` with values in
a real inner product space `X`, `ν` an orientation of `X`, and `L : X ≃L[ℝ] F` a linear
equivalence. The map `x ↦ L (φ x - φ z)` on the source of `φ` carries the local orientation of `M`
at `z` selected by `ν` in `φ`, read in the source through excision, to the local orientation of `F`
at the origin selected by the transported orientation `ν.map L`. -/
theorem _root_.OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart
    (φ : OpenPartialHomeomorph M X) {z : M} (hz : z ∈ φ.source) (L : X ≃L[ℝ] F)
    (ν : Orientation ℝ X (Fin (n + 1))) (hX : finrank ℝ X = n + 1) (hF : finrank ℝ F = n + 1)
    (h : ((ContinuousMap.ofClass (L : X →L[ℝ] F)).comp
      ((⟨fun y ↦ y - φ z, by fun_prop⟩ : C(X, X)).comp φ.sourceRestrict)) ⁻¹' {0} ⊆ {⟨z, hz⟩}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        ((ContinuousMap.ofClass (L : X →L[ℝ] F)).comp
          ((⟨fun y ↦ y - φ z, by fun_prop⟩ : C(X, X)).comp φ.sourceRestrict))
        (S := {⟨z, hz⟩}) (T := {0}) h (n + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ (n + 1)).symm
          (φ.localOrientationOfOrientedChart hz ν hX)).val =
      ((ν.map _ L.toLinearEquiv).localOrientation hF).val := by
  set Z := ModuleCat.of ℤ (ULift.{w} ℤ)
  set c := ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ (n + 1)).symm
    (φ.localOrientationOfOrientedChart hz ν hX)).val
  -- Factor the canonical map into the restricted chart, the centering translation, and `L`.
  set sR := φ.sourceRestrict
  let T : C(X, X) := ⟨fun y ↦ y - φ z, by fun_prop⟩
  let Lc : C(X, F) := (ContinuousMap.ofClass (L : X →L[ℝ] F))
  have hsR : sR ⁻¹' {φ z} ⊆ {⟨z, hz⟩} := fun x hx ↦ Subtype.ext (φ.sourceRestrict_preimage hz hx)
  have hT : T ⁻¹' {0} ⊆ {φ z} := fun y hy ↦ sub_eq_zero.1 hy
  have hL : Lc ⁻¹' {0} ⊆ {0} := fun y hy ↦ by simpa [Lc] using hy
  have hcomp : localHomologyMap Z (Lc.comp (T.comp sR)) h (n + 1) =
      localHomologyMap Z sR hsR (n + 1) ≫
      localHomologyMap Z T hT (n + 1) ≫ localHomologyMap Z Lc hL (n + 1) := by
    rw [localHomologyMap_comp, localHomologyMap_comp,
      localHomologyMap_congr Z (ContinuousMap.comp_assoc Lc T sR).symm]
  -- The restricted chart carries `c` to the local orientation of `X` at `φ z` selected by `ν` in
  -- the identity chart.
  have hA := φ.localHomologyMap_sourceRestrict_localOrientationOfOrientedChart hz ν hX hsR
  -- The translation carries it to the local orientation at the origin, which `L` carries to the
  -- local orientation selected by `ν.map L`.
  have hB := localHomologyMap_translate_localOrientationOfOrientedChart_refl
    (OpenPartialHomeomorph.mem_refl_source (φ z)) (OpenPartialHomeomorph.mem_refl_source 0)
    (by simpa only [zero_add] using hT) ν hX
  simp only [zero_add] at hB
  have hC : localHomologyMap Z Lc hL (n + 1)
      ((OpenPartialHomeomorph.refl X).localOrientationOfOrientedChart
        (OpenPartialHomeomorph.mem_refl_source 0) ν hX).val =
      ((ν.map _ L.toLinearEquiv).localOrientation hF).val := by
    rw [Orientation.localOrientation_map L ν hX hF, LocalOrientation.coe_map,
      ← Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl,
      ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap]
  rw [hcomp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hA, hB, hC]

end Chart

section ChartCentring

variable {M F : Type*} [TopologicalSpace M] [NormedAddCommGroup F]

/-- The chart `φ` on its source, translated so that `φ z` goes to the origin, vanishes only at
`z`, so it is a map of pairs into `(F, F ∖ {0})`. -/
theorem _root_.OpenPartialHomeomorph.preimage_sub_zero_subset (φ : OpenPartialHomeomorph M F)
    {z : M} (hz : z ∈ φ.source) :
    (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
      C(φ.source, F)) ⁻¹' {0} ⊆ {⟨z, hz⟩} := fun x hx ↦
  Subtype.ext (φ.injOn x.property hz (sub_eq_zero.1 hx))

end ChartCentring

section OrientedChartCentring

variable {M X : Type w} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] {n : ℕ}

/-- **An oriented chart, centred at a point, reads the local orientation it selects as the local
orientation of its model.** Let `φ` be a chart of `M` with values in a real inner product space `X`
and `ν` an orientation of `X`. The centred chart `x ↦ φ x - φ z` on the source of `φ` carries the
local orientation of `M` at `z` selected by `ν` in `φ`, read in the source through excision, to the
local orientation of `X` at the origin selected by `ν`. This is
`OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart` for the identity of
`X`. -/
theorem _root_.OpenPartialHomeomorph.localHomologyMap_chart_sub_localOrientationOfOrientedChart
    (φ : OpenPartialHomeomorph M X) {z : M} (hz : z ∈ φ.source)
    (ν : Orientation ℝ X (Fin (n + 1))) (hX : finrank ℝ X = n + 1) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, X)) (S := {⟨z, hz⟩}) (T := {0})
        (φ.preimage_sub_zero_subset hz) (n + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ (n + 1)).symm
          (φ.localOrientationOfOrientedChart hz ν hX)).val =
      (ν.localOrientation hX).val := by
  have hσ : ((ContinuousMap.ofClass (ContinuousLinearEquiv.refl ℝ X : X →L[ℝ] X)).comp
      ((⟨fun y ↦ y - φ z, by fun_prop⟩ : C(X, X)).comp φ.sourceRestrict)) =
      (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
        C(φ.source, X)) :=
    ContinuousMap.ext fun x ↦ congrArg (· - φ z) (φ.sourceRestrict_apply x)
  have h := φ.localHomologyMap_chart_localOrientationOfOrientedChart hz
    (ContinuousLinearEquiv.refl ℝ X) ν hX hX (hσ ▸ φ.preimage_sub_zero_subset hz)
  simpa only [hσ, ContinuousLinearEquiv.toLinearEquiv_refl, Orientation.map_refl,
    Equiv.refl_apply] using h

end OrientedChartCentring

section ChartTransport

variable {M F G : Type w} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

/-- **A chart agreeing with another chart followed by a linear equivalence transports the
orientation it is compatible with.** Let `φ` be a chart of `M` with values in `F`, `o` a local
orientation of `M` at `z`, and `ω` an orientation of `F`, such that the centred chart
`x ↦ φ x - φ z` on the source of `φ` carries `o`, read in the source through excision, to the local
orientation of `F` at the origin selected by `ω`. Let `L : F ≃L[ℝ] G` be a continuous linear
equivalence and `ψ` a chart with the same source as `φ` that agrees with `L ∘ φ` there. Then the
centred chart of `ψ` carries `o` to the local orientation selected by the transported orientation
`ω.map L`. -/
theorem _root_.OpenPartialHomeomorph.localHomologyMap_of_eqOn_continuousLinearEquiv_comp
    (φ : OpenPartialHomeomorph M F) {z : M} (hz : z ∈ φ.source) (L : F ≃L[ℝ] G)
    (o : LocalOrientation M z (n + 1)) (ω : Orientation ℝ F (Fin (n + 1)))
    (hF : finrank ℝ F = n + 1) (hG : finrank ℝ G = n + 1)
    (hφ : localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, F)) (S := {⟨z, hz⟩}) (T := {0})
        (φ.preimage_sub_zero_subset hz) (n + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩
          (n + 1)).symm o).val =
      (ω.localOrientation hF).val)
    (ψ : OpenPartialHomeomorph M G) (hsrc : ψ.source = φ.source)
    (hψ : ∀ x ∈ φ.source, ψ x = L (φ x)) (hz' : z ∈ ψ.source) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (⟨fun x : ψ.source ↦ ψ x - ψ z, ψ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(ψ.source, G)) (S := {⟨z, hz'⟩}) (T := {0})
        (ψ.preimage_sub_zero_subset hz') (n + 1)
        ((ψ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz'⟩
          (n + 1)).symm o).val =
      ((ω.map _ L.toLinearEquiv).localOrientation hG).val := by
  let Lc : C(F, G) := ContinuousMap.ofClass (L : F →L[ℝ] G)
  have hL : Lc ⁻¹' {0} ⊆ {0} := fun y hy ↦ by simpa [Lc] using hy
  have hcomp := localHomologyMap_comp (ModuleCat.of ℤ (ULift.{w} ℤ))
    (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
      C(φ.source, F)) Lc (S := {⟨z, hz⟩}) (T := {0}) (W := {0})
    (φ.preimage_sub_zero_subset hz) hL (n + 1)
  have key := congrArg (localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) Lc hL (n + 1)) hφ
  rw [← ConcreteCategory.comp_apply, hcomp,
    ← ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap,
    ← LocalOrientation.coe_map, ← Orientation.localOrientation_map _ _ hF hG] at key
  -- Substitute `φ.source` for the source of `ψ`, so that `key` and the goal live on the same
  -- subspace.
  obtain ⟨⟨⟨_, _, _, _⟩, _, _⟩, _, _⟩ := ψ
  subst hsrc
  -- The two centred charts differ only in the order of `L` and the subtraction.
  convert key using 4
  refine ContinuousMap.ext fun x ↦ ?_
  exact (congrArg₂ (· - ·) (hψ _ x.property) (hψ _ hz)).trans (map_sub L _ _).symm

/-- **Composing a chart with a linear equivalence transports the orientation it is compatible
with.** Let `φ` be a chart of `M` with values in `F`, `o` a local orientation of `M` at `z`, and
`ω` an orientation of `F`, such that the centred chart `x ↦ φ x - φ z` on the source of `φ` carries
`o`, read in the source through excision, to the local orientation of `F` at the origin selected by
`ω`. Then for a continuous linear equivalence `L : F ≃L[ℝ] G`, the centred chart of `φ` followed by
`L` carries `o` to the local orientation selected by the transported orientation `ω.map L`. -/
theorem _root_.OpenPartialHomeomorph.localHomologyMap_transHomeomorph_continuousLinearEquiv
    (φ : OpenPartialHomeomorph M F) {z : M} (hz : z ∈ φ.source) (L : F ≃L[ℝ] G)
    (o : LocalOrientation M z (n + 1)) (ω : Orientation ℝ F (Fin (n + 1)))
    (hF : finrank ℝ F = n + 1) (hG : finrank ℝ G = n + 1)
    (hφ : localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, F)) (S := {⟨z, hz⟩}) (T := {0})
        (φ.preimage_sub_zero_subset hz) (n + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩
          (n + 1)).symm o).val =
      (ω.localOrientation hF).val)
    (hz' : z ∈ (φ.transHomeomorph L.toHomeomorph).source) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (⟨fun x : (φ.transHomeomorph L.toHomeomorph).source ↦
            φ.transHomeomorph L.toHomeomorph x - φ.transHomeomorph L.toHomeomorph z,
          (φ.transHomeomorph L.toHomeomorph).continuousOn.domRestrict.sub continuous_const⟩ :
          C((φ.transHomeomorph L.toHomeomorph).source, G)) (S := {⟨z, hz'⟩}) (T := {0})
        ((φ.transHomeomorph L.toHomeomorph).preimage_sub_zero_subset hz') (n + 1)
        (((φ.transHomeomorph L.toHomeomorph).open_source.isOpenEmbedding_subtypeVal
          |>.localOrientationEquiv ⟨z, hz'⟩ (n + 1)).symm o).val =
      ((ω.map _ L.toLinearEquiv).localOrientation hG).val :=
  φ.localHomologyMap_of_eqOn_continuousLinearEquiv_comp hz L o ω hF hG hφ _
    (φ.transHomeomorph_source _) (fun _ _ ↦ rfl) hz'

/-- **Reversing both orientations preserves the compatibility of a chart.** If the centred chart
`x ↦ φ x - φ z` on the source of `φ` carries the local orientation `o` of `M` at `z`, read in the
source through excision, to the local orientation of `F` at the origin selected by `ω`, then it
carries `-o` to the local orientation selected by `-ω`. -/
theorem _root_.OpenPartialHomeomorph.localHomologyMap_localOrientationEquiv_symm_neg
    (φ : OpenPartialHomeomorph M F) {z : M} (hz : z ∈ φ.source)
    (o : LocalOrientation M z (n + 1)) (ω : Orientation ℝ F (Fin (n + 1)))
    (hF : finrank ℝ F = n + 1)
    (hφ : localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, F)) (S := {⟨z, hz⟩}) (T := {0})
        (φ.preimage_sub_zero_subset hz) (n + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩
          (n + 1)).symm o).val =
      (ω.localOrientation hF).val) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, F)) (S := {⟨z, hz⟩}) (T := {0})
        (φ.preimage_sub_zero_subset hz) (n + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩
          (n + 1)).symm (-o)).val =
      ((-ω).localOrientation hF).val := by
  have h : (φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩
      (n + 1)).symm (-o) =
      -(φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ (n + 1)).symm o := by
    rw [Equiv.symm_apply_eq, Topology.IsOpenEmbedding.localOrientationEquiv_neg,
      Equiv.apply_symm_apply]
  rw [h, LocalOrientation.coe_neg, map_neg, hφ, Orientation.localOrientation_neg,
    LocalOrientation.coe_neg]

/-- **A centred chart carries local orientations to oriented ones.** Let `φ` be a chart of `M` with
values in a real vector space `F` of dimension `n + 1`, and `o` a local orientation of `M` at a
point `z` of its source. The centred chart `x ↦ φ x - φ z` on the source of `φ`, an open embedding
into `F`, carries `o`, read in the source through excision, to the local orientation of `F` at the
origin selected by some orientation `ω` of `F`. -/
theorem _root_.OpenPartialHomeomorph.exists_localHomologyMap_eq_localOrientation
    (φ : OpenPartialHomeomorph M F) {z : M} (hz : z ∈ φ.source)
    (o : LocalOrientation M z (n + 1)) (hF : finrank ℝ F = n + 1) :
    ∃ ω : Orientation ℝ F (Fin (n + 1)),
      localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
          (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
            C(φ.source, F)) (S := {⟨z, hz⟩}) (T := {0})
          (φ.preimage_sub_zero_subset hz) (n + 1)
          ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩
            (n + 1)).symm o).val =
        (ω.localOrientation hF).val := by
  set g : C(φ.source, F) :=
    ⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩
  -- The centred chart is an open embedding of the source of `φ` whose image contains `0`.
  have hg : Topology.IsOpenEmbedding g :=
    (Homeomorph.subRight (φ z)).isOpenEmbedding.comp φ.isOpenEmbedding_restrict
  have hpre : g ⁻¹' {0} = {⟨z, hz⟩} :=
    Set.Subset.antisymm (φ.preimage_sub_zero_subset hz)
      (Set.singleton_subset_iff.2 (sub_self (φ z)))
  have hrange : ({0} : Set F) ⊆ Set.range g :=
    Set.singleton_subset_iff.2 ⟨⟨z, hz⟩, sub_self (φ z)⟩
  have := isIso_localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) g hg hpre isClosed_singleton
    hrange (n + 1)
  -- So it carries a local orientation to a local orientation, which an orientation selects.
  obtain ⟨ω, hω⟩ := Orientation.localOrientation_surjective hF
    (⟨_, ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩
      (n + 1)).symm o).property.map
      (asIso (localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) g hpre.subset (n + 1)))⟩ :
      LocalOrientation F (0 : F) (n + 1))
  exact ⟨ω, (congrArg Subtype.val hω).symm⟩

end ChartTransport

end TauCeti
