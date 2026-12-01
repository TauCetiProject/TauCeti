/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.RestrictedLocalization
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Archimedean
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Local
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
public import TauCeti.Topology.Algebra.RestrictedProduct.Pairing
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Finiteness
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Annihilator
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Orthogonality
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Reciprocity

/-!
# The global duality pairing for an isogeny and its dual

Let `φ : E₁ → E₂` be an isogeny of elliptic curves over a number field `K`, of degree `n`, with
dual `φ̂`. At every place `v` of `K`, finite or infinite, the local Tate pairing

`H¹(K_v, E₁[φ]) × H¹(K_v, E₂[φ̂]) → ℤ/n`

(`TauCeti.Isogeny.placeTateKerWeilPairing`) is perfect, and the local Kummer condition
`H¹_φ(K_v)` is the exact annihilator of `H¹_φ̂(K_v)`. Write

`P¹(E₁[φ]) = Πʳ_v [H¹(K_v, E₁[φ]), H¹_φ(K_v)]`,   `P¹(E₂[φ̂]) = Πʳ_v [H¹(K_v, E₂[φ̂]), H¹_φ̂(K_v)]`

for the restricted products over all places, the targets of the localisation maps of global
cohomology (`TauCeti.Isogeny.restrictedKerLocalization` and
`TauCeti.Isogeny.restrictedDualKerLocalization`). Summing the local pairings over all places gives
the global pairing of Poitou–Tate duality

`P¹(E₁[φ]) × P¹(E₂[φ̂]) → ℤ/n`

(`TauCeti.Isogeny.restrictedTateKerWeilPairing`), and this file proves:

* it is nondegenerate on both sides: an element pairing to zero with every element of the other
  restricted product is zero;
* the everywhere-integral subgroup `∏_v H¹_φ(K_v)`, whose preimage under localisation is the
  `φ`-Selmer group (`TauCeti.Isogeny.selmerGroup_eq_comap_restrictedKerLocalization`), is the
  exact annihilator of `∏_v H¹_φ̂(K_v)`;
* **global reciprocity**: the localisations of global classes of `H¹(K, E₁[φ])` and
  `H¹(K, E₂[φ̂])` pair to zero. This is the product formula for the local invariants of their
  Weil cup product (`TauCeti.Isogeny.sum_placeTateKerWeilPairing_eq_zero` for a finite set of
  places).

Poitou–Tate duality for `E₁[φ]` adds that the localisation of `H¹(K, E₁[φ])` is the exact
annihilator of the localisation of `H¹(K, E₂[φ̂])` under this pairing. Reciprocity is the
inclusion of the former in the latter's annihilator. The topological statement that the pairing
identifies each restricted product with the Pontryagin dual of the other is not treated here.

## Main definitions

All in the namespace `TauCeti.Isogeny`:

* `placeTateKerWeilPairing`: the local Tate pairing at a place `v`, valued in `ℤ/deg φ`.
* `restrictedDualKerLocalization`: localisation of `H¹(K, E₂[φ̂])` into `P¹(E₂[φ̂])`.
* `restrictedTateKerWeilPairing`: the sum of the local pairings over all places.

## Main results

All in the namespace `TauCeti.Isogeny`:

* `localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_dual_subtype`: exact local
  annihilation at every place, finite or infinite.
* `sum_placeTateKerWeilPairing_eq_zero`: global reciprocity, summed over a finite set of places
  outside which both classes satisfy the local conditions.
* `selmerGroup_dual_eq_comap_restrictedDualKerLocalization`: the `φ̂`-Selmer group as a pullback.
* `restrictedTateKerWeilPairing_injective`, `restrictedTateKerWeilPairing_flip_injective`:
  nondegeneracy.
* `integralAddSubgroup_eq_ker_compl₂_restrictedTateKerWeilPairing_subtype`: the product of the
  local conditions of `φ` is the exact annihilator of the product of those of `φ̂`.
* `restrictedTateKerWeilPairing_restrictedKerLocalization`: global reciprocity.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, §4.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. reine angew. Math. 217 (1965), 180–199.
-/

public section

noncomputable section

namespace TauCeti.Isogeny

open WeierstrassCurve TauCeti.ContCohomology Hom
open IsDedekindDomain _root_.NumberField
open scoped RestrictedProduct

variable {K : Type} [Field K] [NumberField K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic]
  [W₂.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine)

/-! ### The local pairing at a place -/

/-- The local Tate pairing of the base change of `φ` to `K_v`: the nonarchimedean pairing at a
finite place, the archimedean one at an infinite place. -/
private def basePairing : (v : GlobalNumberFields.Place K) →
    H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff →+
      H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff →+
        ZMod (φ.baseChange v.Completion).degree
  | .inl v => (φ.baseChange (v.adicCompletion K)).localTateKerWeilPairing
      (isUnit_natCast_of_ne_zero ℚ (φ.baseChange (v.adicCompletion K)).degree_ne_zero)
  | .inr w => (φ.baseChange w.Completion).infiniteTateKerWeilPairing

/-- **The local Tate pairing at a place.** At a place `v` of `K`, finite or infinite, the local
Tate pairing `H¹(K_v, E₁[φ]) × H¹(K_v, E₂[φ̂]) → ℤ/n` of the base change of `φ` to the completion
`K_v`, where `n = deg φ`: the nonarchimedean pairing `localTateKerWeilPairing` at a finite place
and the archimedean one `infiniteTateKerWeilPairing` at an infinite place. Its values in
`ℤ/deg φ_{K_v}` are transported to `ℤ/deg φ`, so that the pairings at different places can be
added. -/
def placeTateKerWeilPairing (v : GlobalNumberFields.Place K) :
    H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff →+
      H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff →+
        ZMod φ.degree :=
  (basePairing φ v).compr₂ (ZMod.ringEquivCongr (degree_baseChange (K := v.Completion) φ) :
    ZMod (φ.baseChange v.Completion).degree →+ ZMod φ.degree)

/-- At a finite place, `placeTateKerWeilPairing` is the local Tate pairing of the base change of
`φ` to the completion, with values transported to `ℤ/deg φ`. -/
theorem placeTateKerWeilPairing_inl (v : HeightOneSpectrum (𝓞 K)) :
    φ.placeTateKerWeilPairing (.inl v) =
      ((φ.baseChange (v.adicCompletion K)).localTateKerWeilPairing
        (isUnit_natCast_of_ne_zero ℚ (φ.baseChange (v.adicCompletion K)).degree_ne_zero)).compr₂
        (ZMod.ringEquivCongr (degree_baseChange (K := v.adicCompletion K) φ) :
          ZMod (φ.baseChange (v.adicCompletion K)).degree →+ ZMod φ.degree) :=
  (rfl)

/-- At an infinite place, `placeTateKerWeilPairing` is the archimedean local Tate pairing of the
base change of `φ` to the completion, with values transported to `ℤ/deg φ`. -/
theorem placeTateKerWeilPairing_inr (w : InfinitePlace K) :
    φ.placeTateKerWeilPairing (.inr w) =
      (φ.baseChange w.Completion).infiniteTateKerWeilPairing.compr₂
        (ZMod.ringEquivCongr (degree_baseChange (K := w.Completion) φ) :
          ZMod (φ.baseChange w.Completion).degree →+ ZMod φ.degree) :=
  (rfl)

private theorem basePairing_bijective (v : GlobalNumberFields.Place K) :
    Function.Bijective (basePairing φ v) := by
  cases v with
  | inl v => exact (φ.baseChange (v.adicCompletion K)).localTateKerWeilPairing_bijective _
  | inr w => exact (φ.baseChange w.Completion).infiniteTateKerWeilPairing_bijective

/-- **Local Tate duality at every place**: the local pairing at `v` identifies
`H¹(K_v, E₁[φ])` with the group of homomorphisms `H¹(K_v, E₂[φ̂]) → ℤ/deg φ`. -/
theorem placeTateKerWeilPairing_bijective (v : GlobalNumberFields.Place K) :
    Function.Bijective (φ.placeTateKerWeilPairing v) := by
  let e := (ZMod.ringEquivCongr (degree_baseChange (K := v.Completion) φ)).toAddEquiv
  have h : ⇑(φ.placeTateKerWeilPairing v) = e.addMonoidHomCongrRight ∘ basePairing φ v := by
    ext x y
    simp [placeTateKerWeilPairing, e]
  rw [h]
  exact e.addMonoidHomCongrRight.bijective.comp (basePairing_bijective φ v)

private theorem finite_H1_dual (v : GlobalNumberFields.Place K) :
    Finite (H1 (AbsoluteGaloisGroup v.Completion)
      (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff) := by
  cases v with
  | inl v => exact finite_H1_kerCoeff_adicCompletion v _
  | inr w => exact finite_H1_kerCoeff_completion _

/-- The local pairing at `v` is also nondegenerate on the right: a class of `H¹(K_v, E₂[φ̂])`
pairing to zero with all of `H¹(K_v, E₁[φ])` is zero. -/
theorem placeTateKerWeilPairing_flip_injective (v : GlobalNumberFields.Place K) :
    Function.Injective (φ.placeTateKerWeilPairing v).flip := by
  have : NeZero φ.degree := ⟨φ.degree_ne_zero⟩
  have := finite_H1_dual φ v
  have hkill (y : H1 (AbsoluteGaloisGroup v.Completion)
      (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff) : φ.degree • y = 0 :=
    nsmul_H1_eq_zero (fun Q ↦ by simpa only [degree_dual, degree_baseChange] using
      degree_nsmul_kerCoeff_eq_zero (φ.baseChange v.Completion).dual Q) y
  have hsep := (forall_eq_zero_and_exists_eq_of_bijective_flip hkill
    (φ.placeTateKerWeilPairing v).flip (φ.placeTateKerWeilPairing_bijective v)).1
  exact (injective_iff_map_eq_zero _).mpr fun y hy ↦ hsep y fun x ↦ by
    rw [hy, AddMonoidHom.zero_apply]

/-- The local conditions of `φ` and `φ̂` are orthogonal under the local pairing at every place. -/
theorem placeTateKerWeilPairing_eq_zero_of_mem_localKummerCondition
    (v : GlobalNumberFields.Place K)
    {a : H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff}
    (ha : a ∈ (φ.baseChange v.Completion).localKummerCondition)
    {b : H1 (AbsoluteGaloisGroup v.Completion)
      (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff}
    (hb : b ∈ (φ.baseChange v.Completion).dual.localKummerCondition) :
    φ.placeTateKerWeilPairing v a b = 0 := by
  cases v with
  | inl v =>
    rw [placeTateKerWeilPairing_inl, AddMonoidHom.compr₂_apply, localTateKerWeilPairing_apply,
      kerH1WeilPairing_eq_zero_of_mem_localKummerCondition _ _ ha hb, map_zero, map_zero]
  | inr w =>
    rw [placeTateKerWeilPairing_inr, AddMonoidHom.compr₂_apply,
      (φ.baseChange w.Completion).infiniteTateKerWeilPairing_eq_zero_of_mem_localKummerCondition
        ha hb, map_zero]

private theorem localKummerCondition_eq_ker_compl₂_basePairing_dual_subtype
    (v : GlobalNumberFields.Place K) :
    (φ.baseChange v.Completion).localKummerCondition =
      ((basePairing φ v).compl₂
        (φ.baseChange v.Completion).dual.localKummerCondition.subtype).ker := by
  cases v with
  | inl v =>
    let := v.finitePadicExtension
    exact localKummerCondition_eq_ker_compl₂_localTateKerWeilPairing_dual_subtype
      (Rat.HeightOneSpectrum.primesEquiv (v.under (𝓞 ℚ))) (φ.baseChange (v.adicCompletion K))
  | inr w =>
    exact localKummerCondition_eq_ker_compl₂_infiniteTateKerWeilPairing_dual_subtype
      (φ.baseChange w.Completion)

/-- **Exact local annihilation at every place**: the local condition of `φ` at `v` is the set of
classes whose local pairing with the local condition of `φ̂` vanishes. -/
theorem localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_dual_subtype
    (v : GlobalNumberFields.Place K) :
    (φ.baseChange v.Completion).localKummerCondition =
      ((φ.placeTateKerWeilPairing v).compl₂
        (φ.baseChange v.Completion).dual.localKummerCondition.subtype).ker := by
  rw [placeTateKerWeilPairing, AddMonoidHom.ker_compl₂_compr₂_of_injective _ _ _
    (ZMod.ringEquivCongr (degree_baseChange (K := v.Completion) φ)).injective]
  exact localKummerCondition_eq_ker_compl₂_basePairing_dual_subtype φ v

/-- **Global reciprocity over a finite set of places.** Let `S` be a finite set of places of `K`,
finite or infinite, and let `c ∈ H¹(K, E₁[φ])` and `d ∈ H¹(K, E₂[φ̂])` be global classes whose
restrictions satisfy the local conditions of `φ` and of `φ̂` at every place outside `S`. Then the
local pairings of their restrictions at the places of `S` sum to zero. -/
theorem sum_placeTateKerWeilPairing_eq_zero
    (τ : ∀ v : GlobalNumberFields.Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion)
    (S : Finset (GlobalNumberFields.Place K))
    {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    (hc : ∀ v ∉ S, φ.kerRes (τ v) c ∈ (φ.baseChange v.Completion).localKummerCondition)
    {d : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff}
    (hd : ∀ v ∉ S, φ.dualKerRes (τ v) d ∈ (φ.baseChange v.Completion).dual.localKummerCondition) :
    ∑ v ∈ S, φ.placeTateKerWeilPairing v (φ.kerRes (τ v) c) (φ.dualKerRes (τ v) d) = 0 := by
  apply ZMod.toRatAddCircle_injective φ.degree
  rw [map_sum, map_zero, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp only [placeTateKerWeilPairing_inl, placeTateKerWeilPairing_inr, AddMonoidHom.compr₂_apply,
    AddMonoidHom.coe_ofClass, ZMod.toRatAddCircle_ringEquivCongr]
  refine φ.sum_toRatAddCircle_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero c d
    (fun v ↦ τ (.inl v)) (fun w ↦ τ (.inr w)) S (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun w hw ↦ ?_)
    (fun w hw ↦ ?_)
  · rw [pointRes_kerCoeffIncl]
    exact (mem_localKummerCondition_iff _ _).mp (hc (.inl v) hv)
  · rw [pointRes_dualKerCoeffIncl]
    exact (mem_localKummerCondition_iff _ _).mp (hd (.inl v) hv)
  · rw [pointRes_kerCoeffIncl]
    exact (mem_localKummerCondition_iff _ _).mp (hc (.inr w) hw)
  · rw [pointRes_dualKerCoeffIncl]
    exact (mem_localKummerCondition_iff _ _).mp (hd (.inr w) hw)

/-! ### Restricted localisation of the dual kernel cohomology -/

variable (τ : ∀ v : GlobalNumberFields.Place K,
  SeparableClosure K →ₐ[K] SeparableClosure v.Completion)

/-- Every class of `H¹(K, E₂[φ̂])`, restricted into the kernels of the duals of the base changes
of `φ`, satisfies the local Kummer condition of the dual at almost every place. -/
theorem eventually_dualKerRes_mem_localKummerCondition
    (d : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) :
    ∀ᶠ v in Filter.cofinite,
      φ.dualKerRes (τ v) d ∈ (φ.baseChange v.Completion).dual.localKummerCondition := by
  filter_upwards [φ.dual.eventually_kerRes_mem_localKummerCondition τ d] with v hv
  exact (φ.dualKerRes_mem_localKummerCondition_iff τ v d).mpr hv

/-- The diagonal localisation of `H¹(K, E₂[φ̂])` into the all-place restricted product of the
cohomology of the kernels of the duals of the base changes of `φ`, relative to their local Kummer
conditions. These are the local groups paired with those of `φ` by local Tate duality. -/
def restrictedDualKerLocalization :
    H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff →+
      Πʳ v : GlobalNumberFields.Place K,
        [H1 (AbsoluteGaloisGroup v.Completion)
            (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
          ((φ.baseChange v.Completion).dual.localKummerCondition : Set _)] :=
  addRationalDiagonal (fun v ↦ φ.dualKerRes (τ v))
    (fun v ↦ (φ.baseChange v.Completion).dual.localKummerCondition)
    (φ.eventually_dualKerRes_mem_localKummerCondition τ)

/-- The coordinate of `restrictedDualKerLocalization` at `v` is the restriction `dualKerRes`. -/
@[simp]
theorem restrictedDualKerLocalization_apply
    (d : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) (v : GlobalNumberFields.Place K) :
    φ.restrictedDualKerLocalization τ d v = φ.dualKerRes (τ v) d :=
  addRationalDiagonal_apply _ _ _ d v

/-- The `φ̂`-Selmer group is the pullback, along `restrictedDualKerLocalization`, of the subgroup
satisfying the local Kummer condition of the dual at every place. -/
theorem selmerGroup_dual_eq_comap_restrictedDualKerLocalization :
    φ.dual.selmerGroup τ =
      (integralAddSubgroup fun v : GlobalNumberFields.Place K ↦
        (φ.baseChange v.Completion).dual.localKummerCondition).comap
          (φ.restrictedDualKerLocalization τ) := by
  ext d
  simp only [AddSubgroup.mem_comap, mem_integralAddSubgroup, restrictedDualKerLocalization_apply,
    dualKerRes_mem_localKummerCondition_iff]
  exact φ.dual.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ

/-! ### The global pairing -/

/-- **The global duality pairing.** The sum over all places `v` of `K` of the local Tate pairings
`H¹(K_v, E₁[φ]) × H¹(K_v, E₂[φ̂]) → ℤ/deg φ` (`placeTateKerWeilPairing`), as a pairing of the
restricted products of the local cohomology groups relative to the local Kummer conditions of
`φ` and of `φ̂`. The sum is finite since the local conditions are orthogonal. -/
def restrictedTateKerWeilPairing :
    (Πʳ v : GlobalNumberFields.Place K,
        [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
          ((φ.baseChange v.Completion).localKummerCondition : Set _)]) →+
      (Πʳ v : GlobalNumberFields.Place K,
        [H1 (AbsoluteGaloisGroup v.Completion)
            (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
          ((φ.baseChange v.Completion).dual.localKummerCondition : Set _)]) →+
        ZMod φ.degree :=
  AddMonoidHom.restrictedProductPairing φ.placeTateKerWeilPairing
    (Filter.Eventually.of_forall fun v _ ha _ hb ↦
      φ.placeTateKerWeilPairing_eq_zero_of_mem_localKummerCondition v ha hb)

/-- The global pairing is the sum over all places of the local pairings. -/
theorem restrictedTateKerWeilPairing_apply
    (x : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
        ((φ.baseChange v.Completion).localKummerCondition : Set _)])
    (y : Πʳ v : GlobalNumberFields.Place K,
      [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
        ((φ.baseChange v.Completion).dual.localKummerCondition : Set _)]) :
    φ.restrictedTateKerWeilPairing x y = ∑ᶠ v, φ.placeTateKerWeilPairing v (x v) (y v) := by
  rw [restrictedTateKerWeilPairing, AddMonoidHom.restrictedProductPairing_apply]

/-- The global pairing is nondegenerate on the left. -/
theorem restrictedTateKerWeilPairing_injective :
    Function.Injective φ.restrictedTateKerWeilPairing := by
  rw [restrictedTateKerWeilPairing]
  exact AddMonoidHom.restrictedProductPairing_injective _ _ fun v ↦
    (φ.placeTateKerWeilPairing_bijective v).1

/-- The global pairing is nondegenerate on the right. -/
theorem restrictedTateKerWeilPairing_flip_injective :
    Function.Injective φ.restrictedTateKerWeilPairing.flip := by
  rw [restrictedTateKerWeilPairing]
  exact AddMonoidHom.restrictedProductPairing_flip_injective _ _
    φ.placeTateKerWeilPairing_flip_injective

/-- **The product of the local conditions is an exact annihilator.** Under the global pairing,
the elements of `P¹(E₁[φ])` lying in the local condition of `φ` at every place form the exact
annihilator of the elements of `P¹(E₂[φ̂])` lying in the local condition of `φ̂` at every
place. -/
theorem integralAddSubgroup_eq_ker_compl₂_restrictedTateKerWeilPairing_subtype :
    integralAddSubgroup (fun v : GlobalNumberFields.Place K ↦
        (φ.baseChange v.Completion).localKummerCondition) =
      (φ.restrictedTateKerWeilPairing.compl₂ (integralAddSubgroup
        fun v : GlobalNumberFields.Place K ↦
          (φ.baseChange v.Completion).dual.localKummerCondition).subtype).ker := by
  rw [restrictedTateKerWeilPairing, ← integralAddSubgroupOf_self, ← integralAddSubgroupOf_self]
  exact AddMonoidHom.integralAddSubgroupOf_eq_ker_compl₂_restrictedProductPairing_subtype _ _
    φ.localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_dual_subtype

/-- **Global reciprocity.** For global classes `c ∈ H¹(K, E₁[φ])` and `d ∈ H¹(K, E₂[φ̂])`, the
local pairings of their restrictions sum to zero over all places of `K`: the localisations of
`H¹(K, E₁[φ])` and `H¹(K, E₂[φ̂])` are orthogonal under the global pairing. -/
theorem restrictedTateKerWeilPairing_restrictedKerLocalization
    (c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff)
    (d : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) :
    φ.restrictedTateKerWeilPairing (φ.restrictedKerLocalization τ c)
      (φ.restrictedDualKerLocalization τ d) = 0 := by
  -- the finitely many places where `c` or `d` fails its local condition
  have hfin := Filter.eventually_cofinite.mp
    ((φ.eventually_kerRes_mem_localKummerCondition τ c).and
      (φ.eventually_dualKerRes_mem_localKummerCondition τ d))
  let S := hfin.toFinset
  have hS (v : GlobalNumberFields.Place K) (hv : v ∉ S) :
      φ.kerRes (τ v) c ∈ (φ.baseChange v.Completion).localKummerCondition ∧
        φ.dualKerRes (τ v) d ∈ (φ.baseChange v.Completion).dual.localKummerCondition := by
    simpa [S] using hv
  rw [restrictedTateKerWeilPairing_apply, finsum_eq_sum_of_support_subset (s := S) _ fun v hv ↦
    by_contra fun hvS ↦ hv ?_]
  · simpa [restrictedKerLocalization_def] using
      φ.sum_placeTateKerWeilPairing_eq_zero τ S (fun v hv ↦ (hS v hv).1) fun v hv ↦ (hS v hv).2
  · simpa [restrictedKerLocalization_def] using
      φ.placeTateKerWeilPairing_eq_zero_of_mem_localKummerCondition v (hS v hvS).1 (hS v hvS).2

end TauCeti.Isogeny
