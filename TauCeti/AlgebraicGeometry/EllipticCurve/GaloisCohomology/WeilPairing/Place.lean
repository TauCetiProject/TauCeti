/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Archimedean
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Local
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
import TauCeti.Algebra.Module.ZMod.Annihilator
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Finiteness.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Annihilator
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Orthogonality
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Reciprocity

/-!
# The local Tate pairing of an isogeny at a place of a number field

Let `φ : E₁ → E₂` be an isogeny of elliptic curves over a number field `K`, of degree `n`, with
dual `φ̂`. At every place `v` of `K`, finite or infinite, the local Tate pairing of the base change
of `φ` to the completion `K_v`,

`H¹(K_v, E₁[φ]) × H¹(K_v, E₂[φ̂]) → ℤ/n`

(`TauCeti.Isogeny.placeTateKerWeilPairing`), is the nonarchimedean pairing
`localTateKerWeilPairing` at a finite place and the archimedean one `infiniteTateKerWeilPairing`
at an infinite place, with values transported to `ℤ/deg φ` so that the pairings at different
places can be added. This file collects, uniformly over all places, the facts proved separately
for the two kinds of place:

* the pairing is perfect, and nondegenerate on both sides;
* the local Kummer condition `H¹_φ(K_v)` is the exact annihilator of `H¹_φ̂(K_v)`, so that
  `#H¹_φ(K_v) · #H¹_φ̂(K_v) = #H¹(K_v, E₁[φ])`;
* **global reciprocity over a finite set of places**: for global classes satisfying the local
  conditions outside a finite set `S` of places, the local pairings of their restrictions sum to
  zero over `S`.

These are the local inputs of global duality: summed over a finite set of places they give the
orthogonality bound for Selmer groups, and summed over all places they give the global pairing on
restricted products.

## Main definitions

* `TauCeti.Isogeny.placeTateKerWeilPairing`: the local Tate pairing at a place `v`, valued in
  `ℤ/deg φ`.

## Main results

* `TauCeti.Isogeny.placeTateKerWeilPairing_bijective`: local Tate duality at every place.
* `TauCeti.Isogeny.localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_dual_subtype`:
  exact local annihilation at every place, finite or infinite.
* `TauCeti.Isogeny.natCard_localKummerCondition_mul_dual_eq_natCard_H1_placeCompletion`: the
  local conditions of `φ` and `φ̂` have complementary orders at every place.
* `TauCeti.Isogeny.sum_placeTateKerWeilPairing_eq_zero`: global reciprocity, summed over a finite
  set of places outside which both classes satisfy the local conditions.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, §2 and §4.
-/

public section

noncomputable section

namespace TauCeti.Isogeny

open WeierstrassCurve TauCeti.ContCohomology Hom
open IsDedekindDomain _root_.NumberField

variable {K : Type} [Field K] [NumberField K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic]
  [W₂.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine)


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

/-- The local pairing at `v` is also nondegenerate on the right: a class of `H¹(K_v, E₂[φ̂])`
pairing to zero with all of `H¹(K_v, E₁[φ])` is zero. -/
theorem placeTateKerWeilPairing_flip_injective (v : GlobalNumberFields.Place K) :
    Function.Injective (φ.placeTateKerWeilPairing v).flip := by
  have : NeZero φ.degree := ⟨φ.degree_ne_zero⟩
  -- `AddMonoidHom.flip` is an involution by definition, so `Φ.flip.flip` is `Φ` itself
  have hbij : Function.Bijective (φ.placeTateKerWeilPairing v).flip.flip :=
    φ.placeTateKerWeilPairing_bijective v
  have hsep := (forall_eq_zero_and_exists_eq_of_bijective_flip
    (φ.degree_nsmul_H1_kerCoeff_baseChange_dual_eq_zero (L := v.Completion))
    (φ.placeTateKerWeilPairing v).flip hbij).1
  exact (injective_iff_map_eq_zero _).mpr fun y hy ↦ hsep y fun x ↦ by
    rw [hy, zero_apply]

/-- The local pairing at `v` is perfect on the right as well: every homomorphism
`H¹(K_v, E₁[φ]) → ℤ/deg φ` is pairing with a class of `H¹(K_v, E₂[φ̂])`. -/
theorem placeTateKerWeilPairing_flip_surjective (v : GlobalNumberFields.Place K) :
    Function.Surjective (φ.placeTateKerWeilPairing v).flip := by
  have : NeZero φ.degree := ⟨φ.degree_ne_zero⟩
  -- `AddMonoidHom.flip` is an involution by definition, so `Φ.flip.flip` is `Φ` itself
  have hbij : Function.Bijective (φ.placeTateKerWeilPairing v).flip.flip :=
    φ.placeTateKerWeilPairing_bijective v
  intro χ
  obtain ⟨y, hy⟩ := (forall_eq_zero_and_exists_eq_of_bijective_flip
    (φ.degree_nsmul_H1_kerCoeff_baseChange_dual_eq_zero (L := v.Completion))
    (φ.placeTateKerWeilPairing v).flip hbij).2 χ
  exact ⟨y, AddMonoidHom.ext hy⟩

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

/-- **Exact local annihilation at every place, dual form**: the local condition of `φ̂` at `v` is
the set of classes whose local pairing with the local condition of `φ` vanishes. -/
theorem dual_localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_flip_subtype
    (v : GlobalNumberFields.Place K) :
    (φ.baseChange v.Completion).dual.localKummerCondition =
      ((φ.placeTateKerWeilPairing v).flip.compl₂
        (φ.baseChange v.Completion).localKummerCondition.subtype).ker := by
  have : NeZero φ.degree := ⟨φ.degree_ne_zero⟩
  rw [φ.localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_dual_subtype v,
    AddMonoidHom.ker_flip_compl₂_subtype_ker_compl₂_subtype_zmod _
      (φ.placeTateKerWeilPairing_bijective v)
      (φ.degree_nsmul_H1_kerCoeff_baseChange_dual_eq_zero (L := v.Completion))]

/-- **The local conditions of `φ` and `φ̂` have complementary orders at every place**: at a place
`v` of `K`, finite or infinite, `#H¹_φ(K_v) · #H¹_φ̂(K_v) = #H¹(K_v, E₁[φ])`, the local condition of
`φ̂` being the exact annihilator of that of `φ` under the perfect local pairing. -/
theorem natCard_localKummerCondition_mul_dual_eq_natCard_H1_placeCompletion
    (v : GlobalNumberFields.Place K) :
    Nat.card (φ.baseChange v.Completion).localKummerCondition *
        Nat.card (φ.baseChange v.Completion).dual.localKummerCondition =
      Nat.card (H1 (AbsoluteGaloisGroup v.Completion)
        (ofIsogeny (φ.baseChange v.Completion)).KerCoeff) := by
  have : NeZero φ.degree := ⟨φ.degree_ne_zero⟩
  rw [φ.localKummerCondition_eq_ker_compl₂_placeTateKerWeilPairing_dual_subtype v]
  exact AddMonoidHom.natCard_ker_compl₂_subtype_mul_natCard_zmod _
    (φ.placeTateKerWeilPairing_bijective v)
    (φ.degree_nsmul_H1_kerCoeff_baseChange_dual_eq_zero (L := v.Completion)) _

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
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp only [placeTateKerWeilPairing_inl, placeTateKerWeilPairing_inr, AddMonoidHom.compr₂_apply,
    AddMonoidHom.coe_ofClass]
  refine φ.sum_ringEquivCongr_localTateKerWeilPairing_add_sum_infiniteTateKerWeilPairing_eq_zero c d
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

end TauCeti.Isogeny
