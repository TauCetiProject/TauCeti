/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.AtOne.Basic

/-!
# Type-1 modules at `q = 1`

Let `U_k = k ⊗ U_A` be the specialization of Lusztig's integral form at `v ↦ q ∈ kˣ`, and suppose
`q = 1`. This file rewrites the weight laws `SatisfiesWeightLaws` of a type-1 module over `U_k` in
classical terms: on `M_μ` every `K_y` acts by `1`, the toral binomials `[K_y; 0 choose n]` and
`[Kᵢ; 0 choose n]` act by the integers `binom(⟨μ, y⟩, n)` and `binom(⟨μ, hᵢ⟩, n)`, and the divided
powers `Eᵢ^(r)`, `Fᵢ^(r)` shift the weight by `±rαᵢ`.

When the Cartan datum comes from a split reductive group, this motivates the weight laws: they are
then the conditions on an `X`-graded module over the hyperalgebra of the group, where
`[K_y; 0 choose n]` becomes `binom(H_y, n)`. This file does not treat the group.

The integers `binom(⟨μ, y⟩, n)` and `binom(⟨μ, hᵢ⟩, n)` are values of Gaussian binomials at `v = 1`,
by `laurentEval_one_signedLaurentQuantumBinomial`. The weight laws prescribe the action of
`[K_y; c choose n]` for every integer `c`. At `q = 1` the case `c = 0` suffices, by
`specializedToralBinomial_smul_of_zero`, which follows from the Pascal recurrence
`specializedToralBinomial_add_one`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.satisfiesWeightLaws_iff_of_laurentParameter_eq_one`: the
  weight laws at `q = 1`.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.specializedK_smul_eq_self`: at `q = 1`
  every `K_y` fixes every vector in the sum of the weight spaces. So `K_y` acts as the identity on a
  type-1 module.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §8.15.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., AMS (2003), II.1.12 and II.1.20.
-/

public section

open LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}

/-! ### The weight laws -/

variable {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] (hq : laurentParameter k = 1)

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M]

variable (D M) in
include hq in
/-- **The weight laws at `q = 1`.** A family `M_μ` of subspaces of a module over the integral form
specialized at `q = 1` satisfies the weight laws exactly when, on `M_μ`, every `K_y` acts by `1`,
the toral binomials `[K_y; 0 choose n]` and `[Kᵢ; 0 choose n]` act by the integers
`binom(⟨μ, y⟩, n)` and `binom(⟨μ, hᵢ⟩, n)`, and `Eᵢ^(r)`, `Fᵢ^(r)` shift the weight by `±rαᵢ`. -/
theorem satisfiesWeightLaws_iff_of_laurentParameter_eq_one (w : X → Submodule k M) :
    SatisfiesWeightLaws D M w ↔ ∀ μ, ∀ m ∈ w μ,
      (∀ y, specializedK D k y • m = m) ∧
      (∀ y n, specializedToralBinomial D k y 0 n • m = Ring.choose (D.pairing μ y) n • m) ∧
      (∀ i n, specializedSimpleToralBinomial D k i n • m =
        Ring.choose (D.pairing μ (D.coroot i)) n • m) ∧
      (∀ i r, specializedDividedE D k i r • m ∈ w (μ + r • D.root i)) ∧
      ∀ i r, specializedDividedF D k i r • m ∈ w (μ - r • D.root i) := by
  have hv : laurentParameterUnit k = 1 :=
    Units.val_eq_one.mp ((val_laurentParameterUnit k).trans hq)
  refine ⟨fun h μ m hm => ⟨fun y => ?_, fun y n => ?_, fun i n => ?_, h.dividedE_smul_mem hm,
    h.dividedF_smul_mem hm⟩, fun h => ⟨fun hm y => ?_, fun hm y c n => ?_, fun hm i n => ?_,
      fun hm => (h _ _ hm).2.2.2.1, fun hm => (h _ _ hm).2.2.2.2⟩⟩
  · rw [h.k_smul hm, hq, one_zpow, one_smul]
  · rw [h.toralBinomial_smul hm, add_zero, algebraMap_eq_laurentEval_laurentParameter, hv,
      laurentEval_one_signedLaurentQuantumBinomial, Int.cast_smul_eq_zsmul]
  · rw [h.simpleToralBinomial_smul hm, hv, one_pow, laurentEval_one_signedLaurentQuantumBinomial,
      Int.cast_smul_eq_zsmul]
  · rw [(h _ _ hm).1, hq, one_zpow, one_smul]
  · rw [specializedToralBinomial_smul_of_zero ((laurentParameter_def k).symm.trans hq)
        ((h _ _ hm).1 y) ((h _ _ hm).2.1 y),
      algebraMap_eq_laurentEval_laurentParameter, hv, laurentEval_one_signedLaurentQuantumBinomial,
      Int.cast_smul_eq_zsmul]
  · rw [(h _ _ hm).2.2.1, hv, one_pow, laurentEval_one_signedLaurentQuantumBinomial,
      Int.cast_smul_eq_zsmul]

include hq in
/-- At `q = 1` every `K_y` fixes every vector in the sum of the weight spaces. In particular `K_y`
acts as the identity on a type-1 module. -/
theorem SatisfiesWeightLaws.specializedK_smul_eq_self {w : X → Submodule k M}
    (h : SatisfiesWeightLaws D M w) {m : M} (hm : m ∈ ⨆ μ, w μ) (y : Y) :
    specializedK D k y • m = m := by
  induction hm using Submodule.iSup_induction' with
  | mem μ m hm =>
    exact ((satisfiesWeightLaws_iff_of_laurentParameter_eq_one D hq M w).1 h μ m hm).1 y
  | zero => rw [smul_zero]
  | add a b _ _ ha hb => rw [smul_add, ha, hb]

end QuantizedEnvelopingAlgebra

end TauCeti
