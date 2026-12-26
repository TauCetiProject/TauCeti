/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Character
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Specialization
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Space

/-!
# The torus of the integral form on type-1 weight spaces

Let `U_k = k ⊗_A U_A` be the specialized integral form over a field `k`, and let `M` be a
`U_k`-module with a family of subspaces `M_μ` satisfying the type-1 weight laws. These laws give the
action on `M_μ` of the generators of the torus of `U_A`. This file shows that the whole torus,
mapped to `U_k` by `specializedTorusHom`, acts on `M_μ` through the character `e_y ↦ v^⟨μ, y⟩` with
values in `A = ℤ[v, v⁻¹]`, which is `AddMonoidHom.integralToralCharacter`. The vectors of `M_μ` have
weight `μ` in the sense of `toralWeightSpace`, and the action is known for all such vectors.

## Main results

* `SatisfiesWeightLaws.le_toralWeightSpace`: the vectors of `M_μ` have weight `μ`.
* `SatisfiesWeightLaws.torus_smul`: the action of the torus of `U_A` on `M_μ`.
* `SatisfiesWeightLaws.toralBinomial_pow_smul`: for `d > 0`, the toral binomial
  `[K_(d y); c choose t]` in the parameter `v^d` acts on `M_μ` by the Gaussian binomial
  `[⟨μ, y⟩ + c choose t]` at `q^d`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

local notation "K₀" => FractionRing ℤ[T;T⁻¹]

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {w : X → Submodule k M}

/-- The members of a family of subspaces that satisfies the weight laws consist of weight vectors:
`M_μ` is contained in the space `toralWeightSpace` of all vectors of weight `μ`. -/
theorem SatisfiesWeightLaws.le_toralWeightSpace (h : SatisfiesWeightLaws D M w) (μ : X) :
    w μ ≤ toralWeightSpace D k M μ := fun _ hm =>
  mem_toralWeightSpace.2 ⟨fun y => by rw [h.k_smul hm, algebraMap_T_eq_laurentParameter_zpow],
    h.toralBinomial_smul hm⟩

/-- The torus of `U_A` acts on vectors of weight `μ` through the character `e_y ↦ v^⟨μ, y⟩`. -/
theorem SatisfiesWeightLaws.torus_smul (h : SatisfiesWeightLaws D M w) {μ : X} {m : M}
    (hm : m ∈ w μ) (z : integralToralSubalgebra K₀ Y) :
    specializedTorusHom D k z • m =
      algebraMap ℤ[T;T⁻¹] k ((D.pairing μ).toAddMonoidHom.integralToralCharacter z) • m := by
  rw [specializedTorusHom_apply, one_tmul_smul_of_mem_toralWeightSpace (h.le_toralWeightSpace μ hm)
    z rfl]

/-- For `d > 0`, the toral factor `[K_(d y); c choose t]` in `v^d` acts on vectors of weight `μ` by
`[⟨μ, y⟩ + c choose t]` at `q^d`. For `d = 0` the toral factor is `0` when `t > 0`, since `v^0 = 1`
makes its denominator vanish. -/
theorem SatisfiesWeightLaws.toralBinomial_pow_smul (h : SatisfiesWeightLaws D M w) {μ : X}
    {m : M} (hm : m ∈ w μ) {d : ℕ} (hd : 0 < d) (y : Y) (c : ℤ) (t : ℕ) :
    specializedToralBinomialPow D k d y c t • m =
      laurentEval (R := ℤ) (laurentParameterUnit k ^ d)
        (signedLaurentQuantumBinomial (D.pairing μ y + c) t) • m := by
  rw [← specializedTorusHom_toralBinomial_pow, h.torus_smul hm,
    AddMonoidHom.integralToralCharacter_toralBinomial_pow _ hd,
    algebraMap_laurentEval_genericUnit_pow, LinearMap.toAddMonoidHom_coe]

end QuantizedEnvelopingAlgebra

end TauCeti
