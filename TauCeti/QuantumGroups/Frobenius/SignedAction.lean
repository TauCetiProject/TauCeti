/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Presentation.Serre.Signed.Action
public import TauCeti.Algebra.Lie.Presentation.Serre
public import TauCeti.QuantumGroups.Frobenius.Contraction
import TauCeti.Algebra.Lie.AdjointAction.AssociativeDividedPower
import TauCeti.Algebra.Lie.Presentation.Serre.Signed.SerreSystem
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.SignedAction
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

/-!
# The Frobenius contraction as an action of the Chevalley generators up to signs

Let `k` be a field with a parameter `ζ`, and `D` a Cartan datum. If `ζ²` has order `L ≥ 1`, then
`ζᵢ* = ζ^(dᵢ ℓᵢ²)` is a sign for every `i`, by
`TauCeti.CartanDatum.exists_pow_modifiedDatum_symmetrizer_eq`. The operators `Eᵢ^(ℓᵢ)` and
`Fᵢ^(ℓᵢ)` on the contraction of a type-1 module satisfy the relations between the Chevalley
generators `eᵢ` and `fⱼ` of the modified datum `D*` up to the signs `ζᵢ*`, in the sense of
`TauCeti.IsSignedChevalleyAction`.

If all these signs are `1`, for instance if `L` is odd and `ζ` itself has order `L`, then
`Eᵢ^(ℓᵢ n)` and `Fᵢ^(ℓᵢ n)` are divided powers of these operators in the usual sense. So the Serre
relations of the contraction give the higher Serre relations for iterated commutators, and the
operators and their commutators are a Serre system for the Cartan matrix of `D*`: the Lie algebra of
this matrix acts on the contraction. The characteristic of `k` and the dimension of the module are
arbitrary.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isSignedChevalleyAction_contraction`: the relations up to
  signs.
* `TauCeti.QuantizedEnvelopingAlgebra.factorial_nsmul_contractionE`,
  `TauCeti.QuantizedEnvelopingAlgebra.factorial_nsmul_contractionF`: `n! Eᵢ^(ℓᵢ n) = (Eᵢ^(ℓᵢ))ⁿ` on
  the contraction if `ζᵢ* = 1`, and the same for `Fᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_isSerreSystem_contraction`: the Serre system if all
  `ζᵢ*` are `1`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_isSerreSystem_contraction_of_odd`: the case of odd `L`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 35, for the modified datum and the quantum Frobenius map.
* M. Gros, M. Kaneda, *Un scindage du morphisme de Frobenius quantique*, arXiv:1302.2437v2, §6, for
  the contraction.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {G : InternalGrading k M X}

/-- **The contraction of a type-1 module.** Let `ζ²` have order `L ≥ 1`, and let `σᵢ` be the sign
`ζᵢ* = ζ^(dᵢ ℓᵢ²)`. The operators `Eᵢ^(ℓᵢ)` and `Fᵢ^(ℓᵢ)` satisfy the relations between the
Chevalley generators `eᵢ` and `fⱼ` of the modified datum up to the signs `σᵢ`. -/
theorem isSignedChevalleyAction_contraction {L : ℕ} (hL : 0 < L)
    (h : SatisfiesWeightLaws D M G.piece) (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    {σ : ι → ℤˣ}
    (hσ : ∀ i, laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i = ((σ i : ℤ) : k)) :
    IsSignedChevalleyAction (D.modifiedDatum L hL).root
      (fun i => ((D.modifiedDatum L hL).pairing.flip
        ((D.modifiedDatum L hL).coroot i)).toAddMonoidHom) σ
      (contractionGrading D L G) (fun i => contractionE L h i 1) fun i => contractionF L h i 1 where
  isHomogeneous_e i := LinearMap.isHomogeneous_def.2 fun ν x hx => by
    simpa [D.modifiedDatum_root] using contractionE_mem_piece h i 1 hx
  isHomogeneous_f i := LinearMap.isHomogeneous_def.2 fun ν x hx => by
    simpa [D.modifiedDatum_root, sub_eq_add_neg] using contractionF_mem_piece h i 1 hx
  e_f_of_ne hij x := LinearMap.congr_fun (commute_contractionE_contractionF h hij 1 1).eq x
  e_f_self {ν x} hx i := by
    rw [contractionE_contractionF_apply h hL hζ hx, min_self,
      sum_range_two_laurentEval_smul (by simpa using hσ i)]
    simp

/-- If `ζ²` has order `L ≥ 1` and `ζᵢ* = 1`, then `n! Eᵢ^(ℓᵢ n) = (Eᵢ^(ℓᵢ))ⁿ` on the contraction. -/
theorem factorial_nsmul_contractionE {L : ℕ} (hL : 0 < L) (h : SatisfiesWeightLaws D M G.piece)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) {i : ι}
    (hone : laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i = 1) (n : ℕ) :
    n.factorial • contractionE L h i n = contractionE L h i 1 ^ n := by
  have h1 : laurentParameterUnit k ^ (D.modifiedDatum L hL).symmetrizer i = 1 :=
    Units.ext (by simpa using hone)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← ih, smul_mul_assoc, contractionE_mul_contractionE h hL hζ, h1,
      laurentEval_one_laurentQuantumBinomial, Nat.choose_succ_self_right, Nat.cast_smul_eq_nsmul,
      smul_smul, Nat.factorial_succ, mul_comm]

/-- If `ζ²` has order `L ≥ 1` and `ζᵢ* = 1`, then `n! Fᵢ^(ℓᵢ n) = (Fᵢ^(ℓᵢ))ⁿ` on the contraction. -/
theorem factorial_nsmul_contractionF {L : ℕ} (hL : 0 < L) (h : SatisfiesWeightLaws D M G.piece)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) {i : ι}
    (hone : laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i = 1) (n : ℕ) :
    n.factorial • contractionF L h i n = contractionF L h i 1 ^ n := by
  have h1 : laurentParameterUnit k ^ (D.modifiedDatum L hL).symmetrizer i = 1 :=
    Units.ext (by simpa using hone)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← ih, smul_mul_assoc, contractionF_mul_contractionF h hL hζ, h1,
      laurentEval_one_laurentQuantumBinomial, Nat.choose_succ_self_right, Nat.cast_smul_eq_nsmul,
      smul_smul, Nat.factorial_succ, mul_comm]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The contraction as a module over a classical Lie algebra.** Let `ζ²` have order `L ≥ 1`, and
let the parameters `ζᵢ* = ζ^(dᵢ ℓᵢ²)` of the modified datum `D*` be `1`. Then the operators
`Eᵢ^(ℓᵢ)` and `Fᵢ^(ℓᵢ)` on the contraction of a type-1 module are part of a Serre system for the
Cartan matrix of `D*`, in which `Hᵢ` is multiplication by `⟨ν, hᵢ*⟩` on the piece of weight `ν`. The
field `k` may have any characteristic, and the module any dimension. -/
theorem exists_isSerreSystem_contraction {L : ℕ} (hL : 0 < L)
    (h : SatisfiesWeightLaws D M G.piece) (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    (hone : ∀ i, laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i = 1) :
    ∃ H : ι → Module.End k (contraction D L G),
      IsSerreSystem k (D.modifiedDatum L hL).cartan H (fun i => contractionE L h i 1)
        (fun i => contractionF L h i 1) ∧
      ∀ i ν, ∀ x ∈ (contractionGrading D L G).piece ν, H i x =
        (D.modifiedDatum L hL).pairing ν ((D.modifiedDatum L hL).coroot i) • x := by
  have hEF := isSignedChevalleyAction_contraction hL h hζ (σ := fun _ => 1) (by simpa using hone)
  have h1 (T : Module.End k (contraction D L G)) :
      (contractionGrading D L G).signTwist (fun _ => 1) T = T := InternalGrading.signTwist_one _ T
  have hC (i : ι) : (D.modifiedDatum L hL).cartan i i = 2 := CartanDatum.cartan_apply_self _ i
  have hp (i j : ι) := (D.modifiedDatum L hL).pairing_root_coroot i j
  have hS := hEF.isSerreSystem_signTwist (C := (D.modifiedDatum L hL).cartan)
    (e := fun _ _ => 1) (h := fun _ _ => 1) hC hp (by simp) (by simp)
  have hH (i : ι) := hEF.lie_signTwist_self_apply (e := fun _ _ => 1) (h := fun _ _ => 1)
    ((hp i i).trans (hC i)) (by simp)
  simp only [h1] at hS hH
  refine ⟨_, hS (fun i j => ?_) (fun i j => ?_), hH⟩
  · obtain rfl | hij := eq_or_ne i j
    · rw [lie_self, map_zero]
    · refine LieAlgebra.ad_pow_lie_eq_zero_of_sum_eq_zero
        (fun r _ => factorial_nsmul_contractionE hL h hζ (hone i) r) ?_
      rw [← CartanDatum.serreLength_eq_toNat_add_one _ hij]
      exact sum_contractionE_eq_zero h hL hζ hij
  · obtain rfl | hij := eq_or_ne i j
    · rw [lie_self, map_zero]
    · refine LieAlgebra.ad_pow_lie_eq_zero_of_sum_eq_zero
        (fun r _ => factorial_nsmul_contractionF hL h hζ (hone i) r) ?_
      rw [← CartanDatum.serreLength_eq_toNat_add_one _ hij]
      exact sum_contractionF_eq_zero h hL hζ hij

/-- **The case of odd order.** If `ζ` has odd order `L`, then all `ζᵢ*` are `1`, so that the
operators `Eᵢ^(ℓᵢ)` and `Fᵢ^(ℓᵢ)` on the contraction of a type-1 module are part of a Serre system
for the Cartan matrix of the modified datum `D*`, in which `Hᵢ` is multiplication by `⟨ν, hᵢ*⟩` on
the piece of weight `ν`. -/
theorem exists_isSerreSystem_contraction_of_odd {L : ℕ} (hL : Odd L)
    (h : SatisfiesWeightLaws D M G.piece) (hζ : IsPrimitiveRoot (laurentParameter k) L) :
    ∃ H : ι → Module.End k (contraction D L G),
      IsSerreSystem k (D.modifiedDatum L hL.pos).cartan H (fun i => contractionE L h i 1)
        (fun i => contractionF L h i 1) ∧
      ∀ i ν, ∀ x ∈ (contractionGrading D L G).piece ν, H i x =
        (D.modifiedDatum L hL.pos).pairing ν ((D.modifiedDatum L hL.pos).coroot i) • x :=
  exists_isSerreSystem_contraction hL.pos h (hζ.pow_of_coprime 2 (Nat.coprime_two_left.2 hL))
    fun i => D.pow_modifiedDatum_symmetrizer_eq_one hL.pos hζ.pow_eq_one i

end TauCeti.QuantizedEnvelopingAlgebra
