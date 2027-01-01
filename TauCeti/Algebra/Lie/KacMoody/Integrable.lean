/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Irreducible
public import TauCeti.Algebra.Lie.Submodule.LocallyFinite
import TauCeti.Algebra.Lie.Sl2.LowestWeightString

/-!
# Integrability of simple highest-weight Kac–Moody modules

A weight module is integrable when every simple raising and lowering generator acts locally
nilpotently. A simple highest-weight module is integrable exactly when its highest weight takes
nonnegative integral values on all simple coroots. No finite-dimensionality assumption is made
on the algebra or its modules, so the result includes affine highest-weight modules.

The rank-one ladder formula makes `fᵢ^(n+1) v` a weight vector annihilated by every raising
generator when `λ(hᵢ) = n`.
In a simple module this vector must vanish: otherwise the weight cone below its weight would
contain the original highest weight, contradicting independence of the simple roots.
Local nilpotence then spreads from the generator to the whole module through
`TauCeti.locallyNilpotentSubmodule`. Conversely, a finite lowering string forces its primitive
weight to be a nonnegative integer.

This adapts the finite-type argument of `TauCeti.Algebra.Lie.HighestWeight.Integrability` and
`TauCeti.Algebra.Lie.HighestWeight.Integrable` to the full Cartan realization. It uses local
nilpotence of the Chevalley adjoint actions rather than nilpotence on a finite-dimensional algebra.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §§3.5–3.6 and §10.1.
-/

public section

open LieAlgebra LieModule

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule (PresentedLieAlgebra R) M]
  [LieModule K (PresentedLieAlgebra R) M]

/-- An integrable module is a sum of Cartan weight spaces on which every simple raising and
lowering generator acts locally nilpotently. The powers may depend on the vector and the index. -/
def IsIntegrable (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (M : Type*)
    [AddCommGroup M] [Module K M] [LieRingModule (PresentedLieAlgebra R) M]
    [LieModule K (PresentedLieAlgebra R) M] : Prop :=
  (⨆ μ, weightSpace R M μ) = ⊤ ∧
    (∀ i m, ∃ n : ℕ, (toEnd K (PresentedLieAlgebra R) M (positiveGenerator R i) ^ n) m = 0) ∧
    (∀ i m, ∃ n : ℕ, (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ n) m = 0)

/-- Integrability consists of the weight decomposition and the two local-nilpotence conditions. -/
theorem isIntegrable_iff : IsIntegrable R M ↔
    (⨆ μ, weightSpace R M μ) = ⊤ ∧
      (∀ i m, ∃ n : ℕ, (toEnd K (PresentedLieAlgebra R) M (positiveGenerator R i) ^ n) m = 0) ∧
      (∀ i m, ∃ n : ℕ, (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ n) m = 0) :=
  Iff.rfl

variable {N : Type*} [AddCommGroup N] [Module K N]
  [LieRingModule (PresentedLieAlgebra R) N] [LieModule K (PresentedLieAlgebra R) N]

/-- Integrability pulls back along injective module homomorphisms. -/
theorem IsIntegrable.of_injective (hM : IsIntegrable R M)
    {f : N →ₗ⁅K,PresentedLieAlgebra R⁆ M} (hf : Function.Injective f) :
    IsIntegrable R N := by
  refine ⟨f.iSup_kacMoodyWeightSpace_eq_top_of_injective hf hM.1, ?_, ?_⟩
  · intro i m
    obtain ⟨n, hn⟩ := hM.2.1 i (f m)
    exact ⟨n, hf (by rw [← toEnd_pow_apply_map, hn, map_zero])⟩
  · intro i m
    obtain ⟨n, hn⟩ := hM.2.2 i (f m)
    exact ⟨n, hf (by rw [← toEnd_pow_apply_map, hn, map_zero])⟩

/-- Integrability is invariant under module equivalence. -/
theorem _root_.LieModuleEquiv.isIntegrable_iff
    (e : M ≃ₗ⁅K,PresentedLieAlgebra R⁆ N) : IsIntegrable R M ↔ IsIntegrable R N :=
  ⟨fun h => h.of_injective e.symm.injective, fun h => h.of_injective e.injective⟩

/-- Surjective images of integrable modules are integrable. -/
theorem IsIntegrable.of_surjective (hM : IsIntegrable R M)
    {f : M →ₗ⁅K,PresentedLieAlgebra R⁆ N} (hf : Function.Surjective f) :
    IsIntegrable R N := by
  refine ⟨f.iSup_kacMoodyWeightSpace_eq_top_of_surjective hf hM.1, ?_, ?_⟩
  · intro i m
    obtain ⟨m, rfl⟩ := hf m
    obtain ⟨n, hn⟩ := hM.2.1 i m
    exact ⟨n, by rw [toEnd_pow_apply_map, hn, map_zero]⟩
  · intro i m
    obtain ⟨m, rfl⟩ := hf m
    obtain ⟨n, hn⟩ := hM.2.2 i m
    exact ⟨n, by rw [toEnd_pow_apply_map, hn, map_zero]⟩

/-- Quotients of integrable modules by Lie submodules are integrable. -/
theorem IsIntegrable.quotient (hM : IsIntegrable R M)
    (N : LieSubmodule K (PresentedLieAlgebra R) M) : IsIntegrable R (M ⧸ N) :=
  hM.of_surjective (LieSubmodule.Quotient.surjective_mk' N)

/-- Lie submodules of integrable modules are integrable. -/
theorem IsIntegrable.lieSubmodule (hM : IsIntegrable R M)
    (N : LieSubmodule K (PresentedLieAlgebra R) M) : IsIntegrable R N :=
  hM.of_injective N.injective_incl

variable {lam : Module.Dual K H} {v : M}

section HighestWeight

variable [CharZero K] {i : I} (hdiag : A i i = 2)
  (hv0 : v ≠ 0) (hv : v ∈ weightSpace R M lam)
include hdiag hv0 hv

omit hv0 in
/-- In a simple highest-weight module of weight `λ` with `λ(hᵢ) = n`, the relation
`fᵢ^(n+1) v = 0` holds. Simplicity is over the full Kac–Moody algebra. -/
theorem pow_negativeGenerator_eq_zero_of_isIrreducible
    [LieModule.IsIrreducible K (PresentedLieAlgebra R) M]
    (hpos : ∀ j, ⁅positiveGenerator R j, v⁆ = 0) {n : ℕ}
    (hn : lam (R.coroot i) = (n : K)) :
    (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ (n + 1)) v = 0 := by
  by_contra hw
  have hv0 : v ≠ 0 := fun h => hw (by simp [h])
  have hvgen := lieSpan_singleton_eq_top_of_ne_zero (R := K) (L := PresentedLieAlgebra R) hv0
  have hwgen := lieSpan_singleton_eq_top_of_ne_zero (R := K) (L := PresentedLieAlgebra R) hw
  have hwmem := pow_negativeGenerator_mem_weightSpace hv i (n + 1)
  have hwpos := fun j => lie_positiveGenerator_pow_negativeGenerator hdiag
    (hn ▸ mem_weightSpace_iff.mp hv (R.coroot i)) j (hpos j)
  have hvbot : weightSpace R M lam ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨v, hv, hv0⟩
  have hwbot : weightSpace R M (lam - (n + 1) • R.root i) ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨_, hwmem, hw⟩
  have hle := rootLE_of_weightSpace_ne_bot hwmem hwpos hwgen hvbot
  have hle' := rootLE_of_weightSpace_ne_bot hv hpos hvgen hwbot
  have heq := hle.antisymm hle'
  have hroot := sub_eq_self.mp heq.symm
  have : HasUniqueDiv (Module.Dual K H) := .of_isTorsionFree K _
  exact R.root_linearIndependent.ne_zero i
    ((nsmul_eq_zero_iff_right (Nat.succ_ne_zero n)).mp hroot)

omit hv in
/-- A finite `fᵢ`-string from a nonzero `hᵢ`-eigenvector killed by `eᵢ` forces its eigenvalue
to be a nonnegative integer. -/
theorem exists_nat_of_pow_negativeGenerator_eq_zero {μ : K}
    (hv : ⁅cartanElement R (R.coroot i), v⁆ = μ • v)
    (hpos : ⁅positiveGenerator R i, v⁆ = 0) {k : ℕ}
    (hk : (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ k) v = 0) :
    ∃ n : ℕ, μ = (n : K) := by
  by_cases hi : cartanElement R (R.coroot i) = 0
  · refine ⟨0, ?_⟩
    simpa only [Nat.cast_zero] using
      (smul_eq_zero.mp (by simpa [hi] using hv.symm)).resolve_right hv0
  · have P : (isSl2Triple_generators hdiag hi).HasPrimitiveVectorWith v
        μ := ⟨hv0, hv, hpos⟩
    exact P.exists_nat_of_pow_toEnd_f_eq_zero hk

end HighestWeight

/-- If a highest vector has simple coroot weight `n` and some lowering power kills it,
then its `(n + 1)`-st lowering power vanishes.

This is the Chevalley-generator form of `IsSl2Triple.pow_toEnd_e_apply_eq_zero` for the dual
triple. The Noetherian string endpoint in Mathlib is
`IsSl2Triple.HasPrimitiveVectorWith.pow_toEnd_f_eq_zero_of_eq_nat`. -/
theorem pow_negativeGenerator_eq_zero_of_exists_pow [CharZero K] {i : I} {n : ℕ}
    (hdiag : A i i = 2) (hh : ⁅cartanElement R (R.coroot i), v⁆ = (n : K) • v)
    (he : ⁅positiveGenerator R i, v⁆ = 0)
    (hf : ∃ k : ℕ, (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ k) v = 0) :
    (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ (n + 1)) v = 0 := by
  let := HasUniqueDiv.of_isTorsionFree K (PresentedLieAlgebra R)
  rcases isSl2TripleOrZero_iff.mp (isSl2TripleOrZero_generators (R := R) hdiag) with
    ⟨_, _, hF⟩ | t
  · simp [hF]
  · let := HasUniqueDiv.of_isTorsionFree K M
    exact t.symm.pow_toEnd_e_apply_eq_zero K hf (by rw [neg_lie, hh, Nat.cast_smul_eq_nsmul]) he

section LocalNilpotence

variable (hgen : LieSubmodule.lieSpan K (PresentedLieAlgebra R) {v} = ⊤)

include hgen in
/-- A raising generator that kills a cyclic vector acts locally nilpotently on the module. -/
theorem locallyNilpotent_positiveGenerator_of_highestWeight {i : I}
    (hpos : ⁅positiveGenerator R i, v⁆ = 0) (m : M) :
    ∃ n : ℕ, (toEnd K (PresentedLieAlgebra R) M (positiveGenerator R i) ^ n) m = 0 := by
  exact TauCeti.exists_pow_toEnd_eq_zero_of_lieSpan_singleton_eq_top
    (locallyNilpotent_positiveGenerator R i) hgen (k₀ := 1) (by simpa using hpos) m

include hgen in
/-- A simple lowering generator acts locally nilpotently throughout a cyclic module as soon
as it annihilates the cyclic vector after finitely many steps. -/
theorem locallyNilpotent_negativeGenerator_of_pow_eq_zero {i : I} {k : ℕ}
    (hk : (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ k) v = 0) (m : M) :
    ∃ n : ℕ, (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ n) m = 0 := by
  exact TauCeti.exists_pow_toEnd_eq_zero_of_lieSpan_singleton_eq_top
    (locallyNilpotent_negativeGenerator R i) hgen hk m

include hgen in
/-- A cyclic highest-weight module is integrable if each simple lowering generator
annihilates the highest vector after finitely many steps. -/
theorem isIntegrable_of_highestWeight (hv : v ∈ weightSpace R M lam)
    (hpos : ∀ i, ⁅positiveGenerator R i, v⁆ = 0)
    (hneg : ∀ i, ∃ k : ℕ, (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ k) v = 0) :
    IsIntegrable R M := by
  refine ⟨iSup_weightSpace_eq_top hv hgen,
    fun i => locallyNilpotent_positiveGenerator_of_highestWeight hgen (hpos i), fun i => ?_⟩
  obtain ⟨k, hk⟩ := hneg i
  exact locallyNilpotent_negativeGenerator_of_pow_eq_zero hgen hk

end LocalNilpotence

/-- A simple highest-weight module is integrable if and only if its highest weight has
nonnegative integral values on all simple coroots. -/
theorem isIntegrable_iff_of_isIrreducible [CharZero K]
    [LieModule.IsIrreducible K (PresentedLieAlgebra R) M]
    (hdiag : ∀ i, A i i = 2)
    (hv0 : v ≠ 0) (hv : v ∈ weightSpace R M lam)
    (hpos : ∀ i, ⁅positiveGenerator R i, v⁆ = 0) :
    IsIntegrable R M ↔ ∀ i, ∃ n : ℕ, lam (R.coroot i) = (n : K) := by
  have hgen := lieSpan_singleton_eq_top_of_ne_zero (R := K) (L := PresentedLieAlgebra R) hv0
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := h.2.2 i v
    exact exists_nat_of_pow_negativeGenerator_eq_zero
      (hdiag i) hv0 (mem_weightSpace_iff.mp hv (R.coroot i)) (hpos i) hk
  · refine isIntegrable_of_highestWeight hgen hv hpos fun i => ?_
    obtain ⟨n, hn⟩ := h i
    exact ⟨n + 1, pow_negativeGenerator_eq_zero_of_isIrreducible (hdiag i) hv hpos hn⟩

/-- **Integrability of `L(λ)`.** For a generalized Cartan matrix, the simple highest-weight
module is integrable exactly for dominant integral highest weights. -/
theorem isIntegrable_irreducibleModule_iff [CharZero K] (lam : Module.Dual K H)
    (hdiag : ∀ i, A i i = 2) (hneg : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 → A j i = 0) :
    IsIntegrable R (IrreducibleModule R lam) ↔ ∀ i, ∃ n : ℕ, lam (R.coroot i) = (n : K) := by
  let := isIrreducible_irreducibleModule (R := R) lam hdiag hneg hzero
  exact isIntegrable_iff_of_isIrreducible hdiag
    (irreducibleGenerator_ne_zero lam hdiag hneg hzero)
    (irreducibleGenerator_mem_weightSpace R lam) (lie_positiveGenerator_irreducibleGenerator R lam)

end TauCeti.KacMoody
