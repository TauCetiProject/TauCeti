/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Irreducible
public import TauCeti.Algebra.Lie.Submodule.LocallyFinite
import TauCeti.Algebra.Lie.Sl2.WeightString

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

variable {lam : Module.Dual K H} {v : M}

/-- A raising generator other than `eᵢ` kills the entire `fᵢ`-string of a vector it kills. -/
theorem lie_positiveGenerator_pow_negativeGenerator_of_ne
    {i j : I} (hpos : ⁅positiveGenerator R j, v⁆ = 0) (hji : j ≠ i) (n : ℕ) :
    ⁅positiveGenerator R j,
      (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ n) v⁆ = 0 := by
  induction n with
  | zero => simpa using hpos
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply, leibniz_lie,
      lie_positiveGenerator_negativeGenerator_of_ne R hji, zero_lie, ih, lie_zero, add_zero]

section HighestWeight

variable [CharZero K] (hdiag : ∀ i, A i i = 2)
  (hinj : Function.Injective (cartanElement R))
  (hv0 : v ≠ 0) (hv : v ∈ weightSpace R M lam)
  (hpos : ∀ i, ⁅positiveGenerator R i, v⁆ = 0)
include hdiag hinj hv0 hv hpos

omit [CharZero K] in
/-- The integrability relation is singular: when `λ(hᵢ) = n`, every raising generator
annihilates `fᵢ^(n+1) v`. -/
theorem lie_positiveGenerator_pow_negativeGenerator {i : I} {n : ℕ}
    (hn : lam (R.coroot i) = (n : K)) (j : I) :
    ⁅positiveGenerator R j,
      (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ (n + 1)) v⁆ = 0 := by
  by_cases hji : j = i
  · subst j
    have P : (isSl2Triple_generators hdiag hinj i).HasPrimitiveVectorWith v (n : K) :=
      ⟨hv0, hn ▸ mem_weightSpace_iff.mp hv (R.coroot i), hpos i⟩
    rw [P.lie_e_pow_succ_toEnd_f]
    simp
  · exact lie_positiveGenerator_pow_negativeGenerator_of_ne (hpos j) hji _

/-- In a simple highest-weight module of weight `λ` with `λ(hᵢ) = n`, the relation
`fᵢ^(n+1) v = 0` holds. Simplicity is over the full Kac–Moody algebra. -/
theorem pow_negativeGenerator_eq_zero_of_isIrreducible
    [LieModule.IsIrreducible K (PresentedLieAlgebra R) M] {i : I} {n : ℕ}
    (hn : lam (R.coroot i) = (n : K)) :
    (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ (n + 1)) v = 0 := by
  by_contra hw
  have hvgen := lieSpan_singleton_eq_top_of_ne_zero (R := K) (L := PresentedLieAlgebra R) hv0
  have hwgen := lieSpan_singleton_eq_top_of_ne_zero (R := K) (L := PresentedLieAlgebra R) hw
  have hwmem := pow_negativeGenerator_mem_weightSpace hv i (n + 1)
  have hwpos := lie_positiveGenerator_pow_negativeGenerator hdiag hinj hv0 hv hpos hn
  have hvbot : weightSpace R M lam ≠ ⊥ := fun hb => hv0 (by simpa [hb] using hv)
  have hwbot : weightSpace R M (lam - (n + 1) • R.root i) ≠ ⊥ :=
    fun hb => hw (by simpa [hb] using hwmem)
  have hle := rootLE_of_weightSpace_ne_bot hwmem hwpos hwgen hvbot
  have hle' := rootLE_of_weightSpace_ne_bot hv hpos hvgen hwbot
  have heq := hle.antisymm hle'
  have hroot := sub_eq_self.mp heq.symm
  have : HasUniqueDiv (Module.Dual K H) := .of_isTorsionFree K _
  exact R.root_linearIndependent.ne_zero i
    ((nsmul_eq_zero_iff_right (Nat.succ_ne_zero n)).mp hroot)

/-- Local nilpotence of `fᵢ` at a nonzero highest-weight vector forces the highest weight
on `hᵢ` to be a nonnegative integer. -/
theorem exists_nat_apply_coroot_of_pow_negativeGenerator_eq_zero {i : I} {k : ℕ}
    (hk : (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ k) v = 0) :
    ∃ n : ℕ, lam (R.coroot i) = (n : K) := by
  have P : (isSl2Triple_generators hdiag hinj i).HasPrimitiveVectorWith v
      (lam (R.coroot i)) := ⟨hv0, mem_weightSpace_iff.mp hv _, hpos i⟩
  exact P.exists_nat_of_pow_toEnd_f_eq_zero hk

end HighestWeight

section LocalNilpotence

variable (hpos : ∀ i, ⁅positiveGenerator R i, v⁆ = 0)
  (hgen : LieSubmodule.lieSpan K (PresentedLieAlgebra R) {v} = ⊤)

include hpos hgen in
/-- Every raising generator acts locally nilpotently on any cyclic highest-weight module,
including Verma modules. -/
theorem locallyNilpotent_positiveGenerator_of_highestWeight (i : I) (m : M) :
    ∃ n : ℕ, (toEnd K (PresentedLieAlgebra R) M (positiveGenerator R i) ^ n) m = 0 := by
  have htop : TauCeti.locallyNilpotentSubmodule K M (positiveGenerator R i)
      (locallyNilpotent_positiveGenerator R i) = ⊤ := by
    apply eq_top_of_mem_of_lieSpan_singleton_eq_top _ hgen
    exact TauCeti.mem_locallyNilpotentSubmodule.mpr ⟨1, by simpa using hpos i⟩
  exact TauCeti.mem_locallyNilpotentSubmodule.mp (htop ▸ LieSubmodule.mem_top m)

include hgen in
/-- A simple lowering generator acts locally nilpotently throughout a cyclic module as soon
as it annihilates the cyclic vector after finitely many steps. -/
theorem locallyNilpotent_negativeGenerator_of_pow_eq_zero {i : I} {k : ℕ}
    (hk : (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ k) v = 0) (m : M) :
    ∃ n : ℕ, (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ n) m = 0 := by
  have htop : TauCeti.locallyNilpotentSubmodule K M (negativeGenerator R i)
      (locallyNilpotent_negativeGenerator R i) = ⊤ := by
    apply eq_top_of_mem_of_lieSpan_singleton_eq_top _ hgen
    exact TauCeti.mem_locallyNilpotentSubmodule.mpr ⟨k, hk⟩
  exact TauCeti.mem_locallyNilpotentSubmodule.mp (htop ▸ LieSubmodule.mem_top m)

end LocalNilpotence

/-- A simple highest-weight module is integrable if and only if its highest weight has
nonnegative integral values on all simple coroots. -/
theorem isIntegrable_iff_of_isIrreducible [CharZero K]
    [LieModule.IsIrreducible K (PresentedLieAlgebra R) M]
    (hdiag : ∀ i, A i i = 2) (hinj : Function.Injective (cartanElement R))
    (hv0 : v ≠ 0) (hv : v ∈ weightSpace R M lam)
    (hpos : ∀ i, ⁅positiveGenerator R i, v⁆ = 0) :
    IsIntegrable R M ↔ ∀ i, ∃ n : ℕ, lam (R.coroot i) = (n : K) := by
  have hgen := lieSpan_singleton_eq_top_of_ne_zero (R := K) (L := PresentedLieAlgebra R) hv0
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := h.2.2 i v
    exact exists_nat_apply_coroot_of_pow_negativeGenerator_eq_zero hdiag hinj hv0 hv hpos hk
  · refine ⟨iSup_weightSpace_eq_top hv hgen,
      locallyNilpotent_positiveGenerator_of_highestWeight hpos hgen, fun i m => ?_⟩
    obtain ⟨n, hn⟩ := h i
    exact locallyNilpotent_negativeGenerator_of_pow_eq_zero hgen
      (pow_negativeGenerator_eq_zero_of_isIrreducible hdiag hinj hv0 hv hpos hn) m

/-- **Integrability of `L(λ)`.** For a generalized Cartan matrix, the simple highest-weight
module is integrable exactly for dominant integral highest weights. -/
theorem isIntegrable_irreducibleModule_iff [CharZero K] (lam : Module.Dual K H)
    (hdiag : ∀ i, A i i = 2) (hneg : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 → A j i = 0) :
    IsIntegrable R (IrreducibleModule R lam) ↔ ∀ i, ∃ n : ℕ, lam (R.coroot i) = (n : K) := by
  let := isIrreducible_irreducibleModule (R := R) lam hdiag hneg hzero
  exact isIntegrable_iff_of_isIrreducible hdiag (cartanElement_injective hdiag hneg hzero)
    (irreducibleGenerator_ne_zero lam hdiag hneg hzero)
    (irreducibleGenerator_mem_weightSpace R lam) (lie_positiveGenerator_irreducibleGenerator R lam)

end TauCeti.KacMoody
