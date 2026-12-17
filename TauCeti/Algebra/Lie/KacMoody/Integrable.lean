/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Irreducible
public import TauCeti.Algebra.Lie.Submodule.LocallyFinite
public import TauCeti.Algebra.Lie.DirectSum
import TauCeti.Algebra.Lie.Sl2.WeightString

/-!
# Integrable Kac–Moody modules and the highest-weight criterion

A weight module is integrable when every simple raising and lowering generator acts locally
nilpotently. A simple highest-weight module is integrable exactly when its highest weight takes
nonnegative integral values on all simple coroots. No finite-dimensionality assumption is made
on the algebra or its modules, so the result includes affine highest-weight modules.

Integrability is preserved by Lie submodules, surjective images (hence quotients and
isomorphisms), modules spanned by images of integrable modules, and arbitrary direct sums.
These closure results supply the integrability component of integrable category `O`.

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
open scoped DirectSum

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

namespace IsIntegrable

/-- Integrability passes to Lie submodules. -/
theorem lieSubmodule (hM : IsIntegrable R M) (P : LieSubmodule K (PresentedLieAlgebra R) M) :
    IsIntegrable R P := by
  have hnil (x : PresentedLieAlgebra R)
      (hx : ∀ m : M, ∃ n : ℕ, (toEnd K (PresentedLieAlgebra R) M x ^ n) m = 0)
      (m : P) : ∃ n : ℕ, (toEnd K (PresentedLieAlgebra R) P x ^ n) m = 0 := by
    obtain ⟨n, hn⟩ := hx (m : M)
    exact ⟨n, P.injective_incl (by
      simpa only [← toEnd_pow_apply_map P.incl, LieSubmodule.incl_apply,
        Submodule.coe_zero] using hn)⟩
  exact ⟨P.iSup_kacMoodyWeightSpace_eq_top hM.1,
    fun i => hnil _ (hM.2.1 i), fun i => hnil _ (hM.2.2 i)⟩

/-- A module spanned by images of integrable modules is integrable. -/
theorem of_iSup_range_eq_top {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, LieRingModule (PresentedLieAlgebra R) (V i)]
    [∀ i, LieModule K (PresentedLieAlgebra R) (V i)]
    (h : ∀ i, IsIntegrable R (V i)) (f : ∀ i, V i →ₗ⁅K,PresentedLieAlgebra R⁆ M)
    (hf : (⨆ i, LinearMap.range (f i : V i →ₗ[K] M)) = ⊤) : IsIntegrable R M := by
  have hnil (x : PresentedLieAlgebra R)
      (hx : ∀ y, ∃ n : ℕ, (ad K (PresentedLieAlgebra R) x ^ n) y = 0)
      (hv : ∀ i m, ∃ n : ℕ, (toEnd K (PresentedLieAlgebra R) (V i) x ^ n) m = 0)
      (m : M) : ∃ n : ℕ, (toEnd K (PresentedLieAlgebra R) M x ^ n) m = 0 := by
    have htop : (locallyNilpotentSubmodule K M x hx).toSubmodule = ⊤ := by
      apply top_unique
      rw [← hf]
      refine iSup_le fun i => ?_
      rintro _ ⟨v, rfl⟩
      obtain ⟨n, hn⟩ := hv i v
      exact mem_locallyNilpotentSubmodule.mpr
        ⟨n, by simp only [LieModuleHom.coe_toLinearMap, toEnd_pow_apply_map (f i),
          hn, map_zero]⟩
    have hm : m ∈ (locallyNilpotentSubmodule K M x hx).toSubmodule := by
      rw [htop]
      exact Submodule.mem_top
    exact mem_locallyNilpotentSubmodule.mp hm
  refine ⟨?_, fun i => hnil _ (locallyNilpotent_positiveGenerator R i)
    (fun j => (h j).2.1 i), fun i => hnil _ (locallyNilpotent_negativeGenerator R i)
    (fun j => (h j).2.2 i)⟩
  exact iSup_weightSpace_eq_top_of_iSup_range_eq_top f (fun i => (h i).1) hf

/-- A surjective image of an integrable module is integrable. -/
theorem of_surjective {N : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (PresentedLieAlgebra R) N] [LieModule K (PresentedLieAlgebra R) N]
    (hM : IsIntegrable R M) (f : M →ₗ⁅K,PresentedLieAlgebra R⁆ N)
    (hf : Function.Surjective f) : IsIntegrable R N :=
  of_iSup_range_eq_top (ι := Unit) (fun _ => hM) (fun _ => f)
    (by simpa using LinearMap.range_eq_top.mpr hf)

/-- Integrability passes to quotients by Lie submodules. -/
theorem quotient (hM : IsIntegrable R M) (P : LieSubmodule K (PresentedLieAlgebra R) M) :
    IsIntegrable R (M ⧸ P) :=
  hM.of_surjective (LieSubmodule.Quotient.mk' P) (LieSubmodule.Quotient.surjective_mk' P)

/-- Integrability is invariant under Lie module isomorphisms. -/
theorem of_equiv {N : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule (PresentedLieAlgebra R) N] [LieModule K (PresentedLieAlgebra R) N]
    (hM : IsIntegrable R M) (e : M ≃ₗ⁅K,PresentedLieAlgebra R⁆ N) : IsIntegrable R N :=
  hM.of_surjective e.toLieModuleHom e.surjective

/-- A direct sum of integrable modules is integrable. -/
theorem directSum {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, LieRingModule (PresentedLieAlgebra R) (V i)]
    [∀ i, LieModule K (PresentedLieAlgebra R) (V i)] (h : ∀ i, IsIntegrable R (V i)) :
    IsIntegrable R (⨁ i, V i) := by
  classical
  refine of_iSup_range_eq_top h (DirectSum.lieModuleOf K ι (PresentedLieAlgebra R) V) ?_
  exact DirectSum.iSup_range_lieModuleOf_eq_top K ι (PresentedLieAlgebra R) V

end IsIntegrable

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
  · refine ⟨iSup_weightSpace_eq_top hv hgen,
      fun i => locallyNilpotent_positiveGenerator_of_highestWeight hgen (hpos i), fun i m => ?_⟩
    obtain ⟨n, hn⟩ := h i
    exact locallyNilpotent_negativeGenerator_of_pow_eq_zero hgen
      (pow_negativeGenerator_eq_zero_of_isIrreducible (hdiag i) hv hpos hn) m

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
