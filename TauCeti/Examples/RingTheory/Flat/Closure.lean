/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UpperTriangular.Quotient
public import TauCeti.RingTheory.Flat.Balanced.Closure

import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.Projective.Rat
import TauCeti.RingTheory.Flat.NonZeroDivisors

/-!
# Flat and non-flat modules over `ℤ` and over upper triangular matrices

Examples of flat modules that are not projective and of modules that are not flat, over `ℤ` and over
the ring of upper triangular `2 × 2` matrices.

* **Abelian groups.** `ℚ` is flat over `ℤ`, being torsion-free over a Dedekind domain, but not
  projective, since every `ℤ`-linear map `ℚ → ℤ` vanishes (`TauCeti.not_projective_int_rat`). For
  `n ≥ 2`, `ℤ ⧸ n` is not flat, since flat modules over a domain are torsion-free
  (`TauCeti.not_flat_int_zmod`).
* **Upper triangular matrices.** Let `T` be the ring of upper triangular `2 × 2` matrices over a
  ring `A`, and `J = T E₀₁` the ideal of matrices supported at the entry `(0, 1)`, the Jacobson
  radical of `T₂(k)` for a field `A = k`. The left module `T ⧸ J` is the product of
  `T ⧸ T E₁₁` and `T ⧸ (T E₀₀ + T E₀₁)`
  (`TauCeti.UpperTriangularTwo.quotientSpanSingletonEquivProd`), which are simple when
  `A` is a division ring. The first is projective, since `E₁₁` is idempotent
  (`TauCeti.UpperTriangularTwo.projective_quotient_span_singleton_single_one_one`). The second is
  not flat when `A` is nontrivial
  (`TauCeti.UpperTriangularTwo.not_balancedFlat_quotient_span_pair`): its kernel
  `K = T E₀₀ + T E₀₁` contains `E₀₁ ∈ J • T` but `J • K = 0`, against the ideal-intersection
  criterion `K ⊓ J • T = J • K` (`LinearMap.ker_inf_smul_top_eq_smul_of_balancedFlat`).

## References

* T. Y. Lam, *Lectures on modules and rings*, Grad. Texts in Math. 189, Springer, 1999:
  Proposition (4.14), p. 126, for the ideal-intersection criterion; Proposition (4.18), p. 127,
  for flat modules being torsion-free; and Proposition (4.20), p. 127, for torsion-free abelian
  groups being flat.
-/

public section

noncomputable section

open Matrix TauCeti.Module

universe u

namespace TauCeti

/-! ### Abelian groups -/

/-- `ℚ` is flat over `ℤ`. -/
example : BalancedFlat ℤ ℚ := inferInstance

/-- `ℚ` is not projective over `ℤ`. -/
example : ¬ Module.Projective ℤ ℚ := not_projective_int_rat

/-- `ℤ ⧸ n` is not flat over `ℤ` for `n ≥ 2`. -/
example (n : ℕ) (hn : 2 ≤ n) : ¬ BalancedFlat ℤ (ZMod n) := by
  rw [balancedFlat_iff_flat]
  exact not_flat_int_zmod hn

/-! ### Upper triangular `2 × 2` matrices -/

namespace UpperTriangularTwo

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A]

local notation "T" => blockTriangularSubalgebra R A (id : Fin 2 → Fin 2)

local notation "M₂" => Matrix (Fin 2) (Fin 2) A

/-- **The non-flat summand.** Over a nontrivial ring `A`, the left module
`T ⧸ (T E₀₀ + T E₀₁)` is not flat: for `K = T E₀₀ + T E₀₁` and `J = T E₀₁`, the matrix unit
`E₀₁` lies in `K ⊓ J • T`, but `J • K = 0`. See Lam, *Lectures on modules and rings*, (4.14). -/
theorem not_balancedFlat_quotient_span_pair [Nontrivial A] {d e : T}
    (hd : (d : M₂) = single 0 0 1) (he : (e : M₂) = single 0 1 1) :
    ¬ BalancedFlat T (T ⧸ Ideal.span {d, e}) := by
  intro _
  have h := LinearMap.ker_inf_smul_top_eq_smul_of_balancedFlat (Ideal.span {e})
    (Ideal.span {d, e}).mkQ (Submodule.mkQ_surjective _)
  rw [Submodule.ker_mkQ] at h
  have hbot : Ideal.span {e} • Ideal.span {d, e} = ⊥ := by
    refine eq_bot_iff.2 (Submodule.smul_le.2 fun r hr x hx ↦ ?_)
    have hr := (mem_span_singleton_iff he r).1 hr
    have hx := (mem_span_pair_iff_apply_one_one hd he x).1 hx
    rw [Submodule.mem_bot, smul_eq_mul]
    refine ext ?_ ?_ ?_ <;> simp [Matrix.mul_apply, hr.1, hr.2, hx]
  have hmem : e ∈ Ideal.span {d, e} ⊓ Ideal.span {e} • (⊤ : Submodule T T) :=
    Submodule.mem_inf.2 ⟨Submodule.subset_span (by simp), by
      simpa only [smul_eq_mul, mul_one] using Submodule.smul_mem_smul (M := T)
        (Ideal.mem_span_singleton_self e) (Submodule.mem_top (x := (1 : T)))⟩
  rw [h, hbot, Submodule.mem_bot] at hmem
  simpa [he] using congrArg (fun x : T ↦ (x : M₂) 0 1) hmem

end UpperTriangularTwo

/-- Over a field `k`, the quotient of `T₂(k)` by its radical `J = k E₀₁` is the product of a
projective simple module and a simple module which is not flat. -/
example (k : Type u) [Field k] :
    let T₂ := blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)
    let d : T₂ := ⟨single 0 0 1, blockTriangular_single le_rfl 1⟩
    let e : T₂ := ⟨single 0 1 1, blockTriangular_single (by decide) 1⟩
    let f : T₂ := ⟨single 1 1 1, blockTriangular_single le_rfl 1⟩
    Nonempty ((T₂ ⧸ Ideal.span {e}) ≃ₗ[T₂] (T₂ ⧸ Ideal.span {f}) × (T₂ ⧸ Ideal.span {d, e})) ∧
      IsSimpleModule T₂ (T₂ ⧸ Ideal.span {f}) ∧ Module.Projective T₂ (T₂ ⧸ Ideal.span {f}) ∧
      IsSimpleModule T₂ (T₂ ⧸ Ideal.span {d, e}) ∧ ¬ BalancedFlat T₂ (T₂ ⧸ Ideal.span {d, e}) :=
  ⟨⟨UpperTriangularTwo.quotientSpanSingletonEquivProd rfl rfl rfl⟩,
    UpperTriangularTwo.isSimpleModule_quotient_span_singleton_single_one_one rfl,
    UpperTriangularTwo.projective_quotient_span_singleton_single_one_one rfl,
    UpperTriangularTwo.isSimpleModule_quotient_span_pair rfl rfl,
    UpperTriangularTwo.not_balancedFlat_quotient_span_pair rfl rfl⟩

end TauCeti
