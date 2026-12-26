/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Basic
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-!
# Symmetrizers under extension of scalars

Let `P` be a crystallographic root pairing over a ring `R` of characteristic zero, on `M` and `N`
with `N` finite and free, and let `S` be an `R`-algebra of characteristic zero with
`algebraMap R S` injective. The extension of scalars `P.baseChange S` has the same symmetrizers as
`P` (`RootPairing.isSymmetrizer_baseChange_iff`), because it has the same integral pairing values.

If `P` is finite and `K` is a field, every symmetrizer `d` comes from a form: there is a symmetric
`R`-bilinear form `B` on `M` with values in `K` and `B(β, x) = d_β ⟨x, β^∨⟩` for every root `β`
(`RootPairing.IsSymmetrizer.exists_bilinForm`). The roots need not span `M`. In general `B` cannot
be chosen with values in `R`: for the weight lattice of `SL₂` and `d = 1`, `B(ϖ, ϖ) = 1/2`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.
-/

public section

open TensorProduct

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (S : Type*) [CommRing S] [Algebra R S] [FaithfulSMul R S]
  [Module.Free R N] [Module.Finite R N]

/-- The symmetrizers of the extension of scalars are the symmetrizers of the root pairing. -/
@[simp]
theorem isSymmetrizer_baseChange_iff [CharZero R] [CharZero S] [P.IsCrystallographic]
    {d : ι → ℕ} : (P.baseChange S).IsSymmetrizer d ↔ P.IsSymmetrizer d := by
  refine ⟨fun hd ↦ ⟨hd.pos, fun i j ↦ ?_⟩, fun hd ↦ ⟨hd.pos, fun i j ↦ ?_⟩⟩
  · simpa only [baseChange_pairingIn] using hd.mul_pairingIn i j
  · simpa only [baseChange_pairingIn] using hd.mul_pairingIn i j

/-- **A symmetrizer comes from a symmetric form**: for a symmetrizer `d` of a finite
crystallographic root pairing over `R`, with a finite free coweight module, and a field `K`
containing `R`, some symmetric `R`-bilinear form `B` on the weights with values
in `K` satisfies `B(β, x) = d_β ⟨x, β^∨⟩` for every root `β` and every weight `x`. The roots need
not span the weights. -/
theorem IsSymmetrizer.exists_bilinForm [Finite ι] [CharZero R] {P : RootPairing ι R M N}
    [P.IsCrystallographic] {d : ι → ℕ} (hd : P.IsSymmetrizer d) (K : Type*) [Field K]
    [Algebra R K] [FaithfulSMul R K] :
    ∃ B : M →ₗ[R] M →ₗ[R] K, (∀ x y, B x y = B y x) ∧
      ∀ i x, B (P.root i) x = d i * algebraMap R K (P.coroot' i x) := by
  have := Fintype.ofFinite ι
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R K)
  obtain ⟨ψ, hψ, hψ'⟩ := ((isSymmetrizer_baseChange_iff P K).mpr hd).exists_linearEquiv
  -- `C(x, y) = ⟨x, ψ y⟩` has the right values when either argument is a root; symmetrize it
  let C : K ⊗[R] M →ₗ[K] K ⊗[R] M →ₗ[K] K := (P.baseChange K).toLinearMap.compl₂ ψ.toLinearMap
  let B : M →ₗ[R] M →ₗ[R] K := ((2⁻¹ : K) • (C + C.flip)).restrictScalars₁₂ R R |>.compl₁₂
    (TensorProduct.mk R K M 1) (TensorProduct.mk R K M 1)
  have hBC (x y : M) : B x y = 2⁻¹ * (C (1 ⊗ₜ x) (1 ⊗ₜ y) + C (1 ⊗ₜ y) (1 ⊗ₜ x)) := by
    simp [B, mul_add]
  refine ⟨B, fun x y ↦ by rw [hBC, hBC, add_comm], fun i x ↦ ?_⟩
  have h₁ : C (1 ⊗ₜ P.root i) (1 ⊗ₜ x) = d i * algebraMap R K (P.coroot' i x) := by
    simpa [C, root'] using hψ' i (1 ⊗ₜ x)
  have h₂ : C (1 ⊗ₜ x) (1 ⊗ₜ P.root i) = d i * algebraMap R K (P.coroot' i x) := by
    have h := congrArg ((P.baseChange K).toLinearMap (1 ⊗ₜ x)) (hψ i)
    simpa [C] using h
  rw [hBC, h₁, h₂, ← two_mul, inv_mul_cancel_left₀ two_ne_zero]

end RootPairing
