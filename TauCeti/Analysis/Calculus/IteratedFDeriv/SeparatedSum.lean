/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Iterated derivatives of separated sums

For functions `φ : E → G` and `ψ : F → G`, the *separated sum* `φ ∘ Prod.fst + ψ ∘ Prod.snd` on
`E × F` depends on the two factors separately. At a point `(a, b)` where `φ` and `ψ` are `C^n`, its
`n`-th derivative is the sum of those of the summands, each reading only its own components:

`Dⁿ(φ ∘ fst + ψ ∘ snd)(a, b) (m₁, …, mₙ) = Dⁿφ(a) (m₁.1, …, mₙ.1) + Dⁿψ(b) (m₁.2, …, mₙ.2)`

(`TauCeti.iteratedFDeriv_comp_fst_add_comp_snd_apply`). In particular all mixed derivatives
vanish. The second derivative is `TauCeti.fderiv_fderiv_comp_fst_add_comp_snd`.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F G : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G]

/-- **Iterated derivatives of a separated sum.** If `φ` is `C^n` at `a` and `ψ` is `C^n` at `b`,
the `n`-th derivative of `φ ∘ Prod.fst + ψ ∘ Prod.snd` at `(a, b)` is the sum of the `n`-th
derivative of `φ` at `a` on the first components and that of `ψ` at `b` on the second
components. -/
theorem iteratedFDeriv_comp_fst_add_comp_snd_apply {φ : E → G} {ψ : F → G} {a : E} {b : F}
    {n : ℕ} (hφ : ContDiffAt 𝕜 n φ a) (hψ : ContDiffAt 𝕜 n ψ b) (m : Fin n → E × F) :
    iteratedFDeriv 𝕜 n (φ ∘ Prod.fst + ψ ∘ Prod.snd) (a, b) m =
      iteratedFDeriv 𝕜 n φ a (fun i ↦ (m i).1) + iteratedFDeriv 𝕜 n ψ b (fun i ↦ (m i).2) := by
  have h₁ : iteratedFDeriv 𝕜 n (φ ∘ Prod.fst) (a, b) =
      (iteratedFDeriv 𝕜 n φ a).compContinuousLinearMap fun _ ↦ ContinuousLinearMap.fst 𝕜 E F :=
    (ContinuousLinearMap.fst 𝕜 E F).iteratedFDeriv_comp_right_of_rightInverse
      (ContinuousLinearMap.inl 𝕜 E F) (fun _ ↦ rfl) φ (a, b)
  have h₂ : iteratedFDeriv 𝕜 n (ψ ∘ Prod.snd) (a, b) =
      (iteratedFDeriv 𝕜 n ψ b).compContinuousLinearMap fun _ ↦ ContinuousLinearMap.snd 𝕜 E F :=
    (ContinuousLinearMap.snd 𝕜 E F).iteratedFDeriv_comp_right_of_rightInverse
      (ContinuousLinearMap.inr 𝕜 E F) (fun _ ↦ rfl) ψ (a, b)
  rw [iteratedFDeriv_add_apply (hφ.comp _ contDiffAt_fst) (hψ.comp _ contDiffAt_snd), h₁, h₂]
  simp only [add_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

end TauCeti
