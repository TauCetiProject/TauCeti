/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.LoopLimit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold

/-!
# Loops along the ends of the pair of pants, read with the time of the end

In the positive end chart `φ'_q(s, t) = φ_q(±s, ±t)` of an end `q` of the pair of pants
(`TauCeti.Floer.positiveEndChart`), the output end runs backwards in time: a Floer solution `w` is
there asymptotic to orbits of the end Hamiltonian `H'_q(t, x) = ±H_q(±t, x)`
(`TauCeti.Floer.positiveEndHamiltonian`). Caps and actions refer to the orbits of `H_q` itself, so
the loops have to be read with the time `±t` of the end. This file shows that convergence of the
angular derivatives of `w` to those of the stationary cylinder over an orbit of `H'_q` gives `C¹`
convergence of the loops read in this way (`TauCeti.Floer.HasLoopLimit`), as an instance of
`TauCeti.Floer.HasLoopLimit.comp_mul_of_mem_periodicSolutions` with the factor `±1`.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.hasLoopLimit_endSign_mul`: the loops `t ↦ w (s, ±t)`
  converge in `C¹` to the orbit `t ↦ x (±t)` of `H_q`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the convergence of finite-energy solutions to orbits.
-/

public section

open Filter Function Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {H : Puncture → ℝ → M → ℝ} {q : Puncture}

/-- **`C¹` convergence with the time of the end.** Let `x` be a one-periodic orbit of the positive
end Hamiltonian `H'_q`, and let `w` be `C¹` beyond some height, with derivatives in the angular
direction `(0, ±1)` converging in the tangent bundle to those of the stationary cylinder over `x`,
as for a Floer solution read in the positive end chart of `q`. Then the loops `t ↦ w (s, ±t)`, with
the sign of `q`, converge in `C¹` to the orbit `t ↦ x (±t)` of `H_q`. -/
theorem IsNondegenerate.hasLoopLimit_endSign_mul (hω : ω.IsNondegenerate)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q))) {x : ℝ → M}
    (hx : x ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1)
    {w : ℝ × ℝ → M} {a : ℝ} (hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w (Ioi a ×ˢ univ))
    (h : ∀ t : ℝ, Tendsto
      (fun z ↦ (⟨w z, mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, q.endSign)⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 t)
      (𝓝 ⟨x t, q.endSign • ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)⟩)) :
    HasLoopLimit I (fun z ↦ w (z.1, q.endSign * z.2)) fun t ↦ x (q.endSign * t) := by
  refine .comp_mul_of_mem_periodicSolutions (a := a)
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs)
    (mem_periodicSolutions_comp_endSign_mul hx) (hw.mono fun z hz ↦ ⟨hz, mem_univ _⟩) fun t ↦ ?_
  -- The angular derivative `(0, ±1)` sees the orbit of `H'_q` at `±t`, that of `H_q` at `t`.
  have h' := h (q.endSign * t)
  simp only [hamiltonianVectorField_positiveEndHamiltonian_endSign_mul, smul_smul, endSign_mul_self,
    one_smul] at h'
  exact h'

end TauCeti.SmoothTwoForm
