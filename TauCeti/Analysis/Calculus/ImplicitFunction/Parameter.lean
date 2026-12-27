/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# The implicit function theorem with parameters, for a surjective partial derivative

Let `f : P × E → Z` be strictly differentiable at `u`, and suppose that its partial derivative in
the variable of `E` is onto. Then the solutions of `f (p, e) = z` near `u` are parametrized by the
parameter `p`, the value `z` and a further coordinate in a space `F` of dimension
`dim E - dim Z`: near `u` the map `(p, e) ↦ (p, f (p, e))` is completed by a coordinate with values
in `F` to an open partial homeomorphism
(`HasStrictFDerivAt.exists_openPartialHomeomorph_fst_prodMk`). When the partial derivative is
invertible, `F` is trivial and this is the usual implicit function theorem, which solves for `e` as
a function of `p`. If `f` is of class `C^n` at `u`, so are the solutions, as a function of `p`, `z`
and the further coordinate.

It is used for equations that degenerate at a boundary value of a parameter, such as the gluing
equations of broken gradient trajectories: they make sense, and have a surjective partial
derivative, at the value `0` of the gluing parameters, and the chart keeps the parameters among its
coordinates.

## Main results

* `HasStrictFDerivAt.exists_openPartialHomeomorph_fst_prodMk`: the chart
  `(p, e) ↦ ((p, f (p, e)), κ (p, e))`, whose inverse is as smooth at the image of `u` as `f` is at
  `u`.

## References

* S. Lang, *Real and Functional Analysis*, 3rd edition, Springer GTM 142, 1993, Chapter XIV
  (the implicit function theorem and local submersions).
-/

public section

open Function Module

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {P E Z F : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] [FiniteDimensional 𝕜 P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [FiniteDimensional 𝕜 Z]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **The implicit function theorem with parameters, for a surjective partial derivative.** Let
`f : P × E → Z` be strictly differentiable at `u`, with partial derivative in `E` onto `Z`, and let
`F` have dimension `dim E - dim Z`. Then some open partial homeomorphism `Ψ` around `u` has the form
`Ψ (p, e) = ((p, f (p, e)), κ (p, e))`, with `κ u = 0`. If `f` is of class `C^n` at `u`, then the
inverse of `Ψ` is of class `C^n` at `Ψ u`. -/
theorem HasStrictFDerivAt.exists_openPartialHomeomorph_fst_prodMk {f : P × E → Z}
    {f' : P × E →L[𝕜] Z} {u : P × E} (hf : HasStrictFDerivAt f f' u)
    (hsurj : Surjective fun e ↦ f' (0, e)) (hF : finrank 𝕜 E = finrank 𝕜 Z + finrank 𝕜 F) :
    ∃ Ψ : OpenPartialHomeomorph (P × E) ((P × Z) × F),
      u ∈ Ψ.source ∧ Ψ u = ((u.1, f u), 0) ∧ (∀ q, (Ψ q).1 = (q.1, f q)) ∧
        ∀ {n : WithTop ℕ∞}, ContDiffAt 𝕜 n f u → ContDiffAt 𝕜 n Ψ.symm (Ψ u) := by
  have : CompleteSpace (P × E) := FiniteDimensional.completeSpace 𝕜 _
  have : CompleteSpace (P × Z) := FiniteDimensional.completeSpace 𝕜 _
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 _
  have hH : HasStrictFDerivAt (fun q : P × E ↦ (q.1, f q))
      ((ContinuousLinearMap.fst 𝕜 P E).prod f') u := hasStrictFDerivAt_fst.prodMk hf
  set H' := (ContinuousLinearMap.fst 𝕜 P E).prod f'
  have hrange : H'.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ⟨p, z⟩ ↦ ?_
    obtain ⟨e, he⟩ := hsurj (z - f' (p, 0))
    refine ⟨(p, e), Prod.ext rfl ?_⟩
    have : f' (p, e) = f' (p, 0) + f' (0, e) := by rw [← map_add]; simp
    exact this.trans (by rw [show f' (0, e) = _ from he, add_sub_cancel])
  have hker : finrank 𝕜 H'.ker = finrank 𝕜 F := by
    have := LinearMap.finrank_add_finrank_ker_of_surjective (LinearMap.range_eq_top.1 hrange)
    rw [finrank_prod, finrank_prod] at this
    exact Nat.add_left_cancel (this.trans (by omega))
  -- The further coordinate is a projection to the kernel, centred at `u`, read in `F`.
  let e : H'.ker ≃L[𝕜] F := ContinuousLinearEquiv.ofFinrankEq hker
  have hcompl := H'.ker_closedComplemented_of_finiteDimensional_range
  let Φ := hH.implicitToOpenPartialHomeomorphOfComplemented _ _ hrange hcompl
  have hΦ : Φ u = ((u.1, f u), 0) :=
    hH.implicitToOpenPartialHomeomorphOfComplemented_self hrange hcompl
  let e' := ((ContinuousLinearEquiv.refl 𝕜 (P × Z)).prodCongr e).toHomeomorph
  have he' : e' ((u.1, f u), 0) = ((u.1, f u), 0) := Prod.ext rfl (map_zero e)
  refine ⟨Φ.transHomeomorph e',
    hH.mem_implicitToOpenPartialHomeomorphOfComplemented_source hrange hcompl,
    (congrArg e' hΦ).trans he',
    hH.implicitToOpenPartialHomeomorphOfComplemented_fst hrange hcompl, fun {n} hn ↦ ?_⟩
  have hsymm := hH.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm
    (contDiffAt_fst.prodMk hn) hrange hcompl
  refine ContDiffAt.comp (g := Φ.symm) _ ?_
    ((ContinuousLinearEquiv.refl 𝕜 (P × Z)).prodCongr e).symm.contDiff.contDiffAt
  convert hsymm using 1
  exact (e'.symm_apply_apply (Φ u)).trans hΦ
