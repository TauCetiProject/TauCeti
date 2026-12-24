/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The implicit function theorem with parameters, for a surjective partial derivative

Let `f : P × E → Z` be strictly differentiable at `u`, and suppose that its partial derivative in
the variable of `E` is onto. Then the solutions of `f (p, e) = z` near `u` are parametrized by the
parameter `p`, the value `z` and a further coordinate in a space `F` of dimension
`dim E - dim Z`: near `u` the map `(p, e) ↦ (p, f (p, e))` is completed by a coordinate with values
in `F` to an open partial homeomorphism
(`HasStrictFDerivAt.exists_openPartialHomeomorph_fst_prodMk`). When the partial derivative is
invertible, `F` is trivial and this is the usual implicit function theorem, which solves for `e` as
a function of `p`.

It is used for equations that degenerate at a boundary value of a parameter, such as the gluing
equations of broken gradient trajectories: they make sense, and have a surjective partial
derivative, at the value `0` of the gluing parameters, and the chart keeps the parameters among its
coordinates.

## Main results

* `HasStrictFDerivAt.exists_openPartialHomeomorph_fst_prodMk`: the chart
  `(p, e) ↦ ((p, f (p, e)), κ (p, e))`.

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
`Ψ (p, e) = ((p, f (p, e)), κ (p, e))`, with `κ u = 0`. -/
theorem HasStrictFDerivAt.exists_openPartialHomeomorph_fst_prodMk {f : P × E → Z}
    {f' : P × E →L[𝕜] Z} {u : P × E} (hf : HasStrictFDerivAt f f' u)
    (hsurj : Surjective fun e ↦ f' (0, e)) (hF : finrank 𝕜 E = finrank 𝕜 Z + finrank 𝕜 F) :
    ∃ Ψ : OpenPartialHomeomorph (P × E) ((P × Z) × F),
      u ∈ Ψ.source ∧ Ψ u = ((u.1, f u), 0) ∧ ∀ q, (Ψ q).1 = (q.1, f q) := by
  have : CompleteSpace (P × E) := FiniteDimensional.completeSpace 𝕜 _
  have hH : HasStrictFDerivAt (fun q : P × E ↦ (q.1, f q))
      ((ContinuousLinearMap.fst 𝕜 P E).prod f') u := hasStrictFDerivAt_fst.prodMk hf
  set H' := (ContinuousLinearMap.fst 𝕜 P E).prod f'
  have hrange : H'.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ⟨p, z⟩ ↦ ?_
    obtain ⟨e, he⟩ := hsurj (z - f' (p, 0))
    refine ⟨(p, e), Prod.ext rfl ?_⟩
    have : f' (p, e) = f' (p, 0) + f' (0, e) := by rw [← map_add]; simp
    exact this.trans (by rw [show f' (0, e) = _ from he, add_sub_cancel])
  -- The kernel of the derivative has the dimension of `F`. Rank-nullity is stated for linear
  -- maps, and Mathlib has no lemma carrying `range` and `ker` along the coercion of `H'` to a
  -- linear map, so `hr` and the `change` identify the two forms by unfolding that coercion.
  have hker : finrank 𝕜 H'.ker = finrank 𝕜 F := by
    have h := LinearMap.finrank_range_add_finrank_ker (H' : P × E →ₗ[𝕜] P × Z)
    have hr : LinearMap.range (H' : P × E →ₗ[𝕜] P × Z) = ⊤ := hrange
    rw [hr, finrank_top, finrank_prod, finrank_prod] at h
    change finrank 𝕜 (LinearMap.ker (H' : P × E →ₗ[𝕜] P × Z)) = _
    omega
  let e : H'.ker ≃L[𝕜] F := ContinuousLinearEquiv.ofFinrankEq hker
  refine ⟨(hH.implicitToOpenPartialHomeomorph _ H' hrange).transHomeomorph
    ((Homeomorph.refl _).prodCongr e.toHomeomorph), ?_, ?_, fun q ↦ ?_⟩
  · simpa using hH.mem_implicitToOpenPartialHomeomorph_source hrange
  · simp
  · simp
