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

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
/-- The kernel of a surjective continuous linear map `V → W` has the dimension of `F`, if
`dim V = dim W + dim F`. Rank-nullity is stated for linear maps, and Mathlib has no lemma carrying
`range` and `ker` along the coercion of a continuous linear map to a linear map, so `hr` and the
`change` identify the two forms by unfolding that coercion. -/
private theorem finrank_ker_eq_of_range_eq_top {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {T : V →L[𝕜] W} (hT : T.range = ⊤) (h : finrank 𝕜 V = finrank 𝕜 W + finrank 𝕜 F) :
    finrank 𝕜 T.ker = finrank 𝕜 F := by
  have h' := LinearMap.finrank_range_add_finrank_ker (T : V →ₗ[𝕜] W)
  have hr : LinearMap.range (T : V →ₗ[𝕜] W) = ⊤ := hT
  rw [hr, finrank_top] at h'
  change finrank 𝕜 (LinearMap.ker (T : V →ₗ[𝕜] W)) = _
  omega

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
  have hker : finrank 𝕜 H'.ker = finrank 𝕜 F :=
    finrank_ker_eq_of_range_eq_top hrange (by rw [finrank_prod, finrank_prod]; omega)
  let e : H'.ker ≃L[𝕜] F := ContinuousLinearEquiv.ofFinrankEq hker
  -- The further coordinate is a projection to the kernel, centred at `u`.
  obtain ⟨π, hπ⟩ := H'.ker_closedComplemented_of_finiteDimensional_range
  let D : ImplicitFunctionData 𝕜 (P × E) (P × Z) F :=
    { leftFun := fun q ↦ (q.1, f q)
      leftDeriv := H'
      rightFun := fun q ↦ e (π (q - u))
      rightDeriv := (e : H'.ker →L[𝕜] F).comp π
      pt := u
      hasStrictFDerivAt_leftFun := hH
      hasStrictFDerivAt_rightFun := ((e : H'.ker →L[𝕜] F).comp π).hasStrictFDerivAt.comp u
        ((hasStrictFDerivAt_id u).sub_const u)
      range_leftDeriv := hrange
      range_rightDeriv := LinearMap.range_eq_top.2 (e.surjective.comp fun v ↦ ⟨v, hπ v⟩)
      isCompl_ker := by
        have hk : ((e : H'.ker →L[𝕜] F).comp π).ker = π.ker := by
          ext v
          simp
        rw [hk]
        exact LinearMap.isCompl_of_proj hπ }
  have hD0 : D.toOpenPartialHomeomorph u = ((u.1, f u), 0) := by
    simp [D, ImplicitFunctionData.toOpenPartialHomeomorph_apply]
  have hu : u ∈ D.toOpenPartialHomeomorph.source := D.pt_mem_toOpenPartialHomeomorph_source
  refine ⟨D.toOpenPartialHomeomorph, hu, hD0,
    fun q ↦ congrArg Prod.fst (D.toOpenPartialHomeomorph_apply q), fun {n} hn ↦ ?_⟩
  have hinv := D.toOpenPartialHomeomorph.left_inv hu
  have hcoe : (D.toOpenPartialHomeomorph : P × E → (P × Z) × F) =
      fun q ↦ ((q.1, f q), e (π (q - u))) := funext D.toOpenPartialHomeomorph_apply
  refine D.toOpenPartialHomeomorph.contDiffAt_symm (D.toOpenPartialHomeomorph.map_source hu)
    (by rw [hinv, D.toOpenPartialHomeomorph_coe]; exact D.hasStrictFDerivAt.hasFDerivAt) ?_
  rw [hinv, hcoe]
  exact (contDiffAt_fst.prodMk hn).prodMk (((e : H'.ker →L[𝕜] F).comp π).contDiff.contDiffAt.comp u
    (contDiffAt_id.sub contDiffAt_const))
