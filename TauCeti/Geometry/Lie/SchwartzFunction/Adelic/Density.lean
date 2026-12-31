/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.TestFunction
import TauCeti.Geometry.Lie.SchwartzFunction.Density

/-!
# Adelic test functions are dense in the adelic Schwartz functions

Let `G` be a finite-dimensional real Lie group with a height `H` that tends to infinity at infinity,
and let `Gf` be a Hausdorff topological group. Then every adelic Schwartz function on `G × Gf` is
the limit of a sequence of adelic test functions
(`TauCeti.AdelicSchwartzFunction.exists_tendsto_ofTestFunction`). So the adelic test functions are
dense (`TauCeti.AdelicSchwartzFunction.denseRange_ofTestFunction`). When a negative power of `H` is
integrable, their image is closed under convolution
(`TauCeti.AdelicSchwartzFunction.ofTestFunction_convolution`), and is therefore a dense subalgebra
of the convolution algebra of adelic Schwartz functions.

By linearity it is enough to approximate a pure tensor `a ⊗ f`, and there the statement is that of
the Lie group `G`, since `a ⊗ f` depends continuously on `a`.

## Main results

* `TauCeti.AdelicSchwartzFunction.exists_tendsto_ofTestFunction`: an adelic Schwartz function is the
  limit of a sequence of adelic test functions.
* `TauCeti.AdelicSchwartzFunction.denseRange_ofTestFunction`: adelic test functions are dense.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard, M. Zydor, *The global Gan-Gross-Prasad conjecture for
  unitary groups: the endoscopic case*, §2.5.2, p. 17.
-/

public section

open Filter Function LocallyConstant Set Topology
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.AdelicSchwartzFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {H : GroupHeight G} {Gf : Type*} [Group Gf] [TopologicalSpace Gf] [IsTopologicalGroup Gf]
  [T2Space Gf]

/-- **An adelic Schwartz function is the limit of a sequence of adelic test functions**, if the
height tends to infinity at infinity. -/
theorem exists_tendsto_ofTestFunction (hH : Tendsto H (cocompact G) atTop)
    (Φ : AdelicSchwartzFunction I H Gf) :
    ∃ F : ℕ → AdelicTestFunction I G Gf,
      Tendsto (fun n ↦ ofTestFunction I H Gf (F n)) atTop (𝓝 Φ) := by
  induction Φ using induction_on_tmul with
  | tmul a f =>
    obtain ⟨u, hu⟩ := LieSchwartzFunction.exists_tendsto_ofTestFunction hH a
    refine ⟨fun n ↦ u n ⊗ₜ[ℂ] f, ?_⟩
    simpa only [ofTestFunction_tmul, comp_def] using
      ((continuous_tensorEquiv_tmul I H f).tendsto a).comp hu
  | add Φ Ψ hΦ hΨ =>
    obtain ⟨F, hF⟩ := hΦ
    obtain ⟨F', hF'⟩ := hΨ
    exact ⟨F + F', by simpa only [Pi.add_apply, map_add] using hF.add hF'⟩

/-- **Adelic test functions are dense in the adelic Schwartz functions**, if the height tends to
infinity at infinity. -/
theorem denseRange_ofTestFunction (hH : Tendsto H (cocompact G) atTop) :
    DenseRange (ofTestFunction I H Gf) := fun Φ ↦
  let ⟨_, hF⟩ := exists_tendsto_ofTestFunction hH Φ
  mem_closure_of_tendsto hF (.of_forall fun _ ↦ mem_range_self _)

end TauCeti.AdelicSchwartzFunction
