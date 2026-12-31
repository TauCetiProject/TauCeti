/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Convolution
public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.TestFunction
import TauCeti.Topology.Algebra.Support

/-!
# Checks for adelic Schwartz functions

* For a Schwartz function `a` on `G`, the pure tensor `a ⊗ 1_J` is an adelic Schwartz function with
  the value `a g` at `(g, h)` for `h ∈ J` and `0` for `h ∉ J`. If `a` does not have compact support,
  neither does `a ⊗ 1_J`, so it is not an adelic test function.
* The convolution of `a ⊗ 1_J` and `b ⊗ 1_J` is `ν J • (a * b) ⊗ 1_J`. So on the functions of level
  and support `J` it is, up to the volume of `J`, the convolution of Schwartz functions on `G`.
* A nonzero constant function is not an adelic Schwartz function if the height is unbounded.
-/

public section

open Function LocallyConstant MeasureTheory TauCeti TauCeti.AdelicSchwartzFunction
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.Examples.AdelicSchwartzFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {H : GroupHeight G} {Gf : Type*} [TopologicalSpace Gf] [Group Gf] [IsTopologicalGroup Gf]
  [T2Space Gf] (J : OpenSubgroup Gf) (hJ : IsCompact (J : Set Gf))

/-- The indicator `1_J` of a compact open subgroup. -/
noncomputable abbrev ind : compactlySupported ℂ Gf ℂ :=
  ⟨compactOpenIndicator (J.toCompactOpens hJ) 1, compactOpenIndicator_mem_compactlySupported _ 1⟩

/-- `(a ⊗ 1_J) (g, h) = a g` for `h ∈ J`. -/
theorem tensor_ind_of_mem (a : LieSchwartzFunction I H) (g : G) {h : Gf} (hh : h ∈ J) :
    tensorEquiv I H Gf (a ⊗ₜ[ℂ] ind J hJ) (g, h) = a g := by
  rw [tensorEquiv_tmul_apply, compactOpenIndicator_of_mem (OpenSubgroup.mem_toCompactOpens.2 hh),
    mul_one]

/-- `(a ⊗ 1_J) (g, h) = 0` for `h ∉ J`. -/
example (a : LieSchwartzFunction I H) (g : G) {h : Gf} (hh : h ∉ J) :
    tensorEquiv I H Gf (a ⊗ₜ[ℂ] ind J hJ) (g, h) = 0 := by
  rw [tensorEquiv_tmul_apply,
    compactOpenIndicator_of_notMem (mt OpenSubgroup.mem_toCompactOpens.1 hh), mul_zero]

/-- If `a` does not have compact support, `a ⊗ 1_J` is not an adelic test function. -/
example [FiniteDimensional ℝ E] (a : LieSchwartzFunction I H) (ha : ¬ HasCompactSupport a) :
    tensorEquiv I H Gf (a ⊗ₜ[ℂ] ind J hJ) ∉ LinearMap.range (ofTestFunction I H Gf) := by
  rw [mem_range_ofTestFunction_iff]
  intro hc
  have h : HasCompactSupport fun g ↦ tensorEquiv I H Gf (a ⊗ₜ[ℂ] ind J hJ) (g, 1) :=
    hc.comp_prodMk_left 1
  exact ha (by simpa only [tensor_ind_of_mem J hJ a _ (one_mem J)] using h)

/-- `(a ⊗ 1_J) * (b ⊗ 1_J) = ν J • (a * b) ⊗ 1_J`. -/
example [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant] (hH : H.HasIntegrableInvPow μ)
    (ν : HaarMeasureWithValues ℂ Gf) (a b : LieSchwartzFunction I H) :
    convolution hH ν (tensorEquiv I H Gf (a ⊗ₜ[ℂ] ind J hJ))
        (tensorEquiv I H Gf (b ⊗ₜ[ℂ] ind J hJ)) =
      ν (J.toCompactOpens hJ) •
        tensorEquiv I H Gf (LieSchwartzFunction.convolution hH a b ⊗ₜ[ℂ] ind J hJ) := by
  rw [convolution_tensorEquiv_tmul, ν.convolution_compactOpenIndicator_self J hJ,
    TensorProduct.tmul_smul, map_smul]

/-- A nonzero constant is not an adelic Schwartz function relative to an unbounded height. -/
example (hH : ¬ BddAbove (Set.range H)) {c : ℂ} (hc : c ≠ 0) :
    ¬ ∃ Φ : AdelicSchwartzFunction I H Gf, ∀ p, Φ p = c :=
  fun ⟨_, hΦ⟩ ↦ hc (eq_zero_of_coe_eq_const hH hΦ)

end TauCeti.Examples.AdelicSchwartzFunction
