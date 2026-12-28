/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Adelic.Idempotent
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Involution

/-!
# Checks for adelic test functions

* The value of `a ⊗ 1_J` at `(g, h)` is `a g` if `h ∈ J` and `0` otherwise.
* A nonzero constant function on a noncompact `G × Gf` is not an adelic test function.
* If `ν(J) = 2`, then `(a ⊗ 1_J) * (b ⊗ 1_J) = 2 • ((a * b) ⊗ 1_J)`, while the normalized indicator
  `e_J` has the value `1/2` on `J` and `(a ⊗ e_J) * (b ⊗ e_J) = (a * b) ⊗ e_J`. This fixes the
  factor `ν(J)⁻¹` in `e_J`.
* If `ν` is given by a Haar measure on `Gf`, its volumes are real, so `(F * F')^* = F'^* * F^*`.
-/

public section

open LocallyConstant MeasureTheory TauCeti TauCeti.AdelicTestFunction
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.Examples.AdelicTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  {Gf : Type*} [TopologicalSpace Gf] [Group Gf] [IsTopologicalGroup Gf] [T2Space Gf]
  (J : OpenSubgroup Gf) (hJ : IsCompact (J : Set Gf))

/-- The indicator `1_J` of a compact open subgroup. -/
noncomputable abbrev ind : compactlySupported ℂ Gf ℂ :=
  ⟨compactOpenIndicator (J.toCompactOpens hJ) 1, compactOpenIndicator_mem_compactlySupported _ 1⟩

/-- `(a ⊗ 1_J) (g, h) = a g` for `h ∈ J`. -/
example (a : LieTestFunction I G) (g : G) {h : Gf} (hh : h ∈ J) :
    toFunction I G Gf (a ⊗ₜ[ℂ] ind J hJ) (g, h) = a g := by
  rw [toFunction_tmul, compactOpenIndicator_of_mem (OpenSubgroup.mem_toCompactOpens.2 hh), mul_one]

/-- `(a ⊗ 1_J) (g, h) = 0` for `h ∉ J`. -/
example (a : LieTestFunction I G) (g : G) {h : Gf} (hh : h ∉ J) :
    toFunction I G Gf (a ⊗ₜ[ℂ] ind J hJ) (g, h) = 0 := by
  rw [toFunction_tmul,
    compactOpenIndicator_of_notMem (mt OpenSubgroup.mem_toCompactOpens.1 hh), mul_zero]

/-- A nonzero constant function on a noncompact `G × Gf` is not an adelic test function. -/
example [NoncompactSpace (G × Gf)] {c : ℂ} (hc : c ≠ 0) :
    (fun _ ↦ c) ∉ LinearMap.range (toFunction I G Gf) := by
  rintro ⟨F, hF⟩
  have h := (hasCompactSupport_toFunction F).isCompact
  rw [hF, tsupport, Function.support_const hc, closure_univ] at h
  exact noncompact_univ _ h

section Volume

variable [Group G] [LieGroup I ∞ G] [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
  [IsFiniteMeasureOnCompacts μ] (ν : HaarMeasureWithValues ℂ Gf)

/-- With `ν(J) = 2`, the unnormalized indicator gives
`(a ⊗ 1_J) * (b ⊗ 1_J) = 2 • ((a * b) ⊗ 1_J)`. -/
example (h2 : ν (J.toCompactOpens hJ) = 2) (a b : LieTestFunction I G) :
    convolution μ ν (a ⊗ₜ[ℂ] ind J hJ) (b ⊗ₜ[ℂ] ind J hJ) =
      (2 : ℂ) • (LieTestFunction.convolution μ a b ⊗ₜ[ℂ] ind J hJ) := by
  rw [convolution_tmul, ν.convolution_compactOpenIndicator_self, h2, TensorProduct.tmul_smul]

/-- With `ν(J) = 2`, the normalized indicator has the value `1/2` on `J`. -/
example (h2 : ν (J.toCompactOpens hJ) = 2) (hν : IsUnit (ν (J.toCompactOpens hJ))) {h : Gf}
    (hh : h ∈ J) :
    (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported.val h = 1 / 2 := by
  have h1 : ν (J.toCompactOpens hJ) * ↑hν.unit⁻¹ = 1 := hν.mul_val_inv
  rw [HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_mem (by exact hh),
    eq_div_iff two_ne_zero, mul_comm, ← h2, h1]

/-- With `ν(J) = 2`, the normalized indicator gives `(a ⊗ e_J) * (b ⊗ e_J) = (a * b) ⊗ e_J`, without
the factor `2`. -/
example (h2 : ν (J.toCompactOpens hJ) = 2) (a b : LieTestFunction I G) :
    have hν : IsUnit (ν (J.toCompactOpens hJ)) := h2 ▸ isUnit_iff_ne_zero.2 two_ne_zero
    convolution μ ν
        (a ⊗ₜ[ℂ] (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported)
        (b ⊗ₜ[ℂ] (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported) =
      LieTestFunction.convolution μ a b ⊗ₜ[ℂ]
        (HeckeAlgebra.normalizedIndicator ν J hJ hν).toCompactlySupported := by
  intro hν
  rw [convolution_tmul, HeckeAlgebra.convolution_normalizedIndicator_self]

/-- If `ν` is given by a Haar measure on `Gf`, the involution reverses convolution. -/
example [MeasurableMul G] [μ.IsMulLeftInvariant] [MeasurableSpace Gf] [BorelSpace Gf]
    (m : Measure Gf) [m.IsHaarMeasure] (F F' : AdelicTestFunction I G Gf) :
    involution I G Gf (convolution μ (.ofMeasureRCLike ℂ m) F F') =
      convolution μ (.ofMeasureRCLike ℂ m) (involution I G Gf F') (involution I G Gf F) :=
  involution_convolution μ _ (HaarMeasureWithValues.map_conj_ofMeasureRCLike ℂ m) F F'

end Volume

end TauCeti.Examples.AdelicTestFunction
