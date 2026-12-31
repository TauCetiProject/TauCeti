/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Density
public import TauCeti.Geometry.Lie.SchwartzFunction.Density
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Checks for the density of the test functions in the Schwartz functions

* On `ℝˣ` the height `1 + |x| + |x⁻¹|` tends to infinity at infinity. So the test functions on `ℝˣ`
  are dense in the Schwartz functions, and the adelic test functions on `ℝˣ × Gf` are dense in the
  adelic Schwartz functions.
* The hypothesis on the height is needed: if `G` is not compact and the height is bounded, then the
  test functions are not dense, since the constant function `1` is a Schwartz function and has
  distance at least `1` from every function with compact support.
-/

public section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace TauCeti.Examples.SchwartzFunctionDensity

/-! ### The multiplicative group of the real numbers -/

/-- The height `1 + |x| + |x⁻¹|` on `ℝˣ`. -/
noncomputable def unitsHeight : GroupHeight ℝˣ :=
  .ofMonoidHom (Units.coeHom ℝ) Units.continuous_val

theorem unitsHeight_apply (x : ℝˣ) : unitsHeight x = 1 + ‖(x : ℝ)‖ + ‖((x⁻¹ : ℝˣ) : ℝ)‖ :=
  GroupHeight.ofMonoidHom_apply _ _ x

/-- The height `1 + |x| + |x⁻¹|` on `ℝˣ` tends to infinity at infinity. -/
theorem tendsto_unitsHeight : Tendsto unitsHeight (cocompact ℝˣ) atTop := by
  refine tendsto_atTop.2 fun t ↦ mem_cocompact.2
    ⟨_, isCompact_setOf_le_norm_val_le (K := ℝ)
      (inv_pos.2 (lt_max_of_lt_right one_pos : 0 < max t 1)) (max t 1), fun x hx ↦ ?_⟩
  by_contra h
  rw [mem_ofPred_eq, not_le, unitsHeight_apply] at h
  have h₁ := norm_nonneg (x : ℝ)
  have h₂ := norm_nonneg ((x⁻¹ : ℝˣ) : ℝ)
  refine hx ⟨inv_le_of_inv_le₀ (norm_pos_iff.2 x.ne_zero) ?_, le_max_of_le_left (by linarith)⟩
  rw [← norm_inv, ← Units.val_inv_eq_inv_val]
  exact le_max_of_le_left (by linarith)

/-- The test functions on `ℝˣ` are dense in the Schwartz functions. -/
example : DenseRange (LieSchwartzFunction.ofTestFunction 𝓘(ℝ, ℝ) unitsHeight) :=
  LieSchwartzFunction.denseRange_ofTestFunction tendsto_unitsHeight

/-- The adelic test functions on `ℝˣ × Gf` are dense in the adelic Schwartz functions. -/
example {Gf : Type*} [Group Gf] [TopologicalSpace Gf] [IsTopologicalGroup Gf] [T2Space Gf] :
    DenseRange (AdelicSchwartzFunction.ofTestFunction 𝓘(ℝ, ℝ) unitsHeight Gf) :=
  AdelicSchwartzFunction.denseRange_ofTestFunction tendsto_unitsHeight

/-! ### Bounded heights -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {H : GroupHeight G}

omit [FiniteDimensional ℝ E] in
/-- Constants are Schwartz functions relative to a bounded height. -/
theorem const_mem_schwartzSubmodule (hH : BddAbove (range H)) (c : ℂ) :
    ContMDiffMap.const c ∈ schwartzSubmodule I H := by
  have h0 (V : GroupLieAlgebra I G → Π g : G, TangentSpace I g) (X : GroupLieAlgebra I G) (c : ℂ) :
      frameDeriv I V X (fun _ ↦ c) = fun _ ↦ 0 := funext fun g ↦ by
    rw [frameDeriv_apply, mvfderiv_const, zero_apply]
  refine subset_schwartzSubmodule
    (S := range ContMDiffMap.const) ?_ ?_ ?_ ⟨c, rfl⟩
  · rintro X _ ⟨c, rfl⟩
    refine ⟨0, ContMDiffMap.coe_injective ?_⟩
    rw [coe_smoothLeftDeriv]
    exact (h0 _ X c).symm
  · rintro X _ ⟨c, rfl⟩
    refine ⟨0, ContMDiffMap.coe_injective ?_⟩
    rw [coe_smoothRightDeriv]
    exact (h0 _ X c).symm
  · rintro _ ⟨c, rfl⟩ r
    obtain ⟨B, hB⟩ := hH
    exact ⟨B ^ r * ‖c‖, fun g ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (H.nonneg g) (hB (mem_range_self g)) r) (norm_nonneg _)⟩

/-- If `G` is not compact and the height is bounded, the test functions are not dense. -/
theorem not_denseRange_ofTestFunction [NoncompactSpace G] (hH : BddAbove (range H)) :
    ¬ DenseRange (LieSchwartzFunction.ofTestFunction I H) := fun hd ↦ by
  let f : LieSchwartzFunction I H :=
    LieSchwartzFunction.ofContMDiffMap _ (const_mem_schwartzSubmodule hH 1)
  have hcont : Continuous fun b ↦ LieSchwartzFunction.seminorm 0 [] [] (b - f) :=
    (LieSchwartzFunction.continuous_seminorm 0 [] []).comp (continuous_id.sub continuous_const)
  obtain ⟨a, ha⟩ := hd.exists_mem_open (isOpen_lt hcont (continuous_const (y := (1 : ℝ))))
    ⟨f, by simp⟩
  obtain ⟨g, hg⟩ := (ne_univ_iff_exists_notMem _).1 a.hasCompactSupport.isCompact.ne_univ
  have h := (LieSchwartzFunction.le_seminorm 0 [] []
    (LieSchwartzFunction.ofTestFunction I H a - f) g).trans_lt ha
  -- The bundled constant function evaluates to the constant by definition.
  have h1 : (ContMDiffMap.const 1 : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) g = 1 := rfl
  simp [f, h1, image_eq_zero_of_notMem_tsupport hg] at h

end TauCeti.Examples.SchwartzFunctionDensity
