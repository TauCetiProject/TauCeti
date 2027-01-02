/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.HomotopyClass
public import TauCeti.Analysis.PDE.YangMills.StructureGroup.MaurerCartan
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous

/-!
# Smooth gauge transformations homogeneous of degree zero

Let `G` be a closed subgroup of the unitary group `U(n)` over `ℝ` or `ℂ`, and let `E` be a real
normed space. This file concerns the maps `O : E ∖ {0} → G` that are smooth and homogeneous of
degree zero, `O (c x) = O x` for `c > 0`. These are the maps that Oh and Tataru use as gauges at
infinity. The value of such an `O` at a point `x ≠ 0` depends only on the direction `x / |x|` of the
point, so `O` is determined away from the origin by its restriction to the unit sphere.

The restriction `S → G` is `ClosedSubgroup.IsSmoothHomogeneous.sphereRestriction`. Its free homotopy
class is the class of `O` on every annulus about the origin
(`ClosedSubgroup.IsSmoothHomogeneous.sphereClass_eq`).

For a compact matrix structure group with Lie algebra `𝔤`, the `𝔤`-valued form `O;x = (∂O) O⁻¹` is
smooth on `E ∖ {0}` and homogeneous of degree `-1`. For finite-dimensional `E` it follows that
`|O;x| ≤ C |x|⁻¹` and `|∂(O;x)| ≤ C |x|⁻²`.

Maps are total functions into the matrices, and their value at the origin is irrelevant.

## Main declarations

* `ClosedSubgroup.IsSmoothHomogeneous`: the class of maps, closed under products
  (`ClosedSubgroup.IsSmoothHomogeneous.mul`) and inverses
  (`ClosedSubgroup.IsSmoothHomogeneous.inv`) and containing the constants
  (`ClosedSubgroup.isSmoothHomogeneous_const`).
* `ClosedSubgroup.IsSmoothHomogeneous.memWkpLoc`: these maps are of class `G^{k,p}_loc` away from
  the origin.
* `ClosedSubgroup.IsSmoothHomogeneous.sphereRestriction`: the restriction to the unit sphere.
* `ClosedSubgroup.IsSmoothHomogeneous.eq_of_eqOn_sphere`: the restriction determines the map
  away from the origin.
* `ClosedSubgroup.IsSmoothHomogeneous.sphereClass_eq`: the homotopy class of `O` on an annulus.
* `ClosedSubgroup.IsSmoothHomogeneous.rightLieMaurerCartan_smul`: `O;x` is homogeneous of
  degree `-1`.
* `ClosedSubgroup.IsSmoothHomogeneous.exists_norm_rightLieMaurerCartan_le`: the decay of `O;x`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Frobenius NNReal Topology

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- `G.IsSmoothHomogeneous O` says that the matrix-valued map `O` is smooth away from the origin,
takes its values there in `G`, and is homogeneous of degree zero under dilations by positive
factors. -/
structure IsSmoothHomogeneous (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))
    (O : E → Matrix n n 𝕜) : Prop where
  /-- `O` is smooth away from the origin. -/
  contDiffOn : ContDiffOn ℝ ∞ O {0}ᶜ
  /-- `O` takes its values in `G` away from the origin. -/
  mem : ∀ x, x ≠ 0 → O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G
  /-- `O` is homogeneous of degree zero. -/
  smul_eq : ∀ c : ℝ, 0 < c → ∀ x, x ≠ 0 → O (c • x) = O x

variable {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {O O₁ O₂ : E → Matrix n n 𝕜}

/-- The constant maps with value in `G`. -/
theorem isSmoothHomogeneous_const (g : G) :
    G.IsSmoothHomogeneous
      (fun _ : E ↦ ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) where
  contDiffOn := contDiffOn_const
  mem _ _ := mem_image_of_mem _ g.property
  smul_eq _ _ _ _ := rfl

namespace IsSmoothHomogeneous

/-- Pointwise products of smooth homogeneous maps are smooth and homogeneous. -/
theorem mul (h₁ : G.IsSmoothHomogeneous O₁) (h₂ : G.IsSmoothHomogeneous O₂) :
    G.IsSmoothHomogeneous (fun x ↦ O₁ x * O₂ x) where
  contDiffOn := h₁.contDiffOn.mul h₂.contDiffOn
  mem x hx := mul_mem_image_coe_matrix (h₁.mem x hx) (h₂.mem x hx)
  smul_eq c hc x hx := by rw [h₁.smul_eq c hc x hx, h₂.smul_eq c hc x hx]

/-- The pointwise inverse of a smooth homogeneous map is smooth and homogeneous. -/
theorem inv (h : G.IsSmoothHomogeneous O) : G.IsSmoothHomogeneous (fun x ↦ (O x)⁻¹) where
  contDiffOn := by
    have : CompleteSpace (Matrix n n 𝕜) := FiniteDimensional.completeSpace 𝕜 (Matrix n n 𝕜)
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact h.contDiffOn.inverse fun x hx ↦ (Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_det_of_mem_image_coe_matrix (h.mem x hx))
  mem x hx := inv_mem_image_coe_matrix (h.mem x hx)
  smul_eq c hc x hx := by rw [h.smul_eq c hc x hx]

/-- Near a point other than the origin, a smooth homogeneous map takes its values in the group. -/
theorem eventually_mem (h : G.IsSmoothHomogeneous O) {x : E} (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, O y ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G :=
  (isOpen_ne.eventually_mem hx).mono h.mem

/-- A smooth homogeneous map lies in every class `G^{k,p}_loc(Ω)`, for `Ω` in the complement of the
origin. -/
theorem memWkpLoc [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {k : ℕ} {p : ℝ≥0∞} {Ω : TopologicalSpace.Opens E}
    (h : G.IsSmoothHomogeneous O) (hΩ : Ω ≤ puncturedSpace E) : G.MemWkpLoc k p Ω O μ :=
  memWkpLoc_of_contDiffOn
    ((h.contDiffOn.of_le (by exact_mod_cast le_top)).mono fun _ hx ↦ mem_puncturedSpace.1 (hΩ hx))
    fun x hx ↦ h.mem x (mem_puncturedSpace.1 (hΩ hx))

/-- **A smooth homogeneous map is determined by its restriction to the unit sphere**, except for its
value at the origin. -/
theorem eq_of_eqOn_sphere (h₁ : G.IsSmoothHomogeneous O₁) (h₂ : G.IsSmoothHomogeneous O₂)
    (h : EqOn O₁ O₂ (sphere 0 1)) {x : E} (hx : x ≠ 0) : O₁ x = O₂ x := by
  have hc : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have hmem : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 :=
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hx)
  rw [← h₁.smul_eq _ hc x hx, ← h₂.smul_eq _ hc x hx, h hmem]

/-! ### The restriction to the unit sphere -/

private theorem exists_sphereRestriction (h : G.IsSmoothHomogeneous O) :
    ∃ g : C(sphere (0 : E) 1, G),
      ∀ θ, ((g θ : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O θ :=
  exists_continuousMap_coe_eq
    (h.contDiffOn.continuousOn.comp_continuous (f := fun θ : sphere (0 : E) 1 ↦ (θ : E))
      continuous_subtypeVal fun θ ↦ ne_zero_of_mem_unit_sphere θ)
    fun θ ↦ h.mem _ (ne_zero_of_mem_unit_sphere θ)

/-- The restriction of a smooth homogeneous map to the unit sphere, as a continuous map to `G`. -/
def sphereRestriction (h : G.IsSmoothHomogeneous O) : C(sphere (0 : E) 1, G) :=
  h.exists_sphereRestriction.choose

@[simp]
theorem coe_sphereRestriction_apply (h : G.IsSmoothHomogeneous O) (θ : sphere (0 : E) 1) :
    ((h.sphereRestriction θ : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O θ :=
  h.exists_sphereRestriction.choose_spec θ

/-- The restriction to the unit sphere is the only map to `G` with the values of `O`. -/
theorem eq_sphereRestriction (h : G.IsSmoothHomogeneous O) {g : C(sphere (0 : E) 1, G)}
    (hg : ∀ θ, ((g θ : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O θ) :
    g = h.sphereRestriction :=
  ContinuousMap.ext fun θ ↦ Subtype.ext <| Subtype.ext <|
    (hg θ).trans (h.coe_sphereRestriction_apply θ).symm

/-! ### The homotopy class -/

variable [MeasurableSpace E] {μ : Measure E} {a b : ℝ}

/-- On every annulus about the origin, a smooth homogeneous map has the homotopy class of its
restriction to the unit sphere. -/
theorem hasSphereClass (h : G.IsSmoothHomogeneous O) (ha : 0 ≤ a) (hab : a < b) :
    G.HasSphereClass a b O (HomotopyClassGroup.mk _ G h.sphereRestriction) μ := by
  obtain ⟨r, hr⟩ := exists_between hab
  have hne : ∀ x : E, ‖x‖ ∈ Ioo a b → x ≠ 0 := fun x hx ↦ norm_pos_iff.1 (ha.trans_lt hx.1)
  refine hasSphereClass_of_continuousOn ha (h.contDiffOn.continuousOn.mono fun x hx ↦ hne x hx)
    (fun x hx ↦ h.mem x (hne x hx)) hr fun θ ↦ ?_
  rw [h.coe_sphereRestriction_apply,
    h.smul_eq r (ha.trans_lt hr.1) _ (ne_zero_of_mem_unit_sphere θ)]

/-- **The homotopy class of a smooth homogeneous map** on any annulus about the origin is that of
its restriction to the unit sphere. -/
theorem sphereClass_eq [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    (h : G.IsSmoothHomogeneous O) (ha : 0 ≤ a) (hab : a < b) :
    G.sphereClass a b O μ = HomotopyClassGroup.mk _ G h.sphereRestriction :=
  (h.hasSphereClass ha hab).sphereClass_eq hab

end IsSmoothHomogeneous

end ClosedSubgroup

/-! ### The Maurer–Cartan form -/

namespace ClosedSubgroup.IsSmoothHomogeneous

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {O : E → Matrix n n ℂ} {x : E}

/-- The Maurer–Cartan form of a smooth homogeneous map is smooth away from the origin. -/
theorem contDiffOn_rightLieMaurerCartan (h : S.group.IsSmoothHomogeneous O) :
    ContDiffOn ℝ ∞ (S.rightLieMaurerCartan O) {0}ᶜ :=
  S.contDiffOn_rightLieMaurerCartan h.contDiffOn isOpen_compl_singleton
    (fun x hx ↦ (Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_det_of_mem_image_coe_matrix (h.mem x hx))) le_rfl

/-- **Homogeneity.** For `O` homogeneous of degree zero, `O;x` is homogeneous of degree `-1` under
dilations by positive factors. -/
theorem rightLieMaurerCartan_smul (h : S.group.IsSmoothHomogeneous O) {c : ℝ} (hc : 0 < c)
    (hx : x ≠ 0) : S.rightLieMaurerCartan O (c • x) = c⁻¹ • S.rightLieMaurerCartan O x :=
  S.rightLieMaurerCartan_smul_of_eventuallyEq hc.ne' <|
    (isOpen_ne.eventually_mem hx).mono fun y hy ↦ h.smul_eq c hc y hy

/-- **Decay at infinity.** For `O` smooth and homogeneous of degree zero on a finite-dimensional
space there is a constant `C` with `|O;x| ≤ C |x|⁻¹` and `|∂(O;x)| ≤ C |x|⁻²` away from the
origin. -/
theorem exists_norm_rightLieMaurerCartan_le [FiniteDimensional ℝ E]
    (h : S.group.IsSmoothHomogeneous O) :
    ∃ C : ℝ≥0, ∀ x : E, x ≠ 0 → ‖S.rightLieMaurerCartan O x‖ ≤ C * ‖x‖⁻¹ ∧
      ‖fderiv ℝ (S.rightLieMaurerCartan O) x‖ ≤ C * ‖x‖ ^ (-2 : ℤ) := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le_mul_zpow_of_smul_eq (N := 1) (d := -1)
    (h.contDiffOn_rightLieMaurerCartan.of_le (by exact_mod_cast le_top))
    fun t ht ξ hξ ↦ by rw [h.rightLieMaurerCartan_smul ht hξ, zpow_neg_one]
  refine ⟨C, fun x hx ↦ ⟨?_, ?_⟩⟩
  · simpa using hC 0 zero_le_one x hx
  · have h1 := hC 1 le_rfl x hx
    rwa [norm_iteratedFDeriv_one, show (-1 - ((1 : ℕ) : ℤ)) = -2 by norm_num] at h1

end ClosedSubgroup.IsSmoothHomogeneous
