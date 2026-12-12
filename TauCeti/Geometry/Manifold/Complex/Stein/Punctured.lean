/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Geometry.Manifold.Complex.Stein.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Complex.Hartogs
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Punctured complex spaces and the Riemann sphere

Puncturing a complex normed space exhibits the sharp dimension threshold between one and several
complex variables for holomorphic convexity and the Stein property:

* In complex dimension one, every punctured complex line `ℂ \ {p}` (in particular `ℂ \ {0}`) is a
  Stein manifold (`TauCeti.instIsSteinManifoldComplSingletonComplex`): the global holomorphic
  functions `z ↦ z - p` and `z ↦ (z - p)⁻¹` trap the holomorphic hull of any compact subset inside
  a compact annulus bounded away from `p`
  (`TauCeti.mholomorphicHull_subset_annulus_compl_singleton`), and in particular fix every circle
  centred at `p` (`TauCeti.mholomorphicHull_circle_compl_singleton`).
* In complex dimension at least two (`2 ≤ Module.finrank ℂ E`), no punctured space `E \ {p}` is a
  Stein manifold (`TauCeti.not_isSteinManifold_compl_singleton`), even though global linear
  coordinates separate points and have everywhere injective differential: by Hartogs' removable
  singularity theorem (`TauCeti.exists_differentiable_eqOn_compl_singleton`), every holomorphic
  function on `E \ {p}` extends holomorphically across `p`, so the one-variable maximum modulus
  principle places a punctured radial segment accumulating at `p` inside the holomorphic hull of
  the unit sphere around `p`, preventing that hull from being compact in `E \ {p}`.
* In complex dimension one, the compact Riemann sphere `OnePoint ℂ` is not a Stein manifold
  (`TauCeti.not_isSteinManifold_onePoint_complex`), as a compact infinite complex manifold without
  boundary (`TauCeti.IsSteinManifold.finite_of_compactSpace`).

## Main declarations

* `TauCeti.mholomorphicHull_subset_annulus_compl_singleton`: annular bounds on `K ⊆ ℂ \ {p}` pass
  to `TauCeti.mholomorphicHull 𝓘(ℂ) K`.
* `TauCeti.mholomorphicHull_circle_compl_singleton`: every circle centred at `p` in `ℂ \ {p}` equals
  its holomorphic hull.
* `TauCeti.instIsSteinManifoldComplSingletonComplex`: `ℂ \ {p}` is a Stein manifold.
* `TauCeti.not_isSteinManifold_compl_singleton`: `E \ {p}` is not a Stein manifold when
  `2 ≤ Module.finrank ℂ E`.
* `TauCeti.not_isSteinManifold_onePoint_complex`: `OnePoint ℂ` is not a Stein manifold.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., §2.3 and
  Definition 5.1.3.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §6 and Chapter II, §4.
* H. Grauert and R. Remmert, *Theory of Stein Spaces*, Grundlehren der mathematischen
  Wissenschaften 236, Springer, 1979, Chapter IV, §1.
-/

public section

open Filter Function Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti

/-! ### The punctured complex line -/

/-- If a subset `K` of the punctured complex line `ℂ \ {p}` lies in the closed annulus
`r₁ ≤ dist z p ≤ r₂`, then so does its holomorphic hull. -/
theorem mholomorphicHull_subset_annulus_compl_singleton (p : ℂ)
    {K : Set (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)} {r₁ r₂ : ℝ}
    (h₁ : ∀ z ∈ K, r₁ ≤ dist (z : ℂ) p) (h₂ : ∀ z ∈ K, dist (z : ℂ) p ≤ r₂) :
    mholomorphicHull 𝓘(ℂ) K ⊆
      {z : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) |
        r₁ ≤ dist (z : ℂ) p ∧ dist (z : ℂ) p ≤ r₂} := by
  -- Apply `norm_le_of_mem_mholomorphicHull` to `z ↦ (z - p)⁻¹` and `z ↦ z - p`.
  intro w hw
  have hsub : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (Subtype.val : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) → ℂ) :=
    contMDiff_subtypeVal.mdifferentiable one_ne_zero
  refine ⟨?_, ?_⟩
  · rcases le_or_gt r₁ 0 with hr₁ | hr₁
    · exact hr₁.trans dist_nonneg
    · have hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
          (fun z : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) ↦ ((z : ℂ) - p)⁻¹) := fun z ↦
        (mdifferentiableAt_iff_differentiableAt.2
          ((differentiableAt_id.sub_const p).inv (sub_ne_zero.2 z.property))).comp z (hsub z)
      have hle := norm_le_of_mem_mholomorphicHull hw hg (B := r₁⁻¹) fun z hz ↦ by
        rw [norm_inv, ← dist_eq_norm]
        exact inv_anti₀ hr₁ (h₁ z hz)
      rw [norm_inv, ← dist_eq_norm] at hle
      exact (inv_le_inv₀ (dist_pos.2 w.property) hr₁).1 hle
  · have hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
        (fun z : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) ↦ (z : ℂ) - p) :=
      (mdifferentiable_iff_differentiable.2 (differentiable_id.sub_const p)).comp hsub
    have hle := norm_le_of_mem_mholomorphicHull hw hf fun z hz ↦ by
      rw [← dist_eq_norm]
      exact h₂ z hz
    rwa [← dist_eq_norm] at hle

/-- In the punctured complex line `ℂ \ {p}`, the holomorphic hull of any circle centred at `p` is
the circle itself (for `r ≤ 0`, both sides are empty). -/
@[simp]
theorem mholomorphicHull_circle_compl_singleton (p : ℂ) (r : ℝ) :
    mholomorphicHull 𝓘(ℂ)
      {z : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) | dist (z : ℂ) p = r} =
      {z : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) | dist (z : ℂ) p = r} := by
  refine Subset.antisymm (fun z hz ↦ ?_) ((mholomorphicHull 𝓘(ℂ)).le_closure _)
  have h := mholomorphicHull_subset_annulus_compl_singleton p
    (K := {z : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) | dist (z : ℂ) p = r})
    (fun _ hw ↦ le_of_eq hw.symm) (fun _ hw ↦ le_of_eq hw) hz
  exact le_antisymm h.2 h.1

/-- Every punctured complex line `ℂ \ {p}` (in particular `ℂ \ {0}`) is a Stein manifold. -/
instance instIsSteinManifoldComplSingletonComplex (p : ℂ) :
    IsSteinManifold 𝓘(ℂ) (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) where
  isCompact_mholomorphicHull {K} hK := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · rw [mholomorphicHull_empty]
      exact isCompact_empty
    obtain ⟨z₁, _, hmin⟩ := hK.exists_isMinOn hKne
      (continuous_subtypeVal.dist continuous_const).continuousOn
    obtain ⟨z₂, _, hmax⟩ := hK.exists_isMaxOn hKne
      (continuous_subtypeVal.dist continuous_const).continuousOn
    set r₁ := dist (z₁ : ℂ) p
    set r₂ := dist (z₂ : ℂ) p
    have hr₁ : 0 < r₁ := dist_pos.2 z₁.property
    set A : Set (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) :=
      {z | r₁ ≤ dist (z : ℂ) p ∧ dist (z : ℂ) p ≤ r₂}
    have himg : Subtype.val '' A = closedBall p r₂ \ ball p r₁ := by
      ext w
      refine ⟨fun ⟨z, hz, hzw⟩ ↦ hzw ▸ ⟨mem_closedBall.2 hz.2, not_lt.2 hz.1⟩, fun hw ↦ ?_⟩
      have hwp : w ≠ p := dist_pos.1 (hr₁.trans_le (not_lt.1 hw.2))
      exact ⟨⟨w, hwp⟩, ⟨not_lt.1 hw.2, mem_closedBall.1 hw.1⟩, rfl⟩
    have hA : IsCompact A := IsEmbedding.subtypeVal.isCompact_iff.2
      (himg ▸ (isCompact_closedBall p r₂).diff isOpen_ball)
    exact hA.of_isClosed_subset isClosed_mholomorphicHull
      (mholomorphicHull_subset_annulus_compl_singleton p (fun _ hz ↦ hmin hz) (fun _ hz ↦ hmax hz))
  exists_mdifferentiable_apply_ne {x y} hxy :=
    ⟨Subtype.val, contMDiff_subtypeVal.mdifferentiable one_ne_zero, Subtype.val_injective.ne hxy⟩
  exists_mdifferentiable_injective_mfderiv x :=
    ⟨Subtype.val, contMDiff_subtypeVal.mdifferentiable one_ne_zero,
      Manifold.mfderiv_subtype_val_injective x⟩

/-! ### Punctured spaces in complex dimension at least two -/

/-- When `2 ≤ Module.finrank ℂ E`, every point `p + w • v` in `E \ {p}` with `‖v‖ = 1`, `w ≠ 0`,
and `‖w‖ ≤ 1` lies in the holomorphic hull of the unit sphere around `p` in `E \ {p}`. -/
private theorem mem_mholomorphicHull_sphere_compl_singleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hE : 2 ≤ Module.finrank ℂ E) (p : E) {v : E} (hv : ‖v‖ = 1)
    {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ ≤ 1) :
    (⟨p + w • v, by
      have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (hv ▸ one_ne_zero)
      simp [hw0, hv0]⟩ : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens E)) ∈
      mholomorphicHull 𝓘(ℂ, E)
        {z : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens E) | dist (z : E) p = 1} := by
  -- Extend global holomorphic functions across `p` by Hartogs' theorem, then apply the
  -- one-variable maximum modulus principle along `ζ ↦ p + ζ • v`.
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  refine mem_mholomorphicHull_iff.2 fun f hf B hB ↦ ?_
  let f₀ : E → ℂ := Subtype.val.extend f 0
  have hf₀_eq : ∀ z : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens E), f₀ z = f z :=
    Subtype.val_injective.extend_apply f 0
  have hf₀_comp : f₀ ∘ (Subtype.val : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens E) → E) = f :=
    funext hf₀_eq
  have hf₀_diff : DifferentiableOn ℂ f₀ {p}ᶜ := fun x hx ↦
    (mdifferentiableAt_iff_differentiableAt.1
      (Manifold.mdifferentiableAt_comp_subtype_val_iff.1
        (hf₀_comp.symm ▸ hf ⟨x, hx⟩))).differentiableWithinAt
  obtain ⟨F, hF, hF_eq⟩ := exists_differentiable_eqOn_compl_singleton hE p hf₀_diff
  have hFz (z : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens E)) : F z = f z :=
    (hF_eq z.property).trans (hf₀_eq z)
  let g : ℂ → ℂ := fun ζ ↦ F (p + ζ • v)
  have hg : Differentiable ℂ g := hF.comp ((differentiable_id.smul_const v).const_add p)
  have hle : ‖g w‖ ≤ B :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
      hg.differentiableOn.diffContOnCl (fun ζ hζ ↦ by
        have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 (frontier_closedBall_subset_sphere hζ)
        have hdist : dist (p + ζ • v) p = 1 := by
          rw [dist_self_add_left, norm_smul, hζ1, hv, mul_one]
        have hne : p + ζ • v ≠ p := dist_pos.1 (hdist ▸ zero_lt_one)
        simpa only [g, hFz ⟨p + ζ • v, hne⟩] using hB ⟨p + ζ • v, hne⟩ hdist)
      (by simpa only [closure_closedBall, mem_closedBall_zero_iff] using hw1)
  rwa [← hFz]

/-- In a complex normed space `E` of complex dimension at least two, no punctured space
`E \ {p}` is a Stein manifold. -/
theorem not_isSteinManifold_compl_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hE : 2 ≤ Module.finrank ℂ E) (p : E) :
    ¬ IsSteinManifold 𝓘(ℂ, E) (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens E) := by
  -- The holomorphic hull of the unit sphere around `p` contains the sequence `p + (n + 1)⁻¹ • v`
  -- tending to the missing point `p`, contradicting compactness of the hull in `E \ {p}`.
  intro _
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ E)
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).2 zero_le_one
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
  set S : Set (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens E) := {z | dist (z : E) p = 1}
  have himg : Subtype.val '' S = sphere p 1 := by
    ext x
    refine ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ mem_sphere.2 hz, fun hx ↦ ?_⟩
    have hxp : x ≠ p := dist_pos.1 ((mem_sphere.1 hx).symm ▸ zero_lt_one)
    exact ⟨⟨x, hxp⟩, mem_sphere.1 hx, rfl⟩
  have hS : IsCompact S :=
    IsEmbedding.subtypeVal.isCompact_iff.2 (himg ▸ isCompact_sphere p 1)
  have hclosed : IsClosed (Subtype.val '' mholomorphicHull 𝓘(ℂ, E) S) :=
    ((IsSteinManifold.isCompact_mholomorphicHull hS).image continuous_subtypeVal).isClosed
  let seq : ℕ → E := fun n ↦ p + Complex.ofReal (((n : ℝ) + 1)⁻¹) • v
  have hmem (n : ℕ) : seq n ∈ Subtype.val '' mholomorphicHull 𝓘(ℂ, E) S := by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hw0 : Complex.ofReal (((n : ℝ) + 1)⁻¹) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (inv_ne_zero hn_pos.ne')
    have hw1 : ‖Complex.ofReal (((n : ℝ) + 1)⁻¹)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨_, mem_mholomorphicHull_sphere_compl_singleton hE p hv1 hw0 hw1, rfl⟩
  have htend : Tendsto seq atTop (𝓝 p) := by
    have h0 : Tendsto (fun n : ℕ ↦ Complex.ofReal (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun _ ↦ one_div _
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hreal
    simpa only [seq, zero_smul, add_zero] using tendsto_const_nhds.add (h0.smul_const v)
  obtain ⟨z, _, hzp⟩ := hclosed.mem_of_tendsto htend (Eventually.of_forall hmem)
  exact z.property hzp

/-! ### The Riemann sphere -/

/-- The Riemann sphere `OnePoint ℂ` is not a Stein manifold. -/
theorem not_isSteinManifold_onePoint_complex : ¬ IsSteinManifold 𝓘(ℂ) (OnePoint ℂ) := fun _ ↦ by
  have : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) := .of_le (n := ω) (by simp)
  have := IsSteinManifold.finite_of_compactSpace (M := OnePoint ℂ) 𝓘(ℂ)
  exact _root_.not_finite (α := OnePoint ℂ)

end TauCeti
