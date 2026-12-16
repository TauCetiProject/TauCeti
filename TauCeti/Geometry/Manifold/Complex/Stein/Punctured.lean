/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Geometry.Manifold.Complex.Stein.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.Complex.Hartogs
import TauCeti.Geometry.Manifold.Complex.Stein.Hull
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Punctured complex spaces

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
  singularity theorem (`TauCeti.exists_mdifferentiable_comp_subtypeVal_eq_of_codiscrete`), every
  holomorphic function on `E \ {p}` extends holomorphically across `p`. As the holomorphic hull of
  the unit sphere around `p` in `E` is the closed unit ball (`TauCeti.mholomorphicHull_sphere`), its
  hull in `E \ {p}` contains the punctured closed unit ball, which accumulates at `p`, so that hull
  is not compact.

## Main declarations

* `TauCeti.mholomorphicHull_subset_annulus_compl_singleton`: annular bounds on `K ⊆ ℂ \ {p}` pass
  to `TauCeti.mholomorphicHull 𝓘(ℂ) K`.
* `TauCeti.mholomorphicHull_circle_compl_singleton`: every circle centred at `p` in `ℂ \ {p}` equals
  its holomorphic hull.
* `TauCeti.instIsSteinManifoldComplSingletonComplex`: `ℂ \ {p}` is a Stein manifold.
* `TauCeti.not_isSteinManifold_compl_singleton`: `E \ {p}` is not a Stein manifold when
  `2 ≤ Module.finrank ℂ E`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., §2.3 and
  Definition 5.1.3.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §6 and Chapter II, §4.
* H. Grauert and R. Remmert, *Theory of Stein Spaces*, Grundlehren der mathematischen
  Wissenschaften 236, Springer, 1979, Chapter IV, §1.
-/

public section

open Filter Function Metric Set TopologicalSpace Topology
open scoped Manifold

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
    have hA : IsCompact A := by
      convert IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
        ((isCompact_closedBall p r₂).diff (isOpen_ball (x := p) (ε := r₁))) fun w hw ↦ ?_
      · ext z
        simp [A, and_comm]
      · exact ⟨⟨w, dist_pos.1 (hr₁.trans_le (not_lt.1 hw.2))⟩, rfl⟩
    exact hA.of_isClosed_subset isClosed_mholomorphicHull
      (mholomorphicHull_subset_annulus_compl_singleton p (fun _ hz ↦ hmin hz) (fun _ hz ↦ hmax hz))
  exists_mdifferentiable_apply_ne {x y} hxy :=
    ⟨Subtype.val, contMDiff_subtypeVal.mdifferentiable one_ne_zero, Subtype.val_injective.ne hxy⟩
  exists_mdifferentiable_injective_mfderiv x :=
    ⟨Subtype.val, contMDiff_subtypeVal.mdifferentiable one_ne_zero,
      Manifold.mfderiv_subtype_val_injective x⟩

/-! ### Punctured spaces in complex dimension at least two -/

/-- When `2 ≤ Module.finrank ℂ E`, every point of `E \ {p}` at distance at most `1` from `p` lies
in the holomorphic hull of the unit sphere around `p` in `E \ {p}`. -/
private theorem mem_mholomorphicHull_sphere_compl_singleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hE : 2 ≤ Module.finrank ℂ E) (p : E) {z : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens E)}
    (hz : dist (z : E) p ≤ 1) :
    z ∈ mholomorphicHull 𝓘(ℂ, E)
      {z : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens E) | dist (z : E) p = 1} := by
  -- Extend global holomorphic functions across `p`, then use the hull of the sphere in `E`.
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ E)
  refine mem_mholomorphicHull_iff.2 fun f hf B hB ↦ ?_
  obtain ⟨g, hg, rfl⟩ := exists_mdifferentiable_comp_subtypeVal_eq_of_codiscrete hE
    (finite_singleton p).compl_mem_codiscrete hf
  have hz' : (z : E) ∈ mholomorphicHull 𝓘(ℂ, E) (sphere p 1) := by
    rwa [mholomorphicHull_sphere, mem_closedBall]
  exact mem_mholomorphicHull_iff.1 hz' g hg B fun y hy ↦
    hB ⟨y, ne_of_mem_sphere hy one_ne_zero⟩ hy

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
  have hS : IsCompact S :=
    IsEmbedding.subtypeVal.isInducing.isCompact_preimage' (isCompact_sphere p 1) fun x hx ↦
      ⟨⟨x, ne_of_mem_sphere hx one_ne_zero⟩, rfl⟩
  have hclosed : IsClosed (Subtype.val '' mholomorphicHull 𝓘(ℂ, E) S) :=
    ((IsSteinManifold.isCompact_mholomorphicHull hS).image continuous_subtypeVal).isClosed
  let seq : ℕ → E := fun n ↦ p + ((n : ℂ) + 1)⁻¹ • v
  have hmem (n : ℕ) : seq n ∈ Subtype.val '' mholomorphicHull 𝓘(ℂ, E) S := by
    have hdist : dist (seq n) p = ((n : ℝ) + 1)⁻¹ := by
      rw [dist_self_add_left, norm_smul, hv1, mul_one, norm_inv]
      exact_mod_cast congrArg (·⁻¹) (Complex.norm_natCast (n + 1))
    exact ⟨⟨seq n, dist_pos.1 (hdist ▸ by positivity)⟩,
      mem_mholomorphicHull_sphere_compl_singleton hE p
        (hdist.trans_le (inv_le_one_of_one_le₀ (by simp))), rfl⟩
  have htend : Tendsto seq atTop (𝓝 p) := by
    simpa [seq] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const v).const_add p
  obtain ⟨z, _, hzp⟩ := hclosed.mem_of_tendsto htend (Eventually.of_forall hmem)
  exact z.property hzp

end TauCeti
