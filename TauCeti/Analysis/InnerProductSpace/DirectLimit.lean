/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Isometric direct limits of inner product spaces

The algebraic direct limit of a directed system of linear isometries has a canonical positive
definite inner product: move two representatives to a common stage and pair them there.
Its Hilbert completion has isometric stage maps with dense union. Compatible isometries into
a complete inner product space extend uniquely to an isometry from this completion.

This construction applies in particular to finite tensor prefixes connected by tensoring with
specified unit vectors. The algebraic carrier and its operations are Mathlib's `DirectLimit`;
no further quotient by null vectors is needed because all connecting maps are isometric.
-/

public section

noncomputable section

open scoped InnerProductSpace
open UniformSpace

variable {𝕜 ι : Type*} [RCLike 𝕜] [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  (H : ι → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
  (f : ∀ i j, i ≤ j → H i →ₗᵢ[𝕜] H j) [DirectedSystem H (f · · ·)]

namespace DirectLimit

private def innerAux : DirectLimit H f → DirectLimit H f → 𝕜 :=
  DirectLimit.lift₂ f f (fun _ x y ↦ inner 𝕜 x y)
    (fun _ _ _ x y ↦ ((f _ _ _).inner_map_map x y).symm)

omit [Nonempty ι] in
private theorem innerAux_mk (i : ι) (x y : H i) :
    innerAux H f ⟦⟨i, x⟩⟧ ⟦⟨i, y⟩⟧ = inner 𝕜 x y :=
  DirectLimit.lift₂_def ..

@[instance_reducible]
private def core : InnerProductSpace.Core 𝕜 (DirectLimit H f) where
  inner := innerAux H f
  conj_inner_symm := DirectLimit.induction₂ f fun i x y ↦ by
    simp only [innerAux_mk, inner_conj_symm]
  re_inner_nonneg := DirectLimit.induction f fun i x ↦ by
    simpa only [innerAux_mk] using inner_self_nonneg (𝕜 := 𝕜) (x := x)
  add_left := DirectLimit.induction₃ f fun i x y z ↦ by
    simp only [DirectLimit.add_def, innerAux_mk, inner_add_left]
  smul_left := by
    intro x y r
    refine DirectLimit.induction₂ f (fun i x y ↦ ?_) x y
    simp only [DirectLimit.smul_def, innerAux_mk, inner_smul_left]
  definite := by
    intro x
    obtain ⟨i, v, rfl⟩ := DirectLimit.exists_eq_mk f x
    intro h
    have hv : inner 𝕜 v v = 0 := (innerAux_mk H f i v v).symm.trans h
    rw [inner_self_eq_zero.mp hv, ← DirectLimit.zero_def i]

/-- The norm on a direct limit of linear isometries, inherited isometrically from each stage. -/
@[no_expose]
instance instNormedAddCommGroupIsometric : NormedAddCommGroup (DirectLimit H f) :=
  letI := core H f
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := 𝕜)

/-- For linear-isometric transitions, pair representatives at a common stage to obtain
the direct-limit inner product. -/
@[no_expose]
instance instInnerProductSpaceIsometric : InnerProductSpace 𝕜 (DirectLimit H f) :=
  InnerProductSpace.ofCore (core H f).toCore

@[simp]
theorem inner_mk (i : ι) (x y : H i) :
    inner 𝕜 (⟦⟨i, x⟩⟧ : DirectLimit H f) ⟦⟨i, y⟩⟧ = inner 𝕜 x y :=
  innerAux_mk H f i x y

/-- Each stage embeds isometrically into the algebraic direct limit. -/
def ofIsometry (i : ι) : H i →ₗᵢ[𝕜] DirectLimit H f :=
  (DirectLimit.Module.of 𝕜 ι H f i).isometryOfInner (inner_mk H f i)

/-- The stage isometry has the same underlying map as the algebraic stage embedding. -/
@[simp]
theorem ofIsometry_apply (i : ι) (x : H i) :
    ofIsometry H f i x = DirectLimit.Module.of 𝕜 ι H f i x := (rfl)

/-- The norm of a representative is its norm at its original stage. -/
@[simp]
theorem norm_mk (i : ι) (x : H i) : ‖(⟦⟨i, x⟩⟧ : DirectLimit H f)‖ = ‖x‖ :=
  (ofIsometry H f i).norm_map x

end DirectLimit

namespace TauCeti

/-- The Hilbert direct limit of a directed system of linear isometries: the completion of its
algebraic inner product direct limit. -/
abbrev HilbertDirectLimit := Completion (DirectLimit H f)

namespace HilbertDirectLimit

/-- The canonical linear isometry of a stage into the Hilbert direct limit. -/
def of (i : ι) : H i →ₗᵢ[𝕜] HilbertDirectLimit H f :=
  Completion.toComplₗᵢ.comp (DirectLimit.ofIsometry H f i)

theorem of_apply (i : ι) (x : H i) :
    of H f i x = (DirectLimit.Module.of 𝕜 ι H f i x : Completion (DirectLimit H f)) := by
  simp only [of, LinearIsometry.coe_comp, Function.comp_apply,
    DirectLimit.ofIsometry_apply, Completion.coe_toComplₗᵢ]

@[simp]
theorem of_f {i j : ι} (h : i ≤ j) (x : H i) :
    of H f j (f i j h x) = of H f i x := by
  simp only [of_apply, DirectLimit.Module.of_f]

/-- Finite-stage vectors are dense in the Hilbert direct limit. -/
theorem dense_iUnion_range : Dense (⋃ i, Set.range (of H f i)) := by
  have hr : (⋃ i, Set.range (of H f i)) =
      Set.range ((↑) : DirectLimit H f → Completion _) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨i, v, rfl⟩
      exact ⟨DirectLimit.Module.of 𝕜 ι H f i v, (of_apply H f i v).symm⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨i, w, rfl⟩ := DirectLimit.exists_eq_mk f v
      exact ⟨i, w, by rw [of_apply, DirectLimit.Module.of_apply]⟩
  rw [hr]
  exact Completion.denseRange_coe

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  (g : ∀ i, H i →ₗᵢ[𝕜] K) (hg : ∀ i j h x, g j (f i j h x) = g i x)

/-- The isometry induced by a compatible family of isometries into a complete space. -/
def lift : HilbertDirectLimit H f →ₗᵢ[𝕜] K :=
  (LinearMap.isometryOfInner
    (DirectLimit.Module.lift 𝕜 ι H f (fun i ↦ (g i).toLinearMap) hg)
    (DirectLimit.induction₂ f fun i x y ↦ by
      simp only [DirectLimit.Module.lift_apply, DirectLimit.lift_def,
        DirectLimit.inner_mk]
      exact (g i).inner_map_map x y)).fromCompletion

@[simp]
theorem lift_of (i : ι) (x : H i) : lift H f g hg (of H f i x) = g i x := by
  rw [of_apply, lift, LinearIsometry.fromCompletion_apply_coe]
  simp only [LinearMap.coe_isometryOfInner, DirectLimit.Module.lift_of,
    LinearIsometry.coe_toLinearMap]

/-- A continuous map out of a Hilbert direct limit is determined by its values on every stage. -/
theorem continuous_ext {F : Type*} [TopologicalSpace F] [T2Space F]
    {u v : HilbertDirectLimit H f → F} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ i x, u (of H f i x) = v (of H f i x)) : u = v := by
  apply hu.ext_on (dense_iUnion_range H f) hv
  intro z hz
  obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp hz
  exact h i x

/-- The extension is the unique continuous map agreeing with the compatible stage isometries. -/
theorem lift_unique {u : HilbertDirectLimit H f → K} (hu : Continuous u)
    (h : ∀ i x, u (of H f i x) = g i x) : u = lift H f g hg :=
  continuous_ext H f hu (lift H f g hg).continuous (fun i x ↦ by rw [h, lift_of])

end HilbertDirectLimit

end TauCeti
