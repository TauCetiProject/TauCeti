/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.ConnectionCurvature
public import TauCeti.Geometry.Manifold.DifferentialForm.PointwiseRegularity
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalForm.Regularity
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The curvature form of a covariant derivative in a trivialization

If a covariant derivative is `d + A` in a trivialization, then its curvature there is the
endomorphism-valued two-form `Ω = dA + A ∧ A`, `TauCeti.RoughForm.connectionCurvature`. Here `A` is
only assumed differentiable at the point in question, and the base and the fibre may be
infinite-dimensional.

## Main results

* `Bundle.Trivialization.HasLocalConnectionForm.snd_curvature_eq` and
  `Bundle.Trivialization.HasLocalConnectionForm.snd_curvatureOperator_eq`: the local
  curvature formula.
* `Bundle.Trivialization.HasLocalConnectionForm.connectionCurvature_eq_conj`: the change of
  trivialization `Ω' = g Ω g⁻¹`.

## References

* J. Barzen, F. Leymann, *Mathematics of Spacetime: A Guided Tour Through The Underlying
  Differential Topology and Differential Geometry*,
  [arXiv:2606.02616](https://arxiv.org/abs/2606.02616), Lemma 24, for the coordinate formula on the
  tangent bundle.
-/

public section

open Bundle Filter FiberBundle Set TauCeti VectorField
open scoped Manifold Topology ContDiff

noncomputable section

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Bundle.Trivialization

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {e e' : Trivialization F (TotalSpace.proj : TotalSpace F V → M)}
  [MemTrivializationAtlas e] [MemTrivializationAtlas e']
  {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
  {A A' : RoughForm I M (F →L[ℝ] F) 1} {u : Set M} {x : M}
  {X Y : Π x : M, TangentSpace I x} {σ : Π x : M, V x}

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [MemTrivializationAtlas e] in
/-- Near a point of `u`, the coordinates of `∇_Y σ` are `ds(Y) + A(Y) s`. -/
private theorem eventually_snd_apply_eq [IsManifold I 2 M] [ContMDiffVectorBundle 2 F V I]
    (h : e.HasLocalConnectionForm D A u) (hu : u ∈ 𝓝 x) (hσ : CMDiffAt 2 (T% σ) x) :
    (fun y ↦ (e ⟨y, D σ y (Y y)⟩).2) =ᶠ[𝓝 x] fun y ↦
      mvfderiv I (fun z ↦ (e ⟨z, σ z⟩).2) y (Y y) + A y ![Y y] (e ⟨y, σ y⟩).2 := by
  filter_upwards [eventually_mem_nhds_iff.2 hu,
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hσ] with y hy hσy
  exact h.apply_eq (mem_of_mem_nhds hy) (hσy.mdifferentiableAt two_ne_zero) _

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- The coordinates of the iterated covariant derivative `∇_X (∇_Y σ)`. -/
private theorem snd_apply_apply_eq [IsManifold I 2 M] [ContMDiffVectorBundle 2 F V I]
    (h : e.HasLocalConnectionForm D A u) (hu : u ∈ 𝓝 x)
    (hA : A.IsMDifferentiableAt x)
    (hY : MDiffAt (T% Y) x) (hσ : CMDiffAt 2 (T% σ) x) (v : TangentSpace I x) :
    (e ⟨x, D (fun y ↦ D σ y (Y y)) x v⟩).2 =
      mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ (e ⟨z, σ z⟩).2) y (Y y)) x v +
        (mvfderiv I (fun y ↦ (A y ![Y y] : F →L[ℝ] F)) x v (e ⟨x, σ x⟩).2 +
          A x ![Y x] (mvfderiv I (fun z ↦ (e ⟨z, σ z⟩).2) x v)) +
        A x ![v] (mvfderiv I (fun z ↦ (e ⟨z, σ z⟩).2) x (Y x) +
          A x ![Y x] (e ⟨x, σ x⟩).2) := by
  have : IsManifold I 1 M := .of_le one_le_two
  have : ContMDiffVectorBundle 1 F V I := .of_le one_le_two
  have hx := mem_of_mem_nhds hu
  have hxe := h.subset_baseSet hx
  have hs : CMDiffAt 2 (fun z ↦ (e ⟨z, σ z⟩).2) x := (e.contMDiffAt_section_iff hxe).1 hσ
  have hev := eventually_snd_apply_eq (Y := Y) h hu hσ
  have h1 := mdifferentiableAt_mvfderiv_apply hs le_rfl hY
  have hAY := hA.apply_one hY
  have hs' := hs.mdifferentiableAt two_ne_zero
  have h2 : MDiffAt (fun y ↦ (A y ![Y y] : F →L[ℝ] F) (e ⟨y, σ y⟩).2) x := hAY.clm_apply hs'
  have hτ : MDiffAt (T% (fun y ↦ D σ y (Y y))) x :=
    (e.mdifferentiableAt_section_iff I _ hxe).2 ((h1.add h2).congr_of_eventuallyEq hev)
  rw [h.apply_eq hx hτ, hev.mvfderiv_eq, hev.eq_of_nhds, mvfderiv_fun_add h1 h2,
    _root_.add_apply, mvfderiv_clm_apply hAY hs']

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- **The local curvature formula.** In a trivialization in which the covariant derivative is
`d + A`, the curvature `∇_X ∇_Y σ - ∇_Y ∇_X σ - ∇_[X, Y] σ` is the curvature form
`Ω = dA + A ∧ A` applied to the coordinates of `σ`. -/
theorem HasLocalConnectionForm.snd_curvature_eq [CompleteSpace E] [IsManifold I 2 M]
    [ContMDiffVectorBundle 2 F V I] (h : e.HasLocalConnectionForm D A u) (hu : u ∈ 𝓝 x)
    (hA : A.IsMDifferentiableAt x)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hσ : CMDiffAt 2 (T% σ) x) :
    (e ⟨x, D (fun y ↦ D σ y (Y y)) x (X x) - D (fun y ↦ D σ y (X y)) x (Y x) -
        D σ x (mlieBracket I X Y x)⟩).2 =
      A.connectionCurvature x ![X x, Y x] (e ⟨x, σ x⟩).2 := by
  have : IsManifold I 1 M := .of_le one_le_two
  have : ContMDiffVectorBundle 1 F V I := .of_le one_le_two
  have hmin : minSmoothness ℝ 2 = 2 := minSmoothness_of_isRCLikeNormedField
  have : IsManifold I (minSmoothness ℝ 2) M := by rwa [hmin]
  have hx := mem_of_mem_nhds hu
  have hxe := h.subset_baseSet hx
  have hs : CMDiffAt 2 (fun z ↦ (e ⟨z, σ z⟩).2) x := (e.contMDiffAt_section_iff hxe).1 hσ
  rw [(e.linear ℝ hxe).map_sub, (e.linear ℝ hxe).map_sub,
    snd_apply_apply_eq h hu hA hY hσ, snd_apply_apply_eq h hu hA hX hσ,
    h.apply_eq hx (hσ.mdifferentiableAt two_ne_zero), mvfderiv_mlieBracket hs hmin.le hX hY,
    RoughForm.connectionCurvature_apply, mextDeriv_apply_one (φ := A) (x := x) hA hX hY]
  simp only [_root_.add_apply, _root_.sub_apply, Ring.lie_def,
    mul_apply_eq_comp, map_add]
  abel

/-- The local curvature formula for a global connection: the curvature operator is the curvature
form applied to the coordinates of the section. -/
theorem HasLocalConnectionForm.snd_curvatureOperator_eq [CompleteSpace E] [IsManifold I 2 M]
    [ContMDiffVectorBundle 2 F V I] {cov : _root_.CovariantDerivative I F V}
    (h : e.HasLocalConnectionForm cov A u) (hu : u ∈ 𝓝 x)
    (hA : A.IsMDifferentiableAt x)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hσ : CMDiffAt 2 (T% σ) x) :
    (e ⟨x, cov.curvatureOperator X Y σ x⟩).2 =
      A.connectionCurvature x ![X x, Y x] (e ⟨x, σ x⟩).2 := by
  rw [CovariantDerivative.curvatureOperator_apply, h.snd_curvature_eq hu hA hX hY hσ]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- **Change of trivialization for the curvature form.** If `g` is the coordinate change from `e`
to `e'`, then the curvature forms in the two trivializations are related by `Ω' = g Ω g⁻¹` at a
point where the connection form `A` in `e` is differentiable. The form `A'` in `e'` is then
differentiable there too, by `HasLocalConnectionForm.isMDifferentiableAt_iff`. -/
theorem HasLocalConnectionForm.connectionCurvature_eq_conj [CompleteSpace E] [IsManifold I 2 M]
    [ContMDiffVectorBundle 2 F V I] (h : e.HasLocalConnectionForm D A u)
    (h' : e'.HasLocalConnectionForm D A' u) (hu : u ∈ 𝓝 x)
    (hA : A.IsMDifferentiableAt x)
    (v w : TangentSpace I x) :
    A'.connectionCurvature x ![v, w] =
      (e.coordChangeL ℝ e' x : F →L[ℝ] F) ∘L A.connectionCurvature x ![v, w] ∘L
        ((e.coordChangeL ℝ e' x).symm : F →L[ℝ] F) := by
  have : IsManifold I 1 M := .of_le one_le_two
  have : ContMDiffVectorBundle 1 F V I := .of_le one_le_two
  have hx := mem_of_mem_nhds hu
  have hxe := h.subset_baseSet hx
  have hxe' := h'.subset_baseSet hx
  have hg (τ : V x) : (e' ⟨x, τ⟩).2 = e.coordChangeL ℝ e' x (e ⟨x, τ⟩).2 :=
    (e.coordChangeL_apply_snd ℝ e' (p := ⟨x, τ⟩) hxe hxe').symm
  ext z
  let y : V x := e.symm x ((e.coordChangeL ℝ e' x).symm z)
  have hy : (e ⟨x, y⟩).2 = (e.coordChangeL ℝ e' x).symm z := by simp [y, e.apply_mk_symm hxe]
  have hX := mdifferentiableAt_extend I E v
  have hY := mdifferentiableAt_extend I E w
  have hσ := contMDiffAt_extend (k := 2) I F y
  have key := h.snd_curvature_eq hu hA hX hY hσ
  have key' := h'.snd_curvature_eq hu ((h.isMDifferentiableAt_iff h' hu).1 hA) hX hY hσ
  rw [hg, key, hg] at key'
  simpa [hy] using key'.symm

end Bundle.Trivialization
