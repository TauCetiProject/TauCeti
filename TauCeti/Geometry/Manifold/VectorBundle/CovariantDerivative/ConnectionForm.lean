/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Frame
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Connection one-forms and Cartan's second structure equation

In a local frame `s`, the scalar one-form `Aˡⱼ` is the coefficient of `∇sⱼ` along
`sₗ`. These one-forms are differentiable on the frame domain for a C¹ connection
and a C² frame. Their exterior derivatives give the curvature coefficients:
`Fˡⱼ = dAˡⱼ + ∑ₘ Aˡₘ ∧ Aᵐⱼ`.

Section coefficients are columns, so the matrix convention is `F = dA + A∧A`.
The formula uses the actual exterior derivative and wedge product of differential
forms. The direction fields need not commute, and no metric is required.

In the same convention a covariant derivative reads `(∇σ)ˡ = dσˡ + ∑ⱼ σʲ Aˡⱼ` in the frame
(`IsLocalFrameOn.coeff_covariantDerivative_eq_add_sum`). Applied to the members of a second
frame, this gives the change of frame formula `A(s) = P⁻¹ dP + P⁻¹ A(t) P`, where `P` is the
matrix of coefficients of the frame `s` in the frame `t`
(`IsLocalFrameOn.connectionForm_eq_sum_coeff_smul`).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 7.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §1 (the transformation law of connection forms under a change of frame).
* The expanded moving-frame calculation is `IsLocalFrameOn.coeff_curvatureOperator`;
  `TauCeti.mextDeriv_apply_one` identifies its differential terms.
-/

public section

open Bundle CovariantDerivative FiberBundle Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace IsLocalFrameOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {ι : Type*} {n : ℕ∞ω} {s : ι → Π x, V x} {u : Set M}
  (hs : IsLocalFrameOn I F n s u) (cov : CovariantDerivative I F V)

/-- The connection coefficient one-form `Aˡⱼ` in a local frame. The input frame
index `j` precedes the output coefficient `l`, as in the Christoffel-symbol API. -/
def connectionForm (j l : ι) : TauCeti.RoughForm I M ℝ 1 := fun x ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
    (((hs.coeff l x).comp (cov (s j) x).toLinearMap).toContinuousLinearMap)

omit [VectorBundle ℝ F V] in
/-- A connection one-form evaluates to the corresponding frame coefficient of `∇sⱼ`. -/
@[simp]
theorem connectionForm_apply (j l : ι) (x : M) (v : Fin 1 → TangentSpace I x) :
    hs.connectionForm cov j l x v = hs.coeff l x (cov (s j) x (v 0)) := by
  rfl

/-- **A covariant derivative in its connection forms.** The coefficient of `∇_v σ` along `sₗ`
is the derivative of the coefficient `σˡ` of `σ` along `v`, plus the coefficients `σʲ` paired
with the connection forms `Aˡⱼ(v)`: `(∇σ)ˡ = dσˡ + ∑ⱼ σʲ Aˡⱼ`. Only differentiability of the
coefficients of `σ` at the point is required. -/
theorem coeff_covariantDerivative_eq_add_sum [Fintype ι] (hn : 1 ≤ n) {x : M} (hu : u ∈ 𝓝 x)
    {σ : Π x, V x} (hσ : ∀ i, MDiffAt (fun y ↦ hs.coeff i y (σ y)) x) (l : ι)
    (v : TangentSpace I x) :
    hs.coeff l x (cov σ x v) = mvfderiv I (fun y ↦ hs.coeff l y (σ y)) x v +
      ∑ j, hs.coeff j x (σ x) * hs.connectionForm cov j l x ![v] := by
  classical
  have hx : x ∈ u := mem_of_mem_nhds hu
  rw [hs.covariantDerivative_eq_sum hn hu (cov.isCovariantDerivativeOnUniv.mono (subset_univ u))
    hσ]
  have hδ (i : ι) (c : ℝ) : hs.coeff l x (c • s i x) = if i = l then c else 0 := by
    rw [map_smul, hs.coeff_apply_self hx, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp [-mvfderiv_apply_eq_mfderiv_apply, map_sum, hδ, Finset.sum_add_distrib, add_comm]

/-- **The change of frame formula for connection forms.** Let `s` and `t` be local frames, and
write `Pᵐⱼ = tᵐ(sⱼ)` for the coefficients of `sⱼ` in `t`. Then the connection forms of `s` are
`Aˡⱼ(s) = ∑ₘ sˡ(tₘ) (dPᵐⱼ + ∑ₖ Pᵏⱼ Aᵐₖ(t))`, that is `A(s) = P⁻¹ dP + P⁻¹ A(t) P` in matrix
notation, since on the domain of `s` the coefficients `sˡ(tₘ)` form the inverse matrix `P⁻¹`.
The frame `t` must be a `C¹` frame on a neighbourhood of the point, and the coefficients `Pᵐⱼ`
differentiable there. No hypothesis on the frame `s` is needed: off its domain both sides
vanish. -/
theorem connectionForm_eq_sum_coeff_smul {κ : Type*} [Fintype κ] {t : κ → Π x, V x} {u' : Set M}
    {n' : ℕ∞ω} (ht : IsLocalFrameOn I F n' t u') (hn' : 1 ≤ n') {x : M} (hu' : u' ∈ 𝓝 x)
    (j : ι) (hP : ∀ m, MDiffAt (fun y ↦ ht.coeff m y (s j y)) x) (l : ι) :
    hs.connectionForm cov j l x = ∑ m, hs.coeff l x (t m x) •
      (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I fun y ↦ ht.coeff m y (s j y)) x +
        ∑ k, ht.coeff k x (s j x) • ht.connectionForm cov k m x) := by
  ext v
  rw [connectionForm_apply, ht.coeff_sum_eq (fun y ↦ cov (s j) y (v 0)) (mem_of_mem_nhds hu')]
  simp only [map_sum, map_smul, smul_eq_mul, _root_.sum_apply,
    _root_.smul_apply, _root_.add_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_comm, ht.coeff_covariantDerivative_eq_add_sum cov hn' hu' hP m (v 0),
    TauCeti.mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  simp

variable [IsManifold I 2 M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle 2 F V I]
  (hn : 2 ≤ n)
  (hu : IsOpen u) [ContMDiffCovariantDerivativeOn F 1 cov.toFun u]

include hn hu in
/-- The connection one-forms of a C¹ connection in a C² local frame are C¹
at every point of the open frame domain. -/
theorem contMDiffAt_connectionForm {x : M} (hx : x ∈ u) (j l : ι) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y
        (hs.connectionForm cov j l y)) x := by
  let : ContMDiffVectorBundle 1 F V I := ContMDiffVectorBundle.of_le one_le_two
  rw [contMDiffAt_continuousAlternatingMap_bundle]
  refine ⟨contMDiffAt_id, TauCeti.contMDiffAt_continuousAlternatingMap_apply.2 fun v ↦ ?_⟩
  let e := trivializationAt E (TangentSpace I) x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hdir : CMDiff[e.baseSet] 1 (T% (fun y ↦ e.symmL ℝ y (v 0))) := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    exact (e.contMDiffAt_symmL hy).clm_bundle_apply (by
      rw [contMDiffAt_section_iff]
      exact contMDiffAt_const)
  have hd : CMDiff[u ∩ e.baseSet] 1
      (T% (fun y ↦ cov (s j) y (e.symmL ℝ y (v 0)))) :=
    ContMDiffOn.clm_bundle_apply
      ((ContMDiffCovariantDerivativeOn.contMDiff
        ((hs.contMDiffOn j).of_le hn)).mono inter_subset_left)
      (hdir.mono inter_subset_right)
  have hc := (hs.mono inter_subset_left).contMDiffOn_coeff
    (hu.inter e.open_baseSet) (one_le_two.trans hn) hd l
  refine (hc.contMDiffAt ((hu.inter e.open_baseSet).mem_nhds ⟨hx, he⟩)).congr_of_eventuallyEq ?_
  filter_upwards [(hu.inter e.open_baseSet).mem_nhds ⟨hx, he⟩] with y hy
  have hy' : y ∈ u ∩ (chartAt H x).source := hy
  simp [ContinuousAlternatingMap.inCoordinates, connectionForm,
    IsLocalFrameOn.coeff, hy.1, hy', e]
  -- Restricting a frame changes only membership proofs, so its pointwise basis is the same.
  rfl

variable [Fintype ι]

include hn hu in
/-- **Cartan's second structure equation**, evaluated on C¹ direction fields in
a C² local frame: `Fˡⱼ = dAˡⱼ + ∑ₘ Aˡₘ ∧ Aᵐⱼ`.
Section coefficients are columns, and the order of the wedge factors is matrix
multiplication order. -/
theorem coeff_curvatureOperator_eq_mextDeriv_add_wedge {x : M} (hx : x ∈ u)
    {X Y : Π y : M, TangentSpace I y}
    (hX : CMDiff[u] 1 (T% X)) (hY : CMDiff[u] 1 (T% Y)) (j l : ι) :
    hs.coeff l x (cov.curvatureOperator X Y (s j) x) =
      TauCeti.mextDeriv (hs.connectionForm cov j l) x ![X x, Y x] +
        ∑ m, ((hs.connectionForm cov m l).wedge (hs.connectionForm cov j m))
          x ![X x, Y x] := by
  have hcurv := hs.coeff_curvatureOperator hn hu cov hx hX hY j l
  rw [TauCeti.mextDeriv_apply_one
    ((hs.contMDiffAt_connectionForm cov hn hu hx j l).mdifferentiableAt one_ne_zero)
    ((hX.contMDiffAt (hu.mem_nhds hx)).mdifferentiableAt one_ne_zero)
    ((hY.contMDiffAt (hu.mem_nhds hx)).mdifferentiableAt one_ne_zero),
    hcurv]
  simp only [TauCeti.RoughForm.wedge_apply_one_one, connectionForm_apply,
    Matrix.cons_val_zero]
  simp only [mul_comm]
  abel

end IsLocalFrameOn

namespace IsLocalFrameOn

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {ι : Type*}
  {s : ι → Π x : M, TangentSpace I x} {u : Set M}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov 1]

/-- The connection one-forms of a C² frame for a globally C¹ connection are C¹ on the open
frame domain. -/
theorem contMDiffAt_connectionForm_of_global {n : ℕ∞ω} (hs : IsLocalFrameOn I E n s u)
    (hn : 2 ≤ n) (hu : IsOpen u) {x : M} (hx : x ∈ u) (j l : ι) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (hs.connectionForm cov j l y)) x :=
  have : ContMDiffCovariantDerivativeOn E 1 cov.toFun u :=
    cov.contMDiffCovariantDerivativeOn_of_isOpen (n := 1) hu
  hs.contMDiffAt_connectionForm cov hn hu hx j l

/-- Pulling back a connection one-form along a C² map gives a C¹ form
on the map's open domain. -/
theorem contDiffOn_mpullback_connectionForm
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → M} {v : Set F}
    {n : ℕ∞ω} (hs : IsLocalFrameOn I E n s u) (hn : 2 ≤ n) (hu : IsOpen u)
    (hv : IsOpen v) (hf : ContMDiffOn 𝓘(ℝ, F) I 2 f v) (hfu : MapsTo f v u) (j l : ι) :
    ContDiffOn ℝ (F := F [⋀^Fin 1]→L[ℝ] ℝ) 1
      (TauCeti.mpullback 𝓘(ℝ, F) I f (hs.connectionForm cov j l)) v := by
  intro x hx
  exact TauCeti.RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
    (((hs.contMDiffAt_connectionForm_of_global (cov := cov) hn hu (hfu hx) j l).mpullback_form
      (hf.contMDiffAt (hv.mem_nhds hx)) (by decide)).contMDiffWithinAt)

end IsLocalFrameOn
