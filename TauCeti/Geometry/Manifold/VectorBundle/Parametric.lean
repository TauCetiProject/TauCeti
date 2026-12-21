/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic

/-!
# Parameter derivatives of vector bundle sections

A family of sections of a fixed vector bundle with normed fibres has a natural
parameter derivative within each fibre. Joint smoothness controls smoothness of
this derivative in the base variable, since every vector bundle trivialization
is linear in that fibre.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle FiberBundle Filter Function
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℝ (V y)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {W : ℝ → Π y : M, V y} {t : ℝ} {x : M}

/-- Near `x`, the fibrewise derivative of a jointly `C¹` section family is the
inverse trivialization applied to the derivative of its coordinates. -/
theorem eventually_deriv_section_eq_trivializationAt_symm {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hW : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, F)) n
      (fun q : ℝ × M ↦ TotalSpace.mk' F q.2 (W q.1 q.2)) (t, x)) :
    ∀ᶠ y in 𝓝 x, deriv (fun s ↦ W s y) t = (trivializationAt F V x).symm y
      (deriv (fun s ↦ (trivializationAt F V x ⟨y, W s y⟩).2) t) := by
  set e := trivializationAt F V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hG : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, F) 1
      (uncurry fun s y ↦ (e (TotalSpace.mk' F y (W s y))).2) (t, x) :=
    (contMDiffAt_totalSpace_iff.mp (hW.of_le hn)).2
  have hG1 := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp hG
  have hcurve : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun s ↦ (e ⟨y, W s y⟩).2) t :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually hG1).mono fun y hy ↦
      ((hy.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt
        one_ne_zero).differentiableAt
  filter_upwards [hcurve, e.open_baseSet.mem_nhds hx] with y hy hyb
  let L : F →L[ℝ] V y := e.symmL ℝ y
  have hd := (L.hasFDerivAt.comp_hasDerivAt t hy.hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦
      (e.symm_apply_apply_mk hyb (W s y)).symm.trans (e.symmL_apply (R := ℝ) hyb _).symm)
  exact hd.deriv.trans (e.symmL_apply (R := ℝ) hyb _)

/-- The fibrewise parameter derivative of a jointly `C^n` section family is
`C^m` in the base variable when `m + 1 ≤ n`. -/
theorem contMDiffAt_deriv_section_of_contMDiffAt {m n : WithTop ℕ∞}
    (hW : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, F)) n
      (fun q : ℝ × M ↦ TotalSpace.mk' F q.2 (W q.1 q.2)) (t, x)) (hmn : m + 1 ≤ n) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) m
      (fun y ↦ TotalSpace.mk' F y (deriv (fun s ↦ W s y) t)) x := by
  set e := trivializationAt F V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hG' := contMDiffAt_deriv_of_contMDiffAt_uncurry
    (F := fun s y ↦ (e ⟨y, W s y⟩).2) (contMDiffAt_totalSpace_iff.mp hW).2 hmn
  refine (contMDiffAt_section_iff x).2 (hG'.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_deriv_section_eq_trivializationAt_symm (le_trans le_add_self hmn) hW,
    e.open_baseSet.mem_nhds hx] with y hy hyb
  rw [hy, e.apply_mk_symm hyb]

omit [IsManifold I 2 M] in
/-- A jointly `C¹` family of sections is differentiable in each fibre,
at the given parameter and base point. -/
theorem differentiableAt_section_parameter
    (hW : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, F)) 1
      (fun q : ℝ × M ↦ TotalSpace.mk' F q.2 (W q.1 q.2)) (t, x)) :
    DifferentiableAt ℝ (fun s ↦ W s x) t := by
  set e := trivializationAt F V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hG : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, F) 1
      (uncurry fun s y ↦ (e (TotalSpace.mk' F y (W s y))).2) (t, x) :=
    (contMDiffAt_totalSpace_iff.mp hW).2
  have hd := ((hG.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt
    one_ne_zero).differentiableAt
  refine ((e.symmL ℝ x).differentiableAt.comp t hd).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_)
  simp only [Function.comp_apply, uncurry_apply_pair, id_eq]
  rw [e.symmL_apply hx, e.symm_apply_apply_mk hx]

end TauCeti.Manifold
