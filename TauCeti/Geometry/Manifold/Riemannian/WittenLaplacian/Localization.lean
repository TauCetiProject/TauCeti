/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral

/-!
# The IMS localization formula for the Witten Laplacian on manifolds

Witten's analytic proof of the Morse inequalities localizes the quadratic form of the Witten
Laplacian `Δ_t = d_t^* d_t + d_t d_t^*` (`TauCeti.wittenLaplacian`) of a function `f` near the
critical points of `f` as `t → ∞`. The tool is the **IMS localization formula** (after Ismagilov,
Morgan and Sigal): for smooth functions `Jₐ`, indexed by a finite type, with `∑ₐ Jₐ² = 1`,

`∑ₐ Jₐ Δ_t (Jₐ α) = Δ_t α + (∑ₐ |grad Jₐ|²) α`

at every point (`TauCeti.sum_smul_wittenLaplacian_funSMulₗ_apply`). Integrated against a compactly
supported form `α`, it splits the quadratic form of `Δ_t` along the partition of unity, at the cost
of the potential `∑ₐ |grad Jₐ|²`, which does not depend on `t`:

`∑ₐ ∫_M ⟨Δ_t (Jₐ α), Jₐ α⟩ vol = ∫_M ⟨Δ_t α, α⟩ vol + ∫_M (∑ₐ |grad Jₐ|²) |α|² vol`

(`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ`). When `∑ₐ |grad Jₐ|² ≤ C`, the
quadratic form of `Δ_t` at `α` is therefore at least the sum of those at the pieces `Jₐ α`, minus
`C ∫_M |α|² vol` (`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le`). The pieces may
then be estimated separately: near a critical point by a harmonic-oscillator model, and away from
the critical points by the potential `t² |df|²`. This is the manifold form of the Euclidean formula
`TauCeti.sum_smul_euclideanWittenLaplacian_smul_apply`.

The proof expands `Δ_t = Δ + t K_f + t² |df|²` (`TauCeti.wittenLaplacian_apply`). The Hessian
term `K_f` is linear over smooth functions (`TauCeti.wittenHessianTerm_funSMulₗ`) and `t² |df|²` is
a multiplication operator, so they contribute `∑ₐ Jₐ² (t K_f + t² |df|²) α = (t K_f + t² |df|²) α`.
For the Hodge Laplacian `Δ`, the principal symbol `[[Δ, g], g] = -2 |grad g|²`
(`TauCeti.SmoothForm.coe_lie_lie_hodgeLaplacian_funSMulₗ`) gives

`g Δ (g α) = ½ Δ (g² α) + ½ g² Δα + |grad g|² α`,

which sums over a partition by squares (`TauCeti.SmoothForm.sum_funSMulₗ_funSMulₗ`) to
`Δα + (∑ₐ |grad Jₐ|²) α`.

## Main results

* `TauCeti.SmoothForm.tsupport_funSMulₗ_subset_left` and
  `TauCeti.SmoothForm.funSMulₗ_mem_compactlySupportedForms`: the piece `g α` of a compactly
  supported form `α` is compactly supported in the support of `g`.
* `TauCeti.sum_smul_wittenLaplacian_funSMulₗ_apply`: the IMS formula for the Witten Laplacian, at
  every point.
* `TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ`: its integrated form for compactly
  supported forms.
* `TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le`: the resulting lower bound for
  the quadratic form of `Δ_t` when the potential `∑ₐ |grad Jₐ|²` is bounded.
* `TauCeti.sum_integralTopForm_inner_funSMulₗ`: a partition by squares splits the `L²` norm of a
  compactly supported form.
* `TauCeti.sub_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_funSMulₗ`: lower
  bounds for the quadratic form of `Δ_t` at the pieces `Jₐ α` of a compactly supported form give
  one at `α`, at the cost of the potential.
* `TauCeti.sub_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`: a lower bound for the
  quadratic form of `Δ_t` on forms supported in the support of each `Jₐ` gives one on all
  compactly supported forms, at the cost of the potential.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692,
  Section 2.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Theorem 3.2 (the IMS localization formula) and Chapter 11 (Witten's proof of the Morse
  inequalities).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} {ι : Type*} [Fintype ι] {J : ι → C^∞⟮I, M; ℝ⟯}

/-! ### The pieces of a form -/

namespace SmoothForm

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The piece `g α` of a smooth form `α` is supported in the support of `g`. -/
theorem tsupport_funSMulₗ_subset_left (g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ k) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (funSMulₗ g α).val ⊆ _root_.tsupport g := by
  rw [coe_funSMulₗ]
  exact tsupport_smul_subset_left _ _

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The piece `g α` of a compactly supported smooth form `α` is compactly supported. -/
theorem funSMulₗ_mem_compactlySupportedForms (g : C^∞⟮I, M; ℝ⟯) {α : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k) : funSMulₗ g α ∈ compactlySupportedForms I M k := by
  refine (mem_compactlySupportedForms I).2
    (((mem_compactlySupportedForms I).1 hα).of_isClosed_subset (isClosed_tsupport _) ?_)
  rw [coe_funSMulₗ]
  exact tsupport_smul_subset_right _ _

end SmoothForm

/-! ### The IMS localization formula -/

/-- **The IMS localization formula for the Witten Laplacian**: for smooth functions `Jₐ` on an
oriented Riemannian manifold, indexed by a finite type, with `∑ₐ Jₐ² = 1`, at every point,

`∑ₐ Jₐ Δ_t (Jₐ α) = Δ_t α + (∑ₐ |grad Jₐ|²) α`.

The potential `∑ₐ |grad Jₐ|²` does not depend on `t`. At `t = 0` this is the IMS formula for the
Hodge Laplacian (`TauCeti.wittenLaplacian_zero`). -/
theorem sum_smul_wittenLaplacian_funSMulₗ_apply (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) (x : M) :
    ∑ a, J a x • (wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α)).val x =
      (wittenLaplacian o f t hkl α).val x +
        (∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2) • α.val x := by
  -- By the principal symbol `[[Δ, Jₐ], Jₐ] = -2 |grad Jₐ|²` of the Hodge Laplacian,
  -- `Jₐ Δ (Jₐ α) = ½ Δ (Jₐ (Jₐ α)) + ½ Jₐ² Δα + |grad Jₐ|² α`.
  have hΔ (a : ι) :
      J a x • (SmoothForm.hodgeLaplacian o hkl (SmoothForm.funSMulₗ (J a) α)).val x =
        (1 / 2 : ℝ) • (SmoothForm.hodgeLaplacian o hkl
            (SmoothForm.funSMulₗ (J a) (SmoothForm.funSMulₗ (J a) α))).val x +
          (J a x ^ 2 / 2) • (SmoothForm.hodgeLaplacian o hkl α).val x +
          ‖Manifold.mgradient I (J a) x‖ ^ 2 • α.val x := by
    have h := congrFun (SmoothForm.coe_lie_lie_hodgeLaplacian_funSMulₗ o hkl (J a) (J a) α) x
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub,
      Submodule.coe_sub, Pi.sub_apply, SmoothForm.coe_funSMulₗ, real_inner_self_eq_norm_sq] at h
    linear_combination (norm := module) (-1 / 2 : ℝ) • h
  -- The Hessian term and `t² |df|²` commute with `Jₐ`.
  have hsum : ∑ a, J a x • (wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α)).val x =
      ∑ a, ((1 / 2 : ℝ) • (SmoothForm.hodgeLaplacian o hkl
          (SmoothForm.funSMulₗ (J a) (SmoothForm.funSMulₗ (J a) α))).val x +
        (J a x ^ 2 / 2) • (SmoothForm.hodgeLaplacian o hkl α).val x +
        ‖Manifold.mgradient I (J a) x‖ ^ 2 • α.val x +
        J a x ^ 2 • (t • (wittenHessianTerm o f hkl α).val x +
          (t ^ 2 * ‖Manifold.mgradient I f x‖ ^ 2) • α.val x)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [wittenLaplacian_apply, wittenHessianTerm_funSMulₗ, SmoothForm.coe_funSMulₗ]
    linear_combination (norm := module) hΔ a
  -- Summing, `∑ₐ Jₐ (Jₐ α) = α` and `∑ₐ Jₐ² = 1`.
  have hΔsum : ∑ a, (SmoothForm.hodgeLaplacian o hkl
      (SmoothForm.funSMulₗ (J a) (SmoothForm.funSMulₗ (J a) α))).val x =
        (SmoothForm.hodgeLaplacian o hkl α).val x := by
    rw [← Finset.sum_apply, ← Submodule.coe_sum, ← map_sum, SmoothForm.sum_funSMulₗ_funSMulₗ hJ]
  rw [hsum]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul, ← Finset.sum_div,
    hΔsum, hJ, wittenLaplacian_apply]
  module

/-- **The integrated IMS localization formula for the Witten Laplacian**: for smooth functions
`Jₐ` on an oriented Riemannian manifold, indexed by a finite type, with `∑ₐ Jₐ² = 1`, and a
compactly supported smooth form `α`,

`∑ₐ ∫_M ⟨Δ_t (Jₐ α), Jₐ α⟩ vol = ∫_M ⟨Δ_t α, α⟩ vol + ∫_M (∑ₐ |grad Jₐ|²) |α|² vol`.

So the quadratic form of `Δ_t` splits along the partition of unity, up to the potential
`∑ₐ |grad Jₐ|²`, which does not depend on `t`. -/
theorem sum_integralTopForm_inner_wittenLaplacian_funSMulₗ (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) (hkl : k + l = m)
    {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) :
    ∑ a, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α)).val x)
        ((SmoothForm.funSMulₗ (J a) α).val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) +
      integralTopForm o (fun x ↦ ((∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2) *
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) •
          riemannianVolumeForm o x) := by
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  -- Since `α` is compactly supported, the top forms `⟨α, β⟩ vol` are integrable.
  have hint (β : SmoothForm I M ℝ k) :=
    SmoothForm.integrableTopForm_inner_smul_riemannianVolumeForm o hα β
  -- Move `Jₐ` across the pairing: `⟨Δ_t (Jₐ α), Jₐ α⟩ = ⟨α, Jₐ Δ_t (Jₐ α)⟩`.
  have hmove (a : ι) : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α)).val x)
        ((SmoothForm.funSMulₗ (J a) α).val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x)
        ((SmoothForm.funSMulₗ (J a)
          (wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α))).val x) •
          riemannianVolumeForm o x) := by
    congr 1
    funext x
    simp only [SmoothForm.coe_funSMulₗ, map_smul, LinearMap.smul_apply,
      alternatingFormInner_comm (α.val x)]
  -- By the IMS formula, the moved forms sum to `⟨α, Δ_t α⟩ vol + (∑ₐ |grad Jₐ|²) |α|² vol`.
  have hsum : (∑ a, fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x)
        ((SmoothForm.funSMulₗ (J a)
          (wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α))).val x) •
          riemannianVolumeForm o x) - (fun x ↦ alternatingFormInner (TangentSpace I x) k
        (α.val x) ((wittenLaplacian o f t hkl α).val x) • riemannianVolumeForm o x) =
      fun x ↦ ((∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2) *
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) •
          riemannianVolumeForm o x := by
    funext x
    rw [Pi.sub_apply, Finset.sum_apply]
    simp only [SmoothForm.coe_funSMulₗ]
    rw [← Finset.sum_smul, ← map_sum, sum_smul_wittenLaplacian_funSMulₗ_apply o f t hJ hkl α x,
      map_add, map_smul, smul_eq_mul, add_smul, add_sub_cancel_left]
  rw [Finset.sum_congr rfl fun a _ ↦ hmove a,
    ← integralTopForm_sum o _ _ fun a _ ↦ hint _, ← hsum,
    integralTopForm_sub_of_integrable o (IntegrableTopForm.sum b _ _ fun a _ ↦ hint _) (hint _),
    RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o
      (wittenLaplacian o f t hkl α).val]
  ring

/-- **The IMS localization inequality for the Witten Laplacian**: if the potential of a partition
by squares is bounded, `∑ₐ |grad Jₐ|² ≤ C`, then on an oriented Riemannian manifold of positive
dimension, for every compactly supported smooth form `α`,

`∑ₐ ∫_M ⟨Δ_t (Jₐ α), Jₐ α⟩ vol ≤ ∫_M ⟨Δ_t α, α⟩ vol + C ∫_M |α|² vol`.

Lower bounds for the quadratic form of `Δ_t` on the localized pieces `Jₐ α` therefore give a lower
bound for that of `α`, at a cost `C` independent of `t`. -/
theorem sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) {C : ℝ} (hC : ∀ x, ∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2 ≤ C)
    (hkl : k + l = m) {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) :
    ∑ a, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α)).val x)
        ((SmoothForm.funSMulₗ (J a) α).val x) • riemannianVolumeForm o x) ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) +
      C * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        (α.val x) (α.val x) • riemannianVolumeForm o x) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hint {h : M → ℝ} (hh : Continuous h) :=
    SmoothForm.integrableTopForm_mul_inner_smul_riemannianVolumeForm o hα α hh
  have hpot : Continuous fun x ↦ ∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2 :=
    continuous_finsetSum _ fun a _ ↦
      Manifold.continuous_norm_sq_mgradient ((J a).contMDiff.of_le (by simp))
  rw [sum_integralTopForm_inner_wittenLaplacian_funSMulₗ o f t hJ hkl hα,
    ← integralTopForm_mul_smul_riemannianVolumeForm, add_le_add_iff_left, ← sub_nonneg,
    ← integralTopForm_sub_of_integrable o (hint continuous_const) (hint hpot)]
  -- The integrand is `(C - ∑ₐ |grad Jₐ|²) |α|² vol`, with a nonnegative coefficient.
  have hsub : (fun x ↦ (C * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) •
        riemannianVolumeForm o x) - (fun x ↦ ((∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2) *
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) • riemannianVolumeForm o x) =
      fun x ↦ ((C - ∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2) *
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) •
          riemannianVolumeForm o x := by
    funext x
    rw [Pi.sub_apply, sub_mul]
    exact (sub_smul _ _ _).symm
  rw [hsub]
  exact integralTopForm_smul_riemannianVolumeForm_nonneg o fun x ↦
    mul_nonneg (sub_nonneg.2 (hC x)) (alternatingFormInner_self_nonneg _)

/-- **A partition by squares splits the `L²` norm of forms**: for smooth functions `Jₐ` on an
oriented Riemannian manifold, indexed by a finite type, with `∑ₐ Jₐ² = 1`, and a compactly
supported smooth form `α`,

`∑ₐ ∫_M |Jₐ α|² vol = ∫_M |α|² vol`.

This is the companion of the IMS formula
(`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ`) for the `L²` norm. -/
theorem sum_integralTopForm_inner_funSMulₗ (o : Manifold.Orientation I M (Fin m))
    (hJ : ∀ x, ∑ a, J a x ^ 2 = 1)
    {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) :
    ∑ a, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((SmoothForm.funSMulₗ (J a) α).val x) ((SmoothForm.funSMulₗ (J a) α).val x) •
          riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
        riemannianVolumeForm o x) := by
  -- The `a`-th term is the integral of `Jₐ² |α|² vol`.
  have hterm (a : ι) : (fun x ↦ alternatingFormInner (TangentSpace I x) k
      ((SmoothForm.funSMulₗ (J a) α).val x) ((SmoothForm.funSMulₗ (J a) α).val x) •
        riemannianVolumeForm o x) = fun x ↦ (J a x ^ 2 *
          alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) •
        riemannianVolumeForm o x := by
    funext x
    simp only [SmoothForm.coe_funSMulₗ, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring_nf
  simp only [hterm]
  rw [← integralTopForm_sum o _ _ fun a _ ↦
    SmoothForm.integrableTopForm_mul_inner_smul_riemannianVolumeForm o hα α
      (h := fun x ↦ J a x ^ 2) ((J a).contMDiff.continuous.pow 2)]
  congr 1
  funext x
  simp only [Finset.sum_apply, ← Finset.sum_smul, ← Finset.sum_mul, hJ, one_mul]

/-- **Lower bounds for the pieces of a form give one for the form.** Let `Jₐ` be smooth functions
on an oriented Riemannian manifold of positive dimension, indexed by a finite type, with
`∑ₐ Jₐ² = 1` and potential `∑ₐ |grad Jₐ|² ≤ C`. If a compactly supported smooth form `α` has
pieces `Jₐ α` satisfying `e ∫_M |Jₐ α|² vol ≤ ∫_M ⟨Δ_t (Jₐ α), Jₐ α⟩ vol` for every `a`, then

`(e - C) ∫_M |α|² vol ≤ ∫_M ⟨Δ_t α, α⟩ vol`. -/
theorem sub_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_funSMulₗ [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) {C : ℝ} (hC : ∀ x, ∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2 ≤ C)
    (hkl : k + l = m) {e : ℝ} {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k)
    (he : ∀ a, e * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((SmoothForm.funSMulₗ (J a) α).val x) ((SmoothForm.funSMulₗ (J a) α).val x) •
            riemannianVolumeForm o x) ≤
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((wittenLaplacian o f t hkl (SmoothForm.funSMulₗ (J a) α)).val x)
          ((SmoothForm.funSMulₗ (J a) α).val x) • riemannianVolumeForm o x)) :
    (e - C) * integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) • riemannianVolumeForm o x) ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) := by
  -- The IMS localization inequality reassembles the pieces.
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ he a
  rw [← Finset.mul_sum, sum_integralTopForm_inner_funSMulₗ o hJ hα] at hsum
  have hIMS := sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le o f t hJ hC hkl hα
  linarith

/-- **Local lower bounds for the Witten Laplacian give a global one.** Let `Jₐ` be smooth functions
on an oriented Riemannian manifold of positive dimension, indexed by a finite type, with
`∑ₐ Jₐ² = 1` and potential `∑ₐ |grad Jₐ|² ≤ C`. If for each `a`, every compactly supported smooth
form `β` supported in the support of `Jₐ` satisfies `e ∫_M |β|² vol ≤ ∫_M ⟨Δ_t β, β⟩ vol`, then
every compactly supported smooth form `α` satisfies

`(e - C) ∫_M |α|² vol ≤ ∫_M ⟨Δ_t α, α⟩ vol`.

The local bounds are applied to the pieces `Jₐ α`, and the IMS localization inequality
(`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le`) reassembles them. -/
theorem sub_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hJ : ∀ x, ∑ a, J a x ^ 2 = 1) {C : ℝ} (hC : ∀ x, ∑ a, ‖Manifold.mgradient I (J a) x‖ ^ 2 ≤ C)
    (hkl : k + l = m) {e : ℝ}
    (he : ∀ a (β : SmoothForm I M ℝ k),
      IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) β.val) →
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) β.val ⊆ _root_.tsupport (J a) →
      e * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (β.val x) (β.val x) •
          riemannianVolumeForm o x) ≤
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((wittenLaplacian o f t hkl β).val x) (β.val x) • riemannianVolumeForm o x))
    {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) :
    (e - C) * integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) • riemannianVolumeForm o x) ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) := by
  -- Each piece `Jₐ α` is compactly supported in the support of `Jₐ`.
  exact sub_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_funSMulₗ o f t hJ hC
    hkl hα fun a ↦ he a (SmoothForm.funSMulₗ (J a) α)
      ((mem_compactlySupportedForms I).1 (SmoothForm.funSMulₗ_mem_compactlySupportedForms _ hα))
      (SmoothForm.tsupport_funSMulₗ_subset_left _ _)

end TauCeti
