/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Basic
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Holder.Leibniz
import TauCeti.Analysis.Holder.FaaDiBruno
import TauCeti.Analysis.Holder.IsBigO
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hölder regularity of local inverses

Inversion preserves local `C^{n,α}` regularity for every finite order `n` and `α ≤ 1`.
Operator families may take values in maps over a normed real algebra, for example complex-linear
maps differentiated over the reals. Invertibility is required only at the base point.

At positive order, the lower inverse jets are locally Lipschitz by ordinary `C^n` inverse calculus.
Two bilinear Leibniz estimates applied to `D(H⁻¹) = -H⁻¹ (DH) H⁻¹` control the top inverse jet.
For an open partial homeomorphism, the inverse function theorem and composition with its inverse
then give the Hölder bound for the inverse chart.

Within sets that need not be open, such as relative balls `Set.range I ∩ ball z r` of a model with
corners, the same holds for mutually inverse `C^k` maps between sets with unique derivatives, with
derivatives taken within the sets. Here both maps are assumed `C^k`, so no inverse function theorem
and no completeness are needed: the derivative of the inverse `G` of `F` is `(DF ∘ G)⁻¹`, the
Hölder chain rule within a convex set bounds `DF ∘ G`, and inversion within a bounded convex set is
handled order by order through `D(B⁻¹) = -B⁻¹ (DB) B⁻¹`. This is the local estimate behind the
Hölder regularity of the inverse of a `C^{k,α}` diffeomorphism between manifolds with corners.

## Main results

* `ContDiffOn.exists_holderOnWith_iteratedFDeriv_clm_inverse`: inverse-family estimates on a ball.
* `ContDiffOn.exists_ckHolderSpaceOn_clm_inverse`: the inverse family in `CkHolderSpaceOn`.
* `OpenPartialHomeomorph.exists_holderOnWith_iteratedFDeriv_symm`: the inverse-chart estimate.
* `OpenPartialHomeomorph.exists_restr_holderOnWith_iteratedFDeriv_symm`: a restriction whose
  inverse is `C^{m+1,α}` on its whole target.
* `OpenPartialHomeomorph.exists_ckHolderSpaceOn_symm`: the inverse chart in `CkHolderSpaceOn`.
* `ContDiffOn.exists_holderOnWith_iteratedFDerivWithin_clm_inverse`: inversion of operator families
  within a bounded convex set.
* `ContDiffOn.exists_holderOnWith_iteratedFDerivWithin_of_invOn`: the inverse estimate for mutually
  inverse maps between sets with unique derivatives.
-/

public section

noncomputable section

open Set Filter Metric TopologicalSpace
open scoped NNReal Topology ContDiff

universe uP uV uW u𝕜 uE uF

/-- An invertible family that is `α`-Hölder with constant `C`, with inverse norms bounded by
`M`, has inverse `α`-Hölder constant `M * C * M`. No completeness is needed. -/
theorem HolderOnWith.clm_inverse_of_norm_le
    {𝕜 : Type u𝕜} [NontriviallyNormedField 𝕜] {P : Type uP} [PseudoMetricSpace P]
    {V : Type uV} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {W : Type uW} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {H : P → V →L[𝕜] W} {s : Set P} {C α M : ℝ≥0}
    (hH : HolderOnWith C α H s) (hinv : ∀ x ∈ s, (H x).IsInvertible)
    (hb : ∀ x ∈ s, ‖(H x).inverse‖ ≤ M) :
    HolderOnWith (M * C * M) α (fun x ↦ (H x).inverse) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm]
  have hd : ‖H y - H x‖ ≤ (C : ℝ) * dist x y ^ (α : ℝ) := by
    simpa only [← dist_eq_norm, dist_comm y x] using hH.dist_le hy hx
  calc
    ‖(H x).inverse - (H y).inverse‖ ≤ ‖(H x).inverse‖ * ‖H y - H x‖ * ‖(H y).inverse‖ :=
      (hinv x hx).norm_inverse_sub_inverse_le (hinv y hy)
    _ ≤ (M : ℝ) * ((C : ℝ) * dist x y ^ (α : ℝ)) * M := by
      gcongr
      exacts [hb x hx, hb y hy]
    _ = (M * C * M : ℝ≥0) * dist x y ^ (α : ℝ) := by push_cast; ring

section OperatorFamily

variable {𝕜 : Type u𝕜} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Type uV} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
  [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
  {W : Type uW} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedSpace ℝ W]
  [IsScalarTower ℝ 𝕜 W]


-- These curried composition maps put the inverse derivative formula in the bilinear form used
-- by the Hölder Leibniz estimate.
omit [CompleteSpace V] in
private def inverseDerivativeLeft :
    (P →L[ℝ] V →L[𝕜] W) →L[ℝ] (W →L[𝕜] V) →L[ℝ] P →L[ℝ] W →L[𝕜] W :=
  ((ContinuousLinearMap.compL 𝕜 W V W).bilinearRestrictScalars ℝ).precompL P

omit [CompleteSpace V] in
private def inverseDerivativeRight :
    (W →L[𝕜] V) →L[ℝ] (P →L[ℝ] W →L[𝕜] W) →L[ℝ] P →L[ℝ] W →L[𝕜] V :=
  ((ContinuousLinearMap.compL 𝕜 W W V).bilinearRestrictScalars ℝ).precompR P

private theorem fderiv_clm_inverse_precomp {H : P → V →L[𝕜] W} {x : P}
    (hH : DifferentiableAt ℝ H x) (hinv : (H x).IsInvertible) :
    fderiv ℝ (fun y ↦ (H y).inverse) x =
      -inverseDerivativeRight (P := P) (H x).inverse
        (inverseDerivativeLeft (fderiv ℝ H x) (H x).inverse) := by
  rw [(hH.hasFDerivAt.clm_inverse_of_completeSpace hinv).fderiv]
  ext v
  simp only [inverseDerivativeLeft, inverseDerivativeRight,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.bilinearRestrictScalars_apply_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    neg_apply, ContinuousLinearMap.flip_apply]

private theorem exists_ball_holder_fderiv_clm_inverse
    {H : P → V →L[𝕜] W} {s : Set P} {a : P} {k : ℕ} {α C D : ℝ≥0}
    (hs : IsOpen s) (ha : a ∈ s) (hα : α ≤ 1) (hH : ContDiffOn ℝ (k + 1) H s)
    (hinv : ∀ x ∈ s, (H x).IsInvertible)
    (hD : HolderOnWith C α (iteratedFDeriv ℝ k (fderiv ℝ H)) s)
    (hI : HolderOnWith D α (iteratedFDeriv ℝ k (fun x ↦ (H x).inverse)) s) :
    ∃ r > 0, ball a r ⊆ s ∧ ∃ K : ℝ≥0,
      HolderOnWith K α (iteratedFDeriv ℝ k (fderiv ℝ (fun x ↦ (H x).inverse)))
        (ball a r) := by
  let B := inverseDerivativeLeft (𝕜 := 𝕜) (P := P) (V := V) (W := W)
  let A := inverseDerivativeRight (𝕜 := 𝕜) (P := P) (V := V) (W := W)
  let I : P → W →L[𝕜] V := fun x ↦ (H x).inverse
  let G := fun x ↦ B (fderiv ℝ H x) (I x)
  let Q := fun x ↦ A (I x) (G x)
  have hInv : ContDiffOn ℝ (k + 1) I s := hH.clm_inverse hinv
  have hInvk : ContDiffOn ℝ k I s := hInv.of_le (by simp)
  have hDH : ContDiffOn ℝ k (fderiv ℝ H) s := hH.fderiv_of_isOpen hs (by simp)
  -- Control `DH ∘ H⁻¹` first, then compose on the left by `H⁻¹`.
  obtain ⟨r, hr, hrs, hG, C₁, h₁⟩ :=
    ContinuousLinearMap.exists_holderOnWith_iteratedFDeriv_comp₂
      (P := P) (A := P →L[ℝ] V →L[𝕜] W) (B := W →L[𝕜] V)
      (G := P →L[ℝ] W →L[𝕜] W) B (hs.mem_nhds ha) hα hDH hInvk hD hI
  obtain ⟨t, ht, htr, _, C₂, h₂⟩ :=
    ContinuousLinearMap.exists_holderOnWith_iteratedFDeriv_comp₂
      (P := P) (A := W →L[𝕜] V) (B := P →L[ℝ] W →L[𝕜] W)
      (G := P →L[ℝ] W →L[𝕜] V) A (ball_mem_nhds a hr) hα
        (hInvk.mono hrs) hG (hI.mono hrs) h₁
  have hts := htr.trans hrs
  have heq (x : P) (hx : x ∈ s) : fderiv ℝ I x = -Q x := by
    exact fderiv_clm_inverse_precomp
      ((hH.differentiableOn (by simp) x hx).differentiableAt (hs.mem_nhds hx)) (hinv x hx)
  have hneg := isometry_neg.comp_holderOnWith h₂
  refine ⟨t, ht, hts, C₂, hneg.congr fun x hx ↦ ?_⟩
  have hx' := hts hx
  have hev : fderiv ℝ I =ᶠ[𝓝 x] -Q :=
    Filter.Eventually.mono (hs.mem_nhds hx') fun y hy ↦ heq y hy
  simpa only [Function.comp_apply, Pi.neg_apply] using
    ((hev.iteratedFDeriv ℝ k).eq_of_nhds.trans iteratedFDeriv_neg_apply).symm

private theorem exists_ball_holder_clm_inverse_on
    {H : P → V →L[𝕜] W} {s : Set P} {a : P} {n : ℕ} {α C : ℝ≥0}
    (hs : IsOpen s) (ha : a ∈ s) (hα : α ≤ 1) (hH : ContDiffOn ℝ n H s)
    (hinv : ∀ x ∈ s, (H x).IsInvertible)
    (hD : HolderOnWith C α (iteratedFDeriv ℝ n H) s) :
    ∃ r > 0, ball a r ⊆ s ∧ ∃ K : ℝ≥0,
      HolderOnWith K α (iteratedFDeriv ℝ n (fun x ↦ (H x).inverse)) (ball a r) := by
  have hI := hH.clm_inverse hinv
  rcases n with _ | k
  · obtain ⟨r, hr, M, hb⟩ := (hI.contDiffAt (hs.mem_nhds ha)).exists_ball_bound_iteratedFDeriv
    obtain ⟨ρ, hρ, hρrs⟩ := Metric.eventually_nhds_iff_ball.mp
      (Filter.Eventually.and (ball_mem_nhds a hr) (hs.mem_nhds ha))
    have hρs : ball a ρ ⊆ s := fun x hx ↦ (hρrs x hx).2
    have hb' : ∀ x ∈ ball a ρ, ‖(H x).inverse‖ ≤ M.toNNReal := by
      intro x hx
      simpa using (hb 0 le_rfl x (hρrs x hx).1).trans
        (Real.le_coe_toNNReal M)
    have hD' := (TauCeti.holderOnWith_iteratedFDeriv_zero_iff.mp hD).mono hρs
    exact ⟨ρ, hρ, hρs, _, TauCeti.holderOnWith_iteratedFDeriv_zero_iff.mpr
      (hD'.clm_inverse_of_norm_le (fun x hx ↦ hinv x (hρs hx)) hb')⟩
  · have hLower : ContDiffAt ℝ 1 (iteratedFDeriv ℝ k (fun x ↦ (H x).inverse)) a :=
      (hI.contDiffAt (hs.mem_nhds ha)).iteratedFDeriv_right (by simp [add_comm])
    obtain ⟨r, hr, D, hIr⟩ :=
      (hLower.isBigO_sub_dist_rpow one_ne_zero hα).exists_holderOnWith_ball
    obtain ⟨ρ, hρ, hρrs⟩ := Metric.eventually_nhds_iff_ball.mp
      (Filter.Eventually.and (ball_mem_nhds a hr) (hs.mem_nhds ha))
    have hρr : ball a ρ ⊆ ball a r := fun x hx ↦ (hρrs x hx).1
    have hρs : ball a ρ ⊆ s := fun x hx ↦ (hρrs x hx).2
    obtain ⟨u, hu, hus, K, hK⟩ := exists_ball_holder_fderiv_clm_inverse isOpen_ball
      (mem_ball_self hρ) hα (hH.mono hρs) (fun x hx ↦ hinv x (hρs hx))
      ((TauCeti.holderOnWith_iteratedFDeriv_succ_iff.mp hD).mono hρs) (hIr.mono hρr)
    exact ⟨u, hu, hus.trans hρs, K, TauCeti.holderOnWith_iteratedFDeriv_succ_iff.mpr hK⟩

/-- Inversion preserves finite-order Hölder regularity near an invertible member of a family. -/
theorem ContDiffOn.exists_holderOnWith_iteratedFDeriv_clm_inverse
    {H : P → V →L[𝕜] W} {s : Set P} {a : P} {n : ℕ} {α C : ℝ≥0}
    (hH : ContDiffOn ℝ n H s) (hs : s ∈ 𝓝 a) (hα : α ≤ 1)
    (hD : HolderOnWith C α (iteratedFDeriv ℝ n H) s) (hinv : (H a).IsInvertible) :
    ∃ r > 0, ball a r ⊆ s ∧ (∀ x ∈ ball a r, (H x).IsInvertible) ∧
      ContDiffOn ℝ n (fun x ↦ (H x).inverse) (ball a r) ∧ ∃ K : ℝ≥0,
        HolderOnWith K α (iteratedFDeriv ℝ n (fun x ↦ (H x).inverse)) (ball a r) := by
  have hcont : ContinuousAt H a := (hH.contDiffAt hs).continuousAt
  have hev : ∀ᶠ x in 𝓝 a, x ∈ s ∧ (H x).IsInvertible :=
    Filter.Eventually.and hs (hcont.tendsto.eventually hinv.eventually_nhds)
  obtain ⟨t, ht, hgood⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hts : ball a t ⊆ s := fun x hx ↦ (hgood x hx).1
  have htinv : ∀ x ∈ ball a t, (H x).IsInvertible := fun x hx ↦ (hgood x hx).2
  obtain ⟨r, hr, hrt, K, hK⟩ := exists_ball_holder_clm_inverse_on isOpen_ball (mem_ball_self ht)
    hα (hH.mono hts) htinv (hD.mono hts)
  exact ⟨r, hr, hrt.trans hts, fun x hx ↦ htinv x (hrt hx),
    ((hH.mono hts).clm_inverse htinv).mono hrt, K, hK⟩

end OperatorFamily

/-- The inverse family lies in `CkHolderSpaceOn n α` on a ball about the base point, with
values `(H x).inverse`. -/
theorem ContDiffOn.exists_ckHolderSpaceOn_clm_inverse
    {𝕜 : Type u𝕜} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {V : Type uV} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
    [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
    {W : Type uW} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedSpace ℝ W]
    [IsScalarTower ℝ 𝕜 W]
    {H : P → V →L[𝕜] W} {s : Set P} {a : P} {n : ℕ} {α C : ℝ≥0}
    (hH : ContDiffOn ℝ n H s) (hs : s ∈ 𝓝 a) (hα : α ≤ 1)
    (hD : HolderOnWith C α (iteratedFDeriv ℝ n H) s) (hinv : (H a).IsInvertible) :
    ∃ r > 0, ball a r ⊆ s ∧ (∀ x ∈ ball a r, (H x).IsInvertible) ∧
      ∃ g : TauCeti.CkHolderSpaceOn n α ⟨ball a r, isOpen_ball⟩ (W →L[𝕜] V),
        ∀ x, g x = (H x).inverse := by
  obtain ⟨r, hr, hrs, hInv, hC, K, hK⟩ :=
    hH.exists_holderOnWith_iteratedFDeriv_clm_inverse hs hα hD hinv
  obtain ⟨t, ht, htr, g, hg⟩ := hC.exists_ckHolderSpaceOn_ball (ball_mem_nhds _ hr) hK
  exact ⟨t, ht, htr.trans hrs, fun x hx ↦ hInv x (htr hx), g, hg⟩

/-- The actual inverse of a finite-order Hölder local diffeomorphism is locally Hölder of
that same order. -/
theorem OpenPartialHomeomorph.exists_holderOnWith_iteratedFDeriv_symm
    {E : Type uE} {F : Type uF} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
    {m : ℕ} {α C : ℝ≥0} (e : OpenPartialHomeomorph E F) {a : E} (ha : a ∈ e.source)
    {s : Set E} (he : ContDiffOn ℝ (m + 1) e s) (hα : α ≤ 1) (hs : s ∈ 𝓝 a)
    (hH : HolderOnWith C α (iteratedFDeriv ℝ (m + 1) e) s)
    (hinv : (fderiv ℝ e a).IsInvertible) :
    ∃ r > 0, ball (e a) r ⊆ e.target ∧ ContDiffOn ℝ (m + 1) e.symm (ball (e a) r) ∧
      ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ (m + 1) e.symm) (ball (e a) r) := by
  let S := e.source ∩ interior s
  have hS : IsOpen S := e.open_source.inter isOpen_interior
  have haS : a ∈ S := ⟨ha, mem_interior_iff_mem_nhds.mpr hs⟩
  have heS : ContDiffOn ℝ (m + 1) e S := he.mono (inter_subset_right.trans interior_subset)
  have hDf : ContDiffOn ℝ m (fderiv ℝ e) S := heS.fderiv_of_isOpen hS (by simp)
  have hDH := (TauCeti.holderOnWith_iteratedFDeriv_succ_iff.mp hH).mono
    (inter_subset_right.trans interior_subset : S ⊆ s)
  obtain ⟨r, hr, hrs, hrinv, hFI, K, hK⟩ :=
    hDf.exists_holderOnWith_iteratedFDeriv_clm_inverse (hS.mem_nhds haS) hα hDH hinv
  let U := e.target ∩ e.symm ⁻¹' ball a r
  have hU : IsOpen U := e.isOpen_inter_preimage_symm isOpen_ball
  have haU : e a ∈ U := by
    refine ⟨e.map_source ha, ?_⟩
    simpa only [mem_preimage, e.left_inv ha] using (mem_ball_self hr : a ∈ ball a r)
  have hg : ContDiffOn ℝ (m + 1) e.symm U :=
    e.contDiffOn_symm_inter_preimage isOpen_ball ((heS.mono hrs).mono inter_subset_right)
      (fun x hx ↦ hrinv x hx.2)
  let H : E → F →L[ℝ] E := fun x ↦ (fderiv ℝ e x).inverse
  have hKw : HolderOnWith K α (iteratedFDerivWithin ℝ m H (ball a r)) (ball a r) :=
    hK.congr fun x hx ↦ (iteratedFDerivWithin_of_isOpen m isOpen_ball hx).symm
  obtain ⟨t, ht, N, hN⟩ := TauCeti.exists_holderOnWith_iteratedFDerivWithin_comp
    hα (hU.mem_nhds haU) isOpen_ball.uniqueDiffOn hg hFI (fun _ hy ↦ hy.2)
    self_mem_nhdsWithin hKw
  obtain ⟨ρ, hρ, hρtU⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and (ball_mem_nhds (e a) ht) (hU.mem_nhds haU))
  have hρt : ball (e a) ρ ⊆ ball (e a) t := fun y hy ↦ (hρtU y hy).1
  have hρU : ball (e a) ρ ⊆ U := fun y hy ↦ (hρtU y hy).2
  have heq (y : F) (hy : y ∈ U) : H (e.symm y) = fderiv ℝ e.symm y := by
    have hd := (heS.mono hrs).contDiffAt (isOpen_ball.mem_nhds hy.2)
    have hds := hg.contDiffAt (hU.mem_nhds hy)
    exact ((hrinv _ hy.2).eq_inverse_of_comp_eq_id_left
      (e.fderiv_symm_comp_fderiv hy.1 (hd.differentiableAt (by simp))
        (hds.differentiableAt (by simp)))).symm
  have htop : HolderOnWith N α (iteratedFDeriv ℝ m (fderiv ℝ e.symm)) (ball (e a) ρ) := by
    refine (hN.mono hρt).congr fun y hy ↦ ?_
    rw [iteratedFDerivWithin_of_isOpen m hU (hρU hy)]
    have hev : H ∘ e.symm =ᶠ[𝓝 y] fderiv ℝ e.symm :=
      Filter.Eventually.mono (hU.mem_nhds (hρU hy)) fun z hz ↦ heq z hz
    exact (hev.iteratedFDeriv ℝ m).eq_of_nhds
  exact ⟨ρ, hρ, fun y hy ↦ (hρU hy).1, hg.mono hρU, N,
    TauCeti.holderOnWith_iteratedFDeriv_succ_iff.mpr htop⟩

/-- An open partial homeomorphism that is `C^{m+1}` on a neighbourhood `s` of `a`, with
`α`-Hölder `(m+1)`-th derivative there and invertible derivative at `a`, restricts around `a` to an
open partial homeomorphism with the same values whose inverse is `C^{m+1}` on its target, with
`α`-Hölder `(m+1)`-th derivative there. -/
theorem OpenPartialHomeomorph.exists_restr_holderOnWith_iteratedFDeriv_symm
    {E : Type uE} {F : Type uF} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
    {m : ℕ} {α C : ℝ≥0} (e : OpenPartialHomeomorph E F) {a : E} (ha : a ∈ e.source)
    {s : Set E} (he : ContDiffOn ℝ (m + 1) e s) (hα : α ≤ 1) (hs : s ∈ 𝓝 a)
    (hH : HolderOnWith C α (iteratedFDeriv ℝ (m + 1) e) s)
    (hinv : (fderiv ℝ e a).IsInvertible) :
    ∃ e' : OpenPartialHomeomorph E F, ⇑e' = ⇑e ∧ a ∈ e'.source ∧ e'.source ⊆ e.source ∧
      ContDiffOn ℝ (m + 1) e'.symm e'.target ∧
      ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ (m + 1) e'.symm) e'.target := by
  obtain ⟨r, hr, -, hsymm, K, hK⟩ := e.exists_holderOnWith_iteratedFDeriv_symm ha he hα hs hH
    hinv
  set e' := e.restrOpen (e.source ∩ e ⁻¹' ball (e a) r) (e.isOpen_inter_preimage isOpen_ball)
  -- The target of `e'` lies in the ball, since `e'` maps its source there.
  have ht : e'.target ⊆ ball (e a) r := fun w hw ↦ by
    have h : e (e'.symm w) ∈ ball (e a) r := (e'.map_target hw).2.2
    rwa [show e (e'.symm w) = w from e'.right_inv hw] at h
  exact ⟨e', rfl, ⟨ha, ha, mem_ball_self hr⟩, fun z hz ↦ hz.1, hsymm.mono ht, K, hK.mono ht⟩

/-- The inverse chart lies in `CkHolderSpaceOn (m + 1) α` on a ball about the image point,
with values `e.symm x`. -/
theorem OpenPartialHomeomorph.exists_ckHolderSpaceOn_symm
    {E : Type uE} {F : Type uF} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
    {m : ℕ} {α C : ℝ≥0} (e : OpenPartialHomeomorph E F) {a : E} (ha : a ∈ e.source)
    {s : Set E} (he : ContDiffOn ℝ (m + 1) e s) (hα : α ≤ 1) (hs : s ∈ 𝓝 a)
    (hH : HolderOnWith C α (iteratedFDeriv ℝ (m + 1) e) s)
    (hinv : (fderiv ℝ e a).IsInvertible) :
    ∃ r > 0, ball (e a) r ⊆ e.target ∧
      ∃ g : TauCeti.CkHolderSpaceOn (m + 1) α ⟨ball (e a) r, isOpen_ball⟩ E,
        ∀ x, g x = e.symm x := by
  obtain ⟨r, hr, hrt, hC, K, hK⟩ :=
    e.exists_holderOnWith_iteratedFDeriv_symm ha he hα hs hH hinv
  obtain ⟨t, ht, htr, g, hg⟩ := hC.exists_ckHolderSpaceOn_ball (ball_mem_nhds _ hr) hK
  exact ⟨t, ht, htr.trans hrt, g, hg⟩

section WithinSet

/-- Differentiating `B⁻¹ B = 1` within `t`: where both `B` and its inverse family are
differentiable within `t`, `D(B⁻¹) v = -B⁻¹ (DB v) B⁻¹`. -/
private theorem fderivWithin_clm_inverse_apply_apply
    {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B : P → X →L[ℝ] Y} {t : Set P} {x : P} (ht : UniqueDiffWithinAt ℝ t x)
    (hBd : DifferentiableWithinAt ℝ B t x)
    (hAd : DifferentiableWithinAt ℝ (fun y ↦ (B y).inverse) t x)
    (hinv : ∀ y ∈ t, (B y).IsInvertible) (hx : x ∈ t) (v : P) (w : Y) :
    fderivWithin ℝ (fun y ↦ (B y).inverse) t x v w =
      -(B x).inverse (fderivWithin ℝ B t x v ((B x).inverse w)) := by
  have h0 : fderivWithin ℝ (fun y ↦ (B y).inverse.comp (B y)) t x = 0 := by
    rw [fderivWithin_congr' (f := fun _ ↦ ContinuousLinearMap.id ℝ X)
      (fun y hy ↦ (hinv y hy).inverse_comp_self) hx]
    exact fderivWithin_const_apply _
  rw [fderivWithin_clm_comp ht hAd hBd] at h0
  have h1 := congrArg (fun T ↦ T v ((B x).inverse w)) h0
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, zero_apply,
    (hinv x hx).self_apply_inverse] at h1
  exact eq_neg_of_add_eq_zero_right h1

/-- **Inversion within a set.** On a bounded convex set `t` with unique derivatives, let `B` be
an invertible operator family whose `m`th derivative within `t` is `α`-Hölder, `α ≤ 1`. If the
inverse family is `C^m` on `t` and bounded there, its `m`th derivative within `t` is `α`-Hölder on
`t`. The set need not be open, and no completeness is needed: the inverse family is assumed
`C^m`, and `D(B⁻¹) = -B⁻¹ (DB) B⁻¹` gives the Hölder bound order by order. -/
theorem ContDiffOn.exists_holderOnWith_iteratedFDerivWithin_clm_inverse
    {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B : P → X →L[ℝ] Y} {t : Set P} {m : ℕ} {α C M : ℝ≥0}
    (hB : ContDiffOn ℝ m B t) (ht : UniqueDiffOn ℝ t) (hconv : Convex ℝ t)
    (hbdd : Bornology.IsBounded t) (hα : α ≤ 1) (hinv : ∀ x ∈ t, (B x).IsInvertible)
    (hA : ContDiffOn ℝ m (fun x ↦ (B x).inverse) t) (hAM : ∀ x ∈ t, ‖(B x).inverse‖ ≤ M)
    (hBH : HolderOnWith C α (iteratedFDerivWithin ℝ m B t) t) :
    ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDerivWithin ℝ m (fun x ↦ (B x).inverse) t) t := by
  set A : P → Y →L[ℝ] X := fun x ↦ (B x).inverse
  obtain ⟨N, hN⟩ := hB.exists_norm_iteratedFDerivWithin_le_of_holderOnWith ht hconv hbdd hBH
  have hBj (j : ℕ) (hj : j ≤ m) :
      HolderOnWith (C + 3 * N) α (iteratedFDerivWithin ℝ j B t) t :=
    hB.holderOnWith_iteratedFDerivWithin_of_le ht hconv hj hα hN hBH
  suffices h : ∀ j ≤ m, ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDerivWithin ℝ j A t) t from
    h m le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := TauCeti.holderOnWith_iteratedFDerivWithin_zero_iff.1 (hBj 0 (Nat.zero_le _))
    exact ⟨_, TauCeti.holderOnWith_iteratedFDerivWithin_zero_iff.2
      (h0.clm_inverse_of_norm_le hinv hAM)⟩
  | succ j ih =>
    intro hj
    obtain ⟨K, hK⟩ := ih (by omega)
    let DB := fderivWithin ℝ B t
    -- `Lf (DB x) (A x) v = DB x v ∘ A x` and `Rf (A x) T v = A x ∘ T v`.
    let Lf := (ContinuousLinearMap.compL ℝ Y X Y).precompL P
    let Rf := (ContinuousLinearMap.compL ℝ Y Y X).precompR P
    let Q := fun x ↦ Lf (DB x) (A x)
    have hAj : ContDiffOn ℝ j A t := hA.of_le (by exact_mod_cast (by omega : j ≤ m))
    have hDB : ContDiffOn ℝ j DB t :=
      hB.fderivWithin ht (by exact_mod_cast (by omega : j + 1 ≤ m))
    have hDBH : HolderOnWith (C + 3 * N) α (iteratedFDerivWithin ℝ j DB t) t :=
      (TauCeti.holderOnWith_iteratedFDerivWithin_succ_iff ht).1 (hBj (j + 1) hj)
    -- The `j`th derivative of `A (DB) A` is Hölder by two bilinear Leibniz estimates.
    obtain ⟨K₁, hK₁⟩ :=
      Lf.exists_holderOnWith_iteratedFDerivWithin_comp₂_of_convex hDB hAj ht hconv hbdd hα hDBH hK
    have hQ := Lf.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hDB hAj
    obtain ⟨K₂, hK₂⟩ := Rf.exists_holderOnWith_iteratedFDerivWithin_comp₂_of_convex
      (G := P →L[ℝ] Y →L[ℝ] X) hAj hQ ht hconv hbdd hα hK hK₁
    -- `DA = -A (DB) A`.
    have hderiv : EqOn (fderivWithin ℝ A t) (-fun x ↦ Rf (A x) (Q x)) t := by
      intro x hx
      ext v w
      simp only [Pi.neg_apply, neg_apply, Rf, Q, Lf, DB, ContinuousLinearMap.precompL_apply,
        ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.comp_apply]
      exact fderivWithin_clm_inverse_apply_apply (ht x hx)
        (hB.differentiableOn (by exact_mod_cast (by omega : m ≠ 0)) x hx)
        (hA.differentiableOn (by exact_mod_cast (by omega : m ≠ 0)) x hx) hinv hx v w
    refine ⟨K₂, (TauCeti.holderOnWith_iteratedFDerivWithin_succ_iff ht).2 ?_⟩
    refine (isometry_neg.comp_holderOnWith hK₂).congr fun x hx ↦ ?_
    rw [iteratedFDerivWithin_congr hderiv hx, iteratedFDerivWithin_neg_apply ht hx,
      Function.comp_apply]

/-- Under the hypotheses of `ContDiffOn.exists_holderOnWith_iteratedFDerivWithin_of_invOn`, with
`k = m + 1`, the family `DF ∘ G` of derivatives within `s` has `α`-Hölder `m`th derivative within
`t` near `w₀`. -/
private theorem exists_holderOnWith_iteratedFDerivWithin_fderivWithin_comp
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {F : E → E'} {G : E' → E} {s : Set E} {t : Set E'} {m : ℕ}
    {α C : ℝ≥0} {w₀ : E'}
    (hG : ContDiffOn ℝ (m + 1 : ℕ) G t) (hF : ContDiffOn ℝ (m + 1 : ℕ) F s) (hα : α ≤ 1)
    (hus : UniqueDiffOn ℝ s) (hut : UniqueDiffOn ℝ t) (hconv : Convex ℝ t)
    (hGts : MapsTo G t s) (hw₀ : w₀ ∈ t) {V : Set E} (hV : V ∈ 𝓝[s] (G w₀))
    (hFH : HolderOnWith C α (iteratedFDerivWithin ℝ (m + 1) F s) V) :
    ∃ r > 0, ∃ L : ℝ≥0, HolderOnWith L α
      (iteratedFDerivWithin ℝ m (fderivWithin ℝ F s ∘ G) t) (t ∩ ball w₀ r) := by
  have hDF : ContDiffOn ℝ m (fderivWithin ℝ F s) s := hF.fderivWithin hus (by simp)
  have hGm : ContDiffOn ℝ m G t := hG.of_le (by simp)
  have hDFH : HolderOnWith C α (iteratedFDerivWithin ℝ m (fderivWithin ℝ F s) s) (V ∩ s) := by
    rw [holderOnWith_iff_dist_le] at hFH ⊢
    intro x hx y hy
    have h := hFH x hx.1 y hy.1
    rwa [iteratedFDerivWithin_succ_eq_comp_right hus hx.2,
      iteratedFDerivWithin_succ_eq_comp_right hus hy.2, Function.comp_apply, Function.comp_apply,
      LinearIsometryEquiv.dist_map] at h
  have hVs : V ∩ s ∈ 𝓝[s] (G w₀) := inter_mem hV self_mem_nhdsWithin
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- Order zero: `DF` is Hölder and `G` is Lipschitz near `w₀`.
    have htc : Tendsto G (𝓝[t] w₀) (𝓝[s] (G w₀)) := tendsto_nhdsWithin_iff.mpr
      ⟨(hG w₀ hw₀).continuousWithinAt, mem_of_superset self_mem_nhdsWithin hGts⟩
    obtain ⟨K, W, hW, hKW⟩ := ((hG w₀ hw₀).of_le (by simp)).exists_lipschitzOnWith hconv
    have h0 : HolderOnWith C α (fderivWithin ℝ F s) (V ∩ s) := by
      simpa only [holderOnWith_iff_dist_le, iteratedFDerivWithin_zero_eq_comp,
        Function.comp_apply, LinearIsometryEquiv.dist_map] using hDFH
    obtain ⟨r, hr, L, hL⟩ := (h0.isBigO_comp_sub_dist_rpow_of_lipschitzOnWith hW hKW
      (htc.eventually hVs)).exists_holderOnWith_inter_ball (φ := fderivWithin ℝ F s ∘ G)
    refine ⟨r, hr, L, ?_⟩
    simpa only [holderOnWith_iff_dist_le, iteratedFDerivWithin_zero_eq_comp,
      Function.comp_apply, LinearIsometryEquiv.dist_map] using hL
  · -- Positive order: the Hölder chain rule within `t`, with `G` of class `C^{m+1}`.
    obtain ⟨r₁, hr₁, C₁, hC₁⟩ := (((hG w₀ hw₀).iteratedFDerivWithin_right (i := m) hut
      (by simp [add_comm]) hw₀).isBigO_sub_dist_rpow_of_convex hconv
      hα).exists_holderOnWith_inter_ball
    exact TauCeti.exists_holderOnWith_iteratedFDerivWithin_comp_of_convex hm hα hconv hw₀ hut hus
      hGm hDF hGts (inter_mem_nhdsWithin t (ball_mem_nhds w₀ hr₁)) hVs hC₁ hDFH

/-- **Hölder regularity of an inverse within sets.** Let `F` be `C^k` on `s` and `G` be `C^k` on
a convex set `t`, `1 ≤ k`, with `s` and `t` sets with unique derivatives, and let `F` and `G` be
mutually inverse bijections between `s` and `t`. If the `k`th derivative of `F` within `s` is
`α`-Hölder near `G w₀`, `α ≤ 1`, then the `k`th derivative of `G` within `t` is `α`-Hölder on a
relative ball of `t` around `w₀`. This applies to sets of the form `Set.range I ∩ U` for a model
with corners `I` and an open set `U`, at boundary and corner points alike. -/
theorem ContDiffOn.exists_holderOnWith_iteratedFDerivWithin_of_invOn
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {F : E → E'} {G : E' → E} {s : Set E} {t : Set E'} {k : ℕ}
    {α C : ℝ≥0} {w₀ : E'}
    (hG : ContDiffOn ℝ k G t) (hF : ContDiffOn ℝ k F s) (hk : 1 ≤ k) (hα : α ≤ 1)
    (hus : UniqueDiffOn ℝ s) (hut : UniqueDiffOn ℝ t) (hconv : Convex ℝ t)
    (hFst : MapsTo F s t) (hGts : MapsTo G t s) (hinv : InvOn G F s t) (hw₀ : w₀ ∈ t)
    {V : Set E} (hV : V ∈ 𝓝[s] (G w₀))
    (hFH : HolderOnWith C α (iteratedFDerivWithin ℝ k F s) V) :
    ∃ r > 0, ∃ L : ℝ≥0, HolderOnWith L α (iteratedFDerivWithin ℝ k G t) (t ∩ ball w₀ r) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set B : E' → E →L[ℝ] E' := fderivWithin ℝ F s ∘ G
  have hGd : DifferentiableOn ℝ G t := hG.differentiableOn (by simp)
  -- `B w = DF(G w)` is invertible with inverse `DG(w)`, by the chain rule for `F ∘ G = id`.
  have hBinv (w : E') (hw : w ∈ t) :
      (B w).IsInvertible ∧ fderivWithin ℝ G t w = (B w).inverse := by
    have hF' : HasFDerivWithinAt F (B w) s (G w) :=
      ((hF.differentiableOn (by simp)) _ (hGts hw)).hasFDerivWithinAt
    have hG' : HasFDerivWithinAt G (fderivWithin ℝ G t w) t (F (G w)) := by
      rw [hinv.2 hw]
      exact (hGd w hw).hasFDerivWithinAt
    have hinvB := hF'.isInvertible_of_invOn hG' hFst hGts hinv (hus _ (hGts hw))
      (by rw [hinv.2 hw]; exact hut w hw) (hGts hw)
    refine ⟨hinvB, hinvB.eq_inverse_of_comp_eq_id_right ((hut w hw).eq
      (hF'.comp w (hGd w hw).hasFDerivWithinAt hGts) ?_)⟩
    exact (hasFDerivWithinAt_id w t).congr (fun _ hz ↦ hinv.2 hz) (hinv.2 hw)
  obtain ⟨r, hr, L, hL⟩ := exists_holderOnWith_iteratedFDerivWithin_fderivWithin_comp hG hF hα
    hus hut hconv hGts hw₀ hV hFH
  -- `DG` is bounded near `w₀`.
  have hAc : ContinuousWithinAt (fderivWithin ℝ G t) t w₀ :=
    hG.continuousOn_fderivWithin hut (by simp) w₀ hw₀
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhdsWithin_iff.1
    (hAc.norm.eventually_lt_const (lt_add_one ‖fderivWithin ℝ G t w₀‖))
  -- On the relative ball `u`, inversion of `B` bounds the derivatives of `DG = B⁻¹`.
  set u := t ∩ ball w₀ (min r ε)
  have hur : u ⊆ t ∩ ball w₀ r := fun x hx ↦ ⟨hx.1, ball_subset_ball (min_le_left _ _) hx.2⟩
  have hAu (x : E') (hx : x ∈ u) : ‖(B x).inverse‖ ≤ (‖fderivWithin ℝ G t w₀‖ + 1).toNNReal := by
    rw [← (hBinv x hx.1).2]
    exact (hεA ⟨ball_subset_ball (min_le_right _ _) hx.2, hx.1⟩).le.trans
      (Real.le_coe_toNNReal _)
  have hBc : ContDiffOn ℝ m B u :=
    ((hF.fderivWithin hus (by simp)).comp (hG.of_le (by simp)) hGts).mono inter_subset_left
  have hAcont : ContDiffOn ℝ m (fun x ↦ (B x).inverse) u :=
    ((hG.fderivWithin hut le_rfl).mono inter_subset_left).congr fun x hx ↦ (hBinv x hx.1).2.symm
  obtain ⟨K, hK⟩ := hBc.exists_holderOnWith_iteratedFDerivWithin_clm_inverse
    (hut.inter isOpen_ball) (hconv.inter (convex_ball _ _))
    (isBounded_ball.subset inter_subset_right) hα (fun x hx ↦ (hBinv x hx.1).1) hAcont hAu
    ((hL.mono hur).congr fun x hx ↦ (iteratedFDerivWithin_inter_open isOpen_ball hx.2).symm)
  -- Uncurry `D^m (DG)` to `D^(m+1) G`.
  refine ⟨min r ε, lt_min hr hε, K,
    ((continuousMultilinearCurryRightEquiv' ℝ m E' E).symm.isometry.comp_holderOnWith hK).congr
    fun x hx ↦ ?_⟩
  rw [iteratedFDerivWithin_succ_eq_comp_right hut hx.1, Function.comp_apply, Function.comp_apply,
    iteratedFDerivWithin_congr (fun y (hy : y ∈ u) ↦ (hBinv y hy.1).2.symm) hx,
    iteratedFDerivWithin_inter_open isOpen_ball hx.2]

end WithinSet
