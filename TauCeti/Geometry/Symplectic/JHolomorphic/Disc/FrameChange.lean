/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Geometry.Manifold.VectorBundle.FiberwiseLinear
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.TubeChart
import TauCeti.Analysis.Calculus.FDeriv.Comp

/-!
# Changing the normal frame of a tube foliated by pseudoholomorphic discs

Near an embedded pseudoholomorphic curve `C` in an almost complex four-manifold, Taubes reads the
fields in coordinates `(z, w)` given by a map `F(z, w)` from a disc bundle of the normal bundle
`N_C`, whose restriction to each normal disc `w ↦ F(z, w)` is a `J`-holomorphic disc through `z`.
Locally such a chart is built from a normal frame: a direction `ξ₀` transverse to the curve, the
first jet at `z` of the disc `w ↦ F(z, w)`
(`TauCeti.exists_pos_exists_openPartialHomeomorph_pullbackEnd_apply_zero_mk_eq`). To patch the
local charts over `N_C`, one compares the charts of two unitary normal frames `ξ` and
`ξ' = g(z) ξ`, where `g` is a field of unit complex numbers on the curve.

The rotation-equivariance of the discs, `u_{c ξ}(w) = u_ξ(c w)` for `|c| = 1` (`TauCeti.`
`exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_sub_le_and_apply_smul_eq`),
says that changing the frame of a single disc rotates its parameter. This file does the same for
the whole tube. The **normal rotation** by a field `g : E → Circle`, continuous on an open set `s`,
is the open partial homeomorphism

`R_g (p, w) = (p, g(p) w)`

of the tube `s ×ˢ ball 0 ε` onto itself, with inverse `R_{g⁻¹}` (`TauCeti.normalRotation`): the
restriction to the tube of Mathlib's fibrewise-linear open partial homeomorphism
`FiberwiseLinear.openPartialHomeomorph` of `s ×ˢ ℂ` given by the rotations `rotation (g p)`. For a
tube chart `e` on `s ×ˢ ball 0 ε` the chart of the frame `g ξ₀` is `R_g` followed by `e`,
`e_g (p, w) = e (p, g(p) w)`, which has the same image and the same normal discs, parametrized
differently. Then:

* `e_g` has the source of `e` (`TauCeti.normalRotation_trans_source`), and two such charts differ
  by the rotation by `g⁻¹ g'`: `e_{g'} (p, w) = e_g (p, g(p)⁻¹ g'(p) w)`
  (`TauCeti.normalRotation_trans_apply_eq`), so `R_{g'} = R_g ∘ R_{g⁻¹ g'}` describes every change
  of unitary normal frame; at the level of rotations, `R_g` followed by `R_{g'}` is `R_{g' g}`
  (`TauCeti.normalRotation_trans_normalRotation`) and the inverse of `R_g` is `R_{g⁻¹}`
  (`TauCeti.normalRotation_symm`);
* if `g` is `C^n` on `s`, then `e_g` and its inverse are `C^n` whenever `e` and its inverse are
  (`TauCeti.contDiffOn_normalRotation_trans`, `TauCeti.contDiffOn_normalRotation_trans_symm`);
* along the zero section, where `e` has the derivative `(v, ζ) ↦ ι v + ζ ξ₀`, the chart `e_g` has
  the derivative `(v, ζ) ↦ ι v + ζ g(p) ξ₀` at `(p, 0)`
  (`TauCeti.hasFDerivAt_normalRotation_trans_mk_zero`): its normal frame is `g ξ₀`;
* rescaling the parameter of a solution of the Cauchy–Riemann equation by any `c : ℂ` gives a
  solution (`TauCeti.cauchyRiemann_comp_mul_left`), so the vertical slices of `e_g` solve the
  Cauchy–Riemann equation wherever those of `e` do (`TauCeti.cauchyRiemann_normalRotation_trans`).

Combining these with the tube chart of
`TauCeti.exists_pos_exists_openPartialHomeomorph_pullbackEnd_apply_zero_mk_eq` gives, for every
`C¹` unitary frame field `g` along the base, a `C¹` chart with `C¹` inverse on the same tube,
foliated by the same `J`-holomorphic discs, with normal frame `g ξ₀` along the zero section and
the structure read in it standard on vertical vectors
(`TauCeti.exists_pos_exists_openPartialHomeomorph_forall_normalRotation_trans`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public noncomputable section

open Complex Metric Set Function Filter
open scoped NNReal Topology

namespace TauCeti

/-! ### The normal rotation of a tube -/

section NormalRotation

variable {E : Type*} [TopologicalSpace E] {g : E → Circle} {s : Set E}

/-- The rotations `w ↦ g(p) w` depend continuously on `p ∈ s` as real-linear maps of `ℂ` when `g`
is continuous on `s`. -/
theorem continuousOn_rotation_comp (hg : ContinuousOn (fun p ↦ (g p : ℂ)) s) :
    ContinuousOn (fun p ↦ ((rotation (g p)).toContinuousLinearEquiv : ℂ →L[ℝ] ℂ)) s :=
  -- `rotation (g p) z` and `ContinuousLinearMap.mul ℝ ℂ (g p) z` both simplify to `g p * z`.
  ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp_continuousOn hg).congr fun _ _ ↦
    ContinuousLinearMap.ext fun _ ↦ by simp

/-- The pointwise inverse of a field of unit complex numbers is continuous on `s` when the field
is. -/
theorem continuousOn_coe_inv (hg : ContinuousOn (fun p ↦ (g p : ℂ)) s) :
    ContinuousOn (fun p ↦ ((g⁻¹ p : Circle) : ℂ)) s := by
  simp only [Pi.inv_apply, Circle.coe_inv]
  exact hg.inv₀ fun p _ ↦ Circle.coe_ne_zero _

/-- The **normal rotation** of the tube `s ×ˢ ball 0 ε` by a field `g` of unit complex numbers,
continuous on the open set `s`: the open partial homeomorphism `(p, w) ↦ (p, g(p) w)` of the tube
onto itself, with inverse `(p, w) ↦ (p, g(p)⁻¹ w)`. It is the restriction to the tube of the
fibrewise-linear open partial homeomorphism `FiberwiseLinear.openPartialHomeomorph` of `s ×ˢ ℂ`
given by the rotations `rotation (g p)`, which preserves the tube because `|g(p)| = 1`.
Precomposing a tube chart with it changes the normal frame `ξ₀` of the chart to `g ξ₀`. -/
def normalRotation (g : E → Circle) (hs : IsOpen s) (hg : ContinuousOn (fun p ↦ (g p : ℂ)) s)
    (ε : ℝ) : OpenPartialHomeomorph (E × ℂ) (E × ℂ) :=
  OpenPartialHomeomorph.IsImage.restr
    (e := FiberwiseLinear.openPartialHomeomorph (fun p ↦ (rotation (g p)).toContinuousLinearEquiv)
      hs (continuousOn_rotation_comp hg)
      ((continuousOn_rotation_comp (continuousOn_coe_inv hg)).congr fun _ _ ↦ by
        simp only [Pi.inv_apply, ← rotation_symm,
          LinearIsometryEquiv.toContinuousLinearEquiv_symm]))
    (s := univ ×ˢ ball 0 ε) (t := univ ×ˢ ball 0 ε)
    -- The rotation preserves the tube because `|g(p)| = 1`.
    (fun q _ ↦ by simp [FiberwiseLinear.openPartialHomeomorph])
    ((hs.prod isOpen_univ).inter (isOpen_univ.prod isOpen_ball))

variable (hs : IsOpen s) (hg : ContinuousOn (fun p ↦ (g p : ℂ)) s) (ε : ℝ)

@[simp]
theorem normalRotation_apply (q : E × ℂ) : normalRotation g hs hg ε q = (q.1, g q.1 * q.2) := by
  simp [normalRotation, FiberwiseLinear.openPartialHomeomorph, rotation_apply]

@[simp]
theorem normalRotation_symm_apply (q : E × ℂ) :
    (normalRotation g hs hg ε).symm q = (q.1, ↑(g q.1)⁻¹ * q.2) := by
  simp only [normalRotation, FiberwiseLinear.openPartialHomeomorph,
    OpenPartialHomeomorph.IsImage.restr_symm_apply, OpenPartialHomeomorph.coe_mk_symm,
    PartialEquiv.coe_symm_mk, LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv]
  rw [rotation_symm, rotation_apply, Circle.coe_inv]

@[simp]
theorem normalRotation_source : (normalRotation g hs hg ε).source = s ×ˢ ball 0 ε := by
  simp [normalRotation, FiberwiseLinear.openPartialHomeomorph, prod_inter_prod]

@[simp]
theorem normalRotation_target : (normalRotation g hs hg ε).target = s ×ˢ ball 0 ε := by
  simp [normalRotation, FiberwiseLinear.openPartialHomeomorph, prod_inter_prod]

/-- The normal rotation maps the tube `s ×ˢ ball 0 ε` to itself. -/
theorem mapsTo_normalRotation :
    MapsTo (normalRotation g hs hg ε) (s ×ˢ ball 0 ε) (s ×ˢ ball 0 ε) := by
  simpa using (normalRotation g hs hg ε).mapsTo

variable {F : Type*} [TopologicalSpace F] {g' : E → Circle}
  (hg' : ContinuousOn (fun p ↦ (g' p : ℂ)) s) {e : OpenPartialHomeomorph (E × ℂ) F}

variable {ε} in
/-- Precomposing a chart on the tube `s ×ˢ ball 0 ε` with a normal rotation keeps its source. -/
theorem normalRotation_trans_source (he : e.source = s ×ˢ ball 0 ε) :
    ((normalRotation g hs hg ε).trans e).source = s ×ˢ ball 0 ε := by
  rw [OpenPartialHomeomorph.trans_source, normalRotation_source, he]
  exact inter_eq_left.2 (mapsTo_normalRotation hs hg ε).subset_preimage

/-- The normal rotation by `g` followed by the normal rotation by `g'` is the normal rotation by
`g' g`. -/
theorem normalRotation_trans_normalRotation :
    (normalRotation g hs hg ε).trans (normalRotation g' hs hg' ε) =
      normalRotation (g' * g) hs
        (by simp only [Pi.mul_apply, Circle.coe_mul]; exact hg'.mul hg) ε := by
  refine OpenPartialHomeomorph.ext _ _ (fun q ↦ by simp [mul_assoc])
    (fun q ↦ by simp [← mul_assoc]) ?_
  rw [normalRotation_trans_source hs hg (normalRotation_source hs hg' ε), normalRotation_source]

/-- The inverse of the normal rotation by `g` is the normal rotation by `g⁻¹`. -/
theorem normalRotation_symm :
    (normalRotation g hs hg ε).symm =
      normalRotation g⁻¹ hs (continuousOn_coe_inv hg) ε :=
  OpenPartialHomeomorph.ext _ _ (fun q ↦ by simp) (fun q ↦ by simp) (by simp)

theorem normalRotation_trans_apply (q : E × ℂ) :
    (normalRotation g hs hg ε).trans e q = e (q.1, g q.1 * q.2) := by
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, normalRotation_apply]

variable {ε}

/-- Precomposing a chart on the tube `s ×ˢ ball 0 ε` with a normal rotation keeps its target. -/
theorem normalRotation_trans_target (he : e.source = s ×ˢ ball 0 ε) :
    ((normalRotation g hs hg ε).trans e).target = e.target := by
  rw [OpenPartialHomeomorph.trans_target, normalRotation_target, ← he]
  exact inter_eq_left.2 fun x hx ↦ e.map_target hx

variable (ε) in
/-- **The change of unitary normal frame.** The charts `e_g` and `e_{g'}` obtained from one chart
`e` through the frames `g` and `g'` differ by the rotation of the normal coordinate by `g⁻¹ g'`:
`e_{g'} (p, w) = e_g (p, g(p)⁻¹ g'(p) w)`. -/
theorem normalRotation_trans_apply_eq (q : E × ℂ) :
    (normalRotation g' hs hg' ε).trans e q =
      (normalRotation g hs hg ε).trans e (q.1, ((g q.1)⁻¹ * g' q.1 : Circle) * q.2) := by
  simp [← mul_assoc]

end NormalRotation

/-! ### Differentiability of the normal rotation and of rotated charts -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Circle} {s : Set E}
  (hs : IsOpen s) (hg : ContinuousOn (fun p ↦ (g p : ℂ)) s) (ε : ℝ)

/-- The normal rotation is `C^n` on the tube when `g` is `C^n` on `s`. -/
theorem contDiffOn_normalRotation {n : WithTop ℕ∞} (hgn : ContDiffOn ℝ n (fun p ↦ (g p : ℂ)) s) :
    ContDiffOn ℝ n (normalRotation g hs hg ε) (s ×ˢ ball 0 ε) :=
  (contDiffOn_fst.prodMk ((hgn.comp contDiffOn_fst
    fun (q : E × ℂ) (hq : q ∈ s ×ˢ ball (0 : ℂ) ε) ↦ hq.1).mul contDiffOn_snd)).congr
    fun q _ ↦ normalRotation_apply hs hg ε q

/-- The inverse of the normal rotation is `C^n` on the tube when `g` is `C^n` on `s`. -/
theorem contDiffOn_normalRotation_symm {n : WithTop ℕ∞}
    (hgn : ContDiffOn ℝ n (fun p ↦ (g p : ℂ)) s) :
    ContDiffOn ℝ n (normalRotation g hs hg ε).symm (s ×ˢ ball 0 ε) := by
  have hinv : ContDiffOn ℝ n (fun q : E × ℂ ↦ ((g q.1 : ℂ))⁻¹) (s ×ˢ ball 0 ε) :=
    (hgn.comp contDiffOn_fst fun (q : E × ℂ) (hq : q ∈ s ×ˢ ball (0 : ℂ) ε) ↦ hq.1).inv
      fun _ _ ↦ Circle.coe_ne_zero _
  exact (contDiffOn_fst.prodMk (hinv.mul contDiffOn_snd)).congr fun q _ ↦ by simp

variable {F : Type*} [NormedAddCommGroup F] {ε} {e : OpenPartialHomeomorph (E × ℂ) F}

section Real

variable [NormedSpace ℝ F]

/-- If a chart on the tube `s ×ˢ ball 0 ε` is `C^n` and `g` is `C^n` on `s`, the chart precomposed
with the normal rotation by `g` is `C^n`. -/
theorem contDiffOn_normalRotation_trans {n : WithTop ℕ∞} (he : e.source = s ×ˢ ball 0 ε)
    (hen : ContDiffOn ℝ n e e.source) (hgn : ContDiffOn ℝ n (fun p ↦ (g p : ℂ)) s) :
    ContDiffOn ℝ n ((normalRotation g hs hg ε).trans e)
      ((normalRotation g hs hg ε).trans e).source := by
  rw [normalRotation_trans_source hs hg he, OpenPartialHomeomorph.coe_trans]
  have hmaps : MapsTo (normalRotation g hs hg ε) (s ×ˢ ball 0 ε) e.source := by
    rw [he]
    exact mapsTo_normalRotation hs hg ε
  exact hen.comp (contDiffOn_normalRotation hs hg ε hgn) hmaps

/-- If the inverse of a chart on the tube `s ×ˢ ball 0 ε` is `C^n` and `g` is `C^n` on `s`, the
inverse of the chart precomposed with the normal rotation by `g` is `C^n`. -/
theorem contDiffOn_normalRotation_trans_symm {n : WithTop ℕ∞} (he : e.source = s ×ˢ ball 0 ε)
    (hes : ContDiffOn ℝ n e.symm e.target) (hgn : ContDiffOn ℝ n (fun p ↦ (g p : ℂ)) s) :
    ContDiffOn ℝ n ((normalRotation g hs hg ε).trans e).symm
      ((normalRotation g hs hg ε).trans e).target := by
  rw [normalRotation_trans_target hs hg he, OpenPartialHomeomorph.coe_trans_symm]
  have hmaps : MapsTo e.symm e.target (s ×ˢ ball 0 ε) := by
    rw [← he]
    exact e.symm.mapsTo
  exact (contDiffOn_normalRotation_symm hs hg ε hgn).comp hes hmaps

end Real

variable [NormedSpace ℂ F]

/-- **The normal frame of the rotated chart.** If a chart `e` has the derivative
`(v, ζ) ↦ ι v + ζ ξ₀` at `(p, 0)` and `g` is differentiable at `p`, then the chart precomposed
with the normal rotation by `g` has the derivative `(v, ζ) ↦ ι v + ζ g(p) ξ₀` at `(p, 0)`: its
normal frame along the zero section is `g ξ₀`. -/
theorem hasFDerivAt_normalRotation_trans_mk_zero {ι : E →L[ℝ] F} {ξ₀ : F} {p : E}
    (he : HasFDerivAt e (ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ₀)) (p, 0))
    (hgp : DifferentiableAt ℝ (fun p ↦ (g p : ℂ)) p) :
    HasFDerivAt ((normalRotation g hs hg ε).trans e)
      (ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight (g p • ξ₀))) (p, 0) := by
  -- The rotation `q ↦ (q.1, g(q.1) q.2)` has the derivative `(v, ζ) ↦ (v, g(p) ζ)` at `(p, 0)`.
  have hR : HasFDerivAt (fun q : E × ℂ ↦ (q.1, (g q.1 : ℂ) * q.2))
      ((ContinuousLinearMap.fst ℝ E ℂ).prod ((g p : ℂ) • ContinuousLinearMap.snd ℝ E ℂ)) (p, 0) :=
    (hasFDerivAt_fst.prodMk ((hgp.hasFDerivAt.comp (p, (0 : ℂ)) hasFDerivAt_fst).mul
      hasFDerivAt_snd)).congr_fderiv (by ext <;> simp)
  have he' : HasFDerivAt e (ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ₀))
      (p, (g p : ℂ) * 0) := by
    simpa using he
  rw [OpenPartialHomeomorph.coe_trans]
  refine ((he'.comp (p, (0 : ℂ)) hR).congr_of_eventuallyEq
    (.of_forall fun q ↦ congrArg e (normalRotation_apply hs hg ε q))).congr_fderiv
    (ContinuousLinearMap.ext fun q ↦ ?_)
  simp [Circle.smul_def, smul_smul, mul_comm]

end Smooth

/-! ### Rotated normal discs are pseudoholomorphic -/

section CauchyRiemann

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Rescaling the parameter of a pseudoholomorphic map.** If `u : ℂ → F` solves the
Cauchy–Riemann equation `∂ₛu + A ∂ₜu = 0` at `c w`, for an endomorphism `A` with `A² = -1`, then
`z ↦ u (c z)` solves the same equation at `w`. -/
theorem cauchyRiemann_comp_mul_left {u : ℂ → F} {A : F →L[ℝ] F} {c w : ℂ}
    (hA : ∀ v, A (A v) = -v) (hCR : fderiv ℝ u (c * w) 1 + A (fderiv ℝ u (c * w) I) = 0) :
    fderiv ℝ (fun z ↦ u (c * z)) w 1 + A (fderiv ℝ (fun z ↦ u (c * z)) w I) = 0 := by
  -- The derivative of `u` at `c w` commutes with `i` and `A`.
  have hD := ((fderiv ℝ u (c * w) : ℂ →ₗ[ℝ] F).forall_apply_I_mul_eq_iff hA).2 hCR c
  simp only [ContinuousLinearMap.coe_coe] at hD
  -- The derivative of `z ↦ u (c z)` at `w` is `ζ ↦ Du(c w) (c ζ)`.
  have h := fderiv_comp_smul_apply (𝕜 := ℝ) u c w
  simp only [smul_eq_mul] at h
  rw [h, h, mul_one, mul_comm c I, hD, hA, add_neg_cancel]

variable {E : Type*} [TopologicalSpace E] {g : E → Circle} {s : Set E} (hs : IsOpen s)
  (hg : ContinuousOn (fun p ↦ (g p : ℂ)) s) {ε : ℝ} {e : OpenPartialHomeomorph (E × ℂ) F}

/-- **Rotated normal discs are pseudoholomorphic.** If the vertical slice of `e` through
`(q.1, g(q.1) q.2)` solves the Cauchy–Riemann equation `∂ₛu + J(u) ∂ₜu = 0` there, with `J² = -1`
at its image, then the vertical slice `w ↦ e (q.1, g(q.1) w)` of the rotated chart solves it at
`q.2`. -/
theorem cauchyRiemann_normalRotation_trans {J : F → F →L[ℝ] F} {q : E × ℂ}
    (hsq : ∀ v, J (e (q.1, g q.1 * q.2)) (J (e (q.1, g q.1 * q.2)) v) = -v)
    (hCR : fderiv ℝ (fun w ↦ e (q.1, w)) (g q.1 * q.2) 1 +
      J (e (q.1, g q.1 * q.2)) (fderiv ℝ (fun w ↦ e (q.1, w)) (g q.1 * q.2) I) = 0) :
    fderiv ℝ (fun w ↦ (normalRotation g hs hg ε).trans e (q.1, w)) q.2 1 +
      J ((normalRotation g hs hg ε).trans e q)
        (fderiv ℝ (fun w ↦ (normalRotation g hs hg ε).trans e (q.1, w)) q.2 I) = 0 := by
  simp only [normalRotation_trans_apply]
  exact cauchyRiemann_comp_mul_left hsq hCR

end CauchyRiemann

/-! ### The tube chart in every unitary normal frame -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The chart of a tube foliated by `J`-holomorphic normal discs, in every unitary normal
frame.** Under the hypotheses of
`TauCeti.exists_pos_exists_openPartialHomeomorph_pullbackEnd_apply_zero_mk_eq` there are
`δ, ε > 0` and a chart `e` of the tube `‖p - p₀‖ < δ`, `|w| < ε` with the normal frame `ξ₀` such
that, for every field `g` of unit complex numbers that is `C¹` on the ball `‖p - p₀‖ < δ`, the
chart `e_g (p, w) = e (p, g(p) w)` of the same tube

* is `C¹` with `C¹` inverse;
* has `e_g (p, 0) = ι p` and the derivative `(v, ζ) ↦ ι v + ζ g(p) ξ₀` at `(p, 0)`, so its normal
  frame along the zero section is `g ξ₀`;
* is foliated by the `J`-holomorphic discs `w ↦ e_g (p, w)`, with `J(e_g q)² = -1` on the tube;
* reads `J` as multiplication by `i` on the vertical vectors:
  `e_g.pullbackEnd J q (0, ζ) = (0, i ζ)`.

Two such charts differ by a rotation of the normal coordinate
(`TauCeti.normalRotation_trans_apply_eq`). -/
theorem exists_pos_exists_openPartialHomeomorph_forall_normalRotation_trans
    [FiniteDimensional ℝ E] {J : F → F →L[ℝ] F} {ι : E →L[ℝ] F} {p₀ : E}
    (hJ : ContDiffAt ℝ 3 J (ι p₀)) (hJι : ∀ᶠ p in 𝓝 p₀, ∀ v, J (ι p) v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 (ι p₀), ∀ v, J x (J x v) = -v) {ξ₀ : F} (hξ₀ : ‖ξ₀‖ < 1) {K : ℝ≥0}
    (hK : AntilipschitzWith K (ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ₀)))
    (hEF : Module.finrank ℝ (E × ℂ) = Module.finrank ℝ F) :
    ∃ δ > 0, ∃ ε > 0, ∃ e : OpenPartialHomeomorph (E × ℂ) F,
      e.source = ball p₀ δ ×ˢ ball 0 ε ∧
      ∀ (g : E → Circle) (hg : ContDiffOn ℝ 1 (fun p ↦ (g p : ℂ)) (ball p₀ δ)),
        let e' := (normalRotation g isOpen_ball hg.continuousOn ε).trans e
        e'.source = ball p₀ δ ×ˢ ball 0 ε ∧ ContDiffOn ℝ 1 e' e'.source ∧
        ContDiffOn ℝ 1 e'.symm e'.target ∧
        (∀ p ∈ ball p₀ δ, e' (p, 0) = ι p ∧
          HasFDerivAt e' (ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight (g p • ξ₀))) (p, 0)) ∧
        (∀ q ∈ e'.source, (∀ v, J (e' q) (J (e' q) v) = -v) ∧
          fderiv ℝ (fun w ↦ e' (q.1, w)) q.2 1 + J (e' q) (fderiv ℝ (fun w ↦ e' (q.1, w)) q.2 I) =
            0) ∧
        ∀ q ∈ e'.source, ∀ ζ : ℂ, e'.pullbackEnd J q (0, ζ) = (0, I * ζ) := by
  obtain ⟨δ, hδ, ε, hε, e, hes, hC1, hC1s, hzero, hdisc, -⟩ :=
    exists_pos_exists_openPartialHomeomorph_pullbackEnd_apply_zero_mk_eq hJ hJι hJJ hξ₀ hK hEF
  refine ⟨δ, hδ, ε, hε, e, hes, fun g hg ↦ ?_⟩
  set R := normalRotation g isOpen_ball hg.continuousOn ε
  have hsrc : (R.trans e).source = ball p₀ δ ×ˢ ball 0 ε :=
    normalRotation_trans_source isOpen_ball hg.continuousOn hes
  have hC1' : ContDiffOn ℝ 1 (R.trans e) (R.trans e).source :=
    contDiffOn_normalRotation_trans isOpen_ball hg.continuousOn hes hC1 hg
  have hC1s' : ContDiffOn ℝ 1 (R.trans e).symm (R.trans e).target :=
    contDiffOn_normalRotation_trans_symm isOpen_ball hg.continuousOn hes hC1s hg
  -- The rotation sends the tube into the source of `e`.
  have hRq (q : E × ℂ) (hq : q ∈ ball p₀ δ ×ˢ ball (0 : ℂ) ε) :
      (q.1, (g q.1 : ℂ) * q.2) ∈ e.source := by
    rw [hes, ← normalRotation_apply isOpen_ball hg.continuousOn ε q]
    exact mapsTo_normalRotation isOpen_ball hg.continuousOn ε hq
  have hCR (q : E × ℂ) (hq : q ∈ ball p₀ δ ×ˢ ball (0 : ℂ) ε) :
      (∀ v, J (R.trans e q) (J (R.trans e q) v) = -v) ∧
        fderiv ℝ (fun w ↦ R.trans e (q.1, w)) q.2 1 +
          J (R.trans e q) (fderiv ℝ (fun w ↦ R.trans e (q.1, w)) q.2 I) = 0 := by
    obtain ⟨hsq, hd⟩ := hdisc _ (hRq q hq)
    exact ⟨hsq, cauchyRiemann_normalRotation_trans isOpen_ball hg.continuousOn hsq hd⟩
  refine ⟨hsrc, hC1', hC1s', fun p hp ↦ ?_, fun q hq ↦ hCR q (hsrc ▸ hq), fun q hq ζ ↦ ?_⟩
  · obtain ⟨hι, -, he⟩ := hzero p hp
    refine ⟨by simpa [R] using hι, hasFDerivAt_normalRotation_trans_mk_zero isOpen_ball
      hg.continuousOn he ?_⟩
    exact (hg.differentiableOn one_ne_zero p hp).differentiableAt (isOpen_ball.mem_nhds hp)
  · -- The vertical slices of the rotated chart are `J`-holomorphic.
    have hopen := (R.trans e).open_source
    refine (R.trans e).pullbackEnd_apply_zero_mk_of_cauchyRiemann hq
      ((hC1'.differentiableOn one_ne_zero q hq).differentiableAt (hopen.mem_nhds hq))
      ?_ (hCR q (hsrc ▸ hq)).1 (hCR q (hsrc ▸ hq)).2 ζ
    have hmt := (R.trans e).map_source hq
    exact (hC1s'.differentiableOn one_ne_zero _ hmt).differentiableAt
      ((R.trans e).open_target.mem_nhds hmt)

end TauCeti
