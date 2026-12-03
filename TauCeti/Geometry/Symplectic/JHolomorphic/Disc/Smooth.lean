/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Existence
import all TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Existence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ImplicitFunction.FixedPoint
import TauCeti.Analysis.Holder.Bilinear
import TauCeti.Analysis.Holder.Postcomposition

/-!
# Smooth dependence of pseudoholomorphic discs on the coefficient and the first jet

The Beltrami discs `u_{Q, ξ}` of `TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Existence`
(`TauCeti.beltramiDisc`) solve `\bar∂u = Q(u) ∂u` near `0` with `u(0) = 0` and `∂ₛu(0) = ξ`, for
coefficients `Q : F → (F →L[ℝ] F)` that are small in `C¹` on the ball of radius `4`, and depend
Lipschitz continuously on `Q` and `ξ`. This file shows that they depend smoothly on both. For a
family of coefficients `Q p` depending on a parameter `p` in a Banach space, with
`(p, x) ↦ Q p x` Lipschitz and of class `C^(n+2)` with bounded derivatives of orders
`2, …, n + 2`, the discs and their derivatives on the closed unit disc, as `1/2`-Hölder fields,
are `C^n` in `(p, ξ)` wherever `‖ξ‖ < 1` and the coefficients are small
(`TauCeti.exists_pos_forall_contDiffAt_beltramiDisc`). For the Beltrami coefficients of an almost
complex structure read in coordinates centred at the points of a pseudoholomorphic curve, this is
the smooth dependence of the normal discs on the base point and the first jet that the disc
foliations of the large-parameter analysis of the Seiberg–Witten equations need.

The disc is `u(w) = w ξ + T h(w) - T h(0) - w ∂ₛ(T h)(0)`, with `T` the Cauchy transform, and its
source `h` is the unique fixed point, in a ball of `1/2`-Hölder sources supported in the unit
disc, of the map `h ↦ χ · Q(u) ∂u`, which contracts with constant `1/2`. The proof writes this map
as a composite of maps of Banach spaces:

* on the unit disc, `u` and `Du` are bounded linear functions of `(ξ, h)` with values in the
  `1/2`-Hölder fields, since the Cauchy transform gains a derivative;
* the coefficient field `z ↦ Q p (u z)` is the postcomposition of the field `z ↦ (p, u z)` by
  `(p, x) ↦ Q p x`, which is `C^n` on bounded Hölder functions
  (`TauCeti.HolderSpace.contDiff_compLeft`);
* the product with `∂u` and the cutoff `χ` are bounded bilinear and linear.

So the fixed-point map is `C^n` jointly in the parameter, the first jet and the source. The source
lies strictly inside the ball of contraction, so near it the map contracts with constant `1/2`, and
the fixed point is a `C^n` function of the parameter and the first jet by the implicit function
theorem (`ContDiffAt.contDiffAt_of_isFixedPt_of_norm_sub_le`). The disc and its derivative are
bounded linear images of the first jet and the source.

## Main results

* `TauCeti.exists_pos_forall_contDiffAt_beltramiDisc`: for a `C^(n+2)` family of small
  coefficients `Q p`, the Beltrami discs `u_{Q p, ξ}` and their derivatives on the unit disc are
  `C^n` in `(p, ξ)` as `1/2`-Hölder fields, for `‖ξ‖ < 1`.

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

universe u

variable {F P : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- On the unit disc the disc of a source is bounded by `‖ξ‖ + 2 ‖D‖ ‖f‖`. -/
private theorem norm_discMap_le_add (ξ : F) (f : Source F) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : ‖discMap ξ ⇑f.val z‖ ≤ ‖ξ‖ + 2 * ‖derivOp F‖ * ‖f‖ := by
  have h := norm_discMap_sub_le ξ f hz centre.property
  rw [coe_centre, discMap_zero, sub_zero, sub_zero] at h
  rw [mem_closedBall, dist_zero_right] at hz
  exact h.trans (mul_le_of_le_one_right (by positivity) hz)

/-- The disc of a source, restricted to the unit disc, as a `1/2`-Hölder field. -/
private def discHolder (ξ : F) (f : Source F) :
    HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) F :=
  have hH := holderWith_of_norm_le (φ := fun z : closedBall (0 : ℂ) 1 ↦ discMap ξ ⇑f.val z)
    (fun z ↦ norm_discMap_le_add ξ f z.property)
    (fun z w ↦ norm_discMap_sub_le ξ f z.property w.property)
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup _ (hH.continuous (inv_pos.2 two_pos)) _
      (fun z ↦ norm_discMap_le_add ξ f z.property))
    (by rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]; exact ⟨_, hH⟩)

private theorem discHolder_apply (ξ : F) (f : Source F) (z : closedBall (0 : ℂ) 1) :
    discHolder ξ f z = discMap ξ ⇑f.val z := by
  rw [discHolder, HolderSpace.ofBoundedContinuousFunction_apply,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]

omit [FiniteDimensional ℂ F] in
/-- A source has compact support. -/
private theorem hasCompactSupport_source (f : Source F) : HasCompactSupport ⇑f.val :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz ↦
    mem_supportedHolderSubmodule_iff.mp f.property z hz

/-- The disc is additive in the first jet and the source. -/
private theorem discMap_add (ξ ξ' : F) (f g : Source F) (w : ℂ) :
    discMap (ξ + ξ') ⇑(f + g).val w = discMap ξ ⇑f.val w + discMap ξ' ⇑g.val w := by
  have hT : cauchyTransform ⇑(f + g).val = cauchyTransform ⇑f.val + cauchyTransform ⇑g.val :=
    cauchyTransform_add f.val.continuous (hasCompactSupport_source f) g.val.continuous
      (hasCompactSupport_source g)
  simp only [discMap, hT, Pi.add_apply, fderiv_add (differentiableAt_cauchyTransform f 0)
    (differentiableAt_cauchyTransform g 0), add_apply, smul_add]
  abel

/-- The disc is homogeneous in the first jet and the source. -/
private theorem discMap_smul (c : ℝ) (ξ : F) (f : Source F) (w : ℂ) :
    discMap (c • ξ) ⇑(c • f).val w = c • discMap ξ ⇑f.val w := by
  have hT : cauchyTransform ⇑(c • f).val = c • cauchyTransform ⇑f.val :=
    cauchyTransform_smul c _
  simp only [discMap, hT, Pi.smul_apply, fderiv_const_smul
    (differentiableAt_cauchyTransform f 0), smul_apply, smul_add, smul_sub,
    smul_comm c w]

variable (F) in
/-- The disc of a source on the unit disc, as a bounded linear map of the first jet and the
source into `1/2`-Hölder fields. -/
private def discHolderL : F × Source F →L[ℝ] HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) F :=
  LinearMap.mkContinuous
    { toFun q := discHolder q.1 q.2
      map_add' q q' := HolderSpace.ext fun z ↦ by
        simp only [Prod.fst_add, Prod.snd_add, HolderSpace.add_apply, discHolder_apply,
          discMap_add]
      map_smul' c q := HolderSpace.ext fun z ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, HolderSpace.smul_apply, discHolder_apply,
          discMap_smul, RingHom.id_apply] }
    (4 * (1 + 2 * ‖derivOp F‖)) fun q ↦ by
      have hD := (derivOp F).opNorm_nonneg
      have h := norm_le_of_lipschitz (discHolder q.1 q.2)
        (L := ‖q.1‖ + 2 * ‖derivOp F‖ * ‖q.2‖) (M := ‖q.1‖ + 2 * ‖derivOp F‖ * ‖q.2‖)
        (by positivity) (by positivity)
        (fun z ↦ (discHolder_apply q.1 q.2 z).symm ▸ norm_discMap_le_add q.1 q.2 z.property)
        (fun z w ↦ by
          rw [discHolder_apply, discHolder_apply]
          exact norm_discMap_sub_le q.1 q.2 z.property w.property)
      have h1 := mul_le_mul_of_nonneg_left (norm_snd_le q) hD
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      nlinarith [norm_fst_le q, norm_snd_le q]

private theorem discHolderL_apply (q : F × Source F) (z : closedBall (0 : ℂ) 1) :
    discHolderL F q z = discMap q.1 ⇑q.2.val z := by
  rw [discHolderL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    discHolder_apply]

variable (F) in
/-- The derivative `z ↦ Du(z)` of the disc of a source on the unit disc, as a bounded linear map
of the first jet and the source into `1/2`-Hölder fields. -/
private def derivHolderL :
    F × Source F →L[ℝ] HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) (ℂ →L[ℝ] F) :=
  HolderSpace.constL ∘L (ContinuousLinearMap.lsmul ℝ ℂ).flip ∘L
      ContinuousLinearMap.fst ℝ F (Source F) +
    derivOp F ∘L ContinuousLinearMap.snd ℝ F (Source F) -
    HolderSpace.constL ∘L (ContinuousLinearMap.lsmul ℝ ℂ).flip ∘L
      ContinuousLinearMap.apply ℝ F (1 : ℂ) ∘L HolderSpace.evalCLM centre ∘L derivOp F ∘L
        ContinuousLinearMap.snd ℝ F (Source F)

private theorem derivHolderL_apply (q : F × Source F) (z : closedBall (0 : ℂ) 1) :
    derivHolderL F q z = fderiv ℝ (discMap q.1 ⇑q.2.val) z := by
  rw [fderiv_discMap q.1 q.2 z.property]
  ext
  simp [derivHolderL, HolderSpace.constL_apply, HolderSpace.const_apply,
    HolderSpace.evalCLM_apply]

private theorem wField_eq (ℓ : (ℂ →L[ℝ] F) →L[ℝ] F) (ξ : F) (f : Source F) :
    wField ℓ ξ f = HolderSpace.compLeftL ℓ (derivHolderL F (ξ, f)) :=
  HolderSpace.ext fun z ↦ by rw [wField_apply, HolderSpace.compLeftL_apply, derivHolderL_apply]

variable (F P) in
/-- The field `z ↦ (p, g z)` of a parameter `p` and a field `g`. -/
private def pairL : P × HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) F →L[ℝ]
    HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) (P × F) :=
  HolderSpace.constL ∘L ContinuousLinearMap.inl ℝ P F ∘L ContinuousLinearMap.fst ℝ P _ +
    HolderSpace.compLeftL (ContinuousLinearMap.inr ℝ P F) ∘L ContinuousLinearMap.snd ℝ P _

omit [FiniteDimensional ℂ F] in
private theorem pairL_apply (q : P × HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) F)
    (z : closedBall (0 : ℂ) 1) : pairL F P q z = (q.1, q.2 z) := by
  simp [pairL, HolderSpace.constL_apply, HolderSpace.const_apply, HolderSpace.compLeftL_apply]

variable {K : ℝ≥0} {Q : P → F → F →L[ℝ] F}

/-- For a Lipschitz family of coefficients, the coefficient field of `Q p` along the disc is the
postcomposition of the field `(p, u)` by `(p, x) ↦ Q p x`. -/
private theorem kField_eq_compLeft (hQ : LipschitzWith K (uncurry Q)) (p : P) (ξ : F)
    (f : Source F) :
    kField (Q p) ξ f =
      HolderSpace.compLeft (uncurry Q) hQ (pairL F P (p, discHolderL F (ξ, f))) := by
  set g := HolderSpace.compLeft (uncurry Q) hQ (pairL F P (p, discHolderL F (ξ, f)))
  have hg : kFun (Q p) ξ f = ⇑g := funext fun z ↦ by
    simp [g, kFun, pairL_apply, discHolderL_apply]
  have hH : HolderWith ‖g‖₊ (2⁻¹ : ℝ≥0) (kFun (Q p) ξ f) := hg ▸ g.holderWith_nnnorm
  exact HolderSpace.ext fun z ↦ by
    rw [kField_apply hH (fun z ↦ hg ▸ g.norm_apply_le z), hg]

variable (F P) in
/-- The fixed-point map `((p, ξ), f) ↦ χ · Q p (u) ℓ(Du)` of a Lipschitz family of coefficients
`Q p`, as a function of the parameter, the first jet and the source. -/
private def familyMap (ℓ : (ℂ →L[ℝ] F) →L[ℝ] F) (Q : P → F → F →L[ℝ] F)
    (hQ : LipschitzWith K (uncurry Q)) (q : (P × F) × Source F) : Source F :=
  (smulPair F).compHolder₂ExtendByZero cutoffHolder
    ((ContinuousLinearMap.id ℝ (F →L[ℝ] F)).compHolder₂
      (HolderSpace.compLeft (uncurry Q) hQ (pairL F P (q.1.1, discHolderL F (q.1.2, q.2))))
      (HolderSpace.compLeftL ℓ (derivHolderL F (q.1.2, q.2))))

private theorem familyMap_eq (ℓ : (ℂ →L[ℝ] F) →L[ℝ] F) (hQ : LipschitzWith K (uncurry Q))
    (q : (P × F) × Source F) : familyMap F P ℓ Q hQ q = fixedPointMap ℓ (Q q.1.1) q.1.2 q.2 := by
  rw [familyMap, fixedPointMap, gField, kField_eq_compLeft hQ, wField_eq]

/-- For a family `(p, x) ↦ Q p x` of class `C^(n+2)` with bounded derivatives of orders
`2, …, n + 2`, the fixed-point map is `C^n` in the parameter, the first jet and the source. -/
private theorem contDiff_familyMap (ℓ : (ℂ →L[ℝ] F) →L[ℝ] F) {n : ℕ}
    (hQ : LipschitzWith K (uncurry Q)) (hQn : ContDiff ℝ (n + 2 : ℕ) (uncurry Q))
    (hbdd : ∀ i, 2 ≤ i → i ≤ n + 2 → ∃ C, ∀ y, ‖iteratedFDeriv ℝ i (uncurry Q) y‖ ≤ C) :
    ContDiff ℝ n (familyMap F P ℓ Q hQ) := by
  have hjet : ContDiff ℝ n fun q : (P × F) × Source F ↦ (q.1.2, q.2) :=
    contDiff_fst.snd.prodMk contDiff_snd
  have hk : ContDiff ℝ n fun q : (P × F) × Source F ↦
      HolderSpace.compLeft (uncurry Q) hQ (pairL F P (q.1.1, discHolderL F (q.1.2, q.2))) :=
    (HolderSpace.contDiff_compLeft hQ hQn hbdd).comp ((pairL F P).contDiff.comp
      (contDiff_fst.fst.prodMk ((discHolderL F).contDiff.comp hjet)))
  have hw : ContDiff ℝ n fun q : (P × F) × Source F ↦
      HolderSpace.compLeftL ℓ (derivHolderL F (q.1.2, q.2)) :=
    (HolderSpace.compLeftL ℓ).contDiff.comp ((derivHolderL F).contDiff.comp hjet)
  exact ((smulPair F).compHolder₂ExtendByZero cutoffHolder).contDiff.comp
    (((ContinuousLinearMap.id ℝ (F →L[ℝ] F)).compHolder₂.contDiff.comp hk).clm_apply hw)

variable {ℓ : (ℂ →L[ℝ] F) →L[ℝ] F} {Q₀ : F → F →L[ℝ] F} {ξ : F}

/-- The source of the disc lies in the open ball of radius `radius F`. -/
private theorem norm_discSource_lt (hℓ : ‖ℓ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1) (hQ₀ : SmallCoeff F Q₀) :
    ‖discSource ℓ Q₀ ξ‖ < radius F := by
  obtain ⟨hmem, hfix⟩ := discSource_spec hℓ hξ hQ₀
  simpa only [hfix] using norm_fixedPointMap_lt hℓ hξ hQ₀ hmem

/-- **The source of the disc is `C^n` in the parameter and the first jet.** For a Lipschitz
family `(p, x) ↦ Q p x` of class `C^(n+2)` with bounded derivatives of orders `2, …, n + 2`,
`n ≠ 0`, whose members `Q p` are small for `p` near `p₀`, the source of the disc with coefficient
`Q p` and first jet `ξ` is `C^n` in `(p, ξ)` at `(p₀, ξ₀)` when `‖ξ₀‖ < 1`. It is the fixed point
of the `C^n` fixed-point map, which contracts near it. -/
private theorem contDiffAt_discSource [CompleteSpace P] (hℓ : ‖ℓ‖ ≤ 1) {n : ℕ} (hn : n ≠ 0)
    (hQ : LipschitzWith K (uncurry Q)) (hQn : ContDiff ℝ (n + 2 : ℕ) (uncurry Q))
    (hbdd : ∀ i, 2 ≤ i → i ≤ n + 2 → ∃ C, ∀ y, ‖iteratedFDeriv ℝ i (uncurry Q) y‖ ≤ C)
    {p₀ : P} {ξ₀ : F} (hξ₀ : ‖ξ₀‖ < 1) (hsmall : ∀ᶠ p in 𝓝 p₀, SmallCoeff F (Q p)) :
    ContDiffAt ℝ n (fun q : P × F ↦ discSource ℓ (Q q.1) q.2) (p₀, ξ₀) := by
  have := FiniteDimensional.completeSpace ℂ F
  have hQ₀ := hsmall.self_of_nhds
  obtain ⟨hmem, hfix⟩ := discSource_spec hℓ hξ₀.le hQ₀
  set h₀ := discSource ℓ (Q p₀) ξ₀
  -- The source lies inside the ball on which the fixed-point map contracts.
  have hball : closedBall (0 : Source F) (radius F) ∈ 𝓝 h₀ :=
    mem_of_superset
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (norm_discSource_lt hℓ hξ₀.le hQ₀)))
      ball_subset_closedBall
  have hpt : Tendsto (fun q : (P × F) × Source F ↦ q.1.1) (𝓝 ((p₀, ξ₀), h₀)) (𝓝 p₀) :=
    (continuous_fst.comp continuous_fst).tendsto _
  have hjet : ∀ᶠ q : (P × F) × Source F in 𝓝 ((p₀, ξ₀), h₀), ‖q.1.2‖ < 1 :=
    ((continuous_norm.comp (continuous_snd.comp continuous_fst)).tendsto
      ((p₀, ξ₀), h₀)).eventually (gt_mem_nhds hξ₀)
  have hsrc : ∀ᶠ q : (P × F) × Source F in 𝓝 ((p₀, ξ₀), h₀),
      q.2 ∈ closedBall (0 : Source F) (radius F) :=
    continuous_snd.continuousAt.preimage_mem_nhds hball
  refine (contDiff_familyMap ℓ hQ hQn hbdd).contDiffAt.contDiffAt_of_isFixedPt_of_norm_sub_le
    (by exact_mod_cast hn) ((familyMap_eq ℓ hQ ((p₀, ξ₀), h₀)).trans hfix) two_inv_lt_one ?_ ?_
  · filter_upwards [hball] with f hf
    rw [familyMap_eq, familyMap_eq]
    exact norm_fixedPointMap_sub_le_half hℓ hξ₀.le hQ₀ hf hmem
  · filter_upwards [hpt.eventually hsmall, hjet, hsrc] with q hQq hq hf hfix
    exact discSource_eq hℓ hq.le hQq hf ((familyMap_eq ℓ hQ (q.1, q.2)).symm.trans hfix)

/-- **The Beltrami discs depend smoothly on the coefficient and the first jet.** There is
`η > 0`, depending only on `F`, with the following property. Let `Q p : F → (F →L[ℝ] F)` be a
family of coefficients depending on a parameter `p` in a Banach space, such that
`(p, x) ↦ Q p x` is Lipschitz and of class `C^(n+2)`, `n ≠ 0`, with bounded derivatives of orders
`2, …, n + 2`. Let `‖ξ₀‖ < 1`, and suppose that for `p` near `p₀` the coefficient `Q p` vanishes
at `0` and, on the closed ball of radius `4`, has derivative bounded by `η` and `η`-Lipschitz.
Then on the closed unit disc the Beltrami discs `u_{Q p, ξ}` (`TauCeti.beltramiDisc`) and their
derivatives `Du_{Q p, ξ}` are, as `1/2`-Hölder fields, a `C^n` function of `(p, ξ)` at
`(p₀, ξ₀)`.

For the Beltrami coefficients of an almost complex structure read in coordinates centred at the
points `p` of a pseudoholomorphic curve, cut off away from a compact set of base points, this is
the smooth dependence of the normal discs on the base point and the first jet. -/
theorem exists_pos_forall_contDiffAt_beltramiDisc :
    ∃ η > 0, ∀ {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      (Q : P → F → F →L[ℝ] F) {K : ℝ≥0} {n : ℕ}, n ≠ 0 → LipschitzWith K (uncurry Q) →
      ContDiff ℝ (n + 2 : ℕ) (uncurry Q) →
      (∀ i, 2 ≤ i → i ≤ n + 2 → ∃ C, ∀ y, ‖iteratedFDeriv ℝ i (uncurry Q) y‖ ≤ C) →
      ∀ (p₀ : P) (ξ₀ : F), ‖ξ₀‖ < 1 →
      (∀ᶠ p in 𝓝 p₀, Q p 0 = 0 ∧ (∀ x ∈ closedBall (0 : F) 4, ‖fderiv ℝ (Q p) x‖ ≤ η) ∧
        ∀ x ∈ closedBall (0 : F) 4, ∀ y ∈ closedBall (0 : F) 4,
          ‖fderiv ℝ (Q p) x - fderiv ℝ (Q p) y‖ ≤ η * ‖x - y‖) →
      ∃ U : P × F → HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) F ×
          HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) (ℂ →L[ℝ] F),
        ContDiffAt ℝ n U (p₀, ξ₀) ∧ ∀ (q : P × F) (z : closedBall (0 : ℂ) 1),
          (U q).1 z = beltramiDisc (Q q.1) q.2 z ∧
            (U q).2 z = fderiv ℝ (beltramiDisc (Q q.1) q.2) z := by
  refine ⟨smallness F, smallness_pos, fun Q K n hn hQ hQn hbdd p₀ ξ₀ hξ₀ hsmall ↦ ?_⟩
  -- Each `Q p` is differentiable, as a slice of the `C^(n+2)` family.
  have hd : ∀ p x, DifferentiableAt ℝ (Q p) x := fun p ↦
    ((hQn.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) : Differentiable ℝ
      fun x ↦ uncurry Q (p, x))
  have hS := contDiffAt_discSource norm_wirtingerAtOne_le hn hQ hQn hbdd hξ₀
    (hsmall.mono fun p hp ↦ ⟨hp.1, fun x _ ↦ hd p x, hp.2.1, hp.2.2⟩)
  refine ⟨fun q ↦ (discHolderL F (q.2, discSource (wirtingerAtOne F) (Q q.1) q.2),
    derivHolderL F (q.2, discSource (wirtingerAtOne F) (Q q.1) q.2)),
    (((discHolderL F).contDiff.contDiffAt.comp _ (contDiffAt_snd.prodMk hS)).prodMk
      ((derivHolderL F).contDiff.contDiffAt.comp _ (contDiffAt_snd.prodMk hS))),
    fun q z ↦ ⟨?_, ?_⟩⟩
  · rw [discHolderL_apply, beltramiDisc]
  · rw [derivHolderL_apply, beltramiDisc]

end TauCeti
