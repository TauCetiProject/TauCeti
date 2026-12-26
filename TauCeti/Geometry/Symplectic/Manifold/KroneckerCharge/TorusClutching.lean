/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.EulerClass
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Nonvanishing.Torus
public import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.FirstChernClass
public import TauCeti.Topology.VectorBundle.Complex.LineFrame
import TauCeti.Analysis.Complex.SignedPow
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Topology.FiberBundle.SquareQuotient
import TauCeti.Topology.UnitInterval.Basic

/-!
# The first Chern class as the torus clutching number times a point class

Let `X` be a torus glued from the square by a quotient map `u : I² → X` that identifies exactly the
points whose coordinates differ by integers, for instance a lattice torus `ℂ ⧸ Λ` read through
`Module.Basis.cubeToQuotient`. A complex line bundle `E` over `X` has two invariants measuring its
twisting: its torus clutching number `n` along `u` (`TauCeti.torusClutchingNumber`), the winding
around the boundary of the square of the transition from a frame over the square to a frame along
the two glued circles, and its first Chern class `c₁(E) ∈ H²(X; ℤ)` (`TauCeti.lineFirstChernClass`),
the Euler class of its underlying oriented real plane bundle. This file proves that `c₁(E)` is `n`
times the class `c^* θ`:

`c₁(E) = n • c^* θ`

(`TauCeti.lineFirstChernClass_eq_torusClutchingNumber_smul`), where `c : X → ℂ⁺` is the
Pontryagin–Thom collapse of a disc about the image `x₀` of the centre of the square, the framed tube
`TauCeti.squareCenterTube u`, and `θ` restricts to the generator of `H²(ℂ, ℂ ∖ 0; ℤ)` of the complex
orientation. So `c₁(E)` is `n` times the Thom class of a disc about a single point.

The proof computes the Euler class through the zeros of a section with a single zero.

* **A section with one zero.** Take a torus frame `τ` along `u`, which takes the same values on
  opposite edges, and let `d` be the direction of a point of the square from its centre, of degree
  `1` around the boundary (`TauCeti.squareBoundaryDegree_squareCenterDirection`). Twisting `τ` by
  `d⁻ⁿ` gives a boundary frame of relative clutching number `n - n = 0`, which extends to a frame
  `Ψ` over the whole square
  (`TauCeti.exists_continuous_frame_eqOn_of_relativeClutchingNumber_eq_zero`).
  In this frame take the coordinate `w ↦ wⁿ` of the offset `w` from the centre, or
  `w ↦ conj w ^ (-n)` when `n < 0` (`TauCeti.signedPow`). On the boundary it is `|w|^|n| dⁿ`, so
  the section is `τ(|w|^|n|)` there, which takes the same values on opposite edges and descends to
  a continuous section of `E` over `X` vanishing only at `x₀`. Its zero charge on the normal disc
  of the tube is the degree of `ζ ↦ ζⁿ`, namely `n`
  (`TauCeti.exists_sectionZeroCharge_normalDisc_squareCenterTube_eq_torusClutchingNumber`).
* **The Euler class of a section.** The first Chern class of a line is the sum of the Thom classes
  of framed tubes around the zeros of a section, weighted by its zero charges
  (`TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse`).

**The Chern number.** When `X` is moreover a compact Riemann surface, such as a lattice torus
`ℂ ⧸ Λ`, the point class evaluates to `±1` on the fundamental class `[X]` of the complex orientation
(`TauCeti.evalFundamentalClass_pontryaginThomCollapse_squareCenterTube_eq_one_or_eq_neg_one`). The
sign is not computed here. The proof needs a single line whose Chern number is known: the twist
`𝒪(x)` of the trivial line at a point has `⟨c₁(𝒪(x)), [X]⟩ = 1`
(`TauCeti.evalFundamentalClass_complexEulerClass_pointTwist_trivial`), and by the formula above
this is its clutching number times `⟨c^* θ, [X]⟩`, so `⟨c^* θ, [X]⟩` divides `1`. Hence, for every
complex line `E` over `X`,

`⟨c₁(E), [X]⟩ = ⟨c^* θ, [X]⟩ · n`, `|⟨c₁(E), [X]⟩| = |n|`

(`TauCeti.evalFundamentalClass_lineFirstChernClass_eq_mul_torusClutchingNumber`,
`TauCeti.abs_evalFundamentalClass_lineFirstChernClass`). Since the clutching number vanishes
exactly when `E` has a frame, so does the Chern number: `E` has a continuous nowhere vanishing
section exactly when `⟨c₁(E), [X]⟩ = 0`
(`TauCeti.evalFundamentalClass_lineFirstChernClass_eq_zero_iff_exists_continuous_forall_ne_zero`),
and over a lattice torus a `C^n` line has a `C^n` frame exactly then
(`TauCeti.evalFundamentalClass_lineFirstChernClass_eq_zero_iff_exists_contMDiffSection_forall_ne_zero`).
This is the form in which the normal line of an embedded square-zero torus, whose Chern number
the adjunction formula identifies with the self-intersection up to sign, receives a continuous
frame; the smooth frame of that normal line is not constructed here.

## Main definitions

* `TauCeti.squareCenterTube u`: the framed tube of `X` around the image of the centre of the square.

## Main results

* `TauCeti.squareCenterTube_apply`, `TauCeti.squareCenterTube_unit_zero`: the tube, and its core
  the image of the centre of the square.
* `TauCeti.isFramedTube_squareCenterTube`: it is a framed tube.
* `TauCeti.exists_sectionZeroCharge_normalDisc_squareCenterTube_eq_torusClutchingNumber`: a
  continuous section vanishing only at the centre, with zero charge the torus clutching number.
* `TauCeti.lineFirstChernClass_eq_torusClutchingNumber_smul`: `c₁(E) = n • c^* θ`.
* `TauCeti.evalFundamentalClass_pontryaginThomCollapse_squareCenterTube_eq_one_or_eq_neg_one`:
  on a compact Riemann surface glued from the square, `⟨c^* θ, [X]⟩ = ±1`.
* `TauCeti.evalFundamentalClass_lineFirstChernClass_eq_mul_torusClutchingNumber`,
  `TauCeti.abs_evalFundamentalClass_lineFirstChernClass`: `⟨c₁(E), [X]⟩ = ⟨c^* θ, [X]⟩ · n`, so
  the Chern number is the clutching number up to a sign that does not depend on `E`.
* `TauCeti.evalFundamentalClass_lineFirstChernClass_eq_zero_iff_exists_continuous_forall_ne_zero`,
  `TauCeti.evalFundamentalClass_lineFirstChernClass_eq_zero_iff_exists_contMDiffSection_forall_ne_zero`:
  a line has a frame exactly when its Chern number vanishes.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a closed surface by clutching, and as the
  sum of the indices of the zeros of a section).
* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §11 (the Euler class and the zeros of a section).
-/

public section

noncomputable section

open Bundle Function Set Topology Module Metric OpenPartialHomeomorph
open scoped unitInterval Complex.UnitDisc Manifold ContDiff

namespace TauCeti

/-! ### The disc about the centre of the square

The disc about the centre is read through `univBall 0 (1 / 4)`, the homeomorphism
`z ↦ z / (4 √(1 + |z|²))` of `ℂ` onto the open disc of radius `1 / 4`. -/

section Tube

variable {X : Type*} [TopologicalSpace X] {u : C(Fin 2 → I, X)}

/-- An offset of norm less than `1 / 4` is the offset of the point of the square it names. -/
private theorem squareCenterOffset_squareOfOffset_of_norm_lt {w : ℂ} (hw : ‖w‖ < 4⁻¹) :
    squareCenterOffset (squareOfOffset w) = w :=
  squareCenterOffset_squareOfOffset ((Complex.abs_re_le_norm w).trans (by linarith))
    ((Complex.abs_im_le_norm w).trans (by linarith))

/-- A point of the square glued to a point near the centre is that point: the coordinates of the
two differ by integers, and those of the second lie in `(1 / 4, 3 / 4)`. -/
private theorem eq_squareOfOffset_of_apply_eq
    (hfib : ∀ y y', u y = u y' → ∀ i, ∃ n : ℤ, (y' i : ℝ) - y i = n) {y : Fin 2 → I} {w : ℂ}
    (hw : ‖w‖ < 4⁻¹) (h : u y = u (squareOfOffset w)) : y = squareOfOffset w := by
  -- A point of `I` near `1 / 2` is not an endpoint, so it is the only point of `I` differing from
  -- it by an integer.
  have hint {a b : I} (ha : |(a : ℝ) - 1 / 2| < 4⁻¹) {n : ℤ} (hn : (a : ℝ) - b = n) : b = a := by
    rcases unitInterval.eq_or_of_sub_eq_intCast hn with h | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact h.symm
    · norm_num at ha
    · norm_num at ha
  have hoff := squareCenterOffset_squareOfOffset_of_norm_lt hw
  obtain ⟨h0, h1⟩ := Fin.forall_fin_two.1 (hfib _ _ h)
  obtain ⟨n₀, hn₀⟩ := h0
  obtain ⟨n₁, hn₁⟩ := h1
  have hre : |((squareOfOffset w 0 : I) : ℝ) - 1 / 2| < 4⁻¹ := by
    have := congrArg Complex.re hoff
    simp only [re_squareCenterOffset] at this
    rw [this]
    exact (Complex.abs_re_le_norm w).trans_lt hw
  have him : |((squareOfOffset w 1 : I) : ℝ) - 1 / 2| < 4⁻¹ := by
    have := congrArg Complex.im hoff
    simp only [im_squareCenterOffset] at this
    rw [this]
    exact (Complex.abs_im_le_norm w).trans_lt hw
  funext i
  fin_cases i
  · exact hint hre hn₀
  · exact hint him hn₁

/-! ### The tube about the centre of the square -/

variable (u) in
/-- The **framed tube about the centre** of a torus glued from the square by `u`: the point `z` of
`ℂ` goes to the image under `u` of the point of the square with offset `z / (4 √(1 + |z|²))` from
the centre `(1 / 2, 1 / 2)`, a homeomorphism of `ℂ` onto the open disc of radius `1 / 4` about the
centre. Its core is the image `u (1 / 2, 1 / 2)` of the centre
(`TauCeti.squareCenterTube_unit_zero`, `TauCeti.isFramedTube_squareCenterTube`). -/
def squareCenterTube (p : Unit × ℂ) : X :=
  u (squareOfOffset (univBall (0 : ℂ) 4⁻¹ p.2))

/-- The tube about the centre sends `z` to the image of the point of the square with offset
`univBall 0 (1 / 4) z` from the centre. -/
theorem squareCenterTube_apply (p : Unit × ℂ) :
    squareCenterTube u p = u (squareOfOffset (univBall (0 : ℂ) 4⁻¹ p.2)) :=
  (rfl)

/-- The core of the tube about the centre is the image of the centre of the square, the point with
offset `0`. -/
@[simp]
theorem squareCenterTube_unit_zero : squareCenterTube u ((), 0) = u (squareOfOffset 0) := by
  rw [squareCenterTube_apply, univBall_apply_zero]

/-- **The tube about the centre is a framed tube** around the image of the centre of the square,
when `u` is a quotient map identifying only points whose coordinates differ by integers: the open
disc of radius `1 / 4` about the centre meets no other point glued to it. -/
theorem isFramedTube_squareCenterTube (hu : IsQuotientMap u)
    (hfib : ∀ y y', u y = u y' → ∀ i, ∃ n : ℤ, (y' i : ℝ) - y i = n) :
    IsFramedTube (fun x : Unit ↦ squareCenterTube u (x, 0)) (squareCenterTube u) where
  isOpenEmbedding := by
    have hP : Continuous fun p : Unit × ℂ ↦ squareOfOffset (univBall (0 : ℂ) 4⁻¹ p.2) :=
      continuous_squareOfOffset.comp
        ((continuous_univBall _ _).comp continuous_snd)
    have hlt (z : ℂ) : ‖univBall (0 : ℂ) 4⁻¹ z‖ < 4⁻¹ :=
      mem_ball_zero_iff.1 (univBall_mem_ball (by norm_num) 0 z)
    have hoff (z : ℂ) : squareCenterOffset (squareOfOffset (univBall (0 : ℂ) 4⁻¹ z)) =
        univBall (0 : ℂ) 4⁻¹ z :=
      squareCenterOffset_squareOfOffset_of_norm_lt (hlt z)
    refine .of_continuous_injective_isOpenMap ((map_continuous u).comp hP) ?_ fun U hU ↦ ?_
    · rintro ⟨⟨⟩, z⟩ ⟨⟨⟩, z'⟩ h
      have h₁ := eq_squareOfOffset_of_apply_eq hfib (hlt z') h
      have h₂ : univBall (0 : ℂ) 4⁻¹ z = univBall (0 : ℂ) 4⁻¹ z' := by
        rw [← hoff z, h₁, hoff z']
      rw [(isOpenEmbedding_univBall (0 : ℂ) 4⁻¹).injective h₂]
    · rw [← hu.isOpen_preimage]
      have hW : IsOpen (univBall (0 : ℂ) 4⁻¹ '' (Prod.snd '' U)) :=
        (isOpenEmbedding_univBall (0 : ℂ) 4⁻¹).isOpenMap _ (isOpenMap_snd _ hU)
      convert hW.preimage continuous_squareCenterOffset using 1
      ext y
      constructor
      · rintro ⟨⟨⟨⟩, z⟩, hz, hy⟩
        have hy' := eq_squareOfOffset_of_apply_eq hfib (hlt z) hy.symm
        rw [mem_preimage, hy', hoff]
        exact ⟨z, ⟨_, hz, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨p, hp, rfl⟩, hz⟩
        refine ⟨p, hp, ?_⟩
        rw [squareCenterTube_apply, hz, squareOfOffset_squareCenterOffset]
  apply_zero _ := rfl

/-! ### The model monomial about the centre -/

/-- The monomial in the offset `w` from the centre of the square is `|w| ^ |n| dⁿ`, for the
direction `d` from the centre. -/
private theorem signedPow_squareCenterOffset (n : ℤ) (y : Fin 2 → I) :
    signedPow n (squareCenterOffset y) =
      (‖squareCenterOffset y‖ : ℂ) ^ n.natAbs * ((squareCenterDirection y ^ n : Circle) : ℂ) := by
  have hw : squareCenterOffset y =
      (‖squareCenterOffset y‖ : ℂ) * (squareCenterDirection y : ℂ) := by
    by_cases h0 : squareCenterOffset y = 0
    · simp [h0]
    · have : (‖squareCenterOffset y‖ : ℂ) ≠ 0 := by simpa using h0
      rw [coe_squareCenterDirection h0]
      field_simp
  rw [← signedPow_ofReal_mul, ← hw]

/-- **The model monomial has zero charge `n`.** Read on the unit disc through `univBall 0 (1 / 4)`,
the monomial `signedPow n` winds `n` times around `0`: on the circle of radius `1 / 2` it is a
positive multiple of `ζ ^ n`. -/
private theorem zeroCharge_signedPow_univBall_zero_quarter (n : ℤ) :
    (ContinuousMap.id ℂ).zeroCharge ⟨fun z : 𝔻 ↦ signedPow n (univBall (0 : ℂ) 4⁻¹ z),
      (continuous_signedPow n).comp
        ((continuous_univBall _ _).comp Complex.UnitDisc.continuous_coe)⟩ =
      n := by
  let U : C(Circle, Circle) := ⟨fun ζ ↦ ζ ^ n, continuous_zpow n⟩
  have hdeg : Circle.degree U.toBasedLoop = n := by
    rw [Circle.degree_congr _ (Circle.expLoop.map (continuous_zpow n)) fun t ↦ by
      rw [ContinuousMap.toBasedLoop_apply, unitToCircle_apply]
      simp [U]]
    simp
  refine (ContinuousMap.zeroCharge_eq_degree_toBasedLoop (u := U) (r := 1 / 2) (z₀ := 0)
    (by norm_num) (closedBall_subset_ball (by norm_num)) (fun z hz ↦ ?_) fun ζ hζ ↦ ?_).trans hdeg
  · rw [ContinuousMap.id_apply, ContinuousMap.coe_mk] at hz
    rw [univBall_eq_center_iff.1 (eq_zero_of_signedPow_eq_zero hz)]
    simp
  · set w : ℂ := 0 + ((1 / 2 : ℝ) : ℂ) * ζ
    set a : ℝ := 4⁻¹ / √(1 + ‖w‖ ^ 2) * (1 / 2)
    have ha : 0 < a := by positivity
    have hw : signedPow n (univBall (0 : ℂ) 4⁻¹ w) =
        (a : ℂ) ^ n.natAbs * ((ζ ^ n : Circle) : ℂ) := by
      rw [← signedPow_ofReal_mul, univBall_apply (by norm_num)]
      congr 1
      simp only [w, a, vadd_eq_add, zero_add, Complex.real_smul]
      push_cast
      ring
    simp only [ContinuousMap.id_apply, ContinuousMap.coe_mk, Complex.UnitDisc.coe_mk]
    rw [hw]
    simp [Real.norm_of_nonneg ha.le, ha.ne', U]

end Tube

/-! ### A section with a single zero

The normal discs of a framed tube (`TauCeti.IsFramedTube.normalDisc`) are defined for a base in
`Type`, so from here on the torus `X` lies in `Type`. -/

section SectionCharge

variable {X : Type} [TopologicalSpace X] {u : C(Fin 2 → I, X)}
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)]

/-- **A torus frame twisted by `d⁻ⁿ` extends over the square**, where `d` is the direction from
the centre of the square and `n` the torus clutching number: twisting by `d⁻ⁿ` changes the relative
clutching number by `-n` times the degree `1` of `d`. -/
private theorem exists_continuous_frame_eq_zpow_mul {τ : ∀ y, ℂ ≃L[ℂ] E (u y)}
    (hτ : IsTorusFrame u τ) :
    ∃ Ψ : ∀ y, ℂ ≃L[ℂ] E (u y),
      (Continuous fun q : (Fin 2 → I) × ℂ ↦ TotalSpace.mk' ℂ (u q.1) (Ψ q.1 q.2)) ∧
        ∀ y ∈ Cube.boundary (Fin 2), ∀ v, Ψ y v =
          τ y (((squareCenterDirection y ^ (-torusClutchingNumber ℂ E u) : Circle) : ℂ) * v) := by
  set c : (Fin 2 → I) → Circle := squareCenterDirection ^ (-torusClutchingNumber ℂ E u)
    with hc_def
  have hc : ContinuousOn c (Cube.boundary (Fin 2)) := by
    rw [hc_def, Pi.pow_def]
    exact continuousOn_squareCenterDirection.zpow _
  -- The twist is multiplication by `c y`.
  set g : (Fin 2 → I) → ℂ ≃L[ℂ] ℂ := fun y ↦
    (LinearEquiv.smulOfNeZero ℂ ℂ (c y : ℂ) (Circle.coe_ne_zero _)).toContinuousLinearEquiv
  have hg (y : Fin 2 → I) (v : ℂ) : g y v = (c y : ℂ) * v := by simp [g]
  have hgcont : ContinuousOn (fun y ↦ (g y : ℂ →L[ℂ] ℂ)) (Cube.boundary (Fin 2)) := by
    have h : (fun y ↦ (g y : ℂ →L[ℂ] ℂ)) = fun y ↦ (c y : ℂ) • ContinuousLinearMap.id ℂ ℂ :=
      funext fun y ↦ ContinuousLinearMap.ext fun v ↦ by simp [hg]
    rw [h]
    exact (continuous_subtypeVal.comp_continuousOn hc).smul continuousOn_const
  have hgdet (y : Fin 2 → I) : (g y).normalizedDet = c y := by
    rw [ContinuousLinearEquiv.normalizedDet_eq_pow_finrank_of_apply_eq_smul (z := c y)
      fun v ↦ by simp [hg], Module.finrank_self, pow_one]
  have h₀ : relativeClutchingNumber u (fun y ↦ (g y).trans (τ y)) = 0 := by
    rw [relativeClutchingNumber_trans u hτ.continuousOn hgcont, ← hτ.torusClutchingNumber_eq,
      funext hgdet, hc_def, squareBoundaryDegree_zpow continuousOn_squareCenterDirection,
      squareBoundaryDegree_squareCenterDirection]
    ring
  have hτ' : ContinuousOn
      (fun q : (Fin 2 → I) × ℂ ↦ TotalSpace.mk' ℂ (u q.1) ((g q.1).trans (τ q.1) q.2))
      (Cube.boundary (Fin 2) ×ˢ univ) := by
    have h : (fun q : (Fin 2 → I) × ℂ ↦ TotalSpace.mk' ℂ (u q.1) ((g q.1).trans (τ q.1) q.2)) =
        (fun q : (Fin 2 → I) × ℂ ↦ TotalSpace.mk' ℂ (u q.1) (τ q.1 q.2)) ∘
          fun q ↦ (q.1, (c q.1 : ℂ) * q.2) :=
      funext fun q ↦ by simp [hg]
    rw [h]
    have hc' : ContinuousOn (fun q : (Fin 2 → I) × ℂ ↦ (c q.1 : ℂ))
        (Cube.boundary (Fin 2) ×ˢ univ) :=
      continuous_subtypeVal.comp_continuousOn (hc.comp continuousOn_fst fun q hq ↦ hq.1)
    exact hτ.continuousOn.comp (continuousOn_fst.prodMk (hc'.mul continuousOn_snd))
      fun q hq ↦ ⟨hq.1, mem_univ _⟩
  obtain ⟨Ψ, hΨc, hΨ⟩ :=
    exists_continuous_frame_eqOn_of_relativeClutchingNumber_eq_zero (finrank_self ℂ) hτ' h₀
  exact ⟨Ψ, hΨc, fun y hy v ↦ by
    rw [hΨ y hy, ContinuousLinearEquiv.trans_apply, hg, hc_def, Pi.pow_apply]⟩

/-- **A section with a single zero of charge the torus clutching number.** Let `E` be a complex
line bundle over a torus `X` glued from the square by a quotient map `u` that identifies exactly the
points whose coordinates differ by integers. Then `E` has a continuous section that vanishes nowhere
except possibly at the image `x₀` of the centre of the square, and whose zero charge on the normal
disc of the tube about the centre (`TauCeti.squareCenterTube`) is the torus clutching number of `E`
along `u`. -/
theorem exists_sectionZeroCharge_normalDisc_squareCenterTube_eq_torusClutchingNumber
    (hu : IsQuotientMap u) (hfib : ∀ y y', u y = u y' ↔ ∀ i, ∃ n : ℤ, (y' i : ℝ) - y i = n) :
    ∃ (s : Π x, E x) (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x)),
      (∀ x, x ≠ squareCenterTube u ((), 0) → s x ≠ 0) ∧
        (⟨_, hs⟩ : C(X, TotalSpace ℂ E)).sectionZeroCharge
          ((isFramedTube_squareCenterTube hu fun y y' ↦ (hfib y y').1).normalDisc ()) =
          torusClutchingNumber ℂ E u := by
  obtain ⟨τ, hτ⟩ := exists_isTorusFrame (F := ℂ) (E := E) u
    (fun t ↦ (hfib _ _).2 (Fin.forall_fin_two.2 ⟨⟨-1, by simp⟩, ⟨0, by simp⟩⟩))
    fun s ↦ (hfib _ _).2 (Fin.forall_fin_two.2 ⟨⟨0, by simp⟩, ⟨-1, by simp⟩⟩)
  obtain ⟨Ψ, hΨc, hΨ⟩ := exists_continuous_frame_eq_zpow_mul hτ
  -- In the frame `Ψ` take the coordinate `G = signedPow n w`, `w` the offset from the centre. On
  -- the boundary the section is `τ (|w| ^ |n|)`, which takes the same values on opposite edges.
  set n := torusClutchingNumber ℂ E u
  set G : (Fin 2 → I) → ℂ := fun y ↦ signedPow n (squareCenterOffset y)
  have hGc : Continuous G := by fun_prop
  have hbdry (y : Fin 2 → I) (hy : y ∈ Cube.boundary (Fin 2)) :
      Ψ y (G y) = τ y ((‖squareCenterOffset y‖ : ℂ) ^ n.natAbs) := by
    rw [hΨ y hy, show G y = _ from signedPow_squareCenterOffset n y]
    congr 1
    rw [mul_left_comm, ← Circle.coe_mul]
    simp
  -- So the section descends to a continuous section over `X`, vanishing only at the centre.
  obtain ⟨s, hs, hsu⟩ := exists_continuous_section_comp_eq_of_square_edges hu
    (fun y y' ↦ (hfib y y').1)
    (ψ := fun y ↦ Ψ y (G y))
    (hΨc.comp (continuous_id.prodMk hGc))
    (fun t ↦ by
      rw [hbdry _ ⟨0, Or.inr rfl⟩, hbdry _ ⟨0, Or.inl rfl⟩, norm_squareCenterOffset_right_eq_left]
      exact hτ.right_eq_left t _)
    fun s ↦ by
      rw [hbdry _ ⟨1, Or.inr rfl⟩, hbdry _ ⟨1, Or.inl rfl⟩, norm_squareCenterOffset_top_eq_bottom]
      exact hτ.top_eq_bottom s _
  refine ⟨s, hs, fun x hx h ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := hu.surjective x
    rw [hsu, map_eq_zero_iff _ (Ψ y).injective] at h
    apply hx
    rw [← squareOfOffset_squareCenterOffset y, eq_zero_of_signedPow_eq_zero h,
      squareCenterTube_unit_zero]
  -- Its zero charge, read in the frame `Ψ` along the normal disc, is that of the model monomial.
  set P : ℂ → Fin 2 → I := fun z ↦ squareOfOffset (univBall (0 : ℂ) 4⁻¹ z)
  have hPc : Continuous P :=
    continuous_squareOfOffset.comp (continuous_univBall _ _)
  rw [ContinuousMap.sectionZeroCharge_eq_zeroCharge _ (g := fun z : 𝔻 ↦ u (P z))
      (φ := fun z ↦ Ψ (P z)) (c := ⟨fun z : 𝔻 ↦ signedPow n (univBall (0 : ℂ) 4⁻¹ z),
        (continuous_signedPow n).comp
          ((continuous_univBall _ _).comp Complex.UnitDisc.continuous_coe)⟩)
      (hΨc.comp ((hPc.comp (Complex.UnitDisc.continuous_coe.comp continuous_fst)).prodMk
        continuous_snd))
      fun z ↦ by
        simp only [ContinuousMap.coe_mk, IsFramedTube.normalDisc_apply, squareCenterTube_apply]
        rw [hsu]
        have hz : ‖univBall (0 : ℂ) 4⁻¹ z‖ < 4⁻¹ :=
          mem_ball_zero_iff.1 (univBall_mem_ball (by norm_num) 0 (z : ℂ))
        simp only [G, P, squareCenterOffset_squareOfOffset_of_norm_lt hz],
    zeroCharge_signedPow_univBall_zero_quarter]

end SectionCharge

/-! ### The first Chern class

The base and the fibres lie in `Type` here because the theorem used to compute the first Chern
class, `TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse`, is stated
for a base and fibres in `Type`. -/

variable {X : Type} [TopologicalSpace X] [T2Space X] {u : C(Fin 2 → I, X)}
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]

local instance instVectorBundleRealComplexTorusClutching : VectorBundle ℝ ℂ E :=
  VectorBundle.restrictScalars ℝ ℂ ℂ E

/-- **The first Chern class is the torus clutching number times the point class.** Let `E` be a
complex line bundle over a Hausdorff torus `X` glued from the square by a quotient map `u` that
identifies exactly the points whose coordinates differ by integers, and let `θ` be a class of
`(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex
orientation. Then `c₁(E) = n • c^* θ`, where `n` is the torus clutching number of `E` along `u` and
`c : X → ℂ⁺` is the Pontryagin–Thom collapse of the tube about the centre of the square
(`TauCeti.squareCenterTube`). -/
theorem lineFirstChernClass_eq_torusClutchingNumber_smul (hu : IsQuotientMap u)
    (hfib : ∀ y y', u y = u y' ↔ ∀ i, ∃ n : ℤ, (y' i : ℝ) - y i = n)
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :
    lineFirstChernClass ℂ E (finrank_self ℂ) =
      torusClutchingNumber ℂ E u •
        TopCat.singularCohomologyMap
          (TopCat.ofHom (pontryaginThomCollapseMap
            (isFramedTube_squareCenterTube hu fun y y' ↦ (hfib y y').1).isOpenEmbedding)) 2
          ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ) := by
  obtain ⟨s, hs, hs₀, hn⟩ :=
    exists_sectionZeroCharge_normalDisc_squareCenterTube_eq_torusClutchingNumber (E := E) hu hfib
  rw [lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse hs
      (ι := Unit) (S := fun _ ↦ Unit) (f := fun _ x ↦ squareCenterTube u (x, 0))
      (τ := fun _ ↦ squareCenterTube u)
      (fun _ ↦ isFramedTube_squareCenterTube hu fun y y' ↦ (hfib y y').1)
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
      (fun y hy ↦ hs₀ y fun h ↦ hy (mem_iUnion.2 ⟨(), (), h.symm⟩)) hθ fun _ ↦ (),
    Fintype.sum_unique, hn]

/-! ### The Chern number on a Riemann surface

From now on `X` is a compact Riemann surface, so that it has the fundamental class `[X]` of its
complex orientation (`TauCeti.complexHomologicalOrientation`). -/

section ChernNumber

variable [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) 1 X]

/-- **The point class evaluates to `±1`.** Let `X` be a compact Riemann surface glued from the
square by a quotient map `u` that identifies exactly the points whose coordinates differ by
integers, and let `θ` be a class of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator of
`H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation. Then the class `c^* θ` pulled back by the
Pontryagin–Thom collapse of the tube about the centre of the square evaluates to `1` or `-1` on the
fundamental class of `X`. -/
theorem evalFundamentalClass_pontryaginThomCollapse_squareCenterTube_eq_one_or_eq_neg_one
    (hu : IsQuotientMap u) (hfib : ∀ y y', u y = u y' ↔ ∀ i, ∃ n : ℤ, (y' i : ℝ) - y i = n)
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :
    ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
        (TopCat.singularCohomologyMap (TopCat.ofHom (pontryaginThomCollapseMap
            (isFramedTube_squareCenterTube hu fun y y' ↦ (hfib y y').1).isOpenEmbedding)) 2
          ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ))).down = 1 ∨
      ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
        (TopCat.singularCohomologyMap (TopCat.ofHom (pontryaginThomCollapseMap
            (isFramedTube_squareCenterTube hu fun y y' ↦ (hfib y y').1).isOpenEmbedding)) 2
          ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ))).down = -1 := by
  -- The point twist `𝒪(x)` has Chern number `1`, and its first Chern class is its clutching
  -- number times the point class, so the evaluation of the point class divides `1`.
  have h := evalFundamentalClass_complexEulerClass_pointTwist_trivial (u 0)
  rw [← lineFirstChernClass_def, lineFirstChernClass_eq_torusClutchingNumber_smul hu hfib hθ,
    map_zsmul, ULift.smul_down, smul_eq_mul] at h
  exact Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm _ _).trans h)

/-- **The Chern number is the clutching number times the point class.** For a complex line bundle
`E` over a compact Riemann surface `X` glued from the square by `u`, the first Chern number
`⟨c₁(E), [X]⟩` is the torus clutching number of `E` along `u` times the evaluation of the point
class `c^* θ` on `[X]`, which is `±1`
(`TauCeti.evalFundamentalClass_pontryaginThomCollapse_squareCenterTube_eq_one_or_eq_neg_one`) and
does not depend on `E`. -/
theorem evalFundamentalClass_lineFirstChernClass_eq_mul_torusClutchingNumber
    (hu : IsQuotientMap u) (hfib : ∀ y y', u y = u y' ↔ ∀ i, ∃ n : ℤ, (y' i : ℝ) - y i = n)
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :
    ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
        (lineFirstChernClass ℂ E (finrank_self ℂ))).down =
      ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
        (TopCat.singularCohomologyMap (TopCat.ofHom (pontryaginThomCollapseMap
            (isFramedTube_squareCenterTube hu fun y y' ↦ (hfib y y').1).isOpenEmbedding)) 2
          ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ))).down *
        torusClutchingNumber ℂ E u := by
  rw [lineFirstChernClass_eq_torusClutchingNumber_smul hu hfib hθ, map_zsmul, ULift.smul_down,
    smul_eq_mul, mul_comm]

/-- **The Chern number is the clutching number up to sign.** For a complex line bundle `E` over a
compact Riemann surface `X` glued from the square by `u`, the first Chern number `⟨c₁(E), [X]⟩`
and the torus clutching number of `E` along `u` have the same absolute value. -/
theorem abs_evalFundamentalClass_lineFirstChernClass
    (hu : IsQuotientMap u) (hfib : ∀ y y', u y = u y' ↔ ∀ i, ∃ n : ℤ, (y' i : ℝ) - y i = n) :
    |((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
        (lineFirstChernClass ℂ E (finrank_self ℂ))).down| = |torusClutchingNumber ℂ E u| := by
  obtain ⟨θ, hθ⟩ := exists_singularCohomologyMap_onePointThomPairIncl_eq
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (N := ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ
    (Complex.orientation.localCohomologyClass Complex.finrank_real_complex)
  rw [evalFundamentalClass_lineFirstChernClass_eq_mul_torusClutchingNumber hu hfib hθ, abs_mul]
  rcases evalFundamentalClass_pontryaginThomCollapse_squareCenterTube_eq_one_or_eq_neg_one hu hfib
    hθ with h | h <;> simp [h]

/-- **Lines with Chern number zero have frames.** A complex line bundle `E` over a compact Riemann
surface `X` glued from the square has a continuous nowhere vanishing section exactly when its first
Chern number `⟨c₁(E), [X]⟩` vanishes. -/
theorem evalFundamentalClass_lineFirstChernClass_eq_zero_iff_exists_continuous_forall_ne_zero
    (hu : IsQuotientMap u) (hfib : ∀ y y', u y = u y' ↔ ∀ i, ∃ n : ℤ, (y' i : ℝ) - y i = n) :
    ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
        (lineFirstChernClass ℂ E (finrank_self ℂ))).down = 0 ↔
      ∃ s : Π x, E x, (Continuous fun x ↦ TotalSpace.mk' ℂ x (s x)) ∧ ∀ x, s x ≠ 0 := by
  rw [← abs_eq_zero, abs_evalFundamentalClass_lineFirstChernClass hu hfib, abs_eq_zero,
    torusClutchingNumber_eq_zero_iff_exists_continuous_forall_ne_zero (finrank_self ℂ) hu hfib]

end ChernNumber

section Lattice

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [CompactSpace (ℂ ⧸ Λ)] {n : ℕ∞}
  {V : ℂ ⧸ Λ → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace ℂ V)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle n ℂ V 𝓘(ℝ, ℂ)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)]

/-- **Smooth frames of lines over a lattice torus.** Let `ℂ ⧸ Λ` be the torus of the lattice `Λ`
spanned over `ℤ` by a real basis `b` of `ℂ`. A `C^n` complex line bundle `V` over it has a nowhere
vanishing `C^n` section exactly when its first Chern number `⟨c₁(V), [ℂ ⧸ Λ]⟩` vanishes. -/
theorem evalFundamentalClass_lineFirstChernClass_eq_zero_iff_exists_contMDiffSection_forall_ne_zero
    {b : Module.Basis (Fin 2) ℝ ℂ} (hb : (Submodule.span ℤ (range b)).toAddSubgroup = Λ) :
    ((complexHomologicalOrientation (ℂ ⧸ Λ)).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id _)
        (lineFirstChernClass ℂ V (finrank_self ℂ))).down = 0 ↔
      ∃ e : Cₛ^n⟮𝓘(ℝ, ℂ); ℂ, V⟯, ∀ x, e x ≠ 0 := by
  rw [← abs_eq_zero, abs_evalFundamentalClass_lineFirstChernClass
      (b.isQuotientMap_cubeToQuotient hb) fun _ _ ↦ b.cubeToQuotient_eq_cubeToQuotient_iff hb,
    abs_eq_zero, torusClutchingNumber_cubeToQuotient_eq_zero_iff (n := n) hb (finrank_self ℂ)]

end Lattice

end TauCeti
