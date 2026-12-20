/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.FirstChernClass
public import TauCeti.Topology.VectorBundle.Complex.LineFrame

/-!
# The torus clutching number is the first Chern class

Let `X` be a torus glued from the square by a quotient map `u : I² → X` that identifies exactly the
points whose coordinates differ by integers, for instance a lattice torus `E ⧸ Λ` read in the
coordinates of a basis of `Λ`. A complex line bundle `E` over `X` has two invariants measuring its
twisting: its torus clutching number `n` along `u` (`TauCeti.torusClutchingNumber`), the winding
around the boundary of the square of the transition from a frame over the square to a frame along
the two glued circles, and its first Chern class `c₁(E) ∈ H²(X; ℤ)` (`TauCeti.lineFirstChernClass`),
the Euler class of its underlying oriented real plane bundle. This file proves that they agree:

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
  `w ↦ conj w ^ (-n)` when `n < 0`. On the boundary it is `|w|^|n| dⁿ`, so the section is
  `τ(|w|^|n|)` there, which takes the same values on opposite edges and descends to a continuous
  section of `E` over `X` vanishing only at `x₀`. Its zero charge on the normal disc of the tube is
  the degree of `ζ ↦ ζⁿ`, namely `n`
  (`TauCeti.exists_sectionZeroCharge_normalDisc_squareCenterTube_eq_torusClutchingNumber`).
* **The Euler class of a section.** The first Chern class of a line is the sum of the Thom classes
  of framed tubes around the zeros of a section, weighted by its zero charges
  (`TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse`).

For the normal line of an embedded torus in an almost complex four-manifold, this identifies the
torus clutching number, which decides whether the line has a frame
(`TauCeti.torusClutchingNumber_cubeToQuotient_eq_zero_iff`), with its first Chern class, which the
adjunction formula relates to the self-intersection of the torus.

## Main definitions

* `TauCeti.squareCenterTube u`: the framed tube of `X` around the image of the centre of the square.

## Main results

* `TauCeti.isFramedTube_squareCenterTube`: it is a framed tube.
* `TauCeti.exists_sectionZeroCharge_normalDisc_squareCenterTube_eq_torusClutchingNumber`: a
  continuous section vanishing only at the centre, with zero charge the torus clutching number.
* `TauCeti.lineFirstChernClass_eq_torusClutchingNumber_smul`: `c₁(E) = n • c^* θ`.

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
open scoped unitInterval Complex.UnitDisc

namespace TauCeti

/-! ### Monomials in a complex number or its conjugate -/

/-- The monomial `w ↦ w ^ n` for `n ≥ 0` and `w ↦ conj w ^ (-n)` for `n < 0`: a continuous
function with the direction `(w / |w|) ^ n`. -/
private def signedPow (n : ℤ) (w : ℂ) : ℂ :=
  if 0 ≤ n then w ^ n.toNat else starRingEnd ℂ w ^ n.natAbs

private theorem continuous_signedPow (n : ℤ) : Continuous (signedPow n) := by
  by_cases h : 0 ≤ n
  · have hn : signedPow n = fun w ↦ w ^ n.toNat := funext fun w ↦ by simp [signedPow, h]
    rw [hn]
    exact continuous_id.pow _
  · have hn : signedPow n = fun w ↦ starRingEnd ℂ w ^ n.natAbs :=
      funext fun w ↦ by simp [signedPow, h]
    rw [hn]
    exact Complex.continuous_conj.pow _

/-- On `r ζ`, for `r` real and `ζ` on the unit circle, the monomial is `r ^ |n| ζ ^ n`. -/
private theorem signedPow_ofReal_mul (n : ℤ) (r : ℝ) (ζ : Circle) :
    signedPow n (r * ζ) = (r : ℂ) ^ n.natAbs * ((ζ ^ n : Circle) : ℂ) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp [signedPow, mul_pow]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [signedPow]
    have hc : starRingEnd ℂ (ζ : ℂ) = (ζ : ℂ)⁻¹ := by
      rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    simp [signedPow, hk.ne', map_mul, Complex.conj_ofReal, hc, mul_pow, zpow_neg]

private theorem eq_zero_of_signedPow_eq_zero {n : ℤ} {w : ℂ} (h : signedPow n w = 0) : w = 0 := by
  by_cases hn : 0 ≤ n
  · simp only [signedPow, hn, ↓reduceIte] at h
    exact eq_zero_of_pow_eq_zero h
  · simp only [signedPow, hn, ↓reduceIte] at h
    exact (map_eq_zero _).1 (eq_zero_of_pow_eq_zero h)

/-! ### The disc about the centre of the square -/

/-- The point of the square with offset `w` from the centre, when both coordinates of `w` have
absolute value at most `1 / 2`, clamped to the square otherwise. -/
private def squareOfOffset (w : ℂ) : Fin 2 → I :=
  ![Set.projIcc 0 1 zero_le_one (1 / 2 + w.re), Set.projIcc 0 1 zero_le_one (1 / 2 + w.im)]

private theorem continuous_squareOfOffset : Continuous squareOfOffset := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
      (continuous_const.add Complex.continuous_re)
  · exact (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
      (continuous_const.add Complex.continuous_im)

private theorem coe_projIcc_half_add {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one (2⁻¹ + x) : ℝ) = 2⁻¹ + x := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  rw [Set.coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith)]

private theorem squareCenterOffset_squareOfOffset {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    squareCenterOffset (squareOfOffset w) = w := by
  apply Complex.ext
  · simp [squareOfOffset, coe_projIcc_half_add ((Complex.abs_re_le_norm w).trans hw)]
  · simp [squareOfOffset, coe_projIcc_half_add ((Complex.abs_im_le_norm w).trans hw)]

private theorem squareOfOffset_squareCenterOffset (y : Fin 2 → I) :
    squareOfOffset (squareCenterOffset y) = y := by
  funext i
  fin_cases i <;> simp [squareOfOffset]

/-! The disc about the centre is read through `univBall 0 (1 / 4)`, the homeomorphism
`z ↦ z / (4 √(1 + |z|²))` of `ℂ` onto the open disc of radius `1 / 4`. -/

private theorem univBall_zero_quarter_apply (z : ℂ) :
    univBall (0 : ℂ) 4⁻¹ z = ((4⁻¹ * (√(1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ) * z := by
  have h : (0 : ℝ) < 4⁻¹ := by norm_num
  -- `univBall 0 r` is the composite `univUnitBall` followed by `unitBallBall 0 r`, and the
  -- composite `trans'` of two open partial homeomorphisms applies them in turn by definition.
  have hcomp : univBall (0 : ℂ) 4⁻¹ z = unitBallBall (0 : ℂ) 4⁻¹ h (univUnitBall z) := by
    rw [univBall, dite_eq_left h]
    rfl
  rw [hcomp, unitBallBall_apply, univUnitBall_apply, vadd_eq_add, add_zero, smul_smul,
    Complex.real_smul]

private theorem univBall_zero_quarter_scale_pos (z : ℂ) : 0 < 4⁻¹ * (√(1 + ‖z‖ ^ 2))⁻¹ := by
  positivity

private theorem norm_univBall_zero_quarter_lt (z : ℂ) : ‖univBall (0 : ℂ) 4⁻¹ z‖ < 4⁻¹ := by
  have h := (univBall (0 : ℂ) 4⁻¹).map_source (x := z) (by simp)
  rw [univBall_target _ (by norm_num), mem_ball_zero_iff] at h
  exact h

private theorem isOpenEmbedding_univBall_zero_quarter : IsOpenEmbedding (univBall (0 : ℂ) 4⁻¹) :=
  (univBall (0 : ℂ) 4⁻¹).isOpenEmbedding (univBall_source _ _)

private theorem univBall_zero_quarter_eq_zero_iff {z : ℂ} : univBall (0 : ℂ) 4⁻¹ z = 0 ↔ z = 0 := by
  rw [univBall_zero_quarter_apply, mul_eq_zero, Complex.ofReal_eq_zero]
  exact or_iff_right (univBall_zero_quarter_scale_pos z).ne'

variable {X : Type} [TopologicalSpace X] {u : C(Fin 2 → I, X)}

/-- A point of the square glued to a point near the centre is that point: the coordinates of the
two differ by integers, and those of the second lie in `(1 / 4, 3 / 4)`. -/
private theorem eq_squareOfOffset_of_apply_eq
    (hfib : ∀ y y', u y = u y' → ∀ i, ∃ n : ℤ, (y' i : ℝ) - y i = n) {y : Fin 2 → I} {w : ℂ}
    (hw : ‖w‖ < 4⁻¹) (h : u y = u (squareOfOffset w)) : y = squareOfOffset w := by
  have hint {a b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (ha : |a - 1 / 2| < 4⁻¹) {n : ℤ}
      (hn : a - b = n) : b = a := by
    obtain ⟨ha₁, ha₂⟩ := abs_lt.1 ha
    have h₁ : (n : ℝ) < 1 := by linarith [hb.1, hb.2]
    have h₂ : (-1 : ℝ) < n := by linarith [hb.1, hb.2]
    have hn0 : n = 0 := by
      have h₁' : n < 1 := by exact_mod_cast h₁
      have h₂' : -1 < n := by exact_mod_cast h₂
      omega
    rw [hn0, Int.cast_zero, sub_eq_zero] at hn
    exact hn.symm
  have hoff := squareCenterOffset_squareOfOffset (hw.le.trans (by norm_num) : ‖w‖ ≤ 1 / 2)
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
  · exact Subtype.ext (hint (y 0).property hre hn₀)
  · exact Subtype.ext (hint (y 1).property him hn₁)

/-! ### The tube about the centre of the square -/

variable (u) in
/-- The **framed tube about the centre** of a torus glued from the square by `u`: the point `z` of
`ℂ` goes to the image under `u` of the point of the square with offset `z / (4 √(1 + |z|²))` from
the centre `(1 / 2, 1 / 2)`, a homeomorphism of `ℂ` onto the open disc of radius `1 / 4` about the
centre. Its core is the image `u (1 / 2, 1 / 2)` of the centre
(`TauCeti.isFramedTube_squareCenterTube`). -/
def squareCenterTube (p : Unit × ℂ) : X :=
  u (squareOfOffset (univBall (0 : ℂ) 4⁻¹ p.2))

private theorem squareCenterTube_apply (p : Unit × ℂ) :
    squareCenterTube u p = u (squareOfOffset (univBall (0 : ℂ) 4⁻¹ p.2)) :=
  (rfl)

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
    have hoff (z : ℂ) : squareCenterOffset (squareOfOffset (univBall (0 : ℂ) 4⁻¹ z)) =
        univBall (0 : ℂ) 4⁻¹ z :=
      squareCenterOffset_squareOfOffset ((norm_univBall_zero_quarter_lt z).le.trans (by norm_num))
    refine .of_continuous_injective_isOpenMap ((map_continuous u).comp hP) ?_ fun U hU ↦ ?_
    · rintro ⟨⟨⟩, z⟩ ⟨⟨⟩, z'⟩ h
      have h₁ := eq_squareOfOffset_of_apply_eq hfib (norm_univBall_zero_quarter_lt z') h
      have h₂ : univBall (0 : ℂ) 4⁻¹ z = univBall (0 : ℂ) 4⁻¹ z' := by
        rw [← hoff z, h₁, hoff z']
      rw [isOpenEmbedding_univBall_zero_quarter.injective h₂]
    · rw [← hu.isOpen_preimage]
      have hW : IsOpen (univBall (0 : ℂ) 4⁻¹ '' (Prod.snd '' U)) :=
        isOpenEmbedding_univBall_zero_quarter.isOpenMap _ (isOpenMap_snd _ hU)
      convert hW.preimage continuous_squareCenterOffset using 1
      ext y
      constructor
      · rintro ⟨⟨⟨⟩, z⟩, hz, hy⟩
        have hy' := eq_squareOfOffset_of_apply_eq hfib (norm_univBall_zero_quarter_lt z) hy.symm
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

/-- The offset from the centre has the same norm at the two ends of a horizontal segment. -/
private theorem norm_squareCenterOffset_right_eq_left (t : I) :
    ‖squareCenterOffset ![1, t]‖ = ‖squareCenterOffset ![0, t]‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

/-- The offset from the centre has the same norm at the two ends of a vertical segment. -/
private theorem norm_squareCenterOffset_top_eq_bottom (s : I) :
    ‖squareCenterOffset ![s, 1]‖ = ‖squareCenterOffset ![s, 0]‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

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
    rw [univBall_zero_quarter_eq_zero_iff.1 (eq_zero_of_signedPow_eq_zero hz)]
    simp
  · set w : ℂ := 0 + ((1 / 2 : ℝ) : ℂ) * ζ
    set a : ℝ := 4⁻¹ * (√(1 + ‖w‖ ^ 2))⁻¹ * (1 / 2)
    have ha : 0 < a := mul_pos (univBall_zero_quarter_scale_pos w) (by norm_num)
    have hw : signedPow n (univBall (0 : ℂ) 4⁻¹ w) =
        ((a ^ n.natAbs : ℝ) : ℂ) * ((ζ ^ n : Circle) : ℂ) := by
      rw [univBall_zero_quarter_apply,
        show ((4⁻¹ * (√(1 + ‖w‖ ^ 2))⁻¹ : ℝ) : ℂ) * w = (a : ℂ) * ζ by
          simp only [w, a, zero_add]; push_cast; ring,
        signedPow_ofReal_mul]
      push_cast
      rfl
    simp only [ContinuousMap.id_apply, ContinuousMap.coe_mk, Complex.UnitDisc.coe_mk]
    rw [hw, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (by positivity), Complex.ofReal_pow,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 ha.ne'))]
    rfl

/-! ### A section with a single zero -/

variable {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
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
  set c : (Fin 2 → I) → Circle := fun y ↦ squareCenterDirection y ^ (-torusClutchingNumber ℂ E u)
  have hc : ContinuousOn c (Cube.boundary (Fin 2)) := continuousOn_squareCenterDirection.zpow _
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
      funext hgdet, squareBoundaryDegree_zpow continuousOn_squareCenterDirection,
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
  exact ⟨Ψ, hΨc, fun y hy v ↦ by rw [hΨ y hy, ContinuousLinearEquiv.trans_apply, hg]⟩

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
  have hGc : Continuous G := (continuous_signedPow n).comp continuous_squareCenterOffset
  have hbdry (y : Fin 2 → I) (hy : y ∈ Cube.boundary (Fin 2)) :
      Ψ y (G y) = τ y ((‖squareCenterOffset y‖ : ℂ) ^ n.natAbs) := by
    rw [hΨ y hy, show G y = _ from signedPow_squareCenterOffset n y]
    congr 1
    rw [mul_left_comm, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one,
      mul_one]
  -- So the section descends to a continuous section over `X`, vanishing only at the centre.
  obtain ⟨s, hs, hsu⟩ := exists_continuous_section_apply_eq hu (fun y y' ↦ (hfib y y').1)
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
      squareCenterTube_apply, univBall_zero_quarter_eq_zero_iff.2 rfl]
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
        simp only [G, P, squareCenterOffset_squareOfOffset
          ((norm_univBall_zero_quarter_lt z).le.trans (by norm_num) :
            ‖univBall (0 : ℂ) 4⁻¹ z‖ ≤ 1 / 2)],
    zeroCharge_signedPow_univBall_zero_quarter]

/-! ### The first Chern class -/

variable [T2Space X] [∀ x, Module ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]

local instance instVectorBundleRealComplexTorusClutching : VectorBundle ℝ ℂ E :=
  VectorBundle.restrictScalars ℝ ℂ ℂ E

/-- **The torus clutching number is the first Chern class.** Let `E` be a complex line bundle over
a Hausdorff torus `X` glued from the square by a quotient map `u` that identifies exactly the
points whose coordinates differ by integers, and let `θ` be a class of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting
to the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation. Then
`c₁(E) = n • c^* θ`, where `n` is the torus clutching number of `E` along `u` and `c : X → ℂ⁺` is
the Pontryagin–Thom collapse of the tube about the centre of the square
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

end TauCeti
