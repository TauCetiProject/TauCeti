/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.Basic
public import TauCeti.LowDimTopology.SeifertFibration
public import TauCeti.Analysis.Normed.Module.Ball.Action
public import TauCeti.Analysis.Complex.RootsOfUnity.Circle

/-!
# Seifert fibrations of the native lens spaces

The diagonal circle action on the unit sphere commutes with the native cyclic lens rotations.
Its descended orbits define a Seifert fibration on every native three-dimensional lens space.
The two charts are the saturated open sets where a sphere coordinate does not vanish. In
disc-and-phase coordinates their quotient transport is `(z, w) ↦ (z w ^ (-e), w ^ m)`; the
condition `e ℓⱼ = ℓᵢ` makes it invariant under exactly the native cyclic rotations. It carries
diagonal fibres onto the existing solid-torus fibres with weights `(1 - e, m)`, and primitive
normalization gives `LensSpace.isSeifertFibration_fiberSetoid` and `LensSpace.isSeifertFibered`.

No global lens-space classification or pending local Seifert classification is used.

## References

* P. Orlik, *Seifert Manifolds*, Lecture Notes in Mathematics 291 (1972), Section 1.5,
  Example 1, p. 8 (the circle action on the sphere).
-/

public section

noncomputable section

open Metric Set Topology

namespace TauCeti
namespace LensSpace

variable (m : ℕ) [NeZero m] (ℓ : Fin 2 → (ZMod m)ˣ)

/-- Native cyclic lens rotations commute with diagonal circle multiplication. -/
theorem lensRotation_circle_smul (a : Multiplicative (ZMod m)) (t : Circle)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensRotation m ℓ a • (t • x) = t • (lensRotation m ℓ a • x) := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  simp [lensRotation_apply, mul_comm, mul_assoc]

/-- Diagonal circle multiplication descended through the native cyclic lens quotient. -/
def circleAction (t : Circle) : LensSpace m ℓ → LensSpace m ℓ :=
  LensSpace.lift m ℓ (fun x ↦ mk m ℓ (t • x)) fun a x ↦ by
    rw [← lensRotation_circle_smul]
    exact mk_lensRotation_smul m ℓ a (t • x)

/-- The descended action agrees with diagonal multiplication on representatives. -/
@[simp]
theorem circleAction_mk (t : Circle) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    circleAction m ℓ t (mk m ℓ x) = mk m ℓ (t • x) :=
  by simp only [circleAction, LensSpace.lift_mk]

/-- The identity circle element acts identically on the lens space. -/
@[simp]
theorem circleAction_one (x : LensSpace m ℓ) : circleAction m ℓ 1 x = x := by
  induction x using LensSpace.inductionOn m ℓ with
  | h x => simp

/-- Multiplication in the circle composes its descended action. -/
theorem circleAction_mul (t s : Circle) (x : LensSpace m ℓ) :
    circleAction m ℓ (t * s) x = circleAction m ℓ t (circleAction m ℓ s x) := by
  induction x using LensSpace.inductionOn m ℓ with
  | h x => simp [mul_smul]

/-- The fibres of the descended diagonal circle action on the native lens space. -/
def fiberSetoid : Setoid (LensSpace m ℓ) where
  r x y := ∃ t : Circle, circleAction m ℓ t x = y
  iseqv :=
    { refl x := ⟨1, circleAction_one m ℓ x⟩
      symm := by
        rintro x y ⟨t, rfl⟩
        refine ⟨t⁻¹, ?_⟩
        rw [← circleAction_mul, inv_mul_cancel, circleAction_one]
      trans := by
        rintro x y z ⟨t, rfl⟩ ⟨s, rfl⟩
        exact ⟨s * t, circleAction_mul m ℓ s t x⟩ }

/-- The defining orbit condition for the native lens-space fibres. -/
theorem fiberSetoid_iff {x y : LensSpace m ℓ} :
    fiberSetoid m ℓ x y ↔ ∃ t : Circle, circleAction m ℓ t x = y :=
  Iff.rfl

/-- The fibre relation on representatives includes exactly diagonal multiplication and the
native cyclic rotations, with the same rotation convention as `mk_eq_mk_iff`. -/
theorem fiberSetoid_mk_iff (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    fiberSetoid m ℓ (mk m ℓ x) (mk m ℓ y) ↔
      ∃ t : Circle, ∃ a : Multiplicative (ZMod m),
        lensRotation m ℓ a y = (t : ℂ) • (x : EuclideanSpace ℂ (Fin 2)) := by
  rw [fiberSetoid_iff]
  simp only [circleAction_mk, mk_eq_mk_iff, Circle.coe_smul_sphere]

/-- The norm of a sphere coordinate is well-defined on the native lens quotient. -/
def coordinateNorm (i : Fin 2) : LensSpace m ℓ → ℝ :=
  LensSpace.lift m ℓ (fun x ↦ ‖(x : EuclideanSpace ℂ (Fin 2)) i‖) fun a x ↦ by
    simp

/-- Coordinate norms are computed on any sphere representative. -/
@[simp]
theorem coordinateNorm_mk (i : Fin 2) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    coordinateNorm m ℓ i (mk m ℓ x) = ‖(x : EuclideanSpace ℂ (Fin 2)) i‖ :=
  by simp only [coordinateNorm, LensSpace.lift_mk]

/-- Coordinate norms are continuous on the native quotient. -/
theorem continuous_coordinateNorm (i : Fin 2) : Continuous (coordinateNorm m ℓ i) := by
  apply (isOpenQuotientMap_mk m ℓ).isQuotientMap.continuous_iff.2
  change Continuous fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
    coordinateNorm m ℓ i (mk m ℓ x)
  simp only [coordinateNorm_mk]
  fun_prop

/-- A circle fibre preserves the norm of every coordinate. -/
@[simp]
theorem coordinateNorm_circleAction (i : Fin 2) (t : Circle) (x : LensSpace m ℓ) :
    coordinateNorm m ℓ i (circleAction m ℓ t x) = coordinateNorm m ℓ i x := by
  induction x using LensSpace.inductionOn m ℓ with
  | h x => simp

/-- Every point has a nonzero coordinate, including points on the common Heegaard boundary. -/
theorem exists_coordinateNorm_ne_zero (x : LensSpace m ℓ) :
    ∃ i : Fin 2, coordinateNorm m ℓ i x ≠ 0 := by
  induction x using LensSpace.inductionOn m ℓ with
  | h x =>
    by_contra! h
    have hx : (x : EuclideanSpace ℂ (Fin 2)) = 0 :=
      PiLp.ext fun i ↦ norm_eq_zero.1 (by simpa using h i)
    simpa [hx] using (mem_sphere_zero_iff_norm.1 x.property)

/-- The open coordinate patch where the chosen sphere coordinate does not vanish. -/
def coordinatePatch (i : Fin 2) : Set (LensSpace m ℓ) :=
  {x | coordinateNorm m ℓ i x ≠ 0}

/-- Each nonzero-coordinate patch is open in the native lens quotient. -/
theorem isOpen_coordinatePatch (i : Fin 2) : IsOpen (coordinatePatch m ℓ i) := by
  change IsOpen (coordinateNorm m ℓ i ⁻¹' ({0} : Set ℝ)ᶜ)
  exact isClosed_singleton.isOpen_compl.preimage (continuous_coordinateNorm m ℓ i)

/-- A nonzero-coordinate patch contains every fibre meeting it. -/
theorem coordinatePatch_saturated (i : Fin 2) {x y : LensSpace m ℓ}
    (hx : x ∈ coordinatePatch m ℓ i) (hxy : fiberSetoid m ℓ x y) :
    y ∈ coordinatePatch m ℓ i := by
  obtain ⟨t, rfl⟩ := (fiberSetoid_iff m ℓ).1 hxy
  simpa [coordinatePatch] using hx

/-- The two open coordinate patches cover the entire native lens space. -/
theorem exists_mem_coordinatePatch (x : LensSpace m ℓ) :
    ∃ i : Fin 2, x ∈ coordinatePatch m ℓ i :=
  exists_coordinateNorm_ne_zero m ℓ x

/-- The positive phase of a complex coordinate. Its value at zero is irrelevant to the charts. -/
private def phase (z : ℂ) : Circle := (Circle.exp (-Complex.arg z))⁻¹

/-- Multiplying the phase by the norm recovers every nonzero complex coordinate. -/
private theorem phase_mul_norm (z : ℂ) : (phase z : ℂ) * ‖z‖ = z := by
  have h := Circle.exp_neg_arg_mul_self z
  calc
    (phase z : ℂ) * ‖z‖ = (phase z : ℂ) * ((Circle.exp (-Complex.arg z) : ℂ) * z) :=
      congrArg ((phase z : ℂ) * ·) h.symm
    _ = z := by simp [phase]

/-- The phase has the expected quotient formula away from zero. -/
private theorem coe_phase {z : ℂ} (hz : z ≠ 0) : (phase z : ℂ) = z / ‖z‖ :=
  (eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))).2 (phase_mul_norm z)

/-- The positive phase is continuous wherever its coordinate is nonzero. -/
private theorem continuousAt_phase {z : ℂ} (hz : z ≠ 0) : ContinuousAt phase z :=
  (Circle.continuousAt_exp_neg_arg hz).inv

/-- Circle multiplication rotates the positive phase by the same circle element. -/
private theorem phase_circle_mul (t : Circle) {z : ℂ} (hz : z ≠ 0) :
    phase ((t : ℂ) * z) = t * phase z := by
  apply Circle.coe_injective
  rw [coe_phase (mul_ne_zero (Circle.coe_ne_zero t) hz), Circle.coe_mul, coe_phase hz,
    norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]

/-- On a nonzero-coordinate sphere patch, the opposite coordinate lies in the open unit disc. -/
private theorem sphere_opposite_norm_lt_one (j : Fin 2)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hj : (x : EuclideanSpace ℂ (Fin 2)) j ≠ 0) :
    ‖(x : EuclideanSpace ℂ (Fin 2)) j.rev‖ < 1 := by
  have h : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 +
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 = 1 := by
    simpa [Fin.sum_univ_two, norm_eq_of_mem_sphere] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℂ) (x : EuclideanSpace ℂ (Fin 2))).symm
  have hp := norm_pos_iff.2 hj
  fin_cases j
  · change ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ < 1
    change 0 < ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ at hp
    nlinarith [sq_pos_of_pos hp, norm_nonneg ((x : EuclideanSpace ℂ (Fin 2)) 1)]
  · change ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ < 1
    change 0 < ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ at hp
    nlinarith [sq_pos_of_pos hp, norm_nonneg ((x : EuclideanSpace ℂ (Fin 2)) 0)]

/-- The vector with transverse coordinate `u` and nonzero core coordinate of phase `w`. -/
private def spherePatchVector (j : Fin 2) (u : ball (0 : ℂ) 1) (w : Circle) :
    EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun k ↦ if k = j then (√(1 - ‖(u : ℂ)‖ ^ 2) : ℂ) * w else u

/-- The core radius in the open disc is strictly positive. -/
private theorem spherePatch_radius_pos (u : ball (0 : ℂ) 1) : 0 < √(1 - ‖(u : ℂ)‖ ^ 2) := by
  have hu := mem_ball_zero_iff.1 u.property
  apply Real.sqrt_pos.2
  nlinarith [norm_nonneg (u : ℂ)]

/-- The disc-and-phase inverse vector lies on the unit sphere. -/
private theorem spherePatchVector_mem (j : Fin 2) (u : ball (0 : ℂ) 1) (w : Circle) :
    spherePatchVector j u w ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    PiLp.norm_sq_eq_of_L2]
  have hu := (spherePatch_radius_pos u).le
  have hs := Real.sq_sqrt (show 0 ≤ 1 - ‖(u : ℂ)‖ ^ 2 by
    have h := mem_ball_zero_iff.1 u.property
    nlinarith [norm_nonneg (u : ℂ)])
  fin_cases j <;>
    simp [Fin.sum_univ_two, spherePatchVector, Complex.norm_real,
      Real.norm_of_nonneg hu] <;> linarith

/-- The core coordinate of the inverse chart never vanishes on the open disc. -/
private theorem spherePatchVector_core_ne_zero (j : Fin 2) (u : ball (0 : ℂ) 1) (w : Circle) :
    spherePatchVector j u w j ≠ 0 := by
  simp only [spherePatchVector, PiLp.toLp_apply]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (spherePatch_radius_pos u).ne')
    (Circle.coe_ne_zero w)

/-- The transverse coordinate of the inverse sphere chart. -/
@[simp]
private theorem spherePatchVector_apply_opposite (j : Fin 2) (u : ball (0 : ℂ) 1) (w : Circle) :
    spherePatchVector j u w j.rev = u := by
  fin_cases j <;> simp [spherePatchVector]

/-- The nonzero core coordinate of the inverse sphere chart. -/
@[simp]
private theorem spherePatchVector_apply_core (j : Fin 2) (u : ball (0 : ℂ) 1) (w : Circle) :
    spherePatchVector j u w j = (√(1 - ‖(u : ℂ)‖ ^ 2) : ℂ) * w := by
  simp [spherePatchVector]

/-- A positive real rescaling does not change the phase of a circle element. -/
private theorem phase_positive_mul (r : ℝ) (hr : 0 < r) (w : Circle) :
    phase ((r : ℂ) * w) = w := by
  apply Circle.coe_injective
  rw [coe_phase (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero w)),
    norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact mul_div_cancel_left₀ (w : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')

/-- The inverse sphere chart recovers its prescribed phase. -/
@[simp]
private theorem phase_spherePatchVector_core (j : Fin 2) (u : ball (0 : ℂ) 1) (w : Circle) :
    phase (spherePatchVector j u w j) = w := by
  rw [spherePatchVector_apply_core]
  exact phase_positive_mul _ (spherePatch_radius_pos u) w

/-- The sphere equation determines the core radius from its opposite coordinate. -/
private theorem spherePatch_radius_eq_norm (j : Fin 2)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    √(1 - ‖(x : EuclideanSpace ℂ (Fin 2)) j.rev‖ ^ 2) =
      ‖(x : EuclideanSpace ℂ (Fin 2)) j‖ := by
  have h : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 +
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 = 1 := by
    simpa [Fin.sum_univ_two, norm_eq_of_mem_sphere] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℂ) (x : EuclideanSpace ℂ (Fin 2))).symm
  have he : 1 - ‖(x : EuclideanSpace ℂ (Fin 2)) j.rev‖ ^ 2 =
      ‖(x : EuclideanSpace ℂ (Fin 2)) j‖ ^ 2 := by
    fin_cases j
    · change 1 - ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 =
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2
      linarith
    · change 1 - ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 =
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2
      linarith
  rw [he, Real.sqrt_sq (norm_nonneg _)]

/-- The open sphere patch is parametrized by its opposite coordinate and the phase of its core.
Unlike the closed Heegaard pieces, these patches include every equal-norm boundary point. -/
private def spherePatchHomeomorph (j : Fin 2) :
    {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) j ≠ 0} ≃ₜ ball (0 : ℂ) 1 × Circle where
  toFun x := (⟨(x.val : EuclideanSpace ℂ (Fin 2)) j.rev,
    mem_ball_zero_iff.2 (sphere_opposite_norm_lt_one j x.val x.property)⟩,
    phase ((x.val : EuclideanSpace ℂ (Fin 2)) j))
  invFun x := ⟨⟨spherePatchVector j x.1 x.2, spherePatchVector_mem j x.1 x.2⟩,
    spherePatchVector_core_ne_zero j x.1 x.2⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply PiLp.ext
    intro k
    change (if k = j then _ else _) = (x.val : EuclideanSpace ℂ (Fin 2)) k
    by_cases hk : k = j
    · subst k
      simp only [ite_true, spherePatch_radius_eq_norm]
      exact (mul_comm _ _).trans (phase_mul_norm _)
    · have hkrev : k = j.rev := by fin_cases j <;> fin_cases k <;> simp_all
      rw [ite_eq_right hk, hkrev]
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      fin_cases j <;> simp [spherePatchVector]
    · change phase (spherePatchVector j x.1 x.2 j) = x.2
      simp only [spherePatchVector, PiLp.toLp_apply]
      exact phase_positive_mul _ (spherePatch_radius_pos x.1) x.2
  continuous_toFun := by
    apply Continuous.prodMk
    · fun_prop
    · apply continuous_iff_continuousAt.2
      intro x
      change ContinuousAt (phase ∘ fun y : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
        (x : EuclideanSpace ℂ (Fin 2)) j ≠ 0} ↦
        (y.val : EuclideanSpace ℂ (Fin 2)) j) x
      apply ContinuousAt.comp
      · exact continuousAt_phase x.property
      · fun_prop
  continuous_invFun := by
    unfold spherePatchVector
    have hc (k : Fin 2) : Continuous fun x : ball (0 : ℂ) 1 × Circle ↦
        if k = j then (√(1 - ‖(x.1 : ℂ)‖ ^ 2) : ℂ) * x.2 else (x.1 : ℂ) := by
      split_ifs <;> fun_prop
    fun_prop

/-- The interior of the model solid torus is saturated under every model fibre relation. -/
private theorem modelInterior_saturated (p q : ℤ) {x y : SolidTorus}
    (hx : ‖(x.1 : ℂ)‖ < 1) (hxy : SolidTorus.fiberSetoid p q x y) :
    ‖(y.1 : ℂ)‖ < 1 := by
  obtain ⟨t, ht, -⟩ := SolidTorus.fiberSetoid_iff.1 hxy
  rw [← ht, norm_mul, Circle.norm_coe, one_mul]
  exact hx

/-- The native quotient map restricted to the open sphere coordinate patch. -/
private def sphereToLensPatch (j : Fin 2)
    (x : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) j ≠ 0}) : coordinatePatch m ℓ j :=
  ⟨mk m ℓ x.val, by simpa [coordinatePatch] using norm_ne_zero_iff.2 x.property⟩

/-- Restricting the native open quotient to a saturated coordinate patch preserves its quotient
topology. -/
private theorem isOpenQuotientMap_sphereToLensPatch (j : Fin 2) :
    IsOpenQuotientMap (sphereToLensPatch m ℓ j) := by
  have he : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      (x : EuclideanSpace ℂ (Fin 2)) j ≠ 0} =
      mk m ℓ ⁻¹' coordinatePatch m ℓ j := by
    ext x
    simp [coordinatePatch]
  have h := ((isOpenQuotientMap_mk m ℓ).restrictPreimage (coordinatePatch m ℓ j)).comp
    (Homeomorph.setCongr he).isOpenQuotientMap
  convert h using 1
  rfl

/-- The native quotient expressed in disc-and-phase coordinates. -/
private def discToLensPatch (j : Fin 2) : ball (0 : ℂ) 1 × Circle → coordinatePatch m ℓ j :=
  sphereToLensPatch m ℓ j ∘ (spherePatchHomeomorph j).symm

/-- The disc-and-phase parametrization is an open quotient onto the native lens patch. -/
private theorem isOpenQuotientMap_discToLensPatch (j : Fin 2) :
    IsOpenQuotientMap (discToLensPatch m ℓ j) :=
  (isOpenQuotientMap_sphereToLensPatch m ℓ j).comp
    (spherePatchHomeomorph j).symm.isOpenQuotientMap

/-- The disc-and-phase quotient has the same representative as the inverse sphere chart. -/
private theorem discToLensPatch_coe (j : Fin 2) (x : ball (0 : ℂ) 1 × Circle) :
    (discToLensPatch m ℓ j x : LensSpace m ℓ) =
      mk m ℓ ⟨spherePatchVector j x.1 x.2, spherePatchVector_mem j x.1 x.2⟩ := by
  simp only [discToLensPatch, Function.comp_apply, sphereToLensPatch, spherePatchHomeomorph]
  rfl

/-- Equality in the native quotient is exactly the weighted cyclic rotation of the disc and phase.
The units are used in the reverse direction of the power-quotient comparison below. -/
private theorem discToLensPatch_eq_iff (j : Fin 2) (x y : ball (0 : ℂ) 1 × Circle) :
    discToLensPatch m ℓ j x = discToLensPatch m ℓ j y ↔
      ∃ a : Multiplicative (ZMod m),
        (x.1 : ℂ) = ZMod.toCircle ((ℓ j.rev : ZMod m) * a.toAdd) * (y.1 : ℂ) ∧
        x.2 = ZMod.toCircle ((ℓ j : ZMod m) * a.toAdd) * y.2 := by
  rw [Subtype.ext_iff, discToLensPatch_coe, discToLensPatch_coe, mk_eq_mk_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_, ?_⟩
    · have hd := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z j.rev) ha
      simpa [lensRotation_apply] using hd.symm
    · have hw := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ phase (z j)) ha
      simpa only [lensRotation_apply, phase_circle_mul _
        (spherePatchVector_core_ne_zero j y.1 y.2), phase_spherePatchVector_core] using hw.symm
  · rintro ⟨a, hd, hw⟩
    have hn : ‖(x.1 : ℂ)‖ = ‖(y.1 : ℂ)‖ := by
      rw [hd, norm_mul, Circle.norm_coe, one_mul]
    refine ⟨a, PiLp.ext fun k ↦ ?_⟩
    by_cases hk : k = j
    · subst k
      simp only [lensRotation_apply, spherePatchVector_apply_core, hn, hw, Circle.coe_mul]
      ring
    · have hkrev : k = j.rev := by fin_cases j <;> fin_cases k <;> simp_all
      rw [hkrev]
      simpa only [lensRotation_apply, spherePatchVector_apply_opposite] using hd.symm

section OpenTransport

omit [NeZero m]

/-- Untwisting the open transverse disc is a homeomorphism, with no condition at its core. -/
private def untwistDisc (e : ℤ) : ball (0 : ℂ) 1 × Circle ≃ₜ ball (0 : ℂ) 1 × Circle where
  toFun x := (⟨(x.1 : ℂ) * (x.2 ^ (-e) : Circle), by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one]
    exact mem_ball_zero_iff.1 x.1.property⟩, x.2)
  invFun x := (⟨(x.1 : ℂ) * (x.2 ^ e : Circle), by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one]
    exact mem_ball_zero_iff.1 x.1.property⟩, x.2)
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      simp
    · rfl
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      simp
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The open coordinate transport is untwisting followed by the core power quotient. -/
private def openCoordinateTransport (e : ℤ) : ball (0 : ℂ) 1 × Circle → ball (0 : ℂ) 1 × Circle :=
  Prod.map id (fun w ↦ w ^ m) ∘ untwistDisc e

/-- The open transport computes the same untwist and core power as the closed model. -/
private theorem openCoordinateTransport_apply (e : ℤ) (x : ball (0 : ℂ) 1 × Circle) :
    openCoordinateTransport m e x =
      (⟨(x.1 : ℂ) * (x.2 ^ (-e) : Circle), by
        rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one]
        exact mem_ball_zero_iff.1 x.1.property⟩, x.2 ^ m) := by
  simp only [openCoordinateTransport, Function.comp_apply, untwistDisc]
  rfl

/-- The open transport inherits the open quotient topology of the circle power map. -/
private theorem isOpenQuotientMap_openCoordinateTransport [NeZero m] (e : ℤ) :
    IsOpenQuotientMap (openCoordinateTransport m e) :=
  ((Homeomorph.refl (ball (0 : ℂ) 1)).isOpenQuotientMap.prodMap
    (Circle.isQuotientCoveringMap_npow m).isOpenQuotientMap).comp
      (untwistDisc e).isOpenQuotientMap

end OpenTransport

/-- Every native cyclic identification is identified by the open coordinate transport. -/
private theorem openCoordinateTransport_eq_of_discToLensPatch_eq {j : Fin 2} {e : ℤ}
    (he : (e : ZMod m) * ℓ j = ℓ j.rev) {x y : ball (0 : ℂ) 1 × Circle}
    (hxy : discToLensPatch m ℓ j x = discToLensPatch m ℓ j y) :
    openCoordinateTransport m e x = openCoordinateTransport m e y := by
  obtain ⟨a, hd, hw⟩ := (discToLensPatch_eq_iff m ℓ j x y).1 hxy
  have hp : ZMod.toCircle ((ℓ j : ZMod m) * a.toAdd) ^ e =
      ZMod.toCircle ((ℓ j.rev : ZMod m) * a.toAdd) := by
    rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, ← mul_assoc, he]
  rw [openCoordinateTransport_apply, openCoordinateTransport_apply]
  apply Prod.ext
  · apply Subtype.ext
    simp [hd, hw, mul_zpow, ← hp, mul_comm, mul_left_comm]
  · simp [hw, mul_pow, ZMod.toCircle_pow_eq_one]

/-- The core power equality supplies a native cyclic rotation, because the chosen weight is a unit. -/
private theorem exists_rotation_of_core_pow_eq (j : Fin 2) {w v : Circle} (h : w ^ m = v ^ m) :
    ∃ a : Multiplicative (ZMod m),
      ZMod.toCircle ((ℓ j : ZMod m) * a.toAdd) = w * v⁻¹ := by
  obtain ⟨b, hb⟩ := ZMod.exists_toCircle_eq_of_pow_eq_one (n := m) (ζ := w * v⁻¹)
    (by rw [mul_pow, inv_pow, h, mul_inv_cancel])
  refine ⟨Multiplicative.ofAdd (((ℓ j)⁻¹ : (ZMod m)ˣ) * b), ?_⟩
  change ZMod.toCircle ((ℓ j : ZMod m) * ((((ℓ j)⁻¹ : (ZMod m)ˣ) : ZMod m) * b)) = w * v⁻¹
  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_mul, hb]

/-- Conversely, equality of the open transports is a native cyclic identification. -/
private theorem discToLensPatch_eq_of_openCoordinateTransport_eq {j : Fin 2} {e : ℤ}
    (he : (e : ZMod m) * ℓ j = ℓ j.rev) {x y : ball (0 : ℂ) 1 × Circle}
    (hxy : openCoordinateTransport m e x = openCoordinateTransport m e y) :
    discToLensPatch m ℓ j x = discToLensPatch m ℓ j y := by
  have hw : x.2 ^ m = y.2 ^ m := by
    simpa only [openCoordinateTransport_apply] using congrArg Prod.snd hxy
  obtain ⟨a, ha⟩ := exists_rotation_of_core_pow_eq m ℓ j hw
  have hcore : x.2 = ZMod.toCircle ((ℓ j : ZMod m) * a.toAdd) * y.2 := by
    rw [ha, inv_mul_cancel_right]
  have hp : ZMod.toCircle ((ℓ j : ZMod m) * a.toAdd) ^ e =
      ZMod.toCircle ((ℓ j.rev : ZMod m) * a.toAdd) := by
    rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, ← mul_assoc, he]
  refine (discToLensPatch_eq_iff m ℓ j x y).2 ⟨a, ?_, hcore⟩
  have hd := congrArg (fun z : ball (0 : ℂ) 1 × Circle ↦ (z.1 : ℂ)) hxy
  simp only [openCoordinateTransport_apply, hcore, mul_zpow, Circle.coe_mul] at hd
  have hd' : (x.1 : ℂ) * (ZMod.toCircle ((ℓ j : ZMod m) * a.toAdd) ^ (-e) : Circle) =
      (y.1 : ℂ) := by
    apply mul_right_cancel₀ (Circle.coe_ne_zero (y.2 ^ (-e)))
    simpa only [mul_assoc] using hd
  calc
    (x.1 : ℂ) = ((x.1 : ℂ) * (ZMod.toCircle ((ℓ j : ZMod m) * a.toAdd) ^ (-e) : Circle)) *
        (ZMod.toCircle ((ℓ j : ZMod m) * a.toAdd) ^ e : Circle) := by simp
    _ = (y.1 : ℂ) * (ZMod.toCircle ((ℓ j.rev : ZMod m) * a.toAdd) : Circle) := by rw [hd', hp]
    _ = _ := mul_comm _ _

/-- The native disc-and-phase quotient bundled for quotient descent. This named continuous map
also keeps the quotient-lift computation lemmas from repeatedly unfolding the sphere chart. -/
private def discToLensPatchMap (j : Fin 2) : C(ball (0 : ℂ) 1 × Circle, coordinatePatch m ℓ j) :=
  ⟨discToLensPatch m ℓ j, (isOpenQuotientMap_discToLensPatch m ℓ j).continuous⟩

/-- The open transport bundled as a continuous map for quotient descent. -/
omit [NeZero m] in
private def openCoordinateTransportMap (e : ℤ) : C(ball (0 : ℂ) 1 × Circle, ball (0 : ℂ) 1 × Circle) :=
  ⟨openCoordinateTransport m e, by unfold openCoordinateTransport; fun_prop⟩

/-- The bundled native quotient has the quotient topology. -/
private theorem isQuotientMap_discToLensPatchMap (j : Fin 2) :
    IsQuotientMap (discToLensPatchMap m ℓ j) :=
  (isOpenQuotientMap_discToLensPatch m ℓ j).isQuotientMap

/-- The bundled core transport has the quotient topology. -/
private theorem isQuotientMap_openCoordinateTransportMap (e : ℤ) :
    IsQuotientMap (openCoordinateTransportMap m e) :=
  (isOpenQuotientMap_openCoordinateTransport m e).isQuotientMap

/-- The coordinate transport descends continuously through exactly the native quotient. -/
private def lensPatchCoordinate {j : Fin 2} {e : ℤ} (he : (e : ZMod m) * ℓ j = ℓ j.rev) :
    C(coordinatePatch m ℓ j, ball (0 : ℂ) 1 × Circle) :=
  (isQuotientMap_discToLensPatchMap m ℓ j).lift
    (openCoordinateTransportMap m e)
    fun _ _ h ↦ openCoordinateTransport_eq_of_discToLensPatch_eq m ℓ he h

/-- The inverse chart descends through the core power quotient, without choosing a continuous root. -/
private def lensPatchInverse {j : Fin 2} {e : ℤ} (he : (e : ZMod m) * ℓ j = ℓ j.rev) :
    C(ball (0 : ℂ) 1 × Circle, coordinatePatch m ℓ j) :=
  (isQuotientMap_openCoordinateTransportMap m e).lift
    (discToLensPatchMap m ℓ j)
    fun _ _ h ↦ discToLensPatch_eq_of_openCoordinateTransport_eq m ℓ he h

/-- Computing the descended chart on a disc-and-phase representative gives the marked transport. -/
private theorem lensPatchCoordinate_discToLensPatch {j : Fin 2} {e : ℤ}
    (he : (e : ZMod m) * ℓ j = ℓ j.rev) (x : ball (0 : ℂ) 1 × Circle) :
    lensPatchCoordinate m ℓ he (discToLensPatch m ℓ j x) = openCoordinateTransport m e x := by
  unfold lensPatchCoordinate
  exact DFunLike.congr_fun ((isQuotientMap_discToLensPatchMap m ℓ j).lift_comp
    (openCoordinateTransportMap m e)
    fun _ _ h ↦ openCoordinateTransport_eq_of_discToLensPatch_eq m ℓ he h) x

/-- Computing the inverse chart on a power-cover representative gives the native quotient. -/
private theorem lensPatchInverse_openCoordinateTransport {j : Fin 2} {e : ℤ}
    (he : (e : ZMod m) * ℓ j = ℓ j.rev) (x : ball (0 : ℂ) 1 × Circle) :
    lensPatchInverse m ℓ he (openCoordinateTransport m e x) = discToLensPatch m ℓ j x := by
  unfold lensPatchInverse
  exact DFunLike.congr_fun ((isQuotientMap_openCoordinateTransportMap m e).lift_comp
    (discToLensPatchMap m ℓ j)
    fun _ _ h ↦ discToLensPatch_eq_of_openCoordinateTransport_eq m ℓ he h) x

/-- Each native nonzero-coordinate patch is homeomorphic to the open solid torus. -/
private def lensPatchHomeomorph {j : Fin 2} {e : ℤ} (he : (e : ZMod m) * ℓ j = ℓ j.rev) :
    coordinatePatch m ℓ j ≃ₜ ball (0 : ℂ) 1 × Circle where
  toFun := lensPatchCoordinate m ℓ he
  invFun := lensPatchInverse m ℓ he
  left_inv x := by
    obtain ⟨x, rfl⟩ := (isOpenQuotientMap_discToLensPatch m ℓ j).surjective x
    rw [lensPatchCoordinate_discToLensPatch, lensPatchInverse_openCoordinateTransport]
  right_inv x := by
    obtain ⟨x, rfl⟩ := (isOpenQuotientMap_openCoordinateTransport m e).surjective x
    rw [lensPatchInverse_openCoordinateTransport, lensPatchCoordinate_discToLensPatch]
  continuous_toFun := (lensPatchCoordinate m ℓ he).continuous
  continuous_invFun := (lensPatchInverse m ℓ he).continuous

/-- The open solid torus included in the existing closed model. -/
private def modelInteriorInclusion : ball (0 : ℂ) 1 × Circle → SolidTorus :=
  Prod.map (Set.inclusion ball_subset_closedBall) id

/-- The open-solid-torus inclusion is an open embedding in the existing model. -/
private theorem isOpenEmbedding_modelInteriorInclusion : IsOpenEmbedding modelInteriorInclusion :=
  (IsOpenEmbedding.inclusion _ (isOpen_ball.preimage continuous_subtypeVal)).prodMap
    (Homeomorph.refl Circle).isOpenEmbedding

/-- The inclusion has exactly the model's open interior as its image. -/
private theorem range_modelInteriorInclusion :
    Set.range modelInteriorInclusion = {x : SolidTorus | ‖(x.1 : ℂ)‖ < 1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact mem_ball_zero_iff.1 y.1.property
  · intro hx
    exact ⟨(⟨x.1.val, mem_ball_zero_iff.2 hx⟩, x.2), rfl⟩

private instance (j : Fin 2) : Nonempty (coordinatePatch m ℓ j) :=
  ⟨discToLensPatch m ℓ j (⟨0, mem_ball_zero_iff.2 (by simp)⟩, 1)⟩

/-- The native coordinate patch, regarded as an open embedding in the lens space. -/
private def lensPatchInclusion (j : Fin 2) :
    OpenPartialHomeomorph (coordinatePatch m ℓ j) (LensSpace m ℓ) :=
  (isOpen_coordinatePatch m ℓ j).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val

/-- A native lens-space chart onto the open interior of the model solid torus. -/
def seifertChart {j : Fin 2} {e : ℤ} (he : (e : ZMod m) * ℓ j = ℓ j.rev) :
    OpenPartialHomeomorph (LensSpace m ℓ) SolidTorus :=
  ((lensPatchInclusion m ℓ j).symm.trans (lensPatchHomeomorph m ℓ he).toOpenPartialHomeomorph).trans
    (isOpenEmbedding_modelInteriorInclusion.toOpenPartialHomeomorph modelInteriorInclusion)

/-- The source of the chart is the entire native nonzero-coordinate patch. -/
theorem seifertChart_source {j : Fin 2} {e : ℤ} (he : (e : ZMod m) * ℓ j = ℓ j.rev) :
    (seifertChart m ℓ he).source = coordinatePatch m ℓ j := by
  simp [seifertChart, lensPatchInclusion]

/-- The target of the chart is the full open interior of the model solid torus. -/
theorem seifertChart_target {j : Fin 2} {e : ℤ} (he : (e : ZMod m) * ℓ j = ℓ j.rev) :
    (seifertChart m ℓ he).target = {x : SolidTorus | ‖(x.1 : ℂ)‖ < 1} := by
  simp [seifertChart, lensPatchInclusion, range_modelInteriorInclusion]

/-- On its source the partial chart computes the patch homeomorphism and model inclusion. -/
private theorem seifertChart_apply {j : Fin 2} {e : ℤ} (he : (e : ZMod m) * ℓ j = ℓ j.rev)
    (x : coordinatePatch m ℓ j) :
    seifertChart m ℓ he x.val = modelInteriorInclusion (lensPatchHomeomorph m ℓ he x) := by
  have hx : x.val ∈ (lensPatchInclusion m ℓ j).target := by simp [lensPatchInclusion]
  have hsymm : (lensPatchInclusion m ℓ j).symm x.val = x := by
    apply (lensPatchInclusion m ℓ j).injOn
    · exact (lensPatchInclusion m ℓ j).map_target hx
    · simp [lensPatchInclusion]
    · simp [lensPatchInclusion]
  simp only [seifertChart, OpenPartialHomeomorph.trans_apply, hsymm,
    Homeomorph.toOpenPartialHomeomorph_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply]

section DiagonalDisc

omit [NeZero m]

/-- Diagonal sphere multiplication in the open disc-and-phase coordinates. -/
private def diagonalDisc (t : Circle) (x : ball (0 : ℂ) 1 × Circle) : ball (0 : ℂ) 1 × Circle :=
  (⟨(t : ℂ) * (x.1 : ℂ), by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_ball_zero_iff.1 x.1.property⟩, t * x.2)

/-- The open transport sends diagonal multiplication to the transverse model weight `1 - e`. -/
private theorem openCoordinateTransport_diagonalDisc_fst (e : ℤ) (t : Circle)
    (x : ball (0 : ℂ) 1 × Circle) :
    ((openCoordinateTransport m e (diagonalDisc t x)).1 : ℂ) =
      (t ^ (1 - e) : Circle) * ((openCoordinateTransport m e x).1 : ℂ) := by
  simp only [openCoordinateTransport_apply, diagonalDisc, mul_zpow, Circle.coe_mul,
    zpow_sub, zpow_one, zpow_neg, Circle.coe_inv]
  ring

/-- The open transport sends diagonal multiplication to the core model weight `m`. -/
private theorem openCoordinateTransport_diagonalDisc_snd (e : ℤ) (t : Circle)
    (x : ball (0 : ℂ) 1 × Circle) :
    (openCoordinateTransport m e (diagonalDisc t x)).2 =
      t ^ (m : ℤ) * (openCoordinateTransport m e x).2 := by
  simp [openCoordinateTransport_apply, diagonalDisc, mul_pow]

/-- A model fibre is exactly a transported diagonal orbit; this is a two-way relation statement. -/
private theorem modelFiber_iff_openTransport (e : ℤ) (x y : ball (0 : ℂ) 1 × Circle) :
    SolidTorus.fiberSetoid (1 - e) m
      (modelInteriorInclusion (openCoordinateTransport m e x))
      (modelInteriorInclusion (openCoordinateTransport m e y)) ↔
      ∃ t : Circle, openCoordinateTransport m e (diagonalDisc t x) =
        openCoordinateTransport m e y := by
  rw [SolidTorus.fiberSetoid_iff]
  constructor
  · rintro ⟨t, hd, hw⟩
    refine ⟨t, Prod.ext (Subtype.ext ?_) ?_⟩
    · rw [openCoordinateTransport_diagonalDisc_fst]
      exact hd
    · rw [openCoordinateTransport_diagonalDisc_snd]
      exact hw
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_, ?_⟩
    · have hd := congrArg (fun z : ball (0 : ℂ) 1 × Circle ↦ (z.1 : ℂ)) ht
      rwa [openCoordinateTransport_diagonalDisc_fst] at hd
    · have hw := congrArg Prod.snd ht
      rwa [openCoordinateTransport_diagonalDisc_snd] at hw

end DiagonalDisc

/-- Disc-and-phase diagonal multiplication represents the actual descended circle action. -/
private theorem discToLensPatch_diagonalDisc (j : Fin 2) (t : Circle)
    (x : ball (0 : ℂ) 1 × Circle) :
    (discToLensPatch m ℓ j (diagonalDisc t x) : LensSpace m ℓ) =
      circleAction m ℓ t (discToLensPatch m ℓ j x) := by
  rw [discToLensPatch_coe, discToLensPatch_coe, circleAction_mk]
  congr 1
  apply Subtype.ext
  apply PiLp.ext
  intro k
  simp only [Circle.coe_smul_sphere, PiLp.smul_apply, smul_eq_mul]
  by_cases hk : k = j
  · subst k
    simp only [spherePatchVector_apply_core, diagonalDisc, norm_mul, Circle.norm_coe,
      one_mul, Circle.coe_mul]
    ring
  · have hkrev : k = j.rev := by fin_cases j <;> fin_cases k <;> simp_all
    simp [hkrev, diagonalDisc]

/-- The patch homeomorphism carries exactly the native fibres to the existing model fibres. -/
private theorem lensPatchHomeomorph_rel_iff {j : Fin 2} {e : ℤ}
    (he : (e : ZMod m) * ℓ j = ℓ j.rev) (x y : coordinatePatch m ℓ j) :
    fiberSetoid m ℓ x.val y.val ↔ SolidTorus.fiberSetoid (1 - e) m
      (modelInteriorInclusion (lensPatchHomeomorph m ℓ he x))
      (modelInteriorInclusion (lensPatchHomeomorph m ℓ he y)) := by
  obtain ⟨x, rfl⟩ := (isOpenQuotientMap_discToLensPatch m ℓ j).surjective x
  obtain ⟨y, rfl⟩ := (isOpenQuotientMap_discToLensPatch m ℓ j).surjective y
  change fiberSetoid m ℓ _ _ ↔ SolidTorus.fiberSetoid (1 - e) m
    (modelInteriorInclusion (lensPatchCoordinate m ℓ he (discToLensPatch m ℓ j x)))
    (modelInteriorInclusion (lensPatchCoordinate m ℓ he (discToLensPatch m ℓ j y)))
  rw [lensPatchCoordinate_discToLensPatch, lensPatchCoordinate_discToLensPatch,
    modelFiber_iff_openTransport, fiberSetoid_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, openCoordinateTransport_eq_of_discToLensPatch_eq m ℓ he ?_⟩
    apply Subtype.ext
    exact (discToLensPatch_diagonalDisc m ℓ j t x).trans ht
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← discToLensPatch_diagonalDisc]
    exact congrArg Subtype.val (discToLensPatch_eq_of_openCoordinateTransport_eq m ℓ he ht)

/-- The two native open charts are Seifert charts with the marked integral weights `(1 - e, m)`. -/
theorem isSeifertChart_seifertChart {j : Fin 2} {e : ℤ}
    (he : (e : ZMod m) * ℓ j = ℓ j.rev) :
    IsSeifertChart (fiberSetoid m ℓ) (1 - e) m (seifertChart m ℓ he) where
  source_saturated x hx y hxy := by
    rw [seifertChart_source] at hx ⊢
    exact coordinatePatch_saturated m ℓ j hx hxy
  target_saturated x hx y hxy := by
    rw [seifertChart_target] at hx ⊢
    exact modelInterior_saturated (1 - e) m hx hxy
  rel_iff x hx y hy := by
    rw [seifertChart_source] at hx hy
    rw [seifertChart_apply m ℓ he ⟨x, hx⟩, seifertChart_apply m ℓ he ⟨y, hy⟩]
    exact lensPatchHomeomorph_rel_iff m ℓ he ⟨x, hx⟩ ⟨y, hy⟩

/-- The natural residue of the ratio of weights, regarded as an integral twist. -/
def chartExponent (j : Fin 2) : ℤ :=
  (((ℓ j.rev * (ℓ j)⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℤ)

/-- The integral chart exponent agrees with multiplication by the native residue weights. -/
theorem chartExponent_spec (j : Fin 2) :
    (chartExponent m ℓ j : ZMod m) * ℓ j = ℓ j.rev := by
  simp [chartExponent, ← Units.val_mul, mul_assoc]

/-- The actual descended diagonal fibres form a Seifert fibration on every native lens space.
The two nonzero-coordinate charts cover the whole carrier, and division by the common factor
of their model weights supplies the positive primitive local models required by the predicate. -/
theorem isSeifertFibration_fiberSetoid : IsSeifertFibration (fiberSetoid m ℓ) := by
  rw [isSeifertFibration_iff]
  intro x
  obtain ⟨j, hx⟩ := exists_mem_coordinatePatch m ℓ x
  have he := chartExponent_spec m ℓ j
  have hchart := isSeifertChart_seifertChart m ℓ he
  obtain ⟨p, q, hq, hpq, hrel⟩ := SolidTorus.exists_isCoprime_fiberSetoid_eq
    (p := 1 - chartExponent m ℓ j) (q := (m : ℤ)) (Nat.cast_ne_zero.2 (NeZero.ne m))
  refine ⟨p, q, hq, hpq, seifertChart m ℓ he, ?_, ?_⟩
  · rwa [seifertChart_source]
  · exact ⟨hchart.source_saturated, fun a ha b hab ↦ hchart.target_saturated a ha b
      (by rwa [hrel]), fun a ha b hb ↦ by rw [← hrel]; exact hchart.rel_iff a ha b hb⟩

/-- Every native three-dimensional lens space with positive order and unit weights is Seifert fibred.
This includes order one and does not assume any classification or a pre-existing fibration. -/
theorem isSeifertFibered : IsSeifertFibered (LensSpace m ℓ) := by
  rw [isSeifertFibered_iff]
  exact ⟨fiberSetoid m ℓ, isSeifertFibration_fiberSetoid m ℓ⟩

end LensSpace
end TauCeti
