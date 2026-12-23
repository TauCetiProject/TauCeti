/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.Volume
public import TauCeti.MeasureTheory.Group.FundamentalDomain
public import TauCeti.NumberTheory.Bianchi.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.NumberTheory.Bianchi.Height
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic

/-!
# The fundamental domain of the Picard group

Let `K = ℚ(i)`, given as a field with `IsCyclotomicExtension {4} ℚ K`, and let `ι : K →+* ℂ` be
either complex embedding, so that `bianchi K ι` is the Picard group `PSL(2, ℤ[i])` acting on
hyperbolic three-space `ℍ³ = UpperHalfSpace ℂ`. Writing points as `(w, t)` with `w = x + y i`,
the *Gaussian floor* is the half-square `|x| ≤ 1/2`, `0 ≤ y ≤ 1/2` of area `1/2`, and the
*Gaussian domain* is the region above it on or outside the unit hemisphere,
`|w|² + t² ≥ 1`. This file proves that the Gaussian domain is a fundamental domain for the
Picard group (`TauCeti.UpperHalfSpace.isFundamentalDomain_gaussianDomain`), so that the
covolume of `PSL(2, ℤ[i])` is its hyperbolic volume.

## Main declarations

* `TauCeti.UpperHalfSpace.gaussianFloor`, `TauCeti.UpperHalfSpace.gaussianDomain`: the floor in
  `ℂ` and the domain in `ℍ³`.
* `TauCeti.UpperHalfSpace.exists_bianchi_height_smul_eq_and_fst_smul_mem_gaussianFloor`: some
  element of the Picard group moves any given point over the floor without changing its height.
* `TauCeti.UpperHalfSpace.exists_bianchi_smul_mem_gaussianDomain`: every orbit of the Picard
  group meets the Gaussian domain.
* `TauCeti.UpperHalfSpace.isFundamentalDomain_gaussianDomain`: the Gaussian domain is a
  fundamental domain for the Picard group.

## Implementation notes

The stabilizer of `∞` acts on `w` by the translations `w ↦ w + b`, `b ∈ ℤ[i]`, and by
`w ↦ -w`, the action of `diag(i, -i)`; the squares `u²` of the units `u ∈ {±1, ±i}` are `±1`.
The proof has three parts, assembled by
`MeasureTheory.IsFundamentalDomain.of_disjoint_smul_sdiff`.

* *Covering.* Each orbit has a point of maximal height
  (`TauCeti.UpperHalfSpace.exists_bianchi_smul_mem_of_horizontal`); an upper triangular element
  moves it over the floor without changing its height, and maximality puts it on or outside
  the unit hemisphere.
* *Disjointness.* If `p` and `g • p` both satisfy the defining inequalities strictly and
  `g = (a b; c d)` has `c ≠ 0`, then `g` lowers the height of `p`
  (`TauCeti.UpperHalfSpace.height_bianchiMap_smul_lt`), since the floor lies in the Voronoi cell
  of `0` for `ℤ[i]` and `|w|² ≤ 1/2` on it. Applied to `g` and to `g⁻¹` this is impossible, so
  `c = 0`, and then `g = 1`.
* *Null boundary.* The points where some inequality is an equality lie in four vertical planes
  and the unit sphere.

## References

* J. Elstrodt, F. Grunewald and J. Mennicke, *Groups acting on hyperbolic space*, Springer
  Monographs in Mathematics, 1998, Chapter 7.
-/

public section

open Complex MeasureTheory NumberField Set
open scoped MatrixGroups Pointwise

namespace TauCeti.UpperHalfSpace

/-! ### The floor and the domain -/

/-- The *Gaussian floor*: the half-square `|x| ≤ 1/2`, `0 ≤ y ≤ 1/2` in `ℂ`, of area `1/2`. Some
element of the Picard group moves any given point of `ℍ³` over it without changing its height
(`exists_bianchi_height_smul_eq_and_fst_smul_mem_gaussianFloor`). -/
def gaussianFloor : Set ℂ :=
  {w | |w.re| ≤ 1 / 2 ∧ 0 ≤ w.im ∧ w.im ≤ 1 / 2}

@[simp]
theorem mem_gaussianFloor {w : ℂ} :
    w ∈ gaussianFloor ↔ |w.re| ≤ 1 / 2 ∧ 0 ≤ w.im ∧ w.im ≤ 1 / 2 :=
  Iff.rfl

/-- The Gaussian floor is closed. -/
theorem isClosed_gaussianFloor : IsClosed gaussianFloor :=
  (isClosed_le (continuous_abs.comp continuous_re) continuous_const).inter
    ((isClosed_le continuous_const continuous_im).inter
      (isClosed_le continuous_im continuous_const))

/-- The Gaussian floor is measurable. -/
theorem measurableSet_gaussianFloor : MeasurableSet gaussianFloor :=
  isClosed_gaussianFloor.measurableSet

/-- The *Gaussian domain*: the points `(w, t)` of `ℍ³` over the Gaussian floor on or outside the
unit hemisphere, `|w|² + t² ≥ 1`. It is a fundamental domain for the Picard group
`PSL(2, ℤ[i])` (`isFundamentalDomain_gaussianDomain`). -/
def gaussianDomain : Set (UpperHalfSpace ℂ) :=
  {p | (p : WithLp 2 (ℂ × ℝ)).fst ∈ gaussianFloor ∧
    1 ≤ ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 + height p ^ 2}

@[simp]
theorem mem_gaussianDomain {p : UpperHalfSpace ℂ} :
    p ∈ gaussianDomain ↔ (p : WithLp 2 (ℂ × ℝ)).fst ∈ gaussianFloor ∧
      1 ≤ ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 + height p ^ 2 :=
  Iff.rfl

/-- The Gaussian domain is closed. -/
theorem isClosed_gaussianDomain : IsClosed gaussianDomain := by
  have hw : Continuous fun p : UpperHalfSpace ℂ ↦ (p : WithLp 2 (ℂ × ℝ)).fst :=
    (WithLp.continuous_fst 2 ℂ ℝ).comp UpperHalfSpace.continuous_coe
  exact (isClosed_gaussianFloor.preimage hw).inter
    (isClosed_le continuous_const (((continuous_norm.comp hw).pow 2).add
      (continuous_height.pow 2)))

/-- The Gaussian domain is measurable. -/
theorem measurableSet_gaussianDomain : MeasurableSet gaussianDomain :=
  isClosed_gaussianDomain.measurableSet

/-! ### The stabilizer of `∞` -/

section Stabilizer

variable {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {4} ℚ K] (ι : K →+* ℂ)

/-- **Reduction at infinity**: some element of the Picard group moves a given point of `ℍ³` over
the Gaussian floor without changing its height. The element is upper triangular: a translation
by `ℤ[i]`, possibly followed by `diag(i, -i)`. -/
theorem exists_bianchi_height_smul_eq_and_fst_smul_mem_gaussianFloor (q : UpperHalfSpace ℂ) :
    ∃ h ∈ bianchi K ι, height (h • q) = height q ∧
      (↑(h • q) : WithLp 2 (ℂ × ℝ)).fst ∈ gaussianFloor := by
  set w := (q : WithLp 2 (ℂ × ℝ)).fst
  -- translate `w` into the square `|x|, |y| ≤ 1/2`
  obtain ⟨b, hb⟩ := exists_apply_eq_intCast_add_intCast_mul_I_of_four ι
    (-round w.re) (-round w.im)
  let T : SL(2, 𝓞 K) := ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two]⟩
  have hT : bianchiMap K ι T ∈ bianchi K ι := (mem_bianchi_iff K ι).mpr ⟨T, rfl⟩
  have hTw : (↑(bianchiMap K ι T • q) : WithLp 2 (ℂ × ℝ)).fst =
      w + ((-round w.re : ℤ) + (-round w.im : ℤ) * I) := by
    rw [fst_bianchiMap_smul_of_apply_one_zero_eq_zero ι (by simp [T]) q]
    simp [T, hb, w]
  have hTt : height (bianchiMap K ι T • q) = height q := by
    rw [height_bianchiMap_smul_of_apply_one_zero_eq_zero ι (by simp [T]) q]
    simp [T]
  have hre : |(↑(bianchiMap K ι T • q) : WithLp 2 (ℂ × ℝ)).fst.re| ≤ 1 / 2 := by
    rw [hTw]
    simpa [sub_eq_add_neg] using abs_sub_round w.re
  have him : |(↑(bianchiMap K ι T • q) : WithLp 2 (ℂ × ℝ)).fst.im| ≤ 1 / 2 := by
    rw [hTw]
    simpa [sub_eq_add_neg] using abs_sub_round w.im
  rcases le_or_gt 0 (↑(bianchiMap K ι T • q) : WithLp 2 (ℂ × ℝ)).fst.im with h0 | h0
  · exact ⟨_, hT, hTt, hre, h0, (abs_le.mp him).2⟩
  -- otherwise apply `diag(i, -i)`, which acts by `w ↦ -w`
  set ζ := (IsCyclotomicExtension.zeta_spec 4 ℚ K).toInteger
  have hζ : ζ ^ 2 = -1 := (IsCyclotomicExtension.zeta_spec 4 ℚ K).toInteger_isPrimitiveRoot
    |>.sq_eq_neg_one
  have hιζ : ι ζ ^ 2 = -1 := by
    have h : (ζ : K) ^ 2 = -1 := by exact_mod_cast congrArg ((↑) : 𝓞 K → K) hζ
    rw [← map_pow, h, map_neg, map_one]
  let R : SL(2, 𝓞 K) := ⟨!![ζ, 0; 0, -ζ], by simp [Matrix.det_fin_two, ← sq, hζ]⟩
  have hR : bianchiMap K ι R ∈ bianchi K ι := (mem_bianchi_iff K ι).mpr ⟨R, rfl⟩
  refine ⟨bianchiMap K ι R * bianchiMap K ι T, mul_mem hR hT, ?_, ?_⟩
  · rw [mul_smul, height_bianchiMap_smul_of_apply_one_zero_eq_zero ι (by simp [R]), hTt]
    have : ‖ι ζ‖ ^ 2 = 1 := by
      rw [← norm_pow, hιζ, norm_neg, norm_one]
    simpa [R] using congrArg (· * height q) this
  · rw [mul_smul, fst_bianchiMap_smul_of_apply_one_zero_eq_zero ι (by simp [R])]
    have hneg : ι (R 0 0) * (ι (R 0 0) * (↑(bianchiMap K ι T • q) : WithLp 2 (ℂ × ℝ)).fst +
        ι (R 0 1)) = -(↑(bianchiMap K ι T • q) : WithLp 2 (ℂ × ℝ)).fst := by
      simp only [R]
      simp [← mul_assoc, ← sq, hιζ]
    rw [hneg]
    simp only [mem_gaussianFloor, neg_re, abs_neg, neg_im]
    exact ⟨hre, by linarith, by linarith [(abs_le.mp him).1]⟩

end Stabilizer

section Picard

variable {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {4} ℚ K] (ι : K →+* ℂ)

/-- `ℚ(i)` has a single infinite place. -/
private theorem card_infinitePlace_eq_one [NumberField K] : Fintype.card (InfinitePlace K) = 1 := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 4) K (by norm_num),
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4 K]
  decide

/-- **Covering**: every orbit of the Picard group meets the Gaussian domain. -/
theorem exists_bianchi_smul_mem_gaussianDomain (p : UpperHalfSpace ℂ) :
    ∃ g ∈ bianchi K ι, g • p ∈ gaussianDomain := by
  have : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
  obtain ⟨g, hg, hmem, hle⟩ := exists_bianchi_smul_mem_of_horizontal ι card_infinitePlace_eq_one
    (exists_bianchi_height_smul_eq_and_fst_smul_mem_gaussianFloor ι) p
  exact ⟨g, hg, hmem, hle⟩

/-- Off the vertical planes and the sphere bounding it, the Gaussian domain is cut out by strict
inequalities. These points form the open set whose translates by the Picard group are pairwise
disjoint. -/
private def IsStrictlyInGaussianDomain (p : UpperHalfSpace ℂ) : Prop :=
  |(p : WithLp 2 (ℂ × ℝ)).fst.re| < 1 / 2 ∧ 0 < (p : WithLp 2 (ℂ × ℝ)).fst.im ∧
    (p : WithLp 2 (ℂ × ℝ)).fst.im < 1 / 2 ∧
    1 < ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 + height p ^ 2

/-- The square `|x|, |y| ≤ 1/2` lies in the Voronoi cell of `0` for the lattice `ℤ[i]`. -/
private theorem norm_le_norm_add_apply {w : ℂ} (hre : |w.re| ≤ 1 / 2) (him : |w.im| ≤ 1 / 2)
    (b : 𝓞 K) : ‖w‖ ≤ ‖w + ι b‖ := by
  -- a real number within `1/2` of `0` is at least as close to `0` as to any integer
  have key {x : ℝ} (hx : |x| ≤ 1 / 2) (m : ℤ) : x ^ 2 ≤ (x + m) ^ 2 := by
    rw [abs_le] at hx
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
      nlinarith
    · simp
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  obtain ⟨m, n, hmn⟩ := exists_intCast_add_intCast_mul_I_eq_of_four ι b
  rw [← hmn, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply]
  simp only [add_re, add_im, intCast_re, intCast_im, mul_re, mul_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, zero_add, add_zero]
  nlinarith [key hre m, key him n]

/-- **Height drop.** A Picard element `(a b; c d)` with `c ≠ 0` strictly lowers the height of a
point strictly inside the Gaussian domain, by `height_bianchiMap_smul_lt`. -/
private theorem height_bianchiMap_smul_lt_of_isStrictlyInGaussianDomain {A : SL(2, 𝓞 K)}
    (hc : A 1 0 ≠ 0) {p : UpperHalfSpace ℂ} (hp : IsStrictlyInGaussianDomain p) :
    height (bianchiMap K ι A • p) < height p := by
  have : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
  obtain ⟨hx, hy₀, hy₁, h1⟩ := hp
  have him : |(p : WithLp 2 (ℂ × ℝ)).fst.im| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hy₁.le⟩
  refine height_bianchiMap_smul_lt ι card_infinitePlace_eq_one hc
    (norm_le_norm_add_apply ι hx.le him) ?_ h1
  rw [Complex.sq_norm, normSq_apply]
  nlinarith [abs_le.mp hx.le, abs_le.mp him]

/-- The diagonal entry `a` of an upper triangular Picard matrix `(a b; 0 d)` is a unit of `ℤ[i]`,
so `a² = ±1`. -/
private theorem sq_apply_zero_zero_eq_one_or_eq_neg_one {A : SL(2, 𝓞 K)} (hc : A 1 0 = 0) :
    ι (A 0 0) ^ 2 = 1 ∨ ι (A 0 0) ^ 2 = -1 := by
  have : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  obtain ⟨a, b, hab⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) (A 0 0)
  -- `a d = 1` makes `a` a unit, so `a² + b² = 1`
  have hN : a ^ 2 + b ^ 2 = 1 := hζ.isUnit_intCast_add_intCast_mul_toInteger_iff_of_four.mp <|
    hab ▸ IsUnit.of_mul_eq_one _
      (Matrix.SpecialLinearGroup.apply_zero_zero_mul_apply_one_one_of_apply_one_zero_eq_zero hc)
  have hιζ : ι (hζ.toInteger : K) ^ 2 = -1 := by
    rw [← map_pow, IsPrimitiveRoot.coe_toInteger, hζ.sq_eq_neg_one, map_neg, map_one]
  rw [← hab]
  push_cast [map_add, map_mul, map_intCast]
  rcases eq_or_ne a 0 with rfl | ha
  · -- `a = ±i`
    have hb : ((b : ℂ)) ^ 2 = 1 := by exact_mod_cast (by simpa using hN : b ^ 2 = 1)
    right
    linear_combination (b : ℂ) ^ 2 * hιζ - hb
  · -- `a = ±1`
    have hb : b = 0 := by nlinarith [Int.one_le_abs ha, sq_abs a, sq_nonneg b]
    have ha2 : ((a : ℂ)) ^ 2 = 1 := by exact_mod_cast (by simpa [hb] using hN : a ^ 2 = 1)
    left
    simpa [hb] using ha2

/-- **The upper triangular case.** A Picard element `(a b; 0 d)` sending a point strictly inside
the Gaussian domain to another such point is the identity: it acts by `w ↦ a² w + a b` with
`a² = ±1`, and both the translation part and the sign are forced. -/
private theorem bianchiMap_eq_one_of_apply_one_zero_eq_zero {A : SL(2, 𝓞 K)} (hc : A 1 0 = 0)
    {p : UpperHalfSpace ℂ} (hp : IsStrictlyInGaussianDomain p)
    (hAp : IsStrictlyInGaussianDomain (bianchiMap K ι A • p)) : bianchiMap K ι A = 1 := by
  obtain ⟨e₁, e₂, he⟩ := exists_intCast_add_intCast_mul_I_eq_of_four ι (A 0 0 * A 0 1)
  -- the action on the horizontal coordinate is `w ↦ a² w + a b`
  have hfst (q : UpperHalfSpace ℂ) :
      ((bianchiMap K ι A • q : UpperHalfSpace ℂ) : WithLp 2 (ℂ × ℝ)).fst =
        ι (A 0 0) ^ 2 * (q : WithLp 2 (ℂ × ℝ)).fst + (e₁ + e₂ * I) := by
    rw [fst_bianchiMap_smul_of_apply_one_zero_eq_zero ι hc, he]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]
    ring
  obtain ⟨hx, hy₀, hy₁, -⟩ := hp
  obtain ⟨hx', hy₀', hy₁', -⟩ := hAp
  rw [hfst p] at hx' hy₀' hy₁'
  rcases sq_apply_zero_zero_eq_one_or_eq_neg_one ι hc with hsq | hsq
  · -- `w ↦ w + e`, `e ∈ ℤ[i]`, keeps the open half-square only if `e = 0`
    simp only [hsq, one_mul, add_re, add_im, intCast_re, intCast_im, mul_re, mul_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, zero_add, add_zero] at hx' hy₀' hy₁'
    obtain ⟨hx₀, hx₁⟩ := abs_lt.mp hx
    obtain ⟨hx₀', hx₁'⟩ := abs_lt.mp hx'
    have h₁ : ((-1 : ℤ) : ℝ) < e₁ ∧ (e₁ : ℝ) < (1 : ℤ) := by push_cast; constructor <;> linarith
    have h₂ : ((-1 : ℤ) : ℝ) < e₂ ∧ (e₂ : ℝ) < (1 : ℤ) := by push_cast; constructor <;> linarith
    simp only [Int.cast_lt] at h₁ h₂
    have he₁ : e₁ = 0 := by omega
    have he₂ : e₂ = 0 := by omega
    have hnorm : ‖ι (A 0 0)‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_one]
    refine eq_of_smul_eq_smul (α := UpperHalfSpace ℂ) fun q ↦ ext_fst_height ?_ ?_
    · rw [hfst, hsq, he₁, he₂, one_smul]
      simp
    · rw [height_bianchiMap_smul_of_apply_one_zero_eq_zero ι hc, hnorm, one_mul, one_smul]
  · -- `w ↦ -w + e` cannot keep `0 < y < 1/2`, since `e ∈ ℤ[i]`
    simp only [hsq, add_im, neg_mul, one_mul, neg_im, intCast_im, mul_im, intCast_re, I_re,
      mul_zero, I_im, mul_one, zero_add] at hy₀' hy₁'
    have h : ((0 : ℤ) : ℝ) < e₂ ∧ (e₂ : ℝ) < (1 : ℤ) := by push_cast; constructor <;> linarith
    simp only [Int.cast_lt] at h
    omega

/-- **Disjointness.** An element of the Picard group sending a point strictly inside the Gaussian
domain to another such point is the identity. -/
private theorem eq_one_of_isStrictlyInGaussianDomain {g : PSL(2, ℂ)} (hg : g ∈ bianchi K ι)
    {p : UpperHalfSpace ℂ} (hp : IsStrictlyInGaussianDomain p)
    (hgp : IsStrictlyInGaussianDomain (g • p)) : g = 1 := by
  obtain ⟨A, rfl⟩ := (mem_bianchi_iff K ι).mp hg
  by_cases hc : A 1 0 = 0
  · exact bianchiMap_eq_one_of_apply_one_zero_eq_zero ι hc hp hgp
  -- otherwise both `g` and `g⁻¹` would lower the height
  exfalso
  have hlt₁ := height_bianchiMap_smul_lt_of_isStrictlyInGaussianDomain ι hc hp
  have hc' : A⁻¹ 1 0 ≠ 0 := by
    simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using hc
  have hlt₂ := height_bianchiMap_smul_lt_of_isStrictlyInGaussianDomain ι hc' hgp
  rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hlt₂
  exact lt_asymm hlt₁ hlt₂

/-- The four lines `x = ±1/2`, `y = 0` and `y = 1/2` in `ℂ` bounding the Gaussian floor. -/
private def gaussianWalls : Set ℂ :=
  {w | w.re = 1 / 2} ∪ {w | w.re = -(1 / 2)} ∪ {w | w.im = 0} ∪ {w | w.im = 1 / 2}

/-- The points of `ℍ³` on one of the vertical planes `x = ±1/2`, `y = 0`, `y = 1/2` or on the unit
sphere: off this set, the Gaussian domain is cut out by strict inequalities. -/
private def gaussianBoundary : Set (UpperHalfSpace ℂ) :=
  {p | (p : WithLp 2 (ℂ × ℝ)).fst ∈ gaussianWalls} ∪
    {p | ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 + height p ^ 2 = 1}

private theorem isStrictlyInGaussianDomain_of_mem_sdiff {p : UpperHalfSpace ℂ}
    (hp : p ∈ gaussianDomain \ gaussianBoundary) : IsStrictlyInGaussianDomain p := by
  obtain ⟨⟨⟨hx, hy₀, hy₁⟩, h1⟩, hb⟩ := hp
  simp only [gaussianBoundary, gaussianWalls, mem_union, mem_ofPred_eq, not_or] at hb
  obtain ⟨⟨⟨⟨hx₁, hx₂⟩, hy₀'⟩, hy₁'⟩, h1'⟩ := hb
  refine ⟨lt_of_le_of_ne hx fun h ↦ ?_, lt_of_le_of_ne hy₀ (Ne.symm hy₀'),
    lt_of_le_of_ne hy₁ hy₁', lt_of_le_of_ne h1 (Ne.symm h1')⟩
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp h with h | h
  · exact hx₁ h
  · exact hx₂ h

private theorem volume_gaussianBoundary : volume gaussianBoundary = 0 := by
  refine measure_union_null ?_ ?_
  · -- the four vertical planes
    have hL : MeasurableSet gaussianWalls :=
      (((measurableSet_singleton _).preimage measurable_re).union
        ((measurableSet_singleton _).preimage measurable_re)).union
        ((measurableSet_singleton _).preimage measurable_im) |>.union
        ((measurableSet_singleton _).preimage measurable_im)
    have hL0 : volume gaussianWalls = 0 :=
      measure_union_null (measure_union_null (measure_union_null
        (volume_setOf_re_eq _) (volume_setOf_re_eq _)) (volume_setOf_im_eq _))
        (volume_setOf_im_eq _)
    refine measure_mono_null (t := {p : UpperHalfSpace ℂ |
      (p : WithLp 2 (ℂ × ℝ)).fst ∈ gaussianWalls ∧ height p ∈ univ})
      (fun p hp ↦ ⟨hp, mem_univ (height p)⟩) ?_
    rw [volume_eq_riemannianVolume, riemannianVolume_setOf_fst_mem_and_height_mem hL
      MeasurableSet.univ, hL0, zero_mul]
  · -- the unit sphere
    refine measure_mono_null (fun p hp ↦ ?_)
      (volume_preimage_coe_null (Measure.addHaar_sphere volume (0 : WithLp 2 (ℂ × ℝ)) 1))
    rw [mem_ofPred_eq] at hp
    rw [mem_preimage, mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2, snd_coe, Real.norm_eq_abs, sq_abs, hp, one_pow]

/-- **The Gaussian domain is a fundamental domain for the Picard group** `PSL(2, ℤ[i])`, for
either complex embedding of `ℚ(i)`. Consequently the covolume of the Picard group is the
hyperbolic volume of the Gaussian domain, by
`MeasureTheory.IsFundamentalDomain.covolume_eq_volume`. -/
theorem isFundamentalDomain_gaussianDomain :
    IsFundamentalDomain (bianchi K ι) gaussianDomain volume := by
  refine .of_disjoint_smul_sdiff (t := gaussianBoundary)
    measurableSet_gaussianDomain.nullMeasurableSet (ae_of_all _ fun p ↦ ?_)
    (fun g ↦ by rw [measure_smul, volume_gaussianBoundary])
    fun g hg ↦ disjoint_left.mpr fun p hp hp' ↦ hg ?_
  · obtain ⟨g, hg, hgp⟩ := exists_bianchi_smul_mem_gaussianDomain ι p
    exact ⟨⟨g, hg⟩, hgp⟩
  · rw [mem_smul_set_iff_inv_smul_mem] at hp
    refine Subtype.ext (eq_one_of_isStrictlyInGaussianDomain ι g.property
      (isStrictlyInGaussianDomain_of_mem_sdiff hp) ?_)
    rw [← Subgroup.smul_def, smul_inv_smul]
    exact isStrictlyInGaussianDomain_of_mem_sdiff hp'

end Picard

end TauCeti.UpperHalfSpace
