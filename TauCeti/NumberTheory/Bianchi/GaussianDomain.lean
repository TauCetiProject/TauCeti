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
* `TauCeti.UpperHalfSpace.exists_bianchi_height_smul_eq_and_fst_smul_mem_gaussianFloor`: the
  stabilizer of `∞` moves every point over the floor without changing its height.
* `TauCeti.UpperHalfSpace.exists_bianchi_smul_mem_gaussianDomain`: every orbit of the Picard
  group meets the Gaussian domain.
* `TauCeti.UpperHalfSpace.isFundamentalDomain_gaussianDomain`: the Gaussian domain is a
  fundamental domain for the Picard group.

## Implementation notes

The stabilizer of `∞` acts on `w` by the translations `w ↦ w + b`, `b ∈ ℤ[i]`, and by
`w ↦ -w`, the action of `diag(i, -i)`; the squares `u²` of the units `u ∈ {±1, ±i}` are `±1`.
The proof has three parts, assembled by
`MeasureTheory.IsFundamentalDomain.of_disjoint_smul_diff`.

* *Covering.* Each orbit has a point of maximal height
  (`TauCeti.UpperHalfSpace.exists_bianchi_smul_mem_of_horizontal`); the stabilizer of `∞`
  moves it over the floor without changing its height, and maximality puts it on or outside
  the unit hemisphere.
* *Disjointness.* If `p` and `g • p` both satisfy the defining inequalities strictly and
  `g = (a b; c d)` has `c ≠ 0`, then `g` lowers the height of `p`: for `|c| = 1` because the
  floor lies in the Voronoi cell of `0` for `ℤ[i]`, and for `|c|² ≥ 2` because `t² > 1/2` on the
  floor. Applied to `g` and to `g⁻¹` this is impossible, so `c = 0`, and then `g = 1`.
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

/-- The *Gaussian floor*: the half-square `|x| ≤ 1/2`, `0 ≤ y ≤ 1/2` in `ℂ`, of area `1/2`. The
stabilizer of `∞` in the Picard group moves every point of `ℍ³` over it
(`exists_bianchi_height_smul_eq_and_fst_smul_mem_gaussianFloor`). -/
def gaussianFloor : Set ℂ :=
  {w | |w.re| ≤ 1 / 2 ∧ 0 ≤ w.im ∧ w.im ≤ 1 / 2}

@[simp]
theorem mem_gaussianFloor {w : ℂ} :
    w ∈ gaussianFloor ↔ |w.re| ≤ 1 / 2 ∧ 0 ≤ w.im ∧ w.im ≤ 1 / 2 :=
  Iff.rfl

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
  have hre := continuous_re.comp hw
  have him := continuous_im.comp hw
  exact ((isClosed_le (continuous_abs.comp hre) continuous_const).inter
    ((isClosed_le continuous_const him).inter (isClosed_le him continuous_const))).inter
    (isClosed_le continuous_const (((continuous_norm.comp hw).pow 2).add
      (continuous_height.pow 2)))

/-- The Gaussian domain is measurable. -/
theorem measurableSet_gaussianDomain : MeasurableSet gaussianDomain :=
  isClosed_gaussianDomain.measurableSet

/-! ### The Voronoi cell of `0` for `ℤ` -/

/-- A real number within `1/2` of `0` is at least as close to `0` as to any integer. -/
private theorem sq_le_sq_add_intCast {x : ℝ} (hx : |x| ≤ 1 / 2) (m : ℤ) :
    x ^ 2 ≤ (x + m) ^ 2 := by
  rw [abs_le] at hx
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    nlinarith
  · simp
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith

/-! ### The stabilizer of `∞` -/

section Stabilizer

variable {K : Type*} [Field K] (ι : K →+* ℂ)

/-- An upper triangular Bianchi matrix `(a b; 0 d)` acts on the horizontal coordinate by
`w ↦ a (a w + b)`. -/
private theorem fst_bianchiMap_smul_of_apply_one_zero_eq_zero {A : SL(2, 𝓞 K)} (hc : A 1 0 = 0)
    (p : UpperHalfSpace ℂ) :
    ((bianchiMap K ι A • p : UpperHalfSpace ℂ) : WithLp 2 (ℂ × ℝ)).fst =
      ι (A 0 0) * (ι (A 0 0) * (p : WithLp 2 (ℂ × ℝ)).fst + ι (A 0 1)) := by
  rw [bianchiMap_apply, pslMk_smul, fst_smul_of_apply_one_zero_eq_zero (by simp [hc])]
  simp [RingOfIntegers.coe_eq_algebraMap]

/-- An upper triangular Bianchi matrix `(a b; 0 d)` multiplies heights by `|a|²`. -/
private theorem height_bianchiMap_smul_of_apply_one_zero_eq_zero {A : SL(2, 𝓞 K)}
    (hc : A 1 0 = 0) (p : UpperHalfSpace ℂ) :
    height (bianchiMap K ι A • p) = ‖ι (A 0 0)‖ ^ 2 * height p := by
  rw [bianchiMap_apply, pslMk_smul, height_smul_of_apply_one_zero_eq_zero (by simp [hc]),
    Complex.normSq_eq_norm_sq]
  simp [RingOfIntegers.coe_eq_algebraMap]

variable [CharZero K] [IsCyclotomicExtension {4} ℚ K]

/-- **Reduction at infinity**: the stabilizer of `∞` in the Picard group moves every point of
`ℍ³` over the Gaussian floor without changing its height. -/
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

/-- **Covering**: every orbit of the Picard group meets the Gaussian domain. -/
theorem exists_bianchi_smul_mem_gaussianDomain (p : UpperHalfSpace ℂ) :
    ∃ g ∈ bianchi K ι, g • p ∈ gaussianDomain := by
  have : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
  have hF : Fintype.card (InfinitePlace K) = 1 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 4) K (by norm_num),
      IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4 K]
    decide
  obtain ⟨g, hg, hmem, hle⟩ := exists_bianchi_smul_mem_of_horizontal ι hF
    (exists_bianchi_height_smul_eq_and_fst_smul_mem_gaussianFloor ι) p
  exact ⟨g, hg, hmem, hle⟩

/-- Off the vertical planes and the sphere bounding it, the Gaussian domain is cut out by strict
inequalities. These points form the open set whose translates by the Picard group are pairwise
disjoint. -/
private def IsStrictlyInGaussianDomain (p : UpperHalfSpace ℂ) : Prop :=
  |(p : WithLp 2 (ℂ × ℝ)).fst.re| < 1 / 2 ∧ 0 < (p : WithLp 2 (ℂ × ℝ)).fst.im ∧
    (p : WithLp 2 (ℂ × ℝ)).fst.im < 1 / 2 ∧
    1 < ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 + height p ^ 2

/-- The squared norm of `a + b i` in coordinates. -/
private theorem sq_norm_intCast_add_intCast_mul_I (a b : ℤ) :
    ‖(a + b * I : ℂ)‖ ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
  simp [Complex.sq_norm, Complex.normSq_apply, ← sq]

/-- **Height drop.** A Picard element `(a b; c d)` with `c ≠ 0` strictly lowers the height of a
point over the square `|x|, |y| ≤ 1/2` strictly outside the unit hemisphere: for `|c| = 1`
because the square lies in the Voronoi cell of `0` for `ℤ[i]`, and for `|c|² ≥ 2` because
`t² > 1/2` there. -/
private theorem height_bianchiMap_smul_lt {A : SL(2, 𝓞 K)} (hc : A 1 0 ≠ 0)
    {p : UpperHalfSpace ℂ} (hre : |(p : WithLp 2 (ℂ × ℝ)).fst.re| ≤ 1 / 2)
    (him : |(p : WithLp 2 (ℂ × ℝ)).fst.im| ≤ 1 / 2)
    (h1 : 1 < ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 + height p ^ 2) :
    height (bianchiMap K ι A • p) < height p := by
  rw [height_bianchiMap_smul]
  refine div_lt_self (height_pos p) ?_
  obtain ⟨a, b, hab⟩ := exists_intCast_add_intCast_mul_I_eq_of_four ι (A 1 0)
  obtain ⟨a', b', hab'⟩ := exists_intCast_add_intCast_mul_I_eq_of_four ι (A 1 1)
  rw [← hab, ← hab', sq_norm_intCast_add_intCast_mul_I]
  set w := (p : WithLp 2 (ℂ × ℝ)).fst
  set t := height p
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hw] at h1
  have hJ : ‖(a + b * I : ℂ) * w + (a' + b' * I)‖ ^ 2 =
      (a * w.re - b * w.im + a') ^ 2 + (a * w.im + b * w.re + b') ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, mul_im,
      intCast_re, intCast_im, I_re, I_im]
    ring
  rw [hJ]
  -- `c = a + b i` is a nonzero Gaussian integer, so `|c|² ≥ 1`
  have hN : 1 ≤ a ^ 2 + b ^ 2 := by
    rcases eq_or_ne a 0 with rfl | ha
    · rcases eq_or_ne b 0 with rfl | hb
      · refine absurd ?_ hc
        have h0 : ι (A 1 0) = 0 := by simpa using hab.symm
        exact RingOfIntegers.coe_injective
          (by simpa using ι.injective (h0.trans (map_zero ι).symm))
      · nlinarith [Int.one_le_abs hb, sq_abs b]
    · nlinarith [Int.one_le_abs ha, sq_abs a, sq_nonneg b]
  rcases hN.eq_or_lt with hN1 | hN2
  · -- `|c| = 1`: `|c w + d|² = |w + conj c d|²`, and `w` is closest to `0` among `ℤ[i]`
    have hN1' : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 1 := by exact_mod_cast hN1.symm
    have hx := sq_le_sq_add_intCast hre (a * a' + b * b')
    have hy := sq_le_sq_add_intCast him (a * b' - b * a')
    push_cast at hx hy
    have key : (a * w.re - b * w.im + a') ^ 2 + (a * w.im + b * w.re + b') ^ 2 =
        (w.re + (a * a' + b * b')) ^ 2 + (w.im + (a * b' - b * a')) ^ 2 := by
      linear_combination (w.re ^ 2 + w.im ^ 2 - (a' : ℝ) ^ 2 - (b' : ℝ) ^ 2) * hN1'
    rw [key, hN1', one_mul]
    linarith
  · -- `|c|² ≥ 2`: `|c|² t² ≥ 2 t² > 1`, since `|w|² ≤ 1/2`
    have hN2' : (2 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by exact_mod_cast hN2
    have hx : w.re ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq' (abs_le.mp hre).1 (abs_le.mp hre).2
      linarith
    have hy : w.im ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq' (abs_le.mp him).1 (abs_le.mp him).2
      linarith
    nlinarith [sq_nonneg (a * w.re - b * w.im + a'), sq_nonneg (a * w.im + b * w.re + b'),
      sq_nonneg t]

/-- The diagonal entry `a` of an upper triangular Picard matrix `(a b; 0 d)` is a unit of `ℤ[i]`,
so `a² = ±1`. -/
private theorem sq_apply_zero_zero_eq_one_or_eq_neg_one {A : SL(2, 𝓞 K)} (hc : A 1 0 = 0) :
    ι (A 0 0) ^ 2 = 1 ∨ ι (A 0 0) ^ 2 = -1 := by
  obtain ⟨a, b, hab⟩ := exists_intCast_add_intCast_mul_I_eq_of_four ι (A 0 0)
  obtain ⟨a', b', hab'⟩ := exists_intCast_add_intCast_mul_I_eq_of_four ι (A 1 1)
  -- `a d = 1` forces `|a|² = 1`
  have hN : a ^ 2 + b ^ 2 = 1 := by
    have h := congrArg (fun z : 𝓞 K ↦ ‖ι z‖ ^ 2)
      (Matrix.SpecialLinearGroup.apply_zero_zero_mul_apply_one_one_of_apply_one_zero_eq_zero hc)
    simp only [map_mul, norm_mul, mul_pow, map_one, norm_one, one_pow] at h
    rw [← hab, ← hab', sq_norm_intCast_add_intCast_mul_I,
      sq_norm_intCast_add_intCast_mul_I] at h
    have h' : (a ^ 2 + b ^ 2) * (a' ^ 2 + b' ^ 2) = 1 := by exact_mod_cast h
    exact Int.eq_one_of_mul_eq_one_right (by positivity) h'
  rw [← hab]
  rcases eq_or_ne a 0 with rfl | ha
  · -- `a = ±i`
    have hb : ((b : ℂ)) ^ 2 = 1 := by exact_mod_cast (by simpa using hN : b ^ 2 = 1)
    right
    push_cast
    linear_combination (b : ℂ) ^ 2 * I_sq - hb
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
  have hlt₁ := height_bianchiMap_smul_lt ι hc hp.1.le
    (abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2.1.le⟩) hp.2.2.2
  have hc' : A⁻¹ 1 0 ≠ 0 := by
    simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using hc
  have hlt₂ := height_bianchiMap_smul_lt ι hc' hgp.1.le
    (abs_le.mpr ⟨by linarith [hgp.2.1], hgp.2.2.1.le⟩) hgp.2.2.2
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

private theorem isStrictlyInGaussianDomain_of_mem_diff {p : UpperHalfSpace ℂ}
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
  refine .of_disjoint_smul_diff (t := gaussianBoundary)
    measurableSet_gaussianDomain.nullMeasurableSet (ae_of_all _ fun p ↦ ?_)
    (fun g ↦ by rw [measure_smul, volume_gaussianBoundary])
    fun g hg ↦ disjoint_left.mpr fun p hp hp' ↦ hg ?_
  · obtain ⟨g, hg, hgp⟩ := exists_bianchi_smul_mem_gaussianDomain ι p
    exact ⟨⟨g, hg⟩, hgp⟩
  · rw [mem_smul_set_iff_inv_smul_mem] at hp
    refine Subtype.ext (eq_one_of_isStrictlyInGaussianDomain ι g.property
      (isStrictlyInGaussianDomain_of_mem_diff hp) ?_)
    rw [← Subgroup.smul_def, smul_inv_smul]
    exact isStrictlyInGaussianDomain_of_mem_diff hp'

end Picard

end TauCeti.UpperHalfSpace
