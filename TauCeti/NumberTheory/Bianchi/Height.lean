/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Bianchi.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.Units.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.BoundedConjugates

/-!
# Maximal height in Bianchi orbits

For a field with one infinite place, only finitely many integral bottom rows can send a
given point above a positive height threshold. Consequently each Bianchi orbit has a point
of maximal height. This is the first step of reduction into a Bianchi fundamental domain.
Given horizontal reduction at fixed height, `exists_bianchi_smul_mem_of_horizontal`
also places the resulting point on or outside the unit hemisphere.

Upper triangular elements `(a b; 0 d)`, which fix `∞`, act on the horizontal coordinate by
`w ↦ a (a w + b)` and multiply heights by `|a|²`
(`fst_bianchiMap_smul_of_apply_one_zero_eq_zero`,
`height_bianchiMap_smul_of_apply_one_zero_eq_zero`). In the other direction, an element
`(a b; c d)` with `c ≠ 0` strictly lowers the height of a point `(w, t)` outside the unit
hemisphere when `w` lies in the Voronoi cell of `0` for `𝓞 F` and `|w|² ≤ 1/2`
(`height_bianchiMap_smul_lt`); this is the disjointness step for the Bianchi domains.
-/

public section

open Matrix NumberField
open scoped MatrixGroups

namespace TauCeti.UpperHalfSpace

variable {F : Type*} [Field F] (ι : F →+* ℂ)

/-- Height under a Bianchi group element in terms of its integral representative. -/
theorem height_bianchiMap_smul (A : SL(2, 𝓞 F)) (p : UpperHalfSpace ℂ) :
    height (bianchiMap F ι A • p) = height p /
      (‖ι (A 1 0) * (p : WithLp 2 (ℂ × ℝ)).fst + ι (A 1 1)‖ ^ 2 +
        ‖ι (A 1 0)‖ ^ 2 * height p ^ 2) := by
  rw [bianchiMap_apply, pslMk_smul, height_smul, denom_def]
  simp only [SpecialLinearGroup.map_apply_coe, Matrix.map_apply, RingHom.comp_apply,
    RingOfIntegers.coe_eq_algebraMap, Complex.normSq_eq_norm_sq]

/-- An upper triangular Bianchi matrix `(a b; 0 d)` acts on the horizontal coordinate by
`w ↦ a (a w + b)`. -/
theorem fst_bianchiMap_smul_of_apply_one_zero_eq_zero {A : SL(2, 𝓞 F)} (hc : A 1 0 = 0)
    (p : UpperHalfSpace ℂ) :
    ((bianchiMap F ι A • p : UpperHalfSpace ℂ) : WithLp 2 (ℂ × ℝ)).fst =
      ι (A 0 0) * (ι (A 0 0) * (p : WithLp 2 (ℂ × ℝ)).fst + ι (A 0 1)) := by
  rw [bianchiMap_apply, pslMk_smul, fst_smul_of_apply_one_zero_eq_zero (by simp [hc])]
  simp [RingOfIntegers.coe_eq_algebraMap]

/-- An upper triangular Bianchi matrix `(a b; 0 d)` multiplies heights by `|a|²`. -/
theorem height_bianchiMap_smul_of_apply_one_zero_eq_zero {A : SL(2, 𝓞 F)} (hc : A 1 0 = 0)
    (p : UpperHalfSpace ℂ) :
    height (bianchiMap F ι A • p) = ‖ι (A 0 0)‖ ^ 2 * height p := by
  rw [bianchiMap_apply, pslMk_smul, height_smul_of_apply_one_zero_eq_zero (by simp [hc]),
    Complex.normSq_eq_norm_sq]
  simp [RingOfIntegers.coe_eq_algebraMap]

variable [NumberField F]

/-- Only finitely many integral rows have Möbius denominator at most a given bound
when the field has one infinite place. The rows need not be primitive. -/
theorem finite_setOf_bianchi_denom_le (hF : Fintype.card (InfinitePlace F) = 1)
    (p : UpperHalfSpace ℂ) (B : ℝ) :
    {v : Fin 2 → 𝓞 F | ‖ι (v 0) * (p : WithLp 2 (ℂ × ℝ)).fst + ι (v 1)‖ ^ 2 +
      ‖ι (v 0)‖ ^ 2 * height p ^ 2 ≤ B}.Finite := by
  let z := (p : WithLp 2 (ℂ × ℝ)).fst
  let C := Real.sqrt B / height p
  apply RingOfIntegers.finite_of_forall_infinitePlace_le (r := max C (Real.sqrt B + C * ‖z‖))
  intro v hv i w
  have hw := (Fintype.card_le_one_iff_subsingleton.mp hF.le).elim w (InfinitePlace.mk ι)
  rw [hw, InfinitePlace.apply]
  simp only [Set.mem_ofPred_eq, ← mul_pow] at hv
  have hc : ‖ι (v 0)‖ ≤ C := by
    apply (le_div_iff₀ (height_pos p)).mpr
    exact Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans hv)
  fin_cases i
  · exact hc.trans (le_max_left _ _)
  · apply le_max_of_le_right
    have hz : ‖ι (v 0) * z + ι (v 1)‖ ≤ Real.sqrt B :=
      Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans hv)
    calc
      ‖ι (v 1)‖ ≤ ‖ι (v 0) * z + ι (v 1)‖ + ‖ι (v 0) * z‖ :=
        norm_le_add_norm_add' (ι (v 0) * z) (ι (v 1))
      _ ≤ _ := by
        rw [norm_mul]
        exact add_le_add hz (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

/-- The heights in a Bianchi orbit above any positive threshold form a finite set. -/
theorem finite_bianchi_heights_ge (hF : Fintype.card (InfinitePlace F) = 1)
    (p : UpperHalfSpace ℂ) {r : ℝ} (hr : 0 < r) :
    {t | r ≤ t ∧ ∃ g ∈ bianchi F ι, height (g • p) = t}.Finite := by
  let H (v : Fin 2 → 𝓞 F) := height p /
    (‖ι (v 0) * (p : WithLp 2 (ℂ × ℝ)).fst + ι (v 1)‖ ^ 2 + ‖ι (v 0)‖ ^ 2 * height p ^ 2)
  refine ((finite_setOf_bianchi_denom_le ι hF p (height p / r)).image H).subset ?_
  rintro t ⟨ht, g, hg, rfl⟩
  rw [mem_bianchi_iff] at hg
  obtain ⟨A, rfl⟩ := hg
  refine ⟨A 1, ?_, (height_bianchiMap_smul ι A p).symm⟩
  rw [height_bianchiMap_smul] at ht
  have hd := (div_pos_iff_of_pos_left (height_pos p)).mp (hr.trans_le ht)
  exact (le_div_comm₀ hr hd).mp ht

/-- Every Bianchi orbit over a field with one infinite place attains its maximal height. -/
theorem exists_max_height_bianchi (hF : Fintype.card (InfinitePlace F) = 1)
    (p : UpperHalfSpace ℂ) :
    ∃ g ∈ bianchi F ι, ∀ h ∈ bianchi F ι, height (h • p) ≤ height (g • p) := by
  have hf := finite_bianchi_heights_ge ι hF p (height_pos p)
  obtain ⟨t, ⟨ht, g, hg, rfl⟩, hmax⟩ := hf.isCompact.exists_isGreatest
    ⟨height p, le_rfl, 1, (bianchi F ι).one_mem, by rw [one_smul]⟩
  refine ⟨g, hg, fun h hh ↦ ?_⟩
  rcases le_total (height p) (height (h • p)) with hp | hp
  · exact hmax ⟨hp, h, hh, rfl⟩
  · exact hp.trans ht

/-- If height-preserving moves can put the horizontal coordinate into `s`, every orbit
meets the region over `s` on or outside the unit hemisphere. This reduces the covering
step for both the Gaussian and the Eisenstein domains to planar reduction. -/
theorem exists_bianchi_smul_mem_of_horizontal (hF : Fintype.card (InfinitePlace F) = 1)
    {s : Set ℂ} (hs : ∀ q : UpperHalfSpace ℂ, ∃ h ∈ bianchi F ι,
      height (h • q) = height q ∧ (↑(h • q) : WithLp 2 (ℂ × ℝ)).fst ∈ s)
    (p : UpperHalfSpace ℂ) :
    ∃ g ∈ bianchi F ι, (↑(g • p) : WithLp 2 (ℂ × ℝ)).fst ∈ s ∧
      1 ≤ ‖(↑(g • p) : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 + height (g • p) ^ 2 := by
  obtain ⟨g, hg, hmax⟩ := exists_max_height_bianchi ι hF p
  obtain ⟨h, hh, heq, hmem⟩ := hs (g • p)
  refine ⟨h * g, (bianchi F ι).mul_mem hh hg, ?_⟩
  rw [mul_smul]
  refine ⟨hmem, ?_⟩
  -- Inversion would raise the height strictly inside the hemisphere.
  let A := SpecialLinearGroup.map (Int.castRingHom (𝓞 F)) ModularGroup.S
  have hA : bianchiMap F ι A ∈ bianchi F ι := (mem_bianchi_iff F ι).mpr ⟨A, rfl⟩
  have hle := hmax _ ((bianchi F ι).mul_mem hA ((bianchi F ι).mul_mem hh hg))
  rw [mul_smul, mul_smul, ← heq, height_bianchiMap_smul] at hle
  have hp := height_pos (h • g • p)
  apply (le_mul_iff_one_le_right hp).mp
  apply (div_le_iff₀ (by positivity)).mp
  simpa [A, SpecialLinearGroup.map_apply_coe, ModularGroup.coe_S] using hle

/-- Over a field with one infinite place, `|ι x|` raised to the multiplicity of the place is the
absolute value of the norm of `x`. -/
private theorem norm_apply_pow_mult_eq_abs_norm (hF : Fintype.card (InfinitePlace F) = 1)
    (x : 𝓞 F) :
    ‖ι x‖ ^ (InfinitePlace.mk ι).mult = |(Algebra.norm ℚ (x : F) : ℝ)| := by
  have : Subsingleton (InfinitePlace F) := Fintype.card_le_one_iff_subsingleton.mp hF.le
  have h := InfinitePlace.prod_eq_abs_norm (x : F)
  rw [Fintype.prod_subsingleton _ (InfinitePlace.mk ι), InfinitePlace.apply] at h
  rw [h, Rat.cast_abs]

/-- Over a field with one infinite place, every complex embedding sends units of `𝓞 F` to the
unit circle. -/
theorem norm_apply_eq_one_of_isUnit (hF : Fintype.card (InfinitePlace F) = 1) {u : 𝓞 F}
    (hu : IsUnit u) : ‖ι u‖ = 1 := by
  have h := norm_apply_pow_mult_eq_abs_norm ι hF u
  have hN : |(Algebra.norm ℚ (u : F) : ℝ)| = 1 := by
    have := NumberField.isUnit_iff_norm.mp hu
    rw [NumberField.RingOfIntegers.coe_norm] at this
    exact_mod_cast this
  rw [hN] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) InfinitePlace.mult_pos.ne').mp h

/-- Over a field with one infinite place, a nonzero non-unit `c` of `𝓞 F` has `|ι c|² ≥ 2`. -/
theorem two_le_sq_norm_apply (hF : Fintype.card (InfinitePlace F) = 1) {c : 𝓞 F} (hc : c ≠ 0)
    (hu : ¬IsUnit c) : 2 ≤ ‖ι c‖ ^ 2 := by
  -- `|N c|` is an integer other than `0` and `±1`
  have hN : (2 : ℝ) ≤ |(Algebra.norm ℚ (c : F) : ℝ)| := by
    have h0 : Algebra.norm ℤ c ≠ 0 := Algebra.norm_ne_zero_iff.mpr hc
    have h1 : |Algebra.norm ℤ c| ≠ 1 := fun h ↦ hu <| NumberField.isUnit_iff_norm.mpr <| by
      rw [NumberField.RingOfIntegers.coe_norm, ← Algebra.coe_norm_int]
      exact_mod_cast h
    have h2 : 2 ≤ |Algebra.norm ℤ c| := by
      have := abs_pos.mpr h0
      omega
    rw [← Algebra.coe_norm_int]
    exact_mod_cast h2
  rw [← norm_apply_pow_mult_eq_abs_norm ι hF c, InfinitePlace.mult] at hN
  split_ifs at hN
  · nlinarith
  · exact hN

/-- **Height drop.** Over a field with one infinite place, a Bianchi element `(a b; c d)` with
`c ≠ 0` strictly lowers the height of a point `(w, t)` strictly outside the unit hemisphere,
provided `w` lies in the Voronoi cell of `0` for `𝓞 F` and `|w|² ≤ 1/2`: for a unit `c`, so
`|c| = 1`, because `|c w + d| = |w + d / c| ≥ |w|`, and otherwise because `|c|² ≥ 2` and
`t² > 1/2`. -/
theorem height_bianchiMap_smul_lt (hF : Fintype.card (InfinitePlace F) = 1) {A : SL(2, 𝓞 F)}
    (hc : A 1 0 ≠ 0) {p : UpperHalfSpace ℂ}
    (hV : ∀ b : 𝓞 F, ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ≤ ‖(p : WithLp 2 (ℂ × ℝ)).fst + ι b‖)
    (hw : ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 ≤ 1 / 2)
    (h1 : 1 < ‖(p : WithLp 2 (ℂ × ℝ)).fst‖ ^ 2 + height p ^ 2) :
    height (bianchiMap F ι A • p) < height p := by
  rw [height_bianchiMap_smul]
  refine div_lt_self (height_pos p) ?_
  set w := (p : WithLp 2 (ℂ × ℝ)).fst
  by_cases hu : IsUnit (A 1 0)
  · -- `|c| = 1` and `c w + d = c (w + d / c)`
    have hn := norm_apply_eq_one_of_isUnit ι hF hu
    obtain ⟨u, hu'⟩ := hu
    have hcd : ι (A 1 0) * w + ι (A 1 1) = ι (A 1 0) * (w + ι (↑u⁻¹ * A 1 1 : 𝓞 F)) := by
      have h1 : ι (A 1 0) * ι (↑u⁻¹ : 𝓞 F) = 1 := by
        rw [← hu', ← map_mul, ← map_one ι]
        exact congrArg ι (by exact_mod_cast congrArg ((↑) : 𝓞 F → F) u.mul_inv)
      push_cast [map_mul]
      linear_combination (-ι (A 1 1)) * h1
    rw [hcd, norm_mul, hn, one_mul, one_pow, one_mul]
    nlinarith [hV (↑u⁻¹ * A 1 1), norm_nonneg w]
  · -- `|c|² ≥ 2` and `t² > 1/2`
    have h2 := two_le_sq_norm_apply ι hF hc hu
    nlinarith [sq_nonneg ‖ι (A 1 0) * w + ι (A 1 1)‖, sq_nonneg (height p)]

end TauCeti.UpperHalfSpace
