/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
import TauCeti.Algebra.Module.ZLattice.Transference.Hyperplane
import TauCeti.Algebra.Module.ZLattice.Transference.Multiples
import TauCeti.Algebra.Module.ZLattice.Transference.NonSpanning
import TauCeti.Algebra.Module.ZLattice.Transference.ShortDual
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.NumberTheory.GeometryOfNumbers.Transference

/-!
# Transference for additive subgroups of a Euclidean space

Let `L` be an additive subgroup of a real inner product space `E` of dimension `n`, neither discrete
nor spanning in general, `x ∈ E` and `H > 0`. If `⟪y, x⟫` lies within `1 / 8` of an integer for
every vector `y` of norm at most `H` in the dual group of `L`, then `x` lies within `n² / H` of `L`
(`ZLattice.exists_mem_norm_sub_le_of_forall_dual`). In `ℝ^ι` with the standard inner product, the
same holds with sup norms in place of Euclidean norms on both sides, with `n = |ι|`
(`ZLattice.exists_mem_forall_abs_sub_le_of_forall_dual`): a sup-norm ball of radius `H` contains the
Euclidean one, and the sup norm is at most the Euclidean norm.

The proof is by induction on `n` of the claim: for every `h > 0`, if `⟪y, x⟫` lies within `1 / 8`
of an integer for every dual vector `y` with `‖y‖² ≤ n h²`, then `‖x - z‖² h² ≤ n³` for some
`z ∈ L`. In dimension `n + 1` there are three cases.

* If `L` does not span `E`, the component of `x` perpendicular to the span of `L` is small
  (`ZLattice.exists_mem_norm_sub_sq_le_of_forall_dual_of_le`), and the claim in the span applies.
* If `L` contains a vector `w ≠ 0` with `h ‖w‖ ≤ 2 (n + 1)`, the claim applies to the projections
  of `L` and `x` to the hyperplane orthogonal to `w`, and an integer multiple of `w` corrects the
  component along `w` (`Submodule.exists_mem_norm_sub_sq_mul_le_of_short_vector`).
* Otherwise `L` is a lattice with no short vector, so its dual has a short vector `w` pairing to
  one with some vector of `L` (`ZLattice.exists_mem_dual_norm_le_inner_eq_one_of_forall_le_norm`).
  A translate of `x` by `L` has a small pairing with `w`
  (`ZLattice.exists_mem_abs_inner_sub_le_of_forall_dual`). The dual tests pass to the section of
  `L` by the hyperplane orthogonal to `w`
  (`ZLattice.exists_int_abs_inner_orthogonalProjectionOnto_sub_le_of_mem_dual`), where the claim
  applies.
-/

public section

open Module Submodule
open scoped RealInnerProductSpace

namespace ZLattice

universe u

/-- The claim proved by induction on the dimension: dual tests with `‖y‖² ≤ n h²` give an
approximation with `‖x - z‖² h² ≤ n³`. -/
private def TransferenceBound (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (n : ℕ)
    (h : ℝ) : Prop :=
  ∀ (L : Submodule ℤ V) (x : V), (∀ y ∈ dual L, ‖y‖ ^ 2 ≤ n * h ^ 2 →
    ∃ k : ℤ, |⟪y, x⟫ - k| ≤ 1 / 8) → ∃ z ∈ L, ‖x - z‖ ^ 2 * h ^ 2 ≤ n ^ 3

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {h H : ℝ} {L : Submodule ℤ E} {x : E}

/-- A real number with square at most `n h²` is at most `H` when `H ≥ 0` and `H² = (n + 1) h²`. -/
private theorem le_of_sq_le_mul_sq (hH0 : 0 ≤ H) (hH : H ^ 2 = (n + 1) * h ^ 2) {y : ℝ}
    (hy : y ^ 2 ≤ n * h ^ 2) : y ≤ H :=
  le_of_sq_le_sq (by rw [hH]; nlinarith) hH0

/-- The case of the induction step in which `L` does not span `E`. -/
private theorem transferenceBound_of_span_ne_top (hh : 0 < h)
    (ih : ∀ V : Submodule ℝ E, finrank ℝ V ≤ n → TransferenceBound V n h)
    (hE : finrank ℝ E = n + 1) (hH0 : 0 < H) (hH : H ^ 2 = (n + 1) * h ^ 2)
    (hspan : span ℝ (L : Set E) ≠ ⊤)
    (htest : ∀ y ∈ dual L, ‖y‖ ≤ H → ∃ k : ℤ, |⟪y, x⟫ - k| ≤ 1 / 8) :
    ∃ z ∈ L, ‖x - z‖ ^ 2 * h ^ 2 ≤ (n + 1) ^ 3 := by
  set V := span ℝ (L : Set E)
  have hV : finrank ℝ V ≤ n := by
    have := Submodule.finrank_lt hspan
    omega
  obtain ⟨z, hz, hzB⟩ := exists_mem_norm_sub_sq_le_of_forall_dual_of_le (V := V)
    (fun v hv ↦ subset_span hv) hH0 (by norm_num) htest (B := n ^ 3 / h ^ 2) fun hV' ↦ by
      obtain ⟨z, hz, hzB⟩ := ih V hV _ _ fun y hy hyn ↦
        hV' y hy (le_of_sq_le_mul_sq hH0.le hH hyn)
      exact ⟨z, hz, (le_div_iff₀ (by positivity)).mpr hzB⟩
  refine ⟨z, hz, ?_⟩
  have hsmall : (1 / 8 / H) ^ 2 * h ^ 2 ≤ 1 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity), hH]
    nlinarith [sq_nonneg h]
  calc ‖x - z‖ ^ 2 * h ^ 2 ≤ (n ^ 3 / h ^ 2 + (1 / 8 / H) ^ 2) * h ^ 2 := by gcongr
    _ = n ^ 3 + (1 / 8 / H) ^ 2 * h ^ 2 := by field_simp
    _ ≤ (n + 1) ^ 3 := by nlinarith

/-- The case of the induction step in which `L` spans `E` and has no short nonzero vector. -/
private theorem transferenceBound_of_forall_le_norm
    (ih : ∀ V : Submodule ℝ E, finrank ℝ V ≤ n → TransferenceBound V n h)
    (hE : finrank ℝ E = n + 1) (hH0 : 0 < H) (hH : H ^ 2 = (n + 1) * h ^ 2)
    (hspan : span ℝ (L : Set E) = ⊤) (hL : ∀ v ∈ L, v ≠ 0 → finrank ℝ E ≤ h * ‖v‖)
    (htest : ∀ y ∈ dual L, ‖y‖ ≤ H → ∃ k : ℤ, |⟪y, x⟫ - k| ≤ 1 / 8) :
    ∃ z ∈ L, ‖x - z‖ ^ 2 * h ^ 2 ≤ (n + 1) ^ 3 := by
  have : Fact (finrank ℝ E = n + 1) := ⟨hE⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  obtain ⟨w, hw, hwh, z₀, hz₀, hwz₀⟩ :=
    exists_mem_dual_norm_le_inner_eq_one_of_forall_le_norm hspan hL
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hwz₀
  have hhH : h ≤ H :=
    le_of_sq_le_sq (by rw [hH]; nlinarith [sq_nonneg h]) hH0.le
  -- Translate `x` so that its pairing `s` with `w` is small.
  obtain ⟨z, hz, hs, hsH, htest'⟩ := exists_mem_abs_inner_sub_le_of_forall_dual hw
    (hwh.trans hhH) hz₀ hwz₀ (by norm_num) htest
  -- Approximate the projection of the translate by the section of `L` orthogonal to `w`.
  obtain ⟨z₁, hz₁, hz₁B⟩ := ih _ (finrank_orthogonal_span_singleton hw0).le
    (ZLattice.comap ℝ L (ℝ ∙ w)ᗮ.subtype) ((ℝ ∙ w)ᗮ.orthogonalProjectionOnto (x - z))
    fun y hy hyn ↦ by
      refine exists_int_abs_inner_orthogonalProjectionOnto_sub_le_of_mem_dual hw hz₀ hwz₀
        (R := H ^ 2) (by linarith) (fun v hv hvR ↦ htest' v hv ?_) hy ?_
      · exact le_of_sq_le_sq hvR hH0.le
      · rw [hH]
        nlinarith [pow_le_pow_left₀ (norm_nonneg w) hwh 2]
  refine ⟨z + z₁, L.add_mem hz ((ZLattice.mem_comap ℝ L _).mp hz₁), ?_⟩
  have hz₁w : ⟪w, (z₁ : E)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp z₁.property
  have hpyth : ‖x - z - z₁‖ ^ 2 =
      ‖(ℝ ∙ w)ᗮ.orthogonalProjectionOnto (x - z) - z₁‖ ^ 2 + ⟪w, x - z⟫ ^ 2 / ‖w‖ ^ 2 := by
    have := TauCeti.norm_sq_eq_norm_sq_orthogonalProjectionOnto_orthogonal_singleton_add
      (𝕜 := ℝ) w (x - z - z₁)
    simpa only [map_sub _ (x - z), orthogonalProjectionOnto_mem_subspace_eq_self,
      inner_sub_right _ (x - z), hz₁w, sub_zero, Real.norm_eq_abs, sq_abs] using this
  -- The component along `w` has squared norm at most `1 / (16 (n + 1) h²)`.
  have hw2 : 0 < ‖w‖ ^ 2 := by positivity
  have hsw : ⟪w, x - z⟫ ^ 2 / ‖w‖ ^ 2 * h ^ 2 ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hw2]
    have hsH' : (H * |⟪w, x - z⟫|) ^ 2 ≤ (2 * (1 / 8) * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsH 2
    rw [mul_pow, sq_abs, hH] at hsH'
    nlinarith [sq_nonneg ⟪w, x - z⟫, sq_nonneg h]
  rw [← sub_sub, hpyth, add_mul]
  nlinarith

/-- The claim holds in every dimension at most `n`, by induction on `n`. -/
private theorem transferenceBound (n : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      finrank ℝ E ≤ n → ∀ {h : ℝ}, 0 < h → TransferenceBound E n h := by
  induction n with
  | zero =>
    intro E _ _ _ hE h _ L x _
    have : Subsingleton E := finrank_zero_iff.mp (Nat.le_zero.mp hE)
    exact ⟨0, L.zero_mem, by simp [Subsingleton.elim x 0]⟩
  | succ n ih =>
    intro E _ _ _ hE h hh L x htest
    push_cast at htest ⊢
    by_cases hEn : finrank ℝ E ≤ n
    · obtain ⟨z, hz, hzB⟩ := ih E hEn hh L x fun y hy hyn ↦ htest y hy (by nlinarith)
      exact ⟨z, hz, hzB.trans (by gcongr; linarith)⟩
    have hE' : finrank ℝ E = n + 1 := by omega
    have ih' : ∀ V : Submodule ℝ E, finrank ℝ V ≤ n → TransferenceBound V n h :=
      fun V hV ↦ ih V hV hh
    -- Pass to tests of radius `H = √((n + 1) h²)`.
    set H := √((n + 1) * h ^ 2)
    have hH0 : 0 < H := Real.sqrt_pos.mpr (by positivity)
    have hH : H ^ 2 = (n + 1) * h ^ 2 := Real.sq_sqrt (by positivity)
    have htest' : ∀ y ∈ dual L, ‖y‖ ≤ H → ∃ k : ℤ, |⟪y, x⟫ - k| ≤ 1 / 8 := fun y hy hyH ↦
      htest y hy (hH ▸ pow_le_pow_left₀ (norm_nonneg y) hyH 2)
    by_cases hspan : span ℝ (L : Set E) = ⊤
    · by_cases hshort : ∃ w ∈ L, w ≠ 0 ∧ h * ‖w‖ ≤ 2 * (n + 1)
      · obtain ⟨w, hw, hw0, hwh⟩ := hshort
        have : Fact (finrank ℝ E = n + 1) := ⟨hE'⟩
        exact L.exists_mem_norm_sub_sq_mul_le_of_short_vector hw x hh.le (by rwa [mul_comm])
          (fun y hy hyn ↦ htest' y hy (le_of_sq_le_mul_sq hH0.le hH hyn))
          (ih' _ (finrank_orthogonal_span_singleton hw0).le _ _)
      · push Not at hshort
        refine transferenceBound_of_forall_le_norm ih' hE' hH0 hH hspan
          (fun v hv hv0 ↦ ?_) htest'
        rw [hE']
        push_cast
        linarith [hshort v hv hv0]
    · exact transferenceBound_of_span_ne_top hh ih' hE' hH0 hH hspan htest'

variable (L x) in
/-- **Transference for additive subgroups.** Let `L` be an additive subgroup of a real inner
product space of dimension `n`, neither discrete nor spanning in general, `x` a vector and
`H > 0`. If `⟪y, x⟫` lies within `1 / 8` of an integer for every vector `y` of norm at most `H`
in the dual group of `L`, then some `z ∈ L` has `‖x - z‖ ≤ n² / H`. -/
theorem exists_mem_norm_sub_le_of_forall_dual (hH : 0 < H)
    (htest : ∀ y ∈ dual L, ‖y‖ ≤ H → ∃ k : ℤ, |⟪y, x⟫ - k| ≤ 1 / 8) :
    ∃ z ∈ L, ‖x - z‖ ≤ (finrank ℝ E : ℝ) ^ 2 / H := by
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hn | hn
  · have : Subsingleton E := finrank_zero_iff.mp hn
    exact ⟨0, L.zero_mem, by simp [Subsingleton.elim x 0, hn]⟩
  set n := finrank ℝ E
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- Apply the claim at the scale `h = H / √n`, for which `n h² = H²`.
  set h := H / √n
  have hh : 0 < h := by positivity
  have hnh : n * h ^ 2 = H ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn'.le]
    field_simp
  obtain ⟨z, hz, hzB⟩ := transferenceBound n E le_rfl hh L x fun y hy hyn ↦ htest y hy <|
    le_of_sq_le_sq (hnh ▸ hyn) hH.le
  refine ⟨z, hz, le_of_sq_le_sq ?_ (by positivity)⟩
  have hsq : ((n : ℝ) ^ 2 / H) ^ 2 = n ^ 3 / h ^ 2 := by
    rw [div_pow, ← hnh]
    field_simp
  rw [hsq, le_div_iff₀ (by positivity)]
  exact hzB

variable {ι : Type*} [Fintype ι] (L : Submodule ℤ (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) in
/-- **Transference in sup norms.** Let `L` be an additive subgroup of `ℝ^ι` with the standard
inner product, `x ∈ ℝ^ι` and `H > 0`. If `⟪y, x⟫` lies within `1 / 8` of an integer for every
vector `y` of the dual group of `L` with `|y i| ≤ H` for all `i`, then some `z ∈ L` has
`|x i - z i| ≤ |ι|² / H` for all `i`. -/
theorem exists_mem_forall_abs_sub_le_of_forall_dual (hH : 0 < H)
    (htest : ∀ y ∈ dual L, (∀ i, |y i| ≤ H) → ∃ k : ℤ, |⟪y, x⟫ - k| ≤ 1 / 8) :
    ∃ z ∈ L, ∀ i, |x i - z i| ≤ (Fintype.card ι : ℝ) ^ 2 / H := by
  obtain ⟨z, hz, hxz⟩ := exists_mem_norm_sub_le_of_forall_dual L x hH fun y hy hyH ↦
    htest y hy fun i ↦ by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le y i).trans hyH
  refine ⟨z, hz, fun i ↦ ?_⟩
  rw [finrank_euclideanSpace] at hxz
  calc |x i - z i| = ‖(x - z) i‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
    _ ≤ ‖x - z‖ := PiLp.norm_apply_le _ i
    _ ≤ _ := hxz

end ZLattice
