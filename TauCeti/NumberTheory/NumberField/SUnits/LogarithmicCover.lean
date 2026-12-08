/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.SUnits.Height
import Mathlib.Analysis.Normed.Lp.PiLp
import TauCeti.Algebra.Order.BigOperators.Sum.PosPart
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Finite covers by local logarithmic patterns

Dividing the local logarithms of a tuple of S-units by its positive absolute affine height
gives a vector of `ℓ¹` norm at most twice the number of coordinates. These vectors live in a
real space of dimension at most the rank of the multiplicative group.
`TauCeti.exists_finset_isCover_of_subset_closedBall` gives a finite collection of patterns
with an error proportional to the affine height.

The centres are themselves normalized logarithms. Each coordinate sums to zero over the
places, and the local maxima, including the constant coordinate zero, sum to one.
These are the patterns used to choose local weights for large solutions of a unit equation.

## References

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables
  which lie in a multiplicative group*, Annals of Mathematics 155 (2002),
  Corollary 8.2 and equations (9.2)–(9.6).
-/

public section

open Additive Finset IsDedekindDomain Module NumberField Real
open TauCeti.GlobalNumberFields WithLp
open scoped NNReal

namespace TauCeti.NumberField.SUnit

variable {K : Type*} [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K))) {n : ℕ}

private abbrev SUnitTuple := Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K

/-- A vector in the finite-dimensional space of local logarithms. -/
private abbrev LogVector := PiLp 1 (fun _ : Fin n × (S ⊕ InfinitePlace K) ↦ ℝ)

private noncomputable def tupleHeight (x : SUnitTuple S (n := n)) : ℝ :=
  absoluteLogHeightAff (fun i ↦ ((x i : Kˣ) : K))

private noncomputable def localLog (x : SUnitTuple S (n := n))
    (i : Fin n) (v : S ⊕ InfinitePlace K) : ℝ :=
  log (normAbs (v.map Subtype.val id) ((x i : Kˣ) : K))

/-- The degree-normalized local logarithms are additive on the multiplicative group. -/
private noncomputable def localLogHom (Γ : Subgroup (SUnitTuple S (n := n))) :
    Additive Γ →+ LogVector S (n := n) where
  toFun x := toLp 1 (fun p ↦ localLog S x.toMul.val p.1 p.2)
  map_zero' := by
    ext p
    simp [localLog]
  map_add' x y := by
    ext p
    have hn (z : Additive Γ) : normAbs (p.2.map Subtype.val id)
        ((z.toMul.val p.1 : Kˣ) : K) ≠ 0 :=
      (normAbs_pos _ (z.toMul.val p.1 : Kˣ).ne_zero).ne'
    simp [localLog, Real.log_mul, hn]

private theorem localLogHom_apply {Γ : Subgroup (SUnitTuple S (n := n))}
    (x : Additive Γ) (i : Fin n) (v : S ⊕ InfinitePlace K) :
    localLogHom S Γ x (i, v) = localLog S x.toMul.val i v :=
  (rfl)

/-- The table obtained by dividing each local logarithm by the affine height. -/
private noncomputable def logPattern (x : SUnitTuple S (n := n))
    (i : Fin n) (v : S ⊕ InfinitePlace K) : ℝ :=
  localLog S x i v / tupleHeight S x

private theorem sum_logPattern (x : SUnitTuple S (n := n)) (i : Fin n) :
    ∑ v, logPattern S x i v = 0 := by
  simp only [logPattern, ← Finset.sum_div, localLog, sum_log_normAbs, zero_div]

private theorem sum_iSup_logPattern (x : SUnitTuple S (n := n)) (hx : 0 < tupleHeight S x) :
    ∑ v, ⨆ i, Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ logPattern S x j v) i = 1 := by
  classical
  have h (v : S ⊕ InfinitePlace K) :
      (⨆ i, Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ logPattern S x j v) i) =
        (⨆ i, log (normAbs (v.map Subtype.val id)
          (Fin.cons (α := fun _ ↦ K) 1 (fun j ↦ ((x j : Kˣ) : K)) i))) / tupleHeight S x := by
    let a (i : Fin (n + 1)) := log (normAbs (v.map Subtype.val id)
      (Fin.cons (α := fun _ ↦ K) 1 (fun j ↦ ((x j : Kˣ) : K)) i))
    have ha (i : Fin (n + 1)) :
        Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ logPattern S x j v) i = a i / tupleHeight S x := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [a]
      · simp [a, logPattern, localLog]
    simp_rw [ha]
    exact (Finite.map_iSup_of_monotoneOn (s := Set.univ)
      (fun _ _ _ _ hab ↦ div_le_div_of_nonneg_right hab hx.le) (fun _ ↦ Set.mem_univ _)).symm
  simp_rw [h, ← Finset.sum_div]
  rw [← absoluteLogHeightAff_eq_sum_iSup_log_normAbs, ← tupleHeight, div_self hx.ne']

private theorem sum_abs_logPattern_le (x : SUnitTuple S (n := n)) (hx : 0 < tupleHeight S x) :
    (∑ i, ∑ v, |logPattern S x i v|) ≤ 2 * n := by
  classical
  calc
    _ = ∑ i : Fin n, 2 * ∑ v, max 0 (logPattern S x i v) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa only [nsmul_eq_mul, Nat.cast_ofNat, max_comm] using
        (two_nsmul_sum_max_eq_sum_abs univ (logPattern S x i) (sum_logPattern S x i)).symm
    _ ≤ ∑ _ : Fin n, 2 * ∑ v, ⨆ j, Fin.cons (α := fun _ ↦ ℝ) 0 (fun i ↦ logPattern S x i v) j := by
      gcongr with i _ v _
      let a := Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ logPattern S x j v)
      have ha := (Set.finite_range a).bddAbove
      exact max_le (by simpa [a] using le_ciSup ha 0) (by simpa [a] using le_ciSup ha i.succ)
    _ = _ := by
      rw [sum_iSup_logPattern S x hx]
      simp [mul_comm]

/-- Cover normalized logarithmic directions at a prescribed positive radius. The centres lie
on the same locus, so they inherit its arithmetic identities. -/
private theorem exists_logPattern_cover {Γ : Subgroup (SUnitTuple S (n := n))} {r : ℕ}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) {ε : ℝ≥0} (hε : ε ≠ 0) :
    ∃ B : Finset (Fin n → (S ⊕ InfinitePlace K) → ℝ),
      (B.card : ℝ) ≤ (1 + 4 * (n : ℝ) / ε) ^ r ∧
      (∀ m ∈ B, ∃ x : Γ, 0 < tupleHeight S x.val ∧ m = logPattern S x.val) ∧
      ∀ x : Γ, 0 < tupleHeight S x.val →
        ∃ m ∈ B, (∑ i, ∑ v, |logPattern S x.val i v - m i v|) ≤ ε := by
  classical
  let L := localLogHom S Γ
  let N := LinearMap.range L.toIntLinearMap
  let V := Submodule.span ℝ (N : Set (LogVector S (n := n)))
  have norm_eq_sum_abs (z : V) : ‖z‖ = ∑ i : Fin n, ∑ v, |(z : LogVector S) (i, v)| := by
    simp only [← Submodule.norm_coe, PiLp.norm_eq_of_L1, Fintype.sum_prod_type, Real.norm_eq_abs]
  have hV : Module.rank ℝ V ≤ r := by
    simpa using (Cardinal.lift_le.2 (Submodule.rank_span_le_rank (K := ℝ) N)).trans
      ((lift_rank_range_le L.toIntLinearMap).trans (Cardinal.lift_le.2 hr))
  let direction (x : Γ) : V := (tupleHeight S x.val)⁻¹ •
    ⟨L (ofMul x), Submodule.subset_span (LinearMap.mem_range_self L.toIntLinearMap _)⟩
  have hdir (x : Γ) (i : Fin n) (v : S ⊕ InfinitePlace K) :
      (direction x : LogVector S) (i, v) = logPattern S x.val i v := by
    simp [direction, L, localLogHom_apply, logPattern, div_eq_inv_mul]
  let A : Set V := direction '' {x : Γ | 0 < tupleHeight S x.val}
  have hA : A ⊆ Metric.closedBall (0 : V) (2 * (n : ℝ)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_eq_sum_abs]
    simpa only [hdir] using sum_abs_logPattern_le S x.val hx
  obtain ⟨C, hCA, hcover, hcard⟩ := exists_finset_isCover_of_subset_closedBall
    (r := 2 * (n : ℝ≥0)) hε (by simpa only [NNReal.coe_mul, NNReal.coe_two, NNReal.coe_natCast]
      using hA)
  let table (z : V) (i : Fin n) (v : S ⊕ InfinitePlace K) := (z : LogVector S) (i, v)
  have htable (x : Γ) : table (direction x) = logPattern S x.val :=
    funext fun i ↦ funext (hdir x i)
  have hcount : (C.card : ℝ) ≤ (1 + 4 * (n : ℝ) / ε) ^ r := by
    have htwo : (2 : ℝ) * 2 = 4 := by norm_num
    simp only [NNReal.coe_mul, NNReal.coe_two, NNReal.coe_natCast, ← mul_assoc, htwo] at hcard
    exact hcard.trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
      (finrank_le_of_rank_le hV))
  refine ⟨C.image table, (Nat.cast_le.2 Finset.card_image_le).trans hcount, ?_, ?_⟩
  · rintro m hm
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨x, hx, rfl⟩ := hCA hz
    exact ⟨x, hx, htable x⟩
  · intro x hx
    obtain ⟨z, hz, hd⟩ := Set.mem_iUnion₂.1
      (hcover.subset_iUnion_closedBall (Set.mem_image_of_mem direction hx))
    refine ⟨table z, Finset.mem_image_of_mem _ hz, ?_⟩
    have hdist := Metric.mem_closedBall.1 hd
    rw [dist_eq_norm, norm_eq_sum_abs] at hdist
    simpa only [Submodule.coe_sub, PiLp.sub_apply, hdir, table] using hdist

/-- For a group of `n`-tuples of S-units of rank at most `r` with `n > 0`, there are at most
`(1 + 8n²)^r` local logarithmic patterns. Each coordinate is balanced over the places, the
total absolute sum is at most `2n`, and the local maxima with zero sum to one. For every tuple
of positive absolute affine logarithmic height `h`, some pattern multiplied by `h` approximates
its local logarithms with total absolute error at most `h/(2n)`. -/
theorem exists_finset_forall_sum_abs_log_normAbs_sub_mul_le (hn : 0 < n)
    {Γ : Subgroup (Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)} {r : ℕ}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) :
    ∃ B : Finset (Fin n → (S ⊕ InfinitePlace K) → ℝ),
      (B.card : ℝ) ≤ (1 + 8 * (n : ℝ) ^ 2) ^ r ∧
      (∀ m ∈ B, (∀ i, ∑ v, m i v = 0) ∧ (∑ i, ∑ v, |m i v|) ≤ 2 * n ∧
        (∑ v, ⨆ i, Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ m j v) i) = 1) ∧
      ∀ x : Γ, let h := absoluteLogHeightAff (fun i ↦ ((x.val i : Kˣ) : K))
        0 < h → ∃ m ∈ B,
          (∑ i, ∑ v, |log (normAbs (v.map Subtype.val id) ((x.val i : Kˣ) : K)) - h * m i v|) ≤
            h / (2 * n) := by
  have hε_pos : (0 : ℝ) < 1 / (2 * n) :=
    one_div_pos.mpr (mul_pos two_pos (Nat.cast_pos.mpr hn))
  let ε : ℝ≥0 := ⟨1 / (2 * n), hε_pos.le⟩
  have hε : (ε : ℝ) = 1 / (2 * n) := rfl
  obtain ⟨B, hB, hcentres, hcover⟩ := exists_logPattern_cover S hr
    (NNReal.coe_ne_zero.mp (hε.trans_ne hε_pos.ne'))
  have hbound : (1 + 4 * (n : ℝ) / ε) = 1 + 8 * n ^ 2 := by
    rw [hε, div_div_eq_mul_div, div_one]
    ring
  rw [hbound] at hB
  refine ⟨B, hB, ?_, ?_⟩
  · intro m hm
    obtain ⟨x, hx, rfl⟩ := hcentres m hm
    exact ⟨sum_logPattern S x.val, sum_abs_logPattern_le S x.val hx, sum_iSup_logPattern S x.val hx⟩
  · intro x
    dsimp only
    intro hx
    have hx' : 0 < tupleHeight S x.val := by simpa only [tupleHeight] using hx
    obtain ⟨m, hm, hxm⟩ := hcover x hx'
    refine ⟨m, hm, ?_⟩
    have hscale (i : Fin n) (v : S ⊕ InfinitePlace K) :
        tupleHeight S x.val * |logPattern S x.val i v - m i v| =
          |localLog S x.val i v - tupleHeight S x.val * m i v| := by
      calc
        _ = |tupleHeight S x.val * (logPattern S x.val i v - m i v)| := by
          rw [abs_mul, abs_of_pos hx']
        _ = _ := by simp only [logPattern, mul_sub, mul_div_cancel₀ _ hx'.ne']
    have hscaled := mul_le_mul_of_nonneg_left hxm hx'.le
    rw [hε, ← mul_div_assoc, mul_one] at hscaled
    simp only [Finset.mul_sum, hscale] at hscaled
    simpa only [localLog, tupleHeight] using hscaled

end TauCeti.NumberField.SUnit
