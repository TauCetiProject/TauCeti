/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Affine
public import TauCeti.NumberTheory.Height.Local.Tuple
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Place.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.NumberTheory.Height.CommonDenominator
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Ideal
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete

/-!
# The height of a tuple of adeles

Let `K` be a number field. The **height** of a finite tuple `x : ι → 𝔸[K]` of adeles is the product
of the local heights of its components,

`adelicTupleHeight x = (∏_w euclideanLocalHeight x_w ^ mult w) * ∏ᶠ_v supLocalHeight x_v`,

over the infinite places `w` and the finite places `v` of `K`. Here `mult w = [K_w : ℝ]` and the
absolute value of `K_v` is normalised by `|π_v|_v = (N v)⁻¹`. The coordinates of `x` are integral at
all but finitely many `v`, so all but finitely many factors are `1`. This is a function on
adelic affine space `𝔸[K]^ι`, not on projective space.

The height is continuous, its sublevel sets are compact
(`TauCeti.GlobalNumberFields.isCompact_setOf_adelicTupleHeight_le`), and it grows at most
polynomially under polynomial maps defined over `K`
(`TauCeti.GlobalNumberFields.exists_adelicTupleHeight_aeval_le`). Applied to a generating family of
the coordinate ring of an affine group, these are the basic properties of the heights on its adelic
points.

## Main definitions

* `TauCeti.GlobalNumberFields.adelicTupleHeight`: the height of a finite tuple of adeles.

## Main results

* `TauCeti.GlobalNumberFields.hasFiniteMulSupport_supLocalHeight`: almost all factors are `1`.
* `TauCeti.GlobalNumberFields.euclideanLocalHeight_pow_mult_le_adelicTupleHeight`,
  `TauCeti.GlobalNumberFields.supLocalHeight_le_adelicTupleHeight`: every factor is at most the
  height.
* `TauCeti.GlobalNumberFields.adelicTupleHeight_le_mul`: a bound for the height from bounds for its
  factors.
* `TauCeti.GlobalNumberFields.coe_ideleNorm_le_adelicTupleHeight`: the idele norm of an invertible
  coordinate is at most the height.
* `TauCeti.GlobalNumberFields.continuous_adelicTupleHeight`: the height is continuous.
* `TauCeti.GlobalNumberFields.isCompact_setOf_adelicTupleHeight_le`: its sublevel sets are compact.
* `TauCeti.GlobalNumberFields.finite_setOf_adelicTupleHeight_le`: only finitely many tuples of
  elements of `K` have height at most `t`.
* `TauCeti.GlobalNumberFields.supLocalHeight_eq_of_sub_mem_integralAdeles`: the local heights at the
  finite places do not change if the coordinates change by integral finite adeles.
* `TauCeti.GlobalNumberFields.supLocalHeight_algebraMap`,
  `TauCeti.GlobalNumberFields.finprod_supLocalHeight_algebraMap`: the local heights of a tuple of
  elements of `K` at the finite places, and their product, in terms of `NumberField.FinitePlace`.
* `TauCeti.GlobalNumberFields.exists_nat_le_adelicTupleHeight`: a tuple of adeles has a common
  denominator at the finite places which is a natural number at most its height.
* `TauCeti.GlobalNumberFields.exists_adelicTupleHeight_algebraMap_le`: on tuples of elements of `K`
  the height is at most a constant times the affine height `Height.mulHeightAff`.
* `TauCeti.GlobalNumberFields.exists_adelicTupleHeight_uncurry_le`: the height of a finite family
  of tuples is at most a constant times the product of their heights.
* `TauCeti.GlobalNumberFields.exists_adelicTupleHeight_aeval_le`: the polynomial bound.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §13, p. 70, for the
  height of an adelic matrix.
-/

public section

open Filter Function Height IsDedekindDomain MvPolynomial NumberField
open scoped NumberField.AdeleRing NNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The **height** of a finite tuple of adeles: the product over the infinite places `w` of the
Euclidean local heights to the power `[K_w : ℝ]`, times the product over the finite places of the
sup local heights. -/
noncomputable def adelicTupleHeight (x : ι → 𝔸[K]) : ℝ :=
  (∏ w : InfinitePlace K, euclideanLocalHeight (fun i ↦ (x i).1 w) ^ w.mult) *
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), supLocalHeight fun i ↦ (x i).2 v

theorem adelicTupleHeight_def (x : ι → 𝔸[K]) :
    adelicTupleHeight x =
      (∏ w : InfinitePlace K, euclideanLocalHeight (fun i ↦ (x i).1 w) ^ w.mult) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), supLocalHeight fun i ↦ (x i).2 v := (rfl)

/-- The sup local height of a tuple of finite adeles is `1` at `v` exactly when the coordinates are
integral at `v`. -/
theorem supLocalHeight_eq_one_iff_mem_adicCompletionIntegers {v : HeightOneSpectrum (𝓞 K)}
    {x : ι → v.adicCompletion K} :
    supLocalHeight x = 1 ↔ ∀ i, x i ∈ v.adicCompletionIntegers K := by
  simp only [supLocalHeight_eq_one_iff, Valued.toNormedField.norm_le_one_iff,
    HeightOneSpectrum.mem_adicCompletionIntegers]

/-- All but finitely many local factors of the height of a tuple of finite adeles are `1`. -/
@[fun_prop]
theorem hasFiniteMulSupport_supLocalHeight (x : ι → 𝔸ᶠ[K]) :
    HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦ supLocalHeight fun i ↦ x i v :=
  eventually_cofinite.1 <| (eventually_all.2 fun i ↦ (x i).cofinite_mem_adicCompletionIntegers).mono
    fun _ hv ↦ supLocalHeight_eq_one_iff_mem_adicCompletionIntegers.2 hv

private theorem one_le_prod_euclideanLocalHeight (x : ι → 𝔸[K]) :
    1 ≤ ∏ w : InfinitePlace K, euclideanLocalHeight (fun i ↦ (x i).1 w) ^ w.mult :=
  Finset.one_le_prod₀ fun _ _ ↦ one_le_pow₀ (one_le_euclideanLocalHeight _)

private theorem one_le_finprod_supLocalHeight (x : ι → 𝔸ᶠ[K]) :
    1 ≤ ∏ᶠ v : HeightOneSpectrum (𝓞 K), supLocalHeight fun i ↦ x i v :=
  one_le_finprod fun _ ↦ one_le_supLocalHeight _

theorem one_le_adelicTupleHeight (x : ι → 𝔸[K]) : 1 ≤ adelicTupleHeight x :=
  one_le_mul_of_one_le_of_one_le (one_le_prod_euclideanLocalHeight x)
    (one_le_finprod_supLocalHeight fun i ↦ (x i).2)

theorem adelicTupleHeight_pos (x : ι → 𝔸[K]) : 0 < adelicTupleHeight x :=
  one_pos.trans_le (one_le_adelicTupleHeight x)

/-- The factor at an infinite place is at most the height. -/
theorem euclideanLocalHeight_pow_mult_le_adelicTupleHeight (x : ι → 𝔸[K]) (w : InfinitePlace K) :
    euclideanLocalHeight (fun i ↦ (x i).1 w) ^ w.mult ≤ adelicTupleHeight x := by
  refine le_trans ?_ (le_mul_of_one_le_right
    (zero_le_one.trans (one_le_prod_euclideanLocalHeight x))
    (one_le_finprod_supLocalHeight fun i ↦ (x i).2))
  simpa using Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ {w})
    (fun w _ ↦ (pow_pos (euclideanLocalHeight_pos fun i ↦ (x i).1 w) w.mult).le)
    fun w _ _ ↦ one_le_pow₀ (one_le_euclideanLocalHeight fun i ↦ (x i).1 w)

/-- The Euclidean local height at an infinite place is at most the height. -/
theorem euclideanLocalHeight_le_adelicTupleHeight (x : ι → 𝔸[K]) (w : InfinitePlace K) :
    euclideanLocalHeight (fun i ↦ (x i).1 w) ≤ adelicTupleHeight x :=
  (le_self_pow₀ (one_le_euclideanLocalHeight _) w.mult_ne_zero).trans
    (euclideanLocalHeight_pow_mult_le_adelicTupleHeight x w)

/-- The factor at a finite place is at most the height. -/
theorem supLocalHeight_le_adelicTupleHeight (x : ι → 𝔸[K]) (v : HeightOneSpectrum (𝓞 K)) :
    supLocalHeight (fun i ↦ (x i).2 v) ≤ adelicTupleHeight x := by
  refine le_trans ?_ (le_mul_of_one_le_left
    (zero_le_one.trans (one_le_finprod_supLocalHeight fun i ↦ (x i).2))
    (one_le_prod_euclideanLocalHeight x))
  simpa using Finset.prod_le_finprod_of_one_le₀ {v}
    (hasFiniteMulSupport_supLocalHeight fun i ↦ (x i).2) (fun _ _ ↦ (supLocalHeight_pos _).le)
    fun _ _ ↦ one_le_supLocalHeight _

/-- The height of the empty tuple is `1`. -/
@[simp]
theorem adelicTupleHeight_of_isEmpty [IsEmpty ι] (x : ι → 𝔸[K]) : adelicTupleHeight x = 1 := by
  simp [adelicTupleHeight]

/-- The height does not depend on the order of the coordinates. -/
@[simp]
theorem adelicTupleHeight_comp_equiv (x : ι → 𝔸[K]) (e : κ ≃ ι) :
    adelicTupleHeight (x ∘ e) = adelicTupleHeight x := by
  unfold adelicTupleHeight
  congr 1
  · exact Finset.prod_congr rfl fun w _ ↦
      congrArg (· ^ w.mult) (euclideanLocalHeight_comp_equiv (fun i ↦ (x i).1 w) e)
  · exact finprod_congr fun v ↦ supLocalHeight_comp_equiv (fun i ↦ (x i).2 v) e

/-- **Place-by-place comparison.** If every factor of the height of `x` is at most the product of
two numbers, almost all equal to `1` at the finite places, then the height of `x` is at most the
product of the two products over all places. -/
theorem adelicTupleHeight_le_mul {x : ι → 𝔸[K]} {a b : InfinitePlace K → ℝ}
    {c d : HeightOneSpectrum (𝓞 K) → ℝ} (hc : HasFiniteMulSupport c) (hd : HasFiniteMulSupport d)
    (hinf : ∀ w, euclideanLocalHeight (fun i ↦ (x i).1 w) ^ w.mult ≤ a w * b w)
    (hfin : ∀ v, supLocalHeight (fun i ↦ (x i).2 v) ≤ c v * d v) :
    adelicTupleHeight x ≤ ((∏ w, a w) * ∏ᶠ v, c v) * ((∏ w, b w) * ∏ᶠ v, d v) := by
  have hpos (w : InfinitePlace K) : 0 ≤ euclideanLocalHeight (fun i ↦ (x i).1 w) ^ w.mult :=
    pow_nonneg (euclideanLocalHeight_pos _).le _
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← finprod_mul_distrib hc hd]
  exact mul_le_mul (Finset.prod_le_prod₀ (fun w _ ↦ hpos w) fun w _ ↦ hinf w)
    (finprod_le_finprod₀ (hasFiniteMulSupport_supLocalHeight fun i ↦ (x i).2)
      (fun _ ↦ (supLocalHeight_pos _).le) (hc.fun_mul hd) hfin)
    (finprod_nonneg fun _ ↦ (supLocalHeight_pos _).le)
    (Finset.prod_nonneg fun w _ ↦ (hpos w).trans (hinf w))

/-- **The idele norm is bounded by the height**: if a coordinate of `x` is an idele `u`, then
`‖u‖` is at most the height of `x`. -/
theorem coe_ideleNorm_le_adelicTupleHeight {x : ι → 𝔸[K]} {i : ι} {u : IdeleGroup (𝓞 K) K}
    (hi : x i = (u : 𝔸[K])) :
    ((ideleNorm u : ℝ≥0) : ℝ) ≤ adelicTupleHeight x := by
  rw [coe_ideleNorm, adelicTupleHeight_def]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun w _ ↦ by simp) fun w _ ↦ ?_)
    (finprod_le_finprod₀ (hasFiniteMulSupport_norm_ideleFiniteCoord u) (fun _ ↦ norm_nonneg _)
      (hasFiniteMulSupport_supLocalHeight fun i ↦ (x i).2) fun v ↦ ?_)
    (finprod_nonneg fun _ ↦ norm_nonneg _)
    (Finset.prod_nonneg fun w _ ↦ pow_nonneg (euclideanLocalHeight_pos _).le _)
  · rw [InfinitePlace.completionNormalizedAbsValue_apply, w.coe_ideleInfiniteCoord, ← hi]
    gcongr
    exact norm_apply_le_euclideanLocalHeight (fun i ↦ (x i).1 w) i
  · rw [v.coe_ideleFiniteCoord, ← hi]
    exact norm_apply_le_supLocalHeight (fun i ↦ (x i).2 v) i

/-! ### Continuity -/

/-- The local height at a finite place does not change if the coordinates change by integral finite
adeles. -/
theorem supLocalHeight_eq_of_sub_mem_integralAdeles {x y : ι → 𝔸ᶠ[K]}
    (h : ∀ i, y i - x i ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K) (v : HeightOneSpectrum (𝓞 K)) :
    supLocalHeight (fun i ↦ y i v) = supLocalHeight fun i ↦ x i v := by
  rw [← supLocalHeight_add_of_norm_le_one (x := fun i ↦ x i v) (u := fun i ↦ (y i - x i) v) fun i ↦
    Valued.toNormedField.norm_le_one_iff.2 (FiniteAdeleRing.mem_integralAdeles.1 (h i) v)]
  congr 1
  ext i
  simp

/-- The finite part of the height is unchanged by adding a tuple of integral finite adeles, so it is
locally constant. -/
private theorem isLocallyConstant_finprod_supLocalHeight :
    IsLocallyConstant fun x : ι → 𝔸ᶠ[K] ↦
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), supLocalHeight fun i ↦ x i v := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  have hopen :
      IsOpen {y : ι → 𝔸ᶠ[K] | ∀ i, y i - x i ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).preimage (by fun_prop)
  filter_upwards [hopen.mem_nhds fun i ↦ by simp] with y hy
  exact finprod_congr (supLocalHeight_eq_of_sub_mem_integralAdeles hy)

/-- **The height of a tuple of adeles is continuous.** -/
@[fun_prop]
theorem continuous_adelicTupleHeight : Continuous (adelicTupleHeight : (ι → 𝔸[K]) → ℝ) := by
  refine Continuous.mul (continuous_finsetProd _ fun w _ ↦ Continuous.pow ?_ _) ?_
  · exact continuous_euclideanLocalHeight.comp <| continuous_pi fun i ↦
      (continuous_apply w).comp (continuous_fst.comp (continuous_apply i))
  · exact isLocallyConstant_finprod_supLocalHeight.continuous.comp <| continuous_pi fun i ↦
      continuous_snd.comp (continuous_apply i)

/-! ### Common denominators -/

/-- The local height at a finite place `v` of a tuple of elements of `K`, in terms of Mathlib's
absolute value `FinitePlace.mk v`. -/
theorem supLocalHeight_algebraMap (v : HeightOneSpectrum (𝓞 K)) (x : ι → K) :
    supLocalHeight (fun i ↦ algebraMap K 𝔸ᶠ[K] (x i) v) =
      max (⨆ i, FinitePlace.mk v (x i)) 1 := by
  have h (i : ι) : ‖algebraMap K 𝔸ᶠ[K] (x i) v‖ = FinitePlace.mk v (x i) := by
    rw [FiniteAdeleRing.algebraMap_apply, ← FinitePlace.embedding_apply, ← FinitePlace.mk_apply]
  refine le_antisymm ((supLocalHeight_le_iff (le_max_right _ _)).2 fun i ↦ ?_)
    (max_le (Real.iSup_le (fun i ↦ ?_) (supLocalHeight_pos _).le) (one_le_supLocalHeight _))
  · rw [h]
    exact (le_ciSup (f := fun i ↦ FinitePlace.mk v (x i)) (Set.finite_range _).bddAbove i).trans
      (le_max_left _ _)
  · rw [← h]
    exact norm_apply_le_supLocalHeight (fun i ↦ algebraMap K 𝔸ᶠ[K] (x i) v) i

/-- The finite part of the height of a tuple of elements of `K`, as a product over Mathlib's finite
places. -/
theorem finprod_supLocalHeight_algebraMap (x : ι → K) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), supLocalHeight (fun i ↦ algebraMap K 𝔸ᶠ[K] (x i) v) =
      ∏ᶠ v : FinitePlace K, max (⨆ i, v (x i)) 1 := by
  rw [← FinitePlace.finprod_comp_mk]
  exact finprod_congr fun v ↦ supLocalHeight_algebraMap v x

/-- **A common denominator bounded by the height.** For a finite tuple `x` of adeles there is a
nonzero natural number `m`, at most the height of `x`, such that all the `m x_i` are integral at the
finite places. -/
theorem exists_nat_le_adelicTupleHeight (x : ι → 𝔸[K]) :
    ∃ m : ℕ, m ≠ 0 ∧ (m : ℝ) ≤ adelicTupleHeight x ∧
      ∀ i, (m : 𝔸ᶠ[K]) * (x i).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K := by
  choose y hy using fun i ↦ FiniteAdeleRing.exists_sub_algebraMap_mem_integralAdeles (x i).2
  refine ⟨_, NumberField.absNorm_colon_range_ne_zero y, ?_, fun i ↦ ?_⟩
  · rw [absNorm_colon_range_eq_finprod, ← finprod_supLocalHeight_algebraMap, adelicTupleHeight_def,
      finprod_congr (supLocalHeight_eq_of_sub_mem_integralAdeles hy)]
    exact le_mul_of_one_le_left (finprod_nonneg fun _ ↦ (supLocalHeight_pos _).le)
      (Finset.one_le_prod₀ fun _ _ ↦ one_le_pow₀ (one_le_euclideanLocalHeight _))
  · have h := (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 K) _).2
      ((IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1
        (NumberField.isIntegral_absNorm_colon_range_mul y i))
    rw [map_mul, map_natCast] at h
    rw [← sub_add_cancel (x i).2 (algebraMap K 𝔸ᶠ[K] (y i)), mul_add]
    exact add_mem (mul_mem (natCast_mem _ _) (hy i)) h

/-! ### Properness -/

/-- The tuples of adeles of height at most `t` have a common denominator: some nonzero `d ∈ 𝓞 K`
makes all their coordinates integral at every finite place. -/
private theorem exists_ne_zero_forall_mul_mem_integralAdeles (t : ℝ) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ x : ι → 𝔸[K], adelicTupleHeight x ≤ t → ∀ i,
      algebraMap K 𝔸ᶠ[K] d * (x i).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K := by
  refine ⟨(⌊t⌋₊.factorial : ℕ), Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _), fun x hx i ↦ ?_⟩
  obtain ⟨m, hm0, hm, h⟩ := exists_nat_le_adelicTupleHeight x
  obtain ⟨n, hn⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hm0) (Nat.le_floor (hm.trans hx))
  have hmul : algebraMap K 𝔸ᶠ[K] ((⌊t⌋₊.factorial : ℕ) : 𝓞 K) * (x i).2 =
      n * (m * (x i).2) := by
    rw [hn]
    push_cast
    ring
  rw [hmul]
  exact mul_mem (natCast_mem _ _) (h i)

/-- **The height of a tuple of adeles is proper**: the tuples of height at most `t` form a compact
set. -/
theorem isCompact_setOf_adelicTupleHeight_le (t : ℝ) :
    IsCompact {x : ι → 𝔸[K] | adelicTupleHeight x ≤ t} := by
  obtain ⟨d, hd0, hd⟩ := exists_ne_zero_forall_mul_mem_integralAdeles (K := K) (ι := ι) t
  have hdK : (d : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hd0
  -- after multiplication by `d`, these tuples lie in a box, which is compact
  let r : ℝ≥0 := (∑ w : InfinitePlace K, w (d : K)).toNNReal * t.toNNReal
  let a : 𝔸[K] := algebraMap K 𝔸[K] (d : K)
  let b : 𝔸[K] := algebraMap K 𝔸[K] (d : K)⁻¹
  have hba : b * a = 1 := by rw [← map_mul, inv_mul_cancel₀ hdK, map_one]
  have hC : IsCompact ((fun (y : ι → 𝔸[K]) i ↦ b * y i) ''
      Set.univ.pi fun _ ↦ closedAdeleBox K r) :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedAdeleBox K r).image (by fun_prop)
  refine hC.of_isClosed_subset (isClosed_le continuous_adelicTupleHeight continuous_const)
    fun x hx ↦ ⟨fun i ↦ a * x i, fun i _ ↦ mem_closedAdeleBox.2 ⟨fun w ↦ ?_, ?_⟩, ?_⟩
  · have hxt : ‖(x i).1 w‖ ≤ t := (norm_apply_le_euclideanLocalHeight (fun i ↦ (x i).1 w) i).trans
      ((euclideanLocalHeight_le_adelicTupleHeight x w).trans hx)
    have ha : ‖a.1 w‖ = w (d : K) := by
      rw [AdeleRing.algebraMap_fst_def, InfiniteAdeleRing.norm_algebraMap_apply]
    rw [AdeleRing.fst_mul, InfiniteAdeleRing.mul_apply, norm_mul, ha, NNReal.coe_mul,
      Real.coe_toNNReal _ (Finset.sum_nonneg fun w _ ↦ apply_nonneg w _),
      Real.coe_toNNReal _ ((norm_nonneg _).trans hxt)]
    exact mul_le_mul (Finset.single_le_sum (f := fun w : InfinitePlace K ↦ w (d : K))
      (fun w _ ↦ apply_nonneg w _) (Finset.mem_univ w)) hxt (norm_nonneg _)
      (Finset.sum_nonneg fun w _ ↦ apply_nonneg w _)
  · rw [AdeleRing.snd_mul, AdeleRing.algebraMap_snd_def]
    exact hd x hx i
  · ext1 i
    simp only [← mul_assoc, hba, one_mul]

/-- **Northcott property.** Only finitely many tuples of elements of `K` have height at most `t`. -/
theorem finite_setOf_adelicTupleHeight_le (t : ℝ) :
    {x : ι → K | adelicTupleHeight (algebraMap K 𝔸[K] ∘ x) ≤ t}.Finite :=
  finite_setOf_comp_mem_of_isCompact (isCompact_setOf_adelicTupleHeight_le t)

/-! ### Comparison with the affine height -/

-- This bounds the sum of `card ι` squares, each at most `M ^ 2`.
private theorem card_mul_sq_le (ι : Type*) [Fintype ι] (M : ℝ) :
    Fintype.card ι * M ^ 2 ≤ ((1 + Fintype.card ι) * M) ^ 2 := by
  rw [mul_pow]
  gcongr
  nlinarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]

variable (K ι) in
/-- The height of a tuple of elements of `K`, seen in the adeles, is at most a constant times its
affine height. -/
theorem exists_adelicTupleHeight_algebraMap_le :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ x : ι → K, adelicTupleHeight (algebraMap K 𝔸[K] ∘ x) ≤ C * mulHeightAff x := by
  let c : ℝ := 1 + Fintype.card ι
  have hc : 1 ≤ c := le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine ⟨∏ w : InfinitePlace K, c ^ w.mult, Finset.one_le_prod₀ fun _ _ ↦ one_le_pow₀ hc,
    fun x ↦ ?_⟩
  rw [mulHeightAff_eq, prod_nonarchAbsVal_eq fun v ↦ max (⨆ i, v (x i)) 1,
    prod_archAbsVal_eq fun v ↦ max (⨆ i, v (x i)) 1, adelicTupleHeight_def, ← mul_assoc,
    ← Finset.prod_mul_distrib]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (euclideanLocalHeight_pos _).le _)
    fun w _ ↦ ?_) (finprod_supLocalHeight_algebraMap x).le
    (finprod_nonneg fun _ ↦ (supLocalHeight_pos _).le) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  rw [← mul_pow]
  refine pow_le_pow_left₀ (euclideanLocalHeight_pos _).le ?_ _
  set M := max (⨆ i, w.val (x i)) 1
  have hM : 1 ≤ M := le_max_right _ _
  have hb (i : ι) : ‖(algebraMap K 𝔸[K] (x i)).1 w‖ ≤ M := by
    rw [AdeleRing.algebraMap_fst_def, InfiniteAdeleRing.norm_algebraMap_apply]
    exact (le_ciSup (f := fun i ↦ w.val (x i)) (Set.finite_range _).bddAbove i).trans
      (le_max_left _ _)
  refine (euclideanLocalHeight_le_iff (one_le_mul_of_one_le_of_one_le hc hM)).2 ?_
  calc ∑ i, ‖(algebraMap K 𝔸[K] (x i)).1 w‖ ^ 2 ≤ ∑ _i : ι, M ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
    _ = Fintype.card ι * M ^ 2 := by simp
    _ ≤ (c * M) ^ 2 := card_mul_sq_le ι _

/-! ### Families of tuples -/

variable (K ι κ) in
/-- The height of the tuple formed by all the coordinates of a finite family of tuples `x i` is at
most a constant times the product of the heights of the `x i`. -/
theorem exists_adelicTupleHeight_uncurry_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ι → κ → 𝔸[K],
      adelicTupleHeight (fun p : ι × κ ↦ x p.1 p.2) ≤ C * ∏ i, adelicTupleHeight (x i) := by
  let c : ℝ := 1 + Fintype.card ι
  have hc : 1 ≤ c := le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine ⟨∏ w : InfinitePlace K, c ^ w.mult, Finset.one_le_prod₀ fun _ _ ↦ one_le_pow₀ hc,
    fun x ↦ ?_⟩
  have hs (i : ι) := hasFiniteMulSupport_supLocalHeight fun k ↦ (x i k).2
  have hprod : ∏ i, adelicTupleHeight (x i) =
      (∏ w : InfinitePlace K, ∏ i, euclideanLocalHeight (fun k ↦ (x i k).1 w) ^ w.mult) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ∏ i, supLocalHeight fun k ↦ (x i k).2 v := by
    simp_rw [finprod_prod_comm _ _ fun i _ ↦ hs i, adelicTupleHeight_def]
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
  have hle {f : ι → ℝ} (hf : ∀ i, 1 ≤ f i) (i : ι) : f i ≤ ∏ i, f i := by
    simpa using Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ {i})
      (fun i _ ↦ zero_le_one.trans (hf i)) fun i _ _ ↦ hf i
  rw [hprod, ← mul_one (∏ w, c ^ _), ← finprod_one (α := HeightOneSpectrum (𝓞 K))]
  refine adelicTupleHeight_le_mul (by simp [HasFiniteMulSupport])
    (Filter.eventually_cofinite.1 ?_) (fun w ↦ ?_) fun v ↦ ?_
  · refine (Filter.eventually_all.2 fun i ↦ Filter.eventually_cofinite.2 (hs i)).mono fun v hv ↦ ?_
    exact Finset.prod_eq_one fun i _ ↦ hv i
  · let P := ∏ i, euclideanLocalHeight fun k ↦ (x i k).1 w
    have hP : 1 ≤ P := Finset.one_le_prod₀ fun _ _ ↦ one_le_euclideanLocalHeight _
    rw [Finset.prod_pow, ← mul_pow]
    refine pow_le_pow_left₀ (euclideanLocalHeight_pos _).le
      ((euclideanLocalHeight_le_iff (one_le_mul_of_one_le_of_one_le hc hP)).2 ?_) _
    calc ∑ p : ι × κ, ‖(x p.1 p.2).1 w‖ ^ 2 = ∑ i, ∑ k, ‖(x i k).1 w‖ ^ 2 :=
          Fintype.sum_prod_type _
      _ ≤ ∑ _i : ι, P ^ 2 := Finset.sum_le_sum fun i _ ↦
          (sum_norm_sq_le_euclideanLocalHeight_sq _).trans <| pow_le_pow_left₀
            (euclideanLocalHeight_pos _).le
              (hle (f := fun i ↦ euclideanLocalHeight fun k ↦ (x i k).1 w)
                (fun _ ↦ one_le_euclideanLocalHeight _) i) 2
      _ = Fintype.card ι * P ^ 2 := by simp
      _ ≤ (c * P) ^ 2 := card_mul_sq_le ι _
  · rw [one_mul, supLocalHeight_le_iff (Finset.one_le_prod₀ fun _ _ ↦ one_le_supLocalHeight _)]
    exact fun p ↦ (norm_apply_le_supLocalHeight (fun k ↦ (x p.1 k).2 v) p.2).trans
      (hle (f := fun i ↦ supLocalHeight fun k ↦ (x i k).2 v) (fun _ ↦ one_le_supLocalHeight _) p.1)

/-! ### Polynomial maps -/

/-- **Polynomial maps at the finite places.** For polynomials `p j` over `K` of total degree at most
`N` there are constants `c v ≥ 1`, almost all equal to `1`, such that at every finite place `v` the
sup local height of `(p j (x))_j` is at most `c v` times the `N`-th power of that of `x`. -/
theorem exists_supLocalHeight_aeval_le {p : κ → MvPolynomial ι K} {N : ℕ}
    (hp : ∀ j, (p j).totalDegree ≤ N) :
    ∃ c : HeightOneSpectrum (𝓞 K) → ℝ, (∀ v, 1 ≤ c v) ∧ HasFiniteMulSupport c ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)) (x : ι → v.adicCompletion K),
        supLocalHeight (fun j ↦ aeval x (p j)) ≤ c v * supLocalHeight x ^ N :=
  ⟨fun v ↦ supLocalHeight (algebraMap K (v.adicCompletion K) ∘ coeffFamily p),
    fun _ ↦ one_le_supLocalHeight _,
    by simpa only [comp_def, FiniteAdeleRing.algebraMap_apply_eq_algebraMap] using
      hasFiniteMulSupport_supLocalHeight (algebraMap K 𝔸ᶠ[K] ∘ coeffFamily p),
    fun _ x ↦ supLocalHeight_aeval_le hp x⟩

/-- **Polynomial maps on adelic affine space.** If the polynomials `p j` over `K` have total degree
at most `N`, then for some `C ≥ 1` the height of `(p j (x))_j` is at most `C` times the `N`-th power
of the height of `x`, for every tuple `x` of adeles. -/
theorem exists_adelicTupleHeight_aeval_le {p : κ → MvPolynomial ι K} {N : ℕ}
    (hp : ∀ j, (p j).totalDegree ≤ N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ι → 𝔸[K],
      adelicTupleHeight (fun j ↦ aeval x (p j)) ≤ C * adelicTupleHeight x ^ N := by
  obtain ⟨c, hc1, hcfin, hc⟩ := exists_supLocalHeight_aeval_le hp
  let Cinf (w : InfinitePlace K) : ℝ := 1 + ∑ s, ‖algebraMap K w.Completion (coeffFamily p s)‖
  have hCinf (w : InfinitePlace K) : 1 ≤ Cinf w :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine ⟨(∏ w, Cinf w ^ w.mult) * ∏ᶠ v, c v, one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ ↦ one_le_pow₀ (hCinf w)) (one_le_finprod hc1), fun x ↦ ?_⟩
  have hinf (w : InfinitePlace K) (j : κ) :
      (aeval x (p j)).1 w = aeval (fun i ↦ (x i).1 w) (p j) := by
    simpa using comp_aeval_apply x (AdeleRing.infiniteProj K w : 𝔸[K] →ₐ[K] w.Completion) (p j)
  have hfin (v : HeightOneSpectrum (𝓞 K)) (j : κ) :
      (aeval x (p j)).2 v = aeval (fun i ↦ (x i).2 v) (p j) := by
    simpa using comp_aeval_apply x (AdeleRing.proj K v : 𝔸[K] →ₐ[K] v.adicCompletion K) (p j)
  have hsupp := hasFiniteMulSupport_supLocalHeight fun i ↦ (x i).2
  rw [adelicTupleHeight_def x, mul_pow, ← Finset.prod_pow, finprod_pow hsupp]
  refine adelicTupleHeight_le_mul hcfin (hsupp.fun_pow N) (fun w ↦ ?_) fun v ↦ ?_
  · simp only [hinf]
    rw [pow_right_comm, ← mul_pow]
    exact pow_le_pow_left₀ (euclideanLocalHeight_pos _).le (euclideanLocalHeight_aeval_le hp _) _
  · simpa only [hfin] using hc v _

end TauCeti.GlobalNumberFields
