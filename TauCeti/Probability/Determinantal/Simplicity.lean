/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.PointProcess
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-!
# Simplicity of determinantal point processes

A determinantal point process with an almost everywhere positive semidefinite kernel and a
locally integrable diagonal is simple: almost surely no point carries mass larger than one.

The kernel determinant `det [K (xᵢ, xⱼ)]` vanishes when two of the points coincide, so the
second factorial moment measure of the process, which has density `det [K (xᵢ, xⱼ)]` with
respect to `μ ⊗ μ`, gives the diagonal no mass. In count form: partition a bounded window `W`
into the cells of a finer and finer sequence of measurable partitions which eventually separates
any two distinct points. A point of mass at least two in `W` makes the count of its cell at
least two, so the probability of such a point is at most the sum over the cells `C` of
`𝔼 N(C) (N(C) - 1) = ∫_{C × C} det [K (xᵢ, xⱼ)] dμ²`. The union of the squares `C × C` decreases
to the diagonal of `W × W`, on which the determinant vanishes, and Hadamard's inequality bounds
the integral over `W × W` by `(∫_W K x x dμ)² < ∞`. Continuity from above concludes. Atoms of
the reference measure are allowed: the diagonal may have positive measure, but the integrand
vanishes there.

## Main results

* `TauCeti.IsDeterminantal.measure_exists_one_lt_apply_singleton_eq_zero`: on a bounded window
  with finite diagonal integral, almost surely no point has mass larger than one.
* `TauCeti.IsDeterminantal.ae_isSimple`: a determinantal point process with an almost everywhere
  positive semidefinite kernel and a locally integrable diagonal is simple.

## References

* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria (2024), Lemma 5.1.4 (p. 228).
-/

public section

noncomputable section

open MeasureTheory Matrix Set Function
open scoped ENNReal

namespace TauCeti

variable {Ω S 𝕜 : Type*}

/-- The cells of the partition of `W` by the first `m` coordinates of an encoding
`f : S → ℕ → Bool`: the points of `W` whose code starts with `v`. -/
private def cell (f : S → ℕ → Bool) (W : Set S) (m : ℕ) (v : Fin m → Bool) : Set S :=
  {y | y ∈ W ∧ ∀ k : Fin m, f y k = v k}

private theorem mem_cell {f : S → ℕ → Bool} {W : Set S} {m : ℕ} {v : Fin m → Bool} {y : S} :
    y ∈ cell f W m v ↔ y ∈ W ∧ ∀ k : Fin m, f y k = v k :=
  Iff.rfl

private theorem measurableSet_cell [MeasurableSpace S] {f : S → ℕ → Bool} (hf : Measurable f)
    {W : Set S} (hW : MeasurableSet W) (m : ℕ) (v : Fin m → Bool) :
    MeasurableSet (cell f W m v) := by
  have hk (k : Fin m) : MeasurableSet {y | f y k = v k} :=
    (measurable_pi_apply (k : ℕ)).comp hf (measurableSet_singleton (v k))
  simpa [cell, ofPred_and, ofPred_forall] using hW.inter (MeasurableSet.iInter hk)

private theorem pairwise_disjoint_cell (f : S → ℕ → Bool) (W : Set S) (m : ℕ) :
    Pairwise (Disjoint on cell f W m) := fun _ _ hvv' ↦
  Set.disjoint_left.2 fun _ hy hy' ↦ hvv' <| funext fun k ↦
    ((mem_cell.1 hy).2 k).symm.trans ((mem_cell.1 hy').2 k)

/-- The pairs of points of `W` whose codes agree in the first `m` coordinates: the union of the
squares of the cells of level `m`. -/
private def codeDiagonal (f : S → ℕ → Bool) (W : Set S) (m : ℕ) : Set (Fin 2 → S) :=
  {x | x 0 ∈ W ∧ x 1 ∈ W ∧ ∀ k < m, f (x 0) k = f (x 1) k}

private theorem measurableSet_codeDiagonal [MeasurableSpace S] {f : S → ℕ → Bool}
    (hf : Measurable f) {W : Set S} (hW : MeasurableSet W) (m : ℕ) :
    MeasurableSet (codeDiagonal f W m) := by
  have hev (i : Fin 2) : Measurable fun x : Fin 2 → S ↦ x i := measurable_pi_apply i
  have hcoord (i : Fin 2) (k : ℕ) : Measurable fun x : Fin 2 → S ↦ f (x i) k :=
    (measurable_pi_apply k).comp (hf.comp (hev i))
  have hmem (i : Fin 2) : Measurable fun x : Fin 2 → S ↦ x i ∈ W :=
    measurableSet_setOfPred.1 (hW.preimage (hev i))
  exact measurableSet_setOfPred.2 <| (hmem 0).and <| (hmem 1).and <|
    Measurable.forall fun k ↦ Measurable.forall fun _ ↦
      measurableSet_setOfPred.1 (measurableSet_eq_fun (hcoord 0 k) (hcoord 1 k))

private theorem antitone_codeDiagonal (f : S → ℕ → Bool) (W : Set S) :
    Antitone (codeDiagonal f W) := fun _ _ hmn _ hx ↦
  ⟨hx.1, hx.2.1, fun k hk ↦ hx.2.2 k (hk.trans_le hmn)⟩

/-- The squares of the cells of level `m` lie in the code diagonal of level `m`. -/
private theorem iUnion_pi_cell_subset (f : S → ℕ → Bool) (W : Set S) (m : ℕ) :
    ⋃ v, univ.pi (fun _ : Fin 2 ↦ cell f W m v) ⊆ codeDiagonal f W m := by
  intro x hx
  obtain ⟨v, hv⟩ := mem_iUnion.1 hx
  have h0 := mem_cell.1 (hv 0 (mem_univ _))
  have h1 := mem_cell.1 (hv 1 (mem_univ _))
  exact ⟨h0.1, h1.1, fun k hk ↦ (h0.2 ⟨k, hk⟩).trans (h1.2 ⟨k, hk⟩).symm⟩

/-- For an injective code, pairs whose codes agree at every level are pairs of equal points. -/
private theorem iInter_codeDiagonal_subset {f : S → ℕ → Bool} (hf : Injective f) (W : Set S) :
    ⋂ m, codeDiagonal f W m ⊆ {x | x 0 = x 1} := fun _ hx ↦
  hf <| funext fun k ↦ (mem_iInter.1 hx (k + 1)).2.2 k k.lt_succ_self

variable [RCLike 𝕜] [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S} {K : S → S → 𝕜} {μ : Measure S}

/-- The second factorial count moment of a single window, both indices assigned to it, is the
falling factorial `N(A) (N(A) - 1)` of its count. -/
private theorem factorialCountMoment_fin_two (ξ : PointMeasure S) (A : Set S) :
    ξ.factorialCountMoment (fun _ : Fin 1 ↦ A) (fun _ : Fin 2 ↦ 0) =
      ((ξ.count A).toNat.descFactorial 2 : ℝ≥0∞) := by
  simp [PointMeasure.factorialCountMoment_def]

/-- A point of mass larger than one in a relatively compact window makes the second factorial
count moment of the window at least one. -/
private theorem one_le_factorialCountMoment_fin_two {ξ : PointMeasure S} {A : Set S}
    (hAc : IsCompact (closure A)) {x : S} (hx : x ∈ A) (h1 : 1 < (ξ : Measure S) {x}) :
    1 ≤ ξ.factorialCountMoment (fun _ : Fin 1 ↦ A) (fun _ : Fin 2 ↦ 0) := by
  rw [factorialCountMoment_fin_two]
  have hlt : (1 : ℝ≥0∞) < ((ξ.count A).toNat : ℕ∞) := by
    rw [ENat.natCast_toNat (ξ.count_lt_top hAc).ne, PointMeasure.coe_count]
    exact h1.trans_le (measure_mono (singleton_subset_iff.2 hx))
  rw [ENat.toENNReal_coe] at hlt
  have h2 : 2 ≤ (ξ.count A).toNat := by exact_mod_cast hlt
  exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)

namespace IsDeterminantal

/-- The probability of a point of mass larger than one in a bounded window `W` is at most the
integral of the kernel determinant over the pairs of points of `W` whose codes agree in the
first `m` coordinates, for every measurable code `f`. -/
private theorem measure_exists_one_lt_apply_singleton_le (h : IsDeterminantal P N K μ)
    {f : S → ℕ → Bool} (hf : Measurable f) {W : Set S} (hW : MeasurableSet W)
    (hWc : IsCompact (closure W)) (m : ℕ) :
    P {ω | ∃ x ∈ W, 1 < (N ω : Measure S) {x}} ≤
      ∫⁻ x in codeDiagonal f W m, ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det)
        ∂(Measure.pi fun _ ↦ μ) := by
  have hCm := measurableSet_cell hf hW m
  have hCc (v : Fin m → Bool) : IsCompact (closure (cell f W m v)) :=
    hWc.of_isClosed_subset isClosed_closure (closure_mono fun _ hy ↦ hy.1)
  -- The second factorial count moments of the cells of level `m`.
  set F : (Fin m → Bool) → Ω → ℝ≥0∞ := fun v ω ↦
    (N ω).factorialCountMoment (fun _ : Fin 1 ↦ cell f W m v) (fun _ : Fin 2 ↦ 0)
  have hFm (v : Fin m → Bool) : Measurable (F v) :=
    (PointMeasure.measurable_factorialCountMoment (fun _ ↦ hCm v) _).comp h.measurable
  -- A point of mass larger than one in `W` makes the moment of its cell at least one.
  have hsub : {ω | ∃ x ∈ W, 1 < (N ω : Measure S) {x}} ⊆ {ω | 1 ≤ ∑ v, F v ω} := by
    rintro ω ⟨x, hxW, hx⟩
    let v : Fin m → Bool := fun k ↦ f x k
    exact (one_le_factorialCountMoment_fin_two (hCc v) ⟨hxW, fun _ ↦ rfl⟩ hx).trans
      (Finset.single_le_sum (f := fun v ↦ F v ω) (fun v _ ↦ zero_le) (Finset.mem_univ v))
  calc P {ω | ∃ x ∈ W, 1 < (N ω : Measure S) {x}}
      ≤ P {ω | 1 ≤ ∑ v, F v ω} := measure_mono hsub
    _ ≤ ∫⁻ ω, ∑ v, F v ω ∂P := by
        simpa using mul_meas_ge_le_lintegral₀
          (Finset.aemeasurable_fun_sum _ fun v _ ↦ (hFm v).aemeasurable) 1
    _ = ∑ v, ∫⁻ x in univ.pi (fun _ : Fin 2 ↦ cell f W m v),
          ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det) ∂(Measure.pi fun _ ↦ μ) := by
        rw [lintegral_finsetSum _ fun v _ ↦ hFm v]
        exact Finset.sum_congr rfl fun v _ ↦ h.lintegral_factorialCountMoment _ _
          (fun _ ↦ hCm v) (fun _ ↦ hCc v) Subsingleton.pairwise
    _ = ∫⁻ x in ⋃ v, univ.pi (fun _ : Fin 2 ↦ cell f W m v),
          ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det) ∂(Measure.pi fun _ ↦ μ) := by
        rw [lintegral_iUnion (fun v ↦ MeasurableSet.univ_pi fun _ ↦ hCm v), tsum_fintype]
        exact fun v v' hvv' ↦ Set.disjoint_left.2 fun x hx hx' ↦
          Set.disjoint_left.1 (pairwise_disjoint_cell f W m hvv') (hx 0 (mem_univ _))
            (hx' 0 (mem_univ _))
    _ ≤ _ := lintegral_mono_set (iUnion_pi_cell_subset f W m)

/-- **No multiple points in a window**: for a determinantal point process with an almost
everywhere positive semidefinite kernel, on a bounded window `W` over which the diagonal
`K x x` has finite integral, almost surely no point of `W` carries mass larger than one. The
event need not be measurable; its outer measure vanishes. -/
theorem measure_exists_one_lt_apply_singleton_eq_zero [SigmaFinite μ]
    [MeasurableSpace.CountablySeparated S] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) {W : Set S} (hW : MeasurableSet W) (hWc : IsCompact (closure W))
    (hfin : ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) :
    P {ω | ∃ x ∈ W, 1 < (N ω : Measure S) {x}} = 0 := by
  obtain ⟨f, hfm, hfi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated S
  set ν := (Measure.pi fun _ : Fin 2 ↦ μ).withDensity fun x ↦
    ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det)
  have hD := measurableSet_codeDiagonal hfm hW
  -- At level `0` the code diagonal is `W × W`, of finite measure by Hadamard's inequality.
  have h0 : ν (codeDiagonal f W 0) ≠ ∞ := by
    have hW2 : codeDiagonal f W 0 = univ.pi fun _ : Fin 2 ↦ W := by
      ext x
      simp [codeDiagonal, Fin.forall_fin_two]
    rw [withDensity_apply _ (hD 0), hW2, ← h.lintegral_factorialCountMoment
      (fun _ : Fin 1 ↦ W) (fun _ : Fin 2 ↦ 0) (fun _ ↦ hW) (fun _ ↦ hWc) Subsingleton.pairwise]
    refine ne_top_of_le_ne_top ?_ (h.lintegral_factorialCountMoment_le_prod hK _ _
      (fun _ ↦ hW) (fun _ ↦ hWc) Subsingleton.pairwise)
    exact ENNReal.prod_ne_top fun _ _ ↦ hfin
  -- The determinant vanishes on the limit of the code diagonals, a set of equal pairs.
  have hlim : ν (⋂ m, codeDiagonal f W m) = 0 := by
    rw [withDensity_apply _ (MeasurableSet.iInter hD)]
    refine (setLIntegral_congr_fun (MeasurableSet.iInter hD) fun x hx ↦ ?_).trans
      (lintegral_zero)
    rw [det_submatrix_eq_zero_of_apply_eq _ x (by decide : (0 : Fin 2) ≠ 1)
      (iInter_codeDiagonal_subset hfi W hx), map_zero, ENNReal.ofReal_zero]
  rw [(antitone_codeDiagonal f W).measure_iInter (fun m ↦ (hD m).nullMeasurableSet) ⟨0, h0⟩]
    at hlim
  refine le_antisymm (le_trans (le_iInf fun m ↦ ?_) hlim.le) zero_le
  rw [withDensity_apply _ (hD m)]
  exact h.measure_exists_one_lt_apply_singleton_le hfm hW hWc m

/-- **A determinantal point process is simple** (BBK Lemma 5.1.4): for an almost everywhere
positive semidefinite kernel with a locally integrable diagonal, almost surely every point has
mass at most one. -/
theorem ae_isSimple [SigmaFinite μ] [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]
    [MeasurableSpace.CountablySeparated S] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hloc : IsLocallyIntegrableDiagonal K μ) :
    ∀ᵐ ω ∂P, (N ω).IsSimple := by
  -- Cover `S` by the bounded windows `closure (compactCovering S n)`.
  have hWc (n : ℕ) : IsCompact (closure (closure (compactCovering S n))) := by
    simpa [closure_closure] using (isCompact_compactCovering S n).closure
  have hnull (n : ℕ) :
      P {ω | ∃ x ∈ closure (compactCovering S n), 1 < (N ω : Measure S) {x}} = 0 :=
    h.measure_exists_one_lt_apply_singleton_eq_zero hK isClosed_closure.measurableSet (hWc n)
      (isLocallyIntegrableDiagonal_iff.1 hloc _ isClosed_closure.measurableSet (hWc n)).ne
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null hnull)
  obtain ⟨x, hx⟩ := not_forall.1 (mt PointMeasure.isSimple_def.2 hω)
  obtain ⟨n, hn⟩ := mem_iUnion.1 (iUnion_closure_compactCovering S ▸ mem_univ x)
  exact mem_iUnion.2 ⟨n, x, hn, not_le.1 hx⟩

end IsDeterminantal

end TauCeti
