/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.PartialSum
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Blocks
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.SteinhausSeries
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.Probability.RandomSums.Duality

/-!
# Randomized Fourier block series on the torus

For a partition of the lattice into finite blocks, it suffices to bound the randomized
block projections on trigonometric polynomials in the space and its dual. These two
upper estimates yield unconditional reconstruction and two-sided bounds for the
randomized series on the product of the phase space and the torus, with no loss in
either constant. Only the embedded Bochner dual is needed.

This separates the polynomial estimates obtained by transference from the passage
to all inputs. It applies both to cubic shells and to signed bands, with the origin
included in the partition. The dual test uses the reflected blocks because the
pairing is bilinear.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.3 and 5.7, Theorems 5.7.10 and 5.7.12.
-/

public section

open MeasureTheory UnitAddTorus Filter Function
open scoped ENNReal NNReal Pointwise Topology

namespace TauCeti.UnitAddTorus

variable {d E ι : Type*} [Fintype d] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {A B : ℝ≥0}

/-- A finite randomized Fourier projection estimate on polynomials extends to all
Bochner inputs. The frequency sets may overlap or repeat. -/
theorem steinhausMoment_partialSum_le_of_polynomial_bound {n : ℕ}
    (s : Fin n → Finset (d → ℤ))
    (h : ∀ (t : Finset (d → ℤ)) (c : (d → ℤ) → E),
      eLpNorm (fun x ↦ steinhausMoment p fun j ↦
        ∑ m ∈ t, mFourier m x • (if m ∈ s j then c m else 0)) (.ofReal p) volume ≤
      A * eLpNorm (fun x ↦ ∑ m ∈ t, mFourier m x • c m) (.ofReal p) volume)
    (f : Lp E (.ofReal p) (volume : Measure (UnitAddTorus d))) :
    steinhausMoment p (fun j ↦ (mFourierProjectionFamily (.ofReal p)).partialSum (s j) f) ≤
      A * ‖f‖ := by
  let D := mFourierProjectionFamily (d := d) (E := E) (.ofReal p)
  have hp := ENNReal.one_le_ofReal.mp (Fact.out : 1 ≤ ENNReal.ofReal p)
  have hc : Continuous (fun v ↦ steinhausMoment p (fun j ↦ D.partialSum (s j) v)) :=
    (continuous_steinhausMoment hp n).comp (continuous_pi fun j ↦ (D.partialSum (s j)).continuous)
  have hd : Dense D.finiteSumsOfRanges :=
    dense_finiteSumsOfRanges_mFourierProjectionFamily ENNReal.ofReal_ne_top
  refine closure_minimal ?_ (isClosed_le hc (continuous_const.mul continuous_norm)) (hd f)
  intro x hx
  obtain ⟨t, g, rfl⟩ := (D.mem_finiteSumsOfRanges_iff x).mp hx
  rw [Set.mem_ofPred_eq, Pi.mul_apply]
  have he (j : Fin n) : ⇑(D.partialSum (s j) (D.partialSum t g)) =ᵐ[volume]
      fun x ↦ ∑ m ∈ t, mFourier m x • (if m ∈ s j then mFourierCoeff g m else 0) := by
    rw [← ContinuousLinearMap.comp_apply, D.partialSum_comp, Finset.inter_comm,
      ← D.partialSum_comp, ContinuousLinearMap.comp_apply]
    simpa only [D, mFourierCoeff_mFourierProjectionFamily_partialSum] using
      coeFn_mFourierProjectionFamily_partialSum t (D.partialSum (s j) g)
  have hb := h t (mFourierCoeff g)
  rw [← eLpNorm_congr_ae (coeFn_mFourierProjectionFamily_partialSum t g), ← Lp.eNorm_def] at hb
  have hm : ENNReal.ofReal (steinhausMoment p (fun j ↦ D.partialSum (s j) (D.partialSum t g))) =
      eLpNorm (fun x ↦ steinhausMoment p fun j ↦
        ∑ m ∈ t, mFourier m x • (if m ∈ s j then mFourierCoeff g m else 0)) (.ofReal p) volume := by
    rw [ofReal_steinhausMoment_Lp]
    apply eLpNorm_congr_ae
    filter_upwards [ae_all_iff.mpr he] with x hx
    exact congrArg (steinhausMoment p) (funext hx)
  rw [← hm] at hb
  simpa only [D, ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm,
    ENNReal.toReal_ofReal (steinhausMoment_nonneg _)] using
    ENNReal.toReal_mono (by finiteness) hb

/-- An upper estimate on reflected dual blocks bounds synthesis on the original
blocks. The estimate holds for any finite list of blocks, even with overlaps. -/
theorem norm_sum_partialSum_le_of_dual_steinhausMoment_bound
    [Fact (1 ≤ ENNReal.ofReal q)] (hpq : p.HolderConjugate q) {n : ℕ}
    (s : Fin n → Finset (d → ℤ))
    (h : ∀ g : Lp (StrongDual ℂ E) (.ofReal q) (volume : Measure (UnitAddTorus d)),
      steinhausMoment q (fun j ↦ (mFourierProjectionFamily (.ofReal q)).partialSum (-(s j)) g)
        ≤ B * ‖g‖)
    (u : Fin n → Lp E (.ofReal p) (volume : Measure (UnitAddTorus d))) :
    ‖∑ j, (mFourierProjectionFamily (.ofReal p)).partialSum (s j) (u j)‖ ≤
      B * steinhausMoment p u := by
  have : (ENNReal.ofReal q).HolderConjugate (.ofReal p) := hpq.symm.ennrealOfReal
  let T := bochnerDualMap ℂ E (volume : Measure (UnitAddTorus d)) (.ofReal p) (.ofReal q)
  refine norm_le_of_dual_pairing_bound_of_ne_top (𝕜 := ℂ) (q := .ofReal q)
    ENNReal.ofReal_ne_top _ (mul_nonneg B.coe_nonneg (steinhausMoment_nonneg _)) fun g ↦ ?_
  let v := fun j ↦ (mFourierProjectionFamily (.ofReal q)).partialSum (-(s j)) g
  have hT : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun w ↦ by
    rw [one_mul]
    exact norm_bochnerDualMap_apply_le w
  have hv : steinhausMoment q (fun j ↦ T (v j)) ≤ B * ‖g‖ :=
    (radBound_iff.mp (radBound_singleton q T) n (fun _ ↦ T) v (fun _ ↦ rfl)).trans
      ((mul_le_of_le_one_left (steinhausMoment_nonneg v) hT).trans (h g))
  have he : T g (∑ j, (mFourierProjectionFamily (.ofReal p)).partialSum (s j) (u j)) =
      ∑ j, T (v j) (u j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      bochnerDualMap_mFourierProjectionFamily_partialSum (s j) g (u j)
  rw [he]
  exact (norm_sum_apply_le_steinhausMoment_mul hpq (fun j ↦ T (v j)) u).trans
    ((mul_le_mul_of_nonneg_right hv (steinhausMoment_nonneg u)).trans_eq (mul_right_comm _ _ _))

/-- **Periodic Littlewood–Paley series from polynomial tests.** Suppose finite blocks
partition the frequency lattice. An upper randomized estimate on polynomials and
the corresponding estimate on the dual with reflected blocks imply unconditional
reconstruction in `Lᵖ` and convergence of the independently randomized projections
in product `Lᵖ`. The two bounds on the limit retain the respective test constants. -/
theorem unconditional_and_exists_steinhausSeries_of_polynomial_bounds
    (hpq : p.HolderConjugate q) {s : ι → Finset (d → ℤ)}
    (hs : Pairwise (Disjoint on s)) (hc : ∀ m, ∃ i, m ∈ s i)
    (h : ∀ {n : ℕ} (k : Fin n → ι), Injective k →
      ∀ (t : Finset (d → ℤ)) (c : (d → ℤ) → E),
      eLpNorm (fun x ↦ steinhausMoment p fun j ↦
        ∑ m ∈ t, mFourier m x • (if m ∈ s (k j) then c m else 0)) (.ofReal p) volume ≤
      A * eLpNorm (fun x ↦ ∑ m ∈ t, mFourier m x • c m) (.ofReal p) volume)
    (h' : ∀ {n : ℕ} (k : Fin n → ι), Injective k →
      ∀ (t : Finset (d → ℤ)) (c : (d → ℤ) → StrongDual ℂ E),
      eLpNorm (fun x ↦ steinhausMoment q fun j ↦
        ∑ m ∈ t, mFourier m x • (if m ∈ -(s (k j)) then c m else 0)) (.ofReal q) volume ≤
      B * eLpNorm (fun x ↦ ∑ m ∈ t, mFourier m x • c m) (.ofReal q) volume) :
    let P := ENNReal.ofReal p
    let D := (mFourierProjectionFamily (E := E) P).blocks hs
    let ν := Measure.infinitePi fun _ : ι ↦ (volume : Measure (AddCircle (1 : ℝ)))
    let μ := (volume : Measure (UnitAddTorus d))
    D.Unconditional ∧ ∀ f, ∃ F : Lp E P (ν.prod μ),
      Tendsto (fun u : Finset ι ↦ eLpNorm (fun z ↦
        (∑ i ∈ u, AddCircle.fourier (1 : ℤ) (z.1 i) • D.component i f z.2) - F z)
          P (ν.prod μ)) atTop (𝓝 0) ∧ ‖F‖ₑ ≤ A * ‖f‖ₑ ∧ ‖f‖ₑ ≤ B * ‖F‖ₑ := by
  intro P D _ _
  have : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨ENNReal.one_le_ofReal.mpr (Real.holderConjugate_iff.mp hpq.symm).1.le⟩
  have hd : Dense D.finiteSumsOfRanges := by
    rw [ProjectionFamily.finiteSumsOfRanges_blocks _ hs hc]
    exact dense_finiteSumsOfRanges_mFourierProjectionFamily ENNReal.ofReal_ne_top
  refine D.unconditional_and_exists_steinhausSeries_of_bounds hd denseRange_id ?_
  intro n k hk f
  simp only [D, ProjectionFamily.blocks_component, id_eq]
  refine ⟨steinhausMoment_partialSum_le_of_polynomial_bound (s ∘ k) (h k hk) f, ?_⟩
  simpa only [P, comp_apply, ProjectionFamily.partialSum_partialSum] using
    norm_sum_partialSum_le_of_dual_steinhausMoment_bound hpq (s ∘ k)
      (steinhausMoment_partialSum_le_of_polynomial_bound (fun j ↦ -(s (k j))) (h' k hk))
      (fun j ↦ (mFourierProjectionFamily P).partialSum (s (k j)) f)

end TauCeti.UnitAddTorus
