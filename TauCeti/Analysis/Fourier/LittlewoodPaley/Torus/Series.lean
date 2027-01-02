/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.PartialSum
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.SteinhausSeries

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
  exact steinhausMoment_Lp_le_of_eLpNorm (coeFn_mFourierProjectionFamily_partialSum t g)
    he (h t (mFourierCoeff g))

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
  have : (ENNReal.ofReal q).HolderConjugate (.ofReal p) := hpq.symm.ennrealOfReal
  simpa only [P, ProjectionFamily.partialSum_partialSum] using
    norm_sum_apply_le_of_dual_steinhausMoment_bound hpq
      (fun j ↦ (mFourierProjectionFamily P).partialSum (s (k j)))
      (fun j ↦ (mFourierProjectionFamily (.ofReal q)).partialSum (-(s (k j))))
      (fun j ↦ bochnerDualMap_mFourierProjectionFamily_partialSum (s (k j)))
      (steinhausMoment_partialSum_le_of_polynomial_bound (fun j ↦ -(s (k j))) (h' k hk))
      (fun j ↦ (mFourierProjectionFamily P).partialSum (s (k j)) f)

end TauCeti.UnitAddTorus
