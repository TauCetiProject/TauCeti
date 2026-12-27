/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.CurvedBoundary
public import TauCeti.Analysis.PDE.Regularity.DirichletShift.Basic


/-!
# Elliptic regularity of order `r` on domains with `C^r` boundary

On a bounded open set with `C^r` boundary, the Dirichlet problem for a uniformly elliptic operator
`-div(a ∇·)` with coefficients of class `C^{r-1}` up to the boundary satisfies the shift estimates
`|z|_{H^s(Ω)} ≤ C ‖g‖_{H^{s-2}(Ω)}` for `2 ≤ s ≤ r`, that is
`TauCeti.PDE.HasDirichletRegularity`. The Laplacian is the case of the constant coefficient `1`.

## Main results

* `TauCeti.PDE.UniformlyEllipticOn.exists_hasDirichletRegularity_of_contDiff_graph`

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.2, Theorem 5.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}

/-- The shift estimate at one order `s` on a domain with `C^{s+2}` boundary, for an energy form with
coercivity constant `α`. -/
private theorem exists_seminorm_le_of_contDiff_graph [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Opens (EuclideanSpace ℝ ι)}
    {lam Lam α : ℝ} (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (s : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (s + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hW : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W)
    (hdiff : ∀ i j, ContDiffOn ℝ (s + 1) (fun x ↦ a x i j) W) (hα : 0 < α)
    (hlower : ∀ z : W1p0 mu Omega 2,
      α * ‖z‖ ^ 2 ≤ energyFormH1 a 0 0 (z : W1p mu Omega 2) (z : W1p mu Omega 2)) :
    ∃ C, 0 ≤ C ∧ ∀ (g : Wkp mu Omega 2 s) (z : W1p0 mu Omega 2),
      IsWeakSolutionDirichlet a 0 0 (Wkp.value s g) z →
        ∃ w : Wkp mu Omega 2 (s + 2), Wkp.firstOrder (s + 1) w = (z : W1p mu Omega 2) ∧
          Wkp.seminorm (s + 2) (s + 2) le_rfl w ≤ C * ‖g‖ := by
  obtain ⟨C, hC, hest⟩ :=
    ha.exists_norm_le_norm_value_of_value_eq_value_of_contDiff_graph (mu := mu) hΩ s hbdry hW hdiff
      (b := 0) (c := 0) contDiffOn_const contDiffOn_const
  refine ⟨C * (α⁻¹ + 1), by positivity, fun g z hz ↦ ?_⟩
  have hz' := (isWeakSolutionDirichlet_iff _ _).1 hz
  obtain ⟨w, hw⟩ := ha.exists_value_eq_value_of_contDiff_graph hΩ s hbdry hW hdiff
    contDiffOn_const contDiffOn_const z.property hz'
  refine ⟨w, W1p.ext_value (by rw [Wkp.value_firstOrder, hw]), ?_⟩
  calc
    _ ≤ ‖w‖ := Wkp.seminorm_le_norm le_rfl w
    _ ≤ C * (‖W1p.value (z : W1p mu Omega 2)‖ + ‖g‖) := hest g z z.property hz' w hw
    _ ≤ C * (α⁻¹ * ‖g‖ + ‖g‖) := by
      gcongr
      refine (W1p.norm_value_le _).trans
        ((norm_le_of_isWeakSolutionDirichlet hα hlower hz).trans ?_)
      rw [div_eq_inv_mul]
      gcongr
      exact Wkp.norm_value_le s g
    _ = _ := by ring

/-- **Regularity of order `r` on domains with `C^r` boundary.** Let `Ω` be a bounded open set such
that near every boundary point, in rigid coordinates, `Ω` is the region above the graph of a `C^r`
function, and let `a` be uniformly elliptic on `Ω` with entries of class `C^{r-1}` on an open set
containing the closure of `Ω`. Then the Dirichlet problem for `-div(a ∇·)` has regularity of order
`r`, with some constant. Evans, §6.3.2, Theorem 5. -/
theorem UniformlyEllipticOn.exists_hasDirichletRegularity_of_contDiff_graph [DecidableEq ι]
    [Nonempty ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Opens (EuclideanSpace ℝ ι)} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (r : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ r γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W)
    (hdiff : ∀ i j, ContDiffOn ℝ (r - 1 : ℕ) (fun x ↦ a x i j) W) :
    ∃ C, HasDirichletRegularity mu Omega a r C := by
  have hΩW : (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W := subset_closure.trans hW
  have hcont := continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (hdiff i j).continuousOn
  have hcoeff := memLp_energyIntegrand_of_continuousOn (mu := mu) hΩ.isCompact_closure
    (hcont.mono hW) (b := 0) (c := 0) continuousOn_const continuousOn_const
  have hcoercive := ha.isCoercive_energyFormH1L0_of_measure_ne_top (gamma := 0)
    ((hcont.mono hΩW).aestronglyMeasurable Omega.isOpen.measurableSet) aestronglyMeasurable_const
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hΩ.measure_lt_top.ne hcoeff
  obtain ⟨α, hα, hcoer⟩ := id hcoercive
  have hstep (s : ℕ) : ∃ C, 0 ≤ C ∧ (s + 2 ≤ r → ∀ (g : Wkp mu Omega 2 s) (z : W1p0 mu Omega 2),
      IsWeakSolutionDirichlet a 0 0 (Wkp.value s g) z →
        ∃ w : Wkp mu Omega 2 (s + 2), Wkp.firstOrder (s + 1) w = (z : W1p mu Omega 2) ∧
          Wkp.seminorm (s + 2) (s + 2) le_rfl w ≤ C * ‖g‖) := by
    by_cases hs : s + 2 ≤ r
    swap
    · exact ⟨0, le_rfl, fun h ↦ (hs h).elim⟩
    obtain ⟨C, hC, h⟩ := exists_seminorm_le_of_contDiff_graph (mu := mu) hΩ s
      (fun x hx ↦ by
        obtain ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ, hgraph⟩ := hbdry x hx
        exact ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ.of_le (by exact_mod_cast hs), hgraph⟩)
      ha hW (fun i j ↦ (hdiff i j).of_le (by exact_mod_cast (by omega : s + 1 ≤ r - 1))) hα
      fun z ↦ by
        rw [pow_two, ← mul_assoc]
        exact (hcoer z).trans_eq (energyFormH1L0_apply hcoeff z z)
    exact ⟨C, hC, fun _ ↦ h⟩
  choose C hC hest using hstep
  refine ⟨∑ s ∈ Finset.range r, C s, hasDirichletRegularity_iff.2 fun s hs g ↦ ?_⟩
  obtain ⟨z, hz, -⟩ := existsUnique_isWeakSolutionDirichlet hcoeff hcoercive (Wkp.value s g)
  obtain ⟨w, hwz, hw⟩ := hest s hs g z hz
  exact ⟨z, hz, w, hwz, hw.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_range.2 (by omega))) (norm_nonneg g))⟩

end TauCeti.PDE
