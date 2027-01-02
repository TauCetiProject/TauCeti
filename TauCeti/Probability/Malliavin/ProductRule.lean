/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Divergence
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.Probability.Malliavin.Derivative.ProductRule

/-!
# Product rules for the divergence

Let `W` be an isonormal Gaussian process on a real Hilbert space `H`. The divergence `δ` is the
adjoint of the Malliavin derivative `D`. For `F ∈ 𝔻^{1,2}` and `u` in the domain of `δ`, if `F u`
and `F δ(u) − ⟪DF, u⟫` are square integrable, the latter expression is a divergence of `F u`.
The Wiener integral `W h` is a divergence of the constant process `h`, and
`F W h − ⟪DF, h⟫` is a divergence of `F h`. When `gaussianL2 W P = ⊤`, divergences are
unique, so these expressions equal `δ(F u)`, `δ(h)` and `δ(F h)`, respectively.

## Main results

* `TauCeti.IsIsonormal.isDivergence_smul` and `TauCeti.IsIsonormal.isDivergence_smul_const`
  give the divergence relation for the products.
* `TauCeti.IsIsonormal.divergence_smul` and `TauCeti.IsIsonormal.divergence_smul_const`
  give the formulas for `δ` under the generation hypothesis `gaussianL2 W P = ⊤`.

## Implementation notes

It suffices to test against compactly supported smooth cylinder functionals `G`.
Their bounded values and gradients let us apply the graph product rule directly to `F G`.
Testing the original divergence on that pair and splitting the Leibniz derivative gives the
duality identity for `F u`.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006,
  Propositions 1.3.3–1.3.4, p. 39.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Proposition 2.5.4, p. 34.
* G. Da Prato, *Introduction to Stochastic Analysis and Malliavin Calculus*, Edizioni della
  Normale, 2014, Proposition 3.15, p. 34.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

/-! ### The product rule for the divergence -/

/-- **Factoring a scalar out of a divergence.** Let `W` be an isonormal process on a complete
inner product space, `F ∈ 𝔻^{1,2}` and `V` a divergence of `u`. If `F u` and
`F V − ⟪DF, u⟫` are square integrable, then `F V − ⟪DF, u⟫` is a divergence of `F u`. -/
theorem IsIsonormal.isDivergence_smul [CompleteSpace H] (hW : IsIsonormal W P)
    {F V : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) {u : Lp H 2 P} (hV : IsDivergence W P u V)
    (hFu : MemLp (fun ω ↦ F ω • u ω) 2 P)
    (hR : MemLp (fun ω ↦ F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫) 2 P) :
    IsDivergence W P (toL2 P fun ω ↦ F ω • u ω)
      (toL2 P fun ω ↦ F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫) := by
  have := hW.isProbabilityMeasure
  -- It suffices to test against compactly supported smooth cylinders `G`.
  refine hW.isDivergence_of_forall_hasCompactSupport dense_univ
    fun x n k f _ hf hfc hG hDG ↦ ?_
  obtain ⟨G, DG⟩ := x
  dsimp only at hG hDG ⊢
  rw [L2.inner_eq_integral_mul (Filter.EventuallyEq.refl _ _), L2.inner_def]
  obtain ⟨FG, D, hFG, hD, hgraph⟩ := exists_mk_mem_malliavinGraph_mul_cylinder
    (mk_malliavinDeriv_mem_malliavinGraph hF) hf hfc hG hDG
  have hdual := isDivergence_iff.1 hV FG
    (mem_sobolev12_iff_exists_mem_malliavinGraph.2 ⟨D, hgraph⟩)
  rw [hW.malliavinDeriv_eq_of_mem_malliavinGraph hgraph,
    L2.inner_eq_integral_mul (Filter.EventuallyEq.refl _ _), L2.inner_def] at hdual
  have iFGV := (Lp.memLp FG).integrable_mul (Lp.memLp V)
  have iDu : Integrable (fun ω ↦ ⟪D ω, u ω⟫) P :=
    MemLp.integrable_inner (Lp.memLp D) (Lp.memLp u)
  have iDGu : Integrable (fun ω ↦ ⟪DG ω, F ω • u ω⟫) P :=
    MemLp.integrable_inner (Lp.memLp DG) hFu
  have hsplit : (fun ω ↦ G ω * (F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫)) =ᵐ[P]
      fun ω ↦ FG ω * V ω - (⟪D ω, u ω⟫ - ⟪DG ω, F ω • u ω⟫) := by
    filter_upwards [hFG, hD] with ω hFGω hDω
    -- Expose the projections of the graph pair before expanding the inner products.
    change FG ω = F ω * G ω at hFGω
    change D ω = F ω • DG ω + G ω • malliavinDeriv W P F ω at hDω
    rw [hFGω, hDω, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have heq : ∫ ω, G ω * (F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫) ∂P =
      ∫ ω, ⟪DG ω, F ω • u ω⟫ ∂P := by
    rw [integral_congr_ae hsplit]
    calc
      _ = (∫ ω, FG ω * V ω ∂P) - ∫ ω, (⟪D ω, u ω⟫ - ⟪DG ω, F ω • u ω⟫) ∂P := by
        simpa only [Pi.sub_apply, Pi.mul_apply] using integral_sub iFGV (iDu.sub iDGu)
      _ = _ := by
        have hinner : ∫ ω, (⟪D ω, u ω⟫ - ⟪DG ω, F ω • u ω⟫) ∂P =
            (∫ ω, ⟪D ω, u ω⟫ ∂P) - ∫ ω, ⟪DG ω, F ω • u ω⟫ ∂P := by
          simpa only [Pi.sub_apply] using integral_sub iDu iDGu
        rw [hinner]
        linarith only [hdual]
  calc ∫ ω, G ω * toL2 P (fun ω ↦ F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫) ω ∂P
      = ∫ ω, G ω * (F ω * V ω - ⟪malliavinDeriv W P F ω, u ω⟫) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hR.coeFn_toL2] with ω hω
        rw [hω]
    _ = ∫ ω, ⟪DG ω, F ω • u ω⟫ ∂P := heq
    _ = ∫ ω, ⟪DG ω, toL2 P (fun ω ↦ F ω • u ω) ω⟫ ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hFu.coeFn_toL2] with ω hω
        rw [hω]

/-- **Factoring a scalar out of the divergence.** Let `W` be an isonormal process on a complete
inner product space that generates the σ-algebra up to null sets. For `F ∈ 𝔻^{1,2}` and `u` in
the domain of the divergence, if `F u` and `F δ(u) − ⟪DF, u⟫` are square integrable, then `F u`
is in the domain and `δ(F u) = F δ(u) − ⟪DF, u⟫`. -/
theorem IsIsonormal.divergence_smul [CompleteSpace H] (hW : IsIsonormal W P)
    (hgen : gaussianL2 W P = ⊤) {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P)
    {u : Lp H 2 P} (hu : u ∈ divergenceDom W P)
    (hFu : MemLp (fun ω ↦ F ω • u ω) 2 P)
    (hr : MemLp (fun ω ↦ F ω * divergence W P u ω - ⟪malliavinDeriv W P F ω, u ω⟫) 2 P) :
    toL2 P (fun ω ↦ F ω • u ω) ∈ divergenceDom W P ∧
      divergence W P (toL2 P fun ω ↦ F ω • u ω) =
        toL2 P fun ω ↦ F ω * divergence W P u ω - ⟪malliavinDeriv W P F ω, u ω⟫ := by
  have h := hW.isDivergence_smul hF (isDivergence_divergence hu) hFu hr
  exact ⟨h.mem_divergenceDom, hW.divergence_eq_of_isDivergence hgen h⟩

/-! ### The divergence in a deterministic direction -/

/-- **The divergence in a deterministic direction.** For an isonormal process on a complete inner
product space and `F ∈ 𝔻^{1,2}`, `F W h − ⟪DF, h⟫` is square integrable and is a divergence of
`F h`. -/
theorem IsIsonormal.isDivergence_smul_const [CompleteSpace H] (hW : IsIsonormal W P)
    {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) (h : H) :
    MemLp (fun ω ↦ F ω * W h ω - ⟪malliavinDeriv W P F ω, h⟫) 2 P ∧
      IsDivergence W P (toL2 P fun ω ↦ F ω • h)
        (toL2 P fun ω ↦ F ω * W h ω - ⟪malliavinDeriv W P F ω, h⟫) := by
  have := hW.isProbabilityMeasure
  have hWh := hW.memLp_two h
  have hR : MemLp (fun ω ↦ F ω * W h ω - ⟪malliavinDeriv W P F ω, h⟫) 2 P :=
    (hW.memLp_mul_eval hF h).sub ((Lp.memLp (malliavinDeriv W P F)).inner_const h)
  have hFu : MemLp (fun ω ↦ F ω • (toL2 P (fun _ : Ω ↦ h)) ω) 2 P := by
    refine (Lp.memLp F).smul (memLp_top_of_bound (Lp.aestronglyMeasurable _) ‖h‖ ?_)
    filter_upwards [(memLp_const h : MemLp (fun _ : Ω ↦ h) 2 P).coeFn_toL2] with ω hω
    rw [hω]
  have hR'ae : (fun ω ↦ F ω * toL2 P (W h) ω -
      ⟪malliavinDeriv W P F ω, toL2 P (fun _ : Ω ↦ h) ω⟫) =ᵐ[P]
      fun ω ↦ F ω * W h ω - ⟪malliavinDeriv W P F ω, h⟫ := by
    filter_upwards [hWh.coeFn_toL2,
      (memLp_const h : MemLp (fun _ : Ω ↦ h) 2 P).coeFn_toL2] with ω h1 h2
    rw [h1, h2]
  have hR' := hR.ae_eq hR'ae.symm
  have hd := hW.isDivergence_smul hF (hW.isDivergence_const h) hFu hR'
  have hFuae : (fun ω ↦ F ω • (toL2 P (fun _ : Ω ↦ h)) ω) =ᵐ[P]
      fun ω ↦ F ω • h := by
    filter_upwards [(memLp_const h : MemLp (fun _ : Ω ↦ h) 2 P).coeFn_toL2] with ω hω
    rw [hω]
  rw [toL2_congr_ae hFuae, toL2_congr_ae hR'ae] at hd
  exact ⟨hR, hd⟩

/-- **The divergence in a deterministic direction.** Let `W` be an isonormal process on a complete
inner product space that generates the σ-algebra up to null sets. For `F ∈ 𝔻^{1,2}` and `h ∈ H`,
`F W h − ⟪DF, h⟫` is square integrable, `F h` is in the domain of the divergence and
`δ(F h) = F W h − ⟪DF, h⟫`. -/
theorem IsIsonormal.divergence_smul_const [CompleteSpace H] (hW : IsIsonormal W P)
    (hgen : gaussianL2 W P = ⊤) {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) (h : H) :
    MemLp (fun ω ↦ F ω * W h ω - ⟪malliavinDeriv W P F ω, h⟫) 2 P ∧
      toL2 P (fun ω ↦ F ω • h) ∈ divergenceDom W P ∧
      divergence W P (toL2 P fun ω ↦ F ω • h) =
        toL2 P fun ω ↦ F ω * W h ω - ⟪malliavinDeriv W P F ω, h⟫ := by
  obtain ⟨hR, hd⟩ := hW.isDivergence_smul_const hF h
  exact ⟨hR, hd.mem_divergenceDom, hW.divergence_eq_of_isDivergence hgen hd⟩

end TauCeti
