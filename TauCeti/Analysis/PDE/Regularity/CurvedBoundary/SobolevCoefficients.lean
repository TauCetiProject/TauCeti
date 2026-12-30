/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.CurvedBoundary.HigherOrderEstimate
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.DirichletProblem.ContinuousDependence
import TauCeti.Analysis.PDE.Ellipticity.Mollification.Boundary
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.Regularity.Interior.HigherOrderEstimate
import TauCeti.Analysis.PDE.Regularity.Interior.SobolevCoefficients
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Analysis.Sobolev.Wkp.Reflexive
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The global `H^{m+2}` estimate, uniformly in coefficients of Sobolev class

Let `m ≥ 0` and let `Ω` be a bounded open set with `C^{m+2}` boundary. Let `a` be uniformly elliptic
on `Ω` with constants `λ ≤ Λ`, with entries in `W^{m+1,∞}(Ω)`, and let the components of the drift
`b` and the mass `c` lie in `W^{m,∞}(Ω)`. This file proves that every weak solution `u ∈ H¹₀(Ω)` of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = F` in `Ω`, `u = 0` on `∂Ω`, with `F ∈ W^{m,2}(Ω)`,

lies in `W^{m+2,2}(Ω)`, with the global estimate

`‖u‖_{W^{m+2,2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖F‖_{W^{m,2}(Ω)})`,

where `C` depends only on `Ω`, `m`, `λ`, `Λ`, a bound for the seminorms of orders `1, …, m + 1` of
the entries of `a`, and a bound for the seminorms of orders `0, …, m` of `bᵢ` and `c`
(`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_wkp_top`). This is
the estimate of Evans, §6.3.2, Theorems 4 and 5, for coefficients whose highest derivatives are only
bounded and measurable. For coefficients of class `C^{m+1}` and `Cᵐ` on `Ω` with bounded derivatives
it is `TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph`.

## The argument

* **Boundary points.** Near a boundary point the coefficients are smoothed up to the boundary, with
  the same ellipticity constants and without increasing their seminorms
  (`TauCeti.PDE.exists_opens_forall_exists_seq_contDiffOn_tendsto_ae`). The Dirichlet problems with
  the smoothed principal coefficients and the same forcing have solutions `uₖ ∈ H¹₀(Ω)` which
  converge to `u` in `H¹(Ω)`
  (`TauCeti.PDE.exists_tendsto_forall_energyFormH1_eq_of_tendsto_ae`). Near the boundary point each
  `uₖ` satisfies the estimate for classical coefficients
  (`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph`), with one constant,
  and the estimate passes to the limit since `W^{m+2,2}` is reflexive
  (`TauCeti.Wkp.exists_value_eq_and_norm_le_of_tendsto`).
* **Interior points.** The interior estimate allows Sobolev coefficients
  (`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_mem`).
* **Gluing.** Finitely many such neighbourhoods cover the compact closure of `Ω`, and the local
  pieces glue with the sum of their constants as a constant
  (`TauCeti.Wkp.exists_forall_exists_value_ae_eq_and_norm_le_of_isCompact`).
* **Lower-order terms.** They are moved to the right-hand side by induction on `m`. Once `u` is
  bounded in `W^{m+1,2}(Ω)` by `‖u‖_{L²}` and `‖F‖` (for `m = 0` by Gårding's inequality, and
  otherwise by the estimate one order lower), the forcing `G = F - ⟨b, ∇u⟩ - c u` of the principal
  equation lies in `W^{m,2}(Ω)` with a norm bound that sees `b` and `c` only through their seminorms
  (`TauCeti.PDE.exists_wkp_forcing_energyFormH1_principal_eq_and_seminorm_le_of_wkp_top`), and the
  estimate for the principal equation applies to `G`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.2, Theorems 4 and 5.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.13.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}

omit [DecidableEq ι] in
/-- A coefficient field whose entries are values of elements of `W^{k,∞}(Ω)` is measurable. -/
private theorem aestronglyMeasurable_of_wkp_top {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {k : ℕ}
    (Aij : ι → ι → Wkp mu Omega ∞ k)
    (hAij : ∀ i j, (Wkp.value k (Aij i j) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
      fun x => a x i j) : AEStronglyMeasurable a (mu.restrict Omega) :=
  (aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j =>
    ((Lp.aestronglyMeasurable _).congr (hAij i j)).aemeasurable).aestronglyMeasurable

/-- **The local estimate at a boundary point, for Sobolev coefficients.** Let the bounded open set
`Ω` be, in rigid coordinates `e` centred at `x₀ = e⁻¹ 0` and inside a normal cylinder, the region
above the graph of a `C^{m+2}` function `γ` with `γ 0 = 0`. There are an open neighbourhood `V` of
`x₀` and a constant `C` such that for every `a` uniformly elliptic on `Ω` with constants `λ`, `Λ`,
with entries in `W^{m+1,∞}(Ω)` whose seminorms of orders `1, …, m + 1` are at most `A`, and every
weak solution `u ∈ H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = F` with `F ∈ W^{m,2}(Ω)`, the restriction of `u` to
`Ω ∩ V` is the value of some `w ∈ W^{m+2,2}(Ω ∩ V)` with `‖w‖ ≤ C (‖F‖ + ‖u‖_{H¹(Ω)})`. -/
private theorem exists_value_eq_value_restrictL_and_norm_le_of_mem_frontier {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ)
    {e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {h₀ r₀ : ℝ} (hh₀ : 0 < h₀)
    (hr₀ : 0 < r₀) (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ (m + 2) γ)
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst)) (lam Lam A : ℝ) :
    ∃ V : Opens (EuclideanSpace ℝ ι), e.symm 0 ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (Aij : ι → ι → Wkp mu Omega ∞ (m + 1)),
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        (∀ i j, (Wkp.value (m + 1) (Aij i j) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
          fun x => a x i j) →
        (∀ i j l (hl : l ≤ m + 1), 1 ≤ l → Wkp.seminorm (m + 1) l hl (Aij i j) ≤ A) →
        ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}, u ∈ w1p0Submodule mu Omega 2 →
          (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
            ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
          ∃ w : Wkp mu (Omega ⊓ V) 2 (m + 2),
            Wkp.value (m + 2) w = W1p.value (W1p.restrictL inf_le_left u) ∧
            ‖w‖ ≤ C * (‖F‖ + ‖u‖) := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact not_subsingleton (WithLp 2 (ℝ × E)) e.toEquiv.symm.subsingleton
  -- Near `x₀` the boundary is a Lipschitz graph, so the coefficients can be smoothed there.
  obtain ⟨ψ, r₁, hr₁, -, -, hchart⟩ := exists_isLipschitzChartWith_of_contDiffAt
    (Omega := (Omega : Set (EuclideanSpace ℝ ι))) (L := ‖fderiv ℝ γ 0‖₊ + 1) hh₀ hr₀ hγ0
    ((hγ.of_le (by norm_cast; omega)).contDiffAt) (lt_add_one _) hgraph
  obtain ⟨N, hN, happrox⟩ := exists_opens_forall_exists_seq_contDiffOn_tendsto_ae (mu := mu)
    hchart.toIsLipschitzChart (x₀ := e.symm 0)
    (by rw [e.apply_symm_apply]; exact zero_mem_normalCylinder hh₀ hr₁)
  obtain ⟨V, hV, C, hC, hest⟩ := exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph
    (mu := mu) (W := N) m hh₀ hr₀ hγ0 hγ hgraph hN lam Lam (max A Lam)
  refine ⟨V, hV, C, hC, fun {a} Aij ha hAij hA {F u} hu0 hu => ?_⟩
  obtain ⟨a', ha', ham', hdiff, hbd, hlim⟩ := happrox Aij ha hAij
  -- The solutions for the smoothed coefficients converge to `u` in `H¹(Ω)`.
  obtain ⟨u', hu'0, hu', hconv⟩ := exists_tendsto_forall_energyFormH1_eq_of_tendsto_ae
    hΩ.measure_lt_top.ne ha (aestronglyMeasurable_of_wkp_top Aij hAij) ha' ham' hlim
    (ℓ := dirichletForcing (Wkp.value m F)) hu0
    fun v => by rw [hu v, dirichletForcing_apply_eq_setIntegral]
  -- They satisfy the classical estimate, with one constant.
  choose w hw hwle using fun k => hest ((ha' k).mono_set inter_subset_left)
    (fun i j => (hdiff k i j).of_le (by exact_mod_cast le_top))
    (fun i j l hl x hx => by
      rcases l.eq_zero_or_pos with rfl | hl1
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        exact ((ha' k).abs_apply_le hx.1 i j).trans (le_max_right _ _)
      · exact (hbd k i j l hl x hx).trans ((hA i j l hl hl1).trans (le_max_left _ _)))
    (F := F) (fun v => by rw [hu' k v, dirichletForcing_apply_eq_setIntegral])
    fun ψ hψ hψc _ => W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc (hu'0 k)
  refine Wkp.exists_value_eq_and_norm_le_of_tendsto (l := atTop) (by norm_num) ENNReal.ofNat_ne_top
    (.of_forall hwle) ((hconv.norm.const_add _).const_mul C) ?_
  simp only [hw]
  exact ((W1p.value.continuous.comp (W1p.restrictL inf_le_left).continuous).tendsto u).comp hconv

/-- **The global estimate for the principal equation, in terms of the `H¹` norm.** On a bounded open
set with `C^{m+2}` boundary, one constant `C` gives `‖w‖_{W^{m+2,2}(Ω)} ≤ C (‖F‖ + ‖u‖_{H¹(Ω)})` for
every weak solution `u ∈ H¹₀(Ω)`, the value of `w`, of `-∂ᵢ(aⁱʲ ∂ⱼu) = F` with coefficients as in
`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_wkp_top`. -/
private theorem exists_value_eq_value_and_norm_le_of_contDiff_graph {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (lam Lam A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      (Aij : ι → ι → Wkp mu Omega ∞ (m + 1)),
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      (∀ i j, (Wkp.value (m + 1) (Aij i j) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
        fun x => a x i j) →
      (∀ i j l (hl : l ≤ m + 1), 1 ≤ l → Wkp.seminorm (m + 1) l hl (Aij i j) ≤ A) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}, u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ w : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w = W1p.value u ∧
          ‖w‖ ≤ C * (‖F‖ + ‖u‖) := by
  -- Every point of `closure Ω` has a neighbourhood with a local estimate.
  have hloc : ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ V : Opens (EuclideanSpace ℝ ι), x ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (Aij : ι → ι → Wkp mu Omega ∞ (m + 1)),
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      (∀ i j, (Wkp.value (m + 1) (Aij i j) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
        fun x => a x i j) →
      (∀ i j l (hl : l ≤ m + 1), 1 ≤ l → Wkp.seminorm (m + 1) l hl (Aij i j) ≤ A) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}, u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ w : Wkp mu (Omega ⊓ V) 2 (m + 2),
          Wkp.value (m + 2) w = W1p.value (W1p.restrictL inf_le_left u) ∧
          ‖w‖ ≤ C * (‖F‖ + ‖u‖) := fun x hx => by
    by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ ι))
    · obtain ⟨V, hxV, C, hC, hest⟩ :=
        exists_value_eq_value_restrictL_and_norm_le_of_mem (mu := mu) m hxΩ lam Lam A
      exact ⟨V, hxV, C, hC, fun {_} Aij ha hAij hA {_ _} _ hu => hest Aij ha hAij hA hu⟩
    obtain ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ, hgraph⟩ :=
      hbdry x ⟨hx, by rwa [Omega.isOpen.interior_eq]⟩
    have hx₀ : e.symm 0 = x := by rw [← hex, e.symm_apply_apply]
    exact hx₀ ▸ exists_value_eq_value_restrictL_and_norm_le_of_mem_frontier (mu := mu) hΩ m hh₀ hr₀
      hγ0 hγ hgraph lam Lam A
  choose V hxV C _ hest using hloc
  -- The local pieces glue along a finite subcover of the compact set `closure Ω`.
  obtain ⟨C', hC'⟩ := Wkp.exists_forall_exists_value_ae_eq_and_norm_le_of_isCompact (mu := mu)
    (p := 2) hΩ.isCompact_closure subset_closure (m + 2) hxV C
  refine ⟨max C' 0, le_max_right _ _, fun {a} Aij ha hAij hA {F u} hu0 hu => ?_⟩
  obtain ⟨v, hv, hvn⟩ := hC' (W1p.value u) (‖F‖ + ‖u‖) fun x hx => by
    obtain ⟨w, hwv, hwn⟩ := hest x hx Aij ha hAij hA hu0 hu
    exact ⟨w, by rw [hwv]; exact W1p.value_restrictL_ae inf_le_left u, hwn⟩
  exact ⟨v, Lp.ext hv, hvn.trans (by gcongr; exact le_max_left _ _)⟩

/-- **One step of regularity with lower-order terms.** Under the hypotheses of
`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_wkp_top`, a solution
`u` that is the value of some `w ∈ W^{m+1,2}(Ω)` is the value of some `w' ∈ W^{m+2,2}(Ω)` with
`‖w'‖ ≤ C (‖F‖ + ‖w‖)`: the estimate for the principal equation applies to the forcing
`G = F - ⟨b, ∇u⟩ - c u ∈ W^{m,2}(Ω)`. -/
private theorem exists_value_eq_value_and_norm_le_norm_value_add_norm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (lam Lam A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      (Aij : ι → ι → Wkp mu Omega ∞ (m + 1)) (Bi : ι → Wkp mu Omega ∞ m) (C₀ : Wkp mu Omega ∞ m),
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      (∀ i j, (Wkp.value (m + 1) (Aij i j) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
        fun x => a x i j) →
      (∀ i j l (hl : l ≤ m + 1), 1 ≤ l → Wkp.seminorm (m + 1) l hl (Aij i j) ≤ A) →
      (∀ i, (Wkp.value m (Bi i) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] fun x => b x i) →
      (Wkp.value m C₀ : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] c →
      (∀ i l (hl : l ≤ m), Wkp.seminorm m l hl (Bi i) ≤ B) →
      (∀ l (hl : l ≤ m), Wkp.seminorm m l hl C₀ ≤ B) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}, u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∀ w : Wkp mu Omega 2 (m + 1), Wkp.value (m + 1) w = W1p.value u →
          ∃ w' : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w' = W1p.value u ∧
            ‖w'‖ ≤ C * (‖F‖ + ‖w‖) := by
  obtain ⟨C₁, hC₁, hprin⟩ :=
    exists_value_eq_value_and_norm_le_of_contDiff_graph (mu := mu) hΩ m hbdry lam Lam A
  set n : ℝ := (Fintype.card ι : ℝ)
  set B' : ℝ := max B 0
  set K : ℝ := ∑ j : Fin (m + 1), n ^ (j : ℕ) *
    ∑ l ∈ Finset.range (j + 1), ((j : ℕ).choose l : ℝ) * (n * B' + B')
  refine ⟨C₁ * (m + 1 + K + 1), by positivity,
    fun {a b c} Aij Bi C₀ ha hAij hA hBi hC₀ hB hCB {F u} hu0 hu w hw => ?_⟩
  -- The lower-order terms join the forcing `G` of the principal equation, with
  -- `‖G‖ ≤ (m + 1) ‖F‖ + K ‖w‖`: the norm is at most the sum of the seminorms, each bounded by the
  -- Leibniz estimate.
  obtain ⟨G, hG, hGs⟩ := exists_wkp_forcing_energyFormH1_principal_eq_and_seminorm_le_of_wkp_top
    (ha.memLp_energyIntegrand_zero_drift (c := 0) (gamma := 0)
      (aestronglyMeasurable_of_wkp_top Aij hAij) aestronglyMeasurable_zero fun _ _ => by simp)
    m Bi hBi C₀ hC₀ w hw hu (β := fun _ => B') (γ := fun _ => B') (η := fun _ => ‖w‖)
    (fun i l hl => (hB i l hl).trans (le_max_left _ _))
    (fun l hl => (hCB l hl).trans (le_max_left _ _)) fun l hl => Wkp.seminorm_le_norm hl w
  have hGle : ‖G‖ ≤ (m + 1) * ‖F‖ + K * ‖w‖ := by
    calc ‖G‖ ≤ ∑ j : Fin (m + 1), Wkp.seminorm m j j.is_le G := Wkp.norm_le_sum_seminorm m G
      _ ≤ ∑ j : Fin (m + 1), (‖F‖ + n ^ (j : ℕ) *
          (∑ l ∈ Finset.range (j + 1), ((j : ℕ).choose l : ℝ) * (n * B' + B')) * ‖w‖) :=
        Finset.sum_le_sum fun j _ => (hGs j j.is_le).trans (add_le_add
          (Wkp.seminorm_le_norm j.is_le F) (le_of_eq (by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => by ring)))
      _ = (m + 1) * ‖F‖ + K * ‖w‖ := by
        simp only [K, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Finset.sum_mul]
  have huw : ‖u‖ ≤ ‖w‖ := by
    rw [show u = Wkp.firstOrder m w from W1p.ext_value (by rw [Wkp.value_firstOrder, hw])]
    exact Wkp.norm_firstOrder_le m w
  obtain ⟨w', hw', hw'le⟩ := hprin Aij ha hAij hA hu0 hG
  have hK : 0 ≤ K := by positivity
  refine ⟨w', hw', hw'le.trans ?_⟩
  rw [mul_assoc]
  gcongr
  nlinarith [norm_nonneg F, norm_nonneg w, mul_nonneg hK (norm_nonneg F),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (norm_nonneg w)]

/-- **Gårding's inequality for coefficients of Sobolev class.** One constant `C`, depending on the
drift and the mass only through a bound `B` for the seminorms of their components in `W^{m,∞}(Ω)`,
gives `‖u‖_{H¹(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖F‖)` for every weak solution `u ∈ H¹₀(Ω)` of the Dirichlet
problem. -/
private theorem exists_norm_le_norm_value_of_wkp_top (m : ℕ) (lam Lam B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      (Bi : ι → Wkp mu Omega ∞ m) (C₀ : Wkp mu Omega ∞ m),
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ i, (Wkp.value m (Bi i) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] fun x => b x i) →
      (Wkp.value m C₀ : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] c →
      (∀ i l (hl : l ≤ m), Wkp.seminorm m l hl (Bi i) ≤ B) →
      (∀ l (hl : l ≤ m), Wkp.seminorm m l hl C₀ ≤ B) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}, u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ‖u‖ ≤ C * (‖W1p.value u‖ + ‖F‖) := by
  by_cases hlam : 0 < lam
  swap
  · exact ⟨0, le_rfl, fun {_ _ _} _ _ ha _ _ _ _ _ {_ _} _ _ => (hlam ha.pos).elim⟩
  set n : ℝ := (Fintype.card ι : ℝ)
  set κ : ℝ := lam / 2 + |B| + (n * B) ^ 2 / (2 * lam)
  have hκ : 0 ≤ κ := by positivity
  refine ⟨2 / lam * (1 + κ), by positivity,
    fun {a b c} Bi C₀ ha ham hBi hC₀ hB hCB {F u} hu0 hu => ?_⟩
  have hBi' : ∀ᵐ x ∂mu.restrict Omega, ∀ i, ‖b x i‖ ≤ B := ae_all_iff.2 fun i => by
    filter_upwards [hBi i, Lp.ae_norm_le_norm_top (Wkp.value m (Bi i))] with x hx hxn
    rw [← hx]
    exact hxn.trans ((Wkp.seminorm_zero_apply ..).ge.trans (hB i 0 m.zero_le))
  have hu_le : ‖u‖ ≤ 2 / lam * (‖Wkp.value m F‖ + κ * ‖W1p.value u‖) :=
    ha.norm_le_of_isWeakSolutionDirichlet_of_norm_le (u := ⟨u, hu0⟩) (beta := n * B) (gamma := B)
      ham (memLp_piLp_iff.2 fun i => (Lp.memLp (Wkp.value m (Bi i))).ae_eq
        (hBi i)).aestronglyMeasurable
      ((Lp.aestronglyMeasurable (Wkp.value m C₀)).congr hC₀)
      (hBi'.mono fun x hx => (PiLp.norm_le_sum_norm _).trans
        ((Finset.sum_le_sum fun i _ => hx i).trans_eq (by simp [n])))
      (by
        filter_upwards [hC₀, Lp.ae_norm_le_norm_top (Wkp.value m C₀)] with x hx hxn
        rw [← hx]
        exact hxn.trans ((Wkp.seminorm_zero_apply ..).ge.trans (hCB 0 m.zero_le)))
      ((isWeakSolutionDirichlet_iff _ _).2 hu)
  have hF := Wkp.norm_value_le m F
  have hu2 := norm_nonneg (W1p.value u)
  calc ‖u‖ ≤ 2 / lam * (‖F‖ + κ * ‖W1p.value u‖) := hu_le.trans (by gcongr)
    _ ≤ 2 / lam * ((1 + κ) * (‖W1p.value u‖ + ‖F‖)) := by
      gcongr
      nlinarith [norm_nonneg F]
    _ = 2 / lam * (1 + κ) * (‖W1p.value u‖ + ‖F‖) := by ring

/-- **The global `H^{m+2}` estimate up to a `C^{m+2}` boundary, uniformly in coefficients of Sobolev
class** (Evans, §6.3.2, Theorems 4 and 5). Let `m ≥ 0` and let `Ω` be a bounded open set with
`C^{m+2}` boundary: at every boundary point `x`, in rigid coordinates `e` with `e x = 0`, inside a
normal cylinder, `Ω` is the region above the graph of a `C^{m+2}` function `γ` with `γ 0 = 0`. Fix
`λ`, `Λ`, `A` and `B`. There is a constant `C`, depending only on `Ω`, `m` and these numbers, with
the following property. Let `a` be uniformly elliptic on `Ω` with constants `λ`, `Λ`, with entries
the values of `Aⁱʲ ∈ W^{m+1,∞}(Ω)`, and let the components of the drift `b` and the mass `c` be the
values of `Bᵢ, C₀ ∈ W^{m,∞}(Ω)`, with

`|Aⁱʲ|_{l,∞} ≤ A` (`1 ≤ l ≤ m + 1`), `|Bᵢ|_{l,∞} ≤ B` and `|C₀|_{l,∞} ≤ B` (`l ≤ m`).

Then every weak solution `u ∈ H¹₀(Ω)` of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = F` in `Ω`, `u = 0` on `∂Ω`, with `F ∈ W^{m,2}(Ω)`,

is the value of some `w ∈ W^{m+2,2}(Ω)` with

`‖w‖_{W^{m+2,2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖F‖_{W^{m,2}(Ω)})`.

No sign condition on `c` and no smallness of `b` is assumed, so `u` need not be unique, and the
`L²` norm of `u` cannot be dropped from the right-hand side. The interior counterpart is
`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_and_norm_le_of_thickening`. -/
theorem exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_wkp_top {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (lam Lam A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      (Aij : ι → ι → Wkp mu Omega ∞ (m + 1)) (Bi : ι → Wkp mu Omega ∞ m) (C₀ : Wkp mu Omega ∞ m),
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      (∀ i j, (Wkp.value (m + 1) (Aij i j) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
        fun x => a x i j) →
      (∀ i j l (hl : l ≤ m + 1), 1 ≤ l → Wkp.seminorm (m + 1) l hl (Aij i j) ≤ A) →
      (∀ i, (Wkp.value m (Bi i) : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] fun x => b x i) →
      (Wkp.value m C₀ : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] c →
      (∀ i l (hl : l ≤ m), Wkp.seminorm m l hl (Bi i) ≤ B) →
      (∀ l (hl : l ≤ m), Wkp.seminorm m l hl C₀ ≤ B) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}, u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ w : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w = W1p.value u ∧
          ‖w‖ ≤ C * (‖W1p.value u‖ + ‖F‖) := by
  obtain ⟨C₁, hC₁, hstep⟩ :=
    exists_value_eq_value_and_norm_le_norm_value_add_norm (mu := mu) hΩ m hbdry lam Lam A B
  -- A bound one order lower combines with the bound for one step of regularity.
  have hcomb {C₂ x y U F' : ℝ} (hU : 0 ≤ U) (hy : y ≤ C₂ * (U + F'))
      (hx : x ≤ C₁ * (F' + y)) : x ≤ C₁ * (1 + C₂) * (U + F') := by
    refine hx.trans ?_
    rw [mul_assoc]
    gcongr
    linarith
  match m with
  | 0 =>
    -- Gårding's inequality bounds `u` in `H¹(Ω)`.
    obtain ⟨C₂, hC₂, hgard⟩ :=
      exists_norm_le_norm_value_of_wkp_top (mu := mu) (Omega := Omega) 0 lam Lam B
    refine ⟨C₁ * (1 + C₂), by positivity,
      fun {_ _ _} Aij Bi C₀ ha hAij hA hBi hC₀ hB hCB {_ u} hu0 hu => ?_⟩
    obtain ⟨w, hw, hwle⟩ := hstep Aij Bi C₀ ha hAij hA hBi hC₀ hB hCB hu0 hu u (Wkp.value_one u)
    exact ⟨w, hw, hcomb (norm_nonneg _) (hgard Bi C₀ ha (aestronglyMeasurable_of_wkp_top Aij hAij)
      hBi hC₀ hB hCB hu0 hu) hwle⟩
  | m + 1 =>
    -- The estimate one order lower, applied with the data seen in the spaces one order lower.
    obtain ⟨C₂, hC₂, hlow⟩ :=
      exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_wkp_top hΩ m
        (fun x hx => by
          obtain ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ, hgraph⟩ := hbdry x hx
          exact ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ.of_le (by norm_cast; omega), hgraph⟩)
        lam Lam A B
    refine ⟨C₁ * (1 + C₂), by positivity,
      fun {_ _ c} Aij Bi C₀ ha hAij hA hBi hC₀ hB hCB {F u} hu0 hu => ?_⟩
    obtain ⟨w, hw, hwle⟩ := hlow (c := c) (fun i j => Wkp.lowerOrder (m + 1) (Aij i j))
      (fun i => Wkp.lowerOrder m (Bi i)) (Wkp.lowerOrder m C₀) ha
      (fun i j => by rw [← Wkp.value_succ]; exact hAij i j)
      (fun i j l hl hl1 => by rw [Wkp.seminorm_lowerOrder]; exact hA i j l _ hl1)
      (fun i => by rw [← Wkp.value_succ]; exact hBi i) (by rw [← Wkp.value_succ]; exact hC₀)
      (fun i l hl => by rw [Wkp.seminorm_lowerOrder]; exact hB i l _)
      (fun l hl => by rw [Wkp.seminorm_lowerOrder]; exact hCB l _) (F := Wkp.lowerOrder m F) hu0
      fun v => by rw [hu v, Wkp.value_succ]
    obtain ⟨w', hw', hw'le⟩ := hstep Aij Bi C₀ ha hAij hA hBi hC₀ hB hCB hu0 hu w hw
    exact ⟨w', hw', hcomb (norm_nonneg _)
      (hwle.trans (by gcongr; exact Wkp.norm_lowerOrder_le m F)) hw'le⟩

/-- **The global `H^{m+2}` estimate up to a `C^{m+2}` boundary for classical coefficients**
(Evans, §6.3.2, Theorem 5). Let `m ≥ 0` and let `Ω` be a bounded open set with `C^{m+2}` boundary,
described as in
`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_wkp_top`, and fix
`λ`, `Λ`, `A` and `B`. There is a constant `C`, depending only on `Ω`, `m` and these numbers, with
the following property. Let `a` be uniformly elliptic on `Ω` with constants `λ`, `Λ`, with entries
of class `C^{m+1}` on `Ω` whose derivatives of order at most `m + 1` are bounded by `A` there, and
let the drift `b` and the mass `c` be of class `Cᵐ` on `Ω`, with derivatives of order at most `m`
bounded by `B` there. Then every weak solution `u ∈ H¹₀(Ω)` of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = F` in `Ω`, `u = 0` on `∂Ω`, with `F ∈ W^{m,2}(Ω)`,

is the value of some `w ∈ W^{m+2,2}(Ω)` with

`‖w‖_{W^{m+2,2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖F‖_{W^{m,2}(Ω)})`.

The coefficients need not extend continuously to `closure Ω`. For a single coefficient field that is
of class `C^{m+1}` near `closure Ω` the estimate is
`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_norm_value_of_value_eq_value_of_contDiff_graph`,
whose constant depends on the coefficients themselves. The case `m = 0` with a `C^{1,1}`
boundary and Lipschitz `a` is
`TauCeti.PDE.exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph`. -/
theorem exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (lam Lam A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) Omega) →
      (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A) →
      ContDiffOn ℝ m b Omega → ContDiffOn ℝ m c Omega →
      (∀ l ≤ m, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖iteratedFDeriv ℝ l b x‖ ≤ B) →
      (∀ l ≤ m, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖iteratedFDeriv ℝ l c x‖ ≤ B) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}, u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ w : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w = W1p.value u ∧
          ‖w‖ ≤ C * (‖W1p.value u‖ + ‖F‖) := by
  obtain ⟨C, hC, hest⟩ := exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_wkp_top
    (mu := mu) hΩ m hbdry lam Lam (max A 0) (max B 0)
  refine ⟨C, hC, fun {a b c} ha hdiff hA hb hc hbB hcB {F u} hu0 hu => ?_⟩
  choose Aij hAij hAs using fun i j => Wkp.exists_value_ae_eq_and_seminorm_le_of_contDiffOn
    (mu := mu) (Omega := Omega) (m + 1) (hdiff i j) (R := fun _ => max A 0)
    (fun _ _ => le_max_right _ _) fun l hl x hx => (hA i j l hl x hx).trans (le_max_left _ _)
  -- A coordinate projection has norm at most one, so it does not increase derivatives.
  choose Bi hBi hBs using fun i : ι => Wkp.exists_value_ae_eq_and_seminorm_le_of_contDiffOn
    (mu := mu) (Omega := Omega) m (f := fun y => b y i)
    ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff.comp_contDiffOn hb)
    (R := fun _ => max B 0) (fun _ _ => le_max_right _ _) fun l hl x hx =>
      (((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).norm_iteratedFDeriv_comp_left
        (hb.contDiffAt (Omega.isOpen.mem_nhds hx)) (by exact_mod_cast hl)).trans
          (mul_le_of_le_one_left (norm_nonneg _) (PiLp.norm_proj_le_one i))).trans
        ((hbB l hl x hx).trans (le_max_left _ _))
  obtain ⟨C₀, hC₀, hCs⟩ := Wkp.exists_value_ae_eq_and_seminorm_le_of_contDiffOn (mu := mu)
    (Omega := Omega) m hc (R := fun _ => max B 0) (fun _ _ => le_max_right _ _)
    fun l hl x hx => (hcB l hl x hx).trans (le_max_left _ _)
  exact hest Aij Bi C₀ ha hAij (fun i j l hl _ => hAs i j l hl) hBi hC₀ hBs hCs hu0 hu

end TauCeti.PDE
