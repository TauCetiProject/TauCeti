/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Sobolev.Mollification.GraphNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.Restrict
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Smooth compactly supported functions are dense in `W^{k,p}(E; X)`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `X` a real
Banach space and `1 ≤ p < ∞`. This file shows that the elements of the Banach-valued Sobolev space
`W^{k,p}(E; X)` of every order `k`, realized as the iterated weak-derivative graph
`TauCeti.sobolevGraph μ ⊤ p X k`, with a smooth compactly supported representative are dense
(`TauCeti.dense_setOf_exists_contDiff_hasCompactSupport_sobolevGraph`). A closed property of the
graph that holds for those elements therefore holds for all of them
(`TauCeti.sobolevGraph_induction_on_contDiff_hasCompactSupport`). This generalizes the first-order
statement `TauCeti.WeakDerivStep.dense_setOf_exists_contDiff_hasCompactSupport` to every order.
No finite dimensionality of `X` is assumed.

A `Cᵏ` function on an open set `Ω` whose classical iterated derivatives of order at most `k` lie in
`Lᵖ(Ω; X)` is the value of an element of the graph whose weak iterated line derivatives are its
classical ones (`TauCeti.exists_sobolevGraph_value_ae_eq_of_contDiffOn`).

For the density, the smooth compactly supported functions given by mollification and cutoff
(`MeasureTheory.MemLp.exists_seq_contDiff_hasCompactSupport_tendsto_graph`) approximate a function
in the graph norm of every constant-coefficient operator whose distributional image of the function
lies in `Lᵖ`. This includes each iterated directional derivative of order at most `k`, and
convergence of all of those is convergence in the graph
(`TauCeti.tendsto_sobolevGraph_iff_sobolevGraphIteratedLineDerivL`).

## References

* L. C. Evans, *Partial Differential Equations*, §5.3 (approximation by mollification and cutoff,
  for scalar Sobolev functions).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.5 (weak derivatives of Bochner functions).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Opens E} {k : ℕ}

/-- **Smooth functions in the graph.** A `Cᵏ` function `f` on `Ω` whose classical iterated
derivatives along all directions of every order at most `k` lie in `Lᵖ(Ω; X)` is the value of an
element of the graph of order `k`, whose weak iterated line derivatives are the classical iterated
derivatives of `f`. -/
theorem exists_sobolevGraph_value_ae_eq_of_contDiffOn {f : E → X} (hf : ContDiffOn ℝ k f Ω)
    (hLp : ∀ n ≤ k, ∀ v : Fin n → E,
      MemLp (fun x => iteratedFDeriv ℝ n f x v) p (μ.restrict Ω)) :
    ∃ w : (sobolevGraph μ Ω p X k).Carrier,
      (sobolevGraph μ Ω p X k).value w =ᵐ[μ.restrict Ω] f ∧
      ∀ n (h : n ≤ k) (v : Fin n → E),
        sobolevGraphIteratedLineDerivL h v w =ᵐ[μ.restrict Ω]
          fun x => iteratedFDeriv ℝ n f x v := by
  have hf0 : MemLp f p (μ.restrict Ω) := by simpa using hLp 0 k.zero_le Fin.elim0
  -- The class of `f` has the classical iterated derivatives as weak iterated derivatives.
  have hweak (n : ℕ) (hn : n ≤ k) (v : Fin n → E) :
      HasWeakIteratedLineDerivOn μ Ω (hf0.toLp f) (fun x => iteratedFDeriv ℝ n f x v) v :=
    ((hf.of_le (by exact_mod_cast hn)).hasWeakIteratedLineDerivOn_iteratedFDeriv v).congr_ae
      hf0.coeFn_toLp.symm
  obtain ⟨w, hw, -⟩ := (memWkp_iff_existsUnique_sobolevGraph_value_eq (hf0.toLp f)).1
    (memWkp_iff.2 ⟨Lp.memLp _, fun n hn v => ⟨_, hLp n hn v, hweak n hn v⟩⟩)
  refine ⟨w, hw ▸ hf0.coeFn_toLp, fun n h v => ?_⟩
  exact (hasWeakIteratedLineDerivOn_sobolevGraphIteratedLineDerivL h v w).ae_eq (hw ▸ hweak n h v)

/-- **Density of smooth compactly supported functions in `W^{k,p}(E; X)`.** For a real Banach space
`X`, `1 ≤ p < ∞` and every order `k`, the elements of the graph of order `k` on the whole space
that are represented by a smooth compactly supported function are dense. -/
theorem dense_setOf_exists_contDiff_hasCompactSupport_sobolevGraph (hp : p ≠ ∞) (k : ℕ) :
    Dense {w : (sobolevGraph μ ⊤ p X k).Carrier | ∃ φ : E → X, ContDiff ℝ (⊤ : ℕ∞) φ ∧
      HasCompactSupport φ ∧ (sobolevGraph μ ⊤ p X k).value w =ᵐ[μ] φ} := fun u => by
  set f := (sobolevGraph μ ⊤ p X k).value u
  have hf : MemLp f p μ := memLp_restrict_coe_opens_top.1 (Lp.memLp f)
  obtain ⟨φ, hφ, -, hA⟩ :=
    hf.exists_seq_contDiff_hasCompactSupport_tendsto_graph (Y := X) Fact.out hp
  -- Each `φ j` is the value of an element `w j` of the graph.
  have hφLp (j n : ℕ) (v : Fin n → E) :
      MemLp (fun x => iteratedFDeriv ℝ n (φ j) x v) p (μ.restrict (⊤ : Opens E)) :=
    ((hφ j).1.continuous_iteratedFDeriv_apply (by exact_mod_cast le_top)
      v).memLp_of_hasCompactSupport ((hφ j).2.iteratedFDeriv_apply v)
  choose w hw hwD using fun j => exists_sobolevGraph_value_ae_eq_of_contDiffOn (X := X) (k := k)
    ((hφ j).1.of_le (by exact_mod_cast le_top)).contDiffOn fun n _ v => hφLp j n v
  refine mem_closure_of_tendsto (b := atTop)
    (tendsto_sobolevGraph_iff_sobolevGraphIteratedLineDerivL.2 fun n h v => ?_)
    (Eventually.of_forall fun j => ⟨φ j, (hφ j).1, (hφ j).2,
      (hw j).filter_mono Measure.ae_le_ae_restrict_coe_opens_top⟩)
  -- The weak derivative `g` of `f` along `v` is the distributional image of `f` under `∂^{v}`.
  set g := sobolevGraphIteratedLineDerivL h v u
  have hgw := hasWeakIteratedLineDerivOn_sobolevGraphIteratedLineDerivL h v u
  have hid (ψ : E → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
      ∫ x, ψ x • g x ∂μ = ∑ _i : Fin 1, (-1 : ℝ) ^ n •
        ContinuousLinearMap.id ℝ X (∫ x, iteratedFDeriv ℝ n ψ x v • f x ∂μ) := by
    have h := (hasWeakIteratedLineDerivOn_iff hgw.locallyIntegrableOn
      hgw.locallyIntegrableOn_deriv).1 hgw ψ hψ hψc (by simp)
    simp only [Finset.univ_unique, Finset.sum_singleton, ContinuousLinearMap.id_apply]
    rw [h, smul_smul, ← mul_pow]
    simp [g]
  have hlim := hA (fun _ => n) (fun _ => v) (fun _ => ContinuousLinearMap.id ℝ X)
    (memLp_restrict_coe_opens_top.1 (Lp.memLp g)) hid
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine hlim.congr fun j => ?_
  rw [eLpNorm_congr_ae ((hwD j n h v).sub (ae_eq_refl _)), eLpNorm_restrict_coe_opens_top]
  simp only [Finset.univ_unique, Finset.sum_singleton, ContinuousLinearMap.id_apply]

/-- **Induction on smooth compactly supported functions in `W^{k,p}(E; X)`.** For a real Banach
space `X`, `1 ≤ p < ∞` and every order `k`, a closed property of the graph of order `k` on the
whole space that holds for every element represented by a smooth compactly supported function
holds for every element. -/
theorem sobolevGraph_induction_on_contDiff_hasCompactSupport (hp : p ≠ ∞) {k : ℕ}
    {P : (sobolevGraph μ ⊤ p X k).Carrier → Prop} (u : (sobolevGraph μ ⊤ p X k).Carrier)
    (hP : IsClosed {u | P u})
    (ih : ∀ (w : (sobolevGraph μ ⊤ p X k).Carrier) (φ : E → X), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → (sobolevGraph μ ⊤ p X k).value w =ᵐ[μ] φ → P w) :
    P u :=
  (dense_setOf_exists_contDiff_hasCompactSupport_sobolevGraph hp k).induction
    (by rintro w ⟨φ, hφ, hφc, hw⟩; exact ih w φ hφ hφc hw) hP u

end TauCeti
