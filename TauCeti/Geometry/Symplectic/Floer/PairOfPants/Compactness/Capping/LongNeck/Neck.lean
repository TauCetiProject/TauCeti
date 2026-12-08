/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Reading
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Neck

/-!
# Floer cylinders breaking off along the neck of the capping families

The unit property of the pair-of-pants product is proved with the *capping families*: plumbing the
negative PSS plane with Hamiltonian `H_q` into an input end `q ∈ {0, 1}` of the pair of pants
`S = ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L` on the capped cylinder
`ℂ ∖ {c_q'}`, where `q'` is the other input. As `L → ∞` the capped cylinder breaks into the pair of
pants and the inserted plane. In a closed manifold, the limit on the pair of pants and its orbit at
the end `q` are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.LimitOrbit`, and the
limit on the inserted plane and its orbit at the end facing the neck are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Plane`. Between them
lies the neck: in the positive end chart `φ'_q` of the end `q` (`TauCeti.Floer.positiveEndChart`),
the band `2 ≤ s ≤ L - 2`, on which the datum is the cylindrical datum `H_q(t) dt`. This file shows
that the solutions break off Floer cylinders of `H_q` along the neck.

The capping datum is the plumbed perturbation of the pair of pants whose only nonzero Hamiltonian
is `H_q` at its output, so the inserted piece and the receiving end `q` carry the same Hamiltonian
`H_q`. The capped cylinder contains the plumbed sphere `ℂ ∖ {0, 1, ψ_L(1)}`: it adds the capped
puncture `c_q`, the pole of the inserted plane, and the point `ψ_L(1)`, at which the datum of the
plane vanishes. So a solution of the capping family restricts to a solution on the plumbed sphere,
and the breaking along the neck of plumbed four-punctured spheres
(`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_plumbedPerturbation_neck` in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`) applies. The end structures are given, as in
the other theorems on the capping families, as smooth structures `J_q(t)` on `M`, of period one,
`C³` on `ℝ × M` and tamed by `ω`; they read `C³` in the charts of `M` and are uniformly tame with
respect to an embedding of the closed manifold `M`
(`IsNondegenerate.contDiffOn_almostComplexInChartAt_and_exists_pos_forall_mul_norm_le`). The
capping structures `TauCeti.SmoothTwoForm.Compatible.cappingAlmostComplex` are the end structures
of the input `q` along the whole neck
(`TauCeti.SmoothTwoForm.Compatible.cappingAlmostComplex_positiveEndChart`), so they satisfy the
hypothesis on the structures of the main result.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_capping_neck`: for
  solutions of the capping families with neck lengths `Lₖ`, read along the neck at heights
  `ρₖ → ∞` with `Lₖ - ρₖ → ∞`, a subsequence converges off the translates of finitely many
  bubbling points to a Floer cylinder of `H_q(t) dt` and `J_q(t)` running between two
  `1`-periodic orbits of `H_q`.

The limit may be stationary, when no energy is caught at the chosen heights. Matching the orbits
of the limit cylinder with the end orbits of the limits on the pair of pants and on the inserted
plane, choosing the heights so that no energy is lost between the levels, and the bubbles at the
bubbling points are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking.
-/

public section

open Bundle Complex Filter Function MeasureTheory Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold NNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-- **Solutions of the capping families break off Floer cylinders along the neck.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed symplectic
manifold. Cap the input `q ≠ ∞` of the pair of pants with Hamiltonians `Hb` by the negative plane
with Hamiltonian `Hb q`, along necks of lengths `Lₖ > 2`. Let `Hb q` be `C⁴` and of period one in
time, with all its `1`-periodic orbits nondegenerate, and let `Jq(t)` be smooth almost complex
structures on `M` tamed by `ω`, of period one in `t` and jointly `C³` on `ℝ × M`. Let `e : M → F`
be a `C¹` injective map with injective differential into a finite-dimensional normed space, such
as a Whitney embedding. There is a threshold `δ > 0` with the following property. Let `uₖ` be
smooth maps of the capped cylinders `ℂ ∖ {c_q'}`, read in real coordinates, which solve there the
Floer equation of the capping datum `plumbedPerturbation (Pi.single ∞ (Hb q)) Hb q Lₖ` for
structures `Jₖ` equal to `Jq(t)` on the necks, at the points `φ'_q(s, t)` of the positive end chart
of `q` with `2 ≤ s ≤ Lₖ - 2`, and whose Floer energy is at most `E₀`. Let `ρₖ → ∞` be heights with
`Lₖ - ρₖ → ∞`. Then there are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with
`#Z * δ ≤ E₀` and a map `v` of period one in `t` such that, writing `U` for the complement of the
translates `Z + (0, n)` of `Z`,

* `v` is `C¹` on `U` and solves there the Floer equation of `Hb q (t) dt` and `Jq(t)`;
* along `φ` the readings `z ↦ uₖ(φ'_q(z + (ρₖ, 0)))` of the necks converge to `v` on `U`, locally
  uniformly after applying `e`;
* the energy density of `v` is integrable over the strip `ℝ × [0, 1)`, with energy at most `E₀`;
* there are `1`-periodic orbits `x₋` and `x₊` of `Hb q` such that the loops `t ↦ v(s, t)` converge
  to `x₋` as `s → -∞` and to `x₊` as `s → ∞`, pointwise in `M` and uniformly after applying `e`.

The capping structures satisfy the hypothesis on the structures along the necks, with `Jq` the end
structures of the input `q`
(`TauCeti.SmoothTwoForm.Compatible.cappingAlmostComplex_positiveEndChart`). -/
theorem exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_capping_neck
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf)
    {Jq : ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ t, ω.Tames (Jq t))
    (hJqp : Periodic Jq 1)
    (hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq p.1).toEndomorphism p.2)))
    (hHq : Periodic (Hb q) 1) (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 0 1) (x 0)) :
    ∃ δ > (0 : ℝ), ∀ ⦃L ρ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 2 < L k) → Tendsto ρ atTop atTop → Tendsto (fun k ↦ L k - ρ k) atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
        {z | equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k s t, 2 ≤ s → s ≤ L k - 2 →
        Jk k (positiveEndChart q (s, t)) = (Jq t).almostComplexStructureAt) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z.card : ℝ) * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n z ↦ e (u (φ n) (positiveEndChart q (z + (ρ (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((Jq y.2).almostComplexStructureAt (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ Hb q z.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hb q z.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hb q z.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- The end structures read `C³` in the charts of `M` and are uniformly tame for `e`.
  obtain ⟨hJt, c, hc, hJc⟩ :=
    hω.contDiffOn_almostComplexInChartAt_and_exists_pos_forall_mul_norm_le q hJq hJqp hJqs he
  simp only [endSign_eq_one hq, one_mul] at hJt hJc
  -- The capping datum is the plumbed perturbation of a pair of pants whose output Hamiltonian is
  -- `Hb q`, the Hamiltonian of the receiving end `q`.
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_plumbedPerturbation_neck
      (Ha := Pi.single inf (Hb q)) hq (by simp) hHqs hHq hJt
      (fun t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt (hJqp t))
      he he_inj hde hc hJc hnd
  refine ⟨δ, hδ, fun L ρ u Jk E₀ hL hρ hLρ hu hfl hJk hE ↦ ?_⟩
  -- The plumbed spheres `ℂ ∖ {0, 1, ψ_L(1)}` lie in the capped cylinders.
  exact hneck hL hρ hLρ (fun k ↦ (hu k).mono fun z hz ↦ .inr hz.1)
    (fun k z hz ↦ hfl k z (.inr hz.1)) hJk E₀.coe_nonneg
    (fun k ↦ by rw [ENNReal.ofReal_coe_nnreal]; exact hE k)

end TauCeti.SmoothTwoForm.IsNondegenerate
