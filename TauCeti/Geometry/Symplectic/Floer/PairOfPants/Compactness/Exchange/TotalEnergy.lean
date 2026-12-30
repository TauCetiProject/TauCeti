/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Offset
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.TotalEnergy

/-!
# The total energy of a broken limit of the input-exchange family

Let `uₙ` be Floer solutions on the pair of pants `S = ℂ ∖ {0, 1}` for the members `K_{cₙ}` of the
input-exchange family (`TauCeti.Floer.exchangePerturbation`), with `cₙ → c₀` in `[0, 1]`, which
converge to a broken configuration: a map `v` on `S`, levels `w q i` along the three ends, and
bubbles at finitely many points of all these pieces, which carry masses. The output end is read in
its end chart recentred at `cₙ`, which moves with the solutions. This file shows that all the
pieces together carry at most the energy of the solutions:

`∫_S ρ(v) + ∑ m z + ∑_q ∑_i (∫_{ℝ × [0, 1)} ρ(w q i) + ∑ μ q i z) ≤ liminf ∫_S ρ(uₙ)`

(`SmoothTwoForm.IsNondegenerate.eventually_lt_setIntegral_floerEnergyDensity_of_levels_exchange`).

It is the case `b_c = c` of the theorem for families whose output end is recentred at a real number
`b_p` with `|b_p| ≤ 1`
(`TauCeti.SmoothTwoForm.IsNondegenerate.eventually_lt_setIntegral_floerEnergyDensity_of_levels`):
beyond the height `2` the perturbation `K_c` is `H_q(t) dt` on the input ends and on the output end
recentred at `c`, and for `C³` Hamiltonians `H_q` its Hamiltonian vector fields are `C²` in the
charts of `M`, jointly in `c`, `z ∈ S` and the point of `M`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product and the compactness
  of the moduli spaces of pairs of pants up to breaking at the ends.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Sections 4.6 and 5.3, on the energy of the limits of
  `J`-holomorphic curves and their bubbles.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **The pieces of a broken limit of the input-exchange family carry at most the energy of the
solutions, all together.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_q`
be `C³` Hamiltonians of period one, `K_c` the perturbations of the input-exchange family, and `J_c`
structures which are `C²` in the charts of `M` over an open set `W ⊇ C × S`, for a compact window
`C ⊆ [0, 1]`, and tamed by `ω` over `C × S`, equal beyond the height `T₀` to `J_q(t)` on each input
end `q` and to `J_∞(t)` on the output end recentred at `c`. Let `uₙ` be smooth solutions on `S`, of
integrable energy density, for parameters `cₙ ∈ C`, `cₙ → c₀`, and let `e : M → F` be an injective
`C¹` map. Suppose that

* `uₙ → v` pointwise on `S` off a finite set `Z`, with `v` of finite energy, and the points
  `z ∈ Z` carry masses `m z`: for arbitrarily small `ε > 0`, the energies of the `uₙ` over `B_ε(z)`
  converge to `m z` plus the energy of `v`;
* along every end `q` there are finitely many heights `σ q i n → ∞`, which drift apart, and maps
  `w q i` of period one in `t` and finite energy over a period, to which the ends recentred at
  `cₙ` and translated by the heights, `z ↦ uₙ(φ'_q(z + (σ q i n, 0)) + endOffset cₙ q)`, converge
  pointwise off the translates of a finite set `Zq q i ⊆ ℝ × [0, 1)`, whose points `z` carry
  masses `μ q i z` in the same sense.

Then every `a` smaller than the total energy
`∫_S ρ(v) + ∑_{z ∈ Z} m z + ∑_q ∑_i (∫_{ℝ × [0, 1)} ρ(w q i) + ∑_{z ∈ Zq q i} μ q i z)` is
eventually less than `∫_S ρ(uₙ)`. -/
theorem eventually_lt_setIntegral_floerEnergyDensity_of_levels_exchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q ≠ inf, ∀ s t x, T₀ ≤ s → J c (endChart q (s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart inf (-s, t) + (c, 0)) x = Jq inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {c : ℕ → ℝ} {c₀ : ℝ} (hcC : ∀ n, c n ∈ C) (hc : Tendsto c atTop (𝓝 c₀))
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) thricePuncturedSphereReal)
    (hfl : ∀ n, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c n) z (u n z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c n) (equivRealProdCLM.symm z) x Complex.I)
          (u n) z).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H (c n) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H (c n) (equivRealProdCLM.symm z) x Complex.I) (u n))
      thricePuncturedSphereReal)
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ thricePuncturedSphereReal) {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hlim : ∀ y ∈ thricePuncturedSphereReal \ ↑Z,
      Tendsto (fun n ↦ e (u n y)) atTop (𝓝 (e (v y))))
    (hintv : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I) v)
      thricePuncturedSphereReal)
    (hm : ∀ z ∈ Z, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H (c n) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H (c n) (equivRealProdCLM.symm z) x Complex.I)
        (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I) v y)))
    {k : Puncture → ℕ} {σ : ∀ q, Fin (k q) → ℕ → ℝ} (hσ : ∀ q i, Tendsto (σ q i) atTop atTop)
    (hσd : ∀ q i j, i < j → Tendsto (fun n ↦ σ q j n - σ q i n) atTop atTop)
    {Zq : ∀ q, Fin (k q) → Finset (ℝ × ℝ)}
    (hZq : ∀ q i, (Zq q i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1)
    {w : ∀ q, Fin (k q) → ℝ × ℝ → M} {μ : ∀ q, Fin (k q) → ℝ × ℝ → ℝ}
    (hwper : ∀ q i s t, w q i (s, t + 1) = w q i (s, t))
    (hwlim : ∀ q i, ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq q i},
      Tendsto (fun n ↦ e (u n (positiveEndChart q (y + (σ q i n, 0)) + endOffset (c n) q))) atTop
        (𝓝 (e (w q i y))))
    (hintw : ∀ q i, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H q w.2) (w q i)) (univ ×ˢ Ico 0 1))
    (hμ : ∀ q i, ∀ z ∈ Zq q i, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun w ↦ u n (positiveEndChart q (w + (σ q i n, 0)) + endOffset (c n) q)) y) atTop
      (𝓝 (μ q i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y)))
    {a : ℝ} (ha : a < (∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I) v y) +
        ∑ z ∈ Z, m z +
        ∑ q, ∑ i, ((∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y) + ∑ z ∈ Zq q i, μ q i z)) :
    ∀ᶠ n in atTop, a < ∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H (c n) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H (c n) (equivRealProdCLM.symm z) x Complex.I) (u n) y := by
  -- The perturbations are `C³` over `S`, so the data are `C²` over the part of `W` over `S`.
  have hX (w : ℂ) (α : M) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_exchangePerturbation (n := 2) hH hHs w α).mono
      (prod_mono_left inter_subset_right :
        (W ∩ univ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target ⊆ _)
  refine hω.eventually_lt_setIntegral_floerEnergyDensity_of_levels (T₀ := max T₀ 2)
    (b := fun c ↦ c) (Jq := fun q t ↦ Jq q (q.endSign * t))
    (hW.inter (isOpen_univ.prod isOpen_thricePuncturedSphereReal))
    (subset_inter hCW (prod_mono_left (subset_univ _)))
    (fun α ↦ (hJ α).mono (prod_mono_left inter_subset_left)) (hX 1) (hX Complex.I) hJt
    (fun c hc ↦ abs_le.2 ⟨by linarith [(hC₀₁ hc).1], (hC₀₁ hc).2⟩) (fun c hc ↦ ?_) hH hHs
    (fun c hc q s t x hs ↦ ?_) he he_inj hcC
    (hC.isClosed.mem_of_tendsto hc (.of_forall hcC)) hc hu hfl hint hZ hlim hintv hm hσ hσd hZq
    hwper hwlim hintw hμ ha
  · exact eq_smul_endAngularForm_of_add_endOffset
      (fun q hq w x hw ↦ exchangePerturbation_eq_smul_endAngularForm (hC₀₁ hc).1 (hC₀₁ hc).2 hq
        ((le_max_right _ _).trans hw) x)
      fun w x hw ↦ exchangePerturbation_add_eq_smul_endAngularForm (hC₀₁ hc).1 (hC₀₁ hc).2
        ((le_max_right _ _).trans hw) x
  · rw [positiveEndChart_mk]
    exact eq_of_endChart_add_endOffset
      (fun q hq s t x hs ↦ by rw [endSign_eq_one hq, one_mul]; exact hJe c hc q hq s t x hs)
      (hJe' c hc) q s _ x ((le_max_left _ _).trans hs)

end TauCeti.SmoothTwoForm.IsNondegenerate
