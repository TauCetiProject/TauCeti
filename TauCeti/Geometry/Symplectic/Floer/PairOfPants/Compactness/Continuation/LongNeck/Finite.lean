/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed

/-!
# Finitely many bubbling points at the long-neck end of the continuation family

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians. The
homotopy that proves it counts the pairs of pants `S = ℂ ∖ {0, 1}` with continuation necks on their
ends: the perturbations `K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, with necks
at the positions `L_q` from the inner Hamiltonians `G_q` to the outer ones `H_q`, and the
structures
`J_L = TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`.
As every `L_q → ∞` the surface breaks into the pair of pants with the inner data `G`, `J₁` and a
continuation cylinder on each end. In a closed manifold `M`, the solutions converge on the whole
pair of pants off a set of bubbling points meeting every compact subset of `S` in finitely many
points (`exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_pantsContinuation_longNeck` in
the namespace `TauCeti.SmoothTwoForm.Compatible`), but the energy thresholds of that exhaustion
argument depend on the compact set, so it does not bound the number of bubbling points. This file
shows that the set of bubbling points is finite, with at most `(A + ∑ q, (B_q + Δ_q)) / δ` points
for a threshold `δ > 0` depending only on the data, for solutions of topological energy at most
`A`.

On the truncation `S_T`, once `T ≤ L_q` on every end, `K_L` and `J_L` are the pair-of-pants data
of `G` and `J₁` (`isComplexLinearMap_perturbedMFDeriv_pantsContinuation_iff_of_mem_truncation` in
the namespace `TauCeti.SmoothTwoForm.Compatible`), which do not depend on `L`; beyond the height `2`
of each end `q` the pair-of-pants structure of `J₁` is the end structure `J₁ q (±t)`
(`TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex_positiveEndChart`). So at the least
neck position `Tₖ = min_q Lₖ q`, the solutions are Floer pairs of pants of `G` and `J₁` on
`S_{Tₖ}`, of energy at most `A + ∑ q, (B_q + Δ_q)` there by the energy identity of the family
(`isComplexLinearMap_and_setIntegral_le_pairOfPants_of_subset_truncation` in the namespace
`TauCeti.SmoothTwoForm.Compatible`). As `Tₖ → ∞` the theorem for Floer pairs of pants on exhausting
truncations
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPants_of_truncation` in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exhaustion`) applies. On `S_{Tₖ}` the
energy densities of the family and of the pair of pants of `G` agree, so the energy concentrating at
a bubbling point is energy of the solutions of the family.

## Main results

* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_pairOfPants`
  in the namespace `TauCeti.SmoothTwoForm.Compatible`: as every neck position tends to infinity, a
  subsequence of the solutions converges on the whole pair of pants off a finite set `Z` of
  bubbling points with `#Z * δ ≤ A + ∑ q, (B_q + Δ_q)`.

The `C¹` regularity and the energy of the limit, and its orbits at the ends, are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.LimitOrbit`. The
continuation cylinders on the necks, the Floer cylinders of the inner Hamiltonians that break off
between the pair of pants and the necks, and the bubbles at the bubbling points are not treated
here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere
open scoped Manifold ENNReal

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace X M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {G H : Puncture → ℝ → M → ℝ}
  {J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M} {e : M → F}

/-- **Compactness at the long-neck end of the continuation family on the whole pair of pants, off
finitely many bubbling points.** Let `σ` be a two-form on a closed manifold `M` compatible with a
smooth almost complex structure `J₀`, let the inner and outer end structures `J₁ q t`, `J₂ q t` be
tamed by `σ`, with `J₁ q` of period one in `t` and jointly `C²` on `ℝ × M`, and let `G_q`, `H_q` be
period-one Hamiltonians, `G_q` of class `C³` and `H_q` of class `C¹`, with `|G_q|, |H_q| ≤ B_q` and
`|H_q - G_q| ≤ Δ_q`. Let `e : M → F` be an injective `C¹` map into a normed space, such as the
Whitney embedding. There is a threshold `δ > 0` with the following property. Let `uₖ` be `C³` maps
from `S = ℂ ∖ {0, 1}` to `M` solving the Floer equation of the continuation family for neck
positions `Lₖ`, for the structures of the family, with `Lₖ q → ∞` on every end, whose end loops
converge pointwise to loops `xₖ q`, whose symplectic area density is integrable over `S`, and
whose topological energy `∫_S uₖ^*σ + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `A`; finiteness of
their energy is not assumed. Then there are a subsequence `φ`, a finite set `Z ⊆ S` with
`#Z * δ ≤ A + ∑ q, (B_q + Δ_q)` and a map `v`, continuous on `S \ Z`, such that along `φ`

* every disc about a point of `Z` eventually carries Floer energy of the solutions at least `δ`;
* the energy densities of the pair-of-pants perturbation of `G`, which are those of the solutions on
  every truncation `S_T` once `T ≤ L_{φ n} q` on every end, are eventually bounded near every point
  of `S \ Z`;
* the solutions converge to `v` on `S \ Z`, locally uniformly after applying `e` and pointwise in
  `M`.

No condition is put on the images of the solutions; the energy that escapes along the necks is
not seen by `v`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_pairOfPants
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ q, Tendsto (fun k ↦ L k q) atTop atTop) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  have hω := h₀.isNondegenerate
  -- The pair-of-pants structure of `J₁`, extended to the plane chart, is the end structure
  -- `J₁ q (±t)` beyond the height `2` of each end.
  obtain ⟨J', hJ', hJ'C, hJ't⟩ := h₀.exists_eq_pairOfPantsAlmostComplex hJ₁ hJ₁p hJ₁s
  have hJend (q : Puncture) (ζ : ℝ × ℝ) (hζ : 2 ≤ ζ.1) :
      J' (positiveEndChart q ζ) = (J₁ q (q.endSign * ζ.2)).almostComplexStructureAt := by
    have hζS := positiveEndChart_mem_thricePuncturedSphereReal (q := q) (two_pos.trans_le hζ)
    rw [hJ' _ hζS, h₀.pairOfPantsAlmostComplex_positiveEndChart J₁ hJ₁ (hJ₁p q) hζ hζS]
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPants_of_truncation
      hG hGs hJ'C hJ't hJ₁ hJ₁p hJ₁s hJend he he_inj
  refine ⟨δ, hδ, fun L u x A hL hu hfl hx harea htop ↦ ?_⟩
  -- On the truncation `S_{Tₖ}` at the least neck position `Tₖ`, the solutions are Floer pairs of
  -- pants of `G` and `J₁`, of energy at most `A + ∑ q, (B_q + Δ_q)` there.
  set T : ℕ → ℝ := fun k ↦ ⨅ q, L k q
  have hTL (k : ℕ) (q : Puncture) : T k ≤ L k q := ciInf_le (Finite.bddBelow_range _) q
  have : Nonempty Puncture := ⟨.inf⟩
  have hT : Tendsto T atTop atTop := tendsto_atTop.2 fun b ↦
    (eventually_all.2 fun q ↦ tendsto_atTop.1 (hL q) b).mono fun _ hk ↦ le_ciInf hk
  have hTm (k : ℕ) := (isCompact_preimage_truncation (T k)).isClosed.measurableSet
  have hk (k : ℕ) := h₀.isComplexLinearMap_and_setIntegral_le_pairOfPants_of_subset_truncation hJ'
    hG hH (fun q ↦ (hGs q).of_le (by norm_num)) hHs hGB hHB hΔ (hTL k)
    ((hu k).of_le (by norm_num)) (hfl k) (hx k) (harea k) (htop k) (hTm k) subset_rfl
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hev, hpt⟩ := hconv hT hu (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2)
  refine ⟨φ, Z, v, hφ, hZ, hcard, fun z hz ε hε ↦ ?_, hbd, hv, hev, hpt⟩
  -- The energy of the pair of pants over the part of a disc in the truncation is energy of the
  -- continuation family over its part in `S`, where the energy density of the family is
  -- integrable and nonnegative.
  have hint (k : ℕ) := h₀.integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation J₁ J₂
    hJ₁ hJ₂ hG hH (fun q ↦ (hGs q).of_le (by norm_num)) hHs hHB ((hu k).of_le (by norm_num)) (hx k)
    (harea k) (hfl k)
  have hBS : MeasurableSet (ball z ε ∩ thricePuncturedSphereReal) :=
    measurableSet_ball.inter isOpen_thricePuncturedSphereReal.measurableSet
  filter_upwards [hconc z hz ε hε] with n hn
  refine hn.trans (Eq.trans_le (setIntegral_congr_fun (measurableSet_ball.inter (hTm _))
    fun y hy ↦ σ.floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_of_mem_truncation
      (hTL _) _ hy.2).symm (setIntegral_mono_set ((hint _).mono_set inter_subset_right)
        ((ae_restrict_mem hBS).mono fun y hy ↦ floerEnergyDensity_nonneg hω (hω.tames_iff.1
          (h₀.tames_pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ _ _) _) (hfl _ y hy.2))
        (inter_subset_inter_right _
          (preimage_truncation_subset_thricePuncturedSphereReal _)).eventuallySubset))

end TauCeti.SmoothTwoForm.Compatible
