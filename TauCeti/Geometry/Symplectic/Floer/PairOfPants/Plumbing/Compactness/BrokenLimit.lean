/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.LevelChain
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.LimitOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Neck
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset

/-!
# Plumbed four-punctured spheres converge to a broken configuration at the long-neck end

Plumb the output end at `∞` of a pair of pants `S'`, with Hamiltonians `Ha`, into the input end
`q ≠ ∞` of a pair of pants `S`, with Hamiltonians `Hb q = Ha ∞`, along a neck of length `L`. The
result is the four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ_L(1)}`, for the plumbing map
`ψ_L = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`, with the plumbed perturbation
`TauCeti.Floer.plumbedPerturbation`. As `L → ∞` these domains break into the two pairs of pants:
this is the broken-product end of the one-parameter family of four-punctured spheres behind the
associativity of the pair-of-pants product, whose two ends are the two ways of composing two
products.

This file assembles the broken configuration at that end in a closed manifold `M`
(`exists_pos_forall_exists_strictMono_levels_and_tendsto_plumbedPerturbation_longNeck`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). Let `uₖ` be smooth solutions on `Σ_{Lₖ}` of the
Floer equation of the plumbed perturbation, for neck lengths `4 < Lₖ → ∞`, with Floer energy at
most `E₀`, which converge along the four free ends of `Σ_{Lₖ}` to fixed orbits. Along one
subsequence:

* **The two pieces.** The solutions converge on the receiving pair of pants, off a finite set `Z`
  of bubbling points, to a Floer pair of pants `v` of the Hamiltonians `Hb`, and read through the
  plumbing maps `ψ_{Lₖ}` on the inserted pair of pants, off a finite set `Z'`, to a Floer pair of
  pants `v'` of the Hamiltonians `Ha` (`TauCeti.SmoothTwoForm.IsFloerLimitOn`), the energies of `v`
  and `v'` adding up to at most `E₀`; the loops of `v` along each end `r` converge to a one-periodic
  orbit `y r` of `Hb r`, and those of `v'` to an orbit `y' r` of `Ha r`
  (`exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_plumbedPerturbation_pieces`).
* **The free ends.** Along each of the two free ends `r ≠ q` of the receiving pair of pants, read
  in its positive end chart `φ'_r`, and each of the two inputs `p` of the inserted one, read through
  `ψ_{Lₖ} ∘ φ'_p`, the solutions converge to a chain of Floer cylinders of the end data
  (`TauCeti.SmoothTwoForm.IsLevelChain`), sphere bubbles being allowed at their bubbling points
  (`exists_pos_forall_exists_strictMono_forall_levels_plumbedPerturbation`).
* **The neck.** Along the neck of the end `q`, the readings `uₖ ∘ φ'_q` converge to a chain of Floer
  cylinders of `Hb q(t) dt` and the end structures `J_q(t)`, with no energy concentrating elsewhere
  in the neck (`exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck`).
* **The matching.** The chain along a free end `r` runs from the end orbit of `v` at `r`, read in
  the positive end chart, to the orbit of the solutions there; the chain along an input `p` runs
  from `y' p` to the orbit of the solutions there; and the chain along the neck runs from `y q` to
  `y' ∞`, with `y q = y' ∞` when it has no level.

Each chain theorem says that its first orbit is the end orbit of every limit of the solutions along
that end, along every further subsequence. The limits `v` and `v'` are such limits, since they are
pointwise limits off finite sets, which the points far out along the ends avoid
(`exists_mem_periodicSolutions_and_tendsto_positiveEndChart_of_endChart`, and
`exists_isOpen_subset_sdiff_forall_lt` for the output end of `v'`). The chains along the free ends
persist along every further subsequence, so they are extracted first; the limits on the two pieces
come next, and the chain along the neck last. The limits on the pieces persist along the
subsequence that the neck selects (`TauCeti.SmoothTwoForm.IsFloerLimitOn.comp_strictMono`).

The bubble trees at the bubbling points of the pieces and of the levels, and the energy carried by
the necks between the pieces and the levels, are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold NNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Ha Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- If maps `wₙ` converge pointwise to `v` on `S` off a finite set `Z`, then far out along the
output end, at the points `φ_∞(s, 0)` for `s → -∞`, they converge to `v` after applying a
continuous `e`. -/
private theorem eventually_tendsto_endChart_inf_atBot (he : Continuous e)
    {w : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)}
    (hpt : ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ w n z) atTop (𝓝 (v z))) :
    ∀ᶠ s in atBot, Tendsto (fun n ↦ e (w n (endChart inf (s, 0)))) atTop
      (𝓝 (e (v (endChart inf (s, 0))))) := by
  -- Far out along the output end, read in its positive end chart, the end lies in `S \ Z`.
  obtain ⟨a, -, U, -, hUZ, -, hU⟩ := exists_isOpen_subset_sdiff_forall_lt inf Z 0
  filter_upwards [eventually_lt_atBot (-a)] with s hs
  have hmem := hUZ (hU (-s, 0) (show a < -s by linarith))
  rw [positiveEndChart_inf, neg_neg, neg_zero] at hmem
  exact (he.tendsto _).comp (hpt _ hmem)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The orbits of the end Hamiltonian `H'_r` of the positive end chart are nondegenerate on every
end `r` if those of every `H r` and of the reversed output Hamiltonian `H'_∞` are: on an input end
`H'_r = H r`. -/
private theorem isNondegenerateFixedPt_positiveEndHamiltonian {H : Puncture → ℝ → M → ℝ}
    (hnd : ∀ r, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H r t)) 0 1) (y 0))
    (hndinf : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) 0 1) (x 0))
    (r : Puncture) : ∀ x ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H r t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H r t)) 0 1) (x 0) := by
  by_cases hr : r = inf
  · subst hr
    exact hndinf
  · rw [positiveEndHamiltonian_of_endSign_eq_one H (endSign_eq_one hr)]
    exact hnd r

variable [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hab : Hb q = Ha inf)
  (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
  (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Ha r)))
  (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
  (hnda : ∀ r, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha r t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Ha r t)) 0 1) (y 0))
  (hndb : ∀ r, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 0 1) (y 0))
  (hndinf : ∀ x ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb inf t)) 1,
    IsNondegenerateFixedPt I (timeDependentFlowOf
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb inf t)) 0 1) (x 0))
  {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J)
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJ' : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J')
    (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
  (hJ't : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J' z x))
  {Jq Jq' : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ r t, ω.Tames (Jq r t))
  (hJq' : ∀ r t, ω.Tames (Jq' r t)) (hJqp : ∀ r, Periodic (Jq r) 1)
  (hJqp' : ∀ r, Periodic (Jq' r) 1)
  (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
    (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 ((Jq r p.1).toEndomorphism p.2)))
  (hJqs' : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
    (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 ((Jq' r p.1).toEndomorphism p.2)))
  (hJqs₃' : ∀ p : {p : Puncture // p ≠ inf}, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
    (fun p' : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p'.2 ((Jq' p p'.1).toEndomorphism p'.2)))
  (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
    J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
  (hJend' : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
    J' (positiveEndChart r ζ) = (Jq' r (r.endSign * ζ.2)).almostComplexStructureAt)
  (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
  (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
    c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
  (hJ'c : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
    c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' z x v))

include hω hq hab hHa hHb hHas hHbs hnda hndb hndinf hJ hJ' hJt hJ't hJq hJq' hJqp hJqp' hJqs
  hJqs' hJqs₃' hJend hJend' he he_inj hde hJc hJ'c in
/-- **Plumbed four-punctured spheres converge to a broken configuration at the long-neck end.** Let
`ω` be a nondegenerate two-form on a closed manifold `M`. Plumb the output end of a pair of pants
with Hamiltonians `Ha` into the input end `q ≠ ∞` of a pair of pants with Hamiltonians `Hb`, with
`Hb q = Ha ∞`. Let all `Ha r` and `Hb r` be period-one and `C⁴`, with all one-periodic orbits of
every `Ha r`, every `Hb r` and of the reversed output Hamiltonian
`H'_∞ = positiveEndHamiltonian Hb ∞` nondegenerate. Let `J` and `J'` be structures over the two
pairs of pants and `Jq r`, `Jq' r` end structures as in
`exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_plumbedPerturbation_pieces`, with
every `Jq r` and the input structures `Jq' p`, `p ≠ ∞`, moreover `C³` on `ℝ × M`, and let
`e : M → F` be a `C¹` injective map with injective differential into a finite-dimensional normed
space, such as a Whitney embedding. Then there are a threshold `δ > 0` of the pieces, constants
`δn`, `ℓn`, `κn > 0` of the neck, and constants `δb r`, `ℓb r`, `κb r > 0` of each free end `r ≠ q`
of the receiving pair of pants and `δa p`, `ℓa p`, `κa p > 0` of each input `p ≠ ∞` of the
inserted one, with the following property.

Let `uₖ` be smooth maps on the plumbed spheres `Σ_{Lₖ}` solving the Floer equation of the plumbed
perturbation for structures `Jₖ`, with `4 < Lₖ → ∞` and Floer energy at most `E₀`. Let `Jₖ` be `J`
on the truncation `S_{(Lₖ - 2)/2}` and `J'` on its image under `ψ_{Lₖ}`, the end structure `J_q(t)`
on the neck `φ'_q(s, t)`, `2 ≤ s ≤ Lₖ - 2`, the end structure `J_r(±t)` at `φ'_r(s, t)`, `s ≥ 2`,
for each free end `r`, and `J'_p(t)` at `ψ_{Lₖ}(φ'_p(s, t))`, `s ≥ 2`, for each input `p`. Let the
solutions converge at `t = 0`, after applying `e`, to a one-periodic orbit `x r` of `H'_r` along
each free end `r`, and to a one-periodic orbit `x' p` of `Ha p` along each input `p`. Then along a
subsequence `φ`:

* the solutions converge on `S`, off a finite set `Z ⊆ S` with `#Z * δ ≤ E₀` at whose points energy
  at least `δ` concentrates, to a solution `v` of the pair-of-pants data of `Hb` and `J`, and read
  through `ψ_{L_(φ n)}`, off a finite set `Z' ⊆ S` with `#Z' * δ ≤ E₀`, to a solution `v'` of the
  pair-of-pants data of `Ha` and `J'`, in the sense of `TauCeti.SmoothTwoForm.IsFloerLimitOn`, and
  the energies of `v` and `v'` add up to at most `E₀`;
* the loops of `v` along each end `r` converge to a one-periodic orbit `y r` of `Hb r`, and those of
  `v'` to a one-periodic orbit `y' r` of `Ha r`;
* along each free end `r`, the readings `u_(φ n) ∘ φ'_r` converge to a chain of levels
  (`TauCeti.SmoothTwoForm.IsLevelChain`) at heights above `3`, with no energy concentrating far
  from the heights, from the orbit `t ↦ y r (±t)` to `x r`;
* along each input `p`, the readings `u_(φ n) ∘ ψ_{L_(φ n)} ∘ φ'_p` converge to such a chain from
  `y' p` to `x' p`;
* along the neck, the readings `u_(φ n) ∘ φ'_q` converge to a chain of levels with the properties
  of `exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck`, which runs from `y q`
  to `y' ∞`: its orbits `γ 0, …, γ m` satisfy `γ 0 = y q` and `γ m = y' ∞` when `m > 0`, and
  `y q = y' ∞` when there is no level. -/
theorem exists_pos_forall_exists_strictMono_levels_and_tendsto_plumbedPerturbation_longNeck :
    ∃ δ > (0 : ℝ), ∃ δn > (0 : ℝ), ∃ ℓn > (0 : ℝ), ∃ κn > (0 : ℝ),
    ∃ δb ℓb κb : {r : Puncture // r ≠ q} → ℝ, (∀ r, 0 < δb r ∧ 0 < ℓb r ∧ 0 < κb r) ∧
    ∃ δa ℓa κa : {p : Puncture // p ≠ inf} → ℝ, (∀ p, 0 < δa p ∧ 0 < ℓa p ∧ 0 < κa p) ∧
      ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z) →
      (∀ k, ∀ w ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2),
        Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k s t, 2 ≤ s → s ≤ L k - 2 →
        Jk k (positiveEndChart q (s, t)) = (Jq q t).almostComplexStructureAt) →
      (∀ (r : {r : Puncture // r ≠ q}) k s t, 2 ≤ s →
        Jk k (positiveEndChart r (s, t)) = (Jq r (r.val.endSign * t)).almostComplexStructureAt) →
      (∀ (p : {p : Puncture // p ≠ inf}) k s t, 2 ≤ s →
        Jk k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t))) =
          (Jq' p t).almostComplexStructureAt) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ E₀) →
      ∀ ⦃x : {r : Puncture // r ≠ q} → ℝ → M⦄ ⦃x' : {p : Puncture // p ≠ inf} → ℝ → M⦄,
      (∀ r : {r // r ≠ q}, x r ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1) →
      (∀ p : {p // p ≠ inf},
        x' p ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1) →
      (∀ (r : {r // r ≠ q}) k,
        Tendsto (fun s ↦ e (u k (positiveEndChart r (s, 0)))) atTop (𝓝 (e (x r 0)))) →
      (∀ (p : {p // p ≠ inf}) k, Tendsto (fun s ↦ e (u k (realChart (q.plumbingMap (L k))
        (positiveEndChart p (s, 0))))) atTop (𝓝 (e (x' p 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z Z' : Finset (ℝ × ℝ)) (v v' : ℝ × ℝ → M) (y y' : Puncture → ℝ → M),
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ (E₀ : ℝ) ∧
        ↑Z' ⊆ thricePuncturedSphereReal ∧ Z'.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation Ha Hb q (L (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q (L (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y)) ∧
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε ∩ equivRealProdCLM.symm ⁻¹' truncation ((L (φ n) - 2) / 2 - 1),
            ω.floerEnergyDensity
              (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
              (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y) ∧
        ω.IsFloerLimitOn (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) J e
          (fun n ↦ u (φ n)) (thricePuncturedSphereReal \ ↑Z) v ∧
        ω.IsFloerLimitOn (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I) J' e
          (fun n ↦ u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))
          (thricePuncturedSphereReal \ ↑Z') v' ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∫ y in thricePuncturedSphereReal \ ↑Z', ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            v' y ≤ E₀ ∧
        (∀ r, y r ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1 ∧
          TendstoUniformly (fun s t ↦ e (v (endChart r (r.endSign * s, t)))) (e ∘ y r) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart r (r.endSign * s, t))) atTop (𝓝 (y r t))) ∧
        (∀ r, y' r ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha r t)) 1 ∧
          TendstoUniformly (fun s t ↦ e (v' (endChart r (r.endSign * s, t)))) (e ∘ y' r) atTop ∧
            ∀ t, Tendsto (fun s ↦ v' (endChart r (r.endSign * s, t))) atTop (𝓝 (y' r t))) ∧
        (∀ r : {r : Puncture // r ≠ q}, ∃ (m : ℕ) (σ : Fin m → ℕ → ℝ) (γ : Fin (m + 1) → ℝ → M),
          ω.IsLevelChain (positiveEndHamiltonian Hb r)
            (fun t ↦ (Jq r (r.val.endSign * t)).almostComplexStructureAt) e (δb r) (ℓb r) (κb r)
            E₀ (fun n ↦ u (φ n) ∘ positiveEndChart r) σ γ ∧ (∀ i n, 3 < σ i n) ∧
          (∃ D : ℝ, ∀ n s, 3 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓb r) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity
              (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian Hb r p.2)
              (u (φ n) ∘ positiveEndChart r) z) < ENNReal.ofReal (δb r)) ∧
          γ 0 = (fun t ↦ y r (r.val.endSign * t)) ∧ γ (Fin.last m) = x r ∧
          ∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1) ∧
        (∀ p : {p : Puncture // p ≠ inf}, ∃ (m : ℕ) (σ : Fin m → ℕ → ℝ) (γ : Fin (m + 1) → ℝ → M),
          ω.IsLevelChain (Ha p) (fun t ↦ (Jq' p t).almostComplexStructureAt) e (δa p) (ℓa p)
            (κa p) E₀ (fun n ↦ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) ∘
              positiveEndChart p) σ γ ∧ (∀ i n, 3 < σ i n) ∧
          (∃ D : ℝ, ∀ n s, 3 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓa p) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity
              (fun _ _ ↦ 0) (fun p' ↦ Ha p p'.2)
              ((u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) ∘ positiveEndChart p) z) <
              ENNReal.ofReal (δa p)) ∧
          γ 0 = y' p ∧ γ (Fin.last m) = x' p ∧
          ∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1) ∧
        ∃ (m : ℕ) (σ : Fin m → ℕ → ℝ) (γ : Fin (m + 1) → ℝ → M),
          ω.IsLevelChain (Hb q) (fun t ↦ (Jq q t).almostComplexStructureAt) e δn ℓn κn E₀
            (fun n ↦ u (φ n) ∘ positiveEndChart q) σ γ ∧
          (∀ i, Tendsto (fun n ↦ L (φ n) - σ i n) atTop atTop) ∧
          (∀ i n, 3 < σ i n ∧ σ i n + ℓn < L (φ n) - 3) ∧
          (∃ D : ℝ, ∀ n s, 3 + D ≤ s → s + D ≤ L (φ n) - 3 → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓn) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity
              (fun _ _ ↦ 0) (fun p ↦ Hb q p.2) (u (φ n) ∘ positiveEndChart q) z) <
              ENNReal.ofReal δn) ∧
          (0 < m → ∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1) ∧
          (0 < m → γ 0 = y q ∧ γ (Fin.last m) = y' inf) ∧ (m = 0 → y q = y' inf) := by
  -- The thresholds of the pieces, the neck and the four free ends.
  obtain ⟨δ, hδ, hS⟩ :=
    hω.exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_plumbedPerturbation_pieces hq
      hHa hHb hHas hHbs hab hnda hndb hJ hJ' hJt hJ't hJq hJq' hJqp hJqp'
      (fun r ↦ (hJqs r).of_le (by norm_num)) hJqs' hJend hJend' he he_inj hde hJc hJ'c
  obtain ⟨δn, hδn, ℓn, hℓn, κn, hκn, hN⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck hq hab (hHbs q)
      (hHb q) (contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
        fun _ _ _ ↦ (hJqs q).contMDiffAt)
      (fun t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt (hJqp q t)) he
      he_inj hde (fun t x ↦ hω.tames_iff.1 (hJq q t) x) (hndb q)
  -- On the free ends the structures are `t ↦ J_r(±t)`, which are `C³`.
  obtain ⟨δb, ℓb, κb, hb, δa, ℓa, κa, ha, hF⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_plumbedPerturbation hq
      (Jb := fun r t ↦ (Jq r (r.val.endSign * t)).almostComplexStructureAt)
      (Ja := fun p t ↦ (Jq' p t).almostComplexStructureAt) (fun r ↦ hHb r) (fun r ↦ hHbs r)
      (fun r ↦ contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
        fun _ _ _ ↦ ((hJqs r).comp (((contDiff_const.mul contDiff_id).contMDiff.comp
          contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt)
      (fun r _ x ↦ hω.tames_iff.1 (hJq r _) x)
      (fun r t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt
        (periodic_comp_endSign_mul (hJqp r) t)) (fun p ↦ hHa p) (fun p ↦ hHas p)
      (fun p ↦ contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
        fun _ _ _ ↦ (hJqs₃' p).contMDiffAt) (fun p t x ↦ hω.tames_iff.1 (hJq' p t) x)
      (fun p t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt (hJqp' p t))
      he he_inj hde (fun r ↦ isNondegenerateFixedPt_positiveEndHamiltonian hndb hndinf r)
      fun p ↦ hnda p
  refine ⟨δ, hδ, δn, hδn, ℓn, hℓn, κn, hκn, δb, ℓb, κb, hb, δa, ℓa, κa, ha,
    fun L u Jk E₀ hL4 hL hu hfl hJΩ hJΩ' hJneck hJfree hJin hE x x' hx hx' hux hux' ↦ ?_⟩
  -- First the chains along the four free ends, which persist along every further subsequence.
  obtain ⟨φ₁, hφ₁, hchb, hcha⟩ := hF (T₀ := 2) (L := L) (u := u) (J := Jk) (E₀ := E₀)
    (fun k ↦ by linarith [hL4 k]) (fun r k s t x hs ↦ congrFun (hJfree r k s t hs) x)
    (fun p k s t x hs ↦ congrFun (hJin p k s t hs) x) hu hfl E₀.coe_nonneg
    (fun k ↦ (hE k).trans_eq ENNReal.ofReal_coe_nnreal.symm) hx hx' hux hux'
  -- Then the limits on the two pieces, with their end orbits, along a further subsequence `σ`.
  obtain ⟨σ, Z, Z', v, v', hσ, hZ, hcard, hZ', hcard', hconc, hconc', -, -, hv, hloc, hpt, -, hvfl,
    hv', hloc', hpt', -, hv'fl, hvint, hv'int, hvE, hend, hend'⟩ :=
    hS (L := fun n ↦ L (φ₁ n)) (u := fun n ↦ u (φ₁ n)) (Jk := fun n ↦ Jk (φ₁ n))
      (fun _ ↦ hL4 _) (hL.comp hφ₁.tendsto_atTop) (fun _ ↦ hu _) (fun _ ↦ hfl _)
      (fun _ ↦ hJΩ _) (fun _ ↦ hJΩ' _) (fun _ ↦ hE _)
  choose y hy hyu hyp using hend
  choose y' hy' hyu' hyp' using hend'
  -- Last the chain along the neck, along a further subsequence `φ₃`.
  obtain ⟨φ₃, hφ₃, m, σn, hσn, htop, hbot, hσL, hheavy, hlight, γ, Zl, wl, hγ, hlev, hmatch⟩ :=
    hN (L := fun n ↦ L (φ₁ (σ n))) (u := fun n ↦ u (φ₁ (σ n))) (J := fun n ↦ Jk (φ₁ (σ n)))
      (E₀ := E₀) (fun k ↦ by linarith [hL4 (φ₁ (σ k))])
      ((hL.comp hφ₁.tendsto_atTop).comp hσ.tendsto_atTop) (fun _ ↦ hu _) (fun _ ↦ hfl _)
      (fun _ ↦ hJneck _) E₀.coe_nonneg (fun _ ↦ (hE _).trans_eq ENNReal.ofReal_coe_nnreal.symm)
  have hψ : StrictMono (σ ∘ φ₃) := hσ.comp hφ₃
  -- The limits on the two pieces persist along the final subsequence `φ₁ ∘ σ ∘ φ₃`.
  have hlv := (⟨hv, hloc, hpt, hvfl, hvint⟩ : ω.IsFloerLimitOn _ _ J e _ _ v).comp_strictMono hφ₃
  have hlv' := (⟨hv', hloc', hpt', hv'fl, hv'int⟩ :
    ω.IsFloerLimitOn _ _ J' e _ _ v').comp_strictMono hφ₃
  refine ⟨φ₁ ∘ σ ∘ φ₃, hφ₁.comp hψ, Z, Z', v, v', y, y', hZ, hcard, hZ', hcard',
    fun z hz ε hε ↦ hφ₃.tendsto_atTop.eventually (hconc z hz ε hε),
    fun z hz ε hε ↦ hφ₃.tendsto_atTop.eventually (hconc' z hz ε hε), hlv, hlv', hvE,
    fun r ↦ ⟨hy r, hyu r, hyp r⟩, fun r ↦ ⟨hy' r, hyu' r, hyp' r⟩, fun r ↦ ?_, fun p ↦ ?_,
    m, σn, γ, ⟨hσn, htop, hheavy, Zl, wl, hlev⟩, hbot, hσL, hlight, hγ, ?_⟩
  · -- A free end `r`: the chain starts at the end orbit of `v`, read in the positive end chart.
    obtain ⟨m, σr, hσr, htopr, hbr, hheavyr, ⟨D, hlightr⟩, γr, Zr, wr, hlast, hγr, hlevr,
      hmatchr⟩ := hchb r hψ
    obtain ⟨-, -, hg, -, -⟩ := exists_mem_periodicSolutions_and_tendsto_positiveEndChart_of_endChart
      (ω := ω) (H := Hb) he.continuous r hlv.tendsto (hy r) (hyu r) (hyp r)
    refine ⟨m, σr, γr, ⟨hσr, htopr, hheavyr, Zr, wr, hlevr⟩, fun i n ↦ ?_,
      ⟨D, fun n s hs hs' ↦ hlightr n s ?_ hs'⟩,
      hmatchr strictMono_id (g := fun z ↦ v (positiveEndChart r z)) hg
        (mem_periodicSolutions_positiveEndHamiltonian_iff.2
          (by simpa only [endSign_mul_endSign_mul] using hy r))
        (by simpa only [positiveEndChart_mk, mul_zero, comp_def] using
          (he.continuous.tendsto _).comp (hyp r 0)), hlast, hγr⟩
    · simpa only [max_self, show (2 : ℝ) + 1 = 3 by norm_num] using hbr i n
    · simpa only [max_self, show (2 : ℝ) + 1 = 3 by norm_num] using hs
  · -- An input `p`: the chain starts at the end orbit `y' p` of `v'`.
    obtain ⟨m, σp, hσp, htopp, hbp, hheavyp, ⟨D, hlightp⟩, γp, Zp, wp, hlast, hγp, hlevp,
      hmatchp⟩ := hcha p hψ
    obtain ⟨-, -, hg, -, -⟩ := exists_mem_periodicSolutions_and_tendsto_positiveEndChart_of_endChart
      (ω := ω) (H := Ha) he.continuous p hlv'.tendsto (hy' p) (hyu' p) (hyp' p)
    refine ⟨m, σp, γp, ⟨hσp, htopp, hheavyp, Zp, wp, hlevp⟩, fun i n ↦ ?_,
      ⟨D, fun n s hs hs' ↦ hlightp n s ?_ hs'⟩,
      hmatchp strictMono_id (g := fun z ↦ v' (positiveEndChart p z)) hg (hy' p)
        (by simpa only [positiveEndChart_mk, endSign_eq_one p.property, one_mul, mul_zero,
          comp_def] using (he.continuous.tendsto _).comp (hyp' p 0)), hlast, hγp⟩
    · simpa only [max_self, show (2 : ℝ) + 1 = 3 by norm_num] using hbp i n
    · simpa only [max_self, show (2 : ℝ) + 1 = 3 by norm_num] using hs
  · -- The neck: its chain runs from the end orbit `y q` of `v` to the end orbit `y' ∞` of `v'`.
    obtain ⟨-, -, hg, -, -⟩ := exists_mem_periodicSolutions_and_tendsto_positiveEndChart_of_endChart
      (ω := ω) (H := Hb) he.continuous q hlv.tendsto (hy q) (hyu q) (hyp q)
    exact hmatch strictMono_id hg (eventually_tendsto_endChart_inf_atBot he.continuous
      hlv'.tendsto) (hy q) (hab ▸ hy' inf)
      (by simpa only [positiveEndChart_mk, endSign_eq_one hq, one_mul, mul_zero, comp_def] using
        (he.continuous.tendsto _).comp (hyp q 0))
      (by simpa only [endSign_inf, neg_one_mul, neg_neg, comp_def] using
        (he.continuous.tendsto _).comp ((hyp' inf 0).comp tendsto_neg_atBot_atTop))

end TauCeti.SmoothTwoForm.IsNondegenerate
