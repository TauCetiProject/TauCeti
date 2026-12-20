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
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Plumbed four-punctured spheres converge to a broken configuration at the long-neck end

Plumb the output end at `∞` of a pair of pants `S'`, with Hamiltonians `Ha`, into the input end
`q ≠ ∞` of a pair of pants `S`, with Hamiltonians `Hb q = Ha ∞`, along a neck of length `L`. The
result is the four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ_L(1)}`, for the plumbing map
`ψ_L = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`, with the plumbed perturbation
`TauCeti.Floer.plumbedPerturbation`. As `L → ∞` these domains break into the two pairs of pants:
this is the broken-product end of the one-parameter family of four-punctured spheres behind the
associativity of the pair-of-pants product.

This file assembles the broken configuration at that end in a closed manifold `M`
(`exists_pos_forall_exists_strictMono_levels_and_tendsto_plumbedPerturbation_longNeck`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), the plumbed counterpart of the broken limits
of the capping and comparison families at their long-neck ends. Let `uₖ` be smooth solutions on
`Σ_{Lₖ}`, `Lₖ → ∞`, of Floer energy at most `E₀`. Along one subsequence:

* **The two pieces.** The solutions converge off a finite set `Z ⊆ S` of bubbling points to a `C¹`
  Floer pair of pants `v` of the data of `S`, and, read through the plumbing maps, off a finite set
  `Z' ⊆ S` to a `C¹` Floer pair of pants `v'` of the data of `S'`, and the loops of `v` and `v'`
  along each of their ends converge to one-periodic orbits `y r` of `Hb r` and `y' r` of `Ha r`
  (`exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_plumbedPerturbation_pieces`).
* **The neck.** The neck between the pieces breaks into a chain of Floer cylinders of `Hb q`
  (`exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck`), which runs from the
  orbit `y q` of `v` at the end `q` to the orbit `y' ∞` of `v'` at its output end; without levels,
  `y q = y' ∞`.

The chain along the neck is matched to the limits on the pieces through its matching clause: the
solutions converge to the limits pointwise off finite sets, which the neck leaves far out, at the
points `φ'_q(s, 0)` of the receiving pair of pants for `s → ∞` and at the points `ψ_{Lₖ}(φ_∞(s, 0))`
of the inserted one for `s → -∞`.

The chains of levels along the four free ends, the ends `r ≠ q` of `S` and the inputs `p ≠ ∞` of
`S'` read through `ψ_{Lₖ}`, are not part of this statement. They are those of
`exists_pos_forall_exists_strictMono_forall_levels_plumbedPerturbation`, which needs more
hypotheses: the solutions converge along every free end to given orbits, `Jₖ` is the end
structure along every free end, and the orbits of the reversed output Hamiltonian
`H'_∞ = positiveEndHamiltonian Hb ∞` are nondegenerate. Under these,
`exists_pos_forall_exists_strictMono_forall_levels_and_tendsto_plumbedPerturbation_longNeck`
puts all of them on one subsequence: the two pieces (`TauCeti.SmoothTwoForm.IsFloerLimitOn`),
the chains along the four free ends and along the neck (`TauCeti.SmoothTwoForm.IsLevelChain`),
and the matching of every chain with the end orbits of the pieces. The chain along a free end `r`
runs from the end orbit of `v` at `r`, read in the positive end chart, to the orbit of the
solutions there, and the chain along an input `p` runs from `y' p` to the orbit of the solutions
there. Its proof extracts the free-end chains first, since they persist along every further
subsequence, then the two pieces and last the neck chain, following the long-neck limits of the
comparison and capping families
(`exists_pos_forall_exists_strictMono_levels_and_tendsto_cappedComparison_longNeck`,
`exists_pos_forall_exists_strictMono_levels_and_tendsto_capping_longNeck`).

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
open scoped Manifold ENNReal NNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Ha Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- **The limits on the two pieces fix the ends of the chain along the neck.** Let maps `uₙ`
converge pointwise to `v` on `S` off a finite set `Z`, with the loops of `v` along the input end
`q` converging to `y`, and let their readings `uₙ ∘ ψ_{Lₙ}` through the plumbing maps converge
pointwise to `v'` on `S` off a finite set `Z'`, with the loops of `v'` along the output end `∞`
converging to `y'`, as in
`exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_plumbedPerturbation_pieces`. Then
every conclusion `P` that holds for all maps `g` on the receiving pair of pants and `g'` on the
inserted one which are limits of the `uₙ` far out along the neck, at the points `φ'_q(s, 0)` and
`ψ_{Lₙ}(φ_∞(s, 0))`, with end orbits `y` and `y'`, holds. This is the form of the matching clause of
`exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck`, in which the output end of
the inserted pair of pants is read in `φ_∞(s, t)` with `s → -∞`. -/
private theorem of_tendsto_plumbed_pieces (he : Continuous e) (hq : q ≠ inf) {L : ℕ → ℝ}
    {u : ℕ → ℝ × ℝ → M} {v v' : ℝ × ℝ → M} {Z Z' : Finset (ℝ × ℝ)} {y y' : ℝ → M}
    (hpt : ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hy : y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1)
    (hyu : TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop)
    (hyp : ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)))
    (hpt' : ∀ z ∈ thricePuncturedSphereReal \ ↑Z',
      Tendsto (fun n ↦ u n (realChart (q.plumbingMap (L n)) z)) atTop (𝓝 (v' z)))
    (hy'p : ∀ t, Tendsto (fun s ↦ v' (endChart inf (inf.endSign * s, t))) atTop (𝓝 (y' t)))
    {P : Prop}
    (hP : ∀ ⦃g g' : ℝ × ℝ → M⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (positiveEndChart q (s, 0)))) atTop
        (𝓝 (e (g (positiveEndChart q (s, 0)))))) →
      (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u n (realChart (q.plumbingMap (L n))
        (endChart inf (s, 0))))) atTop (𝓝 (e (g' (endChart inf (s, 0)))))) →
      Tendsto (fun s ↦ e (g (positiveEndChart q (s, 0)))) atTop (𝓝 (e (y 0))) →
      Tendsto (fun s ↦ e (g' (endChart inf (s, 0)))) atBot (𝓝 (e (y' 0))) → P) : P := by
  -- Far out along the end `q`, the points `φ'_q(s, 0)` lie in `S \ Z`.
  obtain ⟨-, -, hg, -, -⟩ := exists_mem_periodicSolutions_and_tendsto_positiveEndChart_of_endChart
    (ω := ω) (H := Hb) he q hpt hy hyu hyp
  -- Far out along the output end, the points `φ_∞(s, 0)` lie in `S \ Z'`.
  obtain ⟨a, -, U, -, hUZ, -, hU⟩ := exists_isOpen_subset_sdiff_forall_lt inf Z' 0
  refine hP (g' := v') hg ((eventually_lt_atBot (-a)).mono fun s hs ↦ ?_) ?_ ?_
  · have hmem := hUZ (hU (-s, 0) (by simp only; linarith))
    rw [positiveEndChart_inf, neg_neg, neg_zero] at hmem
    exact (he.tendsto _).comp (hpt' _ hmem)
  · simpa only [positiveEndChart_mk, endSign_eq_one hq, one_mul, mul_zero, comp_def] using
      (he.tendsto _).comp (hyp 0)
  · simpa [comp_def] using (he.tendsto _).comp ((hy'p 0).comp tendsto_neg_atBot_atTop)

/-- **Solutions on plumbed four-punctured spheres converge to a broken configuration at the
long-neck end.** Let `ω` be a nondegenerate two-form on a closed manifold `M`. Plumb the output end
of a pair of pants with Hamiltonians `Ha` into the input end `q ≠ ∞` of a pair of pants with
Hamiltonians `Hb`, with `Hb q = Ha ∞`. Let all `Ha r` and `Hb r` be `C⁴`, of period one and with
every one-periodic orbit nondegenerate. Let `J`, `J'` be structures over the two pieces and `Jq`,
`Jq'` end structures as in
`exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_plumbedPerturbation_pieces`, with
`Jq q` moreover `C³` on `ℝ × M`, and let `e : M → F` be a `C¹` injective map with injective
differential into a finite-dimensional normed space, such as a Whitney embedding. Then there are a
threshold `δ > 0` of the pieces and constants `δ'`, `ℓ`, `κ > 0` of the neck with the following
property.

Let `uₖ` be smooth solutions on the plumbed spheres `Σ_{Lₖ}` of the Floer equation of the plumbed
perturbation for structures `Jₖ`, with `4 < Lₖ → ∞` and Floer energy at most `E₀`. Let `Jₖ` be `J`
on the truncation `S_{(Lₖ - 2)/2}`, `J'` on its image under `ψ_{Lₖ}`, and the end structure `J_q(t)`
on the neck `φ'_q(s, t)`, `2 ≤ s ≤ Lₖ - 2`. Then along a subsequence `φ`:

* the solutions converge off a finite set `Z ⊆ S` with `#Z * δ ≤ E₀`, at whose points energy
  at least `δ` concentrates, to a `C¹` solution `v` of the pair-of-pants data of `Hb` and `J`, and,
  read through the plumbing maps, off a finite set `Z' ⊆ S` with `#Z' * δ ≤ E₀` to a `C¹` solution
  `v'` of the pair-of-pants data of `Ha` and `J'`, locally uniformly after applying `e` and
  pointwise in `M`, the energies of `v` and `v'` adding up to at most `E₀`;
* the loops of `v` along each end `r` converge to a one-periodic orbit `y r` of `Hb r`, and those
  of `v'` to a one-periodic orbit `y' r` of `Ha r`, pointwise in `M` and uniformly after applying
  `e`;
* along the neck, the readings `u_(φ n) ∘ φ'_q` converge to a chain of levels with the properties
  of `exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck`, which runs from
  `y q` to `y' ∞`: its orbits `γ 0, …, γ m` satisfy `γ 0 = y q` and `γ m = y' ∞` when `m > 0`,
  and `y q = y' ∞` when there is no level.

The chains of levels along the free ends are not part of this statement; with them, under the
further hypotheses they need, the limit configuration is
`exists_pos_forall_exists_strictMono_forall_levels_and_tendsto_plumbedPerturbation_longNeck`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_tendsto_plumbedPerturbation_longNeck
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    (hnda : ∀ r, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Ha r t)) 0 1) (y 0))
    (hndb : ∀ r, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 0 1) (y 0))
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
    (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq r p.1).toEndomorphism p.2)))
    (hJqs' : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq' r p.1).toEndomorphism p.2)))
    (hJqs₃ : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq q p.1).toEndomorphism p.2)))
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (hJend' : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J' (positiveEndChart r ζ) = (Jq' r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' z x v)) :
    ∃ δ > (0 : ℝ), ∃ δ' > (0 : ℝ), ∃ ℓ > (0 : ℝ), ∃ κ > (0 : ℝ),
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
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ E₀) →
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
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J y (v y)) (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (thricePuncturedSphereReal \ ↑Z') ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))) (e ∘ v') atTop
          (thricePuncturedSphereReal \ ↑Z') ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z',
          Tendsto (fun n ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) y)) atTop (𝓝 (v' y))) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z', IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J' y (v' y)) (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            v' y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I) v')
          (thricePuncturedSphereReal \ ↑Z') ∧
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
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧
        (∀ i, Tendsto (fun n ↦ L (φ n) - σ i n) atTop atTop) ∧
        (∀ i n, 3 < σ i n ∧ σ i n + ℓ < L (φ n) - 3) ∧
        (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
            (u (φ n) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, 3 + D ≤ s → s + D ≤ L (φ n) - 3 → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2)
              (u (φ n) ∘ positiveEndChart q) z) < ENNReal.ofReal δ') ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Zl : Fin m → Finset (ℝ × ℝ)) (wl : Fin m → ℝ × ℝ → M),
          (0 < m → ∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1) ∧
          (∀ i, (Zl i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zl i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (wl i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i} ∧
            (∀ s t, wl i (s, t + 1) = wl i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n z ↦ e (u (φ n) (positiveEndChart q (z + (σ i n, 0))))) (e ∘ wl i) atTop
              {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zl i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                ((Jq q y.2).almostComplexStructureAt (wl i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (wl i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (wl i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Hb q w.2) (wl i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ wl i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (wl i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ wl i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          (0 < m → γ 0 = y q ∧ γ (Fin.last m) = y' inf) ∧ (m = 0 → y q = y' inf) := by
  -- The thresholds of the two pieces and of the neck.
  obtain ⟨δ, hδ, hP⟩ :=
    hω.exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_plumbedPerturbation_pieces hq
      hHa hHb hHas hHbs hab hnda hndb hJ hJ' hJt hJ't hJq hJq' hJqp hJqp' hJqs hJqs' hJend hJend'
      he he_inj hde hJc hJ'c
  -- Along the neck the structures are `J_q(t)`, which are `C³` read in the charts of `M`.
  obtain ⟨δ', hδ', ℓ, hℓ, κ, hκ, hN⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck hq hab (hHbs q) (hHb q)
      (contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
        fun _ _ _ ↦ hJqs₃.contMDiffAt)
      (fun t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt (hJqp q t)) he he_inj
      hde (fun t x ↦ hω.tames_iff.1 (hJq q t) x) (hndb q)
  refine ⟨δ, hδ, δ', hδ', ℓ, hℓ, κ, hκ, fun L u Jk E₀ hL4 hL hu hfl hJk hJk' hJneck hE ↦ ?_⟩
  -- First the limits on the two pieces, along a subsequence `ψ`.
  obtain ⟨ψ, Z, Z', v, v', hψ, hZ, hcard, hZ', hcard', hconc, hconc', -, -, hv, hloc, hpt, -, hvfl,
    hv', hloc', hpt', -, hv'fl, hvint, hv'int, hvE, hend, hend'⟩ :=
    hP hL4 hL hu hfl hJk hJk' hE
  choose y hy hyu hyp using hend
  choose y' hy' hy'u hy'p using hend'
  -- Then the chain of levels along the neck, along a further subsequence `φ₀`.
  obtain ⟨φ₀, hφ₀, m, σ, hσ, htop, hbot, hσL, hheavy, hlight, γ, Zl, wl, hγ, hlev, hmatch⟩ :=
    hN (L := fun n ↦ L (ψ n)) (u := fun n ↦ u (ψ n)) (J := fun n ↦ Jk (ψ n)) (E₀ := E₀)
      (fun k ↦ by linarith [hL4 (ψ k)]) (hL.comp hψ.tendsto_atTop) (fun _ ↦ hu _) (fun _ ↦ hfl _)
      (fun _ ↦ hJneck _) E₀.coe_nonneg (fun _ ↦ (hE _).trans_eq ENNReal.ofReal_coe_nnreal.symm)
  refine ⟨ψ ∘ φ₀, hψ.comp hφ₀, Z, Z', v, v', y, y', hZ, hcard, hZ', hcard',
    fun z hz ε hε ↦ hφ₀.tendsto_atTop.eventually (hconc z hz ε hε),
    fun z hz ε hε ↦ hφ₀.tendsto_atTop.eventually (hconc' z hz ε hε), hv,
    hloc.comp_tendsto hφ₀.tendsto_atTop, fun z hz ↦ (hpt z hz).comp hφ₀.tendsto_atTop, hvfl, hv',
    hloc'.comp_tendsto hφ₀.tendsto_atTop, fun z hz ↦ (hpt' z hz).comp hφ₀.tendsto_atTop, hv'fl,
    hvint, hv'int, hvE, fun r ↦ ⟨hy r, hyu r, hyp r⟩, fun r ↦ ⟨hy' r, hy'u r, hy'p r⟩, m, σ, hσ,
    htop, hbot, hσL, hheavy, hlight, γ, Zl, wl, hγ, hlev, ?_⟩
  -- The end orbit `y q` of the receiving pair of pants and the end orbit `y' ∞` of the inserted
  -- one are limits of the solutions along the neck, so the chain runs from `y q` to `y' ∞`.
  exact of_tendsto_plumbed_pieces he.continuous hq (fun z hz ↦ (hpt z hz).comp hφ₀.tendsto_atTop)
    (hy q) (hyu q) (hyp q) (fun z hz ↦ (hpt' z hz).comp hφ₀.tendsto_atTop) (hy'p inf)
    fun g g' hg hg' hgx hg'x ↦ hmatch strictMono_id hg hg' (hy q) (hab ▸ hy' inf) hgx hg'x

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
theorem exists_pos_forall_exists_strictMono_forall_levels_and_tendsto_plumbedPerturbation_longNeck :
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
      he he_inj hde (fun r ↦ isNondegenerateFixedPt_positiveEndHamiltonian
        (fun r _ ↦ hndb r) hndinf r) fun p ↦ hnda p
  refine ⟨δ, hδ, δn, hδn, ℓn, hℓn, κn, hκn, δb, ℓb, κb, hb, δa, ℓa, κa, ha,
    fun L u Jk E₀ hL4 hL hu hfl hJΩ hJΩ' hJneck hJfree hJin hE x x' hx hx' hux hux' ↦ ?_⟩
  -- Each chain theorem says that its first orbit is the end orbit of every limit of the solutions
  -- along that end, along every further subsequence. The limits `v` and `v'` are such limits,
  -- since they are pointwise limits off finite sets, which the points far out along the ends
  -- avoid. So the chains along the free ends, which persist along every further subsequence, are
  -- extracted first; the limits on the two pieces come next, and the chain along the neck last.
  -- First the chains along the four free ends.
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
  have hlv := (⟨hv, hloc, hpt, hvfl, hvint⟩ :
    ω.IsFloerLimitOn _ _ J e _ _ v).comp_tendsto hφ₃.tendsto_atTop
  have hlv' := (⟨hv', hloc', hpt', hv'fl, hv'int⟩ :
    ω.IsFloerLimitOn _ _ J' e _ _ v').comp_tendsto hφ₃.tendsto_atTop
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
    -- Far out along the output end of `v'`, the solutions converge to `v'` at `φ_∞(s, 0)`.
    have hinf := tendsto_neg_atBot_atTop.eventually
      (eventually_tendsto_positiveEndChart hlv'.tendsto inf)
    refine hmatch strictMono_id hg (hinf.mono fun s hs ↦ ?_) (hy q) (hab ▸ hy' inf)
      (by simpa only [positiveEndChart_mk, endSign_eq_one hq, one_mul, mul_zero, comp_def] using
        (he.continuous.tendsto _).comp (hyp q 0))
      (by simpa only [endSign_inf, neg_one_mul, neg_neg, comp_def] using
        (he.continuous.tendsto _).comp ((hyp' inf 0).comp tendsto_neg_atBot_atTop))
    have hs0 := hs 0
    rw [positiveEndChart_inf, neg_neg, neg_zero] at hs0
    exact (he.continuous.tendsto _).comp hs0

end TauCeti.SmoothTwoForm.IsNondegenerate
