/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LimitOrbit
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree.Attachment
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity.Cylinder
import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity.Discrete
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Tree
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.TotalEnergy
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Congr

/-!
# Floer pairs of pants converge to a broken configuration

Let `uₖ` be Floer solutions of bounded energy on the pair of pants `S = ℂ ∖ {0, 1}` in a closed
manifold `M`, whose perturbations and almost complex structures are the cylindrical data
`H_q(t) dt` and `J_q(t)` far out on each end `q`, and which all converge along each end `q` to the
same orbit `x_q`. This file assembles the multi-level breaking limit of such solutions: along one
subsequence they converge, off finitely many bubbling points of `S`, to a Floer solution `v` on
`S`, and along each of the three ends to a chain of Floer cylinders of the end data, which starts
at the orbit of `v` at that end and ends at `x_q`. Sphere bubbles are allowed, both at the bubbling
points of `S` and at those of the levels. The convergence fails at the bubbling points, but the
limits are solutions there too: `v` solves the Floer equation on all of `S`, and every level solves
it on the whole plane `ℝ × ℝ`.

Ends are read in their positive end charts `φ'_q` (`TauCeti.Floer.positiveEndChart`), in which
`s → ∞` along every end, so that the ends `uₖ ∘ φ'_q` are Floer half-cylinders of the end
Hamiltonian `H'_q` (`TauCeti.Floer.positiveEndHamiltonian`), the Hamiltonian `H_q` on the input ends
and the reversed Hamiltonian `-H_∞(-t)` on the output end.

* **The three ends at once**
  (`exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`). For any cylindrical data, one subsequence carries a
  chain of levels along every end, with the properties of the chain along a single end
  (`exists_pos_forall_exists_strictMono_levels_positiveEndChart`), and so does every further
  subsequence of it. Every end is cut out of its own subsequence, and the properties of a chain
  pass to further subsequences, so one extraction serves the three ends
  (`TauCeti.extraction_forall_of_finite`). A level is found as a limit off the translates of its
  bubbling points, and extends across them by the removal of singularities, since its energy over
  one period is finite (`exists_eqOn_and_contMDiff_of_finite_energy_cylindrical`).
* **The broken limit**
  (`exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical`, in the
  same namespace). For families of data over a compact window of parameters which are cylindrical
  on the ends with data independent of the parameter, as in
  `exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_subseq_off_finset_of_cylindrical`, the
  same subsequence also converges on `S` off a finite set `Z` of bubbling points to a solution `v`
  of the limit datum on all of `S`, with masses `m z ≥ δ` lost at the bubbling points and
  `∫_S ρ(v) + ∑ m z ≤ E`, and at each end `q` the loops of `v` converge to the orbit
  `γ_q 0` at which the chain of levels along `q` starts. The chain theorem says that its first orbit
  is the end orbit of every limit of the solutions on `S` along the end; the limit `v` is such a
  limit, since the solutions converge to `v` pointwise on `S \ Z` and the end leaves the finite set
  `Z`. The limit is first found on `S \ Z`, and extends to `S` by the removal of singularities
  (`exists_eventuallyEq_and_contMDiffOn_of_finite_energy_of_finite`), which changes neither its
  energy nor its end orbits.
* **Bubble trees on the levels**
  (`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_positiveEndChart`, in the
  same namespace). When the end structures `J_q(t)` are smooth almost complex structures, the
  chains of levels along the three ends carry at every bubbling point `z` of every level a mass
  `μ z` and a bubble tree of that mass for the structure frozen at `z`, along one subsequence and
  every further subsequence of it. The ends read in `φ'_q` are Floer half-cylinders, so this is
  `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioi` at each end, with one
  extraction serving the three ends.
* **Bubble trees at every bubbling point of the broken limit**
  (`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_cylindrical_parametric`, in the
  same namespace). For families of data as in the broken limit, tamed by `ω` on the open set `W`
  of pairs `(p, z)` and uniformly tame with bounded Hamiltonian vector fields over its compact
  products, whose frozen structures `J_p(z, ·)` are smooth almost complex structures, one
  subsequence carries the limit `v` on `S`, the masses `m z ≥ δ` lost at the bubbling points,
  with `∫_S ρ(v) + ∑ m z ≤ E`, a bubble tree of mass `m z` at every `z ∈ Z` for the
  structure `J_{p₀}(z, ·)` frozen at the limit parameter and at `z`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`), and the chains of levels along the three ends, starting
  at the end orbits of `v`, with a mass and a bubble tree at every bubbling point of every level.
  The chains of levels with their trees are extracted first; the broken limit of a further
  subsequence gives `v`, its masses and its end orbits, at which those chains start; the trees at
  the bubbling points of `S` come last. The trees are found by rescaling at the bubbling points,
  which reads the data on a neighbourhood of `(p₀, z)` containing parameters outside the window;
  the data are therefore assumed tame on `W`, and the tube lemma gives a product neighbourhood of
  `{p₀} × Z` inside it
  (`exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_singleton_prod_subset`).
  The principal component `v`, the chains of levels along the ends, and the bubble trees at all
  bubbling points of `S` and of the levels are thus read off one subsequence, and the chain of
  levels along every end `q` runs from the end orbit of `v` to the asymptotic orbit `x_q`. The
  energy `E` bounds the total energy of the configuration, that of `v`, of all the levels along the
  three ends and of all the bubbles together, since the pieces are seen in disjoint parts of `S`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.eventually_lt_setIntegral_floerEnergyDensity_of_levels`).
* **Attached bubble trees on the pair of pants**
  (`exists_pos_forall_exists_strictMono_levels_and_isAttachedBubbleTree_of_cylindrical`, in the
  same namespace). For fixed data, `C^r` in the charts of `M` for some `r ≥ 3`, as for the
  moduli spaces that define the pair-of-pants product, the limit `v` is a `C^r` solution on
  all of `S`, across the bubbling points, and the bubble tree at every `z ∈ Z` is attached at `v z`
  (`TauCeti.SmoothTwoForm.IsAttachedBubbleTree`): its spheres are connected to each other and to
  `v z`, and their areas add up to the mass `m z`. The principal component and its bubble trees thus
  form a nodal configuration, and `E` bounds its energy together with that of the levels and their
  bubbles. The broken limit of the constant family with its chains of levels gives `v` as a `C³`
  solution; its `C^r` regularity and the attached trees come from
  `exists_contMDiffOn_and_exists_strictMono_isAttachedBubbleTree`, in the same namespace.

The constants of the levels, the energy `δ_q` that every level carries and the length `ℓ_q` of the
windows that detect it, depend only on the end data of `q`. Nondegeneracy enters in two forms: the
orbits of `H_q` for the end orbits of the limit on `S`
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset`), and the
orbits of `H'_q` for the levels. They differ only on the output end, where the orbits of `H'_∞` are
those of `H_∞` run backwards. The bound on the total energy is an inequality: that no energy is
lost on the necks between the pair of pants and its levels is not treated here, nor is the
attachment of the bubble trees on the levels and of those of families of data.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking and bubbling.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 and the proof of Theorem 5.3.1, on the bubble
  tree at a point where energy concentrates.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of pairs of pants up to breaking at
  the ends.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Floer solutions on the pair of pants converge to a chain of levels along each end, along one
subsequence.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let every `H_q` be
`C⁴` and of period one, with every one-periodic orbit of the end Hamiltonian `H'_q` of the positive
end chart `φ'_q` nondegenerate, and let `J_q(t)` be structures on the tangent spaces of `M`, of
period one, tamed by `ω` and `C³` in the charts of `M`. Let `e : M → F` be an injective `C¹` map
with injective differential into a finite-dimensional normed space. Then there are `δ_q > 0`,
`ℓ_q > 0` and `κ_q > 0`, for the three ends `q`, with the following property.

Let `uₖ` be smooth solutions on `S` of the Floer equation of perturbations `Kₖ` for structures
`Jₖ`, which beyond the height `T₀` of every end `q` are `H_q(t) dt` in the end chart `φ_q` (that is,
`H'_q(t) dt` in `φ'_q`) and `J_q(t)` in `φ'_q`, with energy over `S` at most `E₀ ≥ 0`, and let every
`e(uₖ(φ'_q(s, 0)))` converge to `e(x_q(0))` as `s → ∞`, for one-periodic orbits `x_q` of `H'_q`.
Then there is a subsequence `φ` such that along `φ ∘ ψ`, for every further subsequence `ψ` and at
every end `q`, the conclusion of `exists_pos_forall_exists_strictMono_levels_positiveEndChart` holds
with the constants of `q`, with every level moreover extended across its bubbling points to a
solution on the whole plane: there are heights `σ i n`, `i < m`, above `max T₀ 2 + 1`, escaping
along the end and drifting apart, at which the energy of the ends concentrates, and levels `v i`,
`C³` Floer cylinders of `H'_q(t) dt` and `J_q(t)` on the whole plane, to which the ends translated
by the heights converge off finitely many bubbling points. The levels run between orbits
`γ 0, …, γ m = x_q` of `H'_q`, and the chain starts at the end orbit of every limit of the solutions
along the end: along every further subsequence `χ`, if `e(u(φ'_q(s, 0)))` converges to
`e(g(φ'_q(s, 0)))` for all large `s`, and the loops of `g` at `t = 0` converge to `e(y(0))` along
the end for a one-periodic orbit `y` of `H'_q`, then `γ 0 = y`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ q α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jq q))
      (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ q t x, (hω.symplecticFormAt x).Tames (Jq q t x)) (hJqp : ∀ q, Periodic (Jq q) 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ ℓ κ : Puncture → ℝ, (∀ q, 0 < δ q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃T₀ : ℝ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ k q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
        K k w x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k q s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq q t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x : Puncture → ℝ → M⦄,
      (∀ q, x q ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) →
      (∀ k q, Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x q 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ q ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal (δ q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ (ψ n)) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ (ψ n)) ∘ positiveEndChart q) z) <
            ENNReal.ofReal (δ q)) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x q ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ q ≤ E₀ ∧
            ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (v i) ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y,
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (positiveEndChart q (s, 0))))
              atTop (𝓝 (e (g (positiveEndChart q (s, 0)))))) →
            ∀ ⦃y : ℝ → M⦄, y ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
            Tendsto (fun s ↦ e (g (positiveEndChart q (s, 0)))) atTop (𝓝 (e (y 0))) →
            γ 0 = y := by
  choose δ hδ ℓ hℓ κ hκ hlev using fun q ↦
    hω.exists_pos_forall_exists_strictMono_levels_positiveEndChart (q := q) (Jq := Jq q) (hH q)
      (hHs q) (hJq q) (hJqt q) (hJqp q) he he_inj hde (hnd q)
  refine ⟨δ, ℓ, κ, fun q ↦ ⟨hδ q, hℓ q, hκ q⟩,
    fun T₀ K J u E₀ hKH hJe hu hfl hE0 hE x hx hux ↦ ?_⟩
  -- One extraction serves the three ends, since each end has its own further extraction and the
  -- properties of the chain along an end hold along every further subsequence.
  refine TauCeti.extraction_forall_of_finite (fun q ψ _ ↦ ?_)
    fun q ψ ψ' hψ' h χ hχ ↦ h (hψ'.comp hχ)
  -- Along the end `q`, the subsequence `u ∘ ψ` has a chain of levels along a further subsequence.
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, hγm, hγ, hlevi, hbase⟩ :=
    hlev q (K := fun k ↦ K (ψ k)) (J := fun k ↦ J (ψ k)) (u := fun k ↦ u (ψ k))
      (fun k ↦ hKH (ψ k) q) (fun k ↦ hJe (ψ k) q) (fun k ↦ hu (ψ k)) (fun k ↦ hfl (ψ k)) hE0
      (fun k ↦ hE (ψ k)) (hx q) fun k ↦ hux (ψ k) q
  -- Every level extends across its bubbling points to a Floer cylinder on the whole plane.
  have := T2Space.of_injective_continuous he_inj he.continuous
  choose w hwv hwC hwper hwfl hwint hwE _ hwbot hwtop using fun i ↦ by
    obtain ⟨-, -, hvC, hvper, -, hvfl, hvint, -⟩ := hlevi i
    exact hω.exists_eqOn_and_contMDiff_of_finite_energy_cylindrical (n := 3) le_rfl
      (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (periodic_positiveEndHamiltonian (hH q))
      (hJq q) (hJqt q) hvC hvper hvfl hvint
  -- Its properties hold along every further subsequence `χ`, at the heights `σ i (χ n)`.
  refine ⟨φ, hφ, fun χ hχ ↦ ⟨m, fun i n ↦ σ i (χ n),
    fun i j hij ↦ (hσ i j hij).comp hχ.tendsto_atTop, fun i ↦ (htop i).comp hχ.tendsto_atTop,
    fun i n ↦ hb i (χ n), fun i n ↦ hheavy i (χ n),
    hlight.imp fun D hD n s ↦ hD (χ n) s, γ, Z, w, hγm, hγ, fun i ↦ ?_,
    fun χ' hχ' g hg y hy hgy ↦ hbase (hχ.comp hχ') hg hy hgy⟩⟩
  obtain ⟨hZ, hcard, -, -, hconv, -, -, hlE, hbot, hbot', htop, htop'⟩ := hlevi i
  obtain ⟨hbotw, hbotw'⟩ := hbot.comp_and_tendsto_congr hbot' (hwbot i)
  exact ⟨hZ, hcard, hwC i, hwper i, (hconv.comp_tendsto hχ.tendsto_atTop).congr_right
    fun y hy ↦ congrArg e (hwv i hy).symm, hwfl i, hwint i, (hwE i).trans_le hlE, hbotw, hbotw',
    htop.comp_and_tendsto_congr htop' (hwtop i)⟩

end TauCeti.SmoothTwoForm.IsNondegenerate

/-! ### The broken limit of families of Floer pairs of pants

The broken limit combines the chains of levels along the three ends with the convergence of the
limit on `S` along its ends
(`exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_subseq_off_finset_of_cylindrical`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). -/

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Floer pairs of pants converge to a broken configuration.** Let `ω` be a nondegenerate
two-form on a closed smooth manifold `M`, and let `K_p` and `J_p(z, x)` be perturbations on
`S = ℂ ∖ {0, 1}` and structures on the tangent spaces of `M`, over parameters `p` in a compact
window `C` of a finite-dimensional space, satisfying the hypotheses of
`exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_subseq_off_finset_of_cylindrical`: they
are `C³` in the charts of `M` jointly in `(p, z)` on an open `W ⊇ C × S`, `J_p` is tamed by `ω` on
`S`, uniformly with respect to `e` over compact parts of `S`, the Hamiltonian vector fields of `K_p`
are bounded through `e` there, and beyond the height `T₀` of every end `q` the perturbation is
`H_q(t) dt` in the end chart `φ_q` (that is, `H'_q(t) dt` in the positive end chart `φ'_q`) and the
structure is `J_q(t)` in `φ'_q`, for every `p ∈ C`. Let every `H_q` be `C⁴` and of period one, with
every one-periodic orbit of `H_q` and of the end Hamiltonian `H'_q` of `φ'_q` nondegenerate. Let
`e : M → F` be an injective `C¹` map with injective differential into a finite-dimensional normed
space. Then there are a threshold `δ > 0` and constants `δ_q > 0`, `ℓ_q > 0` and `κ_q > 0` for the
ends with the following property.

Let `uₖ` be smooth solutions on `S` of the Floer equation of `K_{pₖ}` for `J_{pₖ}`, with `pₖ ∈ C`,
with integrable energy density and energy at most `E` over `S`, and let every `e(uₖ(φ'_q(s, 0)))`
converge to `e(x_q(0))` as `s → ∞`, for one-periodic orbits `x_q` of `H'_q`. Then along a
subsequence `φ`:

* the parameters converge to some `p₀ ∈ C`, and the solutions converge, locally uniformly after
  applying `e` and pointwise in `M`, off a finite set `Z ⊆ S` with `#Z * δ ≤ E`, to a map `v`
  which is a `C³` solution of the Floer equation of `K_{p₀}` and `J_{p₀}` on all of `S`, of
  integrable energy density, every disc about a point of `Z` eventually carrying energy at least
  `δ`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_{φ n}` over
  `B_ε(z)` converge to `m z` plus the energy of `v` over the disc, and
  `∫_S ρ(v) + ∑ m z ≤ E`;
* along every end `q` there are heights `σ i n`, `i < m`, above `max T₀ 2 + 1`, escaping along the
  end and drifting apart, at which the energy of `u_(φ n) ∘ φ'_q` concentrates, with the window
  conditions of `exists_pos_forall_exists_strictMono_levels_positiveEndChart` for the constants
  `δ_q` and `ℓ_q`, and levels `w i`, `C³` Floer cylinders of `H'_q(t) dt` and `J_q(t)` on the
  whole plane, of energy at most `E`, to which the ends translated by the heights converge off
  finite sets `Z i` with `#(Z i) * κ_q ≤ E`;
* the levels run between orbits `γ 0, …, γ m = x_q` of `H'_q`, and the chain starts at the end
  orbit of the limit: the loops `t ↦ v(φ'_q(s, t))` converge to `γ 0` as `s → ∞`, pointwise in `M`
  and uniformly after applying `e`.

All of these conclusions pass to every further subsequence of `φ`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical
    (hω : ω.IsNondegenerate) {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ p ∈ C, ∀ z ∈ D,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hB : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ B, ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K p (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K p (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hnd' : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ δ' ℓ κ : Puncture → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄ ⦃x : Puncture → ℝ → M⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        thricePuncturedSphereReal) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      (∀ q, x q ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) →
      (∀ k q, Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x q 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ thricePuncturedSphereReal,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v) thricePuncturedSphereReal ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε,
            ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤ E ∧
        ∀ q, ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z) <
              ENNReal.ofReal (δ' q)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = x q ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zq i).card * κ q ≤ E ∧
              ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧
              (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y,
                IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q y.2 (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (w i)) (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (w i) y ≤ E ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ 0 t)) := by
  -- The limit on `S` and its end orbits, for the end structures read in the end charts `φ_q`.
  obtain ⟨δ, hδ, hlim⟩ :=
    hω.exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_subseq_off_finset_of_cylindrical
      hW hC hCW hJ hXs hXt hJt hJc hB hKH hH (fun q ↦ (hHs q).of_le (by norm_num))
      (Jq := fun q t ↦ Jq q (q.endSign * t))
      (fun p hp q s t x hs ↦ by rw [endChart_eq_positiveEndChart]; exact hJe p hp q s _ x hs)
      he he_inj hde hnd
  -- Without parameters there are no solutions; with a parameter `p₁`, the end structures are
  -- those of `J_{p₁}` along circles of `S`.
  rcases C.eq_empty_or_nonempty with rfl | ⟨p₁, hp₁⟩
  · exact ⟨δ, hδ, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ ⟨one_pos, one_pos, one_pos⟩,
      fun p _ _ _ hpC ↦ absurd (hpC 0) (notMem_empty _)⟩
  have hJq q := contDiffOn_and_tames_and_periodic_of_comp hω hCW hJ hJt hp₁
    ((contDiff_positiveEndChart q 3).comp (contDiff_const.prodMk contDiff_id))
    (fun t ↦ positiveEndChart_mem_thricePuncturedSphereReal (lt_max_of_lt_right one_pos))
    (positiveEndChart_add_one q _) fun t x ↦ hJe p₁ hp₁ q _ t x (le_max_left _ _)
  -- The chains of levels along the three ends.
  obtain ⟨δ', ℓ, κ, hpos, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart hH hHs
      (fun q ↦ (hJq q).1) (fun q ↦ (hJq q).2.1) (fun q ↦ (hJq q).2.2) he he_inj hde hnd'
  -- The slice of the data at a parameter of `C` is defined over all of `S`.
  have hmaps {p₀ : P} (hp₀ : p₀ ∈ C) (α : M) : MapsTo (fun w : (ℝ × ℝ) × E ↦ ((p₀, w.1), w.2))
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) (W ×ˢ (extChartAt I α).target) :=
    fun w hw ↦ ⟨hCW ⟨hp₀, hw.1⟩, hw.2⟩
  refine ⟨δ, hδ, δ', ℓ, κ, hpos, fun p u E x hpC hu hfl hint hE hx hux ↦ ?_⟩
  -- The energy densities are nonnegative, so `E ≥ 0` bounds the energy measures of `S`.
  obtain ⟨-, hE0, hEl⟩ := floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le hω
    isOpen_thricePuncturedSphereReal.measurableSet (fun k ↦ hJt _ (hpC k)) hfl hint hE
  obtain ⟨φ, hφ, hch⟩ := hlev (K := fun k ↦ K (p k)) (J := fun k ↦ J (p k))
    (fun k ↦ hKH (p k) (hpC k)) (fun k ↦ hJe (p k) (hpC k)) hu hfl hE0 hEl hx hux
  -- Along `φ`, a further subsequence `ψ` converges on `S` off the bubbling points.
  obtain ⟨ψ, hψ, p₀, hp₀, hpψ, Z, v, m, hZ, hcard, hconc, -, hv, hconv, hpt, -, hvfl, hint_v, hδm,
    hm, hmE, hend⟩ := hlim (p := fun k ↦ p (φ k)) (u := fun k ↦ u (φ k)) (fun k ↦ hpC _)
      (fun k ↦ hu _) (fun k ↦ hfl _) (fun k ↦ hint _) fun k ↦ hE _
  -- The limit extends across the bubbling points to a solution `v'` on all of `S`.
  have := T2Space.of_injective_continuous he_inj he.continuous
  obtain ⟨v', hv'v, hv', hv'fl, hint_v', hv'E, hball⟩ :=
    hω.exists_eventuallyEq_and_contMDiffOn_of_finite_energy_of_finite (ℓ := 3) le_rfl
      isOpen_thricePuncturedSphereReal
      (fun α ↦ contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) (hmaps hp₀ α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXs α) (hmaps hp₀ α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXt α) (hmaps hp₀ α))
      (hJt p₀ hp₀) hZ hv hvfl hint_v
  have hvv' : EqOn v v' (thricePuncturedSphereReal \ ↑Z) := fun y hy ↦ (hv'v y hy).eq_of_nhds.symm
  refine ⟨φ ∘ ψ, hφ.comp hψ, p₀, hp₀, hpψ, Z, v', m, hZ, hcard, hconc, hv',
    hconv.congr_right fun y hy ↦ congrArg e (hvv' hy), fun y hy ↦ hvv' hy ▸ hpt y hy, hv'fl,
    hint_v', hδm, fun z hz ↦ ?_, hv'E.symm ▸ hmE, fun q ↦ ?_⟩
  · filter_upwards [hm z hz, hball z hz] with r hr hr'
    exact hr'.1 ▸ hr
  obtain ⟨m, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw, hbase⟩ := hch q hψ
  obtain ⟨y, hy, hyu, hyp⟩ := hend q
  -- The chain starts at the end orbit of `v`, which is that of `v'` since the end leaves `Z`.
  obtain ⟨hvu, hvp⟩ := tendstoUniformly_and_tendsto_positiveEndChart_of_forall_eq he.continuous q
    hpt hy hyu hyp fun g hg x hx hgx ↦ hbase strictMono_id hg hx hgx
  exact ⟨m, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw,
    hvu.comp_and_tendsto_congr hvp
      ((eventually_positiveEndChart_mem_sdiff q Z).mono fun _ hs t ↦ (hvv' (hs t)).symm)⟩

end TauCeti.SmoothTwoForm.IsNondegenerate

/-! ### A bubble tree at every bubbling point of the broken limit

For families of data whose frozen structures are smooth almost complex structures, the broken
limit is extended by the sphere bubbles at the bubbling points of `S` and of the levels along the
ends: every bubbling point carries a bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`) that
accounts for the mass lost there, along the same subsequence as the limit on `S` and the chains of
levels along the ends. For fixed data this is the case of a constant family. -/

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Floer solutions on the pair of pants converge to a chain of levels along each end, with a
bubble tree at every bubbling point of every level, along one subsequence.** Under the hypotheses
of `exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart`, with moreover every end
structure `J_q(t)` a smooth almost complex structure, there are `δ_q > 0`, `ℓ_q > 0` and
`κ_q > 0`, for the three ends `q`, with the following property.

Let `uₖ` be smooth solutions on `S` of the Floer equation of perturbations `Kₖ` for structures
`Jₖ`, which beyond the height `T₀` of every end `q` are `H_q(t) dt` in the end chart `φ_q` and
`J_q(t)` in `φ'_q`, with energy over `S` at most `E₀ ≥ 0`, and let every `e(uₖ(φ'_q(s, 0)))`
converge to `e(x_q(0))` as `s → ∞`, for one-periodic orbits `x_q` of `H'_q`. Then there is a
subsequence `φ` such that along `φ ∘ ψ`, for every further subsequence `ψ` and at every end `q`,
the chain of levels of `exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart` holds
with the constants of `q`, and moreover every level `v i` carries masses `μ i`: writing `Z i` for
its bubbling points,

* every point `z ∈ Z i` carries a mass `μ i z ≥ κ_q`: for small `ε > 0` the energies of the
  translated ends `w ↦ u_(φ (ψ n))(φ'_q(w + (σ i n, 0)))` over `B_ε(z)` converge to `μ i z` plus
  the energy of `v i` over the disc, and `∫_{ℝ × [0, 1)} ρ(v i) + ∑ μ i z ≤ E₀`;
* every point `z = (s, t) ∈ Z i` carries a bubble tree of mass `μ i z` along the translated ends,
  for the smooth structure `J_q(t)` frozen at `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`). -/
theorem exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_positiveEndChart
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ q α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jq q))
      (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ q t x, (hω.symplecticFormAt x).Tames (Jq q t x)) (hJqp : ∀ q, Periodic (Jq q) 1)
    (hJq₀ : ∀ q t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jq q t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ ℓ κ : Puncture → ℝ, (∀ q, 0 < δ q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃T₀ : ℝ⦄ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ k q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
        K k w x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k q s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq q t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x : Puncture → ℝ → M⦄,
      (∀ q, x q ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) →
      (∀ k q, Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x q 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ q ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal (δ q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ (ψ n)) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ (ψ n)) ∘ positiveEndChart q) z) <
            ENNReal.ofReal (δ q)) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          γ (Fin.last m) = x q ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ q ≤ E₀ ∧
            ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (v i) ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y,
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ q ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (fun w ↦ u (φ (ψ n)) (positiveEndChart q (w + (σ i n, 0)))) y) atTop
              (𝓝 (μ i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y) + ∑ z ∈ Z i, μ i z ≤ E₀ ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, Jq q z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ positiveEndHamiltonian H q w.2)
                J₀ e η (fun n w ↦ u (φ (ψ n)) (positiveEndChart q (w + (σ i n, 0))))
                (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (positiveEndChart q (s, 0))))
              atTop (𝓝 (e (g (positiveEndChart q (s, 0)))))) →
            ∀ ⦃y : ℝ → M⦄, y ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
            Tendsto (fun s ↦ e (g (positiveEndChart q (s, 0)))) atTop (𝓝 (e (y 0))) →
            γ 0 = y := by
  -- Along each end, the readings `uₖ ∘ φ'_q` are Floer half-cylinders of the end data, so their
  -- chain of levels carries the masses and trees of
  -- `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioi`.
  choose δ hδ ℓ hℓ κ hκ hlev using fun q ↦
    hω.exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioi
      (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (periodic_positiveEndHamiltonian (hH q))
      (hJq q) (hJqp q) (hJq₀ q) he he_inj hde (hJqt q) (hnd q)
  refine ⟨δ, ℓ, κ, fun q ↦ ⟨hδ q, hℓ q, hκ q⟩,
    fun T₀ K J u E₀ hKH hJe hu hfl hE0 hE x hx hux ↦ ?_⟩
  -- One extraction serves the three ends, since each end has its own further extraction and the
  -- properties of the chain along an end hold along every further subsequence.
  refine TauCeti.extraction_forall_of_finite (fun q ψ _ ↦ ?_)
    fun q ψ ψ' hψ' h χ hχ ↦ h (hψ'.comp hχ)
  -- The readings of the end `q` of the subsequence `u ∘ ψ` are Floer half-cylinders of the end
  -- data beyond `max T₀ 2 + 1`, smooth for `s > 0`, with energy at most `E₀` there.
  have hk (k : ℕ) := contMDiffOn_and_floer_and_setIntegral_le_comp_positiveEndChart hω
    (hKH (ψ k) q) (hH q) ((hHs q).of_le (by norm_num)) (hJqt q) (hJe (ψ k) q) (hu (ψ k))
    (hfl (ψ k)) hE0 (hE (ψ k))
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, μ, hγm, hγ, hlevi, hbase⟩ :=
    hlev q (u := fun k ↦ u (ψ k) ∘ positiveEndChart q) (by positivity) (fun k ↦ (hk k).1)
      (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1) (fun k ↦ (hk k).2.2.2.1)
      (fun k ↦ (hk k).2.2.2.2) (hx q) fun k ↦ hux (ψ k) q
  -- Every level extends across its bubbling points to a Floer cylinder on the whole plane.
  have := T2Space.of_injective_continuous he_inj he.continuous
  choose w hwv hwC hwper hwfl hwint hwE hwball hwbot hwtop using fun i ↦ by
    obtain ⟨-, -, hvC, hvper, -, hvfl, hvint, -⟩ := hlevi i
    exact hω.exists_eqOn_and_contMDiff_of_finite_energy_cylindrical (n := 3) le_rfl
      (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (periodic_positiveEndHamiltonian (hH q))
      (hJq q) (hJqt q) hvC hvper hvfl hvint
  -- Its properties hold along every further subsequence `χ`, at the heights `σ i (χ n)`.
  have hχt {χ : ℕ → ℕ} (hχ : StrictMono χ) := hχ.tendsto_atTop
  refine ⟨φ, hφ, fun χ hχ ↦ ⟨m, fun i n ↦ σ i (χ n),
    fun i j hij ↦ (hσ i j hij).comp (hχt hχ), fun i ↦ (htop i).comp (hχt hχ),
    fun i n ↦ hb i (χ n), fun i n ↦ hheavy i (χ n),
    hlight.imp fun D hD n s ↦ hD (χ n) s, γ, Z, w, μ, hγm, hγ, fun i ↦ ?_,
    fun χ' hχ' g hg y hy hgy ↦ hbase (hχ.comp hχ') (g := g ∘ positiveEndChart q) hg hy hgy⟩⟩
  obtain ⟨hZ, hcard, -, -, hconv, -, -, hκμ, hμ, hμE, htree, hbot, hbot', htop, htop'⟩ := hlevi i
  obtain ⟨hbotw, hbotw'⟩ := hbot.comp_and_tendsto_congr hbot' (hwbot i)
  exact ⟨hZ, hcard, hwC i, hwper i, (hconv.comp_tendsto (hχt hχ)).congr_right
    fun y hy ↦ congrArg e (hwv i hy).symm, hwfl i, hwint i, hκμ,
    fun z hz ↦ (hμ z hz).mono fun r h ↦ hwball i z r ▸ h.comp (hχt hχ), (hwE i).symm ▸ hμE,
    fun z hz ↦ (htree z hz).imp fun _ ⟨hJz, η, hη, hT⟩ ↦ ⟨hJz, η, hη, hT.comp_strictMono hχ⟩,
    hbotw, hbotw', htop.comp_and_tendsto_congr htop' (hwtop i)⟩

omit [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ P] in
/-- The end structures `J_q(t)` of a family of data on `S`, those of every `J_p`, `p ∈ C`, along the
circles far out on every end, are `C³` in the charts of `M`, tamed by `ω` and of period one, and
they are smooth almost complex structures when the frozen structures `J_p(z, ·)` are. They are read
off the structures `J_{p₁}` of any one parameter `p₁ ∈ C`. -/
private theorem contDiffOn_and_tames_and_periodic_and_smooth_of_eq_positiveEndChart
    (hω : ω.IsNondegenerate) {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJ₀ : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    {p₁ : P} (hp₁ : p₁ ∈ C) :
    (∀ q α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jq q))
      (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ q t x, (hω.symplecticFormAt x).Tames (Jq q t x)) ∧ (∀ q, Periodic (Jq q) 1) ∧
      ∀ q t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jq q t x v = J₀ x v := by
  -- The structures of `J_{p₁}` along the circle at the height `max T₀ 1` of every end.
  have hJq q := contDiffOn_and_tames_and_periodic_of_comp hω hCW hJ hJt hp₁
    ((contDiff_positiveEndChart q 3).comp (contDiff_const.prodMk contDiff_id))
    (fun t ↦ positiveEndChart_mem_thricePuncturedSphereReal (lt_max_of_lt_right one_pos))
    (positiveEndChart_add_one q _) fun t x ↦ hJe p₁ hp₁ q _ t x (le_max_left _ _)
  refine ⟨fun q ↦ (hJq q).1, fun q ↦ (hJq q).2.1, fun q ↦ (hJq q).2.2, fun q t ↦ ?_⟩
  obtain ⟨J₀, hJ₀⟩ := hJ₀ p₁ hp₁ _ (positiveEndChart_mem_thricePuncturedSphereReal
    (z := (max T₀ 1, t)) (lt_max_of_lt_right one_pos))
  exact ⟨J₀, fun x v ↦ by rw [← hJe p₁ hp₁ q _ t x (le_max_left _ _)]; exact hJ₀ x v⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ P] in
/-- The chain of levels along the end `q` starts at the end orbit of a limit `g` of the solutions.
Let the maps `wₙ` converge pointwise to `g` on `S` off a finite set, and let the loops of `g` along
the end converge to `γ'`. If `γ₀ = γ'` whenever the loops of `g` converge to `γ'` and the `wₙ`
converge to `g` far out along the end, both after applying `e`, then the loops of `g` converge to
`γ₀`. -/
private theorem tendsto_positiveEndChart_of_base_eq (he : Continuous e) {q : Puncture}
    {w : ℕ → ℝ × ℝ → M} {g : ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)}
    (hpt : ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ w n z) atTop (𝓝 (g z)))
    {γ₀ γ' : ℝ → M}
    (hbase : (∀ᶠ s in atTop, Tendsto (fun n ↦ e (w n (positiveEndChart q (s, 0)))) atTop
        (𝓝 (e (g (positiveEndChart q (s, 0)))))) →
      Tendsto (fun s ↦ e (g (positiveEndChart q (s, 0)))) atTop (𝓝 (e (γ' 0))) → γ₀ = γ')
    (hu : TendstoUniformly (fun s t ↦ e (g (positiveEndChart q (s, t)))) (e ∘ γ') atTop)
    (hp : ∀ t, Tendsto (fun s ↦ g (positiveEndChart q (s, t))) atTop (𝓝 (γ' t))) :
    TendstoUniformly (fun s t ↦ e (g (positiveEndChart q (s, t)))) (e ∘ γ₀) atTop ∧
      ∀ t, Tendsto (fun s ↦ g (positiveEndChart q (s, t))) atTop (𝓝 (γ₀ t)) := by
  obtain rfl := hbase ((eventually_tendsto_positiveEndChart hpt q).mono
    fun s hs ↦ (he.tendsto _).comp (hs 0)) ((he.tendsto _).comp (hp 0))
  exact ⟨hu, hp⟩

/-- **Families of Floer pairs of pants converge to a broken configuration, with a bubble tree at
every bubbling point.** Let `ω` be a nondegenerate two-form on a closed smooth manifold `M`, and let
`K_p` and `J_p(z, x)` be perturbations on `S = ℂ ∖ {0, 1}` and structures on the tangent spaces of
`M`, over parameters `p` of a finite-dimensional space, which read in the chart at every point of
`M` are `C³` jointly in `(p, z)` on an open set `W` of pairs `(p, z)`, containing `C × S` for a
compact window `C` of parameters. Let `J_p(z, ·)` be tamed by `ω` for `(p, z) ∈ W` with `z ∈ S`,
uniformly tame with respect to `e` and with the Hamiltonian vector fields of `K_p` bounded through
`e` over every compact product `C' × D ⊆ W` with `D ⊆ S`, and let every frozen structure
`J_p(z, ·)`, `p ∈ C`, `z ∈ S`, be a smooth almost complex structure. Let beyond the height `T₀` of
every end `q` the perturbation be `H_q(t) dt` in the end chart `φ_q` (that is, `H'_q(t) dt` in the
positive end chart `φ'_q`) and the structure be `J_q(t)` in `φ'_q`, for every `p ∈ C`. Let every
`H_q` be `C⁴` and of period one, with every one-periodic orbit of `H_q` and of the end Hamiltonian
`H'_q` of `φ'_q` nondegenerate, and let `e : M → F` be an injective `C¹` map with injective
differential into a finite-dimensional normed space. Then there are a threshold `δ > 0` and
constants `δ_q > 0`, `ℓ_q > 0` and `κ_q > 0` for the ends with the following property.

Let `uₖ` be smooth solutions on `S` of the Floer equation of `K_{pₖ}` for `J_{pₖ}`, with `pₖ ∈ C`,
with integrable energy density and energy at most `E` over `S`, and let every `e(uₖ(φ'_q(s, 0)))`
converge to `e(x_q(0))` as `s → ∞`, for one-periodic orbits `x_q` of `H'_q`. Then along a
subsequence `φ`:

* the parameters converge to some `p₀ ∈ C`, and the solutions converge, locally uniformly after
  applying `e` and pointwise in `M`, off a finite set `Z ⊆ S` with `#Z * δ ≤ E`, to a map `v`
  which is a `C³` solution of the Floer equation of `K_{p₀}` and `J_{p₀}` on all of `S`, of
  integrable energy density, every disc about a point of `Z` eventually carrying energy at least
  `δ`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_{φ n}` over
  `B_ε(z)` converge to `m z` plus the energy of `v` over the disc, and
  `∫_S ρ(v) + ∑ m z ≤ E`;
* every point `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the energies of the
  data at the parameters `p_{φ n}` and the smooth structure `J₀ = J_{p₀}(z, ·)` frozen at the limit
  parameter and at `z`, with a mass gap `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`);
* along every end `q` there are heights `σ q i n`, `i < k q`, above `max T₀ 2 + 1`, escaping along
  the end and drifting apart, at which the energy of `u_(φ n) ∘ φ'_q` concentrates, with the window
  conditions of `exists_pos_forall_exists_strictMono_levels_positiveEndChart` for the constants
  `δ_q` and `ℓ_q`, and levels `w q i`, `C³` Floer cylinders of `H'_q(t) dt` and `J_q(t)` on the
  whole plane, to which the ends translated by the heights converge off finite sets `Zq q i` with
  `#(Zq q i) * κ_q ≤ E`;
* every bubbling point `z ∈ Zq q i` of a level carries a mass `μ q i z ≥ κ_q`, the limit of the
  energies of the translated ends over small discs about `z` minus that of `w q i`, with
  `∫_{ℝ × [0, 1)} ρ(w q i) + ∑ μ q i z ≤ E`, and a bubble tree of mass `μ q i z` along the
  translated ends, for the smooth structure `J_q(t)` frozen at `z = (s, t)`, with a mass gap
  `η > 0`;
* the levels run between orbits `γ q 0, …, γ q (k q) = x_q` of `H'_q`, and the chain starts at the
  end orbit of the limit: the loops `t ↦ v(φ'_q(s, t))` converge to `γ q 0` as `s → ∞`, pointwise in
  `M` and uniformly after applying `e`;
* all the pieces together carry energy at most `E`:
  `∫_S ρ(v) + ∑_Z m z + ∑_q ∑_i (∫_{ℝ × [0, 1)} ρ(w q i) + ∑_{Zq q i} μ q i z) ≤ E`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_cylindrical_parametric
    (hω : ω.IsNondegenerate) {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p z, (p, z) ∈ W → z ∈ thricePuncturedSphereReal → ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ C' D, IsCompact C' → IsCompact D → C' ×ˢ D ⊆ W → D ⊆ thricePuncturedSphereReal →
      ∃ c > 0, ∀ p ∈ C', ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
        hω.symplecticFormAt x v (J p z x v))
    (hB : ∀ C' D, IsCompact C' → IsCompact D → C' ×ˢ D ⊆ W → D ⊆ thricePuncturedSphereReal →
      ∃ B, ∀ p ∈ C', ∀ z ∈ D, ∀ x,
        ‖mvfderiv I e x (ω.hamiltonianVectorField
          (fun y ↦ K p (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
        ‖mvfderiv I e x (ω.hamiltonianVectorField
          (fun y ↦ K p (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hJ₀ : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hnd' : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ δ' ℓ κ : Puncture → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄ ⦃x : Puncture → ℝ → M⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        thricePuncturedSphereReal) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      (∀ q, x q ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) →
      (∀ k q, Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x q 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ thricePuncturedSphereReal,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v) thricePuncturedSphereReal ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε,
            ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤ E ∧
        (∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J p₀ z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun n z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun n z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) J₀ e η (u ∘ φ)
            (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
        ∃ (k : Puncture → ℕ) (σ : ∀ q, Fin (k q) → ℕ → ℝ) (γ : ∀ q, Fin (k q + 1) → ℝ → M)
          (Zq : ∀ q, Fin (k q) → Finset (ℝ × ℝ)) (w : ∀ q, Fin (k q) → ℝ × ℝ → M)
          (μ : ∀ q, Fin (k q) → ℝ × ℝ → ℝ),
          (∫ y in thricePuncturedSphereReal,
            ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z +
            ∑ q, ∑ i, ((∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y) + ∑ z ∈ Zq q i, μ q i z) ≤ E ∧
          ∀ q, (∀ i j, i < j → Tendsto (fun n ↦ σ q j n - σ q i n) atTop atTop) ∧
          (∀ i, Tendsto (σ q i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ q i n) ∧
          (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (σ q i n) (σ q i n + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ q i n|) →
            ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z) <
              ENNReal.ofReal (δ' q)) ∧
          γ q (Fin.last (k q)) = x q ∧
          (∀ j, γ q j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
          (∀ i, (Zq q i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zq q i).card * κ q ≤ E ∧
            ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w q i) ∧
            (∀ s t, w q i (s, t + 1) = w q i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ q i n, 0)))) (e ∘ w q i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq q i} ∧
            (∀ y,
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q y.2 (w q i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (w q i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (w q i)) (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Zq q i, κ q ≤ μ q i z) ∧
            (∀ z ∈ Zq q i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (fun w ↦ u (φ n) (positiveEndChart q (w + (σ q i n, 0)))) y) atTop
              (𝓝 (μ q i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y) + ∑ z ∈ Zq q i, μ q i z ≤ E ∧
            (∀ z ∈ Zq q i, ∃ J₀ : SmoothAlmostComplexStructure I M,
              (∀ x v, Jq q z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ positiveEndHamiltonian H q w.2)
                J₀ e η (fun n w ↦ u (φ n) (positiveEndChart q (w + (σ q i n, 0))))
                (fun _ ↦ 0) (fun _ ↦ 1) z (μ q i z)) ∧
            TendstoUniformly (fun s t ↦ e (w q i (s, t))) (e ∘ γ q i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ w q i (s, t)) atBot (𝓝 (γ q i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (w q i (s, t))) (e ∘ γ q i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ w q i (s, t)) atTop (𝓝 (γ q i.succ t))) ∧
          TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ q 0) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ q 0 t)) := by
  -- Over the window `C`, the structures are tamed by `ω`.
  have hJtC p (hp : p ∈ C) z (hz : z ∈ thricePuncturedSphereReal) := hJt p z (hCW ⟨hp, hz⟩) hz
  -- The broken limit with its bubbling masses and the end orbits of its limit.
  obtain ⟨δ, hδ, _, _, _, -, hlim⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical hW hC
      hCW hJ hXs hXt hJtC
      (fun D hD hDS ↦ hJc C D hC hD ((prod_mono subset_rfl hDS).trans hCW) hDS)
      (fun D hD hDS ↦ hB C D hC hD ((prod_mono subset_rfl hDS).trans hCW) hDS)
      hKH hH hHs hJe he he_inj hde hnd hnd'
  -- Without parameters there are no solutions; with a parameter `p₁`, the end structures are
  -- those of `J_{p₁}` along circles of `S`, and the chains of levels carry their trees.
  rcases C.eq_empty_or_nonempty with rfl | ⟨p₁, hp₁⟩
  · exact ⟨δ, hδ, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ ⟨one_pos, one_pos, one_pos⟩,
      fun p _ _ _ hpC ↦ absurd (hpC 0) (notMem_empty _)⟩
  obtain ⟨hJq, hJqt, hJqp, hJq₀⟩ :=
    contDiffOn_and_tames_and_periodic_and_smooth_of_eq_positiveEndChart hω hCW hJ hJtC hJ₀ hJe hp₁
  obtain ⟨δ', ℓ, κ, hpos, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_positiveEndChart hH
      hHs hJq hJqt hJqp hJq₀ he he_inj hde hnd'
  refine ⟨δ, hδ, δ', ℓ, κ, hpos, fun p u E x hpC hu hfl hint hE hx hux ↦ ?_⟩
  -- The energy densities are nonnegative, so `E ≥ 0` bounds the energy measures of `S`.
  obtain ⟨-, hE0, hEl⟩ := floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le hω
    isOpen_thricePuncturedSphereReal.measurableSet (fun k ↦ hJtC _ (hpC k)) hfl hint hE
  -- First the chains of levels with their trees, along `φ` and every further subsequence.
  obtain ⟨φ, hφ, hch⟩ := hlev (K := fun k ↦ K (p k)) (J := fun k ↦ J (p k))
    (fun k ↦ hKH (p k) (hpC k)) (fun k ↦ hJe (p k) (hpC k)) hu hfl hE0 hEl hx hux
  -- Along `φ`, the broken limit of a further subsequence `ψ` gives the limit on `S`, its masses and
  -- its end orbits.
  obtain ⟨ψ, hψ, p₀, hp₀, hpψ, Z, v, m, hZ, hcard, hconc, hv, hconv, hpt, hvfl, hint_v, hδm, hm,
    hmE, hend⟩ := hlim (p := fun k ↦ p (φ k)) (u := fun k ↦ u (φ k)) (fun _ ↦ hpC _)
      (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hint _) (fun _ ↦ hE _) hx fun k ↦ hux (φ k)
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  -- One further subsequence `χ` carries a bubble tree at every bubbling point of `S`; the limit,
  -- its masses and end orbits, and the chains of levels with their trees all pass to it.
  obtain ⟨χ, hχ, htree⟩ :=
    exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_singleton_prod_subset hω
      (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hW isOpen_thricePuncturedSphereReal
      (fun α ↦ (hJ α).of_le (by norm_num)) (fun α ↦ (hXs α).of_le (by norm_num))
      (fun α ↦ (hXt α).of_le (by norm_num)) hJt hJc hB hpψ (u := fun n ↦ u (φ (ψ n)))
      (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hint _) hZ
      ((prod_mono (singleton_subset_iff.2 hp₀) hZ).trans hCW) (fun z hz ↦ hJ₀ p₀ hp₀ z (hZ hz))
      (hint_v.mono_set sdiff_subset)
      (fun z hz ↦ (hm z hz).mono fun r hr ↦ by
        rwa [setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton z))])
      (fun z hz ↦ hδ.trans_le (hδm z hz)) (θ := fun _ ↦ 1) fun _ _ ↦ one_pos
  have hχt := hχ.tendsto_atTop
  have hptχ z (hz : z ∈ thricePuncturedSphereReal \ ↑Z) := (hpt z hz).comp hχt
  refine ⟨φ ∘ ψ ∘ χ, hφ.comp (hψ.comp hχ), p₀, hp₀, hpψ.comp hχt, Z, v, m, hZ, hcard,
    fun z hz ε hε ↦ hχt.eventually (hconc z hz ε hε), hv, hconv.comp_tendsto hχt, hptχ, hvfl,
    hint_v, hδm, fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχt, hmE,
    fun z hz ↦ (htree z hz).imp fun _ ⟨hJz, η, hη, _, hT⟩ ↦ ⟨hJz, η, hη, hT⟩, ?_⟩
  choose k σ hσ htop hb hheavy hlight γ Zq w μ hγm hγ hw hbase using fun q ↦ hch q (hψ.comp hχ)
  -- The facts on the levels used by lower semicontinuity.
  choose hZq _ _ hper hconvq _ hintq _ hμ _ using fun q i ↦ hw q i
  -- The pieces carry no more than the energy of the solutions, by lower semicontinuity.
  have hEtot := not_lt.1 fun h ↦
    have ⟨n, hn⟩ := (hω.eventually_lt_setIntegral_floerEnergyDensity_of_levels hW hC hCW
      (fun α ↦ (hJ α).of_le (by norm_num)) (fun α ↦ (hXs α).of_le (by norm_num))
      (fun α ↦ (hXt α).of_le (by norm_num)) hJtC hKH hH (fun q ↦ (hHs q).of_le (by norm_num)) hJe he
      he_inj (fun _ ↦ hpC _) (hpψ.comp hχt) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hint _) hZ
      (fun y hy ↦ (he.continuous.tendsto _).comp (hptχ y hy)) hint_v
      (fun z hz ↦ ((hm z hz).mono fun _ h ↦ h.comp hχt).frequently) htop hσ hZq hper
      (fun q i y hy ↦ (hconvq q i).tendsto_at hy) hintq
      (fun q i z hz ↦ (hμ q i z hz).frequently) h).exists
    hn.not_ge (hE _)
  refine ⟨k, σ, γ, Zq, w, μ, hEtot, fun q ↦ ?_⟩
  -- The chain with trees starts at the orbit `γ' 0` at which the loops of `v` end, since `v` is a
  -- limit of the solutions along the end.
  obtain ⟨_, _, -, -, -, -, -, γ', _, _, -, hγ', -, hvu, hvp⟩ := hend q
  obtain ⟨hvu, hvp⟩ := tendsto_positiveEndChart_of_base_eq he.continuous hptχ
    (fun h₁ h₂ ↦ hbase q strictMono_id h₁ (hγ' 0) h₂) hvu hvp
  exact ⟨hσ q, htop q, hb q, hheavy q, hlight q, hγm q, hγ q, hw q, hvu, hvp⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- Floer data on `S` which are `C³` in the charts of `M` are, as a constant family over the
parameters in `ℝ`, `C³` in the charts of `M` over `ℝ × S`. -/
private theorem contDiffOn_uncurry_const {Ks Kt : ℝ × ℝ → M → ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {S : Set (ℝ × ℝ)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (S ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (S ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (S ×ˢ (extChartAt I α).target)) :
    (∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry fun (_ : ℝ) ↦ J))
        ((univ ×ˢ S) ×ˢ (extChartAt I α).target)) ∧
      (∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α (uncurry fun (_ : ℝ) ↦ Ks))
        ((univ ×ˢ S) ×ˢ (extChartAt I α).target)) ∧
      ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α (uncurry fun (_ : ℝ) ↦ Kt))
        ((univ ×ˢ S) ×ˢ (extChartAt I α).target) :=
  ⟨fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) fun _ hq ↦ ⟨hq.1.2, hq.2⟩,
    fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α)
      fun _ hq ↦ ⟨hq.1.2, hq.2⟩,
    fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α)
      fun _ hq ↦ ⟨hq.1.2, hq.2⟩⟩

/-- **Floer pairs of pants converge to a broken configuration, with an attached bubble tree at every
bubbling point of the pair of pants.** Let `ω` be a nondegenerate two-form on a closed smooth
manifold `M`, and let `K` and `J(z, x)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, read in
real coordinates, such that, read in the chart at every point of `M`, the structures and the
Hamiltonian vector fields are `C^r`, `r ≥ 3`, on `S × (chart target)`; the structures `J(z, ·)` are
tamed by `ω`, uniformly tame with respect to `e` and with bounded Hamiltonian vector fields over
every compact subset of `S`, and every frozen structure `J(z, ·)` is a smooth almost complex
structure; and beyond the height `T₀` of every end `q` the perturbation is `H_q(t) dt` in the end
chart `φ_q` (that is, `H'_q(t) dt` in the positive end chart `φ'_q`) and the structure is `J_q(t)`
in `φ'_q`. Let every `H_q` be `C⁴` and of period one, with every one-periodic orbit of `H_q` and of
the end Hamiltonian `H'_q` nondegenerate, and let `e : M → F` be an injective `C¹` map with
injective differential into a finite-dimensional normed space. Then there are a threshold `δ > 0`
and constants `δ_q > 0`, `ℓ_q > 0` and `κ_q > 0` for the ends with the following property.

Let `uₖ` be smooth solutions on `S` of the Floer equation of `K` for `J`, with integrable energy
density and energy at most `E` over `S`, and let every `e(uₖ(φ'_q(s, 0)))` converge to `e(x_q(0))`
as `s → ∞`, for one-periodic orbits `x_q` of `H'_q`. Then along one subsequence `φ`:

* there is a `C^r` solution `v` of the Floer equation on all of `S`, of integrable energy density,
  to which the solutions converge on `S \ Z`, locally uniformly after applying `e` and pointwise in
  `M`, for a finite set `Z ⊆ S` with `#Z * δ ≤ E`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_{φ n}` over
  `B_ε(z)` converge to `m z` plus the energy of `v` over `B_ε(z)`, and `∫_S ρ(v) + ∑ m z ≤ E`;
* every point `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the smooth structure
  `J₀ = J(z, ·)` frozen at `z`, with a mass gap `η > 0`, attached at `v z`
  (`TauCeti.SmoothTwoForm.IsAttachedBubbleTree`): its root sphere passes at infinity through `v z`,
  every other sphere passes at infinity through the point of its parent at which it bubbles off, and
  the areas of the spheres add up to `m z`;
* along every end `q` there are heights `σ q i n`, `i < k q`, above `max T₀ 2 + 1`, escaping along
  the end and drifting apart, at which the energy of `u_(φ n) ∘ φ'_q` concentrates, with the window
  conditions of `exists_pos_forall_exists_strictMono_levels_positiveEndChart` for the constants
  `δ_q` and `ℓ_q`, and levels `w q i`, `C³` Floer cylinders of `H'_q(t) dt` and `J_q(t)` on the
  whole plane, to which the ends translated by the heights converge off finite sets `Zq q i` with
  `#(Zq q i) * κ_q ≤ E`;
* every bubbling point `z ∈ Zq q i` of a level carries a mass `μ q i z ≥ κ_q`, the limit of the
  energies of the translated ends over small discs about `z` minus that of `w q i`, with
  `∫_{ℝ × [0, 1)} ρ(w q i) + ∑ μ q i z ≤ E`, and a bubble tree of mass `μ q i z` along the
  translated ends, for the smooth structure `J_q(t)` frozen at `z = (s, t)`, with a mass gap
  `η > 0`;
* the levels run between orbits `γ q 0, …, γ q (k q) = x_q` of `H'_q`, and the chain starts at the
  end orbit of the limit: the loops `t ↦ v(φ'_q(s, t))` converge to `γ q 0` as `s → ∞`, pointwise in
  `M` and uniformly after applying `e`;
* all the pieces together carry energy at most `E`:
  `∫_S ρ(v) + ∑_Z m z + ∑_q ∑_i (∫_{ℝ × [0, 1)} ρ(w q i) + ∑_{Zq q i} μ q i z) ≤ E`.

For fixed data this strengthens
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_cylindrical_parametric` on `S`: the
limit is as regular as the data, and the trees at the bubbling points of `S` are attached to it. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isAttachedBubbleTree_of_cylindrical
    (hω : ω.IsNondegenerate) {r : ℕ∞} (hr : 3 ≤ r) {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ r (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ r (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ r (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hJ₀ : ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hnd' : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ δ' ℓ κ : Puncture → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄ ⦃x : Puncture → ℝ → M⦄,
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k)) thricePuncturedSphereReal) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      (∀ q, x q ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) →
      (∀ k q, Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x q 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I r v thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ thricePuncturedSphereReal,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v) thricePuncturedSphereReal ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε,
            ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤ E ∧
        (∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
          ∃ η > 0, IsAttachedBubbleTree ω (fun _ z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun _ z x ↦ K (equivRealProdCLM.symm z) x Complex.I) J₀ e η (u ∘ φ) (fun _ ↦ 0)
            (fun _ ↦ 1) z (m z) (v z)) ∧
        ∃ (k : Puncture → ℕ) (σ : ∀ q, Fin (k q) → ℕ → ℝ) (γ : ∀ q, Fin (k q + 1) → ℝ → M)
          (Zq : ∀ q, Fin (k q) → Finset (ℝ × ℝ)) (w : ∀ q, Fin (k q) → ℝ × ℝ → M)
          (μ : ∀ q, Fin (k q) → ℝ × ℝ → ℝ),
          (∫ y in thricePuncturedSphereReal,
            ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z +
            ∑ q, ∑ i, ((∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y) + ∑ z ∈ Zq q i, μ q i z) ≤ E ∧
          ∀ q, (∀ i j, i < j → Tendsto (fun n ↦ σ q j n - σ q i n) atTop atTop) ∧
          (∀ i, Tendsto (σ q i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ q i n) ∧
          (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (σ q i n) (σ q i n + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ q i n|) →
            ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z) <
              ENNReal.ofReal (δ' q)) ∧
          γ q (Fin.last (k q)) = x q ∧
          (∀ j, γ q j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
          (∀ i, (Zq q i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Zq q i).card * κ q ≤ E ∧
            ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w q i) ∧
            (∀ s t, w q i (s, t + 1) = w q i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ q i n, 0)))) (e ∘ w q i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq q i} ∧
            (∀ y,
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q y.2 (w q i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (w q i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (w q i)) (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Zq q i, κ q ≤ μ q i z) ∧
            (∀ z ∈ Zq q i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (fun w ↦ u (φ n) (positiveEndChart q (w + (σ q i n, 0)))) y) atTop
              (𝓝 (μ q i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y) + ∑ z ∈ Zq q i, μ q i z ≤ E ∧
            (∀ z ∈ Zq q i, ∃ J₀ : SmoothAlmostComplexStructure I M,
              (∀ x v, Jq q z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ positiveEndHamiltonian H q w.2)
                J₀ e η (fun n w ↦ u (φ n) (positiveEndChart q (w + (σ q i n, 0))))
                (fun _ ↦ 0) (fun _ ↦ 1) z (μ q i z)) ∧
            TendstoUniformly (fun s t ↦ e (w q i (s, t))) (e ∘ γ q i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ w q i (s, t)) atBot (𝓝 (γ q i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (w q i (s, t))) (e ∘ γ q i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ w q i (s, t)) atTop (𝓝 (γ q i.succ t))) ∧
          TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ q 0) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ q 0 t)) := by
  have hS := isOpen_thricePuncturedSphereReal
  have h3 : (3 : WithTop ℕ∞) ≤ r := WithTop.coe_le_coe.2 hr
  -- The broken limit with its chains of levels, for the constant family over `{0} ⊆ ℝ`.
  obtain ⟨hJ', hXs', hXt'⟩ := contDiffOn_uncurry_const (fun α ↦ (hJ α).of_le h3)
    (fun α ↦ (hXs α).of_le h3) fun α ↦ (hXt α).of_le h3
  obtain ⟨δ, hδ, δ', ℓ, κ, hpos, hlim⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_cylindrical_parametric
      (K := fun (_ : ℝ) ↦ K) (J := fun (_ : ℝ) ↦ J) (isOpen_univ.prod hS) isCompact_singleton
      (prod_mono (subset_univ _) subset_rfl) hJ' hXs' hXt' (fun _ z _ hz ↦ hJt z hz)
      (fun _ D _ hD _ hDS ↦ (hJc D hD hDS).imp fun _ h ↦ ⟨h.1, fun _ _ ↦ h.2⟩)
      (fun _ D _ hD _ hDS ↦ (hB D hD hDS).imp fun _ h _ _ ↦ h) (fun _ _ ↦ hJ₀) (fun _ _ ↦ hKH) hH
      hHs (fun _ _ ↦ hJe) he he_inj hde hnd hnd'
  refine ⟨δ, hδ, δ', ℓ, κ, hpos, fun u E x hu hfl hint hE hx hux ↦ ?_⟩
  obtain ⟨φ, hφ, _, -, -, Z, v, m, hZ, hcard, -, hv, hconv, hpt, hvfl, hint_v, hδm, hm, hmE, -,
    k, σ, γ, Zq, vq, μ, hEtot, hch⟩ := hlim (p := fun _ ↦ 0) (fun _ ↦ rfl) hu hfl hint hE hx hux
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  -- The limit is a `C^r` solution `w`, with attached trees along a further subsequence `χ`.
  obtain ⟨w, hwv, hw, hwfl, hwint, hwE, hwm, χ, hχ, htree⟩ :=
    hω.exists_contMDiffOn_and_exists_strictMono_isAttachedBubbleTree
      (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hr hS hJ hXs hXt hJt hJc hB (fun _ ↦ hu _)
      (fun _ ↦ hfl _) (fun _ ↦ hint _) hZ (fun z hz ↦ hJ₀ z (hZ hz))
      ((hv.of_le (by norm_num)).mono sdiff_subset) (fun y hy ↦ hvfl y hy.1)
      (hint_v.mono_set sdiff_subset) (fun y hy ↦ (he.continuous.tendsto _).comp (hpt y hy))
      (fun z hz ↦ (hm z hz).mono fun r hr ↦ by
        rwa [setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton z))])
      fun z hz ↦ hδ.trans_le (hδm z hz)
  rw [setIntegral_congr_set (sdiff_null_ae_eq_self (Z.finite_toSet.measure_zero _))] at hwE
  have hwv' : EqOn w v (thricePuncturedSphereReal \ ↑Z) := fun y hy ↦ (hwv y hy).eq_of_nhds
  have hχt := hχ.tendsto_atTop
  refine ⟨φ ∘ χ, hφ.comp hχ, Z, w, m, hZ, hcard, hw,
    (hconv.comp_tendsto hχt).congr_right fun y hy ↦ congrArg e (hwv' hy).symm,
    fun z hz ↦ hwv' hz ▸ (hpt z hz).comp hχt, hwfl, hwint, hδm,
    fun z hz ↦ (hwm z hz).mono fun _ h ↦ h.comp hχt, hwE ▸ hmE, htree, k,
    fun q i n ↦ σ q i (χ n), γ, Zq, vq, μ, hwE ▸ hEtot, fun q ↦ ?_⟩
  -- The chains pass to the subsequence `χ`, and the loops of `w` along the ends are those of `v`.
  obtain ⟨hσ, htop, hb, hheavy, hlight, hγm, hγ, hvq, hvu, hvp⟩ := hch q
  refine ⟨fun i j hij ↦ (hσ i j hij).comp hχt, fun i ↦ (htop i).comp hχt, fun i n ↦ hb i (χ n),
    fun i n ↦ hheavy i (χ n), hlight.imp fun D hD n s ↦ hD (χ n) s, hγm, hγ, fun i ↦ ?_,
    (tendstoUniformly_positiveEndChart_congr (hwv'.symm.comp_left (g := e)) q).1 hvu,
    fun t ↦ (tendsto_positiveEndChart_congr hwv'.symm q t).1 (hvp t)⟩
  obtain ⟨hZq, hcardq, hvq, hper, hconvq, hflq, hintq, hκμ, hμ, hμE, htreeq, hends⟩ := hvq i
  exact ⟨hZq, hcardq, hvq, hper, hconvq.comp_tendsto hχt, hflq, hintq, hκμ,
    fun z hz ↦ (hμ z hz).mono fun _ h ↦ h.comp hχt, hμE,
    fun z hz ↦ (htreeq z hz).imp fun _ ⟨hJz, η, hη, hT⟩ ↦ ⟨hJz, η, hη, hT.comp_strictMono hχ⟩,
    hends⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
