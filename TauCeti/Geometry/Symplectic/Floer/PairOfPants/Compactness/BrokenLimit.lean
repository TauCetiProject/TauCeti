/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LimitOrbit
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Floer pairs of pants converge to a broken configuration

Let `uₖ` be Floer solutions of bounded energy on the pair of pants `S = ℂ ∖ {0, 1}` in a closed
manifold `M`, whose perturbations and almost complex structures are the cylindrical data
`H_q(t) dt` and `J_q(t)` far out on each end `q`, and which all converge along each end `q` to the
same orbit `x_q`. This file assembles the multi-level breaking limit of such solutions: along one
subsequence they converge, off finitely many bubbling points of `S`, to a Floer solution `v` on
`S`, and along each of the three ends to a chain of Floer cylinders of the end data, which starts
at the orbit of `v` at that end and ends at `x_q`. Sphere bubbles are allowed, both at the bubbling
points of `S` and at those of the levels.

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
  (`TauCeti.extraction_forall_mem_finset`).
* **The broken limit**
  (`exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical`, in the
  same namespace). For families of data over a compact window of parameters which are cylindrical
  on the ends with data independent of the parameter, as in
  `exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_subseq_off_finset_of_cylindrical`, the
  same subsequence also converges on `S` off a finite set `Z` of bubbling points to a solution `v`
  of the limit datum, and at each end `q` the loops of `v` converge to the orbit `γ_q 0` at which
  the chain of levels along `q` starts. The chain theorem says that its first orbit is the end
  orbit of every limit of the solutions on `S` along the end; the limit `v` is such a limit, since
  the solutions converge to `v` pointwise on `S \ Z` and the end leaves the finite set `Z`.
* **Bubble trees at the bubbling points of `S`**
  (`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_cylindrical`, in the same
  namespace). For fixed data, `C³` in the charts of `M`, whose frozen structures `J(z, ·)` are
  smooth almost complex structures, as for the moduli spaces that define the pair-of-pants
  product, one subsequence carries the limit `v` on `S \ Z`, the masses `m z ≥ δ` lost at the
  bubbling points, with `∫_{S \ Z} ρ(v) + ∑ m z ≤ E`, a bubble tree of mass `m z` at every
  `z ∈ Z` for the structure frozen at `z` (`TauCeti.SmoothTwoForm.IsBubbleTree`), and the chains
  of levels along the three ends, starting at the end orbits of `v`. All the components of the
  limiting configuration, the principal component `v`, the sphere bubbles that capture the energy
  lost at `Z`, and the Floer cylinders that break off along the ends, are thus read off one
  subsequence, which is the form in which the compactification of the pair-of-pants moduli spaces
  uses them: the energy `E` bounds the energy of `v` and of the bubbles together, and the chain of
  levels along every end `q` runs from the end orbit of `v` to the asymptotic orbit `x_q`.

The constants of the levels, the energy `δ_q` that every level carries and the length `ℓ_q` of the
windows that detect it, depend only on the end data of `q`. Nondegeneracy enters in two forms: the
orbits of `H_q` for the end orbits of the limit on `S`
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset`), and the
orbits of `H'_q` for the levels. They differ only on the output end, where the orbits of `H'_∞` are
those of `H_∞` run backwards. The bubble trees at the bubbling points of the levels, bubble trees
along families of data, and the energy carried by the necks between the pair of pants and its
levels are not treated here.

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
`Jₖ`, which beyond the height `T₀` of every end `q` are `H_q(t) dt` in the end chart `φ_q` (that
is, `H'_q(t) dt` in `φ'_q`) and `J_q(t)` in `φ'_q`, with energy over `S` at most `E₀ ≥ 0`, and
let every `e(uₖ(φ'_q(s, 0)))` converge to `e(x_q(0))` as `s → ∞`, for one-periodic orbits `x_q` of
`H'_q`. Then there is a subsequence `φ` such that along `φ ∘ ψ`, for every further subsequence `ψ`
and at every end `q`, the conclusion of
`exists_pos_forall_exists_strictMono_levels_positiveEndChart` holds with the constants of `q`:
there are heights `σ i n`, `i < m`, above `max T₀ 2 + 1`, escaping along the end and drifting
apart, at which the energy of the ends concentrates, and levels `v i`, Floer cylinders of
`H'_q(t) dt` and `J_q(t)` off finitely many bubbling points, to which the ends translated by the
heights converge. The levels run between orbits `γ 0, …, γ m = x_q` of `H'_q`, and the chain starts
at the end orbit of every limit of the solutions along the end: along every further subsequence
`χ`, if `e(u(φ'_q(s, 0)))` converges to `e(g(φ'_q(s, 0)))` for all large `s`, and the loops of `g`
at `t = 0` converge to `e(y(0))` along the end for a one-periodic orbit `y` of `H'_q`, then
`γ 0 = y`. -/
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
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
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
  have hfin {P : Puncture → (ℕ → ℕ) → Prop}
      (h : ∀ q ψ, StrictMono ψ → ∃ ψ', StrictMono ψ' ∧ P q (ψ ∘ ψ'))
      (hP : ∀ q ψ ψ', StrictMono ψ' → P q ψ → P q (ψ ∘ ψ')) : ∃ ψ, StrictMono ψ ∧ ∀ q, P q ψ :=
    (TauCeti.extraction_forall_mem_finset (s := Finset.univ) (fun q _ ↦ h q)
      fun q _ ↦ hP q).imp fun _ h ↦ ⟨h.1, fun q ↦ h.2 q (Finset.mem_univ q)⟩
  refine hfin (fun q ψ _ ↦ ?_) fun q ψ ψ' hψ' h χ hχ ↦ h (hψ'.comp hχ)
  -- Along the end `q`, the subsequence `u ∘ ψ` has a chain of levels along a further subsequence.
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, hlight, γ, Z, v, hγm, hγ, hlevi, hbase⟩ :=
    hlev q (K := fun k ↦ K (ψ k)) (J := fun k ↦ J (ψ k)) (u := fun k ↦ u (ψ k))
      (fun k ↦ hKH (ψ k) q) (fun k ↦ hJe (ψ k) q) (fun k ↦ hu (ψ k)) (fun k ↦ hfl (ψ k)) hE0
      (fun k ↦ hE (ψ k)) (hx q) fun k ↦ hux (ψ k) q
  -- Its properties hold along every further subsequence `χ`, at the heights `σ i (χ n)`.
  refine ⟨φ, hφ, fun χ hχ ↦ ⟨m, fun i n ↦ σ i (χ n),
    fun i j hij ↦ (hσ i j hij).comp hχ.tendsto_atTop, fun i ↦ (htop i).comp hχ.tendsto_atTop,
    fun i n ↦ hb i (χ n), fun i n ↦ hheavy i (χ n),
    hlight.imp fun D hD n s ↦ hD (χ n) s, γ, Z, v, hγm, hγ, fun i ↦ ?_,
    fun χ' hχ' g hg y hy hgy ↦ hbase (hχ.comp hχ') hg hy hgy⟩⟩
  obtain ⟨hZ, hcard, hv, hper, hconv, hfloer, hint, hlE, hbot, hbot', htop, htop'⟩ := hlevi i
  exact ⟨hZ, hcard, hv, hper, hconv.comp_tendsto hχ.tendsto_atTop, hfloer, hint, hlE, hbot, hbot',
    htop, htop'⟩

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

omit [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ P] in
/-- The end structures `J_q(t)` of a family of structures which, for a parameter `p₁ ∈ C`, is
`J_q(t)` beyond `T₀` in the positive end charts are those of `J_{p₁}` along the circles
`t ↦ φ'_q(s₁, t)` of `S`. So they are `C³` in the charts of `M` when the family is, tamed by `ω`
when the family is over `S`, and of period one. -/
private theorem contDiffOn_and_tames_and_periodic_of_positiveEndChart (hω : ω.IsNondegenerate)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    {p₁ : P} (hp₁ : p₁ ∈ C) (q : Puncture) :
    (∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jq q)) (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ t x, (hω.symplecticFormAt x).Tames (Jq q t x)) ∧ Periodic (Jq q) 1 := by
  have hs₁ : 0 < max T₀ 1 := lt_max_of_lt_right one_pos
  have hJe₁ (t : ℝ) (x : M) : J p₁ (positiveEndChart q (max T₀ 1, t)) x = Jq q t x :=
    hJe p₁ hp₁ q _ t x (le_max_left _ _)
  refine ⟨fun α ↦ ?_, fun t x ↦ hJe₁ t x ▸
    hJt p₁ hp₁ _ (positiveEndChart_mem_thricePuncturedSphereReal hs₁) x,
    fun t ↦ funext fun x ↦ by rw [← hJe₁, ← hJe₁, positiveEndChart_add_one]⟩
  -- Read along the circle, the structures are a family over the points of `ℝ × ℝ`, constant in
  -- the first coordinate, whose slice at `0` is `J_q`.
  have hJS := contDiffOn_almostComplexInChartAt_of_contDiff_comp (fun α' ↦
    contDiffOn_almostComplexInChartAt_of_uncurry (p := p₁) (hJ α')
      (S := thricePuncturedSphereReal ×ˢ (extChartAt I α').target) fun w hw ↦
        ⟨hCW ⟨hp₁, hw.1⟩, hw.2⟩)
    ((contDiff_positiveEndChart q 3).comp (contDiff_const.prodMk contDiff_id))
    (fun t ↦ positiveEndChart_mem_thricePuncturedSphereReal hs₁) hJe₁ α
  exact contDiffOn_almostComplexInChartAt_of_uncurry (J := fun (_ : ℝ) ↦ Jq q) (p := 0) hJS
    fun w hw ↦ ⟨mem_univ _, hw.2⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- **The chain along an end starts at the end orbit of the limit on `S`.** Let solutions `uₙ`
converge pointwise to `v` on `S` off a finite set `Z`, and let the loops of `v` in the end chart
`φ_q` converge to a one-periodic orbit `y` of `H_q`, pointwise in `M` and uniformly after applying a
continuous `e`. Let `γ₀` be equal to every one-periodic orbit `x` of `H'_q` that is the end orbit
of a limit `g` of the `uₙ` at the points `φ'_q(s, 0)` far out along the end, measured through `e`,
as the first orbit of the chain of levels along `q` is. Then the loops `t ↦ v(φ'_q(s, t))` converge
to `γ₀`, pointwise in `M` and uniformly after applying `e`. -/
private theorem tendstoUniformly_and_tendsto_positiveEndChart_of_forall_eq
    (he : Continuous e) (q : Puncture) {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    {Z : Finset (ℝ × ℝ)}
    (hpt : ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    {y : ℝ → M} (hy : y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1)
    (hyu : TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop)
    (hyp : ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)))
    {γ₀ : ℝ → M} (hbase : ∀ ⦃g : ℝ × ℝ → M⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (positiveEndChart q (s, 0)))) atTop
        (𝓝 (e (g (positiveEndChart q (s, 0)))))) →
      ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
      Tendsto (fun s ↦ e (g (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x 0))) → γ₀ = x) :
    TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ₀) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ₀ t)) := by
  -- In the positive end chart, the loops of `v` converge to the orbit `t ↦ y(±t)` of `H'_q`.
  have hx : (fun t ↦ y (q.endSign * t)) ∈
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 :=
    mem_periodicSolutions_positiveEndHamiltonian_iff.2 (by simpa only [endSign_mul_endSign_mul])
  have hvp (t : ℝ) : Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop
      (𝓝 (y (q.endSign * t))) := by
    simpa only [positiveEndChart_mk] using hyp (q.endSign * t)
  -- Far out along the end, the points `φ'_q(s, 0)` lie in `S \ Z`, where the `uₙ` converge to `v`.
  obtain ⟨a, -, U, -, hUZ, -, hU⟩ := exists_isOpen_subset_sdiff_forall_lt q Z 0
  have hγ₀ : γ₀ = fun t ↦ y (q.endSign * t) := by
    refine hbase (g := v) ?_ hx ((he.tendsto _).comp (hvp 0))
    filter_upwards [eventually_gt_atTop a] with s hs
    exact (he.tendsto _).comp (hpt _ (hUZ (hU (s, 0) hs)))
  subst hγ₀
  exact ⟨tendstoUniformly_comp_positiveEndChart (u := fun z ↦ e (v z)) hyu, hvp⟩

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
  applying `e` and pointwise in `M`, to a `C¹` solution `v` of the Floer equation of `K_{p₀}` and
  `J_{p₀}` on `S \ Z`, of integrable energy density, for a finite set `Z ⊆ S` with `#Z * δ ≤ E`,
  every disc about a point of `Z` eventually carrying energy at least `δ`;
* along every end `q` there are heights `σ i n`, `i < m`, above `max T₀ 2 + 1`, escaping along the
  end and drifting apart, at which the energy of `u_(φ n) ∘ φ'_q` concentrates, with the window
  conditions of `exists_pos_forall_exists_strictMono_levels_positiveEndChart` for the constants
  `δ_q` and `ℓ_q`, and levels `w i`, Floer cylinders of `H'_q(t) dt` and `J_q(t)` of energy at most
  `E` off finite sets `Z i` with `#(Z i) * κ_q ≤ E`, to which the ends translated by the heights
  converge;
* the levels run between orbits `γ 0, …, γ m = x_q` of `H'_q`, and the chain starts at the end
  orbit of the limit: the loops `t ↦ v(φ'_q(s, t))` converge to `γ 0` as `s → ∞`, pointwise in `M`
  and uniformly after applying `e`. -/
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
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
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
              ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (w i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i},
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
  have hJq := contDiffOn_and_tames_and_periodic_of_positiveEndChart hω hCW hJ hJt hJe hp₁
  -- The chains of levels along the three ends.
  obtain ⟨δ', ℓ, κ, hpos, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart hH hHs
      (fun q ↦ (hJq q).1) (fun q ↦ (hJq q).2.1) (fun q ↦ (hJq q).2.2) he he_inj hde hnd'
  refine ⟨δ, hδ, δ', ℓ, κ, hpos, fun p u E x hpC hu hfl hint hE hx hux ↦ ?_⟩
  -- The energy densities are nonnegative, so `E ≥ 0` bounds the energy measures of `S`.
  obtain ⟨-, hE0, hEl⟩ := floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le hω
    (fun k ↦ hJt _ (hpC k)) hfl hint hE
  obtain ⟨φ, hφ, hch⟩ := hlev (K := fun k ↦ K (p k)) (J := fun k ↦ J (p k))
    (fun k ↦ hKH (p k) (hpC k)) (fun k ↦ hJe (p k) (hpC k)) hu hfl hE0 hEl hx hux
  -- Along `φ`, a further subsequence `ψ` converges on `S` off the bubbling points.
  obtain ⟨ψ, hψ, p₀, hp₀, hpψ, Z, v, -, hZ, hcard, hconc, -, hv, hconv, hpt, -, hvfl, hint_v, -, -,
    -, hend⟩ := hlim (p := fun k ↦ p (φ k)) (u := fun k ↦ u (φ k)) (fun k ↦ hpC _)
      (fun k ↦ hu _) (fun k ↦ hfl _) (fun k ↦ hint _) fun k ↦ hE _
  refine ⟨φ ∘ ψ, hφ.comp hψ, p₀, hp₀, hpψ, Z, v, hZ, hcard, hconc, hv, hconv, hpt, hvfl, hint_v,
    fun q ↦ ?_⟩
  obtain ⟨m, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw, hbase⟩ := hch q hψ
  obtain ⟨y, hy, hyu, hyp⟩ := hend q
  -- The chain starts at the end orbit of `v`.
  exact ⟨m, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw,
    tendstoUniformly_and_tendsto_positiveEndChart_of_forall_eq he.continuous q hpt hy hyu hyp
      fun g hg x hx hgx ↦ hbase strictMono_id hg hx hgx⟩

end TauCeti.SmoothTwoForm.IsNondegenerate

/-! ### A bubble tree at every bubbling point of the broken limit

For fixed data whose frozen structures are smooth almost complex structures, the broken limit is
completed by the sphere bubbles at the bubbling points of `S`: every bubbling point carries a
bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`) that accounts for the mass lost there, along the
same subsequence as the limit on `S` and the chains of levels along the ends. -/

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}

/-- **Floer pairs of pants converge to a broken configuration with a bubble tree at every bubbling
point.** Let `ω` be a nondegenerate two-form on a closed smooth manifold `M`, and let `K` and
`J(z, x)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, read in real coordinates, such that,
read in the chart at every point of `M`, the structures and the Hamiltonian vector fields are `C³`
on `S × (chart target)`; the structures `J(z, ·)` are tamed by `ω`, uniformly tame with respect to
`e` and with bounded Hamiltonian vector fields over every compact subset of `S`, and every frozen
structure `J(z, ·)` is a smooth almost complex structure; and beyond the height `T₀` of every end
`q` the perturbation is `H_q(t) dt` in the end chart `φ_q` (that is, `H'_q(t) dt` in the positive
end chart `φ'_q`) and the structure is `J_q(t)` in `φ'_q`. Let every `H_q` be `C⁴` and of period
one, with every one-periodic orbit of `H_q` and of the end Hamiltonian `H'_q` nondegenerate, and
let `e : M → F` be an injective `C¹` map with injective differential into a finite-dimensional
normed space. Then there are a threshold `δ > 0` and constants `δ_q > 0`, `ℓ_q > 0` and `κ_q > 0`
for the ends with the following property.

Let `uₖ` be smooth solutions on `S` of the Floer equation of `K` for `J`, with integrable energy
density and energy at most `E` over `S`, and let every `e(uₖ(φ'_q(s, 0)))` converge to `e(x_q(0))`
as `s → ∞`, for one-periodic orbits `x_q` of `H'_q`. Then along one subsequence `φ`:

* the solutions converge, locally uniformly after applying `e` and pointwise in `M`, to a `C¹`
  solution `v` of the Floer equation on `S \ Z`, of integrable energy density, for a finite set
  `Z ⊆ S` with `#Z * δ ≤ E`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_{φ n}` over
  `B_ε(z)` converge to `m z` plus the energy of `v` over the punctured disc, and
  `∫_{S \ Z} ρ(v) + ∑ m z ≤ E`;
* every point `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the smooth structure
  `J₀ = J(z, ·)` frozen at `z`, with a mass gap `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`);
* along every end `q` there are heights `σ i n`, `i < m`, above `max T₀ 2 + 1`, escaping along the
  end and drifting apart, at which the energy of `u_(φ n) ∘ φ'_q` concentrates, with the window
  conditions of `exists_pos_forall_exists_strictMono_levels_positiveEndChart` for the constants
  `δ_q` and `ℓ_q`, and levels `w i`, Floer cylinders of `H'_q(t) dt` and `J_q(t)` of energy at most
  `E` off finite sets `Z i` with `#(Z i) * κ_q ≤ E`, to which the ends translated by the heights
  converge;
* the levels run between orbits `γ 0, …, γ m = x_q` of `H'_q`, and the chain starts at the end
  orbit of the limit: the loops `t ↦ v(φ'_q(s, t))` converge to `γ 0` as `s → ∞`, pointwise in `M`
  and uniformly after applying `e`.

The bubbling points of the levels are not given bubble trees here. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_cylindrical
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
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
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z,
          ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤ E ∧
        (∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) J₀ e η (u ∘ φ) (fun _ ↦ 0)
            (fun _ ↦ 1) z (m z)) ∧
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
              ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (w i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i},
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
  set S := thricePuncturedSphereReal
  have hS : IsOpen S := isOpen_thricePuncturedSphereReal
  -- The data as a constant family over the parameter window `{0} ⊆ ℝ`.
  have hCW : ({0} : Set ℝ) ×ˢ S ⊆ univ ×ˢ S := prod_mono (subset_univ _) subset_rfl
  have hJ' (α : M) : ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry fun (_ : ℝ) ↦ J))
      ((univ ×ˢ S) ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) fun q hq ↦ ⟨hq.1.2, hq.2⟩
  -- The limit on `S` with its bubbling masses and its end orbits.
  obtain ⟨δ, hδ, hlim⟩ :=
    hω.exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_subseq_off_finset_of_cylindrical
      (K := fun (_ : ℝ) ↦ K) (J := fun (_ : ℝ) ↦ J) (W := univ ×ˢ S) (C := {0})
      (isOpen_univ.prod hS) isCompact_singleton hCW hJ'
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α)
        fun q hq ↦ ⟨hq.1.2, hq.2⟩)
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α)
        fun q hq ↦ ⟨hq.1.2, hq.2⟩)
      (fun _ _ ↦ hJt) (fun D hD hDS ↦ (hJc D hD hDS).imp fun _ h ↦ ⟨h.1, fun _ _ ↦ h.2⟩)
      (fun D hD hDS ↦ (hB D hD hDS).imp fun _ h _ _ ↦ h) (fun _ _ ↦ hKH) hH
      (fun q ↦ (hHs q).of_le (by norm_num)) (Jq := fun q t ↦ Jq q (q.endSign * t))
      (fun _ _ q s t x hs ↦ by rw [endChart_eq_positiveEndChart]; exact hJe q s _ x hs)
      he he_inj hde hnd
  -- The chains of levels along the three ends, for the end structures of `J`.
  have hJq := contDiffOn_and_tames_and_periodic_of_positiveEndChart hω hCW hJ' (fun _ _ ↦ hJt)
    (fun _ _ ↦ hJe) (mem_singleton (0 : ℝ))
  obtain ⟨δ', ℓ, κ, hpos, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart hH hHs
      (fun q ↦ (hJq q).1) (fun q ↦ (hJq q).2.1) (fun q ↦ (hJq q).2.2) he he_inj hde hnd'
  refine ⟨δ, hδ, δ', ℓ, κ, hpos, fun u E x hu hfl hint hE hx hux ↦ ?_⟩
  -- The energy densities are nonnegative, so `E ≥ 0` bounds the energy measures of `S`.
  obtain ⟨-, hE0, hEl⟩ := floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le hω
    (fun _ ↦ hJt) hfl hint hE
  obtain ⟨φ, hφ, hch⟩ := hlev (K := fun _ ↦ K) (J := fun _ ↦ J) (fun _ ↦ hKH) (fun _ ↦ hJe) hu
    hfl hE0 hEl hx hux
  -- Along `φ`, a further subsequence `ψ` converges on `S` off the bubbling points.
  obtain ⟨ψ, hψ, -, -, -, Z, v, m, hZ, hcard, -, -, hv, hconv, hpt, -, hvfl, hint_v, hδm, hm, hmE,
    hend⟩ := hlim (p := fun _ ↦ 0) (u := fun k ↦ u (φ k)) (fun _ ↦ rfl) (fun _ ↦ hu _)
      (fun _ ↦ hfl _) (fun _ ↦ hint _) fun _ ↦ hE _
  -- One further subsequence `χ` carries a bubble tree at every bubbling point
  -- (`exists_strictMono_forall_mem_exists_isBubbleTree`); the limit, its masses and end orbits,
  -- and the chains of levels all pass to it.
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree hω
    (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hS (fun α ↦ (hJ α).of_le (by norm_num))
    (fun α ↦ (hXs α).of_le (by norm_num)) (fun α ↦ (hXt α).of_le (by norm_num)) hJt hJc hB
    (u := fun n ↦ u (φ (ψ n))) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hint _) hZ
    (fun z hz ↦ hJ₀ z (hZ hz)) hint_v hm fun z hz ↦ hδ.trans_le (hδm z hz)
  have hχt := hχ.tendsto_atTop
  refine ⟨φ ∘ ψ ∘ χ, hφ.comp (hψ.comp hχ), Z, v, m, hZ, hcard, hv, hconv.comp_tendsto hχt,
    fun y hy ↦ (hpt y hy).comp hχt, hvfl, hint_v, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχt, hmE, htree, fun q ↦ ?_⟩
  obtain ⟨mq, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw, hbase⟩ :=
    hch q (hψ.comp hχ)
  obtain ⟨y, hy, hyu, hyp⟩ := hend q
  -- The chain starts at the end orbit of `v`.
  exact ⟨mq, σ, hσ, htop, hb, hheavy, hlight, γ, Zq, w, hγm, hγ, hw,
    tendstoUniformly_and_tendsto_positiveEndChart_of_forall_eq he.continuous q
      (fun z hz ↦ (hpt z hz).comp hχt) hy hyu hyp
      fun g hg x hx hgx ↦ hbase strictMono_id hg hx hgx⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
