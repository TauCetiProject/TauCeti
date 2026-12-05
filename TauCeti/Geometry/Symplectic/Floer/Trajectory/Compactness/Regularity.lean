/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Closed
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The limit of Floer cylinders in a closed manifold is a Floer cylinder of finite energy

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
let `H` be a Hamiltonian of period one in time and `J_t` almost complex structures of period one in
`t`, tamed by `ω`. A Floer cylinder is a map `u : ℝ × ℝ → M` of period one in `t` solving
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, that is, the Floer equation for the cylindrical perturbation
`K = H_t dt`; its energy is the integral of the Floer energy density `ρ(u)` over the strip
`ℝ × [0, 1)`. A sequence of Floer cylinders of energy at most `E₀` has a subsequence converging off
the translates `Z + (0, n)` of a finite set `Z` of bubbling points in the strip, locally uniformly
after an injective `C¹` map `e : M → F` into a normed space, such as the Whitney embedding. In the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, this is
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_cylindrical`.

This file proves that for smooth solutions the limit `v` is itself a Floer cylinder of finite
energy off the bubbling points, and accounts for the energy lost at them. It does so for Floer data
`K = K_s ds + K_t dt` and `J(z, x)` of period one in `t` and independent of `s` for `s ≤ a` and for
`s ≥ b`, the data of the compactness theorem
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends`
(`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends`).
Such data include the continuation homotopies between two Floer data, whose solutions are the
continuation cylinders of `TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Regularity`.
For the cylindrical data `K = H_t dt` and `J_t` of Floer cylinders, in the same namespace:

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_cylindrical`:
  the limit `v` is `C¹` off the translates of `Z`, solves the Floer equation there, and the
  solutions converge to it in `C¹`: in the chart at every point of `M`, the derivatives of the
  coordinate expressions converge locally uniformly where `v` lies in the chart source.
* The energy of the limit,
  `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_cylindrical`:
  along a further subsequence every bubbling point `z ∈ Z` carries a mass `m z ≥ δ`, the limit of
  the energies of small discs about `z` minus the energy of `v` over the punctured disc, and
  `∫_{ℝ × [0, 1)} ρ(v) + ∑ m z ≤ E₀`. So `v` has finite energy, at most `E₀ - #Z * δ`.

The `C¹` statement is the case `σₖ = -k` of its counterpart on half-cylinders below, which applies
the `C¹` convergence theorem for Floer solutions on varying domains,
`contMDiffOn_and_isComplexLinearMap_of_eventually_subset` in the same namespace, on the open set
of points off the translates of `Z` (`TauCeti.isOpen_setOf_fract_snd_notMem`), where the
compactness theorem bounds the energy densities on compact sets. The energy densities then converge
off the translates of `Z`
(`TauCeti.SmoothTwoForm.tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo`), and the energy
accounting on the cylinder
(`TauCeti.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_periodic`)
gives the masses, the energy densities having period one in `t`
(`TauCeti.SmoothTwoForm.floerEnergyDensity_add_one_of_periodic`). These are the inputs of Floer
breaking along the ends of the limit and of the bubbles at the points of `Z`, which are not treated
here.

The same holds for smooth maps which solve the Floer equation only on half-cylinders `s ≥ σₖ` with
`σₖ → -∞`, with energy at most `E₀` over the half-strips `[σₖ, ∞) × [0, 1)`
(`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends_Ici`):
the limit is a `C¹` solution off the translates of `Z`, and its energy over the strip is at most
`E₀`. Every point has a neighbourhood which lies in all but finitely many of the half-cylinders,
so the `C¹` convergence theorem for solutions on varying domains applies, and the energy bound is
Fatou's lemma along the half-strips. Such sequences are the pieces of a broken limit read in
coordinates moving along an end, such as the translated ends of PSS planes in
`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Breaking`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}

section OfEnds

variable {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-! ### Solutions on half-cylinders

The solutions need only solve the Floer equation on half-cylinders `s ≥ σₖ` with `σₖ → -∞`, as
in `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Ici`.
Every point of the cylinder then has a neighbourhood which lies in all but finitely many of the
half-cylinders, so the `C¹` convergence theorem for solutions on varying domains
(`contMDiffOn_and_isComplexLinearMap_of_eventually_subset`) applies, and the energy of the limit is
bounded by Fatou's lemma along the half-strips. -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The energy of a limit of Floer solutions on half-cylinders.** Let `uₙ` solve the Floer
equation on the half-cylinders `s ≥ σₙ`, with `σₙ → -∞`, with integrable energy densities and
energy at most `E₀` over the half-strips `[σₙ, ∞) × [0, 1)`. If the energy densities of the `uₙ`
converge to that of a map `v` off the translates `Z + (0, n)` of a finite set `Z`, then the energy
density of `v` is integrable over the strip `ℝ × [0, 1)` with integral at most `E₀`. This is
Fatou's lemma along the half-strips, `TauCeti.integrableOn_and_setIntegral_le_of_tendsto`. -/
private theorem integrableOn_and_setIntegral_floerEnergyDensity_le_of_Ici
    (hω : ω.IsNondegenerate) (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop atBot) {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    {Z : Finset (ℝ × ℝ)} {E₀ : ℝ}
    (hfl : ∀ k z, σ k ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u k z)) (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (Ici (σ k) ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in Ici (σ k) ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀)
    (hlim : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      Tendsto (fun n ↦ ω.floerEnergyDensity Ks Kt (u n) y) atTop
        (𝓝 (ω.floerEnergyDensity Ks Kt v y))) :
    IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v y ≤ E₀ := by
  have : NullSingletonClass (volume : Measure (ℝ × ℝ)) := Measure.prod.instNullSingletonClass_fst
  have hm (k : ℕ) : MeasurableSet (Ici (σ k) ×ˢ Ico (0 : ℝ) 1) :=
    measurableSet_Ici.prod measurableSet_Ico
  have hZ : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), y ∉ (Z : Set (ℝ × ℝ)) :=
    measure_eq_zero_iff_ae_notMem.1 (Z.finite_toSet.measure_zero _)
  -- Off `Z`, every point of the strip lies in all but finitely many of the half-strips, and the
  -- densities converge to the density of `v` there.
  refine TauCeti.integrableOn_and_setIntegral_le_of_tendsto (l := atTop) (.of_forall hm)
    (.of_forall hint) (.of_forall fun k ↦ ae_restrict_of_forall_mem (hm k) fun y hy ↦
      floerEnergyDensity_nonneg hω (hJt _ _) (hfl k y (mem_Ici.1 hy.1)))
    (.of_forall hE) ((ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ico)).2
      (hZ.mono fun y hy hyT ↦ ?_))
  have hyG : (y.1, Int.fract y.2) ∉ Z := by rwa [Int.fract_eq_self.2 hyT.2]
  exact ⟨(hσ.eventually (eventually_le_atBot y.1)).mono fun k hk ↦ ⟨mem_Ici.2 hk, hyT.2⟩,
    hlim y hyG⟩

/-- **Floer solutions on half-cylinders with data independent of `s` near the ends converge in
`C¹` off finitely many bubbling points, to a solution of finite energy.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M`. Let `K = K_s ds + K_t dt` have `C³`
components and let `J(z, x)` be almost complex structures tamed by `ω` and `C²` in the charts of
`M`, all of period one in `t` and independent of `s` for `s ≤ a` and for `s ≥ b`. Let `e : M → F`
be an injective `C¹` map into a normed space, such as the Whitney embedding. There is a threshold
`δ > 0` with the following property. Let `σₖ → -∞`, and let `uₖ : ℝ × ℝ → M` be smooth maps of
period one in `t` which solve the Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)` on the
half-cylinders `s ≥ σₖ`, with integrable Floer energy density over the half-strips
`[σₖ, ∞) × [0, 1)` and Floer energy over them at most `E₀`. Then there are a subsequence `φ`, a
finite set `Z` in the strip with `#Z * δ ≤ E₀`, and a map `v` of period one in `t` such that, along
`φ`, writing `G` for the complement of the translates `Z + (0, n)` of `Z`,

* every disc about a point of `Z` eventually carries Floer energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `G`;
* `v` is `C¹` on `G`, and the solutions converge to `v` on `G`, locally uniformly after applying
  `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `(dv - X_K)^{0,1} = 0` for `J(z, v)` on `G`;
* the energy density of `v` is integrable over the strip `ℝ × [0, 1)`, with integral at most
  `E₀`.

Such sequences arise when a piece of a broken limit is read in coordinates that move along an
end, such as the translated ends of PSS planes. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends_Ici
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {a b : ℝ}
    (hKsa : ∀ s t, s ≤ a → Ks (s, t) = Ks (a, t)) (hKta : ∀ s t, s ≤ a → Kt (s, t) = Kt (a, t))
    (hJa : ∀ s t, s ≤ a → J (s, t) = J (a, t)) (hKsb : ∀ s t, b ≤ s → Ks (s, t) = Ks (b, t))
    (hKtb : ∀ s t, b ≤ s → Kt (s, t) = Kt (b, t)) (hJb : ∀ s t, b ≤ s → J (s, t) = J (b, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃σ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto σ atTop atBot →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, σ k ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (Ici (σ k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici (σ k) ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v y ≤ E₀ := by
  obtain ⟨δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Ici
      hKs hKt hJ hJt hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun σ u E₀ hσ hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hvper, hconv, hpt⟩ :=
    h0 hσ (fun k ↦ (hu k).of_le (by norm_cast)) hper hfl hint hE
  have hσφ := hσ.comp hφ.tendsto_atTop
  have hG := isOpen_setOf_fract_snd_notMem Z
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry K))
      (α : M) : ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α K)
        (univ ×ˢ (extChartAt I α).target) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (fun _ _ _ ↦ hK.contMDiffAt) α
  have hπ (α : M) : MapsTo (fun q : (ℝ × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ : Set (ℝ × (ℝ × ℝ))) ×ˢ (extChartAt I α).target) (univ ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨mem_univ _, hq.2⟩
  -- Every point has a neighbourhood which eventually lies in the half-cylinders `s ≥ σ (φ n)`, so
  -- the `C¹` convergence theorem on varying domains applies, over a constant parameter.
  obtain ⟨hvC1, hdconv, hvfl⟩ := hω.contMDiffOn_and_isComplexLinearMap_of_eventually_subset
    (J := fun (_ : ℝ) ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) hG isCompact_univ isOpen_univ
    (fun α _ ↦ Floer.contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hπ α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hX hKs α) (hπ α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hX hKt α) (hπ α))
    he.continuous.continuousOn he_inj.injOn (p := fun _ ↦ 0) tendsto_const_nhds
    (Ω := fun n ↦ Ici (σ (φ n)) ×ˢ univ)
    (fun y _ ↦ ⟨Ioi (y.1 - 1) ×ˢ univ,
      (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨mem_Ioi.2 (sub_one_lt _), mem_univ _⟩,
      (hσφ.eventually (eventually_le_atBot (y.1 - 1))).mono fun n hn z hz ↦
        ⟨mem_Ici.2 (hn.trans (mem_Ioi.1 hz.1).le), mem_univ _⟩⟩)
    (fun _ _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (fun _ z _ ↦ hJt z) (fun z _ ↦ hJt z)
    (fun n ↦ (hu (φ n)).contMDiffOn) (fun _ ↦ mapsTo_univ _ _)
    (fun n z hz ↦ hfl (φ n) z (mem_Ici.1 hz.1))
    (fun y hy ↦ by
      obtain ⟨r, hr, hrG⟩ := nhds_basis_closedBall.mem_iff.1 (hG.mem_nhds hy)
      obtain ⟨A, hA⟩ := hbd _ (isCompact_closedBall y r) hrG
      exact ⟨_, closedBall_mem_nhds y hr, A, .of_forall hA⟩)
    hv (mapsTo_univ _ _) hconv hpt
  -- Off the translates of `Z` the energy densities converge to that of `v`.
  have hdens := tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo (U := univ) isCompact_univ
    (fun α _ ↦ (hX hKs α).continuousOn) (fun α _ ↦ (hX hKt α).continuousOn)
    he.continuous.continuousOn he_inj.injOn hG (subset_univ _)
    (fun n ↦ ((hu (φ n)).mdifferentiable (by simp)).mdifferentiableOn)
    (fun _ ↦ mapsTo_univ _ _) hvC1 (mapsTo_univ _ _) hconv hdconv
  obtain ⟨hvint, hvE⟩ := integrableOn_and_setIntegral_floerEnergyDensity_le_of_Ici hω hJt hσφ
    (fun k ↦ hfl (φ k)) (fun k ↦ hint (φ k)) (fun k ↦ hE (φ k)) fun y hy ↦ hdens.tendsto_at hy
  exact ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hvC1, hvper, hconv, hpt,
    fun α ↦ hdconv α (mem_univ α), hvfl, hvint, hvE⟩

/-! ### Solutions on the whole cylinder

Solutions on the whole cylinder are the case `σₖ = -k` of solutions on half-cylinders. -/

/-- **Floer cylinders in a closed manifold with data independent of `s` near the ends converge in
`C¹` off finitely many bubbling points.** Let `ω` be a nondegenerate two-form on a compact
boundaryless manifold `M`. Let `K = K_s ds + K_t dt` have `C³` components and let `J(z, x)` be
almost complex structures tamed by `ω` and `C²` in the charts of `M`, all of period one in `t` and
independent of `s` for `s ≤ a` and for `s ≥ b`, as for a continuation homotopy. Let `e : M → F` be
an injective `C¹` map into a normed space, such as the Whitney embedding. There is a threshold
`δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be smooth solutions of the Floer
equation `(du - X_K)^{0,1} = 0` for `J(z, u)`, of period one in `t`, with integrable Floer energy
density over the strip `ℝ × [0, 1)` and Floer energy over it at most `E₀`. Then there are a
subsequence `φ`, a finite set `Z` in the strip with `#Z * δ ≤ E₀`, and a map `v` of period one in
`t` such that, along `φ`, writing `G` for the complement of the translates `Z + (0, n)` of `Z`,

* every disc about a point of `Z` eventually carries Floer energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `G`;
* `v` is `C¹` on `G`, and the solutions converge to `v` on `G`, locally uniformly after applying
  `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `(dv - X_K)^{0,1} = 0` for `J(z, v)` on `G`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {a b : ℝ}
    (hKsa : ∀ s t, s ≤ a → Ks (s, t) = Ks (a, t)) (hKta : ∀ s t, s ≤ a → Kt (s, t) = Kt (a, t))
    (hJa : ∀ s t, s ≤ a → J (s, t) = J (a, t)) (hKsb : ∀ s t, b ≤ s → Ks (s, t) = Ks (b, t))
    (hKtb : ∀ s t, b ≤ s → Kt (s, t) = Kt (b, t)) (hJb : ∀ s t, b ≤ s → J (s, t) = J (b, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv Ks Kt v y).toLinearMap := by
  obtain ⟨δ, hδ, h1⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends_Ici
      hKs hKt hJ hJt hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun u E₀ hu hper hfl hint hE ↦ ?_⟩
  -- The solutions solve the Floer equation on the half-cylinders `s ≥ -k`, with energy at most
  -- `E₀` over the half-strips, since the energy densities are nonnegative.
  have hsub (k : ℕ) : Ici (-(k : ℝ)) ×ˢ Ico (0 : ℝ) 1 ⊆ univ ×ˢ Ico 0 1 :=
    prod_mono (subset_univ _) subset_rfl
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hvC1, hvper, hconv, hpt, hdconv, hvfl, -, -⟩ :=
    h1 (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) hu hper (fun k z _ ↦ hfl k z)
      (fun k ↦ (hint k).mono_set (hsub k)) fun k ↦ (setIntegral_mono_set (hint k)
        (.of_forall fun z ↦ floerEnergyDensity_nonneg hω (hJt z _) (hfl k z))
        (hsub k).eventuallySubset).trans (hE k)
  exact ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hvC1, hvper, hconv, hpt, hdconv, hvfl⟩

/-- **The energy of the limit of Floer cylinders with data independent of `s` near the ends, and of
its bubbling points.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends`, there is
a threshold `δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be smooth solutions of the
Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)`, of period one in `t`, with integrable Floer
energy density over the strip `ℝ × [0, 1)` and Floer energy over it at most `E₀`. Then there are a
subsequence `φ`, a finite set `Z` in the strip with `#Z * δ ≤ E₀`, a map `v` of period one in `t`
and masses `m` such that, along `φ`, writing `G` for the complement of the translates `Z + (0, n)`
of `Z`, the conclusions of that theorem hold, and

* the energy density of `v` is integrable over the strip;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the energy of `u_{φ n}`
  over the disc `B_ε(z)` converges to `m z` plus the energy of `v` over the punctured disc;
* the energy of `v` over the strip and the masses together are at most `E₀`.

In particular the limit `v` is a solution of finite energy, at most `E₀ - #Z * δ`, off the
translates of the bubbling points. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {a b : ℝ}
    (hKsa : ∀ s t, s ≤ a → Ks (s, t) = Ks (a, t)) (hKta : ∀ s t, s ≤ a → Kt (s, t) = Kt (a, t))
    (hJa : ∀ s t, s ≤ a → J (s, t) = J (a, t)) (hKsb : ∀ s t, b ≤ s → Ks (s, t) = Ks (b, t))
    (hKtb : ∀ s t, b ≤ s → Kt (s, t) = Kt (b, t)) (hJb : ∀ s t, b ≤ s → J (s, t) = J (b, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity Ks Kt (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ E₀ := by
  obtain ⟨δ, hδ, h1⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends hKs
      hKt hJ hJt hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun u E₀ hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hvper, hconv, hpt, hdconv, hvfl⟩ :=
    h1 hu hper hfl hint hE
  -- Off the translates of `Z` the energy densities converge to that of `v`.
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry K))
      (α : M) : ContinuousOn (ω.hamiltonianVectorFieldInChartAt α K)
        (univ ×ˢ (extChartAt I α).target) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (fun _ _ _ ↦ hK.contMDiffAt)
      α).continuousOn
  have hdens := tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo (U := univ) isCompact_univ
    (fun α _ ↦ hX hKs α) (fun α _ ↦ hX hKt α) he.continuous.continuousOn he_inj.injOn
    (isOpen_setOf_fract_snd_notMem Z) (subset_univ _)
    (fun n ↦ ((hu (φ n)).mdifferentiable (by simp)).mdifferentiableOn)
    (fun _ ↦ mapsTo_univ _ _) hv (mapsTo_univ _ _) hconv fun α _ ↦ hdconv α
  -- The energy densities are nonnegative and of period one in `t`, so the energy is accounted
  -- for on the cylinder.
  obtain ⟨ψ, m, hψ, hvint, hδm, hm, hmE⟩ :=
    exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_periodic hZ
      (fun k y ↦ floerEnergyDensity_nonneg hω (hJt _ _) (hfl _ _))
      (fun k ↦ ω.floerEnergyDensity_add_one_of_periodic hKsper hKtper (hper (φ k)))
      (ω.floerEnergyDensity_add_one_of_periodic hKsper hKtper hvper) (fun k ↦ hint (φ k))
      (fun k ↦ hE (φ k)) hdens hconc
  exact ⟨φ ∘ ψ, Z, v, m, hφ.comp hψ, hZ, hcard,
    fun z hz ε hε ↦ hψ.tendsto_atTop.eventually (hconc z hz ε hε),
    fun C hC hCZ ↦ (hbd C hC hCZ).imp fun _ h n ↦ h (ψ n), hv, hvper,
    hconv.comp_tendsto hψ.tendsto_atTop, fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hψ.tendsto_atTop, hvfl, hvint, hδm, hm, hmE⟩

end OfEnds

section Cylindrical

variable {H : ℝ → M → ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Floer cylinders in a closed manifold converge in `C¹` off finitely many bubbling points, to a
Floer cylinder.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, let
`H` be a `C³` Hamiltonian of period one in time, and let `J_t(x)` be almost complex structures on
the tangent spaces of `M`, of period one in `t`, tamed by `ω` and `C²` in the charts of `M`. Let
`e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding. There is a
threshold `δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be smooth solutions of the
Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, of period one in `t`, with integrable Floer
energy density over the strip `ℝ × [0, 1)` and Floer energy over it at most `E₀`. Then there are a
subsequence `φ`, a finite set `Z` in the strip with `#Z * δ ≤ E₀`, and a map `v` of period one in
`t` such that, along `φ`, writing `G` for the complement of the translates `Z + (0, n)` of `Z`,

* every disc about a point of `Z` eventually carries Floer energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `G`;
* `v` is `C¹` on `G`, and the solutions converge to `v` on `G`, locally uniformly after applying
  `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `∂ₛv + J_t(v) (∂ₜv - X_{H_t}(v)) = 0` on `G`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap :=
  hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_of_ends
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2) contMDiff_const
    (hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 2) hH hJ α).1) (fun z ↦ hJt z.2) (fun _ _ ↦ rfl) (fun _ t ↦ hHper t) (fun _ t ↦ hJper t)
    (a := 0) (b := 0) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) he he_inj

/-- **The energy of the limit of Floer cylinders in a closed manifold, and of its bubbling
points.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_translates_cylindrical`, there
is a threshold `δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be smooth solutions of the
Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, of period one in `t`, with integrable Floer
energy density over the strip `ℝ × [0, 1)` and Floer energy over it at most `E₀`. Then there are a
subsequence `φ`, a finite set `Z` in the strip with `#Z * δ ≤ E₀`, a map `v` of period one in `t`
and masses `m` such that, along `φ`, writing `G` for the complement of the translates `Z + (0, n)`
of `Z`, the conclusions of that theorem hold, and

* the energy density of `v` is integrable over the strip;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the energy of `u_{φ n}`
  over the disc `B_ε(z)` converges to `m z` plus the energy of `v` over the punctured disc;
* the energy of `v` over the strip and the masses together are at most `E₀`.

In particular the limit `v` is a Floer cylinder of finite energy, at most `E₀ - #Z * δ`, off the
translates of the bubbling points. -/
theorem
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v)
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y) +
          ∑ z ∈ Z, m z ≤ E₀ :=
  hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2) contMDiff_const
    (hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 2) hH hJ α).1) (fun z ↦ hJt z.2) (fun _ _ ↦ rfl) (fun _ t ↦ hHper t) (fun _ t ↦ hJper t)
    (a := 0) (b := 0) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) he he_inj

end Cylindrical

end TauCeti.SmoothTwoForm.IsNondegenerate
