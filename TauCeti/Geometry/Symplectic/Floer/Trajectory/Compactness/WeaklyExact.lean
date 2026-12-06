/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Bubble
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip

/-!
# Compactness of Floer cylinders in a closed weakly exact manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold. Let `H` be a Hamiltonian and `J_t` almost complex structures
tamed by `ω`, both of period one in time. A Floer cylinder is a map `u : ℝ × ℝ → M` of period one
in `t` solving `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`.

In general a sequence of Floer cylinders of bounded energy converges, along a subsequence, off a
finite set of bubbling points at which energy concentrates, and every bubbling point carries a
nonconstant pseudoholomorphic plane of finite area, the bubble (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_rescale_subseq_off_finset_translates_cylindrical`). In a weakly exact
manifold such planes are constant
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_eq_of_isWeaklyExact`), so no sphere bubbles
off. This file draws the two consequences, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

* **No energy concentration**
  (`not_forall_eventually_le_setIntegral_ball_of_isWeaklyExact`). Along Floer cylinders of energy
  at most `E₀`, energy `δ > 0` does not concentrate at any point: it is not the case that every
  disc about the point eventually carries energy at least `δ`.
* **Compactness without bubbling**
  (`exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact`). A sequence of Floer
  cylinders of energy at most `E₀` has a subsequence whose energy densities are bounded on compact
  sets and which converges in `C¹` on compact sets, on the whole cylinder, to a `C¹` Floer cylinder
  `v` of energy at most `E₀`.
* **Data independent of `s` near the ends**
  (`exists_tendstoLocallyUniformly_comp_subseq_of_ends_of_isWeaklyExact`). The same compactness
  without bubbling holds for Floer data `K = K_s ds + K_t dt`, `J(z, ·)` of period one in `t` and
  independent of `s` for `s ≤ a` and for `s ≥ b`, such as the continuation homotopies between two
  Hamiltonians. Here every bubbling point of the compactness theorem with bubbles
  (`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_translates_of_ends`)
  carries a plane, holomorphic for the structure `J(z, ·)` frozen there, whose area is at least a
  positive quantum and at most the finite mass lost there, and in a weakly exact manifold such a
  plane has area zero
  (`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`).

The energy may still escape along the ends `s → ±∞`, where the sequence breaks at periodic
orbits; the breaking of Floer cylinders on a manifold is not treated here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}

section Cylindrical

variable {H : ℝ → M → ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The energy of a Floer cylinder `u` of period one in `t` over the disc of radius `1` about any
point is at most twice its energy over the strip `ℝ × [0, 1)`. -/
private theorem setLIntegral_ball_floerEnergyDensity_le (hω : ω.IsNondegenerate)
    (hHper : Periodic H 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    {u : ℝ × ℝ → M} (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) u)
      (univ ×ˢ Ico 0 1)) {E₀ : ℝ}
    (hE : ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) u z ≤ E₀)
    (z₀ : ℝ × ℝ) :
    ∫⁻ y in ball z₀ 1, ENNReal.ofReal
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) u y) ≤ ENNReal.ofReal (2 * E₀) := by
  set f := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) u
  have hf0 (z : ℝ × ℝ) : 0 ≤ f z := floerEnergyDensity_nonneg hω (hJt _ _) (hfl z)
  have hfper (s t : ℝ) : f (s, t + 1) = f (s, t) := ω.floerEnergyDensity_add_one hHper hper s t
  -- The band of width one period above `z₀.2` carries the energy of the strip.
  have hband : IntegrableOn f (univ ×ˢ Ico z₀.2 (z₀.2 + 1)) :=
    (integrableOn_prod_Ico_iff_of_periodic one_pos hfper z₀.2).2 hint
  have hball : ball z₀ 1 ⊆ univ ×ˢ Ico (z₀.2 - 1) (z₀.2 + 1) := by
    rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
    exact Set.prod_mono (subset_univ _) Ioo_subset_Ico_self
  have hint₂ : IntegrableOn f (ball z₀ 1) :=
    (integrableOn_prod_Ico_sub_add_of_periodic hfper hband).mono_set hball
  rw [← ofReal_integral_eq_lintegral_ofReal hint₂ (Eventually.of_forall hf0)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- The disc carries at most twice the energy of one period band, which is that of the strip.
  have h2 := setIntegral_ball_le_two_mul_of_periodic (μ := volume) hf0 hfper hband z₀.1 0
  rw [Int.cast_zero, zero_mul, add_zero, Prod.mk.eta,
    setIntegral_prod_Ico_eq_of_periodic one_pos MeasurableSet.univ hfper z₀.2,
    ← Measure.volume_eq_prod] at h2
  linarith

/-- **No energy concentration along Floer cylinders in a closed weakly exact manifold.** Let `ω` be
a nondegenerate two-form on a closed manifold `M` that is weakly exact, let `H` be a `C²`
Hamiltonian of period one in time, and let `J_t(x)` be structures on the tangent spaces of `M`,
tamed by `ω` and `C¹` read in the chart at every point of `M`, with every frozen structure `J_t` a
smooth almost complex structure. Let `e : M → F` be an injective `C¹` map into a normed space, such
as the Whitney embedding. Let `uₖ : ℝ × ℝ → M` be smooth solutions of the Floer equation
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, of period one in `t`, with integrable Floer energy density
over the strip `ℝ × [0, 1)` and Floer energy over it at most `E₀`. Then energy `δ > 0` does not
concentrate at any point `z₀`: it is not the case that every disc about `z₀` eventually carries
energy at least `δ`. -/
theorem not_forall_eventually_le_setIntegral_ball_of_isWeaklyExact (hω : ω.IsNondegenerate)
    (hW : IsWeaklyExact ω.val) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀)
    (z₀ : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ¬∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ r,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u n) y := by
  intro hconc
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  -- Energy concentrating at `z₀` produces a bubble `w` at `z₀`, holomorphic for the frozen
  -- structure `J₀ = J_{t₀}`, of area at least `κ z₀ > 0`.
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_cylindrical hH hJ hJt hJ₀
      he he_inj
  obtain ⟨_, _, _, w, -, -, -, -, -, hw, hwhol, hκw, hwE⟩ := hbub hδ hu (hfl ·) hconc
  -- The area of the bubble is finite: at most twice the energy bound.
  have hAfin := ((hwE 1 one_pos).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦
    setLIntegral_ball_floerEnergyDensity_le hω hHper hJt (hper _) (hfl _) (hint _) (hE _)
      z₀))).trans_lt ENNReal.ofReal_lt_top
  -- In a weakly exact manifold the bubble has area zero, below the quantum `κ z₀`.
  rw [hω.lintegral_eval₂_eq_zero_of_isWeaklyExact hW (hJt z₀.2) (hJ₀ z₀.2) (hw.of_le (by simp))
    hwhol hAfin.ne, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hκw
  exact (hκ z₀).not_ge hκw

/-- **Compactness of Floer cylinders in a closed weakly exact manifold.** Let `ω` be a
nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over every
sphere vanishing (`TauCeti.IsWeaklyExact`). Let `H` be a `C³` Hamiltonian of period one in time,
and let `J_t(x)` be almost complex structures on the tangent spaces of `M`, of period one in `t`,
tamed by `ω` and `C²` in the charts of `M`, with every frozen structure `J_t` a smooth almost
complex structure. Let `e : M → F` be an injective `C¹` map into a normed space, such as the
Whitney embedding. Let `uₖ : ℝ × ℝ → M` be smooth solutions of the Floer equation
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, of period one in `t`, with integrable Floer energy density
over the strip `ℝ × [0, 1)` and Floer energy over it at most `E₀`. Then no bubbling occurs: there
are a subsequence `φ` and a map `v` of period one in `t` such that, along `φ`,

* the energy densities are uniformly bounded on every compact set;
* `v` is `C¹`, and the solutions converge to `v` locally uniformly after applying `e`, and
  pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation, with integrable energy density over the strip and energy at most
  `E₀`. -/
theorem exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hW : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧
      (∀ C, IsCompact C → ∃ A, ∀ n, ∀ y ∈ C,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y ≤ A) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v ∧ (∀ s t, v (s, t + 1) = v (s, t)) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop ∧
      (∀ z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v) (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y ≤ E₀ := by
  obtain ⟨δ, hδ, hcomp⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_cylindrical
      hω hH hHper hJ hJper hJt he he_inj
  obtain ⟨φ, Z, v, m, hφ, -, -, hconc, hbd, hv, hvper, hconv, hpt, hdconv, hvfl, hvint, -, -,
    hvE⟩ := hcomp hu hper hfl hint hE
  -- Energy concentrates at every point of `Z`, which weak exactness rules out.
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦
    hω.not_forall_eventually_le_setIntegral_ball_of_isWeaklyExact hW (hH.of_le (by norm_num))
      hHper (fun α ↦ (hJ α).of_le one_le_two) hJt hJ₀ he he_inj (fun k ↦ hu (φ k))
      (fun k ↦ hper (φ k)) (fun k ↦ hfl (φ k)) (fun k ↦ hint (φ k)) (fun k ↦ hE (φ k)) z hδ
      (hconc z hz)
  subst hZ
  have hG : {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ (∅ : Finset (ℝ × ℝ))} = univ := by simp
  rw [hG] at hbd hv hconv hpt hvfl
  simp only [hG, univ_inter, Finset.sum_empty, add_zero] at hdconv hvE
  exact ⟨φ, v, hφ, fun C hC ↦ hbd C hC (subset_univ C), contMDiffOn_univ.1 hv, hvper,
    tendstoLocallyUniformlyOn_univ.1 hconv, fun z ↦ hpt z (mem_univ z), hdconv,
    fun y ↦ hvfl y (mem_univ y), hvint, hvE⟩

end Cylindrical

section OfEnds

variable {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Compactness in a closed weakly exact manifold for Floer data independent of `s` near the
ends.** Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its
integral over every sphere vanishing (`TauCeti.IsWeaklyExact`). Let `K = K_s ds + K_t dt` have
`C³` components and let `J(z, x)` be almost complex structures tamed by `ω` and `C²` in the charts
of `M`, all of period one in `t` and independent of `s` for `s ≤ a` and for `s ≥ b`, as for a
continuation homotopy, with every frozen structure `J(z, ·)` a smooth almost complex structure. Let
`e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding. Let
`uₖ : ℝ × ℝ → M` be smooth solutions of the Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)`, of
period one in `t`, with integrable Floer energy density over the strip `ℝ × [0, 1)` and Floer
energy over it at most `E₀`. Then no bubbling occurs: there are a subsequence `φ` and a map `v` of
period one in `t` such that, along `φ`,

* the energy densities are uniformly bounded on every compact set;
* `v` is `C¹`, and the solutions converge to `v` locally uniformly after applying `e`, and
  pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation, with integrable energy density over the strip and energy at most
  `E₀`. -/
theorem exists_tendstoLocallyUniformly_comp_subseq_of_ends_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hW : IsWeaklyExact ω.val)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJs : ∀ z, ∃ J' : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J' x v)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {a b : ℝ}
    (hKsa : ∀ s t, s ≤ a → Ks (s, t) = Ks (a, t)) (hKta : ∀ s t, s ≤ a → Kt (s, t) = Kt (a, t))
    (hJa : ∀ s t, s ≤ a → J (s, t) = J (a, t)) (hKsb : ∀ s t, b ≤ s → Ks (s, t) = Ks (b, t))
    (hKtb : ∀ s t, b ≤ s → Kt (s, t) = Kt (b, t)) (hJb : ∀ s t, b ≤ s → J (s, t) = J (b, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧
      (∀ C, IsCompact C → ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v ∧ (∀ s t, v (s, t + 1) = v (s, t)) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop ∧
      (∀ z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v y ≤ E₀ := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨_, -, κ, hκ, hcomp⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_translates_of_ends
      hKs hKt hJ hJt hJs hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  obtain ⟨φ, Z, v, m, hφ, -, -, -, hbd, hv, hvper, hconv, hpt, hdconv, hvfl, hvint, -, -, hvE,
    hbub⟩ := hcomp hu hper hfl hint hE
  -- A bubbling point `z` would carry a bubble of area at least the quantum `κ z > 0` and at most
  -- the mass lost at `z`, but a bubble of finite area has area zero in a weakly exact manifold.
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
    rw [hω.lintegral_eval₂_eq_zero_of_isWeaklyExact hW (hJt z) (hJs z) (hw.of_le (by simp))
      hwhol (hwm.trans_lt ENNReal.ofReal_lt_top).ne, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at hκw
    exact (hκ z).not_ge hκw
  subst hZ
  have hG : {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ (∅ : Finset (ℝ × ℝ))} = univ := by simp
  rw [hG] at hbd hv hconv hpt hvfl
  simp only [hG, univ_inter, Finset.sum_empty, add_zero] at hdconv hvE
  exact ⟨φ, v, hφ, fun C hC ↦ hbd C hC (subset_univ C), contMDiffOn_univ.1 hv, hvper,
    tendstoLocallyUniformlyOn_univ.1 hconv, fun z ↦ hpt z (mem_univ z), hdconv,
    fun y ↦ hvfl y (mem_univ y), hvint, hvE⟩

end OfEnds

end TauCeti.SmoothTwoForm.IsNondegenerate
