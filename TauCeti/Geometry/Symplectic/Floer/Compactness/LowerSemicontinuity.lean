/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
import TauCeti.Geometry.Symplectic.Floer.Compactness.CompactSet
import TauCeti.Geometry.Symplectic.Floer.Compactness.EnergyDensity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.CompactSet
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip
import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-!
# Lower semicontinuity of the Floer energy, with the masses of the bubbles

Let `uₙ` be solutions of the Floer equation in a closed manifold `M` which converge pointwise to a
map `v` off a finite set `Z`, and suppose that every `z ∈ Z` carries a mass `m z`, the limit of the
energies of the `uₙ` over small discs about `z` minus that of `v`. This file shows that no energy
is created in the limit: the energy of `v` together with the masses is at most the lower limit of
the energies of the `uₙ`. The statements read: every `a` less than the sum is eventually less than
the energy of `uₙ`. This holds for the whole sequence and without a bound on the energies, so the
estimates for several pieces of one sequence can be added.

* `TauCeti.SmoothTwoForm.IsNondegenerate.eventually_lt_setIntegral_floerEnergyDensity`: on a
  bounded open set, for families of data with converging parameters. If the energies stayed at most
  `a` along a subsequence, a further one would converge in `C¹` on compact sets off a finite set,
  by the Gromov–Floer compactness of solutions of bounded energy
  (`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset`). Its limit is `v`,
  so the energy densities converge to that of `v` locally uniformly off a finite set, and the
  statement is one on densities
  (`TauCeti.eventually_lt_setIntegral_of_frequently_tendsto_setIntegral_ball`).
* `eventually_eventually_lt_setIntegral_floerEnergyDensity_cylindrical`, in the same namespace: for
  maps of period one on the plane which solve the Floer equation of a cylinder on larger and larger
  windows, such as the translates of the ends of solutions on a punctured surface. Here all large
  finite windows `(-R, R) × [0, 1)` already carry more than `a`. The points of `Z` may lie on the
  boundary circle `t = 0` of the strip, so the energy is computed on a shifted band
  `(t₀, t₀ + 1)` which contains `Z` in its interior.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6, on the energy lost at bubbling points.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the energy of limits of Floer trajectories.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open TauCeti.Floer
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {e : M → F}

/-- **Lower semicontinuity of the Floer energy, with the masses of the bubbles.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `(Ks_p, Kt_p)` and `J_p` be Floer data
whose Hamiltonian vector fields and structures are, in the charts of `M`, `C²` jointly in the
parameter `p` and the point over an open set `W ⊇ C × D`, for compact sets `C` of parameters and
`D ⊆ ℝ × ℝ`, and let `J` be tamed by `ω` over `C × D`. Let `e : M → F` be an injective `C¹` map,
and let `uₙ` be smooth solutions, of integrable energy density, of the Floer equations at
parameters `pₙ ∈ C` with `pₙ → p₀` on an open set `Ω ⊆ D`.

Suppose that `uₙ → v` pointwise on `Ω` off a finite set `Z ⊆ Ω`, and that the points `z ∈ Z` carry
masses `m z`: for arbitrarily small `ε > 0`, the energies of the `uₙ` over `B_ε(z)` converge to
`m z` plus the energy of `v`. Then `∫_Ω ρ(v) + ∑ m z` is at most the lower limit of the energies
of the `uₙ` over `Ω`: every smaller `a` is eventually less than `∫_Ω ρ(uₙ)`.

No bound on the energies or the derivatives of the `uₙ` is assumed, and `v` is not assumed
regular. -/
theorem eventually_lt_setIntegral_floerEnergyDensity (hω : ω.IsNondegenerate)
    {Ks Kt : P → ℝ × ℝ → M → ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} {D Ω : Set (ℝ × ℝ)} (hW : IsOpen W) (hC : IsCompact C)
    (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D)
    {p : ℕ → P} {p₀ : P} (hpC : ∀ n, p n ∈ C) (hp : Tendsto p atTop (𝓝 p₀))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) Ω)
    (hfl : ∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) Ω)
    {Z : Finset (ℝ × ℝ)} (hZΩ : ↑Z ⊆ Ω) {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hlim : ∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ e (u n y)) atTop (𝓝 (e (v y))))
    (hm : ∀ z ∈ Z, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y)))
    {a : ℝ} (ha : a < (∫ y in Ω, ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y) + ∑ z ∈ Z, m z) :
    ∀ᶠ n in atTop, a < ∫ y in Ω, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hp₀ : p₀ ∈ C := hC.isClosed.mem_of_tendsto hp (.of_forall hpC)
  have hXs' (α : M) := (hXs α).continuousOn
  have hXt' (α : M) := (hXt α).continuousOn
  -- The data are uniformly tame, with bounded Hamiltonian vector fields, over `C × D`.
  obtain ⟨c, hc, B, hJc, hB⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le
    (Ks := uncurry Ks) (Kt := uncurry Kt) (J := uncurry J) (hC.prod hD) isCompact_univ
    (fun α _ ↦ (hJ α).continuousOn.mono (prod_mono hCDW subset_rfl))
    (fun α _ ↦ (hXs' α).mono (prod_mono hCDW subset_rfl))
    (fun α _ ↦ (hXt' α).mono (prod_mono hCDW subset_rfl)) (fun q hq x _ ↦ hJt q.1 hq.1 q.2 hq.2 x)
    he
  obtain ⟨_, -, hcpt⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset
      (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hW hC hD hCDW hJ hXs hXt hJt hc
      (fun p hp z hz x ↦ hJc (p, z) ⟨hp, hz⟩ x (mem_univ x))
      (fun p hp z hz x ↦ (hB (p, z) ⟨hp, hz⟩ x (mem_univ x)).1)
      fun p hp z hz x ↦ (hB (p, z) ⟨hp, hz⟩ x (mem_univ x)).2
  refine eventually_lt_setIntegral_of_frequently_tendsto_setIntegral_ball hΩ hZΩ
    (fun n y hy ↦ floerEnergyDensity_nonneg hω (hJt _ (hpC n) y (hΩD hy) _) (hfl n y hy)) hint
    (fun φ hφ A hA ↦ ?_) hm ha
  -- A subsequence of bounded energy has a further one converging in `C¹` off a finite set `Z'`.
  obtain ⟨ψ, hψ, _, -, -, Z', hZ'Ω, -, -, hbd, w, hw, hconv, hpt⟩ :=
    hcpt hΩ hΩD (fun n ↦ hpC (φ n)) (fun n ↦ (hu (φ n)).of_le (by norm_cast)) (fun n ↦ hfl (φ n))
      (fun n ↦ hint (φ n)) hA
  have hS : IsOpen (Ω \ (Z' : Set (ℝ × ℝ))) := hΩ.sdiff Z'.finite_toSet.isClosed
  have hSD : Ω \ ↑Z' ⊆ D := sdiff_subset.trans hΩD
  have hpψ : Tendsto (fun n ↦ p (φ (ψ n))) atTop (𝓝 p₀) := hp.comp (hφ.comp hψ).tendsto_atTop
  have hsub n : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u (φ (ψ n))) (Ω \ ↑Z') :=
    (hu _).mono sdiff_subset
  obtain ⟨hwC1, hdconv, -⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn_parametric hW hS
      isCompact_univ (fun α _ ↦ (hJ α).of_le one_le_two) (fun α _ ↦ (hXs α).of_le one_le_two)
      (fun α _ ↦ (hXt α).of_le one_le_two) he.continuous.continuousOn he_inj.injOn hpψ
      (fun z hz ↦ hCDW ⟨hp₀, hSD hz⟩) (fun n z hz ↦ hJt _ (hpC _) z (hSD hz))
      (fun z hz ↦ hJt _ hp₀ z (hSD hz)) hsub (fun _ ↦ mapsTo_univ _ _)
      (fun n z hz ↦ hfl _ z hz.1) hbd hw (mapsTo_univ _ _) hconv hpt
  refine ⟨ψ, hψ, Z', hZ'Ω, ?_⟩
  -- So the energy densities converge to that of the limit `w`, which is `v` off `Z ∪ Z'`.
  have hdens := tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric isCompact_univ
    (fun α _ ↦ hXs' α) (fun α _ ↦ hXt' α) he.continuous.continuousOn he_inj.injOn hS hpψ
    (fun z hz ↦ hW.mem_nhds (hCDW ⟨hp₀, hSD hz⟩)) (fun n ↦ (hsub n).mdifferentiableOn (by simp))
    (fun _ ↦ mapsTo_univ _ _) hwC1 (mapsTo_univ _ _) hconv hdconv
  have hwv : EqOn w v (Ω \ (↑Z ∪ ↑Z')) := fun y hy ↦ he_inj <| tendsto_nhds_unique
    ((he.continuous.tendsto _).comp (hpt y ⟨hy.1, fun h ↦ hy.2 (.inr h)⟩))
    ((hlim y ⟨hy.1, fun h ↦ hy.2 (.inl h)⟩).comp (hφ.comp hψ).tendsto_atTop)
  have hS' : IsOpen (Ω \ ((Z : Set (ℝ × ℝ)) ∪ ↑Z')) :=
    hΩ.sdiff (Z.finite_toSet.union Z'.finite_toSet).isClosed
  exact (hdens.mono (sdiff_subset_sdiff_right subset_union_right)).congr_right fun y hy ↦
    ω.floerEnergyDensity_congr_of_eventuallyEq _ _
      (hwv.eventuallyEq_of_mem (hS'.mem_nhds hy))

/-- A finite set in the strip `ℝ × [0, 1)` lies in a band `ℝ × (t₀, t₀ + 1)` with `t₀ < 0`, on which
the points off the set are off its translates by `(0, k)`, `k ∈ ℤ`. -/
private theorem exists_lt_zero_forall_mem_Ioo_and_fract_notMem {Z : Finset (ℝ × ℝ)}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) :
    ∃ t₀ : ℝ, (∀ z ∈ Z, z.2 ∈ Ioo t₀ (t₀ + 1)) ∧
      ∀ y : ℝ × ℝ, y.2 ∈ Ioo t₀ (t₀ + 1) → y ∉ Z → (y.1, Int.fract y.2) ∉ Z := by
  have hev : ∀ᶠ t₀ in 𝓝[<] (0 : ℝ), ∀ z ∈ Z, z.2 < t₀ + 1 :=
    (Finset.eventually_all Z).2 fun z hz ↦ nhdsWithin_le_nhds <|
      (continuous_id.add continuous_const).tendsto (0 : ℝ) |>.eventually
        (lt_mem_nhds (by simpa using (hZ hz).2.2))
  obtain ⟨t₀, hlt, ht₀⟩ := (hev.and (Ioo_mem_nhdsLT neg_one_lt_zero)).exists
  refine ⟨t₀, fun z hz ↦ ⟨ht₀.2.trans_le (hZ hz).2.1, hlt z hz⟩, fun y hy hyZ hf ↦ ?_⟩
  rcases le_or_gt 0 y.2 with h0 | h0
  · rw [Int.fract_eq_self.2 ⟨h0, by linarith [hy.2, ht₀.2]⟩] at hf
    exact hyZ hf
  · -- For `y.2 < 0` the fractional part is `y.2 + 1 > t₀ + 1`, above all points of `Z`.
    have hfr : Int.fract y.2 = y.2 + 1 := by
      rw [← Int.fract_add_one, Int.fract_eq_self.2 ⟨by linarith [hy.1, ht₀.1], by linarith⟩]
    have := hlt _ hf
    simp only [hfr] at this
    linarith [hy.1]

/-- The integrals of `f` over the windows `(-R, R) × [0, 1)` exhaust its integral over the strip. -/
private theorem tendsto_setIntegral_Ioo_prod_Ico {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (univ ×ˢ Ico 0 1)) :
    Tendsto (fun R ↦ ∫ y in Ioo (-R) R ×ˢ Ico 0 1, f y) atTop
      (𝓝 (∫ y in univ ×ˢ Ico 0 1, f y)) := by
  have hU : ⋃ R : ℝ, Ioo (-R) R ×ˢ Ico (0 : ℝ) 1 = univ ×ˢ Ico 0 1 := by
    have h : ⋃ R : ℝ, Ioo (-R) R = univ := iUnion_eq_univ_iff.2 fun s ↦
      ⟨|s| + 1, abs_lt.1 (lt_add_one |s|)⟩
    rw [← iUnion_prod_const, h]
  rw [← hU] at hf ⊢
  exact tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioo.prod measurableSet_Ico)
    (fun _ _ h ↦ prod_mono (Ioo_subset_Ioo (neg_le_neg h) h) subset_rfl) hf

/-- **Lower semicontinuity of the energy of Floer cylinders, on finite windows.** Let `H` be a `C³`
Hamiltonian of period one and `J_t` structures, `C²` in the charts of a closed manifold `M` and
tamed by the nondegenerate form `ω`, and let `e : M → F` be an injective `C¹` map. Let `wₙ` be
maps on `ℝ × ℝ` of period one in `t` which on every window `(-R, R) × ℝ` are eventually smooth
solutions of the Floer equation of `H` and `J`. Let `v`, of period one in `t` and of finite energy
over a period, be their pointwise limit off the translates by `(0, k)`, `k ∈ ℤ`, of a finite set
`Z ⊆ ℝ × [0, 1)`, and let the points `z ∈ Z` carry masses `m z`: for arbitrarily small `ε > 0`,
the energies of the `wₙ` over `B_ε(z)` converge to `m z` plus that of `v`. Then for every
`a < ∫_{ℝ × [0, 1)} ρ(v) + ∑ m z` and all large `R`, the energy of `wₙ` over `(-R, R) × [0, 1)`
eventually exceeds `a`. -/
theorem eventually_eventually_lt_setIntegral_floerEnergyDensity_cylindrical
    (hω : ω.IsNondegenerate) {H : ℝ → M → ℝ}
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {w : ℕ → ℝ × ℝ → M}
    (hw : ∀ R, ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w n) (Ioo (-R) R ×ˢ univ) ∧
      ∀ y ∈ Ioo (-R) R ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y.2 (w n y)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w n) y).toLinearMap)
    (hwper : ∀ n s t, w n (s, t + 1) = w n (s, t)) {Z : Finset (ℝ × ℝ)}
    (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1) {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hlim : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      Tendsto (fun n ↦ e (w n y)) atTop (𝓝 (e (v y))))
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v)
      (univ ×ˢ Ico 0 1))
    (hm : ∀ z ∈ Z, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w n) y) atTop
      (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y)))
    {a : ℝ} (ha : a < (∫ y in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y) + ∑ z ∈ Z, m z) :
    ∀ᶠ R in atTop, ∀ᶠ n in atTop, a < ∫ y in Ioo (-R) R ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w n) y := by
  obtain ⟨t₀, hZt, hfr⟩ := exists_lt_zero_forall_mem_Ioo_and_fract_notMem hZ
  have hdata (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 2)
      hH hJ α
  have hzero (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_zero (n := 2)
    (s := (univ : Set (ℝ × ℝ)) ×ˢ (extChartAt I α).target) ω α
  -- Densities of period one have the same integral over the bands `(t₀, t₀ + 1)` and `[0, 1)`.
  have hband {f : ℝ × ℝ → M} (hf : ∀ s t, f (s, t + 1) = f (s, t)) (R : ℝ) :
      ∫ y in Ioo (-R) R ×ˢ Ioo t₀ (t₀ + 1),
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) f y =
        ∫ y in Ioo (-R) R ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) f y := by
    rw [Measure.volume_eq_prod, ← setIntegral_prod_Ico_eq_of_periodic one_pos measurableSet_Ioo
      (ω.floerEnergyDensity_add_one_of_periodic (fun _ _ ↦ rfl) (fun _ t ↦ hHper t) hf) t₀]
    exact setIntegral_congr_set (Measure.set_prod_ae_eq .rfl Ioo_ae_eq_Ico)
  -- For large `R` the window contains `Z`, and almost all the energy of `v`.
  have hv := tendsto_setIntegral_Ioo_prod_Ico hint
  have hZR : ∀ᶠ R in atTop, ∀ z ∈ Z, z.1 ∈ Ioo (-R) R := (Finset.eventually_all Z).2 fun z _ ↦
    (eventually_gt_atTop |z.1|).mono fun R hR ↦ abs_lt.1 hR
  filter_upwards [(hv.add_const (∑ z ∈ Z, m z)).eventually (lt_mem_nhds ha), hZR] with R haR hZR
  rw [← hband hvper] at haR
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hw (R + 1))
  have hsub : Icc (-R) R ×ˢ Icc t₀ (t₀ + 1) ⊆ Ioo (-(R + 1)) (R + 1) ×ˢ (univ : Set ℝ) :=
    prod_mono (Icc_subset_Ioo (by linarith) (by linarith)) (subset_univ _)
  have hΩ : Ioo (-R) R ×ˢ Ioo t₀ (t₀ + 1) ⊆ Icc (-R) R ×ˢ Icc t₀ (t₀ + 1) :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hD : IsCompact (Icc (-R) R ×ˢ Icc t₀ (t₀ + 1)) := isCompact_Icc.prod isCompact_Icc
  have hlt := hω.eventually_lt_setIntegral_floerEnergyDensity (P := ℝ) (C := {0}) (W := univ)
    (Ks := fun _ _ _ ↦ 0) (Kt := fun _ z ↦ H z.2) (J := fun _ z ↦ J z.2) isOpen_univ
    isCompact_singleton hD (subset_univ _)
    (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hdata α).1 fun q hq ↦
      ⟨mem_univ _, hq.2⟩)
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hzero α) fun q hq ↦
      ⟨mem_univ _, hq.2⟩)
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hdata α).2 fun q hq ↦
      ⟨mem_univ _, hq.2⟩)
    (fun _ _ z _ ↦ hJt z.2) he he_inj (isOpen_Ioo.prod isOpen_Ioo) hΩ (p := fun _ ↦ 0)
    (fun _ ↦ rfl) tendsto_const_nhds (u := fun n ↦ w (n + N))
    (fun n ↦ (hN _ (Nat.le_add_left N n)).1.mono (hΩ.trans hsub))
    (fun n y hy ↦ (hN _ (Nat.le_add_left N n)).2 y (hsub (hΩ hy)))
    (fun n ↦ ((ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt
      (isOpen_Ioo.prod isOpen_univ) ((hN _ (Nat.le_add_left N n)).1.of_le (by norm_cast))
      (fun α ↦ (hzero α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
      (fun α ↦ (hdata α).2.continuousOn.mono (prod_mono (subset_univ _) subset_rfl))).mono
        hsub).integrableOn_compact hD |>.mono_set hΩ)
    (Z := Z) (fun z hz ↦ ⟨hZR z hz, hZt z hz⟩)
    (fun y hy ↦ (hlim y (hfr y hy.1.2 hy.2)).comp (tendsto_add_atTop_nat N))
    (fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp (tendsto_add_atTop_nat N)) haR
  filter_upwards [(tendsto_sub_atTop_nat N).eventually hlt, eventually_ge_atTop N] with n h hn
  rwa [Nat.sub_add_cancel hn, hband (hwper n)] at h

end TauCeti.SmoothTwoForm.IsNondegenerate
