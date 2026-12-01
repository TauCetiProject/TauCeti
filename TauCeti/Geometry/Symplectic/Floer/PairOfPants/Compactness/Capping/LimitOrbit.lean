/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Regularity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold

/-!
# The limit of the capping family breaks off a periodic orbit at each end

The pair-of-pants product is unital on the right because gluing the negative PSS plane of `H_1`
into the input at `1` of the pair of pants `S = ℂ ∖ {0, 1}` gives a cylinder whose counts compare
with continuation maps. The comparison runs along the capping family: the perturbations
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_1) H 1 L` on the capped plane
`S₀ = ℂ ∖ {0}`, where `1` is an ordinary point. These domains have two ends, the input end at `0`
and the output end at `∞`, and beyond the height `L` of each of them `K_L` is the cylindrical
datum `H_q(t) dt` (`TauCeti.Floer.plumbedPerturbation_single_inf_eq_smul_endAngularForm`).

In a closed manifold, a sequence of solutions of the family with bounded change of capped action
has a subsequence converging in `C¹` off a finite set `Z` of bubbling points to a solution `v` of
the limit datum `K_{L₀}` of finite energy on `S₀ \ Z`
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_ne_zero`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate` like every theorem of this file). This file
shows that such a limit breaks off a one-periodic orbit at each of its two ends.

* `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_capping_off_finset`: let `v` be
  a `C¹` solution of the Floer equation for `K_L`, `L > 2`, on `S₀ \ Z` with `Z` finite, of finite
  energy there, for structures `J(z, x)` that are uniformly tame on compact subsets of `S₀` and
  equal to end structures `J_q(t, x)` beyond a height `T₀` of the end `q ∈ {0, ∞}`. Then there are
  a one-periodic orbit `y` of `H_q` and `s_n → ∞` such that the end loops `t ↦ v(φ_q(±s_n, t))`
  converge to `y`, pointwise in `M` and uniformly after an injective immersion `e : M → F`.
* `exists_pos_forall_tendsto_exists_mem_periodicSolutions_endChart_off_finset_capping_ne_zero`:
  along the subsequence of the energy theorem above, the limit has such an orbit at each of its
  two ends, together with all the conclusions of that theorem.

Beyond the heights of the points of `Z`, the end `q` lies in `S₀ \ Z`, and there the end
structures are those of one circle of the end, a compact subset of `S₀`, because the end chart has
period one in `t`; so they are uniformly tame. The end theorem for Floer solutions on an open set
containing an end of the pair of pants,
`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen`, then applies.

The orbits are reached along sequences of heights: the convergence of the end loops along the
whole end, the Floer cylinders breaking off between the solutions and their limit along the ends,
the bubbles at the points of `Z` and the long-neck end `L → ∞` are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  periodic orbits.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Hb : Puncture → ℝ → M → ℝ} {e : M → F}

section Solution

variable [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- **A finite-energy solution of the capping datum off finitely many points breaks off an orbit
at each end.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `K_L` be the
datum obtained by plumbing the negative plane with Hamiltonian `Hb 1` into the input end at `1` of
the pair of pants with Hamiltonians `Hb`, along a neck of length `L > 2`, on the capped plane
`S₀ = ℂ ∖ {0}` (in real coordinates). Let `Z` be a finite set, and let `v` be `C¹` on `S₀ \ Z`,
solving the Floer equation `(dv - X_{K_L})^{0,1} = 0` there for structures `J(z, v)`, with finite
energy over `S₀ \ Z`. Suppose that the structures `J(z, x)` are uniformly tame with respect to an
injective `C¹` immersion `e : M → F` over every compact subset of `S₀`, and that on an end
`q ≠ 1` of the pair of pants, that is at the input `0` or at the output `∞`, they are end
structures `J_q(t, x)` beyond a height `T₀`. If `Hb q` is `1`-periodic and `C¹`, then there are a
`1`-periodic orbit `y` of the Hamiltonian vector field of `Hb q` and `s_n → ∞` such that the loops
`t ↦ v(φ_q(±s_n, t))`, with the sign of the end, converge to `y`, pointwise in `M` and uniformly
after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_capping_off_finset
    (hω : ω.IsNondegenerate) {q : Puncture} (hq : q ≠ one) (hH : Periodic (Hb q) 1)
    (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (Hb q))) {L : ℝ} (hL : 2 < L)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 0) → ∃ κ > 0, ∀ z ∈ D,
      ∀ x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    {T₀ : ℝ} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x)
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z))
    (hfloer : ∀ y ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
            (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap)
    (hE : ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart q (q.endSign * σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart q (q.endSign * σ n, t))) atTop (𝓝 (y t)) := by
  -- Beyond the height `L` of the end `q ≠ 1`, the capping datum is `Hb q (t) dt`.
  have hKH : ∀ w x, L ≤ q.endSign * (q.endCoord w).re →
      plumbedPerturbation (Pi.single inf (Hb one)) Hb one L w x =
        Hb q (q.endCoord w).im x • q.endAngularForm w := fun w x hw ↦ by
    rw [plumbedPerturbation_single_inf_eq_smul_endAngularForm (by decide) hL q hw x,
      update_of_ne hq]
  -- The end structures are those of the circle `s = max T₀ 0` of the end, a compact subset of
  -- `S₀` since the end chart has period one in `t`, so they are uniformly tame.
  set f : ℝ → ℝ × ℝ := fun t ↦ endChart q (q.endSign * max T₀ 0, t)
  have hf : Periodic f 1 := fun t ↦ endChart_add_one q _ t
  obtain ⟨c, hc, hJf⟩ := hJc _ (hf.compact_of_continuous one_ne_zero
    ((contDiff_endChart q 0).continuous.comp (continuous_const.prodMk continuous_id))) <| by
      rintro _ ⟨t, rfl⟩
      exact (mem_thricePuncturedSphereReal_iff.1
        (endChart_mem_thricePuncturedSphereReal (z := (q.endSign * max T₀ 0, t)) (by simp))).1
  -- Beyond the heights of `max T₀ 0` and of the points of `Z`, the end `q` lies in `S \ Z`.
  obtain ⟨b, hb⟩ := (Z.finite_toSet.image fun z ↦ (positiveEndCoord q z).1).bddAbove
  set a := max (max T₀ 0) b
  set U := (thricePuncturedSphereReal \ ↑Z) ∩ (fun z ↦ (positiveEndCoord q z).1) ⁻¹' Ioi a
  have hUS : U ⊆ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z := fun z hz ↦
    ⟨(mem_thricePuncturedSphereReal_iff.1 hz.1.1).1, hz.1.2⟩
  have hU : IsOpen U :=
    ContinuousOn.isOpen_inter_preimage (fun z hz ↦ (continuousAt_fst_positiveEndCoord q
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz.1) q)).continuousWithinAt)
      (isOpen_thricePuncturedSphereReal.sdiff Z.finite_toSet.isClosed) isOpen_Ioi
  have haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U := fun ζ hζ ↦ by
    have hζ' := fst_positiveEndCoord_positiveEndChart q ζ
    refine ⟨⟨positiveEndChart_mem_thricePuncturedSphereReal
      (((le_max_right T₀ 0).trans (le_max_left _ b)).trans_lt hζ), fun hZ ↦ ?_⟩, ?_⟩
    · have := hb ⟨_, hZ, rfl⟩
      simp only [hζ'] at this
      linarith [le_max_right (max T₀ 0) b]
    · simpa only [mem_preimage, mem_Ioi, hζ'] using hζ
  -- On that part of the end the structures are the end structures, so they are uniformly tame.
  have hJU : ∀ z ∈ U, ∀ w, c * ‖mvfderiv I e (v z) w‖ ^ 2 ≤
      hω.symplecticFormAt (v z) w (J z (v z) w) := fun z hz w ↦ by
    have ha : max T₀ 0 < (positiveEndCoord q z).1 := (le_max_left _ b).trans_lt hz.2
    have h := hJe _ (q.endSign * (positiveEndCoord q z).2) (v z)
      ((le_max_left T₀ 0).trans ha.le)
    rw [← positiveEndChart_mk, Prod.mk.eta,
      positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord
        ((le_max_right T₀ 0).trans_lt ha), ← hJe _ _ (v z) (le_max_left T₀ 0)] at h
    rw [h]
    exact hJf _ ⟨_, rfl⟩ (v z) w
  obtain ⟨y, hy, -, h⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen q hKH hH hHs he
      isCompact_univ he_inj.injOn (fun p _ ↦ hde p) hU (hv.mono hUS) (fun _ _ ↦ mem_univ _)
      (fun z ↦ J z (v z)) hc hJU (fun z hz ↦ hfloer z (hUS hz))
      (ne_top_of_le_ne_top hE (lintegral_mono_set hUS)) haU
  exact ⟨y, hy, h⟩

end Solution

section Limit

variable [I.Boundaryless] [IsManifold I ⊤ M] {ω : SmoothTwoForm I M}

/-- **The limit of the capping family breaks off a periodic orbit at each end.** Under the
hypotheses of the energy theorem
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_ne_zero`, with
`e : M → F` moreover an immersion into a finite-dimensional space, there is a threshold
`δ > 0` with the following property. Let `uₖ` be smooth solutions of the capping family on the
capped plane `S₀ = ℂ ∖ {0}`, for neck lengths `Lₖ` in the compact window `C ⊆ (4, ∞)`, whose loops
in the coordinates of the end at `0` converge to `x₀ₖ` as `s → ∞` and to `x_infₖ` as `s → -∞`, with
integrable energy, area and curvature densities in these coordinates and change of capped action
at most `A`. Then there are a subsequence `φ`, a limit `L₀ ∈ C` of the neck lengths, a finite set
`Z ⊆ S₀`, a map `v` and masses `m` with all the conclusions of that theorem: `v` is a `C¹` solution
for `K_{L₀}` on `S₀ \ Z` of finite energy, the solutions converge to it in `C¹` there, and the
energy splits between `v` and masses `m z ≥ δ` at the points of `Z`. Moreover, at each end `q ≠ 1`
of the pair of pants, the input `0` and the output `∞`, there are a `1`-periodic orbit `y` of the
Hamiltonian vector field of `Hb q` and `s_n → ∞` such that the loops `t ↦ v(φ_q(±s_n, t))`, with
the sign of the end, converge to `y`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_pos_forall_tendsto_exists_mem_periodicSolutions_endChart_off_finset_capping_ne_zero
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₄ : C ⊆ Ioi 4) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 0} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 → ∀ x,
      (hω.symplecticFormAt x).Tames (J L z x))
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 0) → ∃ κ > 0, ∀ L ∈ C,
      ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J L z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) :
    ∃ δ > 0, ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₀ x_inf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, L k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 0}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 0 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atTop (𝓝 (x₀ k t))) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atBot (𝓝 (x_inf k t))) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (cappedCylinderComponent Hb (L k) 1)
        (cappedCylinderComponent Hb (L k) Complex.I) (u k ∘ endChart zero)) (univ ×ˢ Icc 0 1)) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ))
        (univ ×ˢ Icc 0 1)) →
      (∀ k, IntegrableOn (fun z ↦ ω.hamiltonianCurvature (cappedCylinderComponent Hb (L k) 1)
        (cappedCylinderComponent Hb (L k) Complex.I) z ((u k ∘ endChart zero) z))
        (univ ×ˢ Icc 0 1)) →
      (∀ k, (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x₀ k t)) - (∫ t in 0..1, Hb inf t (x_inf k t)) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L₀ ∈ C, Tendsto (fun n ↦ L (φ n)) atTop (𝓝 L₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 0} ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ {z | equivRealProdCLM.symm z ≠ 0}, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J L₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
                (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
                (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x Complex.I) v)
          ({z | equivRealProdCLM.symm z ≠ 0} \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
              (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
              (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        ((∫ y in {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤
          A + Bb one + ∑ r, Bb r) ∧
        ∀ q ≠ one, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
          ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (endChart q (q.endSign * σ n, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun n ↦ v (endChart q (q.endSign * σ n, t))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_ne_zero hHb
      hHbs hBb hW hC hC₄ hCW hJ hJt hJc hJe he he_inj
  refine ⟨δ, hδ, fun L u x₀ x_inf A hLC hu hfl hx₀ hx_inf hE hAr hR hA ↦ ?_⟩
  obtain ⟨φ, hφ, L₀, hL₀, hLφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδm, hm,
    hmE⟩ := h0 hLC hu hfl hx₀ hx_inf hE hAr hR hA
  refine ⟨φ, hφ, L₀, hL₀, hLφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδm, hm,
    hmE, fun q hq ↦ ?_⟩
  -- The limit structures `J_{L₀}` are uniformly tame on compact subsets of `S₀` and cylindrical
  -- on the ends, and the limit has finite energy on `S₀ \ Z`.
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_capping_off_finset hq
    (hHb q) ((hHbs q).of_le (by norm_num)) ((by norm_num : (2 : ℝ) < 4).trans (hC₄ hL₀)) he
    he_inj hde (fun D hD hD₀ ↦ (hJc D hD hD₀).imp fun _ hκ ↦ ⟨hκ.1, hκ.2 L₀ hL₀⟩)
    (hJe L₀ hL₀ q) hv hvfl hint.setLIntegral_lt_top.ne

end Limit

end TauCeti.SmoothTwoForm.IsNondegenerate
