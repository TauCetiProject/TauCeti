/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Regularity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Closed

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
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate` like the theorems of this file). This file
shows that such a limit breaks off a one-periodic orbit at each of its two ends. Its first result
is the sequence theorem:

* `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_capping_off_finset`: let `v` be
  a `C¹` solution of the Floer equation for `K_L`, `L > 2`, on `S₀ \ Z` with `Z` finite, of finite
  energy there, for structures `J(z, x)` that are uniformly tame on compact subsets of `S₀` and
  equal to end structures `J_q(t, x)` beyond a height `T₀` of the end `q ∈ {0, ∞}`. Then there are
  a one-periodic orbit `y` of `H_q` and `s_n → ∞` such that the end loops `t ↦ v(φ_q(±s_n, t))`
  converge to `y`, pointwise in `M` and uniformly after an injective immersion `e : M → F`.

Its hypotheses on `v` are conclusions of the energy theorem for the limit `v` and the limit
structures `J_{L₀}`, so the two theorems combine along the subsequence of the energy theorem. The
proof restricts `v` to `S \ Z ⊆ S₀ \ Z` and applies the theorem for finite-energy Floer solutions
on the pair of pants off finitely many points,
`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset`, with the cylindrical
datum of `K_L` beyond `L`.

When the Hamiltonians are `C⁴`, the structures are `C³` in the charts of `M` and every one-periodic
orbit of the end Hamiltonian is nondegenerate, the limit converges along each whole end, so that
the orbits do not depend on the sequence of heights.

* `exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_capping_off_finset`: under
  these hypotheses, for `L > 4`, the end loops `t ↦ v(φ_q(±s, t))` converge as `s → ∞` to a single
  one-periodic orbit `y` of `H_q`. The Hamiltonian vector fields of `K_L` are `C³` in the charts
  of `M` (`contDiffOn_hamiltonianVectorFieldInChartAt_capping`), so the `C¹` solution `v` is `C³`
  off `Z` by elliptic regularity, and the theorem for `C¹` Floer solutions on the pair of pants off
  finitely many points with cylindrical data on an end applies
  (`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset`).
* `exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_capping_ne_zero`: the
  compactness theorem of the capping family in a closed manifold
  (`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_ne_zero`),
  with the convergence of its limit along the whole input end at `0` and the whole output end at
  `∞`. So the limit configuration has well-defined asymptotic orbits at its two ends, as the broken
  configurations of Gromov–Floer compactness require.

The Floer cylinders breaking off between the solutions and their limit along the ends, the bubbles
at the points of `Z` and the long-neck end `L → ∞` are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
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

section Sequence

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
  have hKH : ∀ w x, max T₀ L ≤ q.endSign * (q.endCoord w).re →
      plumbedPerturbation (Pi.single inf (Hb one)) Hb one L w x =
        Hb q (q.endCoord w).im x • q.endAngularForm w := fun w x hw ↦ by
    rw [plumbedPerturbation_single_inf_eq_smul_endAngularForm (by decide) hL q
      ((le_max_right T₀ L).trans hw) x, update_of_ne hq]
  -- The end structures are uniformly tame, and `S \ Z` lies in `S₀ \ Z`.
  obtain ⟨c, hc, hJq⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart
    (fun D hD hDS ↦ hJc D hD fun z hz ↦ (mem_thricePuncturedSphereReal_iff.1 (hDS hz)).1) hJe
  have hS : thricePuncturedSphereReal \ ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z :=
    sdiff_subset_sdiff_left fun z hz ↦ (mem_thricePuncturedSphereReal_iff.1 hz).1
  obtain ⟨y, hy, -, h⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset q hKH hH hHs he
      isCompact_univ he_inj.injOn (fun p _ ↦ hde p) (hv.mono hS) (fun _ _ ↦ mem_univ _)
      (fun s t x hs ↦ hJe s t x ((le_max_left T₀ L).trans hs)) hc (fun t x _ ↦ hJq t x)
      (fun z hz ↦ hfloer z (hS hz)) (ne_top_of_le_ne_top hE (lintegral_mono_set hS))
  exact ⟨y, hy, h⟩

end Sequence

section WholeEnd

variable [IsManifold I ⊤ M] [I.Boundaryless] {ω : SmoothTwoForm I M}

/-- **A finite-energy solution of the capping datum off finitely many points converges along each
whole end to a nondegenerate orbit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`,
let `Hb` be period-one `C⁴` Hamiltonians, and let `K_L` be the datum obtained by plumbing the
negative plane with Hamiltonian `Hb 1` into the input end at `1` of the pair of pants with
Hamiltonians `Hb`, along a neck of length `L > 4`, on the capped plane `S₀ = ℂ ∖ {0}` (in real
coordinates). Let the structures `J(z, x)` be `C³` in the charts of `M` over the pair of pants
`S = ℂ ∖ {0, 1}`, uniformly tame with respect to an injective `C¹` immersion `e : M → F` over every
compact subset of `S`, and equal beyond a height `T₀` of an end `q ≠ 1` to end structures
`J_q(t, x)`. Suppose that every one-periodic orbit of `Hb q` is nondegenerate.

Let `Z` be a finite set, and let `v` be `C¹` on `S₀ \ Z`, solving `(dv - X_{K_L})^{0,1} = 0` there
for `J(z, v)`, with finite energy over `S₀ \ Z`. Then the end loops `t ↦ v(φ_q(±s, t))`, with the
sign of the end, converge as `s → ∞` to a single one-periodic orbit `y` of `Hb q`, uniformly after
applying `e` and pointwise in `M`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_capping_off_finset
    (hω : ω.IsNondegenerate) {q : Puncture} (hq : q ≠ one) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 4 (uncurry (Hb r))) {L : ℝ} (hL : 4 < L)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ z ∈ D,
      ∀ x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    {T₀ : ℝ} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x)
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 0 1) (y 0))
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
      TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) := by
  -- Beyond the height `L` of the end `q ≠ 1`, the capping datum is `Hb q (t) dt`.
  have hKH : ∀ w x, max T₀ L ≤ q.endSign * (q.endCoord w).re →
      plumbedPerturbation (Pi.single inf (Hb one)) Hb one L w x =
        Hb q (q.endCoord w).im x • q.endAngularForm w := fun w x hw ↦ by
    rw [plumbedPerturbation_single_inf_eq_smul_endAngularForm (by decide) (by linarith) q
      ((le_max_right T₀ L).trans hw) x, update_of_ne hq]
  have hS : thricePuncturedSphereReal ⊆ {z | equivRealProdCLM.symm z ≠ 0} :=
    fun z hz ↦ (mem_thricePuncturedSphereReal_iff.1 hz).1
  have hSZ : thricePuncturedSphereReal \ ↑Z ⊆ {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z :=
    sdiff_subset_sdiff_left hS
  have hprod (α : M) : (thricePuncturedSphereReal \ ↑Z) ×ˢ (extChartAt I α).target ⊆
      thricePuncturedSphereReal ×ˢ (extChartAt I α).target := prod_mono sdiff_subset subset_rfl
  -- The Hamiltonian vector fields of `K_L` are `C³` in the charts of `M` over `S₀`.
  have hX (w : ℂ) (α : M) : ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x w)
      ((thricePuncturedSphereReal \ ↑Z) ×ˢ (extChartAt I α).target) :=
    contDiffOn_hamiltonianVectorFieldInChartAt_of_uncurry
      (contDiffOn_hamiltonianVectorFieldInChartAt_capping (n := 3) hω hHb hHbs w α)
      fun p hp ↦ ⟨⟨hL, hS (hprod α hp).1⟩, hp.2⟩
  -- The end structures are `C²` in the charts and uniformly tame.
  have hJq := contDiffOn_almostComplexInChartAt_of_endChart (n := 2)
    (fun α ↦ (hJ α).of_le (by norm_num)) hJe
  obtain ⟨c, hc, hJqc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart hJc hJe
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset q hKH
    (hHb q) ((hHbs q).of_le (by norm_num)) (fun s t x hs ↦ hJe s t x ((le_max_left T₀ L).trans hs))
    hJq he he_inj hde hc hJqc hnd (fun α ↦ (hJ α).mono (hprod α)) (hX 1) (hX Complex.I)
    (hv.mono hSZ) (fun z hz ↦ hfloer z (hSZ hz)) (ne_top_of_le_ne_top hE (lintegral_mono_set hSZ))

/-- **The limit of the capping family converges to an orbit along each whole end.** Under the
hypotheses of the compactness theorem of the capping family,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_ne_zero`, with
`C⁴` Hamiltonians `Hb`, structures `J_L(z, x)` which read in the charts of `M` are `C³`
jointly in `(L, z, y)`, and every one-periodic orbit of the end Hamiltonians `Hb 0` and `Hb ∞`
nondegenerate, there is a threshold `δ > 0` with the following property. Let `uₖ` be smooth
solutions of the capping family on the capped plane `S₀ = ℂ ∖ {0}`, for neck lengths `Lₖ` in the
compact window `C ⊆ (4, ∞)`, whose loops in the coordinates of the end at `0` converge to `x₀ₖ` as
`s → ∞` and to `x_infₖ` as `s → -∞`, with integrable energy, area and curvature densities in these
coordinates and change of capped action at most `A`. Then there are a subsequence `φ`, a limit
`L₀ ∈ C` of the neck lengths `L_{φ n}`, a finite set `Z ⊆ S₀`, a map `v` and masses `m` with the
properties of that theorem, and `v` converges along each whole end to a single orbit: for the input
end `q = 0` and the output end `q = ∞` there is a one-periodic orbit `y` of the Hamiltonian vector
field of `Hb q` such that the loops `t ↦ v(φ_q(±s, t))` converge to `y` as `s → ∞`, pointwise in
`M` and uniformly after applying `e`. -/
theorem exists_pos_forall_tendsto_tendstoUniformly_endChart_atTop_off_finset_capping_ne_zero
    (hω : ω.IsNondegenerate) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₄ : C ⊆ Ioi 4) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 0} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 → ∀ x,
      (hω.symplecticFormAt x).Tames (J L z x))
    (hJc : ∀ D, IsCompact D → (∀ z ∈ D, equivRealProdCLM.symm z ≠ 0) → ∃ κ > 0, ∀ L ∈ C,
      ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J L z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, q ≠ one → ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 0 1) (y 0)) :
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
        (∫ y in {z | equivRealProdCLM.symm z ≠ 0} \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤
          A + Bb one + ∑ r, Bb r ∧
        ∀ q, q ≠ one → ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_ne_zero hHb
      (fun r ↦ (hHbs r).of_le (by norm_num)) hBb hW hC hC₄ hCW
      (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJc hJe he he_inj
  refine ⟨δ, hδ, fun L u x₀ x_inf A hLC hu hfl hx₀ hx_inf hE hAr hR hA ↦ ?_⟩
  obtain ⟨φ, hφ, L₀, hL₀, hLφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE⟩ := h0 hLC hu hfl hx₀ hx_inf hE hAr hR hA
  refine ⟨φ, hφ, L₀, hL₀, hLφ, Z, v, m, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE, fun q hq ↦ ?_⟩
  -- The slice `L = L₀` of the structures is `C³` in the charts of `M` over `S`.
  have hJ₀ (α : M) : ContDiffOn ℝ 3 (almostComplexInChartAt I α (J L₀))
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_of_uncurry (hJ α) fun w hw ↦
      ⟨hCW ⟨hL₀, (mem_thricePuncturedSphereReal_iff.1 hw.1).1⟩, hw.2⟩
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_capping_off_finset
    hq hHb hHbs (hC₄ hL₀) he he_inj hde hJ₀
    (fun D hD hDS ↦ by
      obtain ⟨κ, hκ, h⟩ := hJc D hD fun z hz ↦ (mem_thricePuncturedSphereReal_iff.1 (hDS hz)).1
      exact ⟨κ, hκ, h L₀ hL₀⟩)
    (hJe L₀ hL₀ q) (hnd q hq) hv hvfl hint_v.lintegral_lt_top.ne

end WholeEnd

end TauCeti.SmoothTwoForm.IsNondegenerate
