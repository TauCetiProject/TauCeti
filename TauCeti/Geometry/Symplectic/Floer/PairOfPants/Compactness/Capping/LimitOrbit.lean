/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset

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
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate` like the theorem of this file). This file
shows that such a limit breaks off a one-periodic orbit at each of its two ends.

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

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {Hb : Puncture → ℝ → M → ℝ} {e : M → F}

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

end TauCeti.SmoothTwoForm.IsNondegenerate
