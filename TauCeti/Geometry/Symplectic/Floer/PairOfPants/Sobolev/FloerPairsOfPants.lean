/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.LocalEstimate
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.ODE.PeriodicOrbitLimit
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.SemiFredholm
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# The coefficients of the linearized operator of a Floer pair of pants

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, fix a smooth
perturbation `K` which is `H_q(t) dt` far out on every end `q`, and smooth almost complex
structures `J(z, x)` which far out on every end depend only on `t` and `x` and are tamed by `ω` on a
compact set `B`. Suppose that all one-periodic orbits in `B` of the end Hamiltonians are
nondegenerate, and that the suspended Hamiltonian vector fields of the end Hamiltonians are globally
Lipschitz, so that their evolutions are defined.

A Floer pair of pants `v` in `B` (`TauCeti.SymplecticForm.floerPairsOfPants`) converges
exponentially fast in `C¹` to orbits at its ends. This file deduces that the coefficients of its
linearized operator `D_v` are bounded on conformal jets for the cylindrical weight, so that
`TauCeti.SymplecticForm.floerConformalSobolevOperator` is the operator `D_v` on `W^{1,2}_0(S)`. This
is `TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_pairOfPants_of_tendstoUniformlyOn` for
solutions of the Floer equation.

The complex structures `J(z, v z)` along `v` are bounded, and so is their gradient in the
cylindrical metric, since on the ends `J` depends only on `t` and `x` and the derivatives of `v` are
bounded. So the coefficients form a Cauchy–Riemann field on `S`
(`TauCeti.ConformalSobolev.IsCauchyRiemannField`), the class of first-order operators whose Fredholm
index on `W^{1,p}_0(S)` does not depend on `p`.

## Main results

* `TauCeti.Floer.exists_forall_norm_le_and_norm_fderiv_le_of_forall_positiveEndChart_eq`: a family
  `G(z, x)` which far out on every end depends only on `t` and `x` is bounded, with bounded gradient
  in the cylindrical metric, along a map with bounded derivatives on the ends.
* `TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_mem_floerPairsOfPants`: the coefficients
  of `D_v` are bounded.
* `TauCeti.SymplecticForm.isCauchyRiemannField_floerConformalJetCoeff_of_mem_floerPairsOfPants`: the
  coefficients of `D_v` form a Cauchy–Riemann field.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the linearized operators of pairs of pants.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on exponential convergence at nondegenerate orbits.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti

/-! ### Families of coefficients along a map -/

namespace Floer

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {B : Set V}

/-- A one-periodic family `g_t` of maps, `C¹` in `(t, x)`, is bounded with bounded derivative over a
compact set of `x`. -/
private theorem exists_forall_norm_le_and_norm_fderiv_uncurry_le {g : ℝ → V → W}
    (hg : ContDiff ℝ 1 (uncurry g)) (hp : Periodic g 1) (hB : IsCompact B) :
    ∃ C, ∀ t, ∀ x ∈ B, ‖g t x‖ ≤ C ∧ ‖fderiv ℝ (uncurry g) (t, x)‖ ≤ C := by
  have hp' : Periodic (uncurry g) ((1, 0) : ℝ × V) := fun p ↦ by simp [uncurry_def, hp p.1]
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc.prod hB).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ B) hg.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc.prod hB).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ B) (hg.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C₀ C₁, fun t x hx ↦ ?_⟩
  -- Translate `t` by an integer into `[0, 1)`.
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos t 0
  have hmem : (t, x) + m • ((1, 0) : ℝ × V) ∈ Icc (0 : ℝ) 1 ×ˢ B :=
    ⟨by simpa using Ico_subset_Icc_self hm, by simpa using hx⟩
  constructor
  · have h := hC₀ _ hmem
    rw [(hp'.zsmul m) (t, x)] at h
    exact h.trans (le_max_left _ _)
  · have h := hC₁ _ hmem
    rw [(hp'.zsmul m).fderiv (t, x)] at h
    exact h.trans (le_max_right _ _)

/-- **Coefficients along a map of the pair of pants are bounded with bounded gradient.** Let
`G(z, x)` be a `C¹` family over the pair of pants `S = ℂ ∖ {0, 1}`, which beyond `T₀` in the
positive end chart of every end `r` is `G_r(t, x)`. Let `u` be a `C¹` map of `S` into a compact set,
with bounded derivatives far out in the positive end charts. Then `z ↦ G(z, u z)` is bounded on `S`,
and its gradient is bounded in the cylindrical metric. -/
theorem exists_forall_norm_le_and_norm_fderiv_le_of_forall_positiveEndChart_eq
    {G : ℝ × ℝ → V → W} {Ge : Puncture → ℝ → V → W} {T₀ : ℝ}
    (hG : ContDiffOn ℝ 1 (uncurry G) (thricePuncturedSphereReal ×ˢ univ))
    (hGe : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → G (positiveEndChart r ζ) = Ge r ζ.2) (hB : IsCompact B)
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huB : MapsTo u thricePuncturedSphereReal B)
    (hub : ∀ r, ∃ b C, ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → ‖fderiv ℝ (u ∘ positiveEndChart r) ζ‖ ≤ C) :
    ∃ C, ∀ z ∈ thricePuncturedSphereReal, ‖G z (u z)‖ ≤ C ∧
      ‖fderiv ℝ (fun z ↦ G z (u z)) z‖ ≤ C * √(cylindricalWeight z) := by
  have hGu : ContDiffOn ℝ 1 (fun z ↦ G z (u z)) thricePuncturedSphereReal :=
    hG.comp (contDiffOn_id.prodMk hu) fun _ hz ↦ ⟨hz, mem_univ _⟩
  have hge (r : Puncture) : ContDiff ℝ 1 (uncurry (Ge r)) :=
    contDiff_uncurry_of_forall_positiveEndChart_eq hG (hGe r)
  choose M hM using fun r ↦ exists_forall_norm_le_and_norm_fderiv_uncurry_le (hge r)
    (periodic_of_forall_positiveEndChart_eq r (hGe r)) hB
  choose b C hC using hub
  -- On the ends `G(z, u z)` is `G_r(t, u)`, so the chain rule bounds its derivative.
  have hend (r : Puncture) : ∃ b C, ∀ ζ : ℝ × ℝ, b ≤ ζ.1 →
      ‖fderiv ℝ ((fun z ↦ G z (u z)) ∘ positiveEndChart r) ζ‖ ≤ C := by
    refine ⟨max (b r) (max T₀ 0 + 1), M r * max 1 (C r), fun ζ hζ ↦ ?_⟩
    have hζ₁ : max T₀ 0 < ζ.1 := (lt_add_one _).trans_le ((le_max_right _ _).trans hζ)
    have hS : positiveEndChart r ζ ∈ thricePuncturedSphereReal :=
      positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hζ₁)
    have hd : HasFDerivAt (u ∘ positiveEndChart r) (fderiv ℝ (u ∘ positiveEndChart r) ζ) ζ :=
      (((hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)).comp ζ
        (contDiff_positiveEndChart r 1).contDiffAt).differentiableAt one_ne_zero).hasFDerivAt
    have heq : (fun z ↦ G z (u z)) ∘ positiveEndChart r =ᶠ[𝓝 ζ]
        fun ζ ↦ uncurry (Ge r) (ζ.2, (u ∘ positiveEndChart r) ζ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        ((le_max_left T₀ 0).trans_lt hζ₁)] with η hη
      simp only [comp_apply, hGe r η hη.le, uncurry_apply_pair]
    have hcomp := (((hge r).differentiable one_ne_zero)
      (ζ.2, (u ∘ positiveEndChart r) ζ)).hasFDerivAt.comp ζ (hasFDerivAt_snd.prodMk hd)
    rw [heq.fderiv_eq, ← comp_def (uncurry (Ge r)), hcomp.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hM r _ _ (huB hS)).2 ?_
      (norm_nonneg _) ((norm_nonneg _).trans (hM r 0 _ (huB hS)).1))
    exact (ContinuousLinearMap.opNorm_prod _ _).trans_le (max_le_max
      (ContinuousLinearMap.norm_snd_le ..) (hC r ζ ((le_max_left _ _).trans hζ)))
  obtain ⟨C₁, hC₁⟩ := exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le hGu hend
  -- Below the height `T₀` the values lie over a compact part of `S`.
  obtain ⟨C₀, hC₀⟩ := (isCompact_preimage_truncation T₀).exists_bound_of_continuousOn
    (hGu.continuousOn.mono (preimage_truncation_subset_thricePuncturedSphereReal T₀))
  obtain ⟨C₂, hC₂⟩ := (finite_range M).bddAbove
  refine ⟨max C₁ (max C₀ C₂), fun z hz ↦ ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (le_max_right _ _)
    by_cases hzT : z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation T₀
    · exact (hC₀ z hzT).trans (le_max_left _ _)
    obtain ⟨r, hr⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz hzT
    have hzζ : positiveEndChart r (endBandCoord r z) = z :=
      positiveEndChart_endBandCoord r
        (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) r)
    have h := hGe r (endBandCoord r z) (by rw [endBandCoord_apply]; exact hr.le)
    rw [hzζ] at h
    rw [h]
    exact ((hM r _ _ (huB hz)).1.trans (hC₂ ⟨r, rfl⟩)).trans (le_max_right _ _)
  · have h := hC₁ z hz
    have hρ := Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos z hz)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_le_iff₀ hρ, mul_comm] at h
    exact h.trans (by gcongr; exact le_max_left _ _)

end Floer

/-! ### The linearized operator of a Floer pair of pants -/

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- **The linearized operator of a Floer pair of pants has bounded coefficients.** Let `K` be equal
to `H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q`, and let the
perturbation and `J(z, x)` be smooth on `S × V`, for `S = ℂ ∖ {0, 1}`. Suppose that beyond `T₀` the
structures `J(z, x)` read in the positive end chart `φ'_r` of every end are `J_r(t, x)`, tamed by
`ω` for `x` in the compact set `B`. Suppose that the suspended Hamiltonian vector field of every end
Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its
evolution is defined, and that every `1`-periodic orbit in `B` of every `H'_r` is nondegenerate.

Then the coefficients of the linearized operator `D_v` of a Floer pair of pants `v` in `B`, with
actions tending to some `a_r` along every end `r`, are essentially bounded on conformal jets for the
cylindrical weight. So `floerConformalSobolevOperator` is the operator `D_v` on `W^{1,2}_0(S)`. -/
theorem memLp_floerConformalJetCoeff_of_mem_floerPairsOfPants
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v) ∞
      (volume.restrict thricePuncturedSphereReal) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hnhds {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : V) :
      thricePuncturedSphereReal ×ˢ univ ∈ 𝓝 (z, x) :=
    (isOpen_thricePuncturedSphereReal.prod isOpen_univ).mem_nhds ⟨hz, mem_univ x⟩
  choose y _ hy _ hyv _ using fun r ↦
    (exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH r) (hH r) hB
      (hJet r) (hJeq r) (hL r) (hnd r) hKs hKt hJ hv).1
  obtain ⟨κ, hκ, C, hexp⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp_of_mem_floerPairsOfPants hKH
      hH hB hJet hJeq hL hnd hKs hKt hJ hv hyv
  have hHs (q : Puncture) := contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q)
    (hKs.of_le (hle (n := 2))) (hKt.of_le (hle (n := 2)))
  -- Exponential convergence makes the loops converge, with slice defects tending to zero.
  have hend (r : Puncture) :=
    tendstoUniformlyOn_and_sliceDefect_of_norm_sub_le
      (ω.contDiff_hamiltonianVectorField_uncurry (n := 1)
        (contDiff_uncurry_positiveEndHamiltonian (hHs r))).continuous
      (hy r) (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ)
      (hexp.mono fun s hs t _ ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs r t))
      (hexp.mono fun s hs t _ ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs r t))
  exact ω.memLp_floerConformalJetCoeff_pairOfPants_of_tendstoUniformlyOn hH hHs
    (fun r ↦ (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt).continuousOn)
    (R₁ := max T₀ 2)
    (fun r ↦ contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq
      (hJ.of_le (hle (n := 1))) (hJeq r))
    (fun r ζ hζ ↦ hJeq r ζ ((le_max_left _ _).trans hζ))
    (fun r z _ hz ↦ by
      rw [eq_pairOfPantsPerturbation_of_forall_eq_smul_endAngularForm (hKH r) hz]
      exact ⟨rfl, rfl⟩)
    (fun z hz ↦ (hJ.of_le (hle (n := 1))).contDiffAt (hnhds hz _))
    (fun z hz ↦ (hKs.of_le (hle (n := 2))).contDiffAt (hnhds hz _))
    (fun z hz ↦ (hKt.of_le (hle (n := 2))).contDiffAt (hnhds hz _))
    (fun z hz ↦ (contDiffOn_one_of_mem_floerPairsOfPants hv).contDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hz))
    (fun _ z hz _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hv hz)
    (fun r ↦ (hend r).1) fun r ↦ (hend r).2

/-- **The linearized operator of a Floer pair of pants is a Cauchy–Riemann operator.** Under the
hypotheses of `memLp_floerConformalJetCoeff_of_mem_floerPairsOfPants`, the coefficients of the
linearized operator `D_v` of a Floer pair of pants `v` in `B` on conformal jets form a
Cauchy–Riemann field for the cylindrical metric and the complex structures `J(z, v z)`: these are
bounded, with bounded gradient in the metric. -/
theorem isCauchyRiemannField_floerConformalJetCoeff_of_mem_floerPairsOfPants
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a) :
    IsCauchyRiemannField thricePuncturedSphereReal cylindricalWeight
      (fun z ↦ (J z (v z)).toLinearMap.toContinuousLinearMap)
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v) := by
  have hv₁ := contDiffOn_one_of_mem_floerPairsOfPants hv
  let Jc : ℝ × ℝ → V → V →L[ℝ] V := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap
  have hJ₁ : ContDiffOn ℝ 1 (uncurry Jc) (thricePuncturedSphereReal ×ˢ univ) :=
    hJ.of_le (mod_cast le_top)
  have hbound := exists_forall_norm_le_and_norm_fderiv_le_of_forall_positiveEndChart_eq hJ₁
    (T₀ := T₀) (Ge := fun r t y ↦ (Je r t y).toLinearMap.toContinuousLinearMap)
    (fun r ζ hζ ↦ by simp only [Jc, hJeq r ζ hζ]) hB hv₁ (mapsTo_of_mem_floerPairsOfPants hv)
    fun r ↦ (exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH r)
      (hH r) hB (hJet r) (hJeq r) (hL r) (hnd r) hKs hKt hJ hv).2
  have hM := MemLp.mono_ac_top (E := V × V × V →L[ℝ] V)
    (memLp_floerConformalJetCoeff_of_mem_floerPairsOfPants hKH hH hB hJet hJeq hL hnd hKs hKt hJ hv)
    (areaMeasure_absolutelyContinuous (ρ := cylindricalWeight))
  exact
    { contDiffOn := hJ₁.comp (contDiffOn_id.prodMk hv₁) fun _ hz ↦ ⟨hz, mem_univ _⟩
      mul_self := fun z _ ↦ (J z (v z)).toContinuousLinearMap_mul_self
      exists_norm_le := hbound
      memLp := hM
      apply_eq := .of_forall fun z b d ↦ by simp [floerConformalJetCoeff_apply] }

end SymplecticForm

end TauCeti
