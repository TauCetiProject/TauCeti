/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.W1p
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.Invariance
import TauCeti.Geometry.Symplectic.Floer.Pregluing.Convergence.BandChart
import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori
import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization.Bounds
import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck

/-!
# Floer planes that converge without breaking converge in `W^{1,p}`

Let `w_k` be solutions of the Floer equation `(du - X_K)^{0,1} = 0` on the plane `ℂ`, in the real
coordinates `ℝ × ℝ ≃ ℂ`, that converge to a solution `v` in `C¹`, locally uniformly. Such a sequence
may lose energy at the end, where Floer cylinders break off. This file shows that if the loops of
`w_k` and of `v` along the end have the same limiting action, then the convergence is global: the
orthonormal jets of `w_k - v` tend to zero in `Lᵖ(ℂ, ρ ds dt)` for the cylindrical weight `ρ` of the
plane and `1 ≤ p < ∞`. The solutions take values in a compact set in which the `1`-periodic orbits
of the end Hamiltonian are nondegenerate, and the suspended Hamiltonian vector field of the end
Hamiltonian is globally Lipschitz. The perturbation `K` and the almost complex structures may depend
on `k`, provided that their form on the end does not.

The equality of the actions makes the ends of the `w_k` thin, with energy tending to zero beyond a
large height, so by nondegeneracy they converge to the asymptotic orbit exponentially in `C¹`, with
constants independent of `k`. The same holds for `v`. Hence the jets of `w_k - v` are small on the
end, uniformly in `k`, and they tend to zero uniformly on discs.

The exponential convergence also bounds the derivative of `v`, in the end lift and in the
cylindrical metric, and it makes the linearized Floer operator along `v` a bounded operator from
`W^{1,2}` to `L²`.

## Main results

* `TauCeti.Floer.PSSPlane.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub`: maps of the
  plane that converge in `C¹` locally uniformly, with a uniform exponential bound on the end,
  converge in the `Lᵖ` norm of the orthonormal jet.
* In the namespace `TauCeti.SymplecticForm`,
  `eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPlanes`: this convergence
  for Floer planes, of data with the same end, with the same action at the end.
* In the same namespace,
  `exists_forall_norm_fderiv_comp_realChart_le_of_mem_floerPlanes` and
  `exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_mem_floerPlanes`: a Floer plane
  has bounded derivative in the end lift, and in the cylindrical metric.
* `TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_mem_floerPlanes`: the coefficients of the
  linearized operator along a Floer plane are bounded in the cylindrical metric.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 4.7, on long cylinders with small energy.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of PSS planes.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 2, on the decay of solutions at the ends.
-/

public section

open Filter Set Function Topology MeasureTheory
open ContinuousLinearMap (snd)
open TauCeti.Complex (realChart contDiff_realChart)
open TauCeti.ConformalSobolev (orthonormalJet areaMeasure)
open scoped ENNReal NNReal Manifold

namespace TauCeti

namespace Floer.PSSPlane

open Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The orthonormal jets of `w_k - u` tend to zero when the end does not break.** Let `w_k` and
`u` be `C¹` maps of the plane, with `w_k → u` in `C¹` locally uniformly. Suppose that, read in the
end lift `φ` of the positive plane, `u` and, beyond the height `T₁` and with constants independent
of `k`, the maps `w_k` converge exponentially in `C¹` to a loop `y`. Then for `1 ≤ p < ∞` the
orthonormal jets of `w_k - u` eventually lie in `Lᵖ(ℂ, ρ ds dt)` for the cylindrical weight `ρ`, and
their `Lᵖ` norms tend to zero. The counterpart for a sequence breaking at the end is
`TauCeti.Floer.PSSPlane.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub {ι : Type*} {l : Filter ι}
    {y : ℝ → V} {u : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (hκ : 0 < κ) (hu : ContDiff ℝ 1 u) (hw : ∀ k, ContDiff ℝ 1 (w k))
    (hwu : TendstoLocallyUniformly w u l)
    (hdwu : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l)
    (huy : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - y t‖ +
        ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤ C * exp (-(κ * s)))
    (hwy : ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ realChart positive.cylindricalEndLift) (s, t) - y t‖ +
        ‖fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤ C * exp (-(κ * s))) :
    (∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - u)) p
        (areaMeasure univ cylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm (orthonormalJet cylindricalWeight (w k - u)) p
        (areaMeasure univ cylindricalWeight)) l (𝓝 0) := by
  have hΦ := endLiftBandChart_chart
  have hwu' := tendstoLocallyUniformlyOn_univ.2 hwu
  have hdwu' := tendstoLocallyUniformlyOn_univ.2 hdwu
  have hd (k : ι) : ContDiffOn ℝ 1 (w k - u) univ := ((hw k).sub hu).contDiffOn
  -- The norms tend to zero on the disc, by uniform convergence, and on the end.
  refine eventually_memLp_and_tendsto_eLpNorm_of_tendsto_eLpNorm_indicator (T := 1)
    (isWeight_cylindricalWeight.tendsto_eLpNorm_indicator_orthonormalJet_sub
      (isCompact_setOf_norm_equivRealProdCLM_symm_le _) (subset_univ _) p hu.contDiffOn
      (fun k ↦ (hw k).contDiffOn) (.of_forall fun k ↦
        ConformalSobolev.aestronglyMeasurable_orthonormalJet isWeight_cylindricalWeight (hd k))
      hwu' hdwu' (.of_forall fun _ _ _ ↦ .rfl)) ?_
  exact ConformalBandChart.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_eventuallyEq
    endLiftBandChart isWeight_cylindricalWeight hp
    (measurableSet_lt measurable_const measurable_endLiftCoord.fst) zero_le_one
    (fun ζ ↦ by
      rw [mem_ofPred_eq, hΦ, endLiftCoord_apply, re_endCoord_realChart_cylindricalEndLift])
    (fun _ _ ↦ mem_univ _)
    (fun ζ hζ ↦ ⟨one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (zero_le_one.trans hζ.le),
      endLiftBandChart_scale_mul_sqrt_cylindricalWeight_le_two_mul_pi ζ⟩)
    hκ hu.contDiffOn (fun k ↦ (hw k).contDiffOn) (.of_forall hd) (.of_forall fun _ _ _ ↦ .rfl)
    hwu' hdwu' (by rwa [hΦ]) (by rwa [hΦ])

end Floer.PSSPlane

namespace SymplecticForm

open Floer Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}
  {E a : ℝ}

/-- **Floer planes with the same action at the end converge in `W^{1,p}`.** Let `(K_c, J_c)` be
data indexed by a set of `c`, with the same end: every `K_c` is equal to `H(t) dt` beyond the height
`T₀` of the end, for a `1`-periodic Hamiltonian `H`, and beyond `T₀` the structures `J_c(z, x)` read
in the end lift are `J_e(t, x)`, tamed by `ω` for `x` in the compact set `B`. Let every perturbation
`K_c` and every `J_c` be smooth. Suppose that the suspended Hamiltonian vector field of `H` is
globally Lipschitz, so that its evolution is defined, and that every `1`-periodic orbit of `H` in
`B` is nondegenerate.

Let `w_k` and `v` be Floer planes in `B` for the data at `c_k` and at `c₀`, with the same energy
bound and the same action at the end. If `w_k → v` in `C¹`, locally uniformly on the plane, then for
`1 ≤ p < ∞` the orthonormal jets of `w_k - v` eventually lie in `Lᵖ(ℂ, ρ ds dt)` for the cylindrical
weight `ρ`, and their `Lᵖ` norms tend to zero. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPlanes {Q : Type*}
    {K : Q → ℂ → V → ℂ →L[ℝ] ℝ} {J : Q → ℝ × ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ c w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K c w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ c, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J c (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ∀ c, ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ∀ c, ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ∀ c, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J c p.1 p.2).toLinearMap.toContinuousLinearMap))
    {c₀ : Q} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPlanes (K c₀) (J c₀) H B E a) {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {c : ι → Q} {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, w k ∈ ω.floerPlanes (K (c k)) (J (c k)) H B E a)
    (hwv : TendstoLocallyUniformly w v l)
    (hdwv : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ v) l)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    (∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - v)) p
        (areaMeasure univ cylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm (orthonormalJet cylindricalWeight (w k - v)) p
        (areaMeasure univ cylindricalWeight)) l (𝓝 0) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨hHs, hJe, hJeper⟩ := contDiff_and_periodic_endData (hKH c₀) hH (hJeq c₀)
    ((hKs c₀).of_le (hle (n := 3))) ((hKt c₀).of_le (hle (n := 3))) ((hJ c₀).of_le (hle (n := 2)))
  have hHd (t : ℝ) : Differentiable ℝ (H t) :=
    (hHs.differentiable (by norm_num)).comp (differentiable_const t |>.prodMk differentiable_id)
  have hφper := realChart_cylindricalEndLift_add_one positive
  have hφ := contDiff_realChart (positive.contDiff_cylindricalEndLift (n := 3))
  have hws (k : ι) : ContDiffOn ℝ 3 (w k) univ := (contDiff_of_mem_floerPlanes (ℓ := 3)
    ((hKs _).of_le (by simp)) ((hKt _).of_le (by simp)) ((hJ _).of_le (by simp)) (hw k)).contDiffOn
  have hv₁ := contDiff_one_of_mem_floerPlanes hv
  obtain ⟨y, hyper, hy, hyB, rfl, κ₀, hκ₀, C₀, hvy⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_floerPlanes (hKH c₀) hH hB
      hJet (hJeq c₀) hL hnd (hKs c₀) (hKt c₀) (hJ c₀) hv
  have hvy0 :=
    (ω.tendsto_comp_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le hHs.continuous
      (contDiff_realChart positive.contDiff_cylindricalEndLift) (mapsTo_univ _ _) hv₁.contDiffOn hy
      hκ₀ (hvy.mono fun _ hs t _ ↦ hs t)).1
  have hwB (k : ι) (ζ : ℝ × ℝ) (_ : T₀ ≤ ζ.1) :
      (w k ∘ realChart positive.cylindricalEndLift) ζ ∈ B := apply_mem_of_mem_floerPlanes (hw k) _
  have hwF (k : ι) (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) :=
    isComplexLinearMap_perturbedFDeriv_comp_realChart_of_mem_floerPlanes (hKH _) hH hHd (hJeq _)
      (hw k) hζ
  -- The end does not break, so it is thin: `w_k → y` exponentially, uniformly in `k`.
  obtain ⟨C, κ, hκ, ρ, -, hwy⟩ :=
    exists_pos_eventually_norm_comp_sub_add_norm_fderiv_sub_smulRight_le_of_end (l := l)
      (c := fun _ ↦ 0) (a₀ := T₀) hHs hH isOpen_univ hJe.contDiffOn hJeper hB (subset_univ _) hJet
      hy (by simpa using hyper 0) (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL
        (hHs.of_le (by norm_num)) hy (hnd y hyper hy hyB)) hφ (fun _ _ ↦ mem_univ _) hφper
      (.of_forall fun _ ↦ le_rfl) hws hwB hwF <| by
        simpa only [zero_add] using eventually_eventually_forall_norm_comp_sub_le_and_integral_le
          isOpen_univ hφ (a₀ := T₀) (fun _ _ ↦ mem_univ _) hφper hHs hH isOpen_univ hJe.contDiffOn
          hJeper hB (subset_univ _) hJet hL hnd hyper hy hyB hv₁.contDiffOn hvy0
          (tendsto_hamiltonianAction_of_mem_floerPlanes hv) hws hwB hwF
          (.of_forall fun k ↦ tendsto_hamiltonianAction_of_mem_floerPlanes (hw k))
          (tendstoLocallyUniformlyOn_univ.2 hwv) (tendstoLocallyUniformlyOn_univ.2 hdwv)
  -- Both rates of convergence are at least the smaller one.
  have hmax {c k s : ℝ} (hc : c ≤ max |C₀| |C|) (hk : min κ₀ κ ≤ k) (hs : 0 ≤ s) :
      c * Real.exp (-(k * s)) ≤ max |C₀| |C| * Real.exp (-(min κ₀ κ * s)) := by gcongr
  refine PSSPlane.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub (y := y)
    (C := max |C₀| |C|) (T₁ := max ρ 0) hpt (lt_min hκ₀ hκ) hv₁
    (fun k ↦ contDiff_one_of_mem_floerPlanes (hw k)) hwv hdwv ?_ ?_
  · filter_upwards [hvy, eventually_ge_atTop 0] with s hs hs0 t _
    rw [(hy t).deriv]
    exact (hs t).trans (hmax ((le_abs_self _).trans (le_max_left _ _)) (min_le_left _ _) hs0)
  · filter_upwards [hwy] with k hk s hs t ht
    have h := hk s (by simpa using (le_max_left _ _).trans hs) t ht
    rw [sub_zero, ← (hy t).deriv] at h
    exact h.trans (hmax ((le_abs_self _).trans (le_max_right _ _)) (min_le_right _ _)
      ((le_max_right _ _).trans hs))

/-- **The derivative of a Floer plane is bounded in the end lift.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPlanes`
on the data, the derivative of `v ∘ φ` is bounded far out on the end for every Floer plane `v` in
`B`: there `v ∘ φ` converges in `C¹` to an orbit of `H`, whose velocity is bounded. -/
theorem exists_forall_norm_fderiv_comp_realChart_le_of_mem_floerPlanes
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPlanes K J H B E a) :
    ∃ b C, ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ (v ∘ realChart positive.cylindricalEndLift) ζ‖ ≤ C := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hHs := contDiff_uncurry_of_forall_eq_smul_endAngularForm (p := positive) (T₀ := T₀)
    (by simpa using hKH) hH (hKs.of_le (hle (n := 1))) (hKt.of_le (hle (n := 1)))
  obtain ⟨y, -, hy, -, -, κ, hκ, C, hvy⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_floerPlanes hKH hH hB hJet hJeq
      hL hnd hKs hKt hJ hv
  obtain ⟨C, hC⟩ := ω.exists_eventually_forall_norm_fderiv_le_of_orbit (by simpa using hHs) hy
    (periodic_comp_realChart_cylindricalEndLift positive v)
    (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ)
    (hvy.mono fun s hs t _ ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t))
  obtain ⟨b, hb⟩ := eventually_atTop.1 hC
  exact ⟨b, C, fun ζ hζ _ ↦ hb ζ.1 hζ ζ.2⟩

/-- **A Floer plane has bounded derivative in the cylindrical metric.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPlanes`
on the data, `ρ^(-1/2) ‖dv‖` is bounded on the plane for every Floer plane `v` in `B`, for the
cylindrical weight `ρ`. -/
theorem exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_mem_floerPlanes
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPlanes K J H B E a) :
    ∃ C, ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z‖ ≤ C := by
  obtain ⟨b, C, hb⟩ := exists_forall_norm_fderiv_comp_realChart_le_of_mem_floerPlanes hKH hH hB hJet
    hJeq hL hnd hKs hKt hJ hv
  exact exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le
    (contDiff_one_of_mem_floerPlanes hv) hb

/-- **The linearized operator along a Floer plane is bounded on `W^{1,2}`.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPlanes`
on the data, but with the perturbation only `C⁴` and `J(z, x)` only `C³`, the coefficients of the
linearized Floer operator along a Floer plane `v` in `B`, on the conformal jets of the cylindrical
weight, are essentially bounded. So
`TauCeti.SymplecticForm.floerConformalSobolevOperator` realizes the operator from `W^{1,2}` to `L²`.
This is `TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_pssPlane_perturbation`, as the
perturbation agrees with that of the positive plane far out on the end. -/
theorem memLp_floerConformalJetCoeff_of_mem_floerPlanes
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ 4 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ 4 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPlanes K J H B E a) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v) ∞
      (volume.restrict univ) := by
  obtain ⟨hHs, hJe, hJeper⟩ := contDiff_and_periodic_endData hKH hH hJeq
    (hKs.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)) (hKt.of_le (by norm_num))
    (hJ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
  have hv₁ := contDiff_one_of_mem_floerPlanes hv
  have hv₃ : ContDiff ℝ 3 v := contDiff_of_mem_floerPlanes (ℓ := 3) (hKs.of_le (by norm_num))
    (hKt.of_le (by norm_num)) hJ hv
  -- The perturbation is that of the positive plane beyond the radius `exp (2π max T₀ 2)`.
  obtain ⟨hKP, hF, hE⟩ :=
    eq_perturbation_and_isComplexLinearMap_and_setLIntegral_ne_top_of_mem_floerPlanes hKH hv
  exact ω.memLp_floerConformalJetCoeff_of_pssPlane_perturbation hH hHs hL hB hJe hJeper hJet
    (fun z ↦ (hJ.of_le (by norm_num)).contDiffAt (x := (z, v z)))
    (fun _ ↦ positive.apply_eq_of_forall_realChart_cylindricalEndLift_eq
      fun ζ hζ ↦ hJeq ζ ((le_max_left _ _).trans (by simpa using hζ.le)))
    hv₁ hv₃.contDiffOn (fun z _ ↦ apply_mem_of_mem_floerPlanes hv z) hF hE hnd
    (fun _ ↦ (hKs.of_le (by norm_num)).contDiffAt)
    (fun _ ↦ (hKt.of_le (by norm_num)).contDiffAt) (fun z hz ↦ funext fun x ↦ by rw [hKP z hz])
    (fun z hz ↦ funext fun x ↦ by rw [hKP z hz])

end SymplecticForm

end TauCeti
