/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
import TauCeti.Analysis.ODE.PeriodicOrbitLimit
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Finite
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Quadratic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.SemiFredholm
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Isolation.Quadratic
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# Isolation of rigid Floer pairs of pants in `W^{1,2}`

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, fix a perturbation `K`
which is `H_q(t) dt` far out on every end `q`, and almost complex structures `J(z, x)` which far out
on every end depend only on `t` and `x` and are tamed by `ω` on a compact set `B`. Suppose that all
one-periodic orbits in `B` of the end Hamiltonians are nondegenerate, and that the suspended
Hamiltonian vector fields of the end Hamiltonians are globally Lipschitz, so that their evolutions
are defined. This file proves that a
solution `v` in `B` of the Floer equation `(du - X_K)^{0,1} = 0` whose linearized operator
`D_v : W^{1,2}_0(S) → L²(S)` is injective with closed range is isolated: solutions with the same
actions at the ends that converge to `v` in `C¹`, locally uniformly on `S`, are eventually equal to
`v` on `S`.

`TauCeti.SymplecticForm.eventually_eqOn_of_mem_floerPairsOfPants_of_injective` proves this on
`W^{1,p}` for `p > 2`, under the same assumptions and, in addition, bounds over all of `S × V` on
`J`, on its derivative in the target point and on that of the zeroth-order term of the equation. The
index of `D_v` is computed on `W^{1,2}`, and there these additional bounds are not needed, only the
Lipschitz condition on the end Hamiltonian fields: the error of the linearization is quadratic,
uniformly on `S`, for solutions in `B`
(`TauCeti.SymplecticForm.exists_pos_forall_mem_floerPairsOfPants_norm_floerLinearization_le`). The
uniform convergence that this uses follows from convergence in `W^{1,3}` by Morrey's estimate.

That `D_v` is a bounded operator on `W^{1,2}` is also proved here. It follows from the exponential
convergence of `v` to orbits at the ends.

## Main results

* In the namespace `TauCeti.SymplecticForm`,
  `exists_pos_eventually_norm_comp_positiveEndChart_sub_le_exp_of_mem_floerPairsOfPants`:
  solutions converge to orbits exponentially fast in `C¹` at every end.
* `TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_mem_floerPairsOfPants`: the coefficients
  of `D_v` are bounded.
* In the namespace `TauCeti.SymplecticForm`,
  `eventually_eqOn_of_mem_floerPairsOfPants_of_injective_floerConformalSobolevOperator`: solutions
  whose operator on `W^{1,2}` is injective with closed range are isolated.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1, on regular solutions as zeros of a Fredholm
  section.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on exponential convergence at nondegenerate orbits.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V}

/-- **Exponential convergence at the ends of a Floer pair of pants.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q`, and let the
perturbation and `J(z, x)` be smooth on `S × V`, for `S = ℂ ∖ {0, 1}`. Suppose that beyond `T₀` the
structures `J(z, x)` read in the positive end chart `φ'_r` of every end are `J_r(t, x)`, tamed by
`ω` for `x` in the compact set `B`. Suppose that the suspended Hamiltonian vector field of every end
Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its
evolution is defined, and that every `1`-periodic orbit in `B` of every `H'_r` is nondegenerate.

Let `v` be a Floer pair of pants in `B` whose loops along every end `r` converge uniformly to a loop
`y_r`, which is then a `1`-periodic orbit of `H'_r`. Then `v ∘ φ'_r` and its derivative converge to
those of the stationary cylinder over `y_r` at the rate `C exp(-κ s)`, with the same `C` and `κ > 0`
for all three ends. -/
theorem exists_pos_eventually_norm_comp_positiveEndChart_sub_le_exp_of_mem_floerPairsOfPants
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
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
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a)
    {y : Puncture → ℝ → V}
    (hvy : ∀ r, TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) (y r) atTop) :
    ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ r t,
      ‖(v ∘ positiveEndChart r) (s, t) - y r t‖ +
        ‖fderiv ℝ (v ∘ positiveEndChart r) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t))‖ ≤
            C * Real.exp (-(κ * s)) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  refine exists_pos_eventually_forall_le_mul_exp fun r ↦ ?_
  have hHs := contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r)
    (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3)))
  have hHe := contDiff_uncurry_positiveEndHamiltonian hHs
  -- In the end chart, `v` is a Floer half-cylinder of finite energy.
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := floer_comp_positiveEndChart_of_forall_positiveEndChart_eq (hKH r)
    (hH r) (fun t ↦ (hHs.differentiable (by norm_num)).comp
      (differentiable_const t |>.prodMk differentiable_id))
    ((contDiffOn_of_mem_floerPairsOfPants (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ
      hv).of_le (hle (n := 3))) (by norm_num) (fun _ hz ↦ mapsTo_of_mem_floerPairsOfPants hv hz)
    (fun _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hv) (hJeq r)
  obtain ⟨x, -, -, κ, hκ, C, h⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp hHe
      (periodic_positiveEndHamiltonian (hH r)) isOpen_univ
      (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (hJ.of_le (hle (n := 2)))
        (hJeq r)).contDiffOn (periodic_of_forall_positiveEndChart_eq r (hJeq r)) hB (subset_univ _)
      (hJet r) h₁ h₂ h₃ h₄ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (h₅.trans (setLIntegral_floerEnergyDensity_le_of_mem_floerPairsOfPants hv)))
      (fun x hxper hx hxB ↦ (ω.exists_pos_forall_eq_of_isNondegenerateFixedPt (hL r) hx
        (hnd r x hxper hx hxB)).imp fun _ h ↦ ⟨h.1, fun y hy hy' hxy ↦ h.2 y hy hy' hxy⟩)
      fun x hxper hx hxB _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL r)
        (hHe.of_le (by norm_num)) hx (hnd r x hxper hx hxB)
  -- The orbit found there is the limit `y_r` of the loops.
  obtain rfl : x = y r := funext fun t ↦ by
    refine tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 ?_) ((hvy r).tendsto_at t)
    exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (h.mono fun s hs ↦
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t))
      (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ)
  exact ⟨κ, hκ, C, h⟩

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
    (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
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
    exists_pos_eventually_norm_comp_positiveEndChart_sub_le_exp_of_mem_floerPairsOfPants hKH hH hB
      hJet hJeq hL hnd hKs hKt hJ hv hyv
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

/-- **A regular rigid Floer pair of pants is isolated, on `W^{1,2}`.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q`, and let the
perturbation and `J(z, x)` be smooth on `S × V`, for `S = ℂ ∖ {0, 1}`. Suppose that beyond `T₀` the
structures `J(z, x)` read in the positive end chart `φ'_r` of every end are `J_r(t, x)`, tamed by
`ω` for `x` in the compact set `B`. Suppose that the suspended Hamiltonian vector field of every end
Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its
evolution is defined, and that every `1`-periodic orbit in `B` of every `H'_r` is nondegenerate.

Let `v` be a Floer pair of pants in `B`, with energy at most `E` and with actions tending to `a_r`
along every end `r`, whose linearized operator `D_v : W^{1,2}_0(S) → L²(S)` is injective with closed
range. If `w_k` are Floer pairs of pants with the same bounds and the same actions `a_r` that
converge to `v` in `C¹`, locally uniformly on `S`, then `w_k = v` on `S` for all large `k`. Nothing
is assumed on `J` and `K` at the punctures, or away from `B`, apart from smoothness and the
conditions on the end Hamiltonians. -/
theorem eventually_eqOn_of_mem_floerPairsOfPants_of_injective_floerConformalSobolevOperator
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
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
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a)
    (hinj : Injective
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v))
    (hclosed : IsClosed (range
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v)))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, w k ∈ ω.floerPairsOfPants K J H B E a)
    (hwv : TendstoLocallyUniformlyOn w v l thricePuncturedSphereReal)
    (hdwv : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ v) l
      thricePuncturedSphereReal) :
    ∀ᶠ k in l, EqOn (w k) v thricePuncturedSphereReal := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hs {f : ℝ × ℝ → V} (hf : f ∈ ω.floerPairsOfPants K J H B E a) :=
    (contDiffOn_of_mem_floerPairsOfPants (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ hf).of_le
      (hle (n := 2))
  have hsob (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :=
    exists_forall_norm_le_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPairsOfPants hKH hH hB
      hJet hJeq hL hnd hKs hKt hJ hv hw hwv hdwv p hpt
  obtain ⟨⟨C, hC⟩, hjet, -⟩ := hsob 2 ENNReal.ofNat_ne_top
  -- Convergence in `W^{1,3}` is uniform convergence, by Morrey's estimate.
  have : Fact ((1 : ℝ≥0∞) ≤ ((3 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨M, hM⟩ := hasBoundedGeometry_cylindricalWeight.exists_enorm_le_mul_eLpNorm_orthonormalJet
    (V := V) (p := 3) (by norm_num)
  have hunif : TendstoUniformlyOn w v l thricePuncturedSphereReal := by
    refine EMetric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    have h0 := ENNReal.Tendsto.const_mul (hsob ((3 : ℝ≥0) : ℝ≥0∞) ENNReal.coe_ne_top).2.2
      (.inr (ENNReal.coe_ne_top (r := M)))
    rw [mul_zero] at h0
    filter_upwards [h0.eventually (Iio_mem_nhds hε)] with k hk z hz
    rw [edist_comm, eDist_eq_eNorm_sub]
    exact (hM (w k - v) (((hs (hw k)).sub (hs hv)).of_le one_le_two) z hz).trans_lt hk
  -- The error of the linearization at `v` is quadratic, uniformly on `S`.
  obtain ⟨δ, hδ, A, hA⟩ := exists_pos_forall_mem_floerPairsOfPants_norm_floerLinearization_le hKH hH
    hB hJeq (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2))) hv hC
  refine eventually_eqOn_of_injective_floerConformalSobolevOperator isWeight_cylindricalWeight
    (fun _ ↦ toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal ENNReal.ofNat_ne_top) (hs hv)
    (memLp_floerConformalJetCoeff_of_mem_floerPairsOfPants hKH hH hB hJet hJeq hL hnd hKs hKt hJ hv)
    hinj hclosed (fun k ↦ hs (hw k)) hunif hjet (A := A) ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif δ hδ] with k hk z hz
  refine hA E a (w k) (hw k) z hz ?_
  rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
  exact (hk z hz).le

end TauCeti.SymplecticForm
