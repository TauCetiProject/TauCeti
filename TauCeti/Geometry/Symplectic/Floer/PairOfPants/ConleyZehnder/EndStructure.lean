/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Linearization
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import TauCeti.Geometry.Symplectic.Floer.Sobolev.UnitaryFrame
import TauCeti.Geometry.Symplectic.Floer.Translation.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# The index of a pair of pants with converging ends and arbitrary end structures

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`), and let `u` be a map of the pair
of pants `S = ℂ ∖ {0, 1}` into `F` whose data are, far out on each end `q`, a family `J_q(t)` of
almost complex structures of the end coordinate and the pair-of-pants perturbation of period-one
Hamiltonians `H_q`. Suppose that `u` solves the Floer equation far out on the ends, where it
converges in `C¹`, at an exponential rate, to nondegenerate one-periodic orbits `y_q` of the end
Hamiltonians `H'_q`, as Floer pairs of pants at nondegenerate ends do (in the namespace
`TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical`).
This file proves that the realization `D_u : W^{1,2}_0(S, F) → L²(S, F)` of the linearized Floer
operator is Fredholm, of index

`ind D_u = CZ(H'_0, y_0) + CZ(H'_1, y_1) + CZ(H'_∞, y_∞) - n`

(`isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_exp_of_endStructure`,
in the namespace `TauCeti.SymplecticForm`), for end structures `J_q(t)` compatible with `ω`. The
same formula holds for such maps when the end structures are the complex structure `i`
(`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_exp`),
and for arbitrary end structures when the ends of `u` are exactly the orbits beyond a height
(`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub`).

**Closing the ends by gluing.** The stationary cylinder `v_q(s, t) = y_q(t)` over a nondegenerate
orbit solves the Floer equation of the end data, and its linearized operator is invertible for
every loop of compatible structures (in the namespace `TauCeti.SymplecticForm`,
`isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt_of_compatible`), so it has index `0`.
Gluing `v_q` into the end `q` of `u` along a long neck adds the indices
(`TauCeti.SymplecticForm.eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd`),
so the pre-glued map `TauCeti.Floer.preglueEnd q y_q u v_q R` has the index of `u`. It agrees
with `u` near the other ends and is the orbit `y_q` beyond the neck of the end `q`. Closing the
three ends one after the other gives a map whose ends are the orbits, along which the index is the
formula.

Unlike the case of the structure `i`, the comparison maps leave `u` on the necks, where the data are
the end structures. So the data `J`, `K_s` and `K_t` are asked to be regular on all of `S` and the
end structures to be compatible with `ω` at every point, as they are for the Floer data of the
product, rather than only along `u`.

## Main results

* `isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_exp_of_endStructure`,
  in the namespace `TauCeti.SymplecticForm`: the index formula for a pair of pants converging
  exponentially to its orbits, for compatible structures on the ends.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of the pair-of-pants operator.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Chapter 10, on the index of glued Cauchy–Riemann operators.
-/

public section

noncomputable section

open Complex Real Function Set Filter MeasureTheory
open scoped Topology Manifold NNReal ENNReal

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

section Stationary

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Along the stationary cylinder `v(s, t) = y(t)` over a one-periodic orbit `y` of a period-one
Hamiltonian `H_t`, with a period-one family of structures `J_t`, the coefficient field on jets of
the linearized operator of the datum `H_t dt` is bounded: it only depends on `t`, through the loops
`J_t(y(t))` and `dX_{H_t}(y(t))`. -/
private theorem exists_forall_norm_floerJetCoeff_comp_snd_le (ω : SymplecticForm V)
    {Jq : ℝ → V → AlmostComplexStructure V} {He : ℝ → V → ℝ} (hHe : Periodic He 1) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (He t) (y t)) t) (hyp : Periodic y 1)
    (hJqp : Periodic Jq 1)
    (hJc : Continuous fun t ↦ (Jq t (y t)).toLinearMap.toContinuousLinearMap)
    (hS : Continuous fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (He t)) (y t)) :
    ∃ B, ∀ ζ, ‖ω.floerJetCoeff (fun p x ↦ (Jq p.2 x).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ He p.2) (fun ζ ↦ y ζ.2) ζ‖ ≤ B := by
  rw [floerJetCoeff_eq_stationaryJetCoeff ω Jq He hy]
  have hg : Periodic (fun t ↦ stationaryJetCoeff (fun t ↦ Jq t (y t))
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (He t)) (y t)) (0, t)) 1 := fun t ↦
    ContinuousLinearMap.ext fun v ↦ by simp only [stationaryJetCoeff_apply, hJqp t, hyp t, hHe t]
  obtain ⟨B, hB⟩ := (isCompact_singleton.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1) (continuous_stationaryJetCoeff hJc hS).continuousOn
  refine ⟨B, fun ζ ↦ ?_⟩
  obtain ⟨t, ht, hζt⟩ := hg.exists_mem_Ico₀ one_pos ζ.2
  rw [stationaryJetCoeff_eq_of_snd_eq (z := ζ) (z' := (0, ζ.2)) rfl]
  exact (congrArg norm hζt).trans_le
    (hB (0, t) (Set.mk_mem_prod (Set.mem_singleton _) (Ico_subset_Icc_self ht)))

end Stationary

section Index

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

attribute [local instance] InnerProductSpace.complexToReal

/-- The map `u` converges on the end `q`, read in the positive end chart `φ'_q`, to the loop `y`
in `C¹` at an exponential rate: `‖u(φ'_q(s, t)) - y(t)‖` and the distance from `d(u ∘ φ'_q)(s, t)`
to the derivative `(σ, τ) ↦ τ X_{H'_q(t)}(y(t))` of the stationary cylinder are at most `C e^{-κ s}`
for `t ∈ [0, 1]` and all large `s`. -/
private def ConvergesExpAt (H : Puncture → ℝ → F → ℝ) (q : Puncture) (y : ℝ → F)
    (u : ℝ × ℝ → F) : Prop :=
  ∃ C κ : ℝ, 0 < κ ∧
    (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - y t‖ ≤ C * Real.exp (-(κ * s))) ∧
    ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y t))‖ ≤
          C * Real.exp (-(κ * s))

/-- **The operator along a map converging exponentially to its orbits.** For data on `S` that are
regular everywhere and agree with end structures `J_q(t)` and the pair-of-pants perturbation of `H`
beyond the height `T`, and a map `u`, `C¹` on `S`, along which `J` is compatible with `ω`, which
solves the Floer equation beyond `T` and converges exponentially to nondegenerate orbits `y_q`, the
realization of the linearized Floer operator along `u` is Fredholm and its coefficients are
essentially bounded. -/
private theorem isFredholm_and_memLp_of_convergesExpAt {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hyp : ∀ q, Periodic (y q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (y q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, x))
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJec : ∀ q t x, (imInnerSymplecticForm F).Compatible (Je q t x))
    (hJx : ∀ q, ContDiff ℝ 2 fun t ↦ (Je q t (y q t)).toLinearMap.toContinuousLinearMap)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContDiffAt ℝ 2 (uncurry Ks) (z, x))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContDiffAt ℝ 2 (uncurry Kt) (z, x)) {T : ℝ}
    (hJr : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, T ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I)
    {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hc : ∀ z ∈ thricePuncturedSphereReal, (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, T ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F))
    (hexp : ∀ q, ConvergesExpAt H q (y q) u) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff cylindricalWeight
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
      (volume.restrict thricePuncturedSphereReal) := by
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hu₁ (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : ContDiffAt ℝ 1 u z :=
    hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)
  -- Exponential convergence makes the loops converge, with slice defects tending to zero.
  unfold ConvergesExpAt at hexp
  choose C κ hκ hux hdux using hexp
  have hend (q : Puncture) :=
    tendstoUniformlyOn_and_sliceDefect_of_norm_sub_le_exp (hHs₂ q) (hy q) (hκ q) (hux q) (hdux q)
  exact ⟨isFredholm_floerConformalSobolevOperator_pairOfPants _ imInnerSymplecticForm_apply hH hHs
    hX hy hyp hnd hJe (fun q t ↦ hJec q t _) hJx hJr hK (fun z hz ↦ hJ z hz (u z))
    (fun z hz ↦ hKs z hz (u z)) (fun z hz ↦ hKt z hz (u z)) hu₁ hc hF (fun q ↦ (hend q).1)
    (fun q ↦ (hend q).2),
    memLp_floerConformalJetCoeff_pairOfPants_of_tendstoUniformlyOn _ hH hHs₂
    (fun q ↦ (continuous_iff_continuousAt.2 fun t ↦ (hy q t).continuousAt).continuousOn) hJe hJr
    hK (fun z hz ↦ hJ z hz (u z)) (fun z hz ↦ hKs z hz (u z)) (fun z hz ↦ hKt z hz (u z)) hu₁ hF
    (fun q ↦ (hend q).1) (fun q ↦ (hend q).2)⟩

/-- **The stationary cylinder over a nondegenerate orbit.** For a nondegenerate one-periodic orbit
`y` of the end Hamiltonian `H'_q` and a `C¹` family of structures `J_q(t)` of period one, compatible
with `ω` and `C²` along `y`, the stationary cylinder `v(s, t) = y(t)` solves the Floer equation of
the end data, the coefficients of its linearized operator are bounded, and the realization of that
operator on `W^{1,2}` is invertible. -/
private theorem stationary_end {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    {q : Puncture} (hHs : ContDiff ℝ 3 (uncurry (H q))) {Λ : ℝ≥0}
    (hX : LipschitzWith Λ ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t)
    (hyp : Periodic y 1)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) hX
        0 1) (y 0))
    {Jq : ℝ → F → AlmostComplexStructure F} (hJqp : Periodic Jq 1)
    (hJqc : ∀ t, (imInnerSymplecticForm F).Compatible (Jq t (y t)))
    (hJqx : ContDiff ℝ 2 fun t ↦ (Jq t (y t)).toLinearMap.toContinuousLinearMap) :
    (∀ z, (imInnerSymplecticForm F).floerOperator
      (fun p x ↦ (Jq p.2 x).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) (fun ζ ↦ y ζ.2) z = 0) ∧
    (∃ B, ∀ ζ, ‖(imInnerSymplecticForm F).floerJetCoeff
      (fun p x ↦ (Jq p.2 x).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) (fun ζ ↦ y ζ.2) ζ‖ ≤ B) ∧
    ((imInnerSymplecticForm F).floerSobolevOperator 2
      (fun p x ↦ (Jq p.2 x).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) (fun ζ ↦ y ζ.2)).IsInvertible := by
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt
  refine ⟨fun z ↦ ((imInnerSymplecticForm F).floerOperator_eq_zero_iff (fun p x ↦ Jq p.2 x) _ _ _
    _).2 (((imInnerSymplecticForm F).isComplexLinearMap_perturbedFDeriv_comp_snd_iff
      (hy _).differentiableAt).2 (hy _).deriv), ?_, ?_⟩
  · exact exists_forall_norm_floerJetCoeff_comp_snd_le _ (periodic_positiveEndHamiltonian (hH q)) hy
      hyp hJqp hJqx.continuous
      ((imInnerSymplecticForm F).continuous_fderiv_hamiltonianVectorField_positiveEndHamiltonian
        (hHs.of_le (by norm_num)) hyc)
  · exact isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt_of_compatible
      (imInnerSymplecticForm F) hX (contDiff_uncurry_positiveEndHamiltonian hHs)
      (periodic_positiveEndHamiltonian (hH q)) hy hyp (J := Jq)
      (J₀ := AlmostComplexStructure.ofComplexModule F)
      imInnerSymplecticForm_apply_ofComplexModule_eq_inner (Φ := ContinuousLinearEquiv.refl ℝ F)
      (fun v ↦ by simp) (fun v w ↦ imInnerSymplecticForm_apply v w) hJqc hJqx
      (fun t ↦ by simp only [hJqp t, hyp t]) le_rfl ENNReal.ofNat_ne_top hnd

/-- The stationary cylinder `(s, t) ↦ y(t)` over an orbit `y` of `H'_q` has the derivative
`(σ, τ) ↦ τ X_{H'_q(t)}(y(t))`. -/
private theorem fderiv_orbit_comp_snd {H : Puncture → ℝ → F → ℝ} {q : Puncture} {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y t)) t)
    (ζ : ℝ × ℝ) :
    fderiv ℝ (fun ζ : ℝ × ℝ ↦ y ζ.2) ζ =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((imInnerSymplecticForm F).hamiltonianVectorField
        (positiveEndHamiltonian H q ζ.2) (y ζ.2)) := by
  refine ((hy ζ.2).hasFDerivAt.comp ζ hasFDerivAt_snd).fderiv.trans ?_
  exact ContinuousLinearMap.ext fun v ↦ by simp

/-- **Gluing a stationary cylinder keeps the index.** Under the hypotheses of `exists_closeEnd`
below, for every large `R` the linearized operator along the map `preglueEnd q y_q u v_q R`, the
stationary cylinder `v_q(s, t) = y_q(t)` glued into the end `q` of `u`, has the index of the
operator along `u`: the indices add, and the operator along `v_q` is invertible. -/
private theorem eventually_index_preglueEnd_orbit_eq {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hyp : ∀ q, Periodic (y q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (y q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, x))
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJec : ∀ q t x, (imInnerSymplecticForm F).Compatible (Je q t x))
    (hJx : ∀ q, ContDiff ℝ 2 fun t ↦ (Je q t (y q t)).toLinearMap.toContinuousLinearMap)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContDiffAt ℝ 2 (uncurry Ks) (z, x))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContDiffAt ℝ 2 (uncurry Kt) (z, x)) {T : ℝ}
    (hT : 2 ≤ T) (hJr : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, T ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I)
    (q : Puncture) {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hc : ∀ z ∈ thricePuncturedSphereReal, (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hF : ∀ p, ∀ z ∈ thricePuncturedSphereReal, T ≤ (positiveEndCoord p z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F))
    (hexp : ∀ p, ConvergesExpAt H p (y p) u) :
    ∀ᶠ R in atTop,
      ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q (y q) u (fun ζ : ℝ × ℝ ↦ y q ζ.2) R)).index =
      ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u).index := by
  have hv : ContDiff ℝ 1 (fun ζ : ℝ × ℝ ↦ y q ζ.2) :=
    ((contDiff_of_hasDerivAt_hamiltonianVectorField _ (n := 2)
      (contDiff_uncurry_positiveEndHamiltonian (hHs q)) (hy q)).of_le (by norm_num)).comp
        contDiff_snd
  -- The end structures have period one, and the stationary cylinder over `y_q` has an invertible
  -- linearized operator.
  have hJep : Periodic (Je q) 1 := fun t ↦
    (hJr q (T, t + 1) le_rfl).symm.trans
      ((congrArg J (positiveEndChart_add_one q T t)).trans (hJr q (T, t) le_rfl))
  obtain ⟨hvF, ⟨Bv, hvB⟩, hDv⟩ := stationary_end hH (hHs q) (hX q) (hy q) (hyp q) (hnd q) hJep
    (fun t ↦ hJec q t _) (hJx q)
  -- The operator along `u` is Fredholm, and `u` and the stationary cylinder converge to `y_q` at
  -- the same exponential rate, with a nonnegative constant.
  obtain ⟨hDu, hM⟩ := isFredholm_and_memLp_of_convergesExpAt hH hHs hX hy hyp hnd hJ hJe hJec hJx
    hKs hKt hJr hK hu hc hF hexp
  obtain ⟨C₀, κ, hκ, hux, hdux⟩ := hexp q
  have hCe (s : ℝ) : C₀ * Real.exp (-(κ * s)) ≤ max C₀ 0 * Real.exp (-(κ * s)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hC₀ (s : ℝ) : 0 ≤ max C₀ 0 * Real.exp (κ * s) :=
    mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  -- Gluing adds the indices, and the operator along the stationary cylinder has index `0`.
  filter_upwards [eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd
    (imInnerSymplecticForm F) hH q ((hHs q).of_le (by norm_num)) (hJe q) hJep hJ hT (hJr q) hKs hKt
    (fun ζ hζ ↦ hK q _ (positiveEndChart_mem_thricePuncturedSphereReal (by linarith))
      (by rwa [fst_positiveEndCoord_positiveEndChart]))
    (hy q) (hyp q) hu
    (fun ζ hζ ↦ hF q _ (positiveEndChart_mem_thricePuncturedSphereReal (by linarith))
      (by rwa [fst_positiveEndCoord_positiveEndChart]))
    hv (fun _ ↦ hyp q) hvF hvB hκ (hux.mono fun s hs t ht ↦ (hs t ht).trans (hCe s))
    (hdux.mono fun s hs t ht ↦ (hs t ht).trans (hCe s))
    (.of_forall fun s t _ ↦ by rw [sub_self, norm_zero]; exact hC₀ s)
    (.of_forall fun s t _ ↦ by rw [fderiv_orbit_comp_snd (hy q), sub_self, norm_zero]; exact hC₀ s)
    hM hDu hDv.isFredholm] with R hR
  rw [hR.2, ContinuousLinearMap.index_eq_zero_of_bijective _ hDv.bijective, add_zero]

/-- **The glued map converges exponentially.** For `R > 1`, if `u` converges exponentially to the
orbits `y_p` on every end, so does the map `preglueEnd q y_q u v_q R` with the stationary cylinder
`v_q(s, t) = y_q(t)` glued into the end `q`: on the end `q` it is `y_q` beyond the neck, and on the
other ends it agrees with `u`. -/
private theorem convergesExpAt_preglueEnd_orbit {H : Puncture → ℝ → F → ℝ} {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hyp : ∀ q, Periodic (y q) 1) (q : Puncture) {u : ℝ × ℝ → F}
    (hexp : ∀ p, ConvergesExpAt H p (y p) u) {R : ℝ} (hR : 1 < R) (p : Puncture) :
    ConvergesExpAt H p (y p) (preglueEnd q (y q) u (fun ζ : ℝ × ℝ ↦ y q ζ.2) R) := by
  by_cases hpq : p = q
  · -- Beyond the neck the glued map is the orbit, so both distances vanish.
    rw [hpq]
    have hwq (ζ : ℝ × ℝ) (hζ : R + 1 ≤ ζ.1) :
        preglueEnd q (y q) u (fun ζ : ℝ × ℝ ↦ y q ζ.2) R (positiveEndChart q ζ) = y q ζ.2 :=
      preglueEnd_positiveEndChart_of_add_one_le (hyp q) (fun _ ↦ hyp q) (by linarith) hζ ζ.2
    refine ⟨0, 1, one_pos, ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop (R + 1)] with s hs t _
      rw [Function.comp_apply, hwq (s, t) hs]
      simp
    · filter_upwards [eventually_gt_atTop (R + 1)] with s hs t _
      have heq : preglueEnd q (y q) u (fun ζ : ℝ × ℝ ↦ y q ζ.2) R ∘ positiveEndChart q =ᶠ[𝓝 (s, t)]
          fun ζ : ℝ × ℝ ↦ y q ζ.2 := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
          (show R + 1 < (s, t).1 from hs)] with ζ hζ using hwq ζ hζ.le
      rw [heq.fderiv_eq, fderiv_orbit_comp_snd (hy q)]
      simp
  · -- Near the end `p` the glued map is `u`.
    obtain ⟨C, κ, hκ, h₁, h₂⟩ := hexp p
    refine ⟨C, κ, hκ, ?_, ?_⟩
    · filter_upwards [h₁, eventually_gt_atTop 0] with s hs hs0 t ht
      rw [(preglueEnd_comp_positiveEndChart_eventuallyEq_of_ne hpq (ζ := (s, t)) hs0
        hR).eq_of_nhds]
      exact hs t ht
    · filter_upwards [h₂, eventually_gt_atTop 0] with s hs hs0 t ht
      rw [(preglueEnd_comp_positiveEndChart_eventuallyEq_of_ne hpq (ζ := (s, t)) hs0
        hR).fderiv_eq]
      exact hs t ht

/-- **The glued map solves the Floer equation on the ends.** For `R ≥ T + 1`, if `u` solves the
Floer equation beyond the height `T` of every end, the map `w = preglueEnd q y_q u v_q R` with the
stationary cylinder `v_q(s, t) = y_q(t)` glued into the end `q` solves it beyond the height
`R + 2` of every end, and `J` is compatible with `ω` along `w` when it is along `u` and the end
structures are compatible. -/
private theorem compatible_and_isComplexLinearMap_preglueEnd_orbit {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hyp : ∀ q, Periodic (y q) 1)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
    (hJec : ∀ q t x, (imInnerSymplecticForm F).Compatible (Je q t x)) {Ks Kt : ℝ × ℝ → F → ℝ}
    {T : ℝ} (hT : 2 ≤ T) (hJr : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, T ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I)
    (q : Puncture) {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hc : ∀ z ∈ thricePuncturedSphereReal, (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hF : ∀ p, ∀ z ∈ thricePuncturedSphereReal, T ≤ (positiveEndCoord p z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F))
    {R : ℝ} (hR : T + 1 ≤ R) :
    (∀ z ∈ thricePuncturedSphereReal, (imInnerSymplecticForm F).Compatible
      (J z (preglueEnd q (y q) u (fun ζ : ℝ × ℝ ↦ y q ζ.2) R z))) ∧
    ∀ p, ∀ z ∈ thricePuncturedSphereReal, R + 2 ≤ (positiveEndCoord p z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (preglueEnd q (y q) u (fun ζ : ℝ × ℝ ↦ y q ζ.2) R z))
        ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt
          (preglueEnd q (y q) u (fun ζ : ℝ × ℝ ↦ y q ζ.2) R) z : ℝ × ℝ →ₗ[ℝ] F) := by
  refine ⟨fun z hz ↦ ?_, fun p z hz hzp ↦ ?_⟩
  · -- Where the glued map leaves `u`, the structures are the compatible end structures.
    by_cases h : (positiveEndCoord q z).1 ≤ R - 1
    · rw [preglueEnd_of_le h]
      exact hc z hz
    · replace h := not_le.1 h
      have hJz : J z = Je q (positiveEndCoord q z).2 := by
        rw [← hJr q (positiveEndCoord q z) (by linarith),
          positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord (by linarith)]
      rw [hJz]
      exact hJec q _ _
  by_cases hpq : p = q
  · -- Beyond the neck of the end `q` the glued map is the orbit `y_q`.
    rw [hpq] at hzp
    have hyq : ContDiff ℝ 1 (y q) := (contDiff_of_hasDerivAt_hamiltonianVectorField _ (n := 2)
      (contDiff_uncurry_positiveEndHamiltonian (hHs q)) (hy q)).of_le (by norm_num)
    have hw := contDiffOn_preglueEnd (q := q) hyq (hyp q) hu (hyq.comp contDiff_snd)
      (fun _ ↦ hyp q) (by linarith : (1 : ℝ) ≤ R)
    exact isComplexLinearMap_perturbedFDeriv_of_comp_positiveEndChart_eq hH
      (fun p t ↦ (((hHs p).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).differentiable
        two_ne_zero).comp ((differentiable_const t).prodMk differentiable_id))
      (T := R + 1) (by linarith) (fun ζ hζ ↦ hJr q ζ (by linarith))
      (fun z hz hzT ↦ hK q z hz (by linarith)) (hy q)
      (fun ζ hζ ↦ preglueEnd_positiveEndChart_of_add_one_le (hyp q) (fun _ ↦ hyp q)
        (by linarith) hζ ζ.2) hz (by linarith)
      ((hw.differentiableOn one_ne_zero z hz).differentiableAt
        (isOpen_thricePuncturedSphereReal.mem_nhds hz))
  · -- Near the end `p` the glued map is `u`.
    have heq := preglueEnd_eventuallyEq_of_ne (x := y q) (v := fun ζ : ℝ × ℝ ↦ y q ζ.2) (u := u)
      hpq hz (by linarith) (by linarith : 1 < R)
    rw [heq.eq_of_nhds, (imInnerSymplecticForm F).perturbedFDeriv_congr_of_eventuallyEq Ks Kt heq]
    exact hF p z hz (by linarith)

/-- **Closing one end.** Let `u` be `C¹` on `S`, with `J` compatible with `ω` along `u`, solve the
Floer equation beyond the height `T` of every end and converge there exponentially to the
nondegenerate orbits `y_p`, and let `u ∘ φ'_p = y_p` beyond `T` on the ends `p ∈ P`. Gluing the
stationary cylinder over `y_q` into the end `q` gives a map `w` with the same properties, for a
larger height `T'` and the ends `insert q P`, along which the linearized operator has the index of
the operator along `u`. -/
private theorem exists_closeEnd {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hyp : ∀ q, Periodic (y q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (y q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, x))
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJec : ∀ q t x, (imInnerSymplecticForm F).Compatible (Je q t x))
    (hJx : ∀ q, ContDiff ℝ 2 fun t ↦ (Je q t (y q t)).toLinearMap.toContinuousLinearMap)
    {Ks Kt : ℝ × ℝ → F → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContDiffAt ℝ 2 (uncurry Ks) (z, x))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContDiffAt ℝ 2 (uncurry Kt) (z, x)) {T : ℝ}
    (hT : 2 ≤ T) (hJr : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, T ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I)
    (q : Puncture) {P : Set Puncture} {u : ℝ × ℝ → F}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hc : ∀ z ∈ thricePuncturedSphereReal, (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hF : ∀ p, ∀ z ∈ thricePuncturedSphereReal, T ≤ (positiveEndCoord p z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F))
    (hexp : ∀ p, ConvergesExpAt H p (y p) u)
    (hP : ∀ p ∈ P, ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → u (positiveEndChart p ζ) = y p ζ.2) :
    ∃ w : ℝ × ℝ → F, ∃ T' ≥ T, ContDiffOn ℝ 1 w thricePuncturedSphereReal ∧
      (∀ z ∈ thricePuncturedSphereReal, (imInnerSymplecticForm F).Compatible (J z (w z))) ∧
      (∀ p, ∀ z ∈ thricePuncturedSphereReal, T' ≤ (positiveEndCoord p z).1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (w z))
          ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt w z : ℝ × ℝ →ₗ[ℝ] F)) ∧
      (∀ p, ConvergesExpAt H p (y p) w) ∧
      (∀ p ∈ insert q P, ∀ ζ : ℝ × ℝ, T' ≤ ζ.1 → w (positiveEndChart p ζ) = y p ζ.2) ∧
      ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt w).index =
      ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u).index := by
  -- Glue the stationary cylinder over `y_q` into the end `q` along a long neck.
  obtain ⟨R, hind, hR⟩ := ((eventually_index_preglueEnd_orbit_eq hH hHs hX hy hyp hnd hJ hJe hJec
    hJx hKs hKt hT hJr hK q hu hc hF hexp).and (eventually_ge_atTop (T + 1))).exists
  have hyq : ContDiff ℝ 1 (y q) := (contDiff_of_hasDerivAt_hamiltonianVectorField _ (n := 2)
    (contDiff_uncurry_positiveEndHamiltonian (hHs q)) (hy q)).of_le (by norm_num)
  obtain ⟨hcw, hFw⟩ := compatible_and_isComplexLinearMap_preglueEnd_orbit hH hHs hy hyp hJec hT hJr
    hK q hu hc hF hR
  refine ⟨_, R + 2, by linarith, contDiffOn_preglueEnd hyq (hyp q) hu (hyq.comp contDiff_snd)
    (fun _ ↦ hyp q) (by linarith), hcw, hFw,
    convergesExpAt_preglueEnd_orbit hy hyp q hexp (by linarith), fun p hp ζ hζ ↦ ?_, hind⟩
  -- The glued map is `y_q` beyond the neck of the end `q`, and `u` near the other ends.
  by_cases hpq : p = q
  · rw [hpq]
    exact preglueEnd_positiveEndChart_of_add_one_le (hyp q) (fun _ ↦ hyp q) (by linarith)
      (by linarith) ζ.2
  · rw [(preglueEnd_eventuallyEq_of_ne hpq (positiveEndChart_mem_thricePuncturedSphereReal
      (by linarith)) (by rw [fst_positiveEndCoord_positiveEndChart]; linarith)
      (by linarith)).eq_of_nhds]
    exact hP p ((Set.mem_insert_iff.1 hp).resolve_left hpq) ζ (by linarith)

/-- **The index of a pair of pants converging to its orbits, for compatible end structures.** Let
`F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫`, and let `H_q` be period-one, jointly `C³` Hamiltonians on the
three ends `q` of the pair of pants `S = ℂ ∖ {0, 1}`, whose end Hamiltonians `H'_q`, read in the
positive end charts, have globally Lipschitz vector fields and nondegenerate one-periodic orbits
`y_q`. Let `(J, K_s, K_t)` be data on `S`, with `J` tame and `C¹` and `(K_s, K_t)` `C²` at every
point of `S × F`, which agree beyond the height `R` of every end `q` with a `C¹` family `J_q(t)` of
structures compatible with `ω`, `C²` in `t` along `y_q`, and with the pair-of-pants perturbation of
`H`. Let `u` be `C¹` on `S`, with `J` compatible with `ω` along `u`, and let `u` solve the Floer
equation beyond the height `R` of every end, where `u ∘ φ'_q` converges to `y_q` in `C¹` at an
exponential rate: `‖u(φ'_q(s, t)) - y_q(t)‖` and the distance from `d(u ∘ φ'_q)(s, t)` to the
derivative `(σ, τ) ↦ τ X_{H'_q(t)}(y_q(t))` of the stationary cylinder are at most `C_q e^{-κ_q s}`
on `t ∈ [0, 1]` for all large `s`. Then the realization `D_u : W^{1,2}_0(S, F) → L²(S, F)` of the
linearized Floer operator of `(J, K_s, K_t)` along `u` is Fredholm, of index

`ind D_u = CZ(H'_0, y_0) + CZ(H'_1, y_1) + CZ(H'_∞, y_∞) - n`.

Floer pairs of pants converge to nondegenerate orbits in this way (in the namespace
`TauCeti.SymplecticForm`,
`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_endChart_of_cylindrical`). For the
complex structure `i` on the ends this is
`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_exp`, in
the same namespace, which asks for regularity and compatibility only along `u`. -/
theorem isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_exp_of_endStructure
    {H : Puncture → ℝ → F → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {Λ : Puncture → ℝ≥0}
    (hX : ∀ q, LipschitzWith (Λ q) ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
      (positiveEndHamiltonian H q)))
    {y : Puncture → ℝ → F}
    (hy : ∀ q t, HasDerivAt (y q)
      ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (hyp : ∀ q, Periodic (y q) 1)
    (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q)
        0 1) (y q 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
    {R : ℝ} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, x))
    (hJt : ∀ z x, (imInnerSymplecticForm F).Tames (J z x))
    (hJe : ∀ q, ContDiff ℝ 1 fun p : ℝ × F ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJec : ∀ q t x, (imInnerSymplecticForm F).Compatible (Je q t x))
    (hJx : ∀ q, ContDiff ℝ 2 fun t ↦ (Je q t (y q t)).toLinearMap.toContinuousLinearMap)
    (hJr : ∀ q (ζ : ℝ × ℝ), R ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2)
    (hJc : ∀ z ∈ thricePuncturedSphereReal, (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContDiffAt ℝ 2 (uncurry Ks) (z, x))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContDiffAt ℝ 2 (uncurry Kt) (z, x))
    (hK : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I)
    (hF : ∀ q, ∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F))
    {C κ : Puncture → ℝ} (hκ : ∀ q, 0 < κ q)
    (hux : ∀ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - y q t‖ ≤ C q * Real.exp (-(κ q * s)))
    (hdux : ∀ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        ((imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H q t)
          (y q t))‖ ≤ C q * Real.exp (-(κ q * s))) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) =
      ∑ q, (imInnerSymplecticForm F).orbitConleyZehnderIndex
          (contDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num)))
          (continuous_iff_continuousAt.2 fun t ↦ (hy q t).continuousAt) -
        Module.finrank ℂ F := by
  have hexp : ∀ q, ConvergesExpAt H q (y q) u := fun q ↦ ⟨C q, κ q, hκ q, hux q, hdux q⟩
  have hT : (2 : ℝ) ≤ max R 2 := le_max_right _ _
  have hRT : R ≤ max R 2 := le_max_left _ _
  have hJr' {T : ℝ} (h : max R 2 ≤ T) :
      ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → J (positiveEndChart q ζ) = Je q ζ.2 :=
    fun q ζ hζ ↦ hJr q ζ (by linarith)
  have hK' {T : ℝ} (h : max R 2 ≤ T) :
      ∀ q, ∀ z ∈ thricePuncturedSphereReal, T ≤ (positiveEndCoord q z).1 →
        Ks z = (fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1) ∧
          Kt z = fun x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x I :=
    fun q z hz hzT ↦ hK q z hz (by linarith)
  have hF' : ∀ q, ∀ z ∈ thricePuncturedSphereReal, max R 2 ≤ (positiveEndCoord q z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        ((imInnerSymplecticForm F).perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] F) :=
    fun q z hz hzT ↦ hF q z hz (by linarith)
  -- Close the three ends one after the other; each step keeps the index.
  obtain ⟨w₁, T₁, hT₁, hw₁, hc₁, hF₁, hexp₁, hP₁, hind₁⟩ := exists_closeEnd hH hHs hX hy hyp hnd
    hJ hJe hJec hJx hKs hKt hT (hJr' le_rfl) (hK' le_rfl) zero (P := ∅) hu hJc hF' hexp
    (by simp)
  obtain ⟨w₂, T₂, hT₂, hw₂, hc₂, hF₂, hexp₂, hP₂, hind₂⟩ := exists_closeEnd hH hHs hX hy hyp hnd
    hJ hJe hJec hJx hKs hKt (hT.trans hT₁) (hJr' hT₁) (hK' hT₁) one hw₁ hc₁ hF₁ hexp₁ hP₁
  obtain ⟨w₃, T₃, hT₃, hw₃, hc₃, -, -, hP₃, hind₃⟩ := exists_closeEnd hH hHs hX hy hyp hnd
    hJ hJe hJec hJx hKs hKt ((hT.trans hT₁).trans hT₂) (hJr' (hT₁.trans hT₂))
    (hK' (hT₁.trans hT₂)) inf hw₂ hc₂ hF₂ hexp₂ hP₂
  -- All three ends of the last map are the orbits, where the formula holds.
  have hT₁₃ : max R 2 ≤ T₃ := (hT₁.trans hT₂).trans hT₃
  obtain ⟨-, hindw⟩ :=
    isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub
      hH hHs hX hy hyp hnd (fun z hz ↦ hJ z hz (w₃ z)) hJt hJe (hJr' hT₁₃) hc₃ hw₃
      (fun q ↦ hP₃ q (by cases q <;> simp)) (fun z hz ↦ hKs z hz (w₃ z))
      (fun z hz ↦ hKt z hz (w₃ z)) (hK' hT₁₃)
  refine ⟨(isFredholm_and_memLp_of_convergesExpAt hH hHs hX hy hyp hnd hJ hJe hJec hJx hKs hKt
    (hJr' le_rfl) (hK' le_rfl) hu hJc hF' hexp).1, ?_⟩
  rw [← hind₁, ← hind₂, ← hind₃]
  exact hindw

end Index

end TauCeti.SymplecticForm
