/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Model
import TauCeti.Analysis.Sobolev.Conformal.Compact
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Cylinder
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.SemiFredholm
import TauCeti.Geometry.Symplectic.Hamiltonian.Quadratic.Loop

/-!
# The index of a Cauchy–Riemann operator on the pair of pants with nondegenerate asymptotics

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫`, and let `S = ℂ ∖ {0, 1}` be the pair of pants with its
cylindrical weight `ρ`. This file proves the index formula for a first-order operator

`D ξ = ∂s ξ + i ∂t ξ + C(z) ξ`

on `S` whose zeroth-order term, read on each end `q` in the positive end chart `φ'_q`, approaches
the asymptotic operator `i (d/dt - S_q(t))` of a nondegenerate loop `S_q`: its realization
`W^{1,2}_0(S, F) → L²(S, F)` is Fredholm, of index

`ind D = CZ(Ψ_0) + CZ(Ψ_1) + CZ(Ψ_∞) - n`,

where `Ψ_q` is the propagator on `[0, 1]` of `ζ' = S_q(t) ζ`
(`TauCeti.Floer.isFredholm_jetOperator_comp_subtypeL_and_index_eq_sum_conleyZehnderIndex_sub`).
The operator is given by its coefficient field `M` on the conformal jets `(√ρ ξ, ∂s ξ, ∂t ξ)`, as
the realizations of `TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal` are, and the hypothesis
on the ends says that `M`, read along `φ'_q` through the jet coefficient of the transfer, comes
uniformly close to the end model `TauCeti.Floer.endModelCoeff q i S_q` far out on the end. Nothing
is assumed of `C` beyond essential boundedness of `M`: it need not be the linearization of a
Hamiltonian perturbation along a map into `F`. This is the form the linearized Floer operator along
a pair of pants in a symplectic manifold takes once it is read in a unitary frame of the pulled-back
tangent bundle, which carries the almost complex structure to `i` and the asymptotic operators of
the end orbits to loops `S_q`. It is the pair-of-pants counterpart of the index formula for
cylinders,
`TauCeti.Floer.index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub`.

The proof compares `D` with the linearized operator of a pair of pants in `F` with the same
asymptotics. Each loop `S_q` is the linearized Hamiltonian vector field of a one-periodic end
Hamiltonian `G_q` along its constant orbit at the origin, and `G_q` has a global flow
(`TauCeti.SymplecticForm.exists_periodic_hamiltonianVectorField_eq_apply_of_mem_ball`). Along the
constant map `0`, the linearized operator of the pair-of-pants datum of these Hamiltonians, with
the structure `i`, is Fredholm of index `∑ CZ(G_q, 0) - n` (in the namespace
`TauCeti.SymplecticForm`,
`isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub`), and
`CZ(G_q, 0)` is the index of the propagator `Ψ_q`. Far out on each end its coefficient field is
also close to the end model of `S_q`
(`TauCeti.SymplecticForm.eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt`),
so the two coefficient fields come together off compact subsets of `S`
(`TauCeti.Floer.exists_isCompact_forall_norm_sub_le_of_comp_transferCoeff`). They have the same
principal part `∂s + i ∂t`, so the two operators differ by a compact operator and have the same
index (`TauCeti.ConformalSobolev.isFredholm_and_index_eq_of_tendsto_zero`).

The loops `S_q` are assumed `C³` only because of this proof: the vector-space formula it compares
with needs `C³` end Hamiltonians, and the cut-off Hamiltonians are exactly as smooth as the loops.
The index formula itself needs only continuous loops, as for cylinders. Removing the assumption
needs an approximation of the `S_q` by smooth nondegenerate loops with the same Conley–Zehnder
indices, together with the stability of the Fredholm index under the resulting perturbation of
`M`. Until that is done, `C³` loops are a temporary restriction of the theorem.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix C, on the Riemann–Roch theorem for real
  Cauchy–Riemann operators on surfaces with cylindrical ends.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of the pair-of-pants operator.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the index of `∂s + J ∂t + S`, which depends only on the
  asymptotic operators.
-/

public section

noncomputable section

open Complex Function Set Filter MeasureTheory Metric TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.SymplecticForm
open scoped Topology Manifold NNReal ENNReal InnerProductSpace

namespace TauCeti.Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

attribute [local instance] InnerProductSpace.complexToReal

variable {S : Puncture → ℝ → F →L[ℝ] F} {B : Puncture → F →L[ℝ] F}

/-- **End Hamiltonians realizing nondegenerate loops.** For one-periodic `C³` loops `S_q` of
infinitesimally symplectic maps whose return maps have no eigenvalue `1`, there are one-periodic,
jointly `C³` Hamiltonians `H_q` on the ends of the pair of pants whose end Hamiltonians `H'_q` have
globally Lipschitz suspended vector fields, the origin as a nondegenerate constant one-periodic
orbit, and `dX_{H'_q(t)}(0) = S_q(t)`, so that the Conley–Zehnder index of that orbit is the index
of the propagator `Ψ_q` of `S_q`. -/
private theorem exists_endHamiltonian_of_loop {Ψ : ∀ q, Path 1 (B q)}
    (hΨ : ∀ q t u v, imInnerSymplecticForm F (Ψ q t u) (Ψ q t v) = imInnerSymplecticForm F u v)
    (hSs : ∀ q, ContDiff ℝ 3 (S q))
    (hSp : ∀ q, Periodic (S q) 1)
    (hSω : ∀ q t v w, (⟪S q t v, w⟫_ℂ).im + (⟪v, S q t w⟫_ℂ).im = 0)
    (hnd : ∀ q, ¬ Module.End.HasEigenvalue
      ((dysonSeriesLeft (S q) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hΨf : ∀ q (t : unitInterval), Ψ q t = dysonSeriesLeft (S q) t) :
    ∃ H : Puncture → ℝ → F → ℝ, (∀ q, Periodic (H q) 1) ∧ (∀ q, ContDiff ℝ 3 (uncurry (H q))) ∧
      ∃ (Λ : Puncture → ℝ≥0) (hX : ∀ q, LipschitzWith (Λ q)
        ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension
          (positiveEndHamiltonian H q))),
      (∀ q t, HasDerivAt (fun _ : ℝ ↦ (0 : F)) ((imInnerSymplecticForm F).hamiltonianVectorField
        (positiveEndHamiltonian H q t) 0) t) ∧
      (∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F) ((imInnerSymplecticForm F).timeDependentHamiltonianFlow
        (positiveEndHamiltonian H q) (hX q) 0 1) 0) ∧
      (∀ q t, fderiv ℝ ((imInnerSymplecticForm F).hamiltonianVectorField
        (positiveEndHamiltonian H q t)) 0 = S q t) ∧
      ∀ q (h₂ : ContDiff ℝ 2 (uncurry (positiveEndHamiltonian H q)))
        (hc : Continuous fun _ : ℝ ↦ (0 : F)),
        (imInnerSymplecticForm F).orbitConleyZehnderIndex h₂ hc =
          (imInnerSymplecticForm F).conleyZehnderIndex (Ψ q) (hΨ q) := by
  set ω := imInnerSymplecticForm F
  -- End Hamiltonians `G_q` whose vector fields near the origin are the loops `S_q`, and the
  -- pair-of-pants Hamiltonians `H = G'` whose end Hamiltonians are the `G_q`.
  choose G hGs hGp hGX hGball using fun q ↦
    ω.exists_periodic_hamiltonianVectorField_eq_apply_of_mem_ball (hSs q) (by norm_num) (hSp q)
      fun t v w ↦ by simpa only [ω, imInnerSymplecticForm_apply] using hSω q t v w
  choose Λ hΛ using hGX
  have hH'G (q : Puncture) : positiveEndHamiltonian (positiveEndHamiltonian G) q = G q :=
    positiveEndHamiltonian_positiveEndHamiltonian G q
  have hX (q : Puncture) : LipschitzWith (Λ q) (ω.timeDependentHamiltonianSuspension
      (positiveEndHamiltonian (positiveEndHamiltonian G) q)) := by
    rw [hH'G]
    exact hΛ q
  -- The origin is a constant orbit of every `G_q`, along which `G_q` linearizes to `S_q`.
  have hdX (q : Puncture) (t : ℝ) : fderiv ℝ (ω.hamiltonianVectorField
      (positiveEndHamiltonian (positiveEndHamiltonian G) q t)) 0 = S q t := by
    have h : ω.hamiltonianVectorField (positiveEndHamiltonian (positiveEndHamiltonian G) q t)
        =ᶠ[𝓝 0] S q t := by
      filter_upwards [ball_mem_nhds (0 : F) one_pos] with y hy
      rw [hH'G]
      exact hGball q t y hy
    rw [h.fderiv_eq, ContinuousLinearMap.fderiv]
  have hy (q : Puncture) (t : ℝ) : HasDerivAt (fun _ : ℝ ↦ (0 : F))
      (ω.hamiltonianVectorField (positiveEndHamiltonian (positiveEndHamiltonian G) q t) 0) t := by
    rw [hH'G, hGball q t 0 (mem_ball_self one_pos), map_zero]
    exact hasDerivAt_const t 0
  refine ⟨positiveEndHamiltonian G, fun q ↦ periodic_positiveEndHamiltonian (hGp q),
    fun q ↦ contDiff_uncurry_positiveEndHamiltonian (hGs q), Λ, hX, hy, fun q ↦ ?_, hdX,
    fun q h₂ hc ↦ ?_⟩
  · -- The return map of the origin is that of `S_q`, which has no eigenvalue `1`.
    have h₃ : ContDiff ℝ 3 (uncurry (positiveEndHamiltonian (positiveEndHamiltonian G) q)) := by
      rw [hH'G]
      exact hGs q
    have hHp : Periodic (positiveEndHamiltonian (positiveEndHamiltonian G) q) 1 := by
      rw [hH'G]
      exact hGp q
    obtain ⟨Sc, hSc, -⟩ := ω.exists_loop_eq_fderiv_hamiltonianVectorField h₃ hHp
      (contDiff_const (c := (0 : F))) fun _ ↦ rfl
    refine (ω.not_hasEigenvalue_dysonSeriesLeft_iff_isNondegenerateFixedPt (hX q)
      (h₃.of_le (by norm_num)) hHp (hy q) (fun _ ↦ rfl) hSc).1 ?_
    rw [show (fun r : ℝ ↦ Sc r) = S q from funext fun r ↦ (hSc r).trans (hdX q r)]
    exact hnd q
  · -- The linearized flow along the origin is the propagator of `S_q`.
    rw [orbitConleyZehnderIndex_def]
    exact ω.conleyZehnderIndex_congr _ _ _ fun t ↦ by
      rw [linearizedFlowPath_apply, hΨf q t]
      exact congrArg (dysonSeriesLeft · t) (funext (hdX q))

/-- **A model operator with prescribed nondegenerate asymptotic loops.** For one-periodic `C³` loops
`S_q` of infinitesimally symplectic maps whose return maps have no eigenvalue `1`, there is an
essentially bounded coefficient field `M₀` on conformal jets over the pair of pants with principal
part `∂s + i ∂t`, approaching the end model of `∂s + i (∂t - S_q(t))` far out on every end `q`,
whose realization is Fredholm of index `∑ CZ(Ψ_q) - n`: the linearized operator along the constant
map `0` of the pair-of-pants datum of the end Hamiltonians of `exists_endHamiltonian_of_loop`, with
the structure `i`. -/
private theorem exists_memLp_and_isFredholm_and_index_eq {Ψ : ∀ q, Path 1 (B q)}
    (hΨ : ∀ q t u v, imInnerSymplecticForm F (Ψ q t u) (Ψ q t v) = imInnerSymplecticForm F u v)
    (hSs : ∀ q, ContDiff ℝ 3 (S q))
    (hSp : ∀ q, Periodic (S q) 1)
    (hSω : ∀ q t v w, (⟪S q t v, w⟫_ℂ).im + (⟪v, S q t w⟫_ℂ).im = 0)
    (hnd : ∀ q, ¬ Module.End.HasEigenvalue
      ((dysonSeriesLeft (S q) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hΨf : ∀ q (t : unitInterval), Ψ q t = dysonSeriesLeft (S q) t) :
    ∃ M₀ : ℝ × ℝ → F × F × F →L[ℝ] F, MemLp M₀ ∞ (volume.restrict thricePuncturedSphereReal) ∧
      (∀ z (b c : F), M₀ z (0, b, c) = b + I • c) ∧
      (∀ q, ∀ ε > 0, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(M₀ (positiveEndChart q (s, t))).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) -
          endModelCoeff q (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (S q) (s, t)‖ <
            ε) ∧
      ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M₀).comp
        (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL).IsFredholm ∧
      (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M₀).comp
        (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL).index : ℝ) =
        ∑ q, (imInnerSymplecticForm F).conleyZehnderIndex (Ψ q) (hΨ q) -
          Module.finrank ℂ F := by
  set ω := imInnerSymplecticForm F
  set i := AlmostComplexStructure.ofComplexModule F
  have hi : ω.Compatible i := imInnerSymplecticForm_compatible
  obtain ⟨H, hH, hHs, Λ, hX, hy, hnd₀, hdX, hCZ⟩ := exists_endHamiltonian_of_loop hΨ hSs hSp hSω
    hnd hΨf
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hK (v : ℂ) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    contDiffAt_uncurry_pairOfPantsPerturbation hH hHs₂ hz (0 : F) v
  -- The linearized operator of the pair-of-pants datum of `H` along the constant map `0`.
  obtain ⟨hF₀, hind₀⟩ :=
    isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub hH hHs
      hX hy (fun _ _ ↦ rfl) hnd₀ (J := fun _ _ ↦ i) (Je := fun _ _ _ ↦ i) (R := 2)
      (u := fun _ ↦ 0) (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ hi.tames) (fun _ ↦ contDiff_const)
      (fun _ _ _ ↦ rfl) (fun _ _ ↦ hi) contDiffOn_const (fun _ _ _ ↦ rfl) (hK 1) (hK I)
      (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
  rw [floerConformalSobolevOperator_def] at hF₀ hind₀
  -- Far out on the ends the constant map `0` solves the Floer equation and is the orbit `0`.
  obtain ⟨hF0, hux0, hδ0⟩ :=
    isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_comp_positiveEndChart_eq (ω := ω)
      hH hHs₂ hy (J := fun _ _ ↦ i) (Je := fun _ _ _ ↦ i) le_rfl (fun _ _ _ ↦ rfl)
      (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ differentiableAt_const 0) fun _ _ _ ↦ rfl
  have hmem (q : Puncture) (ζ : ℝ × ℝ) (hζ : 2 + 1 ≤ ζ.1) :
      positiveEndChart q ζ ∈ thricePuncturedSphereReal ∧
        2 + 1 ≤ (positiveEndCoord q (positiveEndChart q ζ)).1 :=
    ⟨positiveEndChart_mem_thricePuncturedSphereReal (by linarith),
      by rwa [fst_positiveEndCoord_positiveEndChart]⟩
  refine ⟨_, memLp_floerConformalJetCoeff_pairOfPants_of_tendstoUniformlyOn ω hH hHs₂
    (fun _ ↦ continuousOn_const) (J := fun _ _ ↦ i) (Je := fun _ _ _ ↦ i) (R₁ := 2 + 1)
    (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ _ ↦ contDiffAt_const) (hK 1) (hK I) (fun _ _ ↦ contDiffAt_const) hF0 hux0 hδ0,
    fun z b c ↦ by
      simp [floerConformalJetCoeff_apply, i, AlmostComplexStructure.ofComplexModule_apply],
    fun q ε hε ↦ ?_, hF₀, ?_⟩
  · -- Its coefficient field is close to the end models of the `S_q` far out on the ends.
    rw [← funext (hdX q)]
    exact ω.eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt
      hH (hHs₂ q) (J := fun _ _ ↦ i) (Jq := fun _ _ ↦ i) contDiff_const (T := 2 + 1)
      (fun _ _ ↦ rfl) (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ differentiableAt_const 0)
      (fun ζ hζ ↦ hF0 q _ (hmem q ζ hζ).1 (hmem q ζ hζ).2) (β := fun _ ↦ 1)
      (fun _ _ ↦ ⟨rfl, fderiv_const_apply _⟩) continuous_const (hux0 q) (hδ0 q) hε
  · rw [hind₀]
    congr 1
    exact Finset.sum_congr rfl fun q _ ↦ hCZ q _ _

/-- **The index of a Cauchy–Riemann operator on the pair of pants with nondegenerate asymptotic
loops.** Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, and
let `M` be an essentially bounded field of operators on the conformal jets `(√ρ ξ, ∂s ξ, ∂t ξ)` of
the cylindrical weight `ρ` over the pair of pants `S = ℂ ∖ {0, 1}`, with the principal part
`∂s + i ∂t`: `M(z)(0, b, c) = b + i c`. Let `S_q` be one-periodic `C³` loops of infinitesimally
symplectic maps for `Im ⟪·, ·⟫` whose return maps `Ψ_q(1)` have no eigenvalue `1`, and suppose
that far out on every end `q`, uniformly over `t ∈ [0, 1]`, the field `M` read along the positive
end chart through the jet coefficient of the transfer approaches the end model of the stationary
cylinder operator `∂s + i (∂t - S_q(t))`. Then the realization
`W^{1,2}_0(S, F) → L²(S, F)` of `M` is Fredholm, of index

`CZ(Ψ_0) + CZ(Ψ_1) + CZ(Ψ_∞) - n`,

for the propagators `Ψ_q` on `[0, 1]` of `ζ' = S_q(t) ζ`.

The `C³` assumption on the loops is a temporary restriction that comes from the proof, which
compares with the vector-space formula through `C³` end Hamiltonians; the formula needs only
continuous loops, as for the cylinder theorem
`TauCeti.Floer.index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub`. -/
theorem isFredholm_jetOperator_comp_subtypeL_and_index_eq_sum_conleyZehnderIndex_sub
    {M : ℝ × ℝ → F × F × F →L[ℝ] F}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    (hprin : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, ∀ b c : F,
      M z (0, b, c) = b + I • c)
    (hSs : ∀ q, ContDiff ℝ 3 (S q)) (hSp : ∀ q, Periodic (S q) 1)
    (hSω : ∀ q t v w, (⟪S q t v, w⟫_ℂ).im + (⟪v, S q t w⟫_ℂ).im = 0)
    (hnd : ∀ q, ¬ Module.End.HasEigenvalue
      ((dysonSeriesLeft (S q) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hend : ∀ q, ∀ ε > 0, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(M (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) -
        endModelCoeff q (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (S q) (s, t)‖ < ε)
    (Ψ : ∀ q, Path 1 (B q))
    (hΨ : ∀ q t u v,
      imInnerSymplecticForm F (Ψ q t u) (Ψ q t v) = imInnerSymplecticForm F u v)
    (hΨf : ∀ q (t : unitInterval), Ψ q t = dysonSeriesLeft (S q) t) :
    ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL).IsFredholm ∧
    (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL).index : ℝ) =
      ∑ q, (imInnerSymplecticForm F).conleyZehnderIndex (Ψ q) (hΨ q) - Module.finrank ℂ F := by
  obtain ⟨M₀, hM₀, hprin₀, hend₀, hF₀, hind₀⟩ :=
    exists_memLp_and_isFredholm_and_index_eq hΨ hSs hSp hSω hnd hΨf
  -- `M₀` and `M` have the same principal part `∂s + i ∂t` and come together off compact sets,
  -- so they differ by a compact operator.
  have hlim (ε : ℝ) (hε : 0 < ε) : ∃ K, IsCompact K ∧ K ⊆ thricePuncturedSphereReal ∧
      ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, z ∉ K → ‖M₀ z - M z‖ ≤ ε := by
    obtain ⟨K, hK, hKS, hKε⟩ := exists_isCompact_forall_norm_sub_le_of_comp_transferCoeff
      hend₀ hend hε
    exact ⟨K, hK, hKS, by
      filter_upwards [ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet]
        with z hz hzK using hKε z hz hzK⟩
  obtain ⟨hF, hind⟩ := isFredholm_and_index_eq_of_tendsto_zero isWeight_cylindricalWeight hM₀ hM
    (hprin.mono fun z hz b c ↦ by rw [hprin₀, hz]) hlim hF₀
  exact ⟨hF, by rw [hind, hind₀]⟩

end TauCeti.Floer
