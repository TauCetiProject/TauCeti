/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere.FrameIndex
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.AsymptoticLoop
import TauCeti.Analysis.ODE.DysonSeries.Path

/-!
# The index of a pair of pants in a symplectic manifold in terms of capped ends

Let `(M, σ)` be a symplectic manifold of dimension `2n` and `u : S → M` a map of the pair of pants
`S = ℂ ∖ {0, 1}` whose loops converge to loops `γ_0`, `γ_1` along the inputs and `γ_∞` along the
output. Read in a frame of `u^* TM`, a Cauchy–Riemann operator along `u` is an operator

`D ξ = ∂s ξ + i ∂t ξ + A(z) ξ`

on functions with values in a complex inner product space `F` of dimension `n`; in the theorem it is
given by a field `C` of coefficients on the jets of `ξ`, including the principal part `∂s + i ∂t`.
When `D`, read in the positive end chart of every end `q`, approaches `∂s + i (∂t - S_q(t))` for a
nondegenerate loop `S_q`, its realization
`W^{1,2}_0(S, F) → L²(S, F)` is Fredholm, and its index is a sum of Conley–Zehnder indices of the
propagators of the `S_q`
(`TauCeti.Floer.isFredholm_jetOperator_comp_subtypeL_and_index_eq_sum_conleyZehnderIndex_sub`).
These are read in the asymptotic values of the frame over `S`, not in frames over caps. This file
expresses the index in terms of capped ends: for all cap classes `κ_q` of the `γ_q`,

`ind D = μ(κ_0) + μ(κ_1) - μ(κ_∞) + 2 c₁(A) - n`

(`TauCeti.Floer.IsPairOfPantsFrame.isFredholm_and_index_eq_two_mul_chern_add_grading`),
where `μ` is the grading of capped Hamiltonian Floer theory, `A = κ_0 # u # κ_1 - κ_∞` the class
of the sphere made of `u` and the caps, and `c₁` the first Chern number of `σ`, given as a
homomorphism on `H₂(M; ℤ)` which agrees with the first Chern class on spherical classes. This is
why the pair-of-pants product on capped Floer chains has degree `-n`: a rigid pair of pants in class
`A` connects generators with
`μ(κ_∞) - 2 c₁(A) = μ(κ_0) + μ(κ_1) - n`.

The loops `S_q` are tied to the geometry by families `Φ_q(t) : T_(γ_q 0) M ≃ T_(γ_q t) M` of linear
symplectic maps, which for Hamiltonian orbits are the linearized flows. At an input the asymptotic
frame carries the propagator of `S_q` to `Φ_q`. At the output the positive end chart runs backwards
along `γ_∞`, so the frame carries the propagator of `S_∞` to the reversal of `Φ_∞`, and the index
enters with the opposite sign.

The hypothesis on the jet coefficient field `C` is about its values on the ends in the frame.
The linearized Floer operator along a solution on a closed symplectic manifold, read in a unitary
frame, satisfies it (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.Linearization`).
The loops `S_q` are asked to be `C³`, as in the index formula in terms of propagators.

## Main results

* `TauCeti.Floer.IsPairOfPantsFrame.isFredholm_jetOperator`: the Fredholm property, which needs
  neither caps nor the first Chern class.
* `TauCeti.Floer.IsPairOfPantsFrame.isFredholm_and_index_eq_two_mul_chern_add_grading`: the
  index formula.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of the pair-of-pants operator.
* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Spectral invariants with bulk, quasi-morphisms and
  Lagrangian Floer theory*, Mem. Amer. Math. Soc. 260 (2019), on the dimension of the moduli spaces
  of pairs of pants with capped ends.
* C. Wendl, *Lectures on Symplectic Field Theory*, arXiv:1612.01009, on the index formula for
  punctured surfaces in terms of asymptotic trivializations.
-/

public section

noncomputable section

open Bundle Complex Function Set Filter MeasureTheory CategoryTheory AlgebraicTopology
  TauCeti.ThricePuncturedSphere TauCeti.ConformalSobolev TauCeti.SymplecticForm HomotopyGroup
open scoped Topology Manifold ENNReal InnerProductSpace Topology.Homotopy

namespace TauCeti.Floer

open SmoothTwoForm

local notation "𝕀" => unitInterval

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The propagator of a continuous path of infinitesimally symplectic maps for `Im ⟪·, ·⟫`
preserves `Im ⟪·, ·⟫`. -/
private theorem imInnerSymplecticForm_propagatorPath_apply {S : ℝ → F →L[ℝ] F} (hS : Continuous S)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (t : 𝕀) (v w : F) :
    imInnerSymplecticForm F (propagatorPath hS t v) (propagatorPath hS t w) =
      imInnerSymplecticForm F v w := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  rw [propagatorPath_apply]
  exact apply_dysonSeriesLeft_apply_dysonSeriesLeft hS
    (imInnerSymplecticForm F).toBilinForm.toContinuousBilinearMap
    (fun t v w ↦ by simpa [imInnerSymplecticForm_apply] using hSω t v w) t v w

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-! ### Trivialized families at the inputs and at the output -/

section Loop

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  {σ : SmoothTwoForm I M}
  {x : M} {γ : Path x x} {ρ : ∀ t, F ≃L[ℝ] TangentSpace I (γ t)}
  {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)} {S : ℝ → F →L[ℝ] F}

omit [FiniteDimensional ℂ F] [FiniteDimensional ℝ E] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] in
/-- If a periodic frame carries the propagator of `S` to a family `Φ` along the loop and `Φ(1)`
fixes no nonzero vector, the return map of `S` does not have the eigenvalue `1`. -/
private theorem not_hasEigenvalue_dysonSeriesLeft_of_input (hρp : ∀ v, (ρ 0 v : E) = ρ 1 v)
    (hS : ∀ (t : 𝕀) v, ρ t (dysonSeriesLeft S t v) = Φ t (ρ 0 v)) (hΦ₁ : ∀ v, Φ 1 v = v → v = 0) :
    ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv₁ : dysonSeriesLeft S ((1 : 𝕀) : ℝ) v = v := by simpa using hv.apply_eq_smul
  refine hv.2 ((ρ 0).map_eq_zero_iff.1 (hΦ₁ _ ?_))
  have h₁ := hS 1 v
  rw [hv₁] at h₁
  exact h₁.symm.trans (hρp v).symm

omit [FiniteDimensional ℂ F] [FiniteDimensional ℝ E] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] in
/-- If a periodic frame, read backwards along the loop, carries the propagator of `S` to the
reversal of a family `Φ` which starts at the identity and whose end `Φ(1)` fixes no nonzero vector,
the return map of `S` does not have the eigenvalue `1`. -/
private theorem not_hasEigenvalue_dysonSeriesLeft_of_output (hρp : ∀ v, (ρ 0 v : E) = ρ 1 v)
    (hS : ∀ (t : 𝕀) v w, ρ 1 v = Φ 1 w →
      ρ (unitInterval.symm t) (dysonSeriesLeft S t v) = Φ (unitInterval.symm t) w)
    (hΦ₀ : ∀ v, Φ 0 v = v) (hΦ₁ : ∀ v, Φ 1 v = v → v = 0) :
    ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hv₁ : dysonSeriesLeft S ((1 : 𝕀) : ℝ) v = v := by simpa using hv.apply_eq_smul
  let w := (Φ 1).symm (ρ 1 v)
  have hw : ρ 1 v = Φ 1 w := ((Φ 1).apply_symm_apply _).symm
  have h₁ := hS 1 v w hw
  rw [hv₁, unitInterval.symm_one, hΦ₀] at h₁
  refine hv.2 ((ρ 0).map_eq_zero_iff.1 (h₁.trans (hΦ₁ w ?_)))
  exact (hw.symm.trans (hρp v).symm).trans h₁

variable (hρ : IsSymplecticFrame σ (imInnerSymplecticForm F) γ ρ)
  (hΦ : Continuous fun p : 𝕀 × TangentSpace I (γ 0) ↦ (⟨γ p.1, Φ p.1 p.2⟩ : TangentBundle I M))
  (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)

/-- At an input, the propagator of `S` has the index of `Φ` in the frame. -/
private theorem conleyZehnderIndex_propagatorPath_of_input (hSc : Continuous S)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0)
    (hS : ∀ (t : 𝕀) v, ρ t (dysonSeriesLeft S t v) = Φ t (ρ 0 v)) :
    (imInnerSymplecticForm F).conleyZehnderIndex (propagatorPath hSc)
        (imInnerSymplecticForm_propagatorPath_apply hSc hSω) =
      frameConleyZehnderIndex (imInnerSymplecticForm F) hρ hΦ hΦσ := by
  rw [frameConleyZehnderIndex_def]
  refine (imInnerSymplecticForm F).conleyZehnderIndex_congr _ _ _ fun t ↦ ?_
  ext v
  rw [framePath_apply, ← hS t v, ContinuousLinearEquiv.symm_apply_apply, propagatorPath_apply]

/-- At the output, where the positive end chart runs backwards along the loop, the propagator of `S`
has minus the index of `Φ` in the frame. -/
private theorem conleyZehnderIndex_propagatorPath_of_output (hSc : Continuous S)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0)
    (hS : ∀ (t : 𝕀) v w, ρ 1 v = Φ 1 w →
      ρ (unitInterval.symm t) (dysonSeriesLeft S t v) = Φ (unitInterval.symm t) w)
    (hΦ₀ : ∀ v, Φ 0 v = v) :
    (imInnerSymplecticForm F).conleyZehnderIndex (propagatorPath hSc)
        (imInnerSymplecticForm_propagatorPath_apply hSc hSω) =
      -frameConleyZehnderIndex (imInnerSymplecticForm F) hρ hΦ hΦσ := by
  rw [frameConleyZehnderIndex_def]
  refine (imInnerSymplecticForm F).conleyZehnderIndex_eq_neg_of_apply_apply_eq _ _ _ _ ?_
    fun t v ↦ ?_
  · ext v
    simp [hΦ₀]
  · rw [framePath_apply, propagatorPath_apply]
    refine ((ρ (unitInterval.symm t)).symm_apply_eq.2 ?_).symm
    exact (hS t _ (ρ 0 v) ((ρ 1).apply_symm_apply _)).symm

end Loop

/-! ### The Fredholm property -/

section Fredholm

omit [FiniteDimensional ℝ E]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  {σ : SmoothTwoForm I M}
  [T2Space M] {u : ℝ × ℝ → M} {y : Puncture → M} {γ : ∀ q, Path (y q) (y q)}
  {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)} {ρ : ∀ q t, F ≃L[ℝ] TangentSpace I (γ q t)}
  {Φ : ∀ q t, TangentSpace I (γ q 0) ≃L[ℝ] TangentSpace I (γ q t)} {S : Puncture → ℝ → F →L[ℝ] F}

omit [FiniteDimensional ℂ F] in
/-- If the asymptotic frames of a frame along a pair of pants carry the propagators of the `S_q` to
families `Φ_q` along the asymptotic loops whose ends `Φ_q(1)` fix no nonzero vector, read backwards
at the output, the return maps of the `S_q` do not have the eigenvalue `1`. -/
private theorem IsPairOfPantsFrame.not_hasEigenvalue_dysonSeriesLeft
    (hχ : IsPairOfPantsFrame σ (imInnerSymplecticForm F) u γ χ ρ)
    (hΦ₀ : ∀ q v, Φ q 0 v = v) (hΦ₁ : ∀ q v, Φ q 1 v = v → v = 0)
    (hSi : ∀ q, q ≠ .inf → ∀ (t : 𝕀) v, ρ q t (dysonSeriesLeft (S q) t v) = Φ q t (ρ q 0 v))
    (hSo : ∀ (t : 𝕀) v w, ρ .inf 1 v = Φ .inf 1 w →
      ρ .inf (unitInterval.symm t) (dysonSeriesLeft (S .inf) t v) =
        Φ .inf (unitInterval.symm t) w) (q : Puncture) :
    ¬ Module.End.HasEigenvalue ((dysonSeriesLeft (S q) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 := by
  rcases eq_or_ne q .inf with rfl | hq
  · exact not_hasEigenvalue_dysonSeriesLeft_of_output (hχ.apply_zero_eq_apply_one _)
      hSo (hΦ₀ _) (hΦ₁ _)
  · exact not_hasEigenvalue_dysonSeriesLeft_of_input (hχ.apply_zero_eq_apply_one _)
      (hSi q hq) (hΦ₁ _)

/-- **A Cauchy–Riemann operator along a pair of pants with nondegenerate ends is Fredholm.** Let `u`
be a map of the pair of pants `S` into a manifold with asymptotic loops `γ_q`, and let `χ` be a
symplectic frame along `u`, modelled on a complex inner product space `F` with the form
`Im ⟪·, ·⟫`, with asymptotic frames `ρ_q`. Let `Φ_q` be families of linear isomorphisms along the
`γ_q` which start at the identity and whose ends `Φ_q(1)` fix no nonzero vector. Let `S_q` be
one-periodic `C³` loops of infinitesimally symplectic maps of `F` whose propagators are carried by
`ρ_q` to `Φ_q` at the inputs, and to the reversal of `Φ_∞` at the output.

Let `C` be an essentially bounded field of operators on the conformal jets `(√w ξ, ∂s ξ, ∂t ξ)` over
`S`, for the cylindrical weight `w`, with principal part `∂s + i ∂t`, which in the positive end
chart of every end `q` approaches the model of `∂s + i (∂t - S_q(t))`. Then its realization
`W^{1,2}_0(S, F) → L²(S, F)` is Fredholm.

The index is computed in
`TauCeti.Floer.IsPairOfPantsFrame.isFredholm_and_index_eq_two_mul_chern_add_grading`, for loops with
caps and a homomorphism on `H₂(M; ℤ)` representing the first Chern class; neither is needed here. -/
theorem IsPairOfPantsFrame.isFredholm_jetOperator
    (hχ : IsPairOfPantsFrame σ (imInnerSymplecticForm F) u γ χ ρ)
    (hΦ₀ : ∀ q v, Φ q 0 v = v) (hΦ₁ : ∀ q v, Φ q 1 v = v → v = 0)
    (hSs : ∀ q, ContDiff ℝ 3 (S q)) (hSp : ∀ q, Periodic (S q) 1)
    (hSω : ∀ q t v w, (⟪S q t v, w⟫_ℂ).im + (⟪v, S q t w⟫_ℂ).im = 0)
    (hSi : ∀ q, q ≠ .inf → ∀ (t : 𝕀) v, ρ q t (dysonSeriesLeft (S q) t v) = Φ q t (ρ q 0 v))
    (hSo : ∀ (t : 𝕀) v w, ρ .inf 1 v = Φ .inf 1 w →
      ρ .inf (unitInterval.symm t) (dysonSeriesLeft (S .inf) t v) =
        Φ .inf (unitInterval.symm t) w)
    {C : ℝ × ℝ → F × F × F →L[ℝ] F}
    (hC : MemLp C ∞ (volume.restrict thricePuncturedSphereReal))
    (hprin : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, ∀ b d : F,
      C z (0, b, d) = b + Complex.I • d)
    (hend : ∀ q, ∀ ε > 0, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(C (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) -
        endModelCoeff q (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (S q) (s, t)‖ < ε) :
    ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) C).comp
      (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL).IsFredholm :=
  (isFredholm_jetOperator_comp_subtypeL_and_index_eq_sum_conleyZehnderIndex_sub hC hprin hSs hSp hSω
    (hχ.not_hasEigenvalue_dysonSeriesLeft hΦ₀ hΦ₁ hSi hSo) hend
    (fun q ↦ propagatorPath (hSs q).continuous)
    (fun q ↦ imInnerSymplecticForm_propagatorPath_apply (hSs q).continuous (hSω q))
    fun _ t ↦ propagatorPath_apply _ t).1

end Fredholm

/-! ### The index formula -/

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ℝ × ℝ → M} {y : Puncture → M} {γ : ∀ q, Path (y q) (y q)}

/-- **The index of a Cauchy–Riemann operator along a pair of pants in a symplectic manifold.** Let
`u` be a map of the pair of pants `S` into a symplectic manifold `(M, σ)` with asymptotic loops
`γ_q`, each with a smooth based cap, and let `χ` be a symplectic frame along `u`, modelled on a
complex inner product space `F` of dimension `n` with the form `Im ⟪·, ·⟫`, with asymptotic frames
`ρ_q`. Let `Φ_q` be continuous families of linear symplectic maps along the `γ_q` which start at the
identity and whose ends `Φ_q(1)` fix no nonzero vector. Let `S_q` be one-periodic `C³` loops of
infinitesimally symplectic maps of `F` whose propagators are carried by `ρ_q` to `Φ_q` at the
inputs, and to the reversal of `Φ_∞` at the output.

Let `C` be an essentially bounded field of operators on the conformal jets `(√w ξ, ∂s ξ, ∂t ξ)` over
`S`, for the cylindrical weight `w`, with principal part `∂s + i ∂t`, which in the positive end
chart of every end `q` approaches the model of `∂s + i (∂t - S_q(t))`. Then its realization
`W^{1,2}_0(S, F) → L²(S, F)` is Fredholm, and for all cap classes `κ₀`, `κ₁` of the input loops and
`κ` of the output loop its index is

`2 c₁(A) + μ(κ₀) + μ(κ₁) - μ(κ) - n`,

where `A` is the class of the period group by which the cap class glued from `κ₀` and `κ₁` along `u`
(`TauCeti.Floer.SphericalCapClass.pairOfPantsGlue`) differs from `κ`, and `c₁(A)` is the value on
`A` of a homomorphism `c` on `H₂(M; ℤ)` which is the first Chern number of `σ` on spherical classes
(the hypothesis `hc`). -/
theorem IsPairOfPantsFrame.isFredholm_and_index_eq_two_mul_chern_add_grading
    (hσ : σ.IsNondegenerate)
    (hc : ∀ q a, c (hurewiczIntHom M (y q) 1 a) = hσ.firstChernHom (y q) a)
    {χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)} {ρ : ∀ q t, F ≃L[ℝ] TangentSpace I (γ q t)}
    (hχ : IsPairOfPantsFrame σ (imInnerSymplecticForm F) u γ χ ρ)
    (hcap : ∀ q, ∃ w, IsSmoothBasedCap I (γ q) w)
    {Φ : ∀ q t, TangentSpace I (γ q 0) ≃L[ℝ] TangentSpace I (γ q t)}
    (hΦ : ∀ q, Continuous fun p : 𝕀 × TangentSpace I (γ q 0) ↦
      (⟨γ q p.1, Φ q p.1 p.2⟩ : TangentBundle I M))
    (hΦσ : ∀ q t u v, σ.eval₂ (γ q t) (Φ q t u) (Φ q t v) = σ.eval₂ (γ q 0) u v)
    (hΦ₀ : ∀ q v, Φ q 0 v = v) (hΦ₁ : ∀ q v, Φ q 1 v = v → v = 0)
    {S : Puncture → ℝ → F →L[ℝ] F} (hSs : ∀ q, ContDiff ℝ 3 (S q))
    (hSp : ∀ q, Periodic (S q) 1)
    (hSω : ∀ q t v w, (⟪S q t v, w⟫_ℂ).im + (⟪v, S q t w⟫_ℂ).im = 0)
    (hSi : ∀ q, q ≠ .inf → ∀ (t : 𝕀) v, ρ q t (dysonSeriesLeft (S q) t v) = Φ q t (ρ q 0 v))
    (hSo : ∀ (t : 𝕀) v w, ρ .inf 1 v = Φ .inf 1 w →
      ρ .inf (unitInterval.symm t) (dysonSeriesLeft (S .inf) t v) =
        Φ .inf (unitInterval.symm t) w)
    {C : ℝ × ℝ → F × F × F →L[ℝ] F}
    (hC : MemLp C ∞ (volume.restrict thricePuncturedSphereReal))
    (hprin : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, ∀ b d : F,
      C z (0, b, d) = b + Complex.I • d)
    (hend : ∀ q, ∀ ε > 0, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(C (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) -
        endModelCoeff q (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (S q) (s, t)‖ < ε)
    (κ₀ : SphericalCapClass ω c (γ .zero)) (κ₁ : SphericalCapClass ω c (γ .one))
    (κ : SphericalCapClass ω c (γ .inf)) :
    ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) C).comp
      (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL).IsFredholm ∧
    ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) C).comp
      (H1 F thricePuncturedSphereReal cylindricalWeight).subtypeL).index =
      2 * PeriodGroup.chern _ _ (SphericalCapClass.pairOfPantsGlue hχ.continuousOn_map
          (hχ.tendsto_map_input (by decide)) (hχ.tendsto_map_input (by decide))
          hχ.tendsto_map_output κ₀ κ₁ -ᵥ κ) +
        SphericalCapClass.grading hσ (hc _) (hcap .zero) (hΦ .zero) (hΦσ .zero) κ₀ +
        SphericalCapClass.grading hσ (hc _) (hcap .one) (hΦ .one) (hΦσ .one) κ₁ -
        SphericalCapClass.grading hσ (hc _) (hcap .inf) (hΦ .inf) (hΦσ .inf) κ -
        Module.finrank ℂ F := by
  have hnd := hχ.not_hasEigenvalue_dysonSeriesLeft hΦ₀ hΦ₁ hSi hSo
  obtain ⟨hF, hind⟩ := isFredholm_jetOperator_comp_subtypeL_and_index_eq_sum_conleyZehnderIndex_sub
    hC hprin hSs hSp hSω hnd hend (fun q ↦ propagatorPath (hSs q).continuous)
    (fun q ↦ imInnerSymplecticForm_propagatorPath_apply (hSs q).continuous (hSω q))
    fun _ t ↦ propagatorPath_apply _ t
  refine ⟨hF, Int.cast_injective (α := ℝ) ?_⟩
  rw [Int.cast_sub, Int.cast_natCast,
    hχ.two_mul_chern_add_grading_add_sub_eq hσ hc hcap hΦ hΦσ hΦ₀ hΦ₁ κ₀ κ₁ κ, hind,
    Puncture.sum_univ,
    conleyZehnderIndex_propagatorPath_of_input (hχ.isSymplecticFrame _) (hΦ _) (hΦσ _) _ (hSω _)
      (hSi .zero (by decide)),
    conleyZehnderIndex_propagatorPath_of_input (hχ.isSymplecticFrame _) (hΦ _) (hΦσ _) _ (hSω _)
      (hSi .one (by decide)),
    conleyZehnderIndex_propagatorPath_of_output (hχ.isSymplecticFrame _) (hΦ _) (hΦσ _) _ (hSω _)
      hSo (hΦ₀ _)]
  ring

end TauCeti.Floer
