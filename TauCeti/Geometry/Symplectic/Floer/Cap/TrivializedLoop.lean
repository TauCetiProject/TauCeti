/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.FrameTrivialization
public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit

/-!
# The Conley–Zehnder index of a capped orbit through its trivialized loop

Let `γ` be a loop in a manifold `M` with a two-form `σ`, such as a contractible one-periodic orbit
of a Hamiltonian, and `Φ(t) : T_(γ 0) M ≃ T_(γ t) M` a family of linear maps preserving `σ` with
`Φ(0) = 1`, such as the linearized flow along the orbit. Write a frame `χ` along `γ`, with model a
symplectic vector space `(W, ω₀)`, relative to `Φ`:

`χ(t) = Φ(t) ∘ Ψ(t)`,  `Ψ(t) : W → T_(γ 0) M`.

Read in the frame `Ψ`, the equation `ξ' = 0` of the vectors at `γ 0` becomes `ζ' = S(t) ζ` for the
trivialized coefficient `S(t) = -Ψ(t)⁻¹ Ψ'(t)` (`TauCeti.trivializedCoeff Ψ 0`). At an orbit of a
Hamiltonian on a manifold with an almost complex structure `J`, and for a unitary frame `χ`
carrying `i` to `J`, this `S` is the loop of the asymptotic operator: the linearized Floer operator
at the stationary cylinder over the orbit, read in `χ`, is the stationary cylinder operator
`∂s + i (∂t - S(t))`
(`floerLinearization_mfderiv_timeDependentFlowOf_comp_apply_eq_stationaryJetCoeff` in the namespace
`TauCeti.SmoothTwoForm`).
The spectral flow of the asymptotic operators `i (∂t - S(t))` along a path of loops, which
computes the Fredholm index of the cylinder operator joining its ends, is the difference of the
Conley–Zehnder indices of the propagators of the end loops, the solutions of `ζ' = S(t) ζ` with
initial value `1`
(`TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex_sub`).
This file identifies the propagator of the loop of an orbit read in `χ` with the path along which
the Conley–Zehnder index of the capped orbit is defined, and hence the index of the propagator with
the index of the capped orbit.

* **The path read in the frame is the propagator of the trivialized loop.** The path
  `t ↦ χ(t)⁻¹ ∘ Φ(t) ∘ χ(0)` read in `χ` (`TauCeti.SmoothTwoForm.framePath`) is `Ψ(t)⁻¹ Ψ(0)`, which
  is the propagator of `ζ' = S(t) ζ`
  (`TauCeti.SmoothTwoForm.framePath_apply_eq_dysonSeriesLeft_trivializedCoeff_apply`, from
  `TauCeti.dysonSeriesLeft_trivializedCoeff_apply`). So the Conley–Zehnder index of `Φ` read in
  `χ` (`TauCeti.SmoothTwoForm.frameConleyZehnderIndex`) is the Conley–Zehnder index of that
  propagator
  (`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_conleyZehnderIndex_of_eq_dysonSeriesLeft`).
* **Capped loops.** If `χ` is the restriction to `γ` of a symplectic frame over a smooth based cap
  `u` of `γ` that is constant on the three other edges of the square, the index of `Φ` along the
  capped loop `(γ, u)` (`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex`) is the
  Conley–Zehnder index of the propagator of the trivialized loop
  (`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex_eq_conleyZehnderIndex_of_eq_dysonSeriesLeft`).
* **Capped orbits.** For the Hamiltonian vector fields of a symplectic form, with `Φ` the
  linearized flow `dφ_{0,t}` along an orbit `x` and `χ(t) = dφ_{0,t} ∘ Ψ(t)` the restriction of
  such a frame over a smooth cap `u`, the Conley–Zehnder index of the capped orbit `x` with the
  cap class of `u` (`TauCeti.Floer.CappedOrbit.conleyZehnderIndex`) is the Conley–Zehnder index of
  the propagator of `S = -Ψ⁻¹ Ψ'`
  (`conleyZehnderIndex_mk_homotopyClass_eq_conleyZehnderIndex_of_eq_dysonSeriesLeft` in the
  namespace `TauCeti.Floer.CappedOrbit`).
  At a nondegenerate orbit this index is the grading of the capped orbit
  (`TauCeti.Floer.CappedOrbit.grading_eq_conleyZehnderIndex`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the asymptotic operator of a periodic orbit in a
  trivialization, and the Conley–Zehnder index of a capped orbit in a trivialization extending over
  the cap).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Section 12.1 (the grading of capped periodic orbits).
-/

public section

noncomputable section

open Bundle Set AlgebraicTopology HomotopyGroup
-- `ω` names the area homomorphism below, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
open scoped Manifold Topology.Homotopy

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {γ : unitInterval → M} {χ : ∀ t, W ≃L[ℝ] TangentSpace I (γ t)}
  {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)} {Ψ : ℝ → W →L[ℝ] E}

/-- **The path read in a frame relative to `Φ` is the propagator of the trivialized loop.** Let
`Φ(t) : T_(γ 0) M ≃ T_(γ t) M` be a family of linear maps along `γ` with `Φ(0) = 1`, and let
`χ(t) = Φ(t) ∘ Ψ(t)` be a frame along `γ` written relative to `Φ`, for a `C¹` family `Ψ` of
invertible maps `W → T_(γ 0) M`. Then the path `χ(t)⁻¹ ∘ Φ(t) ∘ χ(0)` read in `χ` is the
propagator of `ζ' = S(t) ζ` for the trivialized coefficient `S(t) = -Ψ(t)⁻¹ Ψ'(t)`. -/
theorem framePath_apply_eq_dysonSeriesLeft_trivializedCoeff_apply [CompleteSpace W]
    (hχ : Continuous fun q : unitInterval × W ↦ (⟨γ q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₀ : ∀ v, Φ 0 v = v) (hΨ : ContDiff ℝ 1 Ψ) (hΨi : ∀ t, (Ψ t).IsInvertible)
    (hχΨ : ∀ (t : unitInterval) v, χ t v = Φ t (Ψ t v)) (t : unitInterval) (v : W) :
    framePath hχ hΦ t v = dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t v := by
  -- The propagator of `ξ' = 0` is the identity, so the right side is `Ψ(t)⁻¹ (Ψ(0) v)`.
  rw [dysonSeriesLeft_trivializedCoeff_apply hΨ hΨi continuous_const, framePath_apply]
  simp only [dysonSeriesLeft_const, smul_zero, NormedSpace.exp_zero, one_apply_eq_self]
  -- Both sides are carried by `χ(t)` to `Φ(t) (Ψ(0) v)`.
  apply (χ t).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, hχΨ t, (hΨi t).self_apply_inverse, hχΨ 0]
  -- `Φ(0) = 1`; the vectors `Ψ(0) v` live in `T_(γ 0) M = E`, so the step is a term.
  exact congrArg (Φ t) ((hΦ₀ _).trans (congrArg (fun r : ℝ ↦ Ψ r v) Set.Icc.coe_zero))

/-- **The index in a frame relative to `Φ` is the index of the trivialized loop.** Under the
hypotheses of `TauCeti.SmoothTwoForm.framePath_apply_eq_dysonSeriesLeft_trivializedCoeff_apply`,
for a symplectic frame `χ` with model `(W, ω₀)` and a family `Φ` preserving `σ`, the
Conley–Zehnder index of `Φ` read in `χ` is the Conley–Zehnder index of any path `Ψ'` of linear
symplectic maps of `(W, ω₀)` that agrees on `[0, 1]` with the propagator of `ζ' = S(t) ζ` for the
trivialized coefficient `S(t) = -Ψ(t)⁻¹ Ψ'(t)`. -/
theorem frameConleyZehnderIndex_eq_conleyZehnderIndex_of_eq_dysonSeriesLeft
    [FiniteDimensional ℝ W] {ω₀ : SymplecticForm W} (hχ : IsSymplecticFrame σ ω₀ γ χ)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) (hΦ₀ : ∀ v, Φ 0 v = v)
    (hΨ : ContDiff ℝ 1 Ψ) (hΨi : ∀ t, (Ψ t).IsInvertible)
    (hχΨ : ∀ (t : unitInterval) v, χ t v = Φ t (Ψ t v)) {A B : W →L[ℝ] W} (Ψ' : Path A B)
    (hΨ' : ∀ t u v, ω₀ (Ψ' t u) (Ψ' t v) = ω₀ u v)
    (hΨ'Ψ : ∀ t : unitInterval, Ψ' t = dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t) :
    frameConleyZehnderIndex ω₀ hχ hΦ hΦσ = ω₀.conleyZehnderIndex Ψ' hΨ' := by
  rw [frameConleyZehnderIndex_def]
  exact ω₀.conleyZehnderIndex_congr _ _ _ fun t ↦ ContinuousLinearMap.ext fun v ↦
    (framePath_apply_eq_dysonSeriesLeft_trivializedCoeff_apply hχ.continuous hΦ hΦ₀ hΨ hΨi hχΨ t
      v).trans (by rw [hΨ'Ψ])

end TauCeti.SmoothTwoForm

namespace TauCeti.Floer

open SmoothTwoForm

variable {E H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M] {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W} {Ψ : ℝ → W →L[ℝ] E}

/-- **The index of a capped loop is the index of its trivialized loop.** Let `u` be a smooth based
cap of a loop `γ`, `χ` a symplectic frame along `u` with model `(W, ω₀)`, constant on the three
edges `s = 1`, `t = 0`, `t = 1` of the unit square, and `Φ` a family of linear maps along `γ`
preserving `σ` with `Φ(0) = 1`, such as the linearized flow along a periodic orbit. If along `γ`
the frame is written relative to `Φ` as `χ(0, t) = Φ(t) ∘ Ψ(t)`, for a `C¹` family `Ψ` of invertible
maps, then the Conley–Zehnder index of `Φ` along the capped loop `(γ, u)` is the Conley–Zehnder
index of any path `Ψ'` of linear symplectic maps that agrees on `[0, 1]` with the propagator of
`ζ' = S(t) ζ` for the trivialized coefficient `S(t) = -Ψ(t)⁻¹ Ψ'(t)`. -/
theorem IsSmoothBasedCap.conleyZehnderIndex_eq_conleyZehnderIndex_of_eq_dysonSeriesLeft
    {x : M} {γ : Ω M x} {u : ℝ × ℝ → M} (h : σ.IsNondegenerate) (hu : IsSmoothBasedCap I γ u)
    {χ : ∀ z, W ≃L[ℝ] TangentSpace I (u z)} (hχ : IsSymplecticFrame σ ω₀ u χ)
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) (hΦ₀ : ∀ v, Φ 0 v = v)
    (hΨ : ContDiff ℝ 1 Ψ) (hΨi : ∀ t, (Ψ t).IsInvertible)
    (hχΨ : ∀ (t : unitInterval) v, χ (0, t) v = Φ t (Ψ t v)) {A B : W →L[ℝ] W} (Ψ' : Path A B)
    (hΨ' : ∀ t u v, ω₀ (Ψ' t u) (Ψ' t v) = ω₀ u v)
    (hΨ'Ψ : ∀ t : unitInterval, Ψ' t = dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t) :
    hu.conleyZehnderIndex h hΦ hΦσ = ω₀.conleyZehnderIndex Ψ' hΨ' := by
  rw [hu.conleyZehnderIndex_eq h hχ hχ₀ hΦ hΦσ]
  exact frameConleyZehnderIndex_eq_conleyZehnderIndex_of_eq_dysonSeriesLeft _ hΦ hΦσ hΦ₀ hΨ hΨi
    hχΨ Ψ' hΨ' hΨ'Ψ

namespace CappedOrbit

/-- **The index of a capped orbit is the index of its trivialized loop.** Let `X t` be the
Hamiltonian vector fields of `Ham t` for a symplectic form `σ`, with time-dependent flow `φ`, and
`x` a contractible one-periodic orbit with a smooth based cap `u` of its loop. Let `χ` be a
symplectic frame along `u` with model `(W, ω₀)`, constant on the three edges `s = 1`, `t = 0`,
`t = 1` of the unit square, written along the orbit relative to the linearized flow as
`χ(0, t) = dφ_{0,t}(x 0) ∘ Ψ(t)` for a `C¹` family `Ψ` of invertible maps. Then the
Conley–Zehnder index of the capped orbit `x` with the cap class of `u` is the Conley–Zehnder index
of any path `Ψ'` of linear symplectic maps that agrees on `[0, 1]` with the propagator of the
trivialized loop `S(t) = -Ψ(t)⁻¹ Ψ'(t)`. At the stationary cylinder over `x`, the linearized
Floer operator read in such a frame, when it is unitary, is `∂s + i (∂t - S(t))`
(`floerLinearization_mfderiv_timeDependentFlowOf_comp_apply_eq_stationaryJetCoeff` in the namespace
`TauCeti.SmoothTwoForm`, with `s₀ = 0`). -/
theorem conleyZehnderIndex_mk_homotopyClass_eq_conleyZehnderIndex_of_eq_dysonSeriesLeft
    [I.Boundaryless]
    {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℤ} {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hσ : σ.IsSymplectic) {Ham : ℝ → M → ℝ}
    (hXH : ∀ t, σ.IsHamiltonianVectorField (Ham t) (X t)) (hHam : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham t))
    (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)
    {x : contractiblePeriodicSolutions X 1} {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I (orbitLoop x) u) {χ : ∀ z, W ≃L[ℝ] TangentSpace I (u z)}
    (hχ : IsSymplecticFrame σ ω₀ u χ)
    (hχ₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ (s, t) v = χ (1, 0) v)
    (hΨ : ContDiff ℝ 1 Ψ) (hΨi : ∀ t, (Ψ t).IsInvertible)
    (hχΨ : ∀ (t : unitInterval) v,
      χ (0, t) v = mfderiv I I (timeDependentFlowOf X 0 t) (x.val 0) (Ψ t v))
    {A B : W →L[ℝ] W} (Ψ' : Path A B) (hΨ' : ∀ t u v, ω₀ (Ψ' t u) (Ψ' t v) = ω₀ u v)
    (hΨ'Ψ : ∀ t : unitInterval, Ψ' t = dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t) :
    conleyZehnderIndex hX hσ hXH hHam hc
        ⟨x, OrbitCapClass.toSphericalCapClass.symm (SphericalCapClass.mk ω c hu.homotopyClass)⟩ =
      ω₀.conleyZehnderIndex Ψ' hΨ' := by
  rw [conleyZehnderIndex_mk_homotopyClass]
  exact hu.conleyZehnderIndex_eq_conleyZehnderIndex_of_eq_dysonSeriesLeft hσ.isNondegenerate hχ hχ₀
    _ _ (orbitLinearizedFlow_zero _ x) hΨ hΨi
    (fun t v ↦ (hχΨ t v).trans (orbitLinearizedFlow_apply _ x t (Ψ t v)).symm) Ψ' hΨ' hΨ'Ψ

end CappedOrbit

end TauCeti.Floer
