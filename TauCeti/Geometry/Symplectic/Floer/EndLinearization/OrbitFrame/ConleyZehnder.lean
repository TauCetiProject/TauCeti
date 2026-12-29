/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Linearized
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization.OrbitFrame.Basic
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder

/-!
# The linearized flow along an orbit in a unitary frame

Let `x` be a contractible one-periodic orbit of a time-dependent Hamiltonian, with linearized flow
`Φ_t = dφ_{0,t}(x(0))` (`TauCeti.orbitLinearizedFlow`), and let `Θ` be a unitary frame near `x`
modelled on a complex inner product space `F`, with the family `Ψ_t`
(`TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame`). The Conley–Zehnder index of `x` is read in symplectic
frames along the loop of `x`, while the linearized Floer operator at an end asymptotic to `x` is
read in `Θ` and has the asymptotic coefficient `S_t = -Ψ_t⁻¹ Ψ'_t`. This file relates the two: the
values `ρ_t = Φ_t ∘ Ψ_t` of `Θ` on the orbit form a symplectic frame along its loop, and `Φ` read in
`ρ` is the propagator of `S`.

## Main results

* `TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.exists_isSymplecticFrame_orbitLoop`: the symplectic
  frame along the loop of an orbit given by a unitary frame near it.
* `TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame.framePath_orbitLoop_eq_dysonSeriesLeft`: the linearized
  flow read in this frame is the propagator of the coefficient of the orbit.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the asymptotic operators in a unitary trivialization).
-/

public section

open Bundle TauCeti.Manifold
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame

local notation "𝕀" => unitInterval

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [BoundarylessManifold I M]
  {σ : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
  {Θ : ℝ → ∀ y : M, F →L[ℝ] TangentSpace I y} {Ψ : ℝ → F →L[ℝ] E}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun q : ℝ × M ↦ (⟨q.2, σ.hamiltonianVectorField (H q.1) q.2⟩ : TangentBundle I M)))

/-- **The symplectic frame along an orbit.** If the linearized flow `Φ` along the orbit `x`
preserves `σ`, the maps `Φ_t ∘ Ψ_t` of a unitary frame near `x` form a symplectic frame along the
loop of `x`. -/
theorem exists_isSymplecticFrame_orbitLoop (hΘ : σ.IsUnitaryOrbitFrame J H (x.val 0) Θ Ψ)
    (hσx : ∀ t v w, σ.eval₂ (orbitLoop x t) (orbitLinearizedFlow hX x t v)
      (orbitLinearizedFlow hX x t w) = σ.eval₂ (orbitLoop x 0) v w) :
    ∃ ρ : ∀ t, F ≃L[ℝ] TangentSpace I (orbitLoop x t),
      IsSymplecticFrame σ (imInnerSymplecticForm F) (orbitLoop x) ρ ∧
        ∀ (t : 𝕀) v, ρ t v = orbitLinearizedFlow hX x t (Ψ t v) := by
  choose e he using hΘ.isInvertible
  have heΨ (t : ℝ) (v : F) : e t v = Ψ t v := DFunLike.congr_fun (he t) v
  refine ⟨fun t ↦ (e t).trans (orbitLinearizedFlow hX x t), ⟨?_, fun t v w ↦ ?_⟩, fun t v ↦
    congrArg (orbitLinearizedFlow hX x t) (heΨ t v)⟩
  · have hΨ : Continuous fun q : 𝕀 × F ↦ Ψ q.1 q.2 :=
      (hΘ.contDiff.continuous.comp (continuous_subtypeVal.comp continuous_fst)).clm_apply
        continuous_snd
    exact ((continuous_orbitLinearizedFlow hX x).comp (continuous_fst.prodMk hΨ)).congr
      fun q ↦ congrArg (fun w ↦ (⟨orbitLoop x q.1, orbitLinearizedFlow hX x q.1 w⟩ :
        TangentBundle I M)) (heΨ q.1 q.2).symm
  · have h := hΘ.eval₂_apply t v w
    rw [← heΨ, ← heΨ] at h
    exact (hσx t _ _).trans ((σ.eval₂_congr_basePoint (orbitLoop_apply x 0) _ _).trans
      (h.trans (imInnerSymplecticForm_apply v w).symm))

/-- **The linearized flow in a unitary frame is the propagator.** For a frame `ρ_t = Φ_t ∘ Ψ_t`
along the loop of an orbit `x`, with `Φ` the linearized flow and `Ψ` the family of a unitary frame
near `x`, the path `t ↦ ρ_t⁻¹ ∘ Φ_t ∘ ρ_0` is the propagator of the coefficient
`S_t = -Ψ_t⁻¹ Ψ'_t`. -/
theorem framePath_orbitLoop_eq_dysonSeriesLeft [CompleteSpace F]
    (hΘ : σ.IsUnitaryOrbitFrame J H (x.val 0) Θ Ψ)
    {ρ : ∀ t, F ≃L[ℝ] TangentSpace I (orbitLoop x t)}
    (hρ : Continuous fun q : 𝕀 × F ↦ (⟨orbitLoop x q.1, ρ q.1 q.2⟩ : TangentBundle I M))
    (hρΨ : ∀ (t : 𝕀) v, ρ t v = orbitLinearizedFlow hX x t (Ψ t v)) (t : 𝕀) :
    framePath hρ (continuous_orbitLinearizedFlow hX x) t =
      dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t :=
  ContinuousLinearMap.ext fun v ↦ framePath_apply_eq_dysonSeriesLeft_trivializedCoeff_apply
    hρ (continuous_orbitLinearizedFlow hX x) (orbitLinearizedFlow_zero hX x)
    (hΘ.contDiff.of_le (by norm_num)) hΘ.isInvertible hρΨ t v

end TauCeti.SmoothTwoForm.IsUnitaryOrbitFrame
