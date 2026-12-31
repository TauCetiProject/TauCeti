/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
import TauCeti.Geometry.Symplectic.ConleyZehnder.Rotation
import TauCeti.Topology.VectorBundle.Contractible

/-!
# The Conley–Zehnder index in a frame along a rotated loop

Let `f : ℝ → M` be a one-periodic curve in a manifold with a two-form `σ`, and
`Ψ(t) : T_(f 0) M ≃ T_(f t) M` a continuous family of linear maps preserving `σ` with `Ψ(0) = 1` and
`Ψ(t + 1) = Ψ(t) Ψ(1)`, such as the linearized flow along a one-periodic orbit of a one-periodic
Hamiltonian. Along the loop `t ↦ f(t + θ)`, which starts at the time `θ`, the family becomes
`Ψ'(t) = Ψ(t + θ) Ψ(θ)⁻¹`. This file proves that in a one-periodic symplectic frame along `f` the
two families have the same Conley–Zehnder index
(`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_of_apply_add`). Read in the frame, `Ψ` is a path
`A` in the linear symplectic group of the model with `A(t + 1) = A(t) A(1)`, and the statement is
that the index of such a path does not depend on the time origin
(`TauCeti.SymplecticForm.conleyZehnderIndex_eq_of_apply_add`).

## Main results

* `TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_of_apply_add`: the index in a periodic frame
  does not depend on the point at which the loop starts.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the Conley–Zehnder index of a periodic orbit).
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

local notation "𝕀" => unitInterval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W}

/-- **The Conley–Zehnder index in a periodic frame along a rotated loop.** Let `Ψ` be a continuous
family of linear maps `T_(f 0) M ≃ T_(f t) M`, `t ∈ ℝ`, preserving `σ`, with `Ψ(0) = 1` and
`Ψ(t + 1) = Ψ(t) Ψ(1)`, and `ψ` a one-periodic symplectic frame along `f`. Let `Φ` be the family `Ψ`
along the loop `γ(t) = f(t)`, `t ∈ [0, 1]`, and `Φ'` the family `t ↦ Ψ(t + θ) Ψ(θ)⁻¹` along the loop
`γ'(t) = f(t + θ)`. Read in the frames `ψ(t)` and `ψ(t + θ)`, they have the same Conley–Zehnder
index. The families and frames along the loops are only compared with `Ψ` and `ψ` as maps into the
model space, so that the points of the loops need not be those of `f` by definition. -/
theorem frameConleyZehnderIndex_eq_of_apply_add {f : ℝ → M}
    {Ψ : ∀ t, TangentSpace I (f 0) ≃L[ℝ] TangentSpace I (f t)}
    (hΨ : Continuous fun q : ℝ × TangentSpace I (f 0) ↦
      (⟨f q.1, Ψ q.1 q.2⟩ : TangentBundle I M))
    (hΨσ : ∀ t u v, σ.eval₂ (f t) (Ψ t u) (Ψ t v) = σ.eval₂ (f 0) u v) (hΨ₀ : ∀ v, Ψ 0 v = v)
    (hΨ₁ : ∀ t v, Ψ (t + 1) v = Ψ t (Ψ 1 v)) {ψ : ∀ t, W ≃L[ℝ] TangentSpace I (f t)}
    (hψ : IsSymplecticFrame σ ω₀ f ψ) (hψ₁ : ∀ t v, ψ (t + 1) v = ψ t v) (θ : ℝ) {γ γ' : 𝕀 → M}
    {χ : ∀ t, W ≃L[ℝ] TangentSpace I (γ t)} (hχ : IsSymplecticFrame σ ω₀ γ χ)
    {χ' : ∀ t, W ≃L[ℝ] TangentSpace I (γ' t)} (hχ' : IsSymplecticFrame σ ω₀ γ' χ')
    (hχψ : ∀ (t : 𝕀) v, χ t v = ψ t v) (hχ'ψ : ∀ (t : 𝕀) v, χ' t v = ψ (t + θ) v)
    {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}
    (hΦ : Continuous fun q : 𝕀 × TangentSpace I (γ 0) ↦ (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)
    {Φ' : ∀ t, TangentSpace I (γ' 0) ≃L[ℝ] TangentSpace I (γ' t)}
    (hΦ' : Continuous fun q : 𝕀 × TangentSpace I (γ' 0) ↦
      (⟨γ' q.1, Φ' q.1 q.2⟩ : TangentBundle I M))
    (hΦ'σ : ∀ t u v, σ.eval₂ (γ' t) (Φ' t u) (Φ' t v) = σ.eval₂ (γ' 0) u v)
    (hΦΨ : ∀ (t : 𝕀) v, Φ t v = Ψ t v) (hΦ'Ψ : ∀ (t : 𝕀) v, Φ' t (Ψ θ v) = Ψ (t + θ) v) :
    frameConleyZehnderIndex ω₀ hχ' hΦ' hΦ'σ = frameConleyZehnderIndex ω₀ hχ hΦ hΦσ := by
  have hφ : IsSymplecticFrame σ ω₀ f fun t ↦ (ψ 0).trans (Ψ t) :=
    ⟨hΨ.comp (continuous_fst.prodMk ((ψ 0).continuous.comp continuous_snd)), fun t u v ↦
      (hΨσ t _ _).trans (hψ.apply_apply 0 u v)⟩
  -- The path `A(t) = ψ(t)⁻¹ Ψ(t) ψ(0)` read in the frame.
  let A (t : ℝ) : W ≃L[ℝ] W := ((ψ 0).trans (Ψ t)).trans (ψ t).symm
  have hψA (t : ℝ) (v : W) : (ψ t (A t v) : E) = Ψ t (ψ 0 v) := (ψ t).apply_symm_apply _
  have hA (t : ℝ) (v w : W) (h : (ψ t w : E) = Ψ t (ψ 0 v)) : A t v = w :=
    (ψ t).injective ((hψA t v).trans h.symm)
  have hψc {s t : ℝ} (h : s = t) (v : W) : (ψ s v : E) = ψ t v := by rw [h]
  rw [frameConleyZehnderIndex_def, frameConleyZehnderIndex_def]
  refine ω₀.conleyZehnderIndex_eq_of_apply_add (A := fun t ↦ (A t : W →L[ℝ] W))
    (continuous_trans_symm_of_continuous_frame hφ.continuous hψ.continuous)
    (hφ.apply_trans_symm_apply hψ)
    (ContinuousLinearMap.ext fun v ↦ hA 0 v v (hΨ₀ _).symm) (fun t v ↦ hA _ _ _ ?_) θ _ _ _ _
    (fun t ↦ ContinuousLinearMap.ext fun v ↦ ?_) fun t v ↦ ?_
  · -- `ψ(t + 1) A(t) A(1) = ψ(t) A(t) A(1) = Ψ(t) ψ(0) A(1) = Ψ(t) Ψ(1) ψ(0) = Ψ(t + 1) ψ(0)`.
    have h : (ψ 0 (A 1 v) : E) = Ψ 1 (ψ 0 v) :=
      (hψ₁ 0 _).symm.trans ((hψc (zero_add 1) _).trans (hψA 1 v))
    exact (hψ₁ t _).trans ((hψA t _).trans ((congrArg (Ψ t) h).trans (hΨ₁ t _).symm))
  · rw [framePath_apply]
    exact (χ t).symm_apply_eq.2 ((hΦΨ t _).trans ((congrArg (Ψ t) (hχψ 0 v)).trans
      ((hψA t v).symm.trans (hχψ t _).symm)))
  · -- `Φ'(t) ψ(θ) A(θ) = Φ'(t) Ψ(θ) ψ(0) = Ψ(t + θ) ψ(0) = ψ(t + θ) A(t + θ)`.
    have h : (χ' 0 (A θ v) : E) = Ψ θ (ψ 0 v) :=
      (hχ'ψ 0 _).trans ((hψc (zero_add θ) _).trans (hψA θ v))
    rw [framePath_apply]
    exact (χ' t).symm_apply_eq.2 ((congrArg (Φ' t) h).trans ((hΦ'Ψ t _).trans
      ((hψA (t + θ) v).symm.trans (hχ'ψ t _).symm)))

end TauCeti.SmoothTwoForm
