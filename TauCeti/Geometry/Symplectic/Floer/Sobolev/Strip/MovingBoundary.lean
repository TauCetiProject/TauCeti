/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.MovingBoundary
public import TauCeti.Geometry.Symplectic.JHolomorphic.StripSobolev

/-!
# The Cauchy–Riemann operator on the strip with moving boundary conditions

For a constant almost complex structure `J` on a finite-dimensional vector space `V` and two
families of subspaces `ℓ₀, ℓ₁ : ℝ → Submodule ℝ V`, this file defines the operator
`ξ ↦ ∂s ξ + J ∂t ξ` from `W^{1,2}` sections of the strip `ℝ × [0, 1]` with `ξ (s, 0) ∈ ℓ₀ s` and
`ξ (s, 1) ∈ ℓ₁ s` to `L²`, `TauCeti.StripSobolev.movingCauchyRiemann`. When `ℓ₀ s` and `ℓ₁ s` are
the tangent spaces of two submanifolds at the boundary values of a `J`-holomorphic strip in `V`,
this is the linearization of the Cauchy–Riemann equation at that strip. On the jet of a test
section `ξ` it is `∂s ξ + J ∂t ξ` (`TauCeti.StripSobolev.movingCauchyRiemann_jetLp_ae_eq`). For
constant families it is the operator `TauCeti.StripSobolev.cauchyRiemann`
(`TauCeti.StripSobolev.movingCauchyRiemann_const_apply`).

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547, §2.
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, §7.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : AlmostComplexStructure V} {ℓ₀ ℓ₁ : ℝ → Submodule ℝ V}

variable (J ℓ₀ ℓ₁) in
/-- The Cauchy–Riemann operator `ξ ↦ ∂s ξ + J ∂t ξ` on `W^{1,2}` sections of the strip with moving
boundary values in `ℓ₀ s` along `t = 0` and in `ℓ₁ s` along `t = 1`, with values in `L²`. -/
def movingCauchyRiemann : jetClosure 2 (movingTestSection ℓ₀ ℓ₁) →L[ℝ] Lp V 2 stripMeasure :=
  (jetOperator 2 stripMeasure fun _ ↦ cauchyRiemannJetCoeff J).comp
    (jetClosure 2 (movingTestSection ℓ₀ ℓ₁)).subtypeL

/-- The Cauchy–Riemann operator with moving boundary conditions is the restriction to `W^{1,2}`
sections of the first-order operator of its constant coefficient field. -/
theorem movingCauchyRiemann_def : movingCauchyRiemann J ℓ₀ ℓ₁ =
    (jetOperator 2 stripMeasure fun _ ↦ cauchyRiemannJetCoeff J).comp
      (jetClosure 2 (movingTestSection ℓ₀ ℓ₁)).subtypeL :=
  (rfl)

/-- The Cauchy–Riemann operator with moving boundary conditions is the first-order operator of its
constant coefficient field on `L²` jets. -/
theorem movingCauchyRiemann_apply (x : jetClosure 2 (movingTestSection ℓ₀ ℓ₁)) :
    movingCauchyRiemann J ℓ₀ ℓ₁ x = jetOperator 2 stripMeasure (fun _ ↦ cauchyRiemannJetCoeff J)
      (x : Lp (V × V × V) 2 stripMeasure) :=
  (rfl)

/-- The Cauchy–Riemann operator with moving boundary conditions acts pointwise on `L²` jets:
`(v, v_s, v_t) ↦ v_s + J v_t`. -/
theorem coeFn_movingCauchyRiemann (x : jetClosure 2 (movingTestSection ℓ₀ ℓ₁)) :
    movingCauchyRiemann J ℓ₀ ℓ₁ x =ᵐ[stripMeasure]
      fun z ↦ ((x : Lp (V × V × V) 2 stripMeasure) z).2.1 +
        J ((x : Lp (V × V × V) 2 stripMeasure) z).2.2 := by
  filter_upwards [coeFn_jetOperator (memLp_top_const (cauchyRiemannJetCoeff J))
    (x : Lp (V × V × V) 2 stripMeasure)] with z hz
  rw [movingCauchyRiemann_apply, hz, cauchyRiemannJetCoeff_apply]

/-- On the `L²` jet of a test section `ξ` with moving boundary conditions, the Cauchy–Riemann
operator is `∂s ξ + J ∂t ξ`. -/
theorem movingCauchyRiemann_jetLp_ae_eq (ξ : movingTestSection ℓ₀ ℓ₁) :
    movingCauchyRiemann J ℓ₀ ℓ₁
        ⟨jetLp 2 (movingTestSection ℓ₀ ℓ₁) ξ, jetLp_mem_jetClosure ξ⟩ =ᵐ[stripMeasure]
      fun z ↦ fderiv ℝ (ξ : ℝ × ℝ → V) z stdComplexLineReal +
        J (fderiv ℝ (ξ : ℝ × ℝ → V) z stdComplexLineImag) := by
  filter_upwards [coeFn_movingCauchyRiemann (J := J)
    ⟨jetLp 2 (movingTestSection ℓ₀ ℓ₁) ξ, jetLp_mem_jetClosure ξ⟩, coeFn_jetLp 2 ξ] with z h₁ h₂
  rw [h₁, h₂, ← cauchyRiemannJetCoeff_apply, cauchyRiemannJetCoeff_jet]

/-- For constant boundary conditions, the operator is the Cauchy–Riemann operator
`TauCeti.StripSobolev.cauchyRiemann`. -/
theorem movingCauchyRiemann_const_apply (F₀ F₁ : Submodule ℝ V)
    (x : jetClosure 2 (movingTestSection (fun _ ↦ F₀) fun _ ↦ F₁)) :
    movingCauchyRiemann J (fun _ ↦ F₀) (fun _ ↦ F₁) x =
      cauchyRiemann J F₀ F₁ ⟨x, by simpa using x.property⟩ := by
  rw [movingCauchyRiemann_apply, cauchyRiemann_apply]

end TauCeti.StripSobolev
