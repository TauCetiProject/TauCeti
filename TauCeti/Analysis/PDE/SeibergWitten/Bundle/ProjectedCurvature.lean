/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CliffordIsomorphism
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Twist

/-!
# Taubes's projected curvature equation on the fibres of a `Spinᶜ` structure

On a symplectic four-manifold Taubes perturbs the curvature equation of the Seiberg–Witten
equations by a large multiple `r` of the symplectic form. For `A = A₀ + 2 a`, with `a` a connection
on the line `E` of the label, write `G = i F_a`, so that `2 G = i (F_A - F_{A₀})`. With a forcing
`η` the curvature equation reads, on real two-forms,

`G + ⋆G = (r / 4) ω - q(√r ψ) - η`,

where `q` is the quadratic two-form of the positive spinors and `ψ` the normalized spinor. This is
the equation of `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature` in the flat model.
This file proves its projection onto the line `ℝ ω` on every fibre of a `Spinᶜ` structure.

**Any `Spinᶜ` structure.** Let `ω` be a two-form of the fibre over `x` that is self-dual for the
Hodge star of some orientation of the fibre and has `‖ω‖² = 2`. If `G` and `η` satisfy the
equation above, then

`⟪ω, G⟫ / 2 = (r / 8) (1 - ‖P_x(ω) ψ‖² + ‖P_x(-ω) ψ‖²) - ⟪ω, η⟫ / 4`

(`TauCeti.SpinCStructure.inner_div_two_eq_of_add_hodgeStar_eq`), where `P_x(±ω)` are the Clifford
projections (`TauCeti.SpinCStructure.cliffordProjection`). Equivalently, the orthogonal
projection of `2 G + η` onto `ℝ ω` is `(r / 4) (1 - ‖P_x(ω) ψ‖² + ‖P_x(-ω) ψ‖²) ω`
(`TauCeti.SpinCStructure.starProjection_two_smul_add_eq_of_add_hodgeStar_eq`), and the
`ω`-component of `G` differs from `(r / 8) (1 - ‖P_x(ω) ψ‖² + ‖P_x(-ω) ψ‖²)` by at most
`√2 ‖η‖ / 4` (`TauCeti.SpinCStructure.abs_inner_div_two_sub_le_of_add_hodgeStar_eq`).

**The canonical `Spinᶜ` structure.** For the canonical `Spinᶜ` structure `s_ω` of a rank-four
bundle with an orthogonal complex structure `J`, the Kähler two-vector `ω` of `J` is self-dual on
every fibre for the orientation that `s_ω` induces
(`TauCeti.OrthonormalFrameBundle.hodgeStar_kahlerForm`): a frame of `s_ω` carries `ω` to the Kähler
form of the model, which is self-dual, and intertwines the Hodge stars. With Taubes's splitting
`ψ = α u₀ + β`, where `u₀` is the canonical spinor, `α = ⟪u₀, ψ⟫` and `β = P_β ψ`, the projected
equation reads

`⟪ω, G⟫ / 2 = (r / 8) (1 - |α|² + ‖β‖²) - ⟪ω, η⟫ / 4`,
`π_ω (2 G + η) = (r / 4) (1 - |α|² + ‖β‖²) ω`

(`TauCeti.OrthonormalFrameBundle.inner_kahlerForm_div_two_eq_of_add_hodgeStar_eq`,
`TauCeti.OrthonormalFrameBundle.starProjection_two_smul_add_eq_of_add_hodgeStar_eq`). For the
twisted structure `s_ω ⊗ E` of a Hermitian line `E`, a positive spinor is `ψ = u₀ ⊗ α + β` with
`α ∈ E_x`, and the same identities hold with this `α`
(`TauCeti.OrthonormalFrameBundle.inner_kahlerForm_div_two_eq_of_add_hodgeStar_eq_twist`,
`TauCeti.OrthonormalFrameBundle.starProjection_two_smul_add_eq_of_add_hodgeStar_eq_twist`). The
Hodge star there is the one of the orientation induced by `s_ω`, the orientation of the
symplectic manifold.

The `ω`-component `⟪ω, G⟫ / 2` is the quantity `c` of Taubes's Hermitian curvature estimate: the
smallest eigenvalue of the Hermitian part of `G` is `c - |G⁻| / √2`. Its value
`(r / 8) (1 - |α|² + ‖β‖²)` up to the forcing is the input through which the curvature controls
the defect `1 - |α|²`.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d) and §3.
-/

public section

noncomputable section

open Bundle Module Module.End TauCeti CliffordAlgebra
open scoped InnerProductSpace TensorProduct

universe w

/-! ### The projected curvature equation for any `Spinᶜ` structure -/

namespace TauCeti.SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  (s : SpinCStructure F E 4) {x : X} [Fact (finrank ℝ (E x) = 4)]

/-- The dimension `Fact` makes the fibre finite-dimensional. -/
local instance finiteDimensionalProjectedCurvatureFiber : FiniteDimensional ℝ (E x) :=
  .of_fact_finrank_eq_succ 3

variable {oE : Orientation ℝ (E x) (Fin 4)}
  {ω : ⋀[ℝ]^2 (E x)} (hω : oE.hodgeStar (Eq.symm (Fact.out : finrank ℝ (E x) = 4)) ω = ω)
  (hω₂ : ‖ω‖ ^ 2 = 2)
  {r : ℝ} (hr : 0 ≤ r) {G η : ⋀[ℝ]^2 (E x)} {ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x}

include hω hω₂ hr

/-- **The `ω`-component of the curvature**: if `G + ⋆G = (r / 4) ω - q_x(√r ψ) - η`, the
large-parameter curvature equation for `G = i F_a`, on a fibre where `ω` is self-dual with
`‖ω‖² = 2`, then `⟪ω, G⟫ / 2 = (r / 8) (1 - ‖P_x(ω) ψ‖² + ‖P_x(-ω) ψ‖²) - ⟪ω, η⟫ / 4`. -/
theorem inner_div_two_eq_of_add_hodgeStar_eq
    (hG : G + oE.hodgeStar (Eq.symm (Fact.out : finrank ℝ (E x) = 4)) G =
      (r / 4) • ω - s.quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) - η) :
    ⟪ω, G⟫_ℝ / 2 = r / 8 * (1 - ‖s.cliffordProjection o hQ b ρ hρ x ω ψ‖ ^ 2 +
      ‖s.cliffordProjection o hQ b ρ hρ x (-ω) ψ‖ ^ 2) - ⟪ω, η⟫_ℝ / 4 := by
  have h := congrArg (⟪ω, ·⟫_ℝ) hG
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
    oE.inner_hodgeStar_right_of_hodgeStar_eq_self even_two _ hω, real_inner_self_eq_norm_sq,
    hω₂] at h
  have hq : ⟪ω, s.quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ)⟫_ℝ =
      r * ((‖s.cliffordProjection o hQ b ρ hρ x ω ψ‖ ^ 2 -
        ‖s.cliffordProjection o hQ b ρ hρ x (-ω) ψ‖ ^ 2) / 2) := by
    rw [real_inner_comm, quadraticTwoForm_smul, real_inner_smul_left, inner_quadraticTwoForm,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr]
  rw [hq] at h
  linear_combination h / 4

/-- **The projected curvature equation**: if `G + ⋆G = (r / 4) ω - q_x(√r ψ) - η` on a fibre where
`ω` is self-dual with `‖ω‖² = 2`, the orthogonal projection of `2 G + η` onto `ℝ ω` is
`(r / 4) (1 - ‖P_x(ω) ψ‖² + ‖P_x(-ω) ψ‖²) ω`. For `G = i F_a` and `A = A₀ + 2 a`, the form `2 G`
is `i (F_A - F_{A₀})`. -/
theorem starProjection_two_smul_add_eq_of_add_hodgeStar_eq
    (hG : G + oE.hodgeStar (Eq.symm (Fact.out : finrank ℝ (E x) = 4)) G =
      (r / 4) • ω - s.quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) - η) :
    (ℝ ∙ ω).starProjection ((2 : ℝ) • G + η) =
      (r / 4 * (1 - ‖s.cliffordProjection o hQ b ρ hρ x ω ψ‖ ^ 2 +
        ‖s.cliffordProjection o hQ b ρ hρ x (-ω) ψ‖ ^ 2)) • ω := by
  have h := inner_div_two_eq_of_add_hodgeStar_eq s hω hω₂ hr hG
  rw [Submodule.starProjection_singleton, inner_add_right, real_inner_smul_right, hω₂]
  congr 1
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  linear_combination 2 * h

/-- **The projected curvature equation, up to the forcing**: if
`G + ⋆G = (r / 4) ω - q_x(√r ψ) - η` on a fibre where `ω` is self-dual with `‖ω‖² = 2`, the
`ω`-component `⟪ω, G⟫ / 2` is `(r / 8) (1 - ‖P_x(ω) ψ‖² + ‖P_x(-ω) ψ‖²)` up to `√2 ‖η‖ / 4`. -/
theorem abs_inner_div_two_sub_le_of_add_hodgeStar_eq
    (hG : G + oE.hodgeStar (Eq.symm (Fact.out : finrank ℝ (E x) = 4)) G =
      (r / 4) • ω - s.quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) - η) :
    |⟪ω, G⟫_ℝ / 2 - r / 8 * (1 - ‖s.cliffordProjection o hQ b ρ hρ x ω ψ‖ ^ 2 +
      ‖s.cliffordProjection o hQ b ρ hρ x (-ω) ψ‖ ^ 2)| ≤ √2 * ‖η‖ / 4 := by
  rw [inner_div_two_eq_of_add_hodgeStar_eq s hω hω₂ hr hG, sub_sub_cancel_left, abs_neg,
    abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)]
  have hn : ‖ω‖ = √2 := by rw [← hω₂, Real.sqrt_sq (norm_nonneg ω)]
  have h := abs_real_inner_le_norm ω η
  rw [hn] at h
  linarith

end TauCeti.SpinCStructure

/-! ### The canonical `Spinᶜ` structure and its twists -/

namespace TauCeti.OrthonormalFrameBundle

open Orientation.HalfSpinModel SeibergWitten

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  {hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E)}
  {hJ₂ : ∀ x v, J x (J x v) = -v}
  {hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v}
  {hF : finrank ℝ F = 4} {e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))}
  {h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1}
  {h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalProjectedCurvatureModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)
  (hu₁ : ‖u‖ = 1)
  (hωV : o.hodgeStar (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V) JV.kahlerForm =
    JV.kahlerForm)
  {x : X} [Fact (finrank ℝ (E x) = 4)] {Jx : AlmostComplexStructure (E x)}
  (hJx : ∀ v, Jx v = J x v)

/-- The dimension `Fact` makes the fibre finite-dimensional. -/
local instance finiteDimensionalProjectedCurvatureCanonicalFiber : FiniteDimensional ℝ (E x) :=
  .of_fact_finrank_eq_succ 3

/-- The canonical `Spinᶜ` structure, abbreviated in this file. -/
local notation "𝔰" => canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂

/-- The Hodge star of two-forms on the fibre `E x`, for the orientation induced by the canonical
`Spinᶜ` structure, abbreviated in this file. -/
local notation "⋆ₓ" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure F E 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (Eq.symm (Fact.out : finrank ℝ (E x) = 4) : 2 + 2 = finrank ℝ (E x))

/-- The canonical spinor at `x`, abbreviated in this file. -/
local notation "u₀" => canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x

include hJV hωV hJx in
/-- **The Kähler two-vector is self-dual**: on every fibre, the Kähler two-vector `ω` of `J` is
fixed by the Hodge star of the orientation induced by the canonical `Spinᶜ` structure. A frame of
the canonical structure carries `ω` to the Kähler form of the model complex structure, which is
self-dual, and it intertwines the two Hodge stars. -/
theorem hodgeStar_kahlerForm : ⋆ₓ Jx.kahlerForm = Jx.kahlerForm := by
  have : ∀ y, Fact (finrank ℝ (E y) = 4) := fun y ↦
    ⟨hF ▸ ((trivializationAt F E y).continuousLinearEquivAt ℝ y
      (mem_baseSet_trivializationAt F E y)).toLinearEquiv.finrank_eq⟩
  obtain ⟨p⟩ : Nonempty ((unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) := inferInstance
  set q := canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p
  have hmap := map_vectorFrame_canonicalSpinCStructureInl_kahlerForm hJ hJ₂ hJ₀ hF e h₀ h₂ b hJV p
    hJx
  refine exteriorPower.map_injective_field ((𝔰).vectorFrame b q).injective ?_
  rw [SpinCStructure.map_vectorFrame_hodgeStar (o := o) (𝔰) q, hmap, hωV]

variable (hrank : finrank ℂ (positiveHalfSpinors o ρ) = 2)

include hJV hu hu₁ hωV hrank hJx in
/-- **The `ω`-component of the curvature in Taubes's splitting**: if
`G + ⋆G = (r / 4) ω - q_x(√r ψ) - η` on the fibre of the canonical `Spinᶜ` structure, for the
Kähler two-vector `ω` of `J`, then `⟪ω, G⟫ / 2 = (r / 8) (1 - |α|² + ‖β‖²) - ⟪ω, η⟫ / 4`, where
`ψ = α u₀ + β`, `α = ⟪u₀, ψ⟫` and `β = P_β ψ`. -/
theorem inner_kahlerForm_div_two_eq_of_add_hodgeStar_eq {r : ℝ} (hr : 0 ≤ r)
    {G η : ⋀[ℝ]^2 (E x)} {ψ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x}
    (hG : G + ⋆ₓ G =
      (r / 4) • Jx.kahlerForm - (𝔰).quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) - η) :
    ⟪Jx.kahlerForm, G⟫_ℝ / 2 = r / 8 * (1 - ‖⟪u₀, ψ⟫_ℂ‖ ^ 2 +
      ‖(𝔰).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ ^ 2) -
        ⟪Jx.kahlerForm, η⟫_ℝ / 4 := by
  rw [SpinCStructure.inner_div_two_eq_of_add_hodgeStar_eq (𝔰)
      (hodgeStar_kahlerForm hJV hωV hJx) (norm_kahlerForm_sq_eq_two hF hJx) hr hG,
    cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hωV hrank hJx,
    norm_smul, norm_canonicalSpinor, hu₁, mul_one]

include hJV hu hu₁ hωV hrank hJx in
/-- **Taubes's projected curvature equation**: if `G + ⋆G = (r / 4) ω - q_x(√r ψ) - η` on the fibre
of the canonical `Spinᶜ` structure, for the Kähler two-vector `ω` of `J`, the orthogonal
projection of `2 G + η` onto `ℝ ω` is `(r / 4) (1 - |α|² + ‖β‖²) ω`, where `ψ = α u₀ + β`,
`α = ⟪u₀, ψ⟫` and `β = P_β ψ`. -/
theorem starProjection_two_smul_add_eq_of_add_hodgeStar_eq {r : ℝ} (hr : 0 ≤ r)
    {G η : ⋀[ℝ]^2 (E x)} {ψ : (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x}
    (hG : G + ⋆ₓ G =
      (r / 4) • Jx.kahlerForm - (𝔰).quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) - η) :
    (ℝ ∙ Jx.kahlerForm).starProjection ((2 : ℝ) • G + η) =
      (r / 4 * (1 - ‖⟪u₀, ψ⟫_ℂ‖ ^ 2 +
        ‖(𝔰).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ ^ 2)) • Jx.kahlerForm := by
  rw [SpinCStructure.starProjection_two_smul_add_eq_of_add_hodgeStar_eq (𝔰)
      (hodgeStar_kahlerForm hJV hωV hJx) (norm_kahlerForm_sq_eq_two hF hJx) hr hG,
    cliffordProjection_kahlerForm_apply hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu hu₁ hωV hrank hJx,
    norm_smul, norm_canonicalSpinor, hu₁, mul_one]

section Twist

variable {Jc : Bundle.ContinuousComplexStructure F E} (hJc : ∀ x v, Jc x v = J x v)
  {GK : Type*} [NormedAddCommGroup GK] [NormedSpace ℂ GK]
  [Fact (finrank ℝ F = 2 * finrank ℂ GK)] [FiniteDimensional ℂ GK] [FiniteDimensional ℝ F]
  (hrank' : finrank ℂ (eigenspace (ρ (chirality Q o)) 1) = 2)
  {ω : o.HalfSpinModel hQ b ρ hρ 1 [⋀^Fin 2]→ₗ[ℂ] ℂ} (hω : ω ≠ 0) (hu₀ : u ≠ 0)
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]

/-- The twisted splitting `W⁺(s_ω ⊗ E)_x ≃ E_x × (K⁻¹_x ⊗ E_x)`, abbreviated in this file. -/
local notation "σ'" =>
  canonicalHalfSpinorTwistEquivProd (G := GK) hJ hJ₂ hJ₀ hF e h₀ h₂ hJc hrank' hω hu₀ L x

include hJV hu hu₁ hωV hJx in
/-- **The `ω`-component of the curvature for the label `E`**: if
`G + ⋆G = (r / 4) ω - q_x(√r ψ) - η` on the fibre of the twisted canonical `Spinᶜ` structure
`s_ω ⊗ E`, for the Kähler two-vector `ω` of `J` and the Hodge star of the orientation induced by
`s_ω`, then `⟪ω, G⟫ / 2 = (r / 8) (1 - ‖α‖² + ‖β‖²) - ⟪ω, η⟫ / 4`, where `ψ = u₀ ⊗ α + β`,
`α ∈ E_x` is the `E`-component of `ψ` and `β = P_β ψ`. -/
theorem inner_kahlerForm_div_two_eq_of_add_hodgeStar_eq_twist {r : ℝ} (hr : 0 ≤ r)
    {G η : ⋀[ℝ]^2 (E x)} {ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x}
    (hG : G + ⋆ₓ G = (r / 4) • Jx.kahlerForm -
      ((𝔰).twist L).quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) - η) :
    ⟪Jx.kahlerForm, G⟫_ℝ / 2 = r / 8 * (1 - ‖(σ' ψ).1‖ ^ 2 +
      ‖((𝔰).twist L).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ ^ 2) -
        ⟪Jx.kahlerForm, η⟫_ℝ / 4 := by
  rw [SpinCStructure.inner_div_two_eq_of_add_hodgeStar_eq ((𝔰).twist L)
      (hodgeStar_kahlerForm hJV hωV hJx) (norm_kahlerForm_sq_eq_two hF hJx) hr hG,
    norm_cliffordProjection_twist_kahlerForm_apply (G := GK) hJc hrank' hω hu₀ L hJV hu hu₁ hωV hJx]

include hJV hu hu₁ hωV hJx in
/-- **Taubes's projected curvature equation for the label `E`**: if
`G + ⋆G = (r / 4) ω - q_x(√r ψ) - η` on the fibre of the twisted canonical `Spinᶜ` structure
`s_ω ⊗ E`, for the Kähler two-vector `ω` of `J` and the Hodge star of the orientation induced by
`s_ω`, the orthogonal projection of `2 G + η` onto `ℝ ω` is `(r / 4) (1 - ‖α‖² + ‖β‖²) ω`, where
`ψ = u₀ ⊗ α + β`, `α ∈ E_x` is the `E`-component of `ψ` and `β = P_β ψ`. -/
theorem starProjection_two_smul_add_eq_of_add_hodgeStar_eq_twist {r : ℝ} (hr : 0 ≤ r)
    {G η : ⋀[ℝ]^2 (E x)} {ψ : ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ 1 x}
    (hG : G + ⋆ₓ G = (r / 4) • Jx.kahlerForm -
      ((𝔰).twist L).quadraticTwoForm o hQ b ρ hρ x (((√r : ℝ) : ℂ) • ψ) - η) :
    (ℝ ∙ Jx.kahlerForm).starProjection ((2 : ℝ) • G + η) =
      (r / 4 * (1 - ‖(σ' ψ).1‖ ^ 2 +
        ‖((𝔰).twist L).cliffordProjection o hQ b ρ hρ x (-Jx.kahlerForm) ψ‖ ^ 2)) •
          Jx.kahlerForm := by
  rw [SpinCStructure.starProjection_two_smul_add_eq_of_add_hodgeStar_eq ((𝔰).twist L)
      (hodgeStar_kahlerForm hJV hωV hJx) (norm_kahlerForm_sq_eq_two hF hJx) hr hG,
    norm_cliffordProjection_twist_kahlerForm_apply (G := GK) hJc hrank' hω hu₀ L hJV hu hu₁ hωV hJx]

end Twist

end TauCeti.OrthonormalFrameBundle
