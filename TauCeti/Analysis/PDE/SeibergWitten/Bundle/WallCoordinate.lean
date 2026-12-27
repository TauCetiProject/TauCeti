/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Signature
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Circle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.SpinC
public import TauCeti.Geometry.Manifold.SmoothSingular.Area
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.FirstChernClass
import TauCeti.Analysis.PDE.SeibergWitten.Reducible
import TauCeti.Analysis.PDE.SeibergWitten.WallCoordinate
import TauCeti.Geometry.Lie.MaurerCartan.Circle
import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.PoincareDual
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing

/-!
# The wall coordinate of a `Spinᶜ` structure on a closed four-manifold

Let `X` be a closed connected oriented Riemannian four-manifold, `s` a `Spinᶜ` structure over `X`,
and `γ` a closed self-dual two-form. The wall coordinate of a perturbation `i η` of the
Seiberg–Witten curvature equation of `s` is

`w(η) = ∫_X ⟨F - η, γ⟩ vol`,

where `F` is the curvature form of a connection `A` on the determinant circle bundle, `F_A = i F`.
When `b₂⁺ = 1` and `γ` spans the closed self-dual forms, the equations have a reducible solution
exactly when `w = 0`, and `w > 0`, `w < 0` are the two chambers.

This file computes `w` from the integral first Chern class `l = c₁(s) ∈ H²(X; ℤ)`. The form `γ` is a
form such as the symplectic form of `X`, whose periods are arbitrary real numbers, so the cup
product `l ∪ [γ]` is evaluated by integrating `γ` over the Poincaré dual `PD(l) ∈ H₂(X; ℤ)`.
Chern–Weil theory gives `∫_X F ∧ γ = -2π ∫_{PD(l)} γ`, hence

`w(η) = -2π (∫_{PD(l)} γ + (1 / 2π) ∫_X ⟨η, γ⟩ vol)`,

independently of `A`. For `η = 0` this is `-2π (l ∪ [γ])[X]`.

Taubes's large-parameter perturbation concerns a twist `s ⊗ E` by a Hermitian line `E`, with
`e = c₁(E)`. It is built from a connection `A₀` on the determinant circle bundle of `s`, with
curvature form `F₀`, as `η_r = F₀⁺ - (r / 4) γ`. Since `c₁(s ⊗ E) = c₁(s) + 2 e`, a further forcing
`ρ` gives

`w(η_r + ρ) = (r / 4) ‖γ‖₂² - 4π ∫_{PD(e)} γ - ∫_X ⟨ρ, γ⟩ vol`.

The first term grows linearly in `r` and the others are bounded, so `η_r + ρ` lies in the chamber
`w > 0` for large `r`, with a gap that is linear in `r` and uniform in `ρ` with bounded `L²` norm.
In the case `b₂⁺ = 1` the vanishing of the right-hand side is also sufficient for the existence of a
reducible solution.

`TauCeti.Analysis.PDE.SeibergWitten.WallCoordinate` proves the analogous formulas for arbitrary
closed forms, with the pairing of de Rham classes in place of the Chern classes. It indexes an
imaginary form `β` by the real form `i β`, which is the negative of the convention `β = i F` for
curvature forms used here.

## Main results

* `TauCeti.SeibergWitten.integralTopForm_inner_sub_eq_zero_of_selfDualPart_eq`: `w` vanishes when
  there is a reducible solution.
* `TauCeti.SpinCStructure.integralTopForm_wedge_circleCurvature_eq_areaHom`:
  `∫_X F ∧ γ = -2π ∫_{PD(c₁(s))} γ`.
* `TauCeti.SpinCStructure.integralTopForm_inner_circleCurvature_sub_eq`: the formula for `w(η)`.
* `TauCeti.SpinCStructure.integralTopForm_inner_circleCurvature_twist_sub_eq`: the formula for
  `w(η_r + ρ)` on `s ⊗ E`.
* `TauCeti.SpinCStructure.mul_div_le_integralTopForm_inner_circleCurvature_twist_sub`: the wall gap
  with an explicit threshold.
* `TauCeti.SpinCStructure.`
  `exists_forall_ge_mul_div_le_integralTopForm_inner_circleCurvature_twist_sub`:
  `η_r + ρ` lies in the chamber `w > 0` for all large `r`.
* `TauCeti.SpinCStructure.exists_selfDualPart_circleCurvature_twist_eq_iff`: for `b₂⁺ = 1`,
  reducible solutions for `η_r + ρ` exist exactly when `w(η_r + ρ) = 0`.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995), 221–238.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press (1996), Chapter 6.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra TauCeti.CliffordAlgebra TauCeti.PrincipalBundle
open scoped ContDiff Manifold Real

-- Cohomology with unit coefficients, in which Poincaré duality is stated, has the `ℤ`-linear
-- structure `ModuleCat.instLinear`; instance search would find `Linear.preadditiveIntLinear`.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti

variable {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [CompactSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]

/-- The `L²` pairing `∫_X ⟨α, β⟩ vol` of smooth two-forms on `X`, for the orientation `o`. -/
local notation "⟪" α ", " β "⟫_[" o "]" => integralTopForm o (fun x ↦
  alternatingFormInner (TangentSpace _ x) 2 (Subtype.val α x) (Subtype.val β x) •
    riemannianVolumeForm o x)

/-- The Poincaré dual in `H₂(X; ℤ)` of a class of `H²(X; ℤ)`, for the orientation `o` of `X`. -/
local notation "PD[" hE ", " o "](" u ")" =>
  HomologicalOrientation.secondPoincareDualEquiv
    (Manifold.Orientation.toHomologicalOrientation hE o) hE rfl
      (TopCat.uliftIntegralCohomologyEquiv (TopCat.of _) 2 u)

namespace SeibergWitten

omit [T2Space B] [CompactSpace B] in
/-- **The wall coordinate vanishes on reducible solutions.** If the self-dual part of a two-form `F`
is `η`, then `∫_X ⟨F - η, γ⟩ vol = 0` for every self-dual two-form `γ`. For the curvature form `F`
of a determinant connection, `F⁺ = η` is the equation of a reducible solution of the Seiberg–Witten
equations with perturbation `η`. -/
theorem integralTopForm_inner_sub_eq_zero_of_selfDualPart_eq
    {o : Manifold.Orientation IB B (Fin (2 + 2))} {F η γ : SmoothForm IB B ℝ 2}
    (hγ : γ ∈ SmoothForm.selfDualForms o) (hF : SmoothForm.selfDualPart o F = η) :
    ⟪F - η, γ⟫_[o] = 0 := by
  subst hF
  convert integralTopForm_zero o using 2
  funext x
  rw [Submodule.coe_sub, Pi.sub_apply, LinearMap.map_sub₂, SmoothForm.coe_selfDualPart,
    RoughForm.alternatingFormInner_selfDualPart_of_mem_selfDualForms o _
      (SmoothForm.coe_mem_selfDualForms_iff.2 hγ) x, sub_self, zero_smul, Pi.zero_apply]

end SeibergWitten

namespace SpinCStructure

variable [IB.Boundaryless] [ConnectedSpace B] [ChartedSpace EB B]

section Untwisted

variable {n : ℕ} [NeZero n] {F : Type*} {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (nondegenerate_realCliffordForm n 0).ne_zero) s.P IB (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
  {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle
    (spinCDetCircleBundle n (nondegenerate_realCliffordForm n 0).ne_zero s.P))
      (EuclideanSpace ℝ (Fin 1)) 1}

omit [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)] in
/-- **Chern–Weil for a determinant connection against a closed two-form.** Let `s` be a `Spinᶜ`
structure over a closed connected four-manifold `X` oriented by `o`, and `A` a connection form on
its determinant circle bundle with curvature `F_A = i F`. For every closed two-form `γ`, with
arbitrary real periods, `∫_X F ∧ γ = -2π ∫_{PD(c₁(s))} γ`. -/
theorem integralTopForm_wedge_circleCurvature_eq_areaHom (hE : finrank ℝ EB = 3 + 1)
    (o : Manifold.Orientation IB B (Fin 4)) (hA : IsConnectionForm A) (γ : closedForms IB B 2) :
    integralTopForm o (RoughForm.wedge (k := 2) (l := 2) hA.circleCurvature.val γ.val.val) =
      -(2 * π * areaHom γ PD[hE, o](s.firstChernClass)) := by
  rw [firstChernClass_eq_lineFirstChernClass_extend]
  exact hA.integralTopForm_wedge_circleCurvature_eq_areaHom hE o γ

/-- **The wall coordinate is `-2πΔ`.** Let `s` be a `Spinᶜ` structure over a closed connected
Riemannian four-manifold `X` oriented by `o`, with `l = c₁(s)`, let `A` be a connection form on its
determinant circle bundle with curvature `F_A = i F`, and `γ` a closed self-dual two-form. For every
real two-form `η`, the perturbation `i η` has the wall coordinate

`∫_X ⟨F - η, γ⟩ vol = -2π (∫_{PD(l)} γ + (1 / 2π) ∫_X ⟨η, γ⟩ vol)`,

which does not depend on `A`. -/
theorem integralTopForm_inner_circleCurvature_sub_eq (hE : finrank ℝ EB = 3 + 1)
    (o : Manifold.Orientation IB B (Fin (2 + 2))) (hA : IsConnectionForm A)
    {γ : closedForms IB B 2} (hγ : γ.val ∈ SmoothForm.selfDualForms o) (η : SmoothForm IB B ℝ 2) :
    ⟪hA.circleCurvature - η, γ.val⟫_[o] =
      -(2 * π * (areaHom γ PD[hE, o](s.firstChernClass) + (2 * π)⁻¹ * ⟪η, γ.val⟫_[o])) := by
  have hc : γ.val ∈ compactlySupportedForms IB B 2 := by simp [compactlySupportedForms_eq_top]
  have h := SmoothForm.integralTopForm_inner_add_left o rfl (hA.circleCurvature - η) η γ.val
    (.inr hc)
  rw [sub_add_cancel, RoughForm.inner_smul_riemannianVolumeForm_eq_wedge_of_mem_selfDualForms o _
    (SmoothForm.coe_mem_selfDualForms_iff.2 hγ)] at h
  have h' := s.integralTopForm_wedge_circleCurvature_eq_areaHom hE o hA γ
  have hπ : 2 * π * ((2 * π)⁻¹ * ⟪η, γ.val⟫_[o]) = ⟪η, γ.val⟫_[o] :=
    mul_inv_cancel_left₀ (by positivity) _
  rw [mul_add, hπ]
  linarith

end Untwisted

section Twisted

variable {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  (s : SpinCStructure F E n)
  (Q : B → Type) [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (nondegenerate_realCliffordForm n 0).ne_zero) s.P IB (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (nondegenerate_realCliffordForm n 0).ne_zero) (s.twist Q).P IB
      (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
  {A₀ : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle
    (spinCDetCircleBundle n (nondegenerate_realCliffordForm n 0).ne_zero s.P))
      (EuclideanSpace ℝ (Fin 1)) 1}
  {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle
    (spinCDetCircleBundle n (nondegenerate_realCliffordForm n 0).ne_zero (s.twist Q).P))
      (EuclideanSpace ℝ (Fin 1)) 1}

/-- The first Chern class `e = c₁(E)` of the Hermitian line `E = Q ×_{U(1)} ℂ`. -/
local notation "c₁E" => lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ)

variable {s Q}

omit [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)] in
/-- The pairing of `(F₀ - F) / 2` with a closed two-form `γ` is `2π ∫_{PD(e)} γ`, because
`c₁(s ⊗ E) = c₁(s) + 2 e`. -/
private theorem poincarePairing_inv_two_smul_sub_eq (hE : finrank ℝ EB = 3 + 1)
    (o : Manifold.Orientation IB B (Fin (2 + 2))) (hA₀ : IsConnectionForm A₀)
    (hA : IsConnectionForm A) {γ : closedForms IB B 2}
    (hγ : γ.val ∈ compactlySupportedClosedForms IB B 2)
    (hF : (2 : ℝ)⁻¹ • (hA₀.circleCurvature - hA.circleCurvature) ∈ closedForms IB B 2) :
    poincarePairing IB B o (deRhamCohomology.mk IB 2 ⟨_, hF⟩)
        (compactlySupportedDeRhamCohomology.mk IB 2 ⟨γ.val, hγ⟩) =
      2 * π * areaHom γ PD[hE, o](c₁E) := by
  have h₀ := s.integralTopForm_wedge_circleCurvature_eq_areaHom hE o hA₀ γ
  have h := (s.twist Q).integralTopForm_wedge_circleCurvature_eq_areaHom hE o hA γ
  rw [firstChernClass_twist, map_add, map_nsmul, map_add, map_nsmul, map_add, map_nsmul,
    nsmul_eq_mul] at h
  rw [← SmoothForm.coe_wedge, ← SmoothForm.integralTopFormₗ_apply] at h₀ h
  rw [poincarePairing_mk, ← SmoothForm.coe_wedge, ← SmoothForm.integralTopFormₗ_apply, map_smul,
    LinearMap.smul_apply, map_smul, map_sub, LinearMap.sub_apply, map_sub, h₀, h, smul_eq_mul]
  push_cast
  ring

omit [T2Space B] [CompactSpace B] [IB.Boundaryless] [ConnectedSpace B] [ChartedSpace EB B] in
/-- The difference of `F` and Taubes's perturbation, in the form of
`TauCeti.Analysis.PDE.SeibergWitten.WallCoordinate`, where the real form of a connection is the
negative of its curvature form. -/
private theorem circleCurvature_sub_eq (o : Manifold.Orientation IB B (Fin (2 + 2)))
    (F₀ F γ ρ : SmoothForm IB B ℝ 2) (r : ℝ) :
    F - (SmoothForm.selfDualPart o F₀ - (r / 4) • γ + ρ) =
      SmoothForm.selfDualPart o (-F₀) + (r / 4) • γ + -ρ -
        (-F₀ + (2 : ℝ) • ((2 : ℝ)⁻¹ • (F₀ - F))) := by
  rw [map_neg]
  module

/-- **The wall coordinate of Taubes's perturbation.** Let `s` be a `Spinᶜ` structure over a closed
connected Riemannian four-manifold `X` oriented by `o`, `E` a Hermitian line with `e = c₁(E)`, and
`γ` a closed self-dual two-form. Let `F₀` and `F` be the curvature forms of connections `A₀` and `A`
on the determinant circle bundles of `s` and `s ⊗ E`. For every real `r` and two-form `ρ`,

`∫_X ⟨F - (F₀⁺ - (r / 4) γ + ρ), γ⟩ vol = (r / 4) ‖γ‖₂² - 4π ∫_{PD(e)} γ - ∫_X ⟨ρ, γ⟩ vol`. -/
theorem integralTopForm_inner_circleCurvature_twist_sub_eq (hE : finrank ℝ EB = 3 + 1)
    (o : Manifold.Orientation IB B (Fin (2 + 2))) (hA₀ : IsConnectionForm A₀)
    (hA : IsConnectionForm A) {γ : closedForms IB B 2} (hγ : γ.val ∈ SmoothForm.selfDualForms o)
    (r : ℝ) (ρ : SmoothForm IB B ℝ 2) :
    ⟪hA.circleCurvature -
        (SmoothForm.selfDualPart o hA₀.circleCurvature - (r / 4) • γ.val + ρ), γ.val⟫_[o] =
      r / 4 * ⟪γ.val, γ.val⟫_[o] - 4 * π * areaHom γ PD[hE, o](c₁E) - ⟪ρ, γ.val⟫_[o] := by
  have hc : γ.val ∈ compactlySupportedClosedForms IB B 2 :=
    (mem_compactlySupportedClosedForms _).2 ⟨by simp [compactlySupportedForms_eq_top], γ.property⟩
  have hF : (2 : ℝ)⁻¹ • (hA₀.circleCurvature - hA.circleCurvature) ∈ closedForms IB B 2 :=
    Submodule.smul_mem _ _ (sub_mem hA₀.isClosed_circleCurvature.mem_closedForms
      hA.isClosed_circleCurvature.mem_closedForms)
  rw [circleCurvature_sub_eq,
    SeibergWitten.integralTopForm_inner_selfDualPart_add_smul_add_sub_eq o hc hγ hF,
    poincarePairing_inv_two_smul_sub_eq hE o hA₀ hA hc hF, ← neg_one_smul ℝ ρ,
    SmoothForm.integralTopForm_inner_smul_left]
  ring

/-- **The uniform wall gap at large parameter.** In the situation of
`TauCeti.SpinCStructure.integralTopForm_inner_circleCurvature_twist_sub_eq`, suppose that
`a ≤ ‖γ‖₂²` with `a > 0`, `|∫_{PD(e)} γ| ≤ b` and `‖ρ‖₂² ≤ c`. Then the wall coordinate of
`F₀⁺ - (r / 4) γ + ρ` is at least `r a / 8` as soon as `4 a + 32 π b + 4 c ≤ r a`. The threshold and
the gap depend only on `a`, `b` and `c`, so they are uniform over all connections and over every
family of metrics, forms `γ` and forcings `ρ` with such bounds. -/
theorem mul_div_le_integralTopForm_inner_circleCurvature_twist_sub (hE : finrank ℝ EB = 3 + 1)
    (o : Manifold.Orientation IB B (Fin (2 + 2))) (hA₀ : IsConnectionForm A₀)
    (hA : IsConnectionForm A) {γ : closedForms IB B 2} (hγ : γ.val ∈ SmoothForm.selfDualForms o)
    {r a b c : ℝ} (ha : 0 < a) (haγ : a ≤ ⟪γ.val, γ.val⟫_[o])
    (hb : |areaHom γ PD[hE, o](c₁E)| ≤ b) {ρ : SmoothForm IB B ℝ 2} (hρ : ⟪ρ, ρ⟫_[o] ≤ c)
    (hr : 4 * a + 32 * π * b + 4 * c ≤ r * a) :
    r * a / 8 ≤ ⟪hA.circleCurvature -
      (SmoothForm.selfDualPart o hA₀.circleCurvature - (r / 4) • γ.val + ρ), γ.val⟫_[o] := by
  have hc : γ.val ∈ compactlySupportedClosedForms IB B 2 :=
    (mem_compactlySupportedClosedForms _).2 ⟨by simp [compactlySupportedForms_eq_top], γ.property⟩
  have hF : (2 : ℝ)⁻¹ • (hA₀.circleCurvature - hA.circleCurvature) ∈ closedForms IB B 2 :=
    Submodule.smul_mem _ _ (sub_mem hA₀.isClosed_circleCurvature.mem_closedForms
      hA.isClosed_circleCurvature.mem_closedForms)
  rw [circleCurvature_sub_eq]
  refine SeibergWitten.mul_div_le_integralTopForm_inner_selfDualPart_add_smul_add_sub o hc hγ hF _ _
    ha haγ (b := 2 * π * b) (c := c) ?_ ?_ (by linarith)
  · rw [poincarePairing_inv_two_smul_sub_eq hE o hA₀ hA hc hF, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * π)]
    gcongr
  · simpa using hρ

variable (s Q) in
/-- **The large-parameter perturbations lie in the chamber `w > 0`.** Let `s` be a `Spinᶜ` structure
over a closed connected Riemannian four-manifold `X` oriented by `o`, `E` a Hermitian line, `γ ≠ 0`
a closed self-dual two-form and `c` a real number. There is `r₀ > 0` such that for all `r ≥ r₀`, all
two-forms `ρ` with `‖ρ‖₂² ≤ c`, and all connections `A₀` and `A` on the determinant circle bundles
of `s` and `s ⊗ E`, with curvature forms `F₀` and `F`, the wall coordinate of
`F₀⁺ - (r / 4) γ + ρ` is at least `r ‖γ‖₂² / 8 > 0`. -/
theorem exists_forall_ge_mul_div_le_integralTopForm_inner_circleCurvature_twist_sub
    (hE : finrank ℝ EB = 3 + 1) (o : Manifold.Orientation IB B (Fin (2 + 2)))
    {γ : closedForms IB B 2} (hγ : γ.val ∈ SmoothForm.selfDualForms o) (hγ₀ : γ ≠ 0) (c : ℝ) :
    ∃ r₀ > 0, ∀ r ≥ r₀, ∀ ρ : SmoothForm IB B ℝ 2, ⟪ρ, ρ⟫_[o] ≤ c →
      ∀ (A₀ : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle
          (spinCDetCircleBundle n (nondegenerate_realCliffordForm n 0).ne_zero s.P))
          (EuclideanSpace ℝ (Fin 1)) 1) (hA₀ : IsConnectionForm A₀)
        (A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle
          (spinCDetCircleBundle n (nondegenerate_realCliffordForm n 0).ne_zero (s.twist Q).P))
          (EuclideanSpace ℝ (Fin 1)) 1) (hA : IsConnectionForm A),
        r * ⟪γ.val, γ.val⟫_[o] / 8 ≤ ⟪(hA.circleCurvature -
          (SmoothForm.selfDualPart o hA₀.circleCurvature - (r / 4) • γ.val + ρ) :
            SmoothForm IB B ℝ 2), γ.val⟫_[o] := by
  have ha : 0 < ⟪γ.val, γ.val⟫_[o] :=
    SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_pos o rfl
      (by simp [compactlySupportedForms_eq_top]) fun h ↦ hγ₀ (Subtype.ext h)
  set a := ⟪γ.val, γ.val⟫_[o]
  set b := |areaHom γ PD[hE, o](c₁E)|
  refine ⟨max 1 ((4 * a + 32 * π * b + 4 * c) / a), by positivity, fun r hr ρ hρ A₀ hA₀ A hA ↦
    mul_div_le_integralTopForm_inner_circleCurvature_twist_sub hE o hA₀ hA hγ ha le_rfl le_rfl hρ
      ((div_le_iff₀ ha).1 ((le_max_right _ _).trans hr))⟩

end Twisted

/-! ### Reducible solutions when `b₂⁺ = 1` -/

section Reducible

variable {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (CoordinateSpace m) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace m) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace m) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace m) ∞ (CoordinateSpace m)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace m) x)]
  {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : M → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  (s : SpinCStructure F E n)
  (Q : M → Type) [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (nondegenerate_realCliffordForm n 0).ne_zero) s.P 𝓘(ℝ, CoordinateSpace m)
      (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (nondegenerate_realCliffordForm n 0).ne_zero) (s.twist Q).P 𝓘(ℝ, CoordinateSpace m)
      (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
  {A₀ : SmoothForm (𝓘(ℝ, CoordinateSpace m).prod (𝓡 1)) (ManifoldTotalSpace Circle
    (spinCDetCircleBundle n (nondegenerate_realCliffordForm n 0).ne_zero s.P))
      (EuclideanSpace ℝ (Fin 1)) 1}

/-- **Reducible solutions of Taubes's perturbed equations when `b₂⁺ = 1`.** Let `X` be a closed
connected oriented Riemannian four-manifold whose closed self-dual two-forms are the multiples of
`γ ≠ 0`, `s` a `Spinᶜ` structure over `X`, `E` a Hermitian line with `e = c₁(E)`, and `F₀` the
curvature form of a connection on the determinant circle bundle of `s`. For a real `r` and a
self-dual two-form `ρ`, some connection on the determinant circle bundle of `s ⊗ E` has curvature
form `F` with `F⁺ = F₀⁺ - (r / 4) γ + ρ` exactly when

`(r / 4) ‖γ‖₂² - 4π ∫_{PD(e)} γ - ∫_X ⟨ρ, γ⟩ vol = 0`.

For `ρ = 0` this happens for a single value of `r`. -/
theorem exists_selfDualPart_circleCurvature_twist_eq_iff
    (hE : finrank ℝ (CoordinateSpace m) = 3 + 1)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace m) M (Fin (2 + 2)))
    (hb : finrank ℝ (deRhamCohomology.selfDualClasses o) = 1) (hA₀ : IsConnectionForm A₀)
    {γ : closedForms 𝓘(ℝ, CoordinateSpace m) M 2} (hγ : γ.val ∈ SmoothForm.selfDualForms o)
    (hγ₀ : γ ≠ 0) (r : ℝ) {ρ : SmoothForm 𝓘(ℝ, CoordinateSpace m) M ℝ 2}
    (hρ : ρ ∈ SmoothForm.selfDualForms o) :
    (∃ (A : SmoothForm (𝓘(ℝ, CoordinateSpace m).prod (𝓡 1)) (ManifoldTotalSpace Circle
          (spinCDetCircleBundle n (nondegenerate_realCliffordForm n 0).ne_zero (s.twist Q).P))
          (EuclideanSpace ℝ (Fin 1)) 1) (hA : IsConnectionForm A),
        SmoothForm.selfDualPart o hA.circleCurvature =
          SmoothForm.selfDualPart o hA₀.circleCurvature - (r / 4) • γ.val + ρ) ↔
      r / 4 * ⟪γ.val, γ.val⟫_[o] -
        4 * π * areaHom γ
          PD[hE, o](lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ)) -
        ⟪ρ, γ.val⟫_[o] = 0 := by
  obtain ⟨A, hA⟩ := exists_isConnectionForm (IB := 𝓘(ℝ, CoordinateSpace m)) (IG := 𝓡 1)
    (G := Circle)
    (P := spinCDetCircleBundle n (nondegenerate_realCliffordForm n 0).ne_zero (s.twist Q).P)
  rw [← integralTopForm_inner_circleCurvature_twist_sub_eq hE o hA₀ hA hγ r ρ]
  have hη : SmoothForm.selfDualPart o hA₀.circleCurvature - (r / 4) • γ.val + ρ ∈
      SmoothForm.selfDualForms o :=
    add_mem (sub_mem (SmoothForm.selfDualPart_mem_selfDualForms o even_two _)
      (Submodule.smul_mem _ _ hγ)) hρ
  have hξ : (ContinuousMonoidHom.id Circle).groupLieAlgebraWeight (𝓡 1)
      (realToCircleLieAlgebra 1) = 1 := by
    rw [realToCircleLieAlgebra_apply]
    exact (ContinuousMonoidHom.groupLieAlgebraWeight_id_apply _).trans
      imCircleLieAlgebra_mfderiv_circleExp
  have h := SeibergWitten.exists_selfDualPart_curvaturePairing_eq_iff_of_finrank_eq_one
    (GroupLieAlgebra.bracketCLM_apply (𝓡 1) Circle)
    ((ContinuousMonoidHom.id Circle).groupLieAlgebraWeight_adjointContinuousLinearMap (IG := 𝓡 1))
    (ξ := realToCircleLieAlgebra 1)
    (fun g ↦ Lie.adjointContinuousLinearMap_apply_of_isMulCommutative g _) hξ o hA hb γ.property hγ
    (fun h ↦ hγ₀ (Subtype.ext h)) hη
  simp only [← IsConnectionForm.circleCurvature_def] at h
  rw [h, ← neg_eq_zero, ← neg_sub, ← neg_one_smul ℝ (_ - _),
    SmoothForm.integralTopForm_inner_smul_left, neg_one_mul, neg_neg]

end Reducible

end SpinCStructure

end TauCeti
