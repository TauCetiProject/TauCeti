/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothQuadraticTwoForm
import TauCeti.Algebra.Lie.ExteriorPower

/-!
# Half-spinors on which Clifford multiplication is complex linear

Let `s` be a `Spinᶜ` structure on a bundle of rank four and `J` an orthogonal almost complex
structure of the fibre `E x`, with Kähler two-vector `ω`. This file studies the positive
half-spinors `ψ` at `x` such that `v ↦ c(v) ψ` is complex linear, `c(J v) ψ = i c(v) ψ`. For the
canonical `Spinᶜ` structure of `J` the canonical spinor is one of them
(`TauCeti.OrthonormalFrameBundle.cliffordMul_apply_apply_canonicalSpinor`).

For such a `ψ` the Clifford map `C` of two-vectors satisfies
`C(D_J α) ψ = 2 i (C(α) ψ - ⟨ω, α⟩ ψ)`, where `D_J` is the derivation action of `J` on `⋀² (E x)`
(`TauCeti.SpinCStructure.cliffordRestriction_lieMap_apply`). In particular `C(ω) ψ = 2 ψ`. By
duality, the polarization `q'(ψ, ·)` of the quadratic two-form satisfies

`q'(ψ, i φ) = D_J q'(ψ, φ) / 2 - (Re⟪i ψ, φ⟫ / 2) ω`, `⟨q'(ψ, φ), ω⟩ = Re⟪φ, ψ⟫`

(`TauCeti.SpinCStructure.twoFormEquiv_symm_quadraticTwoFormPolarBundle_I_smul_right`,
`TauCeti.SpinCStructure.inner_twoFormEquiv_symm_quadraticTwoFormPolarBundle_kahlerForm`). These are
the identities behind the complex linearity of the terms of order zero in the linearized
Seiberg–Witten equations at Taubes's canonical solution.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra exteriorPower
open scoped InnerProductSpace

namespace TauCeti.SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  (s : SpinCStructure F E 4) {x : X}

/-- Clifford multiplication `c(v) : W⁺ → W⁻` at `x`. -/
local notation "c⁺" => SpinCStructure.cliffordMul (ε := (1 : ℂ)) s o hQ b ρ hρ
  (Eq.refl (-(1 : ℂ))) x

/-- Clifford multiplication `c(v) : W⁻ → W⁺` at `x`. -/
local notation "c⁻" => SpinCStructure.cliffordMul (ε := (-1 : ℂ)) s o hQ b ρ hρ
  (Eq.symm (neg_neg (1 : ℂ))) x

/-- The Clifford map of two-vectors at `x`. -/
local notation "C[" α "]" => SpinCStructure.cliffordRestriction o hQ b ρ hρ s x α

/-- The polarization `q'(ψ, φ)` at `x`, as a two-vector. -/
local notation "q'[" ψ ", " φ "]" => LinearEquiv.symm (SpinCStructure.twoFormEquiv hQ b s x)
  (SpinCStructure.quadraticTwoFormPolarBundle o hQ b ρ hρ s x ψ φ)

/-- The scalar algebra of `cliffordRestriction_lieMap_apply` on a real multiple. -/
private theorem smul_two_I_smul_sub {M : Type*} [AddCommGroup M] [Module ℂ M] (r k : ℝ)
    (A ψ : M) : r • (2 * Complex.I) • (A - (k : ℂ) • ψ) =
      (2 * Complex.I) • (r • A - ((r : ℂ) * (k : ℂ)) • ψ) := by
  rw [← Complex.coe_smul, ← Complex.coe_smul]
  module

/-- The scalar algebra of `cliffordRestriction_kahlerForm_apply_of_forall_cliffordMul_apply`. -/
private theorem eq_two_smul_of_zero_eq {M : Type*} [AddCommGroup M] [Module ℂ M] {A ψ : M}
    (h : 0 = (2 * Complex.I) • (A - (((4 : ℕ) / 2 : ℝ) : ℂ) • ψ)) : A = (2 : ℂ) • ψ := by
  rw [sub_eq_zero.1 ((smul_eq_zero.1 h.symm).resolve_left (by simp))]
  norm_num

/-- The scalar algebra of `cliffordRestriction_lieMap_apply` on a wedge. -/
private theorem I_smul_add_I_smul_eq {M : Type*} [AddCommGroup M] [Module ℂ M] {k g : ℝ}
    {A P R ψ : M} (hP : P + Complex.I • R = ((-2 * k : ℝ) : ℂ) • ψ)
    (hR : A + R = ((-2 * g : ℝ) : ℂ) • ψ) :
    Complex.I • (P + (k : ℂ) • ψ) + Complex.I • (Complex.I • A + ((-k : ℝ) : ℂ) • ψ) =
      (2 * Complex.I) • (Complex.I • (A + (g : ℂ) • ψ) - (k : ℂ) • ψ) := by
  obtain rfl := eq_sub_of_add_eq' hR
  obtain rfl := eq_sub_of_add_eq hP
  push_cast
  match_scalars <;> ring

/-- **The Clifford map and the action of `J`.** If `c(J v) ψ = i c(v) ψ` for every `v`, then
`C(D_J α) ψ = 2 i (C(α) ψ - ⟨ω, α⟩ ψ)` for every two-vector `α`, where `D_J` is the derivation
action of `J` on two-vectors and `ω` its Kähler two-vector. -/
theorem cliffordRestriction_lieMap_apply [FiniteDimensional ℝ (E x)]
    {J : AlmostComplexStructure (E x)} (hJ : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ)
    {ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x} (hψ : ∀ v, c⁺ (J v) ψ = Complex.I • c⁺ v ψ)
    (α : ⋀[ℝ]^2 (E x)) :
    C[lieMap 2 J.toLinearMap α] ψ =
      (2 * Complex.I) • (C[α] ψ - ((⟪J.kahlerForm, α⟫_ℝ : ℝ) : ℂ) • ψ) := by
  induction exteriorPower.mem_span_ιMulti α using Submodule.span_induction with
  | mem α hα =>
    obtain ⟨v, rfl⟩ := hα
    obtain ⟨u, w, hv⟩ : ∃ u w, v = ![u, w] := ⟨v 0, v 1, (FinVec.etaExpand_eq v).symm⟩
    have hskew : ⟪J u, w⟫_ℝ = -⟪u, J w⟫_ℝ := AlmostComplexStructure.inner_apply_left hJ u w
    have hswap := s.cliffordMul_cliffordMul_add_swap (o := o) (hQ := hQ) (b := b) (hρ := hρ)
      (Eq.refl (-(1 : ℂ))) (J u) w ψ
    have hswap' := s.cliffordMul_cliffordMul_add_swap (o := o) (hQ := hQ) (b := b) (hρ := hρ)
      (Eq.refl (-(1 : ℂ))) u w ψ
    rw [hψ, map_smul] at hswap
    rw [hv, lieMap_two_apply_ιMulti, map_add, _root_.add_apply, cliffordRestriction_ιMulti_apply,
      cliffordRestriction_ιMulti_apply, cliffordRestriction_ιMulti_apply,
      AlmostComplexStructure.inner_kahlerForm_ιMulti hJ, hψ, map_smul,
      show ⟪u, J w⟫_ℝ = -⟪J u, w⟫_ℝ by rw [hskew, neg_neg]]
    exact I_smul_add_I_smul_eq hswap hswap'
  | zero => simp
  | add α β _ _ hα hβ =>
    rw [map_add, map_add, map_add, _root_.add_apply, _root_.add_apply, hα, hβ, inner_add_right,
      Complex.ofReal_add, add_smul, ← smul_add, add_sub_add_comm]
  | smul r α _ hα =>
    rw [map_smul, map_smul, map_smul, _root_.smul_apply, _root_.smul_apply, hα,
      real_inner_smul_right, Complex.ofReal_mul]
    exact smul_two_I_smul_sub r _ _ ψ

/-- If `c(J v) ψ = i c(v) ψ` for every `v`, then `C(ω) ψ = 2 ψ` for the Kähler two-vector `ω`. -/
theorem cliffordRestriction_kahlerForm_apply_of_forall_cliffordMul_apply [FiniteDimensional ℝ (E x)]
    {J : AlmostComplexStructure (E x)} (hJ : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ)
    {ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x} (hψ : ∀ v, c⁺ (J v) ψ = Complex.I • c⁺ v ψ)
    (hE : finrank ℝ (E x) = 4) : C[J.kahlerForm] ψ = (2 : ℂ) • ψ := by
  have h := s.cliffordRestriction_lieMap_apply hJ hψ J.kahlerForm
  rw [AlmostComplexStructure.lieMap_kahlerForm, map_zero, _root_.zero_apply,
    AlmostComplexStructure.inner_kahlerForm_self hJ, hE] at h
  exact eq_two_smul_of_zero_eq h

/-- If `c(J v) ψ = i c(v) ψ` for every `v`, then `⟨q'(ψ, φ), ω⟩ = Re⟪φ, ψ⟫` for the Kähler
two-vector `ω`. -/
theorem inner_twoFormEquiv_symm_quadraticTwoFormPolarBundle_kahlerForm [FiniteDimensional ℝ (E x)]
    {J : AlmostComplexStructure (E x)} (hJ : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ)
    {ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x} (hψ : ∀ v, c⁺ (J v) ψ = Complex.I • c⁺ v ψ)
    (hE : finrank ℝ (E x) = 4) (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    ⟪q'[ψ, φ], J.kahlerForm⟫_ℝ = (⟪φ, ψ⟫_ℂ).re := by
  rw [inner_twoFormEquiv_symm_quadraticTwoFormPolarBundle,
    s.cliffordRestriction_kahlerForm_apply_of_forall_cliffordMul_apply hJ hψ hE, inner_smul_right]
  simp

/-- **The polarization at `i φ`.** If `c(J v) ψ = i c(v) ψ` for every `v`, then
`q'(ψ, i φ) = D_J q'(ψ, φ) / 2 - (Re⟪i ψ, φ⟫ / 2) ω`. -/
theorem twoFormEquiv_symm_quadraticTwoFormPolarBundle_I_smul_right [FiniteDimensional ℝ (E x)]
    {J : AlmostComplexStructure (E x)} (hJ : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ)
    {ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x} (hψ : ∀ v, c⁺ (J v) ψ = Complex.I • c⁺ v ψ)
    (φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    q'[ψ, Complex.I • φ] = (2 : ℝ)⁻¹ • lieMap 2 J.toLinearMap q'[ψ, φ] -
      ((⟪Complex.I • ψ, φ⟫_ℂ).re / 2) • J.kahlerForm := by
  refine ext_inner_right ℝ fun α ↦ ?_
  have hre : (⟪Complex.I • ψ, φ⟫_ℂ).re = -(⟪φ, ψ⟫_ℂ).im := by
    rw [inner_smul_left, ← inner_conj_symm ψ φ]
    simp [-inner_conj_symm]
  rw [inner_twoFormEquiv_symm_quadraticTwoFormPolarBundle, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, inner_lieMap_left (AlmostComplexStructure.inner_apply_left hJ),
    inner_twoFormEquiv_symm_quadraticTwoFormPolarBundle, s.cliffordRestriction_lieMap_apply hJ hψ,
    hre, inner_smul_left, inner_smul_right, inner_sub_right, inner_smul_right]
  simp only [Complex.conj_I, neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, zero_sub, neg_neg, Complex.re_ofNat, mul_zero, Complex.im_ofNat,
    mul_one, sub_self, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
    Complex.mul_im, add_zero, Complex.sub_im, mul_neg]
  ring

end TauCeti.SpinCStructure
