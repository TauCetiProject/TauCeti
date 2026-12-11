/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Comp
public import TauCeti.Analysis.Pseudodifferential.Symbol.Map

/-!
# Multiplying classical symbols by smooth functions of the position

The product `ψ(x) a(x, ξ)` of a classical symbol `a` of order `m` with a smooth scalar function `ψ`
of the position is a classical symbol of order `m` (`TauCeti.ClassicalSymbol.smulLeft`), the
symbol of `ψ Op(a)`, for instance the left factor of a compression `φ Op(a) ψ` by cutoffs. Its full
symbol is `TauCeti.Symbol.smulLeft` (`TauCeti.ClassicalSymbol.toSymbol_smulLeft`), whose
coefficient and quantization are `TauCeti.Symbol.coefficient_smulLeft` and
`TauCeti.Symbol.quantizeSchwartzValue_smulLeft`, its homogeneous terms are `ψ(x) aⱼ(x, ξ)`
(`TauCeti.ClassicalSymbol.coefficient_term_smulLeft`), and its principal symbol is
`ψ(x) σ(a)(x, ξ)` (`TauCeti.ClassicalSymbol.coefficient_principal_smulLeft`), whose frequency
derivatives are `ψ(x)` times those of `σ(a)`
(`TauCeti.ClassicalSymbol.coefficient_frequencyDeriv_principal_smulLeft`) and whose spatial
derivatives are those of `σ(a)` near a point where `ψ = 1`
(`TauCeti.ClassicalSymbol.coefficient_spatialDeriv_principal_smulLeft_of_eventually_eq_one`).
For compactly supported `ψ` it has compact spatial support
(`TauCeti.ClassicalSymbol.hasCompactSpatialSupport_smulLeft`).
-/

public section

noncomputable section

open scoped ContDiff

namespace TauCeti.ClassicalSymbol

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The product `ψ(x) a(x, ξ)` of a classical symbol `a` with a smooth scalar function `ψ` of the
position, a classical symbol of the same order as `a`: the composition with the classical symbol of
multiplication by `ψ`. -/
def smulLeft {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (a : ClassicalSymbol n V W m) :
    ClassicalSymbol n V W m :=
  inclusion 0 (by simp)
    ((ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ W) (hψ.smul contDiff_const)).comp a)

variable {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (a : ClassicalSymbol n V W m)

@[simp]
theorem toSymbol_smulLeft : (smulLeft hψ a).toSymbol = Symbol.smulLeft hψ a.toSymbol := by
  ext1
  funext p
  simp [smulLeft, Symbol.coefficient_inclusion, ContinuousLinearMap.smul_comp]

/-- The homogeneous terms of `ψ(x) a(x, ξ)` are `ψ(x) aⱼ(x, ξ)`. -/
@[simp]
theorem coefficient_term_smulLeft (j : ℕ) (x ξ : CoordinateSpace n) :
    ((smulLeft hψ a).term j).coefficient (x, ξ) = ψ x • (a.term j).coefficient (x, ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [HomogeneousSymbol.zero_covector]
  have hψξ := coefficient_principal_ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ W)
    (hψ.smul contDiff_const) (x := x) hξ
  rw [coefficient_principal] at hψξ
  ext v
  simp [smulLeft, coefficient_compTerms, Finset.sum_range_succ', hψξ]

/-- The principal symbol of `ψ(x) a(x, ξ)` is `ψ(x) σ(a)(x, ξ)`. -/
theorem coefficient_principal_smulLeft (x ξ : CoordinateSpace n) :
    (smulLeft hψ a).principal.coefficient (x, ξ) = ψ x • a.principal.coefficient (x, ξ) := by
  simp

/-- The frequency derivatives of the principal symbol of `ψ(x) a(x, ξ)` are `ψ(x)` times those of
`σ(a)`. -/
@[simp]
theorem coefficient_frequencyDeriv_principal_smulLeft (w x ξ : CoordinateSpace n) :
    ((smulLeft hψ a).principal.frequencyDeriv w).coefficient (x, ξ) =
      ψ x • (a.principal.frequencyDeriv w).coefficient (x, ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  rw [HomogeneousSymbol.coefficient_frequencyDeriv _ _ hξ,
    HomogeneousSymbol.coefficient_frequencyDeriv _ _ hξ]
  have hd : DifferentiableAt ℝ (fun η ↦ a.principal.coefficient (x, η)) ξ :=
    (a.principal.differentiableAt_coefficient (p := (x, ξ)) hξ).comp ξ
      (hasFDerivAt_prodMk_right x ξ).differentiableAt
  simp only [coefficient_principal_smulLeft]
  exact congrArg (fun L ↦ L w) (fderiv_const_smul hd (ψ x))

/-- Near a position where `ψ` is `1`, multiplying by `ψ` does not change the spatial derivatives of
the principal symbol. -/
theorem coefficient_spatialDeriv_principal_smulLeft_of_eventually_eq_one {x : CoordinateSpace n}
    (hψx : ∀ᶠ x' in nhds x, ψ x' = 1) (v ξ : CoordinateSpace n) :
    ((smulLeft hψ a).principal.spatialDeriv v).coefficient (x, ξ) =
      (a.principal.spatialDeriv v).coefficient (x, ξ) := by
  have h : (fun x' ↦ (smulLeft hψ a).principal.coefficient (x', ξ)) =ᶠ[nhds x]
      fun x' ↦ a.principal.coefficient (x', ξ) := by
    filter_upwards [hψx] with x' hx'
    simp [hx']
  rw [HomogeneousSymbol.coefficient_spatialDeriv, HomogeneousSymbol.coefficient_spatialDeriv,
    h.fderiv_eq]

/-- Multiplying a classical symbol by a compactly supported smooth function of the position gives a
symbol with compact spatial support, so it can be the right factor of a composition symbol. -/
theorem hasCompactSpatialSupport_smulLeft (hψc : HasCompactSupport ψ) :
    (smulLeft hψ a).toSymbol.HasCompactSpatialSupport := by
  rw [toSymbol_smulLeft]
  exact Symbol.hasCompactSpatialSupport_smulLeft hψ hψc a.toSymbol

end TauCeti.ClassicalSymbol
