/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.NumberTheory.HeckeRing.GLn.Adjoint.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.Convolution
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder

/-!
# Adjoints of convolution operators

The headline result is the general adjoint formula
`Subgroup.IsHeckeFunction.integratedAction_adjoint_integralGL`: let `F` be a
topological field, `O` a valuation subring of `F`, `U` a compact open subgroup of
`GL n F` whose underlying subgroup is `integralGL O F n`, `π` a smooth
representation of `GL n F` over `ℂ`, `B` a `π`-invariant sesquilinear form on
its space, conjugate-linear in the first variable, and `f` a Hecke function
for `integralGL O F n`. For a Haar measure `μ` with `μ(U) = 1` and
`integralGL O F n`-fixed vectors `v, v'`, the integrated action of the test
function of the adjoint function `f*` is the adjoint of the integrated action
of the test function of `f`. The `ℚ_[p]` formula
`Subgroup.IsHeckeFunction.integratedAction_adjoint_padic` is its instance at
the norm valuation subring of `ℚ_[p]` and `U = GLPadicInt.openSubgroup p`.

In that instance, let `π` be a smooth representation of `GL n ℚ_[p]` over `ℂ`,
let `B` be a `π`-invariant sesquilinear form on its space, conjugate-linear in
the first variable, and let `f` be a Hecke function for the compact open
subgroup `K = GL n ℤ_[p] = integralGL ℤ_[p] ℚ_[p] n`. Viewing `f` as a compactly supported
locally constant test function via
`Subgroup.HeckeFunctionAlgebra.toCompactlySupported`, its integrated (convolution)
action for a Haar measure `μ` with `μ(K) = 1` agrees on `K`-fixed vectors with the
Hecke operator of `f`. Combined with the adjoint formula for Hecke operators, this
gives the adjoint formula for convolution operators: for `K`-fixed vectors `v, v'`,

`B (π(f) v) v' = B v (π(f*) v')`,

where `f* g = conj (f g⁻¹)` is the adjoint function (`HeckeRing.GLn.heckeStar`) and
`π(f)` is the integrated action of the test function of `f`. The same formula is
also stated for the Haar measure normalised to give `K` volume `1`.

The subgroup `K` is packaged as an open subgroup (`TauCeti.GLPadicInt.openSubgroup`).
The open subgroup `TauCeti.GLPadicInt.openSubgroup`, the compactness of this open
subgroup (`TauCeti.GLPadicInt.isCompact_openSubgroup`) and its packaging as a
compact open subgroup (`TauCeti.GLPadicInt.compactOpenSubgroup`) live in
`TauCeti/NumberTheory/Padics/GeneralLinearGroup/Integral.lean`, earlier in the
dependency graph; its membership lemma (`TauCeti.GLPadicInt.mem_openSubgroup`) lives in
`TauCeti/NumberTheory/HeckeRing/GLn/Padic/Basic.lean`. This file keeps the Hecke-function
packaging and the adjoint formulas built on them.
The adjoint formula for Hecke operators at this level is proved from Gelfand's
double-coset condition for `GL n ℚ_[p]` over `ℤ_[p]`, which is the
double-coset condition over the valuation subring of `ℚ_[p]` for its norm
(`ValuationSubring.exists_inverseTranspose_inv_mem_doubleCoset` at
`(NormedField.valuation (K := ℚ_[p])).valuationSubring`, whose ring of integers
is definitionally `ℤ_[p]`).

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*,
  Grundlehren der mathematischen Wissenschaften 335, Springer, 2006, §4.2.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup HeckeRing.GLn TauCeti

universe u

/-- A Hecke function for `integralGL ℤ_[p] ℚ_[p] n`, as an element of the Hecke
function algebra at the level of the open subgroup `GLPadicInt.openSubgroup p`. -/
abbrev HeckeRing.GLn.padicHeckeFunction {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] {f : GL n ℚ_[p] → ℂ}
    (hf : (integralGL ℤ_[p] ℚ_[p] n).IsHeckeFunction f) :
    ((GLPadicInt.openSubgroup (n := n) p : Subgroup (GL n ℚ_[p]))).HeckeFunctionAlgebra ℂ :=
  ⟨f, by rw [GLPadicInt.toSubgroup_openSubgroup_eq_integralGL]; exact hf⟩

/-- The adjoint `f*` of a Hecke function for `integralGL ℤ_[p] ℚ_[p] n` is again a
Hecke function for `integralGL ℤ_[p] ℚ_[p] n`. -/
theorem Subgroup.IsHeckeFunction.heckeStar_integralGL_padicInt {n : Type u} [Fintype n]
    [DecidableEq n] (p : ℕ) [Fact p.Prime] {f : GL n ℚ_[p] → ℂ}
    (hf : (integralGL ℤ_[p] ℚ_[p] n).IsHeckeFunction f) :
    (integralGL ℤ_[p] ℚ_[p] n).IsHeckeFunction (heckeStar f) := by
  -- Rewrite both `hf` and the goal through
  -- `integralGL_valuationSubring_normedFieldValuation_eq`, so that neither crosses
  -- the identification of `ℤ_[p]` with the ring of integers of the norm valuation
  -- subring of `ℚ_[p]` by definitional equality.
  rw [← integralGL_valuationSubring_normedFieldValuation_eq (n := n) (p := p)] at hf ⊢
  exact hf.heckeStar_integralGL (NormedField.valuation (K := ℚ_[p])).valuationSubring

/-- **Adjointness of convolution operators for `integralGL`.** Let `F` be a
topological field, `O` a valuation subring of `F`, `U` a compact open subgroup of
`GL n F` whose underlying subgroup is `integralGL O F n`, `π` a smooth
representation of `GL n F` over `ℂ`, `B` a `π`-invariant sesquilinear form on
its space, conjugate-linear in the first variable, `f` a Hecke function for
`integralGL O F n`, and `μ` a `ℂ`-valued Haar measure with `μ(U) = 1`. For
`integralGL O F n`-fixed vectors `v, v'`, the integrated action of the test
function of the adjoint function `f* g = conj (f g⁻¹)` is the adjoint of the
integrated action of the test function of `f`:
`B (π(f) v) v' = B v (π(f*) v')`. -/
theorem Subgroup.IsHeckeFunction.integratedAction_adjoint_integralGL
    {n : Type u} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (O : ValuationSubring F) (U : OpenSubgroup (GL n F))
    (hUO : (U : Subgroup (GL n F)) = integralGL O F n)
    (hU : IsCompact (U : Set (GL n F)))
    {W : Type*} [AddCommMonoid W] [Module ℂ W]
    {f : GL n F → ℂ} (hf : (integralGL O F n).IsHeckeFunction f)
    (μ : TauCeti.HaarMeasureWithValues ℂ (GL n F))
    (hμ : μ (U.toCompactOpens hU) = 1)
    {π : Representation ℂ (GL n F) W} [π.IsSmooth]
    (B : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ) {v v' : W}
    (hv : ∀ k ∈ integralGL O F n, π k v = v)
    (hv' : ∀ k ∈ integralGL O F n, π k v' = v')
    (hB : ∀ (g : GL n F) (x y : W), B (π g x) (π g y) = B x y) :
    B (μ.integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported U hU
          ⟨f, by rw [hUO]; exact hf⟩) v) v' =
      B v (μ.integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported U hU
          ⟨HeckeRing.GLn.heckeStar f, by
            rw [hUO]; exact hf.heckeStar_integralGL O⟩) v') := by
  have hvU : ∀ u ∈ U, π u v = v :=
    fun u hu ↦ hv u (by rw [← hUO]; exact hu)
  have hvU' : ∀ u ∈ U, π u v' = v' :=
    fun u hu ↦ hv' u (by rw [← hUO]; exact hu)
  have hfU : ((U : Subgroup (GL n F))).IsHeckeFunction f := by
    rw [hUO]; exact hf
  have hτg : ∀ g : GL n F, ∃ a ∈ (U : Subgroup (GL n F)),
      ∃ b ∈ (U : Subgroup (GL n F)), inverseTranspose g⁻¹ = a * g * b := by
    intro g
    obtain ⟨a, ha, b, hb, h⟩ := O.exists_inverseTranspose_inv_mem_doubleCoset g
    exact ⟨a, by rw [hUO]; exact ha, b, by rw [hUO]; exact hb, h⟩
  simp only [HeckeRing.GLn.heckeStar_eq_dual]
  exact hfU.integratedAction_adjoint_of_doubleCoset U hU μ hμ inverseTranspose hτg B hvU hvU' hB

/-- **Adjointness of convolution operators over `ℚ_[p]`.** Let `π` be a smooth
representation of `GL n ℚ_[p]` over `ℂ`, `B` a `π`-invariant sesquilinear form on
its space, conjugate-linear in the first variable, `f` a Hecke function for
`integralGL ℤ_[p] ℚ_[p] n`, and `μ` a `ℂ`-valued Haar measure with
`μ(GL n ℤ_[p]) = 1`. For `integralGL ℤ_[p] ℚ_[p] n`-fixed vectors `v, v'`, the
integrated action of the test function of the adjoint function
`f* g = conj (f g⁻¹)` is the adjoint of the integrated action of the test function
of `f`:
`B (π(f) v) v' = B v (π(f*) v')`. -/
theorem Subgroup.IsHeckeFunction.integratedAction_adjoint_padic
    {n : Type u} [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    {W : Type*} [AddCommMonoid W] [Module ℂ W]
    {f : GL n ℚ_[p] → ℂ} (hf : (integralGL ℤ_[p] ℚ_[p] n).IsHeckeFunction f)
    (μ : TauCeti.HaarMeasureWithValues ℂ (GL n ℚ_[p]))
    (hμ : μ ((GLPadicInt.openSubgroup (n := n) p).toCompactOpens
      (GLPadicInt.isCompact_openSubgroup p)) = 1)
    {π : Representation ℂ (GL n ℚ_[p]) W} [π.IsSmooth]
    (B : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ) {v v' : W}
    (hv : ∀ k ∈ integralGL ℤ_[p] ℚ_[p] n, π k v = v)
    (hv' : ∀ k ∈ integralGL ℤ_[p] ℚ_[p] n, π k v' = v')
    (hB : ∀ (g : GL n ℚ_[p]) (x y : W), B (π g x) (π g y) = B x y) :
    B (μ.integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported (GLPadicInt.openSubgroup (n := n) p)
          (GLPadicInt.isCompact_openSubgroup p) (padicHeckeFunction p hf)) v) v' =
      B v (μ.integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported (GLPadicInt.openSubgroup (n := n) p)
          (GLPadicInt.isCompact_openSubgroup p)
          (padicHeckeFunction p (hf.heckeStar_integralGL_padicInt p))) v') := by
  rw [← integralGL_valuationSubring_normedFieldValuation_eq (n := n) (p := p)] at hf
  refine hf.integratedAction_adjoint_integralGL
    (NormedField.valuation (K := ℚ_[p])).valuationSubring
    (GLPadicInt.openSubgroup (n := n) p) ?_ (GLPadicInt.isCompact_openSubgroup p) μ hμ B ?_ ?_ hB
  · exact (GLPadicInt.toSubgroup_openSubgroup_eq_integralGL (n := n) p).trans
      (integralGL_valuationSubring_normedFieldValuation_eq (n := n) (p := p)).symm
  · exact fun k hk ↦ hv k (by
      rw [← integralGL_valuationSubring_normedFieldValuation_eq (n := n) (p := p)]; exact hk)
  · exact fun k hk ↦ hv' k (by
      rw [← integralGL_valuationSubring_normedFieldValuation_eq (n := n) (p := p)]; exact hk)

/-- **Adjointness of convolution operators over `ℚ_[p]`, normalised measure.** The
adjoint formula of
`Subgroup.IsHeckeFunction.integratedAction_adjoint_padic` for the
`ℂ`-valued Haar measure normalised to give `GL n ℤ_[p]` volume `1`, so that no
volume hypothesis is needed. -/
theorem Subgroup.IsHeckeFunction.integratedAction_adjoint_padic_normalized
    {n : Type u} [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    {W : Type*} [AddCommMonoid W] [Module ℂ W]
    {f : GL n ℚ_[p] → ℂ} (hf : (integralGL ℤ_[p] ℚ_[p] n).IsHeckeFunction f)
    {π : Representation ℂ (GL n ℚ_[p]) W} [π.IsSmooth]
    (B : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ) {v v' : W}
    (hv : ∀ k ∈ integralGL ℤ_[p] ℚ_[p] n, π k v = v)
    (hv' : ∀ k ∈ integralGL ℤ_[p] ℚ_[p] n, π k v' = v')
    (hB : ∀ (g : GL n ℚ_[p]) (x y : W), B (π g x) (π g y) = B x y) :
    B ((TauCeti.HaarMeasureWithValues.normalized ℂ (GLPadicInt.openSubgroup (n := n) p)
        (GLPadicInt.isCompact_openSubgroup p)
        (TauCeti.hasUnitProOrder_of_algebra ℚ)).integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported (GLPadicInt.openSubgroup (n := n) p)
          (GLPadicInt.isCompact_openSubgroup p) (padicHeckeFunction p hf)) v) v' =
      B v ((TauCeti.HaarMeasureWithValues.normalized ℂ (GLPadicInt.openSubgroup (n := n) p)
        (GLPadicInt.isCompact_openSubgroup p)
        (TauCeti.hasUnitProOrder_of_algebra ℚ)).integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported (GLPadicInt.openSubgroup (n := n) p)
          (GLPadicInt.isCompact_openSubgroup p)
          (padicHeckeFunction p (hf.heckeStar_integralGL_padicInt p))) v') :=
  hf.integratedAction_adjoint_padic p _
    (TauCeti.HaarMeasureWithValues.normalized_apply_self _ _) B hv hv' hB

end
