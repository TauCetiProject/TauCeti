/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.NumberTheory.HeckeRing.GLn.Adjoint.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.Padic
public import TauCeti.RepresentationTheory.HeckeAlgebra.Convolution
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder

/-!
# Adjoints of convolution operators over `ℚ_[p]`

Let `π` be a smooth representation of `GL n ℚ_[p]` over `ℂ`, let `B` be a
`π`-invariant sesquilinear form on its space, conjugate-linear in the first variable,
and let `f` be a Hecke function for the compact open subgroup
`K = GL n ℤ_[p] = integralGL ℤ_[p] ℚ_[p] n`. Viewing `f` as a compactly supported
locally constant test function via
`Subgroup.HeckeFunctionAlgebra.toCompactlySupported`, its integrated (convolution)
action for a Haar measure `μ` with `μ(K) = 1` agrees on `K`-fixed vectors with the
Hecke operator of `f`. Combined with the adjoint formula for Hecke operators, this
gives the adjoint formula for convolution operators: for `K`-fixed vectors `v, v'`,

`B (π(f) v) v' = B v (π(f*) v')`,

where `f* g = conj (f g⁻¹)` is the adjoint function (`HeckeRing.GLn.heckeStar`) and
`π(f)` is the integrated action of the test function of `f`. The same formula is
also stated for the Haar measure normalised to give `K` volume `1`.

The subgroup `K` is packaged as an open subgroup (`HeckeRing.GLn.padicOpenSubgroup`).
The open subgroup `padicOpenSubgroup`, the compactness of this open subgroup
(`HeckeRing.GLn.isCompact_padicOpenSubgroup`) and its packaging as a compact open
subgroup (`HeckeRing.GLn.padicCompactOpenSubgroup`) live in
`TauCeti/NumberTheory/Padics/GeneralLinearGroup/Integral.lean`, earlier in the
dependency graph; its membership lemma (`HeckeRing.GLn.mem_padicOpenSubgroup`) lives in
`TauCeti/NumberTheory/HeckeRing/GLn/Padic.lean`. This file keeps the Hecke-function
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

open Matrix Matrix.GeneralLinearGroup HeckeRing.GLn

universe u

/-- A Hecke function for `integralGL ℤ_[p] ℚ_[p] n`, as an element of the Hecke
function algebra at the level of the open subgroup `padicOpenSubgroup p`. -/
abbrev HeckeRing.GLn.padicHeckeFunction {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] {f : GL n ℚ_[p] → ℂ}
    (hf : (integralGL ℤ_[p] ℚ_[p] n).IsHeckeFunction f) :
    ((padicOpenSubgroup (n := n) p : Subgroup (GL n ℚ_[p]))).HeckeFunctionAlgebra ℂ :=
  ⟨f, by rw [coe_padicOpenSubgroup]; exact hf⟩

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
    (hμ : μ ((padicOpenSubgroup (n := n) p).toCompactOpens
      (isCompact_padicOpenSubgroup p)) = 1)
    {π : Representation ℂ (GL n ℚ_[p]) W} [π.IsSmooth]
    (B : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ) {v v' : W}
    (hv : ∀ k ∈ integralGL ℤ_[p] ℚ_[p] n, π k v = v)
    (hv' : ∀ k ∈ integralGL ℤ_[p] ℚ_[p] n, π k v' = v')
    (hB : ∀ (g : GL n ℚ_[p]) (x y : W), B (π g x) (π g y) = B x y) :
    B (μ.integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported (padicOpenSubgroup (n := n) p)
          (isCompact_padicOpenSubgroup p) (padicHeckeFunction p hf)) v) v' =
      B v (μ.integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported (padicOpenSubgroup (n := n) p)
          (isCompact_padicOpenSubgroup p)
          (padicHeckeFunction p ((by
              rw [integralGL_normValuationSubring_eq]; exact hf :
              (integralGL (NormedField.valuation (K := ℚ_[p])).valuationSubring ℚ_[p]
                n).IsHeckeFunction f).heckeStar_integralGL
            (NormedField.valuation (K := ℚ_[p])).valuationSubring))) v') := by
  have hfU : ((padicOpenSubgroup (n := n) p : Subgroup (GL n ℚ_[p]))).IsHeckeFunction f :=
    (padicHeckeFunction p hf).isHeckeFunction
  have hτg : ∀ g : GL n ℚ_[p],
      ∃ a ∈ (padicOpenSubgroup (n := n) p : Subgroup (GL n ℚ_[p])),
        ∃ b ∈ (padicOpenSubgroup (n := n) p : Subgroup (GL n ℚ_[p])),
        GeneralLinearGroup.inverseTranspose g⁻¹ = a * g * b := by
    intro g
    obtain ⟨a, ha, b, hb, h⟩ :=
      (NormedField.valuation (K := ℚ_[p])).valuationSubring
        |>.exists_inverseTranspose_inv_mem_doubleCoset g
    refine ⟨a, ?_, b, ?_, h⟩
    · simpa [integralGL_normValuationSubring_eq] using ha
    · simpa [integralGL_normValuationSubring_eq] using hb
  have hvU : ∀ u ∈ padicOpenSubgroup (n := n) p, π u v = v :=
    fun u hu ↦ hv u (by simpa using hu)
  have hvU' : ∀ u ∈ padicOpenSubgroup (n := n) p, π u v' = v' :=
    fun u hu ↦ hv' u (by simpa using hu)
  have hstar : padicHeckeFunction p ((by
          rw [integralGL_normValuationSubring_eq]; exact hf :
          (integralGL (NormedField.valuation (K := ℚ_[p])).valuationSubring ℚ_[p]
            n).IsHeckeFunction f).heckeStar_integralGL
        (NormedField.valuation (K := ℚ_[p])).valuationSubring) =
      (⟨fun g ↦ (starRingEnd ℂ) (f g⁻¹), hfU.dual (starRingEnd ℂ)
        GeneralLinearGroup.inverseTranspose hτg⟩ :
        ((padicOpenSubgroup (n := n) p : Subgroup (GL n ℚ_[p]))).HeckeFunctionAlgebra
          ℂ) := by
    ext g
    simp only [Subgroup.HeckeFunctionAlgebra.coe_mk,
      HeckeRing.GLn.heckeStar_apply, starRingEnd_apply]
  rw [hstar]
  exact hfU.integratedAction_adjoint_of_doubleCoset
    (padicOpenSubgroup (n := n) p) (isCompact_padicOpenSubgroup p) μ hμ
    GeneralLinearGroup.inverseTranspose hτg B hvU hvU' hB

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
    B ((TauCeti.HaarMeasureWithValues.normalized ℂ (padicOpenSubgroup (n := n) p)
        (isCompact_padicOpenSubgroup p)
        (TauCeti.hasUnitProOrder_of_algebra ℚ)).integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported (padicOpenSubgroup (n := n) p)
          (isCompact_padicOpenSubgroup p) (padicHeckeFunction p hf)) v) v' =
      B v ((TauCeti.HaarMeasureWithValues.normalized ℂ (padicOpenSubgroup (n := n) p)
        (isCompact_padicOpenSubgroup p)
        (TauCeti.hasUnitProOrder_of_algebra ℚ)).integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported (padicOpenSubgroup (n := n) p)
          (isCompact_padicOpenSubgroup p)
          (padicHeckeFunction p ((by
              rw [integralGL_normValuationSubring_eq]; exact hf :
              (integralGL (NormedField.valuation (K := ℚ_[p])).valuationSubring ℚ_[p]
                n).IsHeckeFunction f).heckeStar_integralGL
            (NormedField.valuation (K := ℚ_[p])).valuationSubring))) v') :=
  hf.integratedAction_adjoint_padic p _
    (TauCeti.HaarMeasureWithValues.normalized_apply_self _ _) B hv hv' hB

end
