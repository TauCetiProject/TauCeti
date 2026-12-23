/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Geometry.Manifold.Algebra.Quotient
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Analysis.Complex.RiemannSurface.ComplexTorus
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Injective holomorphic maps of complex tori are dilations followed by translations

Let `Λ` and `Λ'` be discrete subgroups of `ℂ`, with `Λ'` a full lattice. Every injective
holomorphic map `ℂ / L → ℂ / L'` of orbit spaces of lattices is induced by an affine map of `ℂ`
whose linear part carries one lattice onto the other
(`ContMDiff.exists_units_smul_eq_of_injective`). This file restates it for the coset spaces
`ℂ ⧸ Λ` of additive subgroups: an injective holomorphic map `φ : ℂ ⧸ Λ' → ℂ ⧸ Λ` is
`φ x = b + a x`, the dilation `TauCeti.torusDilation` by some `a ≠ 0` with `a Λ' = Λ`, followed by
the translation by some `b ∈ ℂ ⧸ Λ`. So the translations and the dilations are all the changes of
uniformization of a torus.

## Main results

* `TauCeti.exists_eq_add_torusDilation_of_injective`: an injective holomorphic map of tori is a
  dilation followed by a translation.
* `TauCeti.mfderiv_add_torusDilation_apply`: the differential of `x ↦ b + a x` is multiplication
  by `a`.
-/

public section

open scoped Manifold ContDiff Pointwise

namespace TauCeti

variable {Λ Λ' : AddSubgroup ℂ}

/-- The coset space `ℂ ⧸ Λ` as the orbit space of the translations by `Λ`. The quotient by the
subgroup `Λ` and by the submodule `Λ.toIntSubmodule` are the same type. -/
private def toOrbit (Λ : AddSubgroup ℂ) :
    ℂ ⧸ Λ ≃ AddAction.orbitRel.Quotient Λ.toIntSubmodule ℂ :=
  Λ.toIntSubmodule.orbitRelQuotientAddEquiv.symm.toEquiv

private theorem toOrbit_mk (z : ℂ) :
    toOrbit Λ z = Quotient.mk (AddAction.orbitRel Λ.toIntSubmodule ℂ) z :=
  Λ.toIntSubmodule.orbitRelQuotientAddEquiv_symm_mk z

/-- **Injective holomorphic maps of complex tori `ℂ ⧸ Λ`.** An injective holomorphic map
`φ : ℂ ⧸ Λ' → ℂ ⧸ Λ`, with `Λ'` a full lattice, is a dilation followed by a translation:
`φ x = b + a x` for some `a ≠ 0` with `a Λ' = Λ` and some `b ∈ ℂ ⧸ Λ`. -/
theorem exists_eq_add_torusDilation_of_injective [DiscreteTopology Λ] [DiscreteTopology Λ']
    [IsZLattice ℝ Λ'.toIntSubmodule]
    {φ : ℂ ⧸ Λ' → ℂ ⧸ Λ} (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hinj : Function.Injective φ) :
    ∃ (a : ℂ) (ha : a ≠ 0) (h : ∀ z, a * z ∈ Λ ↔ z ∈ Λ') (b : ℂ ⧸ Λ),
      ∀ x, φ x = b + torusDilation Λ Λ' ha h x := by
  have : DiscreteTopology Λ.toIntSubmodule := ‹DiscreteTopology Λ›
  have : DiscreteTopology Λ'.toIntSubmodule := ‹DiscreteTopology Λ'›
  -- Read `φ` as a map `F` of orbit spaces, where the affine lift theorem is stated.
  set F := toOrbit Λ ∘ φ ∘ (toOrbit Λ').symm
  have hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 F := by
    have h₁ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1
        (Quotient.mk (AddAction.orbitRel Λ.toIntSubmodule ℂ)) := isLocalDiffeomorph_addQuotientMk
    have h₂ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1
        (Quotient.mk (AddAction.orbitRel Λ'.toIntSubmodule ℂ)) := isLocalDiffeomorph_addQuotientMk
    have h₃ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (toOrbit Λ) :=
      ((Λ.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ)) (n := 1)).contMDiff_comp_iff
        QuotientAddGroup.mk_surjective le_rfl).1 (h₁.contMDiff.congr toOrbit_mk)
    refine (h₂.contMDiff_comp_iff Quotient.mk_surjective le_rfl).1
      (((h₃.comp hφ.contMDiff).comp
        (Λ'.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ)) (n := 1)).contMDiff).congr fun z ↦ ?_)
    simp only [F, Function.comp_apply, ← toOrbit_mk, Equiv.symm_apply_apply]
  obtain ⟨u, hu, b, hub⟩ := hF.exists_units_smul_eq_of_injective one_ne_zero
    ((toOrbit Λ).injective.comp (hinj.comp (toOrbit Λ').symm.injective))
  refine ⟨u, u.ne_zero, fun z ↦ ?_, b, fun x ↦ ?_⟩
  · change u • z ∈ Λ.toIntSubmodule ↔ z ∈ Λ'.toIntSubmodule
    rw [← hu]
    exact Submodule.smul_mem_pointwise_smul_iff₀ u.ne_zero Λ'.toIntSubmodule z
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    apply (toOrbit Λ).injective
    have := hub z
    simp only [F, Function.comp_apply, ← toOrbit_mk, Equiv.symm_apply_apply] at this
    rw [this, torusDilation_mk, ← QuotientAddGroup.mk_add, add_comm]

/-- The differential of the affine map `x ↦ b + a x` of tori `ℂ ⧸ Λ' → ℂ ⧸ Λ` is multiplication by
`a`, the tangent spaces of both tori being read as `ℂ`. -/
theorem mfderiv_add_torusDilation_apply [DiscreteTopology Λ] [DiscreteTopology Λ'] {a : ℂ}
    (ha : a ≠ 0) (h : ∀ z, a * z ∈ Λ ↔ z ∈ Λ') (b : ℂ ⧸ Λ) (x : ℂ ⧸ Λ')
    (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y ↦ b + torusDilation Λ Λ' ha h y) x v = a * v := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  have h₁ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ ↦ b + a * w) z
      (ContinuousLinearMap.mul ℝ ℂ a) :=
    ((ContinuousLinearMap.mul ℝ ℂ a).hasFDerivAt.const_add b).hasMFDerivAt
  have h₂ := (Λ.hasMFDerivAt_quotientMk (𝕜 := ℝ) (b + a * z)).comp z h₁
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun y ↦ (b : ℂ ⧸ Λ) + torusDilation Λ Λ' ha h y) (z : ℂ ⧸ Λ') :=
    ((contMDiff_const.add (torusDilation Λ Λ' ha h).contMDiff).mdifferentiable (by simp)) _
  have h₃ := hd.hasMFDerivAt.comp z (Λ'.hasMFDerivAt_quotientMk (𝕜 := ℝ) z)
  have hc : (fun y ↦ (b : ℂ ⧸ Λ) + torusDilation Λ Λ' ha h y) ∘ QuotientAddGroup.mk =
      (QuotientAddGroup.mk : ℂ → ℂ ⧸ Λ) ∘ fun w : ℂ ↦ b + a * w :=
    funext fun w ↦ by simp
  rw [hc] at h₃
  exact congr($(hasMFDerivAt_unique h₃ h₂) v)

end TauCeti
