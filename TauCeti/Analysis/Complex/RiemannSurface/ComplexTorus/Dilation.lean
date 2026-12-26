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
holomorphic map of orbit spaces `ℂ / Λ' → ℂ / Λ` is induced by an affine map `z ↦ a z + b` of `ℂ`
with `a Λ' = Λ` (`ContMDiff.exists_units_smul_eq_of_injective`). This file restates it for the
coset spaces `ℂ ⧸ Λ` of additive subgroups: an injective holomorphic map `φ : ℂ ⧸ Λ' → ℂ ⧸ Λ` is
`φ x = b + a x`, the dilation `TauCeti.torusDilation` by some `a ≠ 0` with `a Λ' = Λ`, followed by
the translation by some `b ∈ ℂ ⧸ Λ`. So the translations and the dilations are all the changes of
uniformization of a torus.

## Main results

* `TauCeti.exists_eq_add_torusDilation_of_injective`: an injective holomorphic map of tori is a
  dilation followed by a translation.
-/

public section

open scoped Manifold ContDiff Pointwise

namespace TauCeti

variable {Λ Λ' : AddSubgroup ℂ}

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
  -- Read `φ` as a map `F` of orbit spaces, where the affine lift theorem is stated. The coset
  -- space `ℂ ⧸ Λ` is the quotient module `ℂ ⧸ Λ.toIntSubmodule` up to definitional unfolding of
  -- `Λ.toIntSubmodule.toAddSubgroup = Λ`, so `QuotientAddGroup.mk z : ℂ ⧸ Λ` is
  -- `Submodule.Quotient.mk z` by `rfl`. No rewrite lemma bridges the two types, which differ
  -- syntactically, so the identification is used definitionally: in the `congr` of `h₃`, the
  -- `rfl` closing `hF` and the final `exact`.
  set F : AddAction.orbitRel.Quotient Λ'.toIntSubmodule ℂ →
      AddAction.orbitRel.Quotient Λ.toIntSubmodule ℂ := fun y ↦
    Λ.toIntSubmodule.orbitRelQuotientAddEquiv.symm
      (φ (Λ'.toIntSubmodule.orbitRelQuotientAddEquiv y))
  have hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 F := by
    have h₁ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1
        (Quotient.mk (AddAction.orbitRel Λ.toIntSubmodule ℂ)) := isLocalDiffeomorph_addQuotientMk
    have h₂ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1
        (Quotient.mk (AddAction.orbitRel Λ'.toIntSubmodule ℂ)) := isLocalDiffeomorph_addQuotientMk
    have h₃ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 fun y : ℂ ⧸ Λ ↦
        Λ.toIntSubmodule.orbitRelQuotientAddEquiv.symm y :=
      ((Λ.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ)) (n := 1)).contMDiff_comp_iff
        QuotientAddGroup.mk_surjective le_rfl).1
          (h₁.contMDiff.congr Λ.toIntSubmodule.orbitRelQuotientAddEquiv_symm_mk)
    refine (h₂.contMDiff_comp_iff Quotient.mk_surjective le_rfl).1
      (((h₃.comp hφ.contMDiff).comp
        (Λ'.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ)) (n := 1)).contMDiff).congr fun z ↦ ?_)
    simp only [F, Function.comp_apply, Submodule.orbitRelQuotientAddEquiv_mk]
    -- `Submodule.Quotient.mk z` is the class `QuotientAddGroup.mk z` of `z` in `ℂ ⧸ Λ'`.
    rfl
  obtain ⟨u, hu, b, hub⟩ := hF.exists_units_smul_eq_of_injective one_ne_zero
    (Λ.toIntSubmodule.orbitRelQuotientAddEquiv.symm.injective.comp
      (hinj.comp Λ'.toIntSubmodule.orbitRelQuotientAddEquiv.injective))
  refine ⟨u, u.ne_zero, fun z ↦ ?_, b, fun x ↦ ?_⟩
  · -- Read both memberships in the `ℤ`-submodules `Λ.toIntSubmodule` and `Λ'.toIntSubmodule`.
    rw [← SetLike.mem_coe, ← AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe, ← smul_eq_mul,
      ← Units.smul_def, ← hu, ← SetLike.mem_coe (x := z), ← AddSubgroup.coe_toIntSubmodule,
      SetLike.mem_coe]
    exact Submodule.smul_mem_pointwise_smul_iff₀ u.ne_zero Λ'.toIntSubmodule z
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    apply Λ.toIntSubmodule.orbitRelQuotientAddEquiv.symm.injective
    have := hub z
    simp only [F, Submodule.orbitRelQuotientAddEquiv_mk] at this
    refine this.trans ?_
    rw [torusDilation_mk, ← QuotientAddGroup.mk_add, add_comm]
    -- The class of `b + u z` in `ℂ ⧸ Λ` is `Submodule.Quotient.mk (b + u z)`, by `rfl`.
    exact (Λ.toIntSubmodule.orbitRelQuotientAddEquiv_symm_mk _).symm

end TauCeti
