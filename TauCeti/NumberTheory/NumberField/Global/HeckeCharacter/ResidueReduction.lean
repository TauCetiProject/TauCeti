/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Tame
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.ResidueReduction
import TauCeti.Algebra.Group.Hom.Lift

/-!
# Tame characters and residue reduction

A `NormOneTameCharacter K L Q` restricts on the integral norm-one ideles to the product of its
residue characters composed with `normOneResidueReduction K L Q`. When that reduction is
surjective, the residue characters are determined by the global character, and a continuous
character trivial on principal norm-one ideles carries a tame presentation at `Q` exactly when its
integral restriction kills the kernel of the reduction. For a CM field over its maximal real
subfield, `normOneResidueReduction_surjective` supplies surjectivity at every set of places
disjoint from its complex conjugate.

## Main results

* `TauCeti.GlobalNumberFields.NormOneTameCharacter.toContinuousMonoidHom_injective_of_surjective`
  and its CM form `NormOneTameCharacter.toContinuousMonoidHom_injective`.
* `TauCeti.GlobalNumberFields.NormOneTameCharacter.exists_toContinuousMonoidHom_eq_iff`: which
  continuous characters admit a tame presentation at `Q`.

## Provenance

Adapted from `New.AutChar.exists_mem_tameChars` in
[grh-lean’s Hecke character basics at `72fead1`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/Basic.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC), following the earlier Tau Ceti port
TauCetiProject/TauCeti#49684 by sqrt-of-2.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped Pointwise

namespace TauCeti.GlobalNumberFields.NormOneTameCharacter

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {Q : Finset (HeightOneSpectrum (𝓞 L))}

/-- On the integral norm-one ideles, a tame character is the product of its residue characters
composed with the residue reduction. -/
theorem toContinuousMonoidHom_apply_normOneIntegralIdeles (ξ : NormOneTameCharacter K L Q)
    (x : normOneIntegralIdeles K L) :
    ξ.toContinuousMonoidHom x = ∏ w, ξ.residueCharacter w (normOneResidueReduction K L Q x w) := by
  simpa only [normOneResidueReduction_apply] using
    ξ.apply_integral x.val (mem_normOneIntegralIdeles.mp x.property)

/-- If the residue reduction at `Q` is surjective, a tame character at `Q` is determined by its
global character. -/
theorem toContinuousMonoidHom_injective_of_surjective
    (hQ : Function.Surjective (normOneResidueReduction K L Q)) :
    Function.Injective (toContinuousMonoidHom (K := K) (L := L) (Q := Q)) := fun ξ η h ↦
  NormOneTameCharacter.ext h <| MonoidHom.pi_eq_of_forall_prod_eq _ hQ fun x ↦ by
    rw [← toContinuousMonoidHom_apply_normOneIntegralIdeles,
      ← toContinuousMonoidHom_apply_normOneIntegralIdeles, h]

/-- If the residue reduction at `Q` is surjective, a continuous character trivial on principal
norm-one ideles has a tame presentation at `Q` exactly when its restriction to the integral
norm-one ideles kills the kernel of the reduction. -/
theorem exists_toContinuousMonoidHom_eq_iff
    (hQ : Function.Surjective (normOneResidueReduction K L Q))
    (χ : normOneIdeles K L →ₜ* Circle)
    (hχ : ∀ x : normOneIdeles K L, x.val ∈ IdeleGroup.principalSubgroup (𝓞 L) L → χ x = 1) :
    (∃ ξ : NormOneTameCharacter K L Q, ξ.toContinuousMonoidHom = χ) ↔
      (normOneResidueReduction K L Q).ker ≤
        (χ.toMonoidHom.comp (normOneIntegralIdeles K L).subtype).ker := by
  refine ⟨?_, fun hker ↦ ?_⟩
  · rintro ⟨ξ, rfl⟩ x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    -- The restriction to `normOneIntegralIdeles` evaluates `ξ` at the underlying norm-one idele.
    change ξ.toContinuousMonoidHom x.val = 1
    rw [toContinuousMonoidHom_apply_normOneIntegralIdeles, hx]
    simp
  · obtain ⟨ψ, hψ, -⟩ := (MonoidHom.existsUnique_forall_eq_prod_iff_ker_le _ _ hQ).mpr hker
    refine ⟨⟨χ, hχ, ψ, fun x hx ↦ ?_⟩, rfl⟩
    have h := hψ ⟨x, mem_normOneIntegralIdeles.mpr hx⟩
    simp only [normOneResidueReduction_apply] at h
    exact h

/-- For a CM field over its maximal real subfield and a set of places disjoint from its complex
conjugate, a tame character is determined by its global character. -/
theorem toContinuousMonoidHom_injective [IsCMField L]
    (hQ : Disjoint (Q : Set (HeightOneSpectrum (𝓞 L)))
      (complexConj L • (Q : Set (HeightOneSpectrum (𝓞 L))))) :
    Function.Injective
      (toContinuousMonoidHom (K := maximalRealSubfield L) (L := L) (Q := Q)) :=
  toContinuousMonoidHom_injective_of_surjective (normOneResidueReduction_surjective hQ)

end TauCeti.GlobalNumberFields.NormOneTameCharacter
