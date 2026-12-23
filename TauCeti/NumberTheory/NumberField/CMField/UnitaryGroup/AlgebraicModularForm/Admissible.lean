/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FiniteDimensional
public import TauCeti.RepresentationTheory.Smooth.Admissible

import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient

/-!
# Admissibility of definite algebraic modular forms

The invariants at an open subgroup embed in the forms of the integral level obtained by
intersecting the subgroup with the integral adelic group. Finiteness of the double coset set
at that level gives finite-dimensional invariants for finite-dimensional coefficients.

Adapted from the finite-level argument in `src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean`
of the community Riemann Hypothesis repository at `bc0e48a9c6`
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open NumberField Representation TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.FramedHermitianSpace

variable {E ι k V : Type*} [Field E] [NumberField E] [IsCMField E]
    [Fintype ι] [DecidableEq ι] [Field k] [AddCommGroup V] [Module k V]
    (X : FramedHermitianSpace E (1 : ι → ℤˣ))
    (R : Representation k (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ)) V)

local notation "Gf" => finiteAdelicUnitaryGroup E ι
local notation "ρ" => Subrepresentation.toRepresentation
  (FramedHermitianSpace.algebraicModularForms X R)

/-- The right-translation representation on definite algebraic modular forms is smooth. -/
theorem isSmooth_algebraicModularForms : IsSmooth ρ := by
  rw [← le_smoothVectors_iff, FramedHermitianSpace.algebraicModularForms_def]

variable [FiniteDimensional k V]

/-- At a compact open subgroup, the invariant forms inject into the forms of an integral
open level, which have finite dimension by finiteness of the double coset space. -/
theorem isAdmissible_algebraicModularForms :
    IsAdmissible (A := k) (G := Gf) (V := (X.algebraicModularForms R).toSubmodule) ρ := by
  let : IsSmooth ρ := X.isSmooth_algebraicModularForms R
  refine ⟨fun U _ ↦ ?_⟩
  let K : Subgroup Gf := U.toSubgroup ⊓ integralAdelicUnitaryGroup E ι
  have hK : IsUnitaryLevel K :=
    ⟨inf_le_right, U.isOpen.inter (isOpen_integralAdelicUnitaryGroup E ι)⟩
  let := (hK.hasFiniteType_finiteRationalPoints X).finite_doubleCoset
  let S := invariants (k := k) (V := X.algebraicModularForms R |>.toSubmodule)
    ((ρ).comp U.toSubgroup.subtype)
  let L := X.algebraicModularFormsOfLevel R K 1
  let f : S →ₗ[k] _ := (X.algebraicModularForms R).toSubmodule.subtype.comp S.subtype
  have hf (y : S) : f y ∈ L := by
    refine (X.mem_algebraicModularFormsOfLevel_iff R).2 ⟨y.val.property, fun k g ↦ ?_⟩
    let u : U := ⟨k, k.property.1⟩
    have hy := (mem_invariants _ _).1 y.property u
    have he := congrArg (fun z : (X.algebraicModularForms R).toSubmodule ↦ z.val.val g) hy
    simpa only [f, u, LinearMap.comp_apply, Submodule.subtype_apply, MonoidHom.comp_apply,
      Subgroup.coe_subtype,
      Subrepresentation.coe_toRepresentation_apply, coe_coind_apply, one_apply,
      one_smul] using he
  have : IsNoetherian k L := isNoetherian_of_fg_of_noetherian L (Module.Finite.iff_fg.1
    (X.finiteDimensional_algebraicModularFormsOfLevel R K 1))
  have hf_inj : Function.Injective f :=
    (X.algebraicModularForms R).toSubmodule.injective_subtype.comp S.injective_subtype
  exact Module.Finite.of_injective (f.codRestrict L hf) fun _ _ h ↦
    hf_inj (congrArg (fun z : L ↦ z.val) h)

end TauCeti.FramedHermitianSpace
