/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
public import Mathlib.RingTheory.Length
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.LineBundle.Tensor.Product
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward

/-!
# The structure sheaf of a closed subscheme as a sheaf on the ambient scheme

For an ideal sheaf `I` on a scheme `X`, the direct image `ι_* 𝒪_{V(I)}` of the structure sheaf of
the closed subscheme `V(I)` is `Scheme.IdealSheafData.pushforwardSubscheme`. This file describes it
as a coherent sheaf on `X`: it is coherent when `X` is locally Noetherian, its support is the
support `V(I)` of `I`, and when `V(I)` is integral its stalk at the image of the generic point of
`V(I)` has length one over the local ring of `X` there. These are the sheaves `𝒪_Z` of integral
closed subschemes `Z` to which coherent dévissage
(`AlgebraicGeometry.Scheme.Modules.induction_isFinitePresentation`) reduces statements about all
coherent sheaves.

## Main declarations

* `Scheme.IdealSheafData.isFinitePresentation_pushforwardSubscheme`: `ι_* 𝒪_{V(I)}` is coherent on
  a locally Noetherian scheme;
* `Scheme.IdealSheafData.nontrivial_stalk_pushforwardSubscheme_iff`: the stalk of `ι_* 𝒪_{V(I)}`
  at `x` is nonzero exactly when `x ∈ V(I)`;
* `Scheme.IdealSheafData.length_stalk_pushforwardSubscheme_genericPoint`: for integral `V(I)`,
  the stalk at the image of the generic point of `V(I)` has length one.

## References

* The Stacks Project, Lemma 30.12.6 (Tag 01YI): the dévissage of coherent sheaves through the
  sheaves `𝒪_Z` of integral closed subschemes.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- On a locally Noetherian scheme, the direct image `ι_* 𝒪_{V(I)}` of the structure sheaf of a
closed subscheme is coherent. -/
instance isFinitePresentation_pushforwardSubscheme [IsLocallyNoetherian X] :
    I.pushforwardSubscheme.IsFinitePresentation :=
  -- Instance search does not identify `𝒪_{V(I)}` with the trivial line bundle, which it knows to
  -- be quasi-coherent of finite type.
  (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
    ((Scheme.Modules.pushforward I.subschemeι).mapIso
      (InvertibleSheaf.trivialObjIsoUnit I.subscheme))
    (inferInstance :
      ((Scheme.Modules.pushforward I.subschemeι).obj
        (InvertibleSheaf.trivial I.subscheme).obj).IsFinitePresentation)

/-- **The support of `ι_* 𝒪_{V(I)}`.** The stalk at `x` of the direct image of the structure sheaf
of the closed subscheme `V(I)` is nonzero exactly when `x` lies in `V(I)`. -/
theorem nontrivial_stalk_pushforwardSubscheme_iff {x : X} :
    Nontrivial (I.pushforwardSubscheme.presheaf.stalk x) ↔ x ∈ I.support := by
  -- The annihilator of `ι_* 𝒪_{V(I)}` is `I`, and a point lies in the support of the annihilator
  -- exactly when the stalk is nonzero. The annihilator lemma writes the unit sheaf as `𝟙_`.
  have h := (mem_support_annihilator_iff_nontrivial_stalk
    ((pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules))
      (fun U ↦ finite_sections_pushforward _ I.subschemeι U.val U.property) (x := x)).symm
  rw [I.subschemeι.annihilator_pushforward_unit, ker_subschemeι] at h
  exact h

/-- **The generic stalk of `ι_* 𝒪_{V(I)}`.** If the closed subscheme `V(I)` is integral, the stalk
of `ι_* 𝒪_{V(I)}` at the image of the generic point of `V(I)` has length one over the local ring of
`X` there. -/
theorem length_stalk_pushforwardSubscheme_genericPoint [IsIntegral I.subscheme] :
    Module.length (X.presheaf.stalk (I.subschemeι (genericPoint I.subscheme)))
      (I.pushforwardSubscheme.presheaf.stalk (I.subschemeι (genericPoint I.subscheme))) = 1 := by
  refine (length_stalk_pushforward I.subschemeι _ _).trans ?_
  -- Instance search does not find the module structure on the stalk of the unit sheaf.
  let := stalkModule (SheafOfModules.unit I.subscheme.ringCatSheaf : I.subscheme.Modules)
    (genericPoint I.subscheme)
  refine (unitStalkLinearEquiv (genericPoint I.subscheme)).length_eq.symm.trans ?_
  let : Field (I.subscheme.presheaf.stalk (genericPoint I.subscheme)) :=
    inferInstanceAs (Field I.subscheme.functionField)
  rw [Module.length_eq_finrank, Module.finrank_self, Nat.cast_one]

end

end AlgebraicGeometry.Scheme.IdealSheafData
