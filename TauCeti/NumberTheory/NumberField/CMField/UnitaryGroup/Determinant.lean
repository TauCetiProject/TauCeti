/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# The determinant of the finite adelic unitary group as a norm-one idele

Let `E` be a CM field, `U` the ideles of `E` of norm one to the maximal real subfield, and
`G_f = U(1_n)(𝔸_f)` the finite adelic unitary group. The determinant of `g ∈ G_f` is a finite
idele `a` with `a · conj(a) = 1`, so the idele with infinite components `1` and finite part `det g`
is a point of `U`.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.detNormOne`: the determinant `G_f → U`, `g ↦ (1, det g)`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields

namespace TauCeti.finiteAdelicUnitaryGroup

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] (ι : Type*) [Fintype ι]
  [DecidableEq ι]

/-- The determinant `G_f → U` of the finite adelic unitary group, `g ↦ (1, det g)`: the norm-one
idele with infinite components `1` and finite part `det g`. -/
def detNormOne : finiteAdelicUnitaryGroup E ι →*
    MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E)) :=
  ((IdeleGroup.ofFiniteIdele (𝓞 E) E).comp
      (GeneralLinearGroup.det.comp (finiteAdelicUnitaryGroup E ι).subtype)).codRestrict _
    fun g ↦ ofFiniteIdele_mem_ker_ideleNormMap <| Units.ext <| by
      simpa using Unitary.mul_star_self_of_mem
        (det_of_mem_unitary (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 g.property))

variable {E ι}

/-- The underlying idele of `detNormOne g` has infinite components `1` and finite part `det g`. -/
theorem coe_detNormOne (g : finiteAdelicUnitaryGroup E ι) :
    (detNormOne E ι g : IdeleGroup (𝓞 E) E) =
      IdeleGroup.ofFiniteIdele (𝓞 E) E
        (GeneralLinearGroup.det (g : GL ι (FiniteAdeleRing (𝓞 E) E))) :=
  -- `detNormOne` is a `codRestrict` of this composite.
  (rfl)

end TauCeti.finiteAdelicUnitaryGroup
