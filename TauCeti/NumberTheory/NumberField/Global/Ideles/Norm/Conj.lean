/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Invariance

/-!
# The idele norm of a conjugate idele

For a CM field `E`, the idele with components `conj a` at the infinite places and `conj b` at the
finite places is the image under complex conjugation of the idele with components `a` and `b`, so
the two have the same idele norm.

## Main results

* `TauCeti.GlobalNumberFields.ofInfiniteIdele_star_mul_ofFiniteIdele_star`: the componentwise
  conjugate is the Galois conjugate.
* `TauCeti.GlobalNumberFields.ideleNorm_ofInfiniteIdele_star_mul_ofFiniteIdele_star`: it has the
  same idele norm.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The idele with components `conj a` and `conj b` is complex conjugation applied to the idele
with components `a` and `b`. -/
theorem ofInfiniteIdele_star_mul_ofFiniteIdele_star (a : (InfiniteAdeleRing E)ˣ)
    (b : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    IdeleGroup.ofInfiniteIdele (𝓞 E) E (star a) * IdeleGroup.ofFiniteIdele (𝓞 E) E (star b) =
      complexConj E •
        (IdeleGroup.ofInfiniteIdele (𝓞 E) E a * IdeleGroup.ofFiniteIdele (𝓞 E) E b) := by
  refine Units.ext ?_
  rw [coe_idele_smul]
  refine Prod.ext ?_ ?_ <;>
    simp [adeleGaloisAction_fst, adeleGaloisAction_snd, finiteAdeleGaloisAction_apply,
      ← finiteAdeleConj_def]

/-- **Conjugate ideles have the same norm**: the idele with components `conj a` and `conj b` has
the idele norm of the idele with components `a` and `b`. -/
theorem ideleNorm_ofInfiniteIdele_star_mul_ofFiniteIdele_star (a : (InfiniteAdeleRing E)ˣ)
    (b : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (star a) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (star b)) =
      ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E a * IdeleGroup.ofFiniteIdele (𝓞 E) E b) := by
  rw [ofInfiniteIdele_star_mul_ofFiniteIdele_star, ideleNorm_smul]

end TauCeti.GlobalNumberFields
