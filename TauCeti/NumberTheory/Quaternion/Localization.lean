/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.NormForm
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
import TauCeti.Algebra.Quaternion.BaseChange

/-!
# Localization of the norm form of a quaternion algebra

The localization of a quadratic form at a place of a number field `F` is a scalar extension. The
norm form of a quaternion algebra commutes with scalar extension. So the localization of the norm
form of `ℍ[F,a,b]` is the norm form of the localized algebra.

## Main results

* `TauCeti.QuaternionAlgebra.equivalent_atFinitePlace_normForm`: the statement at a finite place.
* `TauCeti.QuaternionAlgebra.equivalent_atRealPlace_normForm`: the statement at a real place, for
  any field `F`.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace

namespace TauCeti.QuaternionAlgebra

variable {F : Type*} [Field F]

/-- The localization at a finite place `v` of the norm form of `ℍ[F,a,b]` is the norm form of
`ℍ[F_v,a,b]`. -/
theorem equivalent_atFinitePlace_normForm [NumberField F] (a b : F)
    (v : HeightOneSpectrum (𝓞 F)) :
    ((_root_.QuaternionAlgebra.normForm a 0 b).atFinitePlace v).Equivalent
      (_root_.QuaternionAlgebra.normForm (algebraMap F (v.adicCompletion F) a) 0
        (algebraMap F (v.adicCompletion F) b)) := by
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  simpa only [_root_.QuadraticForm.atFinitePlace_def] using
    equivalent_baseChange_normForm F (v.adicCompletion F) a b

/-- The localization at a real place `w` of the norm form of `ℍ[F,a,b]` is the norm form of
`ℍ[ℝ,a,b]`, where `a` and `b` are read in `ℝ` through `w`. -/
theorem equivalent_atRealPlace_normForm (a b : F) (w : {w : InfinitePlace F // w.IsReal}) :
    ((_root_.QuaternionAlgebra.normForm a 0 b).atRealPlace w).Equivalent
      (_root_.QuaternionAlgebra.normForm (embedding_of_isReal w.property a) 0
        (embedding_of_isReal w.property b)) := by
  let : CharZero F := RingHom.charZero w.val.embedding
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let : Algebra F ℝ := (embedding_of_isReal w.property).toAlgebra
  simpa only [_root_.QuadraticForm.atRealPlace_def, RingHom.algebraMap_toAlgebra] using
    equivalent_baseChange_normForm F ℝ a b

end TauCeti.QuaternionAlgebra
