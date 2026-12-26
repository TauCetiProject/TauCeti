/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Basic

/-!
# Transport of quantized enveloping algebras along parameter equalities

Two presentations over the same field can use different expressions for the same
parameter, for example the images of the variable under two compatible scalar maps.
`parameterCongr` identifies the algebras and sends each generator to its namesake.
-/

public section

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [Field K]
  (D : CartanDatum ι X Y) {u w : K} (h : u = w)

/-- Transport the ambient algebra along an equality of parameters. This identifies
presentations whose parameters come from different coefficient rings. -/
def parameterCongr : QuantizedEnvelopingAlgebra D u ≃ₐ[K] QuantizedEnvelopingAlgebra D w := by
  subst w
  exact AlgEquiv.refl

@[simp]
theorem parameterCongr_symm : (parameterCongr D h).symm = parameterCongr D h.symm := by
  subst w
  rfl

@[simp]
theorem parameterCongr_rfl : parameterCongr D (u := u) rfl = AlgEquiv.refl := (rfl)

/-- Successive changes of parameter compose by transitivity of equality. -/
@[simp]
theorem parameterCongr_parameterCongr {z : K} (h' : w = z)
    (x : QuantizedEnvelopingAlgebra D u) :
    parameterCongr D h' (parameterCongr D h x) = parameterCongr D (h.trans h') x := by
  subst w z
  simp

@[simp]
theorem parameterCongr_generator (g : Generator ι Y) :
    parameterCongr D h (generator D u g) = generator D w g := by
  subst w
  simp

@[simp]
theorem parameterCongr_e (i : ι) : parameterCongr D h (e D u i) = e D w i := by
  subst w
  simp

@[simp]
theorem parameterCongr_f (i : ι) : parameterCongr D h (f D u i) = f D w i := by
  subst w
  simp

@[simp]
theorem parameterCongr_k (y : Y) : parameterCongr D h (k D u y) = k D w y := by
  subst w
  simp

end TauCeti.QuantizedEnvelopingAlgebra
