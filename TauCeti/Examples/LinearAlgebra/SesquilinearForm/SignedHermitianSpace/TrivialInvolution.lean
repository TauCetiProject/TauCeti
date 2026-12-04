/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Hyperbolic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Orthogonal.Basis

/-!
# The nontrivial involution is needed for orthogonal bases

`TauCeti.SignedHermitianSpace.exists_isOrthoᵢ_basis` gives every finite-dimensional signed
hermitian space over a field an orthogonal basis, assuming the involution `σ` is not the identity.
This file checks that the assumption cannot be dropped: for the trivial involution on `ℚ` and sign
`-1`, the hyperbolic plane `TauCeti.SignedHermitianSpace.hyperbolic ℚ (RingHom.id ℚ) (-1) Unit`
is the alternating form `a d - b c` on `ℚ²` (a nondegenerate skew-symmetric form), every vector is
isotropic, and it has no orthogonal basis at all, since an orthogonal basis of a nondegenerate
form has no isotropic vectors.
-/

public section

open Module TauCeti SignedHermitianSpace

namespace TauCeti.TrivialInvolutionExamples

/-- Every vector of the alternating plane over `ℚ` is isotropic. -/
theorem hyperbolic_form_self (x : (Unit → ℚ) × (Unit → ℚ)) :
    (hyperbolic ℚ (RingHom.id ℚ) (-1) Unit).form x x = 0 := by
  simp [hyperbolic_form_apply, mul_comm]

/-- **The alternating plane over `ℚ` has no orthogonal basis.** So the hypothesis that the
involution is nontrivial cannot be dropped from
`TauCeti.SignedHermitianSpace.exists_isOrthoᵢ_basis`. -/
theorem not_exists_isOrthoᵢ_basis :
    ¬ ∃ b : Basis (Fin 2) ℚ ((Unit → ℚ) × (Unit → ℚ)),
      (hyperbolic ℚ (RingHom.id ℚ) (-1) Unit).form.IsOrthoᵢ b := by
  rintro ⟨b, hb⟩
  exact hb.not_isOrtho_basis_self_of_separatingLeft
    (hyperbolic ℚ (RingHom.id ℚ) (-1) Unit).separatingLeft 0 (hyperbolic_form_self _)

end TauCeti.TrivialInvolutionExamples
