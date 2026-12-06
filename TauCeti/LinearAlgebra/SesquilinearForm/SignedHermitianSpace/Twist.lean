/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Isometry

/-!
# Twisting a signed hermitian form by a self-adjoint automorphism

Let `(V, h)` be a finite-dimensional signed hermitian space over a field `K` with involution `σ`,
and let `a` be an automorphism of `V` that is self-adjoint for `h`, `a* = a`. Then
`(v, w) ↦ h v (a w)` is again a signed hermitian form of the same sign on `V`, the *twist* of `h`
by `a` (`TauCeti.SignedHermitianSpace.twist`). Comparing isometry classes of twists of a fixed
form sorts the invertible self-adjoint endomorphisms of a hermitian space: for instance, the
contraction `X ↦ -X X^τ` of invertible maps between two hermitian spaces `W₂ → W₁`
hits an invertible self-adjoint `y` exactly when the twist of `h₁` by `-y⁻¹` is isometric to `h₂`.

## Main definitions

* `TauCeti.SignedHermitianSpace.twist H a ha`: the signed hermitian space `(V, h(·, a ·))`.
-/

public section

open Module

namespace TauCeti

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K} {ε : ℤˣ}
  (H : SignedHermitianSpace K V σ ε) [FiniteDimensional K V]

namespace SignedHermitianSpace

/-- The **twist** of a signed hermitian space `(V, h)` by a self-adjoint automorphism `a`: the
signed hermitian form `(v, w) ↦ h v (a w)` on `V`, of the same sign as `h`. -/
def twist (a : V ≃ₗ[K] V) (ha : signedHermitianAdjoint H a = a) :
    SignedHermitianSpace K V σ ε where
  form := H.form.compl₂ a.toLinearMap
  form_swap v w := by
    have h := signedHermitianAdjoint_form_right H a v w
    rw [ha] at h
    simp only [LinearMap.compl₂_apply, LinearEquiv.coe_toLinearMap] at h ⊢
    rw [H.form_swap (a v) w, ← h]
  separatingLeft v hv := H.separatingLeft v fun u ↦ by simpa using hv (a.symm u)

/-- The twist of `h` by `a` is `(v, w) ↦ h v (a w)`. -/
@[simp]
theorem twist_form_apply (a : V ≃ₗ[K] V) (ha : signedHermitianAdjoint H a = a) (v w : V) :
    (H.twist a ha).form v w = H.form v (a w) :=
  (rfl)

end SignedHermitianSpace

end TauCeti
