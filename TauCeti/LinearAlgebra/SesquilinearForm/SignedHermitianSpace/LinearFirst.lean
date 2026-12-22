/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Isometry

/-!
# Signed hermitian spaces in the linear-first convention

A signed hermitian space `(V, k)` over a commutative ring `K` with involution `σ`
(`TauCeti.SignedHermitianSpace K V σ ε`) carries a form `k` that is `σ`-semilinear in its first
argument and linear in its second. Much of the literature on unitary groups, for instance the
work of Gan, Gross and Prasad on the restriction problem, uses the opposite convention: a form
`h` linear in its first argument and `σ`-semilinear in its second, with
`h(a x, b y) = a σ(b) h(x, y)`.
The two conventions are exchanged by swapping the arguments, `h(x, y) = k(y, x)`, which is
Mathlib's `LinearMap.flip`. This file records that this swap is a faithful comparison of the two
carriers, so that results proved for `SignedHermitianSpace` apply verbatim in the linear-first
convention:

* the swap is a bijection between signed hermitian spaces and nondegenerate linear-first forms
  `h` with `h(y, x) = ε σ(h(x, y))`, the identity on `V`, whose inverse swaps the arguments back
  (`TauCeti.SignedHermitianSpace.flipEquiv`);
* both forms have the same isometries (`LinearMap.isometryGroup_flip`,
  `TauCeti.SignedHermitianSpace.IsometryEquiv.flip_form_map_app`,
  `TauCeti.SignedHermitianSpace.forall_flip_form_map_eq_iff`) and the same orthogonal
  complements (`TauCeti.SignedHermitianSpace.orthogonalBilin_flip_form`);
* in a basis, the Gram matrix of `h` is the transpose `Gᵀ` of the Gram matrix `G` of `k`
  (`LinearMap.toMatrix₂_flip`), which is `ε σ(G)`: `σ(G)` for a hermitian form and `-σ(G)` for a
  skew-hermitian one, not the conjugate `σ(G)` in general
  (`TauCeti.SignedHermitianSpace.toMatrix₂_flip_form_eq_smul_map`). The Gram determinants of `k`
  and `h` agree (`LinearMap.det_toMatrix₂_flip`), so the two conventions give the same
  determinant classes;
* over a field, the adjoint `signedHermitianHomAdjoint` of signed hermitian spaces,
  characterized by `k(X v, w) = k(v, X^τ w)`, is also the adjoint for the linear-first forms,
  characterized by `h(X v, w) = h(v, X^τ w)`: neither an inverse nor a sign enters
  (`TauCeti.SignedHermitianSpace.signedHermitianHomAdjoint_eq_iff_isAdjointPair_flip`,
  `TauCeti.SignedHermitianSpace.signedHermitianAdjoint_eq_iff_isAdjointPair_flip`).

The comparison is stated for every commutative ring with involution. It specializes both to the
conjugation of a quadratic field extension and to the exchange involution of the split algebra
`F × F`, whose spaces have dual coordinates in
`TauCeti/LinearAlgebra/SesquilinearForm/SignedHermitianSpace/Split/Coordinates.lean`.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), 1–109, §2.
-/

public section

namespace TauCeti

namespace SignedHermitianSpace

section CommRing

variable {K V V₂ : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup V₂]
  [Module K V₂] {σ : K →+* K} {ε : ℤˣ} (H : SignedHermitianSpace K V σ ε)

/-- The linear-first form `h(x, y) = k(y, x)` of a signed hermitian space is `ε`-hermitian:
`h(y, x) = ε σ(h(x, y))`. -/
theorem flip_form_swap (x y : V) : H.form.flip y x = ε • σ (H.form.flip x y) :=
  H.form_swap y x

/-- The linear-first form of a signed hermitian space is nondegenerate. -/
theorem nondegenerate_flip_form : H.form.flip.Nondegenerate :=
  LinearMap.flip_nondegenerate.2 H.nondegenerate

variable (K V σ ε) in
/-- **The slot-exchange comparison.** Signed hermitian spaces `(V, k)` correspond to the
nondegenerate forms `h` on `V`, linear in the first argument and `σ`-semilinear in the second,
with `h(y, x) = ε σ(h(x, y))`. The correspondence is the identity on `V`; it sends `k` to
`h(x, y) = k(y, x)` and its inverse sends `h` to `k(x, y) = h(y, x)`. -/
def flipEquiv : SignedHermitianSpace K V σ ε ≃
    {h : V →ₗ[K] V →ₛₗ[σ] K // (∀ x y, h y x = ε • σ (h x y)) ∧ h.Nondegenerate} where
  toFun H := ⟨H.form.flip, H.flip_form_swap, H.nondegenerate_flip_form⟩
  invFun h :=
    { form := h.val.flip
      form_swap x y := h.property.1 y x
      separatingLeft := LinearMap.flip_separatingLeft.2 h.property.2.2 }
  left_inv H := SignedHermitianSpace.ext (LinearMap.flip_flip H.form)
  right_inv h := Subtype.ext (LinearMap.flip_flip h.val)

/-- The comparison sends a signed hermitian space to its linear-first form `h(x, y) = k(y, x)`. -/
@[simp]
theorem coe_flipEquiv_apply : (flipEquiv K V σ ε H : V →ₗ[K] V →ₛₗ[σ] K) = H.form.flip :=
  (rfl)

/-- The inverse comparison sends a linear-first form `h` to the form `k(x, y) = h(y, x)`. -/
@[simp]
theorem form_flipEquiv_symm_apply
    (h : {h : V →ₗ[K] V →ₛₗ[σ] K // (∀ x y, h y x = ε • σ (h x y)) ∧ h.Nondegenerate}) :
    ((flipEquiv K V σ ε).symm h).form = (h : V →ₗ[K] V →ₛₗ[σ] K).flip :=
  (rfl)

/-- An isometry of signed hermitian spaces preserves the linear-first forms. -/
theorem IsometryEquiv.flip_form_map_app {H₁ : SignedHermitianSpace K V σ ε}
    {H₂ : SignedHermitianSpace K V₂ σ ε} (f : IsometryEquiv H₁ H₂) (x y : V) :
    H₂.form.flip (f x) (f y) = H₁.form.flip x y :=
  f.map_app y x

/-- A linear map preserves the linear-first forms exactly when it preserves the signed hermitian
forms. -/
theorem forall_flip_form_map_eq_iff {H₂ : SignedHermitianSpace K V₂ σ ε} (f : V →ₗ[K] V₂) :
    (∀ x y, H₂.form.flip (f x) (f y) = H.form.flip x y) ↔
      ∀ x y, H₂.form (f x) (f y) = H.form x y := by
  simp only [LinearMap.flip_apply]
  exact forall_comm

/-- The orthogonal complement of a submodule for the linear-first form is its orthogonal
complement for the signed hermitian form. -/
@[simp]
theorem orthogonalBilin_flip_form (S : Submodule K V) :
    S.orthogonalBilin H.form.flip = S.orthogonalBilin H.form :=
  H.isRefl.orthogonalBilin_flip S

/-- The Gram matrix of the linear-first form is `ε σ(G)`, for `G` the Gram matrix of `k`: the
conjugate `σ(G)` for a hermitian form and its negative for a skew-hermitian form. -/
theorem toMatrix₂_flip_form_eq_smul_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) :
    LinearMap.toMatrix₂ b b H.form.flip = ε • (LinearMap.toMatrix₂ b b H.form).map σ := by
  ext i j
  rw [LinearMap.toMatrix₂_apply, LinearMap.flip_apply, H.form_swap (b i) (b j)]
  simp

end CommRing

section Field

variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
  [Module K V₂] {σ : K →+* K} {ε : ℤˣ} (H₁ : SignedHermitianSpace K V₁ σ ε)
  (H₂ : SignedHermitianSpace K V₂ σ ε) [FiniteDimensional K V₁]

/-- The adjoint `X^τ` of a linear map `X` between signed hermitian spaces is its adjoint for the
linear-first forms: `h₂(X v, w) = h₁(v, X^τ w)`. -/
theorem isAdjointPair_flip_signedHermitianHomAdjoint (X : V₁ →ₗ[K] V₂) :
    LinearMap.IsAdjointPair H₁.form.flip H₂.form.flip X (signedHermitianHomAdjoint H₁ H₂ X) :=
  fun v w ↦ (signedHermitianHomAdjoint_form_left H₁ H₂ X w v).symm

/-- **The adjoint in the linear-first convention.** A linear map `Y` is the adjoint of `X` exactly
when `h₂(X v, w) = h₁(v, Y w)` for the linear-first forms `h(x, y) = k(y, x)`. -/
theorem signedHermitianHomAdjoint_eq_iff_isAdjointPair_flip {X : V₁ →ₗ[K] V₂}
    {Y : V₂ →ₗ[K] V₁} :
    signedHermitianHomAdjoint H₁ H₂ X = Y ↔ LinearMap.IsAdjointPair H₁.form.flip H₂.form.flip X Y :=
  ⟨fun h ↦ h ▸ isAdjointPair_flip_signedHermitianHomAdjoint H₁ H₂ X, fun h ↦
    signedHermitianHomAdjoint_unique H₁ H₂ fun v w ↦ by
      have hvw : H₂.form w (X v) = H₁.form (Y w) v := h v w
      rw [H₂.form_swap w (X v), hvw, ← H₁.form_swap]⟩

/-- The adjoint `a*` of an endomorphism is its adjoint for the linear-first form:
`h(a v, w) = h(v, a* w)`. -/
theorem isAdjointPair_flip_signedHermitianAdjoint (a : Module.End K V₁) :
    LinearMap.IsAdjointPair H₁.form.flip H₁.form.flip a (signedHermitianAdjoint H₁ a) := by
  simpa using isAdjointPair_flip_signedHermitianHomAdjoint H₁ H₁ a

/-- **The adjoint of an endomorphism in the linear-first convention.** An endomorphism `b` is the
adjoint of `a` exactly when `h(a v, w) = h(v, b w)` for the linear-first form
`h(x, y) = k(y, x)`. -/
theorem signedHermitianAdjoint_eq_iff_isAdjointPair_flip {a b : Module.End K V₁} :
    signedHermitianAdjoint H₁ a = b ↔ LinearMap.IsAdjointPair H₁.form.flip H₁.form.flip a b := by
  simpa using signedHermitianHomAdjoint_eq_iff_isAdjointPair_flip H₁ H₁ (X := a) (Y := b)

end Field

end SignedHermitianSpace

end TauCeti
