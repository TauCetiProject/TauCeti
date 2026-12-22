/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Hyperbolic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.SkewHermitian
import TauCeti.RingTheory.Norm.Quadratic

/-!
# The quadratic form of a Hermitian space

Let `E/F` be a field extension with an `F`-automorphism `σ`, and let `h` be a Hermitian form for
`σ` on an `E`-vector space `V`. When `2 ≠ 0` in `F`, half the field trace of the diagonal values,
`x ↦ ½ Tr_{E/F} (h x x)`, is a quadratic form on the underlying `F`-vector space
(`TauCeti.SignedHermitianSpace.toQuadraticForm`). It is built from the trace form
`TauCeti.SignedHermitianSpace.traceForm`, which is its polar form
(`TauCeti.SignedHermitianSpace.polarBilin_toQuadraticForm`). Hermitian isometries are isometries of
the quadratic forms (`TauCeti.SignedHermitianSpace.IsometryEquiv.toQuadraticForm`), and orthogonal
sums go to orthogonal sums (`TauCeti.SignedHermitianSpace.toQuadraticForm_prod`). For a finite
separable extension the quadratic form is nondegenerate
(`TauCeti.SignedHermitianSpace.nondegenerate_toQuadraticForm`), by the nondegeneracy of the trace
form, `TauCeti.SignedHermitianSpace.nondegenerate_traceForm_trace`.

For a quadratic extension with its nontrivial conjugation `σ`, the quadratic form recovers the
Hermitian diagonal values (`TauCeti.SignedHermitianSpace.algebraMap_toQuadraticForm`), so the two
forms have the same isotropic vectors. For the identity automorphism this fails: then `h x x` need
not be fixed by the nontrivial conjugation `τ` of `E/F`, so the image `½ (h x x + τ (h x x))` of
`½ Tr (h x x)` in `E` need not equal `h x x`. Jacobson's theorem, that the quadratic form
determines the Hermitian isometry class, is in
`TauCeti/LinearAlgebra/SesquilinearForm/SignedHermitianSpace/Jacobson.lean`.
-/

public section

open Module QuadraticMap

namespace TauCeti.SignedHermitianSpace

variable {F E V W : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
  [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
  [AddCommGroup W] [Module E W] [Module F W] [IsScalarTower F E W]

/-- The quadratic form `x ↦ ½ Tr_{E/F} (h x x)` of a Hermitian space on the underlying base-field
space, half the quadratic map of the trace form `TauCeti.SignedHermitianSpace.traceForm`. Its
values are given by `TauCeti.SignedHermitianSpace.toQuadraticForm_apply`. For a quadratic extension
with nontrivial conjugation `σ`, `TauCeti.SignedHermitianSpace.algebraMap_toQuadraticForm` shows
that its values map to the Hermitian diagonal values. -/
noncomputable def toQuadraticForm [NeZero (2 : F)]
    (H : SignedHermitianSpace E V (σ : E →+* E) 1) :
    QuadraticForm F V :=
  letI := invertibleOfNonzero (NeZero.ne (2 : F))
  ⅟(2 : F) • (H.traceForm (Algebra.trace F E) σ.commutes).toQuadraticMap

variable (H : SignedHermitianSpace E V (σ : E →+* E) 1)

/-- The trace form of a Hermitian space is symmetric, since the trace is invariant under `σ`. -/
theorem isSymm_traceForm_trace : (H.traceForm (Algebra.trace F E) σ.commutes).IsSymm :=
  ⟨fun x y ↦ by
    rw [H.traceForm_apply _ σ.commutes x y, H.traceForm_apply _ σ.commutes y x,
      H.form_swap x y, one_smul]
    exact (Algebra.trace_eq_of_algEquiv σ _).symm⟩

section NeZero

variable [NeZero (2 : F)]

/-- The value of the quadratic form of a Hermitian space: half the trace of the diagonal value. -/
theorem toQuadraticForm_apply (x : V) :
    H.toQuadraticForm (F := F) x = (2 : F)⁻¹ * Algebra.trace F E (H.form x x) := by
  rw [toQuadraticForm, smul_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    H.traceForm_apply _ σ.commutes, invOf_eq_inv, smul_eq_mul]

/-- The polar form of the quadratic form of a Hermitian space is the trace form. -/
theorem polarBilin_toQuadraticForm :
    polarBilin (H.toQuadraticForm (F := F)) = H.traceForm (Algebra.trace F E) σ.commutes := by
  ext x y
  rw [polarBilin_apply_apply, toQuadraticForm, FunLike.coe_smul, polar_smul,
    ← polarBilin_apply_apply, LinearMap.BilinMap.polarBilin_toQuadraticMap]
  simp only [LinearMap.add_apply, LinearMap.flip_apply, H.isSymm_traceForm_trace.eq y x,
    smul_eq_mul, ← two_mul, invOf_mul_cancel_left]

end NeZero

/-- The bilinear form associated to the quadratic form of a Hermitian space is half the trace
form. -/
theorem associated_toQuadraticForm [Invertible (2 : F)] :
    associated (H.toQuadraticForm (F := F)) =
      ⅟(2 : F) • H.traceForm (Algebra.trace F E) σ.commutes := by
  rw [toQuadraticForm, map_smul, associated_left_inverse F H.isSymm_traceForm_trace.eq]
  simp only [invOf_eq_inv]

/-- The quadratic form of a Hermitian space for a finite separable extension is nondegenerate when
the base field has characteristic different from two: by
`LinearMap.BilinForm.nondegenerate_toQuadraticMap_iff`, this is the nondegeneracy of the symmetric
trace form, `TauCeti.SignedHermitianSpace.nondegenerate_traceForm_trace`. -/
theorem nondegenerate_toQuadraticForm [FiniteDimensional F E] [Algebra.IsSeparable F E]
    [NeZero (2 : F)] : (H.toQuadraticForm (F := F)).Nondegenerate := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  rw [toQuadraticForm, nondegenerate_smul_iff (isUnit_of_invertible _),
    LinearMap.BilinForm.nondegenerate_toQuadraticMap_iff H.isSymm_traceForm_trace]
  exact H.nondegenerate_traceForm_trace

variable [NeZero (2 : F)] {H}

/-- A Hermitian isometry, viewed as a base-field linear equivalence, is an isometry of the
quadratic forms. -/
def IsometryEquiv.toQuadraticForm {H' : SignedHermitianSpace E W (σ : E →+* E) 1}
    (e : IsometryEquiv H H') :
    (H.toQuadraticForm (F := F)).IsometryEquiv H'.toQuadraticForm where
  toLinearEquiv := e.toLinearEquiv.restrictScalars F
  map_app' x := by
    rw [toQuadraticForm_apply, toQuadraticForm_apply]
    exact congrArg _ (congrArg _ (e.map_app x x))

@[simp]
theorem IsometryEquiv.toQuadraticForm_apply {H' : SignedHermitianSpace E W (σ : E →+* E) 1}
    (e : IsometryEquiv H H') (x : V) : e.toQuadraticForm (F := F) x = e x :=
  (rfl)

/-- Isometric Hermitian spaces have isometric quadratic forms. -/
theorem Equivalent.toQuadraticForm {H' : SignedHermitianSpace E W (σ : E →+* E) 1}
    (h : H.Equivalent H') : (H.toQuadraticForm (F := F)).Equivalent H'.toQuadraticForm :=
  let ⟨e⟩ := h.nonempty
  ⟨e.toQuadraticForm⟩

variable (H) in
/-- The quadratic form of an orthogonal sum of Hermitian spaces is the orthogonal sum of their
quadratic forms. -/
@[simp]
theorem toQuadraticForm_prod (H' : SignedHermitianSpace E W (σ : E →+* E) 1) :
    (H.prod H').toQuadraticForm = (H.toQuadraticForm (F := F)).prod H'.toQuadraticForm := by
  ext p
  simp only [toQuadraticForm_apply, QuadraticMap.prod_apply, prod_form_apply, map_add, mul_add]

variable (H) [Algebra.IsQuadraticExtension F E]

/-- For a quadratic extension with nontrivial conjugation `σ`, the algebra-map image of the
quadratic value is exactly the Hermitian diagonal value: the trace is `z ↦ z + σ z`, and `h x x`
is fixed by `σ`. -/
@[simp]
theorem algebraMap_toQuadraticForm (hσ : σ ≠ 1) (x : V) :
    algebraMap F E (H.toQuadraticForm x) = H.form x x := by
  have htwo : (2 : E) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (algebraMap F E).injective.ne (NeZero.ne (2 : F))
  have hfixed : σ (H.form x x) = H.form x x := by simpa using H.apply_form_self x
  rw [toQuadraticForm_apply, map_mul, Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ,
    hfixed, ← two_mul, map_inv₀, map_ofNat, inv_mul_cancel_left₀ htwo]

/-- For a quadratic extension with nontrivial conjugation `σ`, Hermitian and quadratic isotropy
have the same witnesses: nonzero vectors on which the form vanishes. -/
theorem isIsotropic_iff_toQuadraticForm_eq_zero_and_ne_zero (hσ : σ ≠ 1) {x : V} :
    H.IsIsotropic x ↔ H.toQuadraticForm x = 0 ∧ x ≠ 0 := by
  rw [isIsotropic_iff, ← H.algebraMap_toQuadraticForm hσ x, map_eq_zero]

/-- For a quadratic extension with nontrivial conjugation `σ`, a Hermitian space is isotropic
exactly when its quadratic form is isotropic. -/
theorem exists_isIsotropic_iff_not_toQuadraticForm_anisotropic (hσ : σ ≠ 1) :
    (∃ x, H.IsIsotropic x) ↔ ¬(H.toQuadraticForm (F := F)).Anisotropic := by
  simp only [not_anisotropic_iff_exists, H.isIsotropic_iff_toQuadraticForm_eq_zero_and_ne_zero hσ,
    and_comm]

end TauCeti.SignedHermitianSpace
