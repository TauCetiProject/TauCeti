/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.AsModule
import TauCeti.LinearAlgebra.Charpoly.Comp
import TauCeti.LinearAlgebra.Charpoly.Dual
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Trace.Exact
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Characteristic polynomials of representations

For a representation `ρ` of a monoid on a finite free module and an element `g`, the
characteristic polynomial of `ρ g` is invariant under isomorphism of representations and cyclic
permutation `g * h ↔ h * g`, multiplicative on products, and equal to `(X - 1) ^ dim V` for the
trivial representation. The determinant of `ρ g` is invariant under isomorphism too, on any module,
and for a representation of a group it is a unit; over a ring whose only unit is `1`, such as `𝔽₂`,
it is therefore `1`.

For a representation of a group, `(ρ g).charpoly` is invariant under conjugation; `g⁻¹` acts with
the reverse of the characteristic polynomial of `g`, up to a unit, and so does `g` in the
contragredient representation `ρ.dual`. Hence in any
field over the coefficients, the characteristic roots of `g` in `ρ.dual` are the inverses of those
of `g` in `ρ`, counted with multiplicity. Applied to a Frobenius element, this compares the
eigenvalues of arithmetic and geometric Frobenius.

## Main results

* `Representation.Equiv.charpoly_apply_eq`, `Representation.Equiv.det_apply_eq`: invariance of
  the characteristic polynomial and of the determinant under isomorphism.
* `Representation.Equiv.charpoly_asAlgebraHom_eq`: invariance under isomorphism of the
  characteristic polynomial of an element of the monoid algebra.
* `Representation.isUnit_det_apply`: a group element acts with a unit determinant.
* `Representation.det_apply_eq_one`: over a ring whose only unit is `1`, such as `𝔽₂`, a group
  element acts with determinant `1`.
* `Representation.detChar`: the determinant character `g ↦ det ρ(g)` of a representation of a
  group, valued in the units of the coefficient ring, with `Representation.detChar_trivial`.
* `Representation.Equiv.detChar_eq`, `Representation.detChar_prod`,
  `Representation.detChar_dual`: the determinant character is invariant under isomorphism,
  multiplicative on products, and inverted by passing to the contragredient representation.
* `Representation.apply_eq_detChar_smul_of_finrank_le_one`,
  `Representation.detChar_eq_one_iff_of_finrank_le_one`: on a free module of rank at most one the
  group acts through its determinant character, which is trivial exactly when the action is.
* `Representation.charpoly_apply_mul_comm` and `Representation.charpoly_apply_conj`: cyclic and
  conjugation invariance.
* `Representation.coeff_charpoly_mem_of_forall_dual_apply_mem`: if the matrix coefficients of a
  representation lie in an algebra of functions, then so do the coefficients of its characteristic
  polynomial.
* `Representation.charpoly_prod_apply`: multiplicativity on products.
* `Representation.charpoly_trivial_apply`: the characteristic polynomial of the trivial
  representation.
* `Representation.eq_one_of_mem_roots_map_charpoly_trivial`: its roots in any domain are `1`.
* `Representation.charpoly_apply_eq_subrepresentation_mul_quotient`: multiplicativity on an
  invariant submodule and its quotient.
* `Representation.IntertwiningMap.charpoly_apply_eq_mul_of_exact`: multiplicativity along a short
  exact sequence of representations.
* `Subrepresentation.charpoly_asAlgebraHom_eq_mul_quotient` and
  `Subrepresentation.trace_asAlgebraHom_eq_add_quotient`: an element `x ∈ R[G]` acts on a
  representation with the product of the characteristic polynomials, and the sum of the traces, of
  its actions on a subrepresentation and on the quotient.
* `Representation.charpoly_lsmul_asModule`, `Representation.charpoly_lsmul_asModule_of`: `a ∈ R[G]`
  acts on the `R[G]`-module `ρ.asModule` with the characteristic polynomial of `ρ.asAlgebraHom a`,
  and `g` with that of `ρ g`.
* `Representation.charpoly_apply_inv`, `Representation.aroots_charpoly_apply_inv`: the
  characteristic polynomial and the characteristic roots of `g⁻¹`.
* `Representation.charpoly_dual_apply`, `Representation.aroots_charpoly_dual_apply`: the
  characteristic polynomial and the characteristic roots of `g` in the contragredient
  representation.
-/

public section

open Module Polynomial

namespace Representation

/-- Isomorphic representations have the same determinants. -/
theorem Equiv.det_apply_eq {R G V W : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {ρ : Representation R G V} {σ : Representation R G W}
    (φ : ρ.Equiv σ) (g : G) : (ρ g).det = (σ g).det := by
  rw [← φ.conj_apply_self g, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]

/-- In a representation of a group, every element acts with a unit determinant. -/
theorem isUnit_det_apply {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (g : G) : IsUnit (ρ g).det :=
  LinearMap.isUnit_det _ ((Group.isUnit g).map ρ)

/-- Over a ring whose only unit is `1`, such as `𝔽₂`, every element of a group acts with
determinant `1`. -/
@[simp]
theorem det_apply_eq_one {R G V : Type*} [CommRing R] [Subsingleton Rˣ] [Group G]
    [AddCommGroup V] [Module R V] (ρ : Representation R G V) (g : G) : (ρ g).det = 1 :=
  (ρ.isUnit_det_apply g).eq_one

section DetChar

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

/-- The **determinant character** `g ↦ det ρ(g)` of a representation, valued in the units of the
coefficient ring. -/
noncomputable def detChar (ρ : Representation R G V) : G →* Rˣ :=
  (LinearMap.det.comp ρ).toHomUnits

/-- The determinant character at `g` is the determinant of `ρ g`. -/
@[simp]
theorem coe_detChar_apply (ρ : Representation R G V) (g : G) :
    (ρ.detChar g : R) = LinearMap.det (ρ g) :=
  (rfl)

variable (R G V) in
/-- The determinant character of a trivial representation is trivial. -/
@[simp]
theorem detChar_trivial : (trivial R G V).detChar = 1 := by
  ext g
  simp [isTrivial_def]

/-- The determinant character of `ρ ∘ f` is the determinant character of `ρ` composed with `f`. -/
@[simp]
theorem detChar_comp {H : Type*} [Group H] (ρ : Representation R G V) (f : H →* G) :
    detChar (ρ.comp f) = ρ.detChar.comp f := by
  ext h
  simp only [coe_detChar_apply, MonoidHom.comp_apply]

/-- Isomorphic representations have the same determinant character. -/
theorem Equiv.detChar_eq {W : Type*} [AddCommGroup W] [Module R W] {ρ : Representation R G V}
    {σ : Representation R G W} (φ : ρ.Equiv σ) : ρ.detChar = σ.detChar :=
  MonoidHom.ext fun g => Units.ext (φ.det_apply_eq g)

end DetChar

variable {R G V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
  [Module.Finite R V] [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]

section Monoid

variable [Monoid G] {ρ : Representation R G V} {σ : Representation R G W}

/-- Isomorphic representations have the same characteristic polynomials. -/
theorem Equiv.charpoly_apply_eq (φ : ρ.Equiv σ) (g : G) : (ρ g).charpoly = (σ g).charpoly := by
  rw [← φ.conj_apply_self g, LinearEquiv.charpoly_conj]

/-- Isomorphic representations have the same characteristic polynomials on the monoid algebra:
every `x ∈ R[G]` acts on both with the same characteristic polynomial. -/
theorem Equiv.charpoly_asAlgebraHom_eq (φ : ρ.Equiv σ) (x : MonoidAlgebra R G) :
    (ρ.asAlgebraHom x).charpoly = (σ.asAlgebraHom x).charpoly := by
  rw [← φ.conjAlgEquiv_asAlgebraHom, LinearEquiv.conjAlgEquiv_apply, ← LinearMap.comp_assoc,
    ← LinearEquiv.conj_apply, LinearEquiv.charpoly_conj]

variable (ρ) in
/-- Cyclic invariance of the characteristic polynomial:
`(ρ (g * h)).charpoly = (ρ (h * g)).charpoly` for any elements `g, h` of the acting monoid `G`. -/
theorem charpoly_apply_mul_comm (g h : G) : (ρ (g * h)).charpoly = (ρ (h * g)).charpoly := by
  rw [map_mul, map_mul]
  exact LinearMap.charpoly_comp_comm (ρ h) (ρ g) rfl

variable (ρ) in
/-- If the matrix coefficients `g ↦ f (ρ g v)` of a representation `ρ` on a finite free module lie
in a subalgebra `A` of the functions on `G`, then so do the coefficients of the characteristic
polynomial of `ρ g`. -/
theorem coeff_charpoly_mem_of_forall_dual_apply_mem {A : Subalgebra R (G → R)}
    (hρ : ∀ (f : Module.Dual R V) (v : V), (fun g => f (ρ g v)) ∈ A) (i : ℕ) :
    (fun g => (ρ g).charpoly.coeff i) ∈ A := by
  classical
  let b := Module.Free.chooseBasis R V
  -- The matrix of `ρ`, with entries in `A`.
  let M : Matrix _ _ A := Matrix.of fun p q => ⟨_, hρ (b.coord p) (b q)⟩
  convert (M.charpoly.coeff i).property using 1
  funext g
  let ev : A →+* R := (Pi.evalRingHom (fun _ : G => R) g).comp A.subtype
  have hM : M.map ev = LinearMap.toMatrix b b (ρ g) := by
    ext p q
    simp [M, ev, LinearMap.toMatrix_apply]
  rw [← LinearMap.charpoly_toMatrix (ρ g) b, ← hM, Matrix.charpoly_map, coeff_map]
  simp [ev]

variable (ρ σ) in
/-- The characteristic polynomial is multiplicative on products of representations. -/
@[simp]
theorem charpoly_prod_apply (g : G) :
    (ρ.prod σ g).charpoly = (ρ g).charpoly * (σ g).charpoly :=
  LinearMap.charpoly_prodMap (ρ g) (σ g)

variable (R G V) in
/-- Every element acts with characteristic polynomial `(X - 1) ^ dim V` in the trivial
representation. -/
@[simp]
theorem charpoly_trivial_apply (g : G) : (trivial R G V g).charpoly = (X - 1) ^ finrank R V := by
  nontriviality R
  rw [isTrivial_def, ← Module.End.one_eq_id, LinearMap.charpoly_one]

/-- Every root of the characteristic polynomial of an element of the trivial representation, mapped
to a domain `S`, is `1`. -/
theorem eq_one_of_mem_roots_map_charpoly_trivial {S : Type*} [CommRing S] [IsDomain S]
    {φ : R →+* S} {g : G} {z : S} (hz : z ∈ ((trivial R G V g).charpoly.map φ).roots) :
    z = 1 := by
  have h := (mem_roots'.mp hz).2
  simp only [charpoly_trivial_apply, IsRoot.def, eval_map, eval₂_pow, eval₂_sub, eval₂_X,
    eval₂_one] at h
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)

/-- **The characteristic polynomial on an invariant submodule and its quotient.** If `U` and
`V ⧸ U` are free of finite rank, `g` acts on `V` with characteristic polynomial the product of
those of its actions on `U` and on `V ⧸ U`. No complement of `U` is needed. -/
theorem charpoly_apply_eq_subrepresentation_mul_quotient (ρ : Representation R G V)
    (U : Submodule R V) (le_comap : ∀ g, U ≤ U.comap (ρ g)) [Module.Free R U] [Module.Finite R U]
    [Module.Free R (V ⧸ U)] [Module.Finite R (V ⧸ U)] (g : G) :
    (ρ g).charpoly =
      (ρ.subrepresentation U le_comap g).charpoly * (ρ.quotient U le_comap g).charpoly :=
  LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ U (ρ g) (le_comap g)

/-- **The characteristic polynomial along a short exact sequence.** If
`0 → σ --i--> ρ --π--> τ → 0` is an exact sequence of representations on finite free modules,
`g` acts on the middle term with characteristic polynomial the product of those of its actions on
the outer terms. -/
theorem IntertwiningMap.charpoly_apply_eq_mul_of_exact {U : Type*} [AddCommGroup U] [Module R U]
    [Module.Free R U] [Module.Finite R U] {τ : Representation R G U} (i : IntertwiningMap σ ρ)
    (π : IntertwiningMap ρ τ) (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : Function.Exact i π) (g : G) :
    (ρ g).charpoly = (σ g).charpoly * (τ g).charpoly :=
  LinearMap.charpoly_eq_mul_of_exact (i := i.toLinearMap) (π := π.toLinearMap) hi hπ hex
    (i.isIntertwining' g).symm (π.isIntertwining' g)

variable (ρ) in
/-- The action of `a ∈ R[G]` on the `R[G]`-module `ρ.asModule` has the characteristic polynomial of
`ρ.asAlgebraHom a`. -/
theorem charpoly_lsmul_asModule (a : MonoidAlgebra R G) :
    (Algebra.lsmul R R ρ.asModule a).charpoly = (ρ.asAlgebraHom a).charpoly := by
  rw [asAlgebraHom_eq_conj_lsmul, LinearEquiv.charpoly_conj]

variable (ρ) in
/-- The action of `g` on the `R[G]`-module `ρ.asModule` has the characteristic polynomial of
`ρ g`. -/
theorem charpoly_lsmul_asModule_of (g : G) :
    (Algebra.lsmul R R ρ.asModule (MonoidAlgebra.of R G g)).charpoly = (ρ g).charpoly := by
  rw [charpoly_lsmul_asModule, asAlgebraHom_of]

end Monoid

section Group

variable [Group G] (ρ : Representation R G V)

/-- Conjugation invariance of the characteristic polynomial in a group representation. -/
theorem charpoly_apply_conj (g h : G) : (ρ (g * h * g⁻¹)).charpoly = (ρ h).charpoly := by
  rw [ρ.charpoly_apply_mul_comm, inv_mul_cancel_left]

/-- In a representation of a group on a finite free module of rank `d`, the characteristic
polynomial of `g⁻¹` is `(-1) ^ d * det (ρ g⁻¹)` times the reverse `det (1 - X ρ(g))` of that of
`g`. -/
theorem charpoly_apply_inv (g : G) :
    (ρ g⁻¹).charpoly = (-1) ^ finrank R V * C (LinearMap.det (ρ g⁻¹)) * (ρ g).charpoly.reverse :=
  LinearMap.charpoly_of_mul_eq_one (by rw [← map_mul, inv_mul_cancel, map_one])

/-- In a representation of a group on a finite free module, the characteristic roots of `g⁻¹` in
a field `S` are the inverses of those of `g`, counted with multiplicity. -/
theorem aroots_charpoly_apply_inv {S : Type*} [Field S] [Algebra R S] (g : G) :
    (ρ g⁻¹).charpoly.aroots S = ((ρ g).charpoly.aroots S).map (·⁻¹) :=
  LinearMap.aroots_charpoly_of_mul_eq_one (by rw [← map_mul, inv_mul_cancel, map_one])

/-- In the contragredient representation, `g` acts with the characteristic polynomial of `g⁻¹`
in the original representation. -/
theorem charpoly_dual_apply (g : G) : (ρ.dual g).charpoly = (ρ g⁻¹).charpoly := by
  rw [dual_apply, ← LinearMap.dualMap_def, LinearMap.charpoly_dualMap]

/-- The characteristic roots of `g` in the contragredient representation, in a field `S`, are the
inverses of those of `g` in the original representation, counted with multiplicity. -/
theorem aroots_charpoly_dual_apply {S : Type*} [Field S] [Algebra R S] (g : G) :
    (ρ.dual g).charpoly.aroots S = ((ρ g).charpoly.aroots S).map (·⁻¹) := by
  rw [charpoly_dual_apply, aroots_charpoly_apply_inv]

/-- The determinant character of a direct sum is the product of the determinant characters. -/
@[simp]
theorem detChar_prod (σ : Representation R G W) : (ρ.prod σ).detChar = ρ.detChar * σ.detChar :=
  MonoidHom.ext fun g => Units.ext (LinearMap.det_prodMap (ρ g) (σ g))

/-- On a free module of rank at most one a group acts through its determinant character. -/
theorem apply_eq_detChar_smul_of_finrank_le_one (hV : Module.finrank R V ≤ 1) (g : G) (v : V) :
    ρ g v = (ρ.detChar g : R) • v := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R V
    exact Subsingleton.elim _ _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hV with h | h
  · have := (Module.finrank_eq_zero_iff_of_free R V).1 h
    exact Subsingleton.elim _ _
  · rw [coe_detChar_apply, LinearMap.apply_eq_det_smul_of_finrank_eq_one h]

/-- The determinant character of a representation on a free module of rank at most one is trivial
exactly when the group acts trivially. -/
theorem detChar_eq_one_iff_of_finrank_le_one (hV : Module.finrank R V ≤ 1) :
    ρ.detChar = 1 ↔ ∀ g v, ρ g v = v := by
  refine ⟨fun h g v ↦ ?_, fun h ↦ MonoidHom.ext fun g ↦ Units.ext ?_⟩
  · rw [apply_eq_detChar_smul_of_finrank_le_one ρ hV, h, one_apply, Units.val_one, one_smul]
  · rw [coe_detChar_apply, show ρ g = LinearMap.id from LinearMap.ext (h g), LinearMap.det_id,
      one_apply, Units.val_one]

/-- The determinant character of the contragredient representation is the inverse of the
determinant character. -/
@[simp]
theorem detChar_dual : ρ.dual.detChar = ρ.detChar⁻¹ :=
  MonoidHom.ext fun g => Units.ext <| by
    rw [coe_detChar_apply, dual_apply, ← LinearMap.dualMap_def, LinearMap.det_dualMap,
      inv_apply, ← map_inv, coe_detChar_apply]

end Group

end Representation

namespace Subrepresentation

section Quotient

variable {R G V : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]
  {ρ : Representation R G V} (ρ' : Subrepresentation ρ)

/-- **The trace on a subrepresentation and its quotient.** If a subrepresentation and its quotient
are free and the representation is finite, the trace of the action of `x ∈ R[G]` is the sum of the
traces of its actions on the subrepresentation and on the quotient. -/
theorem trace_asAlgebraHom_eq_add_quotient [Module.Finite R V] [Module.Free R ρ'.toSubmodule]
    [Module.Free R (V ⧸ ρ'.toSubmodule)] (x : MonoidAlgebra R G) :
    LinearMap.trace R V (ρ.asAlgebraHom x) =
      LinearMap.trace R _ (ρ'.toRepresentation.asAlgebraHom x) +
        LinearMap.trace R _ (ρ'.quotient.asAlgebraHom x) := by
  refine LinearMap.trace_eq_add_of_exact (Submodule.injective_subtype _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _) ?_ ?_
  · ext v
    exact (ρ'.coe_toRepresentation_asAlgebraHom_apply x v).symm
  · ext v
    exact (ρ'.asAlgebraHom_quotient_mk x v).symm

variable [Module.Free R V] [Module.Finite R V] [Module.Free R ρ'.toSubmodule]
  [Module.Finite R ρ'.toSubmodule] [Module.Free R (V ⧸ ρ'.toSubmodule)]

/-- **The characteristic polynomial on a subrepresentation and its quotient.** If a
subrepresentation and its quotient are free, an element `x ∈ R[G]` acts on the representation with
the product of the characteristic polynomials of its actions on the subrepresentation and on the
quotient. -/
theorem charpoly_asAlgebraHom_eq_mul_quotient (x : MonoidAlgebra R G) :
    (ρ.asAlgebraHom x).charpoly =
      (ρ'.toRepresentation.asAlgebraHom x).charpoly * (ρ'.quotient.asAlgebraHom x).charpoly := by
  refine LinearMap.charpoly_eq_mul_of_exact (Submodule.injective_subtype _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _) ?_ ?_
  · ext v
    exact (ρ'.coe_toRepresentation_asAlgebraHom_apply x v).symm
  · ext v
    exact (ρ'.asAlgebraHom_quotient_mk x v).symm

end Quotient

end Subrepresentation
