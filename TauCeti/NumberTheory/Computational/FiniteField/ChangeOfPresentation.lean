/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Comp
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Algebra.Hom

/-!
# Changes of presentation of a finite field, with an explicit inverse

A computation that names the elements of a finite field `F[X]/(f)` by polynomials of degree less
than `deg f` changes to another presentation `F[X]/(g)` by substituting a polynomial `b` for `X`,
and changes back by substituting a polynomial `c`. This file states what such a pair `(b, c)`
must satisfy and what it denotes.

Let `R` be a commutative ring and `f g : R[X]`. A *change of presentation* from `f` to `g` is a pair
`(b, c)` of polynomials with

* `g ∣ f ∘ b`: the class of `b` is a root of `f` in `R[X]/(g)`;
* `f ∣ g ∘ c`: the class of `c` is a root of `g` in `R[X]/(f)`;
* `f ∣ b ∘ c - X`: substituting `c` into `b` gives back `X` modulo `f`.

Each condition is checked by a single remainder computation. The first two give `R`-algebra maps
`R[X]/(f) → R[X]/(g)`, sending the class of `X` to the class of `b`, and `R[X]/(g) → R[X]/(f)`,
sending the class of `X` to the class of `c`; by the third, the second map is a left inverse of
the first. When `f` and `g` are monic and `deg g ≤ deg f`, the two maps are mutually inverse
`R`-algebra isomorphisms (by the Orzech property of commutative rings), so the fourth congruence
`g ∣ c ∘ b - X` need not be checked. Over a finite field, two irreducible polynomials have a change
of presentation between them exactly when they have the same degree.

## Main definitions

* `TauCeti.Computational.PresentationChange f g`: a change of presentation from `f` to `g`.
* `TauCeti.Computational.PresentationChange.toAlgHom`, `.invAlgHom`: the maps
  `R[X]/(f) → R[X]/(g)` and `R[X]/(g) → R[X]/(f)` sending the class of `X` to the classes of `b`
  and `c`.
* `TauCeti.Computational.PresentationChange.equiv`: for monic `f`, `g` with `deg g ≤ deg f`, the
  `R`-algebra isomorphism `R[X]/(f) ≃ₐ[R] R[X]/(g)`, with inverse `invAlgHom`.
* `TauCeti.Computational.PresentationChange.refl`, `.trans`: the change `(X, X)` from `f` to itself,
  and the composite `(b ∘ b', c' ∘ c)` of changes `(b, c)` and `(b', c')`.

## Main results

* `TauCeti.Computational.PresentationChange.dvd_inverse_comp_forward_sub_X`: the reverse
  congruence `g ∣ c ∘ b - X` for monic `f`, `g` with `deg g ≤ deg f`.
* `TauCeti.Computational.PresentationChange.exists_toAlgHom_eq`: every `R`-algebra isomorphism
  `R[X]/(f) ≃ₐ[R] R[X]/(g)` comes from a change of presentation.
* `TauCeti.Computational.PresentationChange.natDegree_eq_of_irreducible`: over a field, a change
  of presentation into `F[X]/(g)` with `g` irreducible preserves the degree.
* `TauCeti.Computational.PresentationChange.nonempty_iff_natDegree_eq`: over a finite field, two
  irreducible polynomials admit a change of presentation exactly when they have the same degree.

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd ed., Theorem 19.14
  and its proof, pp. 515–516.
-/

public section

namespace TauCeti.Computational

open Polynomial AdjoinRoot

/-- A *change of presentation* from `R[X]/(f)` to `R[X]/(g)`: polynomials `b` (`forward`) and `c`
(`inverse`) such that the class of `b` is a root of `f` modulo `g`, the class of `c` is a root of
`g` modulo `f`, and `b ∘ c ≡ X` modulo `f`. It determines the map `R[X]/(f) → R[X]/(g)` sending the
class of `X` to the class of `b` (`PresentationChange.toAlgHom`), with left inverse sending the
class of `X` to the class of `c` (`PresentationChange.invAlgHom`); for monic `f` and `g` with
`deg g ≤ deg f` these are mutually inverse isomorphisms (`PresentationChange.equiv`). -/
@[ext]
structure PresentationChange {R : Type*} [CommRing R] (f g : R[X]) where
  /-- The polynomial `b` whose class in `R[X]/(g)` is the image of the class of `X`. -/
  forward : R[X]
  /-- The polynomial `c` whose class in `R[X]/(f)` is the image of the class of `X` under the
  inverse map. -/
  inverse : R[X]
  /-- The class of `b` is a root of `f` modulo `g`. -/
  dvd_comp_forward : g ∣ f.comp forward
  /-- The class of `c` is a root of `g` modulo `f`. -/
  dvd_comp_inverse : f ∣ g.comp inverse
  /-- Substituting `c` into `b` gives back `X` modulo `f`. -/
  dvd_forward_comp_inverse_sub_X : f ∣ forward.comp inverse - X

namespace PresentationChange

variable {R : Type*} [CommRing R] {f g h : R[X]}

section Maps

variable (P : PresentationChange f g)

/-- The `R`-algebra map `R[X]/(f) → R[X]/(g)` of a change of presentation, sending the class of
`X` to the class of `b`. -/
noncomputable def toAlgHom : AdjoinRoot f →ₐ[R] AdjoinRoot g :=
  compAlgHom P.dvd_comp_forward

/-- The `R`-algebra map `R[X]/(g) → R[X]/(f)` of a change of presentation, sending the class of
`X` to the class of `c`. It is a left inverse of `PresentationChange.toAlgHom`, and an inverse
when `f` and `g` are monic with `deg g ≤ deg f`. -/
noncomputable def invAlgHom : AdjoinRoot g →ₐ[R] AdjoinRoot f :=
  compAlgHom P.dvd_comp_inverse

/-- The map of a change of presentation sends the class of `p` to the class of `p ∘ b`. -/
@[simp]
theorem toAlgHom_mk (p : R[X]) :
    P.toAlgHom (AdjoinRoot.mk f p) = AdjoinRoot.mk g (p.comp P.forward) :=
  compAlgHom_mk _ p

/-- The map of a change of presentation sends the class of `X` to the class of `b`. -/
@[simp]
theorem toAlgHom_root : P.toAlgHom (root f) = AdjoinRoot.mk g P.forward :=
  compAlgHom_root _

/-- The inverse map of a change of presentation sends the class of `p` to the class of `p ∘ c`. -/
@[simp]
theorem invAlgHom_mk (p : R[X]) :
    P.invAlgHom (AdjoinRoot.mk g p) = AdjoinRoot.mk f (p.comp P.inverse) :=
  compAlgHom_mk _ p

/-- The inverse map of a change of presentation sends the class of `X` to the class of `c`. -/
@[simp]
theorem invAlgHom_root : P.invAlgHom (root g) = AdjoinRoot.mk f P.inverse :=
  compAlgHom_root _

/-- The inverse map is a left inverse of the map of a change of presentation: it sends the class
of `b` to the class of `b ∘ c`, which is the class of `X`. -/
@[simp]
theorem invAlgHom_comp_toAlgHom : P.invAlgHom.comp P.toAlgHom = AlgHom.id R (AdjoinRoot f) :=
  algHom_ext (by
    rw [AlgHom.comp_apply, toAlgHom_root, invAlgHom_mk, AlgHom.id_apply, ← mk_X, mk_eq_mk]
    exact P.dvd_forward_comp_inverse_sub_X)

/-- The inverse map of a change of presentation undoes its map. -/
@[simp]
theorem invAlgHom_toAlgHom (x : AdjoinRoot f) : P.invAlgHom (P.toAlgHom x) = x :=
  AlgHom.congr_fun P.invAlgHom_comp_toAlgHom x

/-- The map `R[X]/(f) → R[X]/(g)` of a change of presentation is injective. -/
theorem toAlgHom_injective : Function.Injective P.toAlgHom :=
  Function.LeftInverse.injective P.invAlgHom_toAlgHom

/-- The inverse map `R[X]/(g) → R[X]/(f)` of a change of presentation is surjective. -/
theorem invAlgHom_surjective : Function.Surjective P.invAlgHom :=
  Function.LeftInverse.surjective P.invAlgHom_toAlgHom

end Maps

section Monic

variable (P : PresentationChange f g) (hf : f.Monic) (hg : g.Monic)
  (hdeg : g.natDegree ≤ f.natDegree)
include hf hg hdeg

/-- For monic `f` and `g` with `deg g ≤ deg f`, the inverse map of a change of presentation is
bijective: it is a surjection from a free module of rank `deg g` onto one of rank `deg f`. -/
theorem invAlgHom_bijective : Function.Bijective P.invAlgHom := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R (AdjoinRoot g)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, P.invAlgHom_surjective⟩
  have := hf.free_adjoinRoot
  have := hf.finite_adjoinRoot
  have := hg.free_adjoinRoot
  have := hg.finite_adjoinRoot
  refine OrzechProperty.bijective_of_surjective_of_finrank_le P.invAlgHom.toLinearMap
    P.invAlgHom_surjective ?_
  exact ((finrank_quotient_span_eq_natDegree' hg).trans_le hdeg).trans_eq
    (finrank_quotient_span_eq_natDegree' hf).symm

/-- For monic `f` and `g` with `deg g ≤ deg f`, the map of a change of presentation is a left
inverse of its inverse map. -/
theorem toAlgHom_comp_invAlgHom : P.toAlgHom.comp P.invAlgHom = AlgHom.id R (AdjoinRoot g) :=
  AlgHom.ext fun x => (P.invAlgHom_bijective hf hg hdeg).1 (P.invAlgHom_toAlgHom (P.invAlgHom x))

/-- For monic `f` and `g` with `deg g ≤ deg f`, the map of a change of presentation undoes its
inverse map. -/
@[simp]
theorem toAlgHom_invAlgHom (x : AdjoinRoot g) : P.toAlgHom (P.invAlgHom x) = x :=
  AlgHom.congr_fun (P.toAlgHom_comp_invAlgHom hf hg hdeg) x

/-- **The reverse congruence.** For monic `f` and `g` with `deg g ≤ deg f`, a change of
presentation `(b, c)` from `f` to `g` also satisfies `c ∘ b ≡ X` modulo `g`. -/
theorem dvd_inverse_comp_forward_sub_X : g ∣ P.inverse.comp P.forward - X := by
  rw [← mk_eq_mk, mk_X, ← toAlgHom_mk, ← invAlgHom_root, ← AlgHom.comp_apply,
    P.toAlgHom_comp_invAlgHom hf hg hdeg, AlgHom.id_apply]

/-- For monic `f` and `g` with `deg g ≤ deg f`, the `R`-algebra isomorphism
`R[X]/(f) ≃ₐ[R] R[X]/(g)` of a change of presentation `(b, c)`: it sends the class of `X` to the
class of `b`, and its inverse sends the class of `X` to the class of `c`. -/
noncomputable def equiv : AdjoinRoot f ≃ₐ[R] AdjoinRoot g :=
  AlgEquiv.ofAlgHom P.toAlgHom P.invAlgHom (P.toAlgHom_comp_invAlgHom hf hg hdeg)
    P.invAlgHom_comp_toAlgHom

/-- The isomorphism of a change of presentation is its map `PresentationChange.toAlgHom`. -/
@[simp]
theorem coe_equiv : ⇑(P.equiv hf hg hdeg) = P.toAlgHom :=
  (rfl)

/-- The inverse of the isomorphism of a change of presentation is its inverse map
`PresentationChange.invAlgHom`. -/
@[simp]
theorem coe_equiv_symm : ⇑(P.equiv hf hg hdeg).symm = P.invAlgHom :=
  (rfl)

/-- The isomorphism of a change of presentation `(b, c)` sends the class of `X` to the class of
`b`. -/
theorem equiv_root : P.equiv hf hg hdeg (root f) = AdjoinRoot.mk g P.forward := by
  simp

/-- The inverse isomorphism of a change of presentation `(b, c)` sends the class of `X` to the
class of `c`. -/
theorem equiv_symm_root : (P.equiv hf hg hdeg).symm (root g) = AdjoinRoot.mk f P.inverse := by
  simp

end Monic

/-- The change of presentation `(X, X)` from `f` to itself. -/
noncomputable def refl (f : R[X]) : PresentationChange f f where
  forward := X
  inverse := X
  dvd_comp_forward := by rw [comp_X]
  dvd_comp_inverse := by rw [comp_X]
  dvd_forward_comp_inverse_sub_X := by rw [X_comp, sub_self]; exact dvd_zero f

/-- The polynomial `b` of the change of presentation `(X, X)` is `X`. -/
@[simp]
theorem refl_forward (f : R[X]) : (refl f).forward = X :=
  (rfl)

/-- The polynomial `c` of the change of presentation `(X, X)` is `X`. -/
@[simp]
theorem refl_inverse (f : R[X]) : (refl f).inverse = X :=
  (rfl)

/-- The map of the change of presentation `(X, X)` is the identity. -/
@[simp]
theorem refl_toAlgHom (f : R[X]) : (refl f).toAlgHom = AlgHom.id R (AdjoinRoot f) :=
  algHom_ext (by rw [toAlgHom_root, refl_forward, mk_X, AlgHom.id_apply])

/-- The inverse map of the change of presentation `(X, X)` is the identity. -/
@[simp]
theorem refl_invAlgHom (f : R[X]) : (refl f).invAlgHom = AlgHom.id R (AdjoinRoot f) :=
  algHom_ext (by rw [invAlgHom_root, refl_inverse, mk_X, AlgHom.id_apply])

/-- The composite of changes of presentation `(b, c)` from `f` to `g` and `(b', c')` from `g` to
`h` is the change of presentation `(b ∘ b', c' ∘ c)` from `f` to `h`. -/
noncomputable def trans (P : PresentationChange f g) (Q : PresentationChange g h) :
    PresentationChange f h where
  forward := P.forward.comp Q.forward
  inverse := Q.inverse.comp P.inverse
  dvd_comp_forward := by
    rw [← mk_eq_zero, ← comp_assoc, ← Q.toAlgHom_mk, mk_eq_zero.2 P.dvd_comp_forward, map_zero]
  dvd_comp_inverse := by
    rw [← mk_eq_zero, ← comp_assoc, ← P.invAlgHom_mk, mk_eq_zero.2 Q.dvd_comp_inverse, map_zero]
  dvd_forward_comp_inverse_sub_X := by
    rw [← mk_eq_mk, ← comp_assoc, ← P.invAlgHom_mk, ← Q.invAlgHom_mk, ← Q.toAlgHom_mk,
      Q.invAlgHom_toAlgHom, ← P.toAlgHom_root, P.invAlgHom_toAlgHom, mk_X]

/-- The polynomial `b` of a composite of changes of presentation is `b ∘ b'`. -/
@[simp]
theorem trans_forward (P : PresentationChange f g) (Q : PresentationChange g h) :
    (P.trans Q).forward = P.forward.comp Q.forward :=
  (rfl)

/-- The polynomial `c` of a composite of changes of presentation is `c' ∘ c`. -/
@[simp]
theorem trans_inverse (P : PresentationChange f g) (Q : PresentationChange g h) :
    (P.trans Q).inverse = Q.inverse.comp P.inverse :=
  (rfl)

/-- The map of a composite of changes of presentation is the composite of their maps. -/
@[simp]
theorem trans_toAlgHom (P : PresentationChange f g) (Q : PresentationChange g h) :
    (P.trans Q).toAlgHom = Q.toAlgHom.comp P.toAlgHom :=
  algHom_ext (by
    rw [toAlgHom_root, trans_forward, AlgHom.comp_apply, toAlgHom_root, toAlgHom_mk])

/-- The inverse map of a composite of changes of presentation is the composite of their inverse
maps, in the reverse order. -/
@[simp]
theorem trans_invAlgHom (P : PresentationChange f g) (Q : PresentationChange g h) :
    (P.trans Q).invAlgHom = P.invAlgHom.comp Q.invAlgHom :=
  algHom_ext (by
    rw [invAlgHom_root, trans_inverse, AlgHom.comp_apply, invAlgHom_root, invAlgHom_mk])

/-- Every `R`-algebra isomorphism `R[X]/(f) ≃ₐ[R] R[X]/(g)` is the map of a change of
presentation: take `b` representing the image of the class of `X`, and `c` representing its
preimage. -/
theorem exists_toAlgHom_eq (e : AdjoinRoot f ≃ₐ[R] AdjoinRoot g) :
    ∃ P : PresentationChange f g, P.toAlgHom = e.toAlgHom := by
  obtain ⟨b, hb⟩ := mk_surjective (e (root f))
  obtain ⟨c, hc⟩ := mk_surjective (e.symm (root g))
  have hbc : AdjoinRoot.mk f (b.comp c) = AdjoinRoot.mk f X := by
    rw [← aeval_mk, hc, ← algHom_mk, hb, AlgEquiv.symm_apply_apply, mk_X]
  refine ⟨⟨b, c, ?_, ?_, mk_eq_mk.1 hbc⟩, algHom_ext ?_⟩
  · rw [← mk_eq_zero, ← aeval_mk, hb, ← AlgEquiv.toAlgHom_apply]
    exact aeval_algHom_eq_zero f e.toAlgHom
  · rw [← mk_eq_zero, ← aeval_mk, hc, ← AlgEquiv.toAlgHom_apply]
    exact aeval_algHom_eq_zero g e.symm.toAlgHom
  · rw [toAlgHom_root, hb, AlgEquiv.toAlgHom_apply]

section Field

variable {F : Type*} [Field F] {f g : F[X]}

/-- Over a field, if `g` is irreducible then a change of presentation from `f` to `g` has
`deg f = deg g`: its inverse map, a map out of the field `F[X]/(g)` onto the nonzero ring
`F[X]/(f)`, is an isomorphism. -/
theorem natDegree_eq_of_irreducible (P : PresentationChange f g) (hg : Irreducible g) :
    f.natDegree = g.natDegree := by
  have := Fact.mk hg
  have : Nontrivial (AdjoinRoot f) := P.toAlgHom.toRingHom.domain_nontrivial
  have hbij : Function.Bijective P.invAlgHom :=
    ⟨P.invAlgHom.toRingHom.injective, P.invAlgHom_surjective⟩
  exact natDegree_eq_of_algEquiv_quotient (AlgEquiv.ofBijective P.invAlgHom hbij).symm

/-- **Existence of changes of presentation.** Over a finite field, two irreducible polynomials
admit a change of presentation between them exactly when they have the same degree: then
`F[X]/(f)` and `F[X]/(g)` are finite fields of the same degree over `F`, hence isomorphic. -/
theorem nonempty_iff_natDegree_eq [Finite F] (hf : Irreducible f) (hg : Irreducible g) :
    Nonempty (PresentationChange f g) ↔ f.natDegree = g.natDegree := by
  refine ⟨fun ⟨P⟩ => P.natDegree_eq_of_irreducible hg, fun h => ?_⟩
  have := Fact.mk hf
  have := Fact.mk hg
  have := (powerBasis hg.ne_zero).finite
  have := Module.finite_of_finite F (M := AdjoinRoot g)
  have hrank : Module.finrank F (AdjoinRoot f) = Module.finrank F (AdjoinRoot g) :=
    (finrank_quotient_span_eq_natDegree.trans h).trans finrank_quotient_span_eq_natDegree.symm
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (dvd_of_eq hrank)
  obtain ⟨P, -⟩ := exists_toAlgHom_eq (φ.algEquivOfFinrankEq hrank)
  exact ⟨P⟩

end Field

/-! ### Examples -/

/-- Over `ZMod 3`, `(X + 2, X + 1)` changes the presentation `X ^ 2 + 1` of `𝔽₉` into
`X ^ 2 + X + 2`: `(X + 2) ^ 2 + 1 = X ^ 2 + X + 2`, `(X + 1) ^ 2 + (X + 1) + 2 = X ^ 2 + 1` and
`(X + 2) ∘ (X + 1) = X + 3 = X`. -/
example : ∃ P : PresentationChange (X ^ 2 + 1 : (ZMod 3)[X]) (X ^ 2 + X + 2),
    P.forward = X + 2 ∧ P.inverse = X + 1 := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 3)[X] 3
  refine ⟨⟨X + 2, X + 1, dvd_of_eq ?_, dvd_of_eq ?_, ?_⟩, rfl, rfl⟩
  · simp only [add_comp, pow_comp, X_comp, one_comp]
    linear_combination -(X + 1) * h3
  · simp only [add_comp, pow_comp, X_comp, ofNat_comp]
    linear_combination -(X + 1) * h3
  · simp only [add_comp, X_comp, ofNat_comp]
    exact ⟨0, by linear_combination h3⟩

/-- Over `ZMod 7`, `(2 * X, 4 * X)` changes the presentation `X ^ 3 - 2` into itself, since
`2 ^ 3 = 4 ^ 3 = 1` and `2 * 4 = 1` in `ZMod 7`, while `(2 * X, 2 * X)` is not a change of
presentation: `(2 * X) ∘ (2 * X) - X = 3 * X` is not divisible by `X ^ 3 - 2`. -/
example : (∃ P : PresentationChange (X ^ 3 - 2 : (ZMod 7)[X]) (X ^ 3 - 2),
    P.forward = 2 * X ∧ P.inverse = 4 * X) ∧
    ¬∃ P : PresentationChange (X ^ 3 - 2 : (ZMod 7)[X]) (X ^ 3 - 2),
      P.forward = 2 * X ∧ P.inverse = 2 * X := by
  have h7 : (7 : (ZMod 7)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 7)[X] 7
  refine ⟨⟨⟨2 * X, 4 * X, dvd_of_eq ?_, dvd_of_eq ?_, ?_⟩, rfl, rfl⟩, ?_⟩
  · simp only [sub_comp, pow_comp, X_comp, ofNat_comp]
    linear_combination -X ^ 3 * h7
  · simp only [sub_comp, pow_comp, X_comp, ofNat_comp]
    linear_combination -(9 * X ^ 3) * h7
  · simp only [mul_comp, X_comp, ofNat_comp]
    exact ⟨0, by linear_combination X * h7⟩
  · have h30 : (3 : ZMod 7) ≠ 0 := by decide
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    rintro ⟨P, hb, hc⟩
    have h := P.dvd_forward_comp_inverse_sub_X
    rw [hb, hc] at h
    have h3X : (2 * X : (ZMod 7)[X]).comp (2 * X) - X = C 3 * X := by
      simp only [mul_comp, X_comp, ofNat_comp, map_ofNat]
      linear_combination
    refine Polynomial.not_dvd_of_natDegree_lt ?_ ?_ (h3X ▸ h)
    · exact mul_ne_zero (C_ne_zero.2 h30) X_ne_zero
    · have h3 : (X ^ 3 - 2 : (ZMod 7)[X]).natDegree = 3 := by compute_degree!
      rw [natDegree_C_mul_X 3 h30, h3]
      norm_num

end PresentationChange

end TauCeti.Computational
