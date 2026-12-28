/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.RingTheory.Polynomial.Content
import TauCeti.FieldTheory.Separable.AlgHom

/-!
# Separable elements of finite products

Over a field `F`, the least common multiple of separable polynomials is separable
(`Polynomial.Separable.lcm`, `Polynomial.separable_finset_lcm`). Consequently an element of a
finite product of `F`-algebras is separable as soon as each of its components is
(`IsSeparable.pi`): it is a root of the least common multiple of the minimal polynomials of its
components, so its own minimal polynomial divides that separable polynomial. In particular a
finite product of separable algebras is separable (`Algebra.IsSeparable.pi`). Conversely the
components of a separable element are separable, as its images under the projections
(`isSeparable_pi_iff`). The components need
not be fields, nor even commutative.

Mathlib's `Polynomial.separable_prod'` asks for pairwise coprime factors; the least common
multiple needs no coprimality, so the minimal polynomials of different components may share
factors.
-/

public section

namespace Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

/-- **The least common multiple of two separable polynomials over a field is separable.** Unlike
the product, it needs no coprimality of the two polynomials. -/
theorem Separable.lcm {f g : F[X]} (hf : f.Separable) (hg : g.Separable) :
    (lcm f g).Separable := by
  have hd : gcd f g ≠ 0 := fun h ↦ hf.ne_zero ((gcd_eq_zero_iff f g).mp h).1
  have hcop := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero (p := f) (q := g) hd
  have hf' := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left f g)
  have hg' := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right f g)
  generalize gcd f g = d at hcop hf' hg'
  generalize f / d = f' at hcop hf'
  generalize g / d = g' at hcop hg'
  subst hf' hg'
  refine (hf.mul hg.of_mul_right (hg.isCoprime.mul_left hcop)).of_dvd
    (lcm_dvd (dvd_mul_right _ _) (mul_dvd_mul_right (dvd_mul_right d f') g'))

/-- **The least common multiple of finitely many separable polynomials over a field is
separable.** -/
theorem separable_finset_lcm {ι : Type*} {s : Finset ι} {f : ι → F[X]}
    (h : ∀ i ∈ s, (f i).Separable) : (s.lcm f).Separable := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.lcm_insert]
    exact h.1.lcm (ih h.2)

end Polynomial

/-- **An element of a finite product is separable when each of its components is.** The factors
`A i` are arbitrary algebras over the field `F`, not necessarily fields or commutative. -/
theorem IsSeparable.pi {F ι : Type*} [Field F] [Finite ι] {A : ι → Type*} [∀ i, Ring (A i)]
    [∀ i, Algebra F (A i)] {x : Π i, A i} (hx : ∀ i, IsSeparable F (x i)) : IsSeparable F x := by
  classical
  cases nonempty_fintype ι
  refine (Polynomial.separable_finset_lcm (s := Finset.univ) fun i _ ↦ hx i).of_dvd
    (minpoly.dvd F x (funext fun i ↦ ?_))
  rw [Polynomial.aeval_pi_apply₂, Pi.zero_apply, ← minpoly.dvd_iff]
  exact Finset.dvd_lcm (Finset.mem_univ i)

/-- An element of a finite product of algebras over a field is separable exactly when each of its
components is. -/
theorem isSeparable_pi_iff {F ι : Type*} [Field F] [Finite ι] {A : ι → Type*} [∀ i, Ring (A i)]
    [∀ i, Algebra F (A i)] {x : Π i, A i} : IsSeparable F x ↔ ∀ i, IsSeparable F (x i) :=
  ⟨fun h i ↦ h.algHom (Pi.evalAlgHom F A i), .pi⟩

/-- A finite product of separable algebras over a field is separable. -/
instance Algebra.IsSeparable.pi {F ι : Type*} [Field F] [Finite ι] {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, Algebra F (A i)] [∀ i, Algebra.IsSeparable F (A i)] :
    Algebra.IsSeparable F (Π i, A i) :=
  ⟨fun x ↦ .pi fun i ↦ Algebra.IsSeparable.isSeparable F (x i)⟩
