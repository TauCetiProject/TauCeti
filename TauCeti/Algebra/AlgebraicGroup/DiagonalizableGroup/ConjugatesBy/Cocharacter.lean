/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation

/-!
# The action of a point on the cocharacters of a diagonalizable group

Let `D(X) → G` be a homomorphism from a diagonalizable group to an affine group over a commutative
ring. A cocharacter `ψ : X →* Multiplicative ℤ` of `D(X)` gives a cocharacter of `G`. If a point `n`
of `G` acts on `D(X)` through an endomorphism `w` of `X`, in the sense of `BialgHom.ConjugatesBy`,
then `n` conjugates the cocharacter of `ψ` to that of `ψ ∘ w`. The point `n` has values in any
commutative algebra over the base.

## Main results

* `BialgHom.ConjugatesBy.mul_pointsHom_cocharacter`: `n ψ(u) = (ψ ∘ w)(u) n` for every unit `u` of
  the ring of values of `n`. Here `G` may be a monoid.
* `BialgHom.ConjugatesBy.constPoint_mul_genericPoint`: `n ψ(T) = (ψ ∘ w)(T) n` for the generic point
  `T` of `𝔾ₘ`. Here too, `G` may be a monoid.
* `BialgHom.ConjugatesBy.conjCocharacter_cocharacter`: if `G` is a group and `n` is a rational
  point, then the conjugate by `n` of the cocharacter of `ψ` is the cocharacter of `ψ ∘ w`.
* `BialgHom.ConjugatesBy.mem_levi`: if `G` is a group and `ψ ∘ w = ψ`, then `n` centralizes the
  cocharacter of `ψ`.

## References

* B. Conrad, *Reductive group schemes*, Panoramas et Synthèses 42–43, SMF, 2014, §2.1, for
  normalizers of subgroups of multiplicative type.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup WithConv

namespace BialgHom

variable {R H X : Type*} [CommRing R] [CommRing H] [CommGroup X] {B : Type*} [CommRing B]
  [Algebra R B] {w : X →* X}

/-- If `n` acts on `D(X)` through `w`, then `n ψ(u) = (ψ ∘ w)(u) n` for every cocharacter `ψ` of
`D(X)` and every unit `u` of the ring of values of `n`. -/
theorem ConjugatesBy.mul_pointsHom_cocharacter [Bialgebra R H] {π : H →ₐc[R] MonoidAlgebra R X}
    {n : WithConv (H →ₐ[R] B)} (hn : π.ConjugatesBy n w) (ψ : X →* Multiplicative ℤ) (u : Bˣ) :
    n * Cocharacter.pointsHom B (π.cocharacter ψ) u =
      Cocharacter.pointsHom B (π.cocharacter (ψ.comp w)) u * n := by
  rw [pointsHom_cocharacter, pointsHom_cocharacter, hn.mul_mapDomain, pointsMap_cocharPoints]

/-- If `n` acts on `D(X)` through `w`, then `n ψ(T) = (ψ ∘ w)(T) n` for every cocharacter `ψ` of
`D(X)` and the generic point `T` of `𝔾ₘ`. If `G` is a group, this says that `n` conjugates `ψ` to
`ψ ∘ w`. -/
theorem ConjugatesBy.constPoint_mul_genericPoint [Bialgebra R H] {π : H →ₐc[R] MonoidAlgebra R X}
    {n : WithConv (H →ₐ[R] B)} (hn : π.ConjugatesBy n w)
    (ψ : X →* Multiplicative ℤ) :
    Cocharacter.constPoint B n * Cocharacter.genericPoint B (π.cocharacter ψ) =
      Cocharacter.genericPoint B (π.cocharacter (ψ.comp w)) * Cocharacter.constPoint B n := by
  rw [Cocharacter.genericPoint_eq_pointsHom, Cocharacter.genericPoint_eq_pointsHom,
    Cocharacter.constPoint_apply, ← AlgHom.mapValue_apply,
    (hn.mapValue _).mul_pointsHom_cocharacter]

/-- If `G` is a group and a rational point `g` acts on `D(X)` through `w`, then `g` conjugates the
cocharacter `ψ` of `D(X)` to `ψ ∘ w`. -/
theorem ConjugatesBy.conjCocharacter_cocharacter [HopfAlgebra R H] {π : H →ₐc[R] MonoidAlgebra R X}
    {g : WithConv (H →ₐ[R] R)} (hg : π.ConjugatesBy g w) (ψ : X →* Multiplicative ℤ) :
    (π.cocharacter ψ).conjCocharacter g = π.cocharacter (ψ.comp w) :=
  Cocharacter.genericPoint_injective <| by
    rw [genericPoint_self_conjCocharacter, mul_inv_eq_iff_eq_mul, hg.constPoint_mul_genericPoint]

/-- If `G` is a group, then a point that acts on `D(X)` through `w` centralizes every cocharacter
`ψ` of `D(X)` with `ψ ∘ w = ψ`. -/
theorem ConjugatesBy.mem_levi [HopfAlgebra R H] {π : H →ₐc[R] MonoidAlgebra R X}
    {n : WithConv (H →ₐ[R] B)} (hn : π.ConjugatesBy n w) {ψ : X →* Multiplicative ℤ}
    (hψ : ψ.comp w = ψ) : n ∈ Cocharacter.levi B (π.cocharacter ψ) := by
  have h := hn.constPoint_mul_genericPoint ψ
  rw [hψ] at h
  rw [Cocharacter.mem_levi_iff, Cocharacter.conjugate_apply, mul_inv_eq_iff_eq_mul]
  exact h.symm

/-- If `G` is a group, then two points that act on `D(X)` through the same automorphism differ by a
point that centralizes every cocharacter of `D(X)`. -/
theorem ConjugatesBy.mul_inv_mem_levi [HopfAlgebra R H] {π : H →ₐc[R] MonoidAlgebra R X}
    {n m : WithConv (H →ₐ[R] B)} {w : X ≃* X} (hn : π.ConjugatesBy n w.toMonoidHom)
    (hm : π.ConjugatesBy m w.toMonoidHom) (ψ : X →* Multiplicative ℤ) :
    n * m⁻¹ ∈ Cocharacter.levi B (π.cocharacter ψ) :=
  (hn.mul hm.inv).mem_levi (MonoidHom.ext fun x ↦ by simp)

end BialgHom
