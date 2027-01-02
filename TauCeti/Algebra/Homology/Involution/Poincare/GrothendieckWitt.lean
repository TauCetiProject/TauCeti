/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.Poincare.WittGroup.Basic
public import TauCeti.Algebra.Module.Involution.GrothendieckWitt.KZero

/-!
# From the Grothendieck–Witt group to the zeroth short symmetric L-group

Let `J` be a module with involution on `M` over a ring `R`. A nonsingular symmetric form on a
finitely generated projective module is a zero-dimensional symmetric Poincaré complex, and isometric
forms are cobordant. This gives a homomorphism from the symmetric Grothendieck–Witt group to
Ranicki's short symmetric L-group, `GW₀(R; M) → L^short_0(R; M)`. For invertible `J` the sequence

`K₀(R)_{C₂} → GW₀(R; M) → L^short_0(R; M) → 0`

is exact, where the first map sends the class of `P` to that of the hyperbolic form `H(P)` and `C₂`
acts on `K₀(R)` by the duality `[P] ↦ [Hom_R(P, M)]`. It is the end of the long exact sequence of
homotopy groups of the fibre sequence relating algebraic K-theory, classical Grothendieck–Witt
theory and L-theory.

## Main definitions

* `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup.toShortSymmetricLGroup`: the
  homomorphism `GW₀(R; M) → L^short_0(R; M)`.

## Main results

In the namespace `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup`:

* `toShortSymmetricLGroup_surjective`: every class in `L^short_0(R; M)` is the class of a form.
* `exact_hyperbolicCoinvariantsHom_toShortSymmetricLGroup`: exactness at `GW₀(R; M)`.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Theorem 1.
-/

public section

noncomputable section

universe u v

namespace TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup

variable {R : Type u} [Ring R]

section

variable {M : Type v} [AddCommGroup M] [Module R M] {J : ModuleWithInvolution R M}

variable (J) in
/-- The homomorphism `GW₀(R; M) → L^short_0(R; M)` which sends the class of a form to the class of
its zero-dimensional Poincaré complex. It factors through the symmetric Witt group. -/
def toShortSymmetricLGroup : J.SymmetricGrothendieckWittGroup →+ J.ShortSymmetricLGroup 0 :=
  (SymmetricWittGroup.toShortSymmetricLGroup J).comp (toSymmetricWittGroup J)

/-- The homomorphism to the short symmetric L-group is the composite of the quotient map to the
symmetric Witt group with the comparison homomorphism of the latter. -/
theorem toShortSymmetricLGroup_apply (x : J.SymmetricGrothendieckWittGroup) :
    toShortSymmetricLGroup J x =
      SymmetricWittGroup.toShortSymmetricLGroup J (toSymmetricWittGroup J x) :=
  (rfl)

/-- The homomorphism to the short symmetric L-group sends the class of a form to the class of its
Poincaré complex. -/
@[simp]
theorem toShortSymmetricLGroup_mk (X : J.NonsingularSymmetricForm) :
    toShortSymmetricLGroup J (mk X) = .mk X.toPoincareComplex := by
  rw [toShortSymmetricLGroup_apply, toSymmetricWittGroup_mk,
    SymmetricWittGroup.toShortSymmetricLGroup_mk]

/-- If the second action of `J` identifies `R` with `End_R(M)`, every class in `L^short_0(R; M)` is
the class of a form. -/
theorem toShortSymmetricLGroup_surjective (h : Function.Bijective J.secondAction) :
    Function.Surjective (toShortSymmetricLGroup J) :=
  (SymmetricWittGroup.toShortSymmetricLGroup_surjective h).comp (toSymmetricWittGroup_surjective J)

end

variable {M : Type u} [AddCommGroup M] [Module R M] {J : ModuleWithInvolution R M}

/-- **The sequence** `K₀(R)_{C₂} → GW₀(R; M) → L^short_0(R; M)` **is exact** for an invertible
coefficient. Its second map is surjective by `toShortSymmetricLGroup_surjective`. -/
theorem exact_hyperbolicCoinvariantsHom_toShortSymmetricLGroup (hJ : J.IsInvertible) :
    Function.Exact (hyperbolicCoinvariantsHom hJ) (toShortSymmetricLGroup J) :=
  (exact_hyperbolicCoinvariantsHom_toSymmetricWittGroup hJ).comp_injective _
    (SymmetricWittGroup.toShortSymmetricLGroup_injective hJ)
    (map_zero (SymmetricWittGroup.toShortSymmetricLGroup J))

end TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup
