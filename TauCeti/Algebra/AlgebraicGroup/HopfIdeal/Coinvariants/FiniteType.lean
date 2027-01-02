/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient

/-!
# Finite generation of normal coinvariants

For a normal closed subgroup `N` of an affine group `G` of finite type over a field, the
functions on `G` invariant under `N` form a finite-type Hopf algebra, and the corresponding
affine quotient projection is faithfully flat and finitely presented. Neither `G` nor `N` needs
to be reduced, and the field need not be perfect. Faithful flatness needs no finiteness
hypothesis on `G`.

These statements concern the actual coinvariant algebra, rather than a chosen finite-type
subalgebra of it. Identifying the kernel of this projection with the original normal subgroup
is a separate assertion, required to identify the quotient with the fppf quotient by that subgroup.

## Main declarations

* `TauCeti.HopfIdeal.IsNormal.finiteType_coinvariants`: the coinvariants are of finite type.
* `TauCeti.FiniteTypeCommHopfAlgCat.coinvariants`: they are the coordinate algebra of `G ⧸ N` as a
  finite-type commutative Hopf algebra.
* `TauCeti.CommHopfAlgCat.faithfullyFlat_coinvariantsι` and
  `TauCeti.CommHopfAlgCat.finitePresentation_coinvariantsι`: the projection `G → G ⧸ N` is
  faithfully flat and finitely presented.

## References

* M. Takeuchi, *A correspondence between Hopf ideals and sub-Hopf algebras*, Manuscripta Math.
  **7** (1972), 251–270, Theorem 3.1 and Corollary 3.11.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §16.3.
* J. S. Milne, *Algebraic Groups* (2017), §5.c.
-/

public section

namespace TauCeti

universe u

noncomputable section

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {I : HopfIdeal k H}

namespace HopfIdeal.IsNormal

/-- The coinvariants of a normal closed subgroup of a finite-type affine group over a field are
finitely generated as an algebra. Neither the group nor the subgroup needs to be reduced. -/
theorem finiteType_coinvariants [Algebra.FiniteType k H] (hI : I.IsNormal) :
    Algebra.FiniteType k I.coinvariants :=
  _root_.CommHopfAlgCat.finiteType_of_injective (CommHopfAlgCat.coinvariantsι hI)
    (CommHopfAlgCat.hopfSubalgebraι_injective hI.isHopfSubalgebra_coinvariants)

end HopfIdeal.IsNormal

/-- The coordinate algebra of the quotient `G ⧸ N` of a finite-type affine group over a field by the
normal closed subgroup `N` cut out by `I`, as a finite-type commutative Hopf algebra. -/
abbrev FiniteTypeCommHopfAlgCat.coinvariants {G : FiniteTypeCommHopfAlgCat.{u, u} k}
    {I : HopfIdeal k G} (hI : I.IsNormal) : FiniteTypeCommHopfAlgCat.{u, u} k :=
  letI := hI.isHopfSubalgebra_coinvariants.hopfAlgebra
  ⟨CommHopfAlgCat.coinvariants hI,
    (finiteTypeCommHopfAlgProperty_iff _).mpr hI.finiteType_coinvariants⟩

namespace CommHopfAlgCat

/-- The affine quotient projection defined by normal coinvariants is faithfully flat, for every
affine group over a field. -/
theorem faithfullyFlat_coinvariantsι (hI : I.IsNormal) :
    (coinvariantsι hI).hom.toAlgHom.toRingHom.FaithfullyFlat :=
  (coinvariantsι hI).faithfullyFlat_of_injective
    (hopfSubalgebraι_injective hI.isHopfSubalgebra_coinvariants)

/-- The normal affine quotient projection of a finite-type affine group over a field is finitely
presented. -/
theorem finitePresentation_coinvariantsι [Algebra.FiniteType k H] (hI : I.IsNormal) :
    (coinvariantsι hI).hom.toAlgHom.toRingHom.FinitePresentation := by
  rw [toRingHom_hopfSubalgebraι]
  exact hI.isHopfSubalgebra_coinvariants.finitePresentation_val

end CommHopfAlgCat

end

end TauCeti
