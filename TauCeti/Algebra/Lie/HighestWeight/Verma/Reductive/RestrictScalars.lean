/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Verma.Reductive
public import TauCeti.Algebra.Lie.Reductive.Enveloping.CentralWeight

/-!
# The irreducible quotient of a reductive Verma module as a restriction of scalars

Let `L` be a finite-dimensional reductive Lie algebra over a field `K` of characteristic zero. The
irreducible quotient `L(ζ, lam) = TauCeti.ReductiveIrreducibleQuotient b ζ lam` of the Verma module
of weight `(ζ, lam)` is the irreducible quotient `L(lam)` of the derived ideal with the centre
acting through `ζ`. As a `U(L)`-module it is therefore `L(lam)` with scalars restricted along
`TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ : U(L) → U([L, L])`.

## Main definitions

* `TauCeti.reductiveIrreducibleQuotientIso`: the isomorphism of `U(L)`-modules, with its values
  `TauCeti.reductiveIrreducibleQuotientIso_hom_apply` and
  `TauCeti.reductiveIrreducibleQuotientIso_inv_apply`.

## References

* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §§1.2–1.3.
* S. Orlik and M. Strauch, *On Jordan–Hölder series of some locally analytic representations*,
  J. Amer. Math. Soc. 28 (2015), §2.5.
-/

public section

namespace TauCeti

open CategoryTheory LieAlgebra _root_.LieModule Module TauCeti.UniversalEnvelopingAlgebra

universe u v

variable {K : Type u} [Field K] [CharZero K] {L : Type v} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasCentralRadical K L]
  {H : LieSubalgebra K (derivedSeries K L 1)} [H.IsCartanSubalgebra]
  [IsTriangularizable K H (derivedSeries K L 1)]
  (b : (IsKilling.rootSystem H).Base) (ζ : Dual K (center K L)) (lam : Dual K H)

local notation "UL" => _root_.UniversalEnvelopingAlgebra K L
local notation "UD" => _root_.UniversalEnvelopingAlgebra K (derivedSeries K L 1)

/-- **The irreducible quotient `L(ζ, lam)` is the irreducible quotient `L(lam)` of the derived ideal
with scalars restricted along `TauCeti.UniversalEnvelopingAlgebra.centralWeightHom ζ`**, for the
canonical `U(L)`-module structure of `L(ζ, lam)`. -/
noncomputable def reductiveIrreducibleQuotientIso :
    letI := asModule K L (ReductiveIrreducibleQuotient b ζ lam)
    (ModuleCat.restrictScalars.{max u v} (centralWeightHom K L ζ : UL →+* UD)).obj
        (ModuleCat.of UD (irreducibleQuotient b lam)) ≅
      ModuleCat.of UL (ReductiveIrreducibleQuotient b ζ lam) :=
  WithCentralWeight.restrictScalarsIso ζ (asModule_ι_smul K _ _)

/-- `TauCeti.reductiveIrreducibleQuotientIso` is `TauCeti.WithCentralWeight.of`. -/
@[simp]
theorem reductiveIrreducibleQuotientIso_hom_apply (m : irreducibleQuotient b lam) :
    letI := asModule K L (ReductiveIrreducibleQuotient b ζ lam)
    (reductiveIrreducibleQuotientIso b ζ lam).hom m = WithCentralWeight.of ζ m := by
  rw [reductiveIrreducibleQuotientIso]
  exact WithCentralWeight.restrictScalarsIso_hom_apply ζ _ m

/-- The inverse of `TauCeti.reductiveIrreducibleQuotientIso` is the inverse of
`TauCeti.WithCentralWeight.of`. -/
@[simp]
theorem reductiveIrreducibleQuotientIso_inv_apply (m : ReductiveIrreducibleQuotient b ζ lam) :
    letI := asModule K L (ReductiveIrreducibleQuotient b ζ lam)
    (reductiveIrreducibleQuotientIso b ζ lam).inv m = (WithCentralWeight.of ζ).symm m := by
  rw [reductiveIrreducibleQuotientIso]
  exact WithCentralWeight.restrictScalarsIso_inv_apply ζ _ m

end TauCeti
