/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TropicalVertex.Pairing.Basic
public import TauCeti.LinearAlgebra.Dual.FiniteIndex

/-!
# Tropical pairings from finite-index lattice embeddings

An injective finite-index map of tangent groups transports rational-module-valued characters by
its inverse dual (`AddMonoidHom.rationalDualEquiv`). Together with a compatible positive degree
map, this gives a tropical pairing on any chosen character submodule, retaining the given cutoff
modulus. In the identity-projection case, the degree map itself is the tangent map.

The existing `TropicalPairing.gradedLieHom` and `GradedLieHom.completedMap` then transport
positive logarithmic fields and completed tropical vertex group elements along the embedding.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/Lie/Logarithmic/Pairing/FiniteIndex.lean` at commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.

## References

* M. Gross and B. Siebert, *From real affine geometry to complex geometry*,
  Ann. of Math. 174 (2011), arXiv:0712.2387v2.
* M. Gross, R. Pandharipande, and B. Siebert, *The tropical vertex*,
  Duke Math. J. 153 (2010), arXiv:0902.0779.
* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(ii), arXiv:1503.06183v5.
-/

public section

noncomputable section

namespace TauCeti.TropicalPairing

section Pairing

variable {R Γ Λ Γ' Λ' : Type*} [CommSemiring R] [Module ℚ R]
  [AddCommMonoid Γ] [AddCommGroup Λ] [AddCommMonoid Γ'] [AddCommGroup Λ']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}

/-- A finite-index tangent embedding gives a tropical pairing by extending characters through its
rational inverse dual. Compatibility is needed only on allowed degrees; the positive degree map
supplies the cutoff modulus. -/
def ofFiniteIndex (T : PositiveDegreeMap d e) (t : Λ →+ Λ')
    (ht : Function.Injective t) [t.range.FiniteIndex]
    (hρ : ∀ n ∈ d.monoid, ρ' (T n) = t (ρ n)) (U : Submodule R (Λ →+ R)) :
    TropicalPairing d e ρ ρ' U where
  degreeMap := T
  characterMap := (t.rationalDualEquiv (S := R) ht).toLinearMap.comp U.subtype
  eval_eq m n hn := by simp [hρ n hn]

/-- The finite-index pairing retains the chosen positive degree map and cutoff modulus. -/
@[simp]
theorem ofFiniteIndex_degreeMap (T : PositiveDegreeMap d e) (t : Λ →+ Λ')
    (ht : Function.Injective t) [t.range.FiniteIndex]
    (hρ : ∀ n ∈ d.monoid, ρ' (T n) = t (ρ n)) (U : Submodule R (Λ →+ R)) :
    (ofFiniteIndex T t ht hρ U).degreeMap = T := (rfl)

/-- The character map of `ofFiniteIndex` extends characters via `AddMonoidHom.rationalDualEquiv`. -/
@[simp]
theorem ofFiniteIndex_characterMap (T : PositiveDegreeMap d e) (t : Λ →+ Λ')
    (ht : Function.Injective t) [t.range.FiniteIndex]
    (hρ : ∀ n ∈ d.monoid, ρ' (T n) = t (ρ n)) (U : Submodule R (Λ →+ R)) (m : U) :
    (ofFiniteIndex T t ht hρ U).characterMap m = t.rationalDualEquiv (S := R) ht m.val := (rfl)

/-- The inverse dual is injective on the selected character submodule. -/
theorem ofFiniteIndex_characterMap_injective (T : PositiveDegreeMap d e) (t : Λ →+ Λ')
    (ht : Function.Injective t) [t.range.FiniteIndex]
    (hρ : ∀ n ∈ d.monoid, ρ' (T n) = t (ρ n)) (U : Submodule R (Λ →+ R)) :
    Function.Injective (ofFiniteIndex T t ht hρ U).characterMap :=
  (t.rationalDualEquiv (R := R) (S := R) ht).injective.comp U.subtype_injective

end Pairing

section IdentityProjection

variable {R N N' : Type*} [CommSemiring R] [Module ℚ R]
  [AddCommGroup N] [AddCommGroup N'] {d : PositiveDegrees N} {e : PositiveDegrees N'}

/-- For identity spatial projections, an injective positive degree map with finite-index image
is a tropical pairing with its rational inverse dual. -/
def ofFiniteIndexDegreeMap (T : PositiveDegreeMap d e) (hT : Function.Injective T)
    [T.toAddMonoidHom.range.FiniteIndex] (U : Submodule R (N →+ R)) :
    TropicalPairing d e (AddMonoidHom.id N) (AddMonoidHom.id N') U :=
  ofFiniteIndex T T.toAddMonoidHom hT (fun _ _ ↦ rfl) U

/-- The degree map of `ofFiniteIndexDegreeMap` is the given positive degree map. -/
@[simp]
theorem ofFiniteIndexDegreeMap_degreeMap (T : PositiveDegreeMap d e) (hT : Function.Injective T)
    [T.toAddMonoidHom.range.FiniteIndex] (U : Submodule R (N →+ R)) :
    (ofFiniteIndexDegreeMap T hT U).degreeMap = T := (rfl)

/-- The character map of `ofFiniteIndexDegreeMap` is the rational inverse dual of the degree
map. -/
@[simp]
theorem ofFiniteIndexDegreeMap_characterMap (T : PositiveDegreeMap d e) (hT : Function.Injective T)
    [T.toAddMonoidHom.range.FiniteIndex] (U : Submodule R (N →+ R)) (m : U) :
    (ofFiniteIndexDegreeMap T hT U).characterMap m =
      T.toAddMonoidHom.rationalDualEquiv (S := R) hT m.val := (rfl)

/-- The character map of `ofFiniteIndexDegreeMap` is injective. -/
theorem ofFiniteIndexDegreeMap_characterMap_injective (T : PositiveDegreeMap d e)
    (hT : Function.Injective T) [T.toAddMonoidHom.range.FiniteIndex]
    (U : Submodule R (N →+ R)) :
    Function.Injective (ofFiniteIndexDegreeMap T hT U).characterMap :=
  ofFiniteIndex_characterMap_injective T T.toAddMonoidHom hT (fun _ _ ↦ rfl) U

end IdentityProjection

end TauCeti.TropicalPairing
