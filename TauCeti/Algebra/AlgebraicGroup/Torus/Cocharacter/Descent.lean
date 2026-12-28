/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.Bialgebra.GroupLike.Descent

/-!
# Descent of cocharacters of split groups of multiplicative type

Let `H` be the coordinate ring of a split group of multiplicative type over a domain `R`, such as a
split torus: it is spanned by its group-like elements, the characters of the group. Extending the
base to `K` with connected spectrum creates no new characters, so it creates no new cocharacters
either: every cocharacter over `K` is the base change of a cocharacter over `R`.

## Main results

* `BialgHom.exists_baseChangeCocharacter_eq`: the descent of cocharacters.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
-/

public section

open TauCeti
open scoped TensorProduct

namespace BialgHom

/-- **Cocharacters of a split group of multiplicative type descend**: over a domain `R`, every
cocharacter of the base change to an extension with connected spectrum is the base change of a
cocharacter over `R`. -/
theorem exists_baseChangeCocharacter_eq {R K H : Type*} [CommRing R] [IsDomain R] [CommRing K]
    [Algebra R K] [ConnectedSpace (PrimeSpectrum K)] [CommRing H] [Bialgebra R H]
    [Module.IsTorsionFree R H]
    (hH : Submodule.span R (Set.range (GroupLike.val (R := R) (A := H))) = ⊤)
    (l : K ⊗[R] H →ₐc[K] LaurentPolynomial K) :
    ∃ l₀ : H →ₐc[R] LaurentPolynomial R, l₀.baseChangeCocharacter K = l := by
  let e := AddMonoidAlgebra.scalarTensorBialgEquiv R K (G := ℤ)
  -- The Laurent polynomials are spanned by the powers of the coordinate, which are group-like.
  have hspan : Submodule.span R (Set.range
      (GroupLike.val (R := R) (A := LaurentPolynomial R))) = ⊤ :=
    top_unique ((AddMonoidAlgebra.span_isGroupLikeElem (R := R) (A := R) (G := ℤ)).ge.trans
      (Submodule.span_mono fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩))
  obtain ⟨g, hg⟩ := exists_tensorProductMap_eq_of_span_groupLike_eq_top hH hspan
    (e.symm.toBialgHom.comp l)
  refine ⟨g, coe_toAlgHom_injective (Algebra.TensorProduct.ext' fun s x ↦ ?_)⟩
  simpa [e] using congrArg e (DFunLike.congr_fun hg (s ⊗ₜ x))

end BialgHom
