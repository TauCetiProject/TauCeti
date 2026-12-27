/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Classification
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Basic
public import TauCeti.CategoryTheory.Idempotents.FunctorExtension
public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Basic
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Basic
public import TauCeti.CategoryTheory.Preadditive.Mat.EssentiallySmall
import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.PolynomialRing

/-!
# The fusion ring of the generic Temperley–Lieb category

Let `δ` be a loop value in a local ring `R` for which every quantum integer `[k]` with `k > 0` is
invertible. The additive and idempotent envelope `Karoubi (Mat_ (TLCat R δ))` has the split simple
family `X_0, X_1, …` of the Jones–Wenzl objects (`TauCeti.TLCat.genericJonesWenzl`), where `X_0` is
the tensor unit and `X_(n+1) ⊗ X_1 ≅ X_n ⊞ X_(n+2)`. So its split Grothendieck ring is the
polynomial ring `ℤ[X]`, where `X` is the class of `X_1`, and the class of `X_n` is the rescaled
Chebyshev polynomial of the second kind `Polynomial.Chebyshev.S ℤ n`. The ring does not depend on
`R` or `δ`.

Over a field the family consists of the simple objects
(`TauCeti.TLCat.simple_iff_existsUnique_iso_genericJonesWenzl`), and this is the fusion ring of the
category.

## Main definitions

* `TauCeti.TLCat.genericJonesWenzlZeroIso`: `X_0` is isomorphic to the tensor unit.
* `TauCeti.TLCat.fusionRingEquiv`: the ring isomorphism with `ℤ[X]`.

## Main results

* `TauCeti.TLCat.fusionRingEquiv_of_genericJonesWenzl`: it sends the class of `X_n` to
  `Polynomial.Chebyshev.S ℤ n`.
* `TauCeti.TLCat.fusionRingEquiv_symm_apply`: its inverse evaluates a polynomial at the class of
  `X_1`.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §4.
-/

public section

open CategoryTheory Idempotents Limits MonoidalCategory Polynomial

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R}

/-- The Jones–Wenzl object `X_0` is isomorphic to the tensor unit of the envelope. -/
noncomputable def genericJonesWenzlZeroIso (h : ∀ k : ℕ, 0 < k → IsUnit (qInt R δ k)) :
    genericJonesWenzl h 0 ≅ 𝟙_ (Karoubi (Mat_ (TLCat R δ))) :=
  (Karoubi.toEnvelope (TLCat R δ)).mapIso (eqToIso (jonesWenzlObj_zero _)) ≪≫
    (Functor.Monoidal.εIso (Karoubi.toEnvelope (TLCat R δ))).symm

variable [IsLocalRing R]

/-- **The fusion ring of the generic Temperley–Lieb category is `ℤ[X]`**: over a local ring in which
`[k]` is a unit for every `k > 0`, the split Grothendieck ring of the additive and idempotent
envelope is a polynomial ring in the class of `X_1`
(`TauCeti.TLCat.fusionRingEquiv_symm_apply`). -/
noncomputable def fusionRingEquiv (h : ∀ k : ℕ, 0 < k → IsUnit (qInt R δ k)) :
    SplitK0.{u} (Karoubi (Mat_ (TLCat R δ))) ≃+* ℤ[X] :=
  (isSplitSimpleFamily_genericJonesWenzl h).splitK0EquivPolynomial ⟨genericJonesWenzlZeroIso h⟩
    fun n ↦ ⟨clebschGordanIso n fun k hk ↦ h k (Finset.mem_Icc.1 hk).1⟩

/-- The class of the Jones–Wenzl object `X_n` is the rescaled Chebyshev polynomial `S_n`. -/
@[simp]
theorem fusionRingEquiv_of_genericJonesWenzl (h : ∀ k : ℕ, 0 < k → IsUnit (qInt R δ k)) (n : ℕ) :
    fusionRingEquiv h (SplitK0.of (genericJonesWenzl h n)) = Chebyshev.S ℤ n :=
  IsSplitSimpleFamily.splitK0EquivPolynomial_of _ _ _ n

/-- The inverse isomorphism evaluates a polynomial at the class of `X_1`. -/
@[simp]
theorem fusionRingEquiv_symm_apply (h : ∀ k : ℕ, 0 < k → IsUnit (qInt R δ k)) (p : ℤ[X]) :
    (fusionRingEquiv h).symm p =
      aeval (SplitK0.of (genericJonesWenzl h 1) : SplitK0.{u} (Karoubi (Mat_ (TLCat R δ)))) p :=
  IsSplitSimpleFamily.splitK0EquivPolynomial_symm_apply _ _ _ p

end TauCeti.TLCat
