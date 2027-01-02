/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Dagger
public import TauCeti.Algebra.TemperleyLieb.Category.MarkovTrace
public import TauCeti.Algebra.TemperleyLieb.Category.Pivotal.Spherical
public import TauCeti.Algebra.TemperleyLieb.Trace.Radical
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Negligible
import TauCeti.Algebra.TemperleyLieb.Category.Adjoint

/-!
# The negligible ideal of the Temperley–Lieb category

A morphism `f : X ⟶ Y` of the linear Temperley–Lieb category `TL(R, δ)` is *negligible* when
`f ≫ g` has Markov trace zero for every `g : Y ⟶ X`. Since `TL(R, δ)` is spherical, the
negligible morphisms form a tensor ideal, `TauCeti.TLCat.negligibleIdeal R δ`, over every
commutative ring `R` and for every loop value `δ`.

On the endomorphisms of `n` strands the negligible morphisms are the radical of the trace form
`(x, y) ↦ tr̂(x * y)` of the diagram algebra (`TauCeti.TLAlg.asHom_mem_negligibleIdeal_iff`).
Under the comparison map `TauCeti.TemperleyLieb.toTLAlg`, the isomorphism underlying the
presentation `TauCeti.TemperleyLieb.presentedTLEquiv`, this radical is the trace radical of any
Markov trace on the presented algebra
(`TauCeti.TemperleyLieb.IsMarkovTrace.map_traceRadical_toTLAlg`,
`TauCeti.TemperleyLieb.IsMarkovTrace.asHom_toTLAlg_mem_negligibleIdeal_iff`). So the quotient of the
presented algebra by its trace radical, the Jones quotient when `δ` is admissible, is the
endomorphism algebra of `n` strands in the quotient category
(`TauCeti.TemperleyLieb.IsMarkovTrace.quotientNegligibleEquiv`).

The negligible Jones–Wenzl projections, and the negligible ideal over a field, are determined in
`TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Negligible`.

## Main definitions

* `TauCeti.TLCat.negligibleIdeal`: the negligible tensor ideal of `TL(R, δ)`.
* `TauCeti.TemperleyLieb.IsMarkovTrace.quotientNegligibleEquiv`: the trace-radical quotient of the
  presented algebra on `n` strands is the endomorphism algebra of `n` strands modulo negligible
  morphisms.

## Main results

* `TauCeti.TLCat.mem_negligibleIdeal_iff`: negligibility in terms of the Markov trace.
* `TauCeti.TLCat.dagger_mem_negligibleIdeal_iff`: vertical reflection preserves negligibility.
* `TauCeti.TemperleyLieb.IsMarkovTrace.asHom_toTLAlg_mem_negligibleIdeal_iff`: the negligible
  endomorphisms of `n` strands are the trace radical of the presented algebra.

## References

* F. M. Goodman and H. Wenzl, *Ideals in the Temperley Lieb category*, arXiv:math/0206301, §1.3.
* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, Lemma 5.2.2.
* D. Penneys, *Unitary Quantum Symmetries Lite*, Chapter 4, Section 4.5.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u

namespace TLCat

section CommRing

variable (R : Type u) [CommRing R] (δ : R)

/-- The **negligible ideal** of the linear Temperley–Lieb category: the morphisms `f : X ⟶ Y`
such that `f ≫ g` has trace zero for every `g : Y ⟶ X`. It is a tensor ideal because the category
is spherical. -/
noncomputable def negligibleIdeal : MonoidalIdeal (TLCat R δ) :=
  TauCeti.negligibleIdeal (leftNegligibleIdeal_eq_rightNegligibleIdeal (TLCat R δ))

variable {R δ}

/-- The underlying morphism ideal of `negligibleIdeal R δ` is the ideal of left negligible
morphisms of the pivotal category. -/
@[simp]
theorem negligibleIdeal_toMorphismIdeal :
    (negligibleIdeal R δ).toMorphismIdeal = leftNegligibleIdeal (TLCat R δ) :=
  TauCeti.negligibleIdeal_toMorphismIdeal _

/-- The morphisms of `negligibleIdeal R δ` are the left negligible morphisms of the pivotal
category. -/
theorem mem_negligibleIdeal_iff_isLeftNegligible {X Y : TLCat R δ} {f : X ⟶ Y} :
    f ∈ (negligibleIdeal R δ).hom X Y ↔ IsLeftNegligible f := by
  rw [negligibleIdeal, mem_negligibleIdeal_hom]

/-- A morphism `f : X ⟶ Y` is negligible exactly when `f ≫ g` has Markov trace zero for every
`g : Y ⟶ X`. -/
theorem mem_negligibleIdeal_iff {X Y : TLCat R δ} {f : X ⟶ Y} :
    f ∈ (negligibleIdeal R δ).hom X Y ↔
      ∀ g : Y ⟶ X, TLAlg.trace R δ X.as (End.of (f ≫ g)) = 0 := by
  rw [mem_negligibleIdeal_iff_isLeftNegligible, isLeftNegligible_iff]
  exact forall_congr' fun g ↦ by rw [← trace_eq_leftTrace, trace_eq_smul, smul_id_eq_zero_iff]

/-- Vertical reflection preserves negligibility. -/
theorem dagger_mem_negligibleIdeal_iff {X Y : TLCat R δ} {f : X ⟶ Y} :
    dagger f ∈ (negligibleIdeal R δ).hom Y X ↔ f ∈ (negligibleIdeal R δ).hom X Y := by
  suffices h : ∀ {X Y : TLCat R δ} {f : X ⟶ Y}, f ∈ (negligibleIdeal R δ).hom X Y →
      dagger f ∈ (negligibleIdeal R δ).hom Y X from ⟨fun hf ↦ by simpa using h hf, h⟩
  intro X Y f hf
  rw [mem_negligibleIdeal_iff]
  intro g
  -- Vertical reflection preserves the Markov trace.
  have h := mem_negligibleIdeal_iff.1 ((negligibleIdeal R δ).comp_mem_left (dagger g) hf) (𝟙 _)
  rwa [Category.comp_id, ← TLAlg.trace_star, ← End.of_dagger, dagger_comp, dagger_dagger] at h

/-- Vertical reflection preserves negligibility. This is `dagger_mem_negligibleIdeal_iff` in the
form to which `simp` rewrites it. -/
@[simp]
theorem isLeftNegligible_verticalReflectHom_iff {n m : ℕ} {f : (of n : TLCat R δ) ⟶ of m} :
    IsLeftNegligible (verticalReflectHom n m f) ↔ IsLeftNegligible f := by
  rw [← dagger_eq_verticalReflectHom, ← mem_negligibleIdeal_iff_isLeftNegligible,
    dagger_mem_negligibleIdeal_iff, mem_negligibleIdeal_iff_isLeftNegligible]

/-- Over a nontrivial ring the negligible ideal is not everything: the identity of the unit object
is not zero. -/
theorem negligibleIdeal_ne_top [Nontrivial R] : negligibleIdeal R δ ≠ ⊤ :=
  (negligibleIdeal_eq_top_iff _).not.2 fun h ↦
    one_ne_zero (smul_id_eq_zero_iff.1 ((one_smul R (𝟙 (𝟙_ (TLCat R δ)))).trans h))

end CommRing

end TLCat

namespace TLAlg

variable {R : Type u} [CommRing R] {δ : R}

/-- An element of the diagram algebra on `n` strands is negligible exactly when it lies in the
radical of the trace form `(x, y) ↦ tr̂(x * y)`. -/
theorem asHom_mem_negligibleIdeal_iff {n : ℕ} {x : TLAlg R δ n} :
    x.asHom ∈ (TLCat.negligibleIdeal R δ).hom (TLCat.of n) (TLCat.of n) ↔
      x ∈ (trace R δ n).traceRadical trace_mul_comm := by
  rw [TLCat.mem_negligibleIdeal_iff, LinearMap.mem_traceRadical]
  -- `End.of (x.asHom ≫ g) = End.of g * x`, and the trace is cyclic.
  refine ⟨fun h y ↦ ?_, fun h g ↦ ?_⟩
  · simpa [End.of_comp, trace_mul_comm (End.of y.asHom)] using h y.asHom
  · simpa [End.of_comp, trace_mul_comm x] using h (End.of g)

end TLAlg

namespace TemperleyLieb.IsMarkovTrace

variable {R : Type u} [CommRing R] {δ : R} {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
  (htr : IsMarkovTrace R δ tr)

include htr in
/-- The trace radical of a Markov trace on the presented algebra is the pullback along `toTLAlg` of
the radical of the trace form of the diagram algebra. -/
theorem comap_traceRadical_toTLAlg (n : ℕ) :
    Ideal.comap (toTLAlg R δ n) ((TLAlg.trace R δ n).traceRadical TLAlg.trace_mul_comm) =
      htr.traceRadical n :=
  LinearMap.comap_traceRadical_of_surjective (htr.map_mul_comm n) TLAlg.trace_mul_comm _
    (LinearMap.ext htr.trace_toTLAlg) (toTLAlg_surjective R δ n)

include htr in
/-- The presentation of the diagram algebra carries the trace radical of a Markov trace onto the
radical of the trace form of the diagram algebra. -/
theorem map_traceRadical_toTLAlg (n : ℕ) :
    Ideal.map (toTLAlg R δ n) (htr.traceRadical n) =
      (TLAlg.trace R δ n).traceRadical TLAlg.trace_mul_comm := by
  rw [← htr.comap_traceRadical_toTLAlg n]
  exact Ideal.map_comap_of_surjective _ (toTLAlg_surjective R δ n) _

include htr in
/-- **The trace radical is the negligible ideal.** An element of the presented algebra on `n`
strands lies in the trace radical of a Markov trace exactly when its diagram is a negligible
endomorphism of `n` strands. -/
theorem asHom_toTLAlg_mem_negligibleIdeal_iff {n : ℕ} {x : TemperleyLieb R δ n} :
    (toTLAlg R δ n x).asHom ∈ (TLCat.negligibleIdeal R δ).hom (TLCat.of n) (TLCat.of n) ↔
      x ∈ htr.traceRadical n := by
  rw [TLAlg.asHom_mem_negligibleIdeal_iff, ← htr.comap_traceRadical_toTLAlg n, Ideal.mem_comap,
    RingHom.coe_coe]

/-- The algebra map from the presented algebra on `n` strands to the endomorphisms of `n` strands
modulo negligible morphisms. Its kernel is the trace radical. -/
private noncomputable def toEndNegligible (n : ℕ) :
    TemperleyLieb R δ n →ₐ[R]
      End ((toMonoidalQuotient (TLCat.negligibleIdeal R δ)).obj (TLCat.of n)) :=
  ((toMonoidalQuotient (TLCat.negligibleIdeal R δ)).mapEndAlgHom R (TLCat.of n)).comp
    (toTLAlg R δ n)

private theorem toEndNegligible_surjective (n : ℕ) :
    Function.Surjective (toEndNegligible (R := R) (δ := δ) n) :=
  ((Functor.mapEndAlgHom_surjective_iff _ R _).2
    (toMonoidalQuotient _).map_surjective).comp (toTLAlg_surjective R δ n)

private theorem ker_toEndNegligible (n : ℕ) :
    RingHom.ker (toEndNegligible (R := R) (δ := δ) n : TemperleyLieb R δ n →+*
      End ((toMonoidalQuotient (TLCat.negligibleIdeal R δ)).obj (TLCat.of n))) =
        htr.traceRadical n := by
  ext x
  rw [RingHom.mem_ker, ← htr.asHom_toTLAlg_mem_negligibleIdeal_iff,
    ← MorphismIdeal.quotientFunctor_map_eq_zero_iff, End.ext_iff]
  simp [toEndNegligible]

/-- **The Jones quotient is the negligible quotient.** For a Markov trace on the presented
Temperley–Lieb algebras, the quotient of the algebra on `n` strands by the trace radical is
isomorphic, as an algebra, to the endomorphism algebra of `n` strands in the quotient of the
Temperley–Lieb category by its negligible ideal. -/
noncomputable def quotientNegligibleEquiv (n : ℕ) :
    htr.Quotient n ≃ₐ[R]
      End ((toMonoidalQuotient (TLCat.negligibleIdeal R δ)).obj (TLCat.of n)) :=
  (Ideal.quotientEquivAlgOfEq R (htr.ker_toEndNegligible n).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (toEndNegligible_surjective n))

/-- The isomorphism `quotientNegligibleEquiv` sends the class of `x` to the class of its diagram. -/
@[simp]
theorem quotientNegligibleEquiv_mk {n : ℕ} (x : TemperleyLieb R δ n) :
    htr.quotientNegligibleEquiv n (Ideal.Quotient.mk _ x) =
      End.of ((toMonoidalQuotient (TLCat.negligibleIdeal R δ)).map (toTLAlg R δ n x).asHom) := by
  rw [quotientNegligibleEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]
  exact End.ext (by simp [toEndNegligible])

end TemperleyLieb.IsMarkovTrace

end TauCeti
