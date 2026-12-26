/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.LinearAlgebra.Prod
import TauCeti.Data.Finsupp.Sum

/-!
# Linear maps on finitely supported functions on disjoint unions

`Finsupp.sumFinsuppLEquivProdFinsupp_mapDomain_inl` and
`Finsupp.sumFinsuppLEquivProdFinsupp_mapDomain_inr`: splitting a function on `α ⊕ β` into its two
halves sends the pushforward along an inclusion to a pair with one half zero.

`Finsupp.sumMapEnd f g` is the endomorphism of `α ⊕ β →₀ M` acting by `f` on the left summand and
by `g` on the right one, the conjugate of `LinearMap.prodMap f g` by the splitting
`Finsupp.sumFinsuppLEquivProdFinsupp`. It is the value at `(f, g)` of the ring homomorphism
`Finsupp.sumMapEndRingHom`, so it preserves commuting pairs (`Finsupp.commute_sumMapEnd`), and
relabelling both summands conjugates it into the endomorphism built from the conjugated
operators (`Finsupp.conj_sumMapEnd`). Its halves are described by
`Finsupp.sumFinsuppLEquivProdFinsupp_sumMapEnd`, and those of a relabelling of both summands by
`Finsupp.sumFinsuppLEquivProdFinsupp_domLCongr_sumCongr`.
-/

public section

namespace Finsupp

variable {R M α β : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The halves of the pushforward of `a` into the left summand are `a` and `0`. -/
theorem sumFinsuppLEquivProdFinsupp_mapDomain_inl (a : α →₀ M) :
    sumFinsuppLEquivProdFinsupp R (a.mapDomain Sum.inl) = (a, (0 : β →₀ M)) := by
  refine (LinearEquiv.eq_symm_apply _).1 ?_
  ext (u | v) <;> simp [mapDomain_inl_eq_sumElim]

/-- The halves of the pushforward of `b` into the right summand are `0` and `b`. -/
theorem sumFinsuppLEquivProdFinsupp_mapDomain_inr (b : β →₀ M) :
    sumFinsuppLEquivProdFinsupp R (b.mapDomain Sum.inr) = ((0 : α →₀ M), b) := by
  refine (LinearEquiv.eq_symm_apply _).1 ?_
  ext (u | v) <;> simp [mapDomain_inr_eq_sumElim]

/-- The ring homomorphism sending a pair of endomorphisms of `α →₀ M` and `β →₀ M` to the
endomorphism of `α ⊕ β →₀ M` acting by the first on the left summand and by the second on the
right one. -/
noncomputable def sumMapEndRingHom :
    Module.End R (α →₀ M) × Module.End R (β →₀ M) →+* Module.End R (α ⊕ β →₀ M) :=
  (sumFinsuppLEquivProdFinsupp R).symm.conjRingEquiv.toRingHom.comp
    (LinearMap.prodMapRingHom R _ _)

/-- The endomorphism of `α ⊕ β →₀ M` acting by `f` on the left summand and by `g` on the right
one. -/
noncomputable def sumMapEnd (f : Module.End R (α →₀ M)) (g : Module.End R (β →₀ M)) :
    Module.End R (α ⊕ β →₀ M) :=
  sumMapEndRingHom (f, g)

/-- `Finsupp.sumMapEndRingHom` evaluated at a pair is `Finsupp.sumMapEnd`. -/
@[simp] theorem sumMapEndRingHom_apply (fg : Module.End R (α →₀ M) × Module.End R (β →₀ M)) :
    sumMapEndRingHom fg = sumMapEnd fg.1 fg.2 :=
  (rfl)

/-- Splitting `sumMapEnd f g x` into its halves gives the images under `f` and `g` of the halves
of `x`. -/
theorem sumFinsuppLEquivProdFinsupp_sumMapEnd (f : Module.End R (α →₀ M))
    (g : Module.End R (β →₀ M)) (x : α ⊕ β →₀ M) :
    sumFinsuppLEquivProdFinsupp R (sumMapEnd f g x) =
      (f (sumFinsuppLEquivProdFinsupp R x).1, g (sumFinsuppLEquivProdFinsupp R x).2) := by
  simp [sumMapEnd, sumMapEndRingHom]

/-- On the left summand, `sumMapEnd f g` acts by `f`. -/
@[simp] theorem sumMapEnd_mapDomain_inl (f : Module.End R (α →₀ M)) (g : Module.End R (β →₀ M))
    (x : α →₀ M) : sumMapEnd f g (x.mapDomain Sum.inl) = (f x).mapDomain Sum.inl := by
  refine (sumFinsuppLEquivProdFinsupp R).injective ?_
  simp only [sumFinsuppLEquivProdFinsupp_sumMapEnd, sumFinsuppLEquivProdFinsupp_mapDomain_inl,
    map_zero]

/-- On the right summand, `sumMapEnd f g` acts by `g`. -/
@[simp] theorem sumMapEnd_mapDomain_inr (f : Module.End R (α →₀ M)) (g : Module.End R (β →₀ M))
    (x : β →₀ M) : sumMapEnd f g (x.mapDomain Sum.inr) = (g x).mapDomain Sum.inr := by
  refine (sumFinsuppLEquivProdFinsupp R).injective ?_
  simp only [sumFinsuppLEquivProdFinsupp_sumMapEnd, sumFinsuppLEquivProdFinsupp_mapDomain_inr,
    map_zero]

/-- Commuting endomorphisms of the two summands give commuting endomorphisms of the sum. -/
theorem commute_sumMapEnd {f f' : Module.End R (α →₀ M)} {g g' : Module.End R (β →₀ M)}
    (hf : Commute f f') (hg : Commute g g') : Commute (sumMapEnd f g) (sumMapEnd f' g') :=
  (Commute.prod (x := (f, g)) (y := (f', g')) hf hg).map sumMapEndRingHom

/-- Relabelling the two summands by `σ` and `τ` relabels the two halves by `σ` and `τ`. -/
theorem sumFinsuppLEquivProdFinsupp_domLCongr_sumCongr {α' β' : Type*} (σ : α ≃ α') (τ : β ≃ β')
    (x : α ⊕ β →₀ M) :
    sumFinsuppLEquivProdFinsupp R (Finsupp.domLCongr (R := R) (σ.sumCongr τ) x) =
      (Finsupp.domLCongr (R := R) σ (sumFinsuppLEquivProdFinsupp R x).1,
        Finsupp.domLCongr (R := R) τ (sumFinsuppLEquivProdFinsupp R x).2) := by
  ext a <;> simp

section CommSemiring

variable {R : Type*} [CommSemiring R] [Module R M]

/-- Relabelling the two summands by `σ` and `τ` conjugates `sumMapEnd f g` into the endomorphism
built from the conjugates of `f` by `σ` and of `g` by `τ`. -/
theorem conj_sumMapEnd {α' β' : Type*} (σ : α ≃ α') (τ : β ≃ β') (f : Module.End R (α →₀ M))
    (g : Module.End R (β →₀ M)) :
    (Finsupp.domLCongr (R := R) (σ.sumCongr τ)).conj (sumMapEnd f g) =
      sumMapEnd ((Finsupp.domLCongr σ).conj f) ((Finsupp.domLCongr τ).conj g) := by
  refine LinearMap.ext fun x => (sumFinsuppLEquivProdFinsupp R).injective ?_
  simp only [LinearEquiv.conj_apply_apply, sumFinsuppLEquivProdFinsupp_domLCongr_sumCongr,
    sumFinsuppLEquivProdFinsupp_sumMapEnd, Finsupp.domLCongr_symm, Equiv.sumCongr_symm]

end CommSemiring

end Finsupp
