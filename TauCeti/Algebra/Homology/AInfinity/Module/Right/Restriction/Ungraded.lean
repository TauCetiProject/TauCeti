/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded

/-!
# Restriction of ungraded `A∞` right modules along algebra homomorphisms

Let `e : A →ₐ[R] A'` be a homomorphism of algebras intertwining linear maps `d` on `A` and `d'` on
`A'`, `d' ∘ e = e ∘ d`, as for a homomorphism of ungraded differential algebras. An ungraded `A∞`
right module `M` over `(A', d')` (`TauCeti.UngradedAInfinityRightModule`) restricts to an ungraded
`A∞` right module over `(A, d)` with the operations `m_{n+1}(m, e a₁, …, e aₙ)`
(`TauCeti.UngradedAInfinityRightModule.restrictScalars`). Its relation of length `n` on
`a₁, …, aₙ` is the relation of `M` on `e a₁, …, e aₙ`: `e` carries the inputs `d aₗ` of the
differential terms to `d' (e aₗ)` and the products `aₗ aₗ₊₁` of the product terms to
`e aₗ e aₗ₊₁`.

This is the ungraded counterpart of the restriction of graded `A∞` right modules along `A∞`
morphisms (`TauCeti.AInfinityRightModule.restrictScalars`), for a strict morphism. It is used to
read a right module over the double opposite `Aᵐᵒᵖᵐᵒᵖ` as a right module over `A`, through
`AlgEquiv.opOp`.

## Main definitions

* `TauCeti.UngradedAInfinityRightModule.restrictScalars`: the restriction of an ungraded `A∞`
  right module along an algebra homomorphism intertwining the differentials.
-/

public section

open Finset

namespace TauCeti

namespace UngradedAInfinityRightModule

variable {R A A' M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring A'] [Algebra R A']
  [AddCommGroup M] [Module R M] {d : A →ₗ[R] A} {d' : A' →ₗ[R] A'}
  (Mm : UngradedAInfinityRightModule d' M) (e : A →ₐ[R] A')

/-- **Restriction of scalars.** An ungraded `A∞` right module `M` over `(A', d')` is an ungraded
`A∞` right module over `(A, d)` with the operations `m_{n+1}(m, e a₁, …, e aₙ)`, for an algebra
homomorphism `e : A →ₐ[R] A'` with `d' ∘ e = e ∘ d`. -/
noncomputable def restrictScalars (he : ∀ a, d' (e a) = e (d a)) :
    UngradedAInfinityRightModule d M where
  act n := (Mm.act n).compLinearMap fun _ => e.toLinearMap
  stasheff n a m := by
    -- Each term of the relation on `a` is the corresponding term of the relation of `M` on `e ∘ a`.
    have hcomp : ungradedStasheffComp (fun n => (Mm.act n).compLinearMap fun _ => e.toLinearMap) n
        a m = ungradedStasheffComp Mm.act n (e ∘ a) m := by
      simp only [ungradedStasheffComp_def, MultilinearMap.compLinearMap_apply,
        AlgHom.toLinearMap_apply, Function.comp_apply]
    have hdiff : ungradedStasheffDiff (fun n => (Mm.act n).compLinearMap fun _ => e.toLinearMap) d
        n a = ungradedStasheffDiff Mm.act d' n (e ∘ a) := by
      simp only [ungradedStasheffDiff_def, MultilinearMap.compLinearMap_apply,
        AlgHom.toLinearMap_apply]
      refine sum_congr rfl fun l _ => ?_
      rw [← Function.comp_def e, Function.comp_update, Function.comp_apply, he]
    have hmul : ungradedStasheffMul (fun n => (Mm.act n).compLinearMap fun _ => e.toLinearMap) n
        a = ungradedStasheffMul Mm.act n (e ∘ a) := by
      cases n with
      | zero => simp
      | succ n =>
        simp only [ungradedStasheffMul_succ, MultilinearMap.compLinearMap_apply,
          AlgHom.toLinearMap_apply]
        refine sum_congr rfl fun l _ => ?_
        rw [← Function.comp_def e, Fin.comp_contractNth _ _ (map_mul e)]
    rw [hcomp, hdiff, hmul]
    exact Mm.stasheff n (e ∘ a) m

/-- The operation `m_{n+1}(·, a₁, …, aₙ)` of the restriction is the operation
`m_{n+1}(·, e a₁, …, e aₙ)` of `M`. -/
@[simp]
theorem restrictScalars_act (he : ∀ a, d' (e a) = e (d a)) (n : ℕ) (a : Fin n → A) :
    (Mm.restrictScalars e he).act n a = Mm.act n fun l => e (a l) :=
  (rfl)

end UngradedAInfinityRightModule

end TauCeti
