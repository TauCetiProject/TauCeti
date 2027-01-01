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

## Main results

* `TauCeti.ungradedStasheffDiff_compLinearMap`, `TauCeti.ungradedStasheffMul_compLinearMap`: the
  differential and product terms of the relations of a family read along an algebra homomorphism.
* `LinearMap.conj_opLinearEquiv_apply_eq_zero_iff`: the map `op ∘ d ∘ unop` induced on `Aᵐᵒᵖ`
  vanishes at `b` exactly when `d` vanishes at `unop b`.
* `LinearMap.conj_conj_opLinearEquiv_opOp`: `AlgEquiv.opOp` intertwines a differential of `A` with
  the one it induces on `Aᵐᵒᵖᵐᵒᵖ`.
* `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.restrictScalars`: the restriction of a
  strictly unital module is strictly unital.
-/

public section

open Finset MulOpposite

namespace TauCeti

section Terms

variable {R A A' V : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring A'] [Algebra R A']
  [AddCommGroup V] [Module R V]
  (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A') V) (e : A →ₐ[R] A')

/-- The differential terms of a family of multilinear maps read along an algebra homomorphism `e`
intertwining `d` and `d'` are those of the family on the images of the inputs. -/
theorem ungradedStasheffDiff_compLinearMap {d : A →ₗ[R] A} {d' : A' →ₗ[R] A'}
    (he : ∀ a, d' (e a) = e (d a)) (n : ℕ) (a : Fin n → A) :
    ungradedStasheffDiff (fun n => (F n).compLinearMap fun _ => e.toLinearMap) d n a =
      ungradedStasheffDiff F d' n fun l => e (a l) := by
  simp only [ungradedStasheffDiff_def, MultilinearMap.compLinearMap_apply,
    AlgHom.toLinearMap_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [← Function.comp_def e, Function.comp_update, ← Function.comp_def e, he]

/-- The product terms of a family of multilinear maps read along an algebra homomorphism `e` are
those of the family on the images of the inputs. -/
theorem ungradedStasheffMul_compLinearMap (n : ℕ) (a : Fin n → A) :
    ungradedStasheffMul (fun n => (F n).compLinearMap fun _ => e.toLinearMap) n a =
      ungradedStasheffMul F n fun l => e (a l) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [ungradedStasheffMul_succ, MultilinearMap.compLinearMap_apply,
      AlgHom.toLinearMap_apply]
    refine sum_congr rfl fun l _ => ?_
    rw [← Function.comp_def e, Fin.comp_contractNth _ _ (map_mul e), ← Function.comp_def e]

end Terms

/-- The map `op ∘ d ∘ unop` induced by `d` on `Aᵐᵒᵖ` vanishes at `b` exactly when `d` vanishes at
`unop b`. For instance, elements of `Aᵐᵒᵖ` are cycles for the induced differential exactly when
their unopposed elements are cycles for `d`. -/
theorem _root_.LinearMap.conj_opLinearEquiv_apply_eq_zero_iff {R A : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] (d : A →ₗ[R] A) {b : Aᵐᵒᵖ} :
    (opLinearEquiv R).conj d b = 0 ↔ d (unop b) = 0 := by
  simp [LinearEquiv.conj_apply_apply]

/-- The differential `op ∘ (op ∘ d ∘ unop) ∘ unop` of `Aᵐᵒᵖᵐᵒᵖ` is `d` read through
`AlgEquiv.opOp`: a right module over the double opposite of `(A, d)` restricts along
`AlgEquiv.opOp` to a right module over `(A, d)`. -/
theorem _root_.LinearMap.conj_conj_opLinearEquiv_opOp {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (d : A →ₗ[R] A) (a : A) :
    (opLinearEquiv R).conj ((opLinearEquiv R).conj d) ((AlgEquiv.opOp R A).toAlgHom a) =
      (AlgEquiv.opOp R A).toAlgHom (d a) := by
  simp only [LinearEquiv.conj_apply_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.opOp_apply,
    coe_opLinearEquiv_symm, coe_opLinearEquiv, unop_op]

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
        a m = ungradedStasheffComp Mm.act n (fun l => e (a l)) m := by
      simp only [ungradedStasheffComp_def, MultilinearMap.compLinearMap_apply,
        AlgHom.toLinearMap_apply]
    rw [hcomp, ungradedStasheffDiff_compLinearMap Mm.act e he, ungradedStasheffMul_compLinearMap]
    exact Mm.stasheff n (fun l => e (a l)) m

/-- The operation `m_{n+1}(·, a₁, …, aₙ)` of the restriction is the operation
`m_{n+1}(·, e a₁, …, e aₙ)` of `M`. -/
@[simp]
theorem restrictScalars_act (he : ∀ a, d' (e a) = e (d a)) (n : ℕ) (a : Fin n → A) :
    (Mm.restrictScalars e he).act n a = Mm.act n fun l => e (a l) :=
  (rfl)

/-- The restriction along `e` of a module strictly unital for the images `e (ι s)` is strictly
unital for `ι`. -/
theorem IsStrictlyUnital.restrictScalars {Mm : UngradedAInfinityRightModule d' M}
    {e : A →ₐ[R] A'} {S : Type*} {ι : S → A} (hMm : Mm.IsStrictlyUnital fun s => e (ι s))
    (he : ∀ a, d' (e a) = e (d a)) : (Mm.restrictScalars e he).IsStrictlyUnital ι :=
  (isStrictlyUnital_iff _).2 fun n hn a i s hi => by
    rw [restrictScalars_act]
    exact hMm.act_eq_zero hn (i := i) (s := s) (by rw [hi])

end UngradedAInfinityRightModule

end TauCeti
