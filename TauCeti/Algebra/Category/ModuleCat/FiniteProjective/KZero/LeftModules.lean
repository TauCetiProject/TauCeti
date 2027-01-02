/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KGroup.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Map

/-!
# Scalar extension on `K₀` of left and of right modules

Let `f : R →+* S` be a homomorphism of rings, not necessarily commutative. Extension of scalars
along `f` acts on three versions of the projective `K₀` of a ring:

* on the group `TauCeti.KZero` of finitely generated projective right modules, by `KZero.map f`;
* on the Grothendieck group `K₀(proj R)` of the exact category of finitely generated projective left
  modules, by `f.finiteProjectiveModulesK0Extend`;
* on Quillen's group `TauCeti.AlgebraicKGroup R 0`, by `AlgebraicKGroup.map f 0`.

All three groups are the group completion of the monoid `V(R)` of idempotent matrices, and the three
homomorphisms are the one which applies `f` to the entries of a matrix. So they are injective,
surjective or bijective together, and a result proved for one of them holds for the others.

## Main definitions

* `TauCeti.IdempotentMonoid.exactK0Equiv`: the isomorphism of the group completion of `V(R)` with
  the Grothendieck group `K₀(proj R)` of the exact category of finitely generated projective left
  modules.

## Main results

* `TauCeti.IdempotentMonoid.exactK0Equiv_of_mk`: this isomorphism sends the class of an idempotent
  matrix `e` to the class of `Rⁿe`.
* `TauCeti.IdempotentMonoid.map_comp_exactK0Equiv`: the isomorphism is natural in `R`.
* `RingHom.finiteProjectiveModulesK0Extend_injective_iff`,
  `RingHom.finiteProjectiveModulesK0Extend_surjective_iff`,
  `RingHom.finiteProjectiveModulesK0Extend_bijective_iff`: the comparison of left and right modules.
* `TauCeti.AlgebraicKGroup.map_zero_injective_iff`,
  `TauCeti.AlgebraicKGroup.map_zero_surjective_iff`,
  `TauCeti.AlgebraicKGroup.map_zero_bijective_iff`: the comparison with Quillen's `K₀`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Chapter II, §2.
* J. Rosenberg, *Algebraic K-Theory and Its Applications*, §1.2.
-/

public section

open CategoryTheory TauCeti TauCeti.ExactStructure Algebra

universe u

variable {R S : Type u} [Ring R] [Ring S] (f : R →+* S)

namespace TauCeti.IdempotentMonoid

/-- **The Grothendieck group of finitely generated projective left modules is the group completion
of the idempotent monoid.** This is `TauCeti.IdempotentMonoid.splitK0Equiv` for the exact structure
in place of direct sums. The class of an idempotent matrix `e` goes to the class of the image `Rⁿe`
of its action on row vectors (`TauCeti.IdempotentMonoid.exactK0Equiv_of_mk`). -/
noncomputable def exactK0Equiv (R : Type u) [Ring R] :
    GrothendieckAddGroup (IdempotentMonoid R) ≃+
      ExactK0.{u} (finiteProjectiveModulesExactStructure R) :=
  (splitK0Equiv R).trans (ExactK0.fromSplitEquiv.{u}
    (finiteProjectiveModulesExactStructure_nonempty_splitting_of_conflation R))

/-- The comparison with the exact Grothendieck group factors through the split one. -/
@[simp]
theorem exactK0Equiv_apply (x : GrothendieckAddGroup (IdempotentMonoid R)) :
    exactK0Equiv R x = ExactK0.fromSplit.{u} _ (splitK0Equiv R x) := by
  rw [exactK0Equiv, AddEquiv.trans_apply, ExactK0.fromSplitEquiv_apply]

/-- The isomorphism `TauCeti.IdempotentMonoid.exactK0Equiv` sends the class of an idempotent
matrix `e` to the class of any module isomorphic to the image `Rⁿe` of its action on row vectors. -/
theorem exactK0Equiv_of_mk {ι : Type*} [Fintype ι] {e : Matrix ι ι R} (he : IsIdempotentElem e)
    (X : (finiteProjectiveModules R).FullSubcategory)
    (θ : X.obj ≃ₗ[R] LinearMap.range e.vecMulLinear) :
    exactK0Equiv R (GrothendieckAddGroup.of (mk e he)) = ExactK0.of.{u} X := by
  rw [exactK0Equiv_apply, splitK0Equiv_of_mk he X θ, ExactK0.fromSplit_of]

/-- **Naturality of `exactK0Equiv` under scalar extension.** -/
theorem map_comp_exactK0Equiv :
    f.finiteProjectiveModulesK0Extend.comp (exactK0Equiv R).toAddMonoidHom =
      (exactK0Equiv S).toAddMonoidHom.comp
        (GrothendieckAddGroup.map (map f.toNonUnitalRingHom)) := by
  ext x
  have h₁ := DFunLike.congr_fun f.finiteProjectiveModulesK0Extend_comp_fromSplit (splitK0Equiv R x)
  have h₂ := DFunLike.congr_fun (map_comp_splitK0Equiv f) x
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at h₁ h₂ ⊢
  rw [exactK0Equiv_apply, exactK0Equiv_apply, h₁, h₂]

end TauCeti.IdempotentMonoid

namespace RingHom

/-- `K₀(proj R) → K₀(proj S)` is injective on classes of left modules exactly when it is on classes
of right modules. -/
theorem finiteProjectiveModulesK0Extend_injective_iff :
    Function.Injective f.finiteProjectiveModulesK0Extend ↔ Function.Injective (KZero.map f) := by
  have h := congrArg DFunLike.coe (IdempotentMonoid.map_comp_exactK0Equiv f)
  simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom] at h
  rw [← EquivLike.injective_comp (IdempotentMonoid.exactK0Equiv R), h, EquivLike.comp_injective,
    KZero.map_injective_iff]

/-- `K₀(proj R) → K₀(proj S)` is surjective on classes of left modules exactly when it is on classes
of right modules. -/
theorem finiteProjectiveModulesK0Extend_surjective_iff :
    Function.Surjective f.finiteProjectiveModulesK0Extend ↔ Function.Surjective (KZero.map f) := by
  have h := congrArg DFunLike.coe (IdempotentMonoid.map_comp_exactK0Equiv f)
  simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom] at h
  rw [← EquivLike.surjective_comp (IdempotentMonoid.exactK0Equiv R), h, EquivLike.comp_surjective,
    KZero.map_surjective_iff]

/-- `K₀(proj R) → K₀(proj S)` is bijective on classes of left modules exactly when it is on classes
of right modules. -/
theorem finiteProjectiveModulesK0Extend_bijective_iff :
    Function.Bijective f.finiteProjectiveModulesK0Extend ↔ Function.Bijective (KZero.map f) :=
  and_congr f.finiteProjectiveModulesK0Extend_injective_iff
    f.finiteProjectiveModulesK0Extend_surjective_iff

end RingHom

namespace TauCeti.AlgebraicKGroup

private theorem map_zero_comp_exactK0MulEquiv :
    map f 0 ∘ SmallKGroup.exactK0MulEquiv.{u} (finiteProjectiveModulesExactStructure R) =
      SmallKGroup.exactK0MulEquiv.{u} (finiteProjectiveModulesExactStructure S) ∘
        AddMonoidHom.toMultiplicative f.finiteProjectiveModulesK0Extend := by
  ext x
  rw [Function.comp_apply, Function.comp_apply, AddMonoidHom.coe_toMultiplicative,
    Function.comp_apply, Function.comp_apply, ← map_exactK0MulEquiv, ofAdd_toAdd]

/-- The homomorphism of Quillen's `K₀` induced by `f : R →+* S` is injective exactly when
`K₀(R) → K₀(S)` is injective on classes of projective modules. -/
theorem map_zero_injective_iff :
    Function.Injective (map f 0) ↔ Function.Injective (KZero.map f) := by
  rw [← EquivLike.injective_comp (SmallKGroup.exactK0MulEquiv.{u} _), map_zero_comp_exactK0MulEquiv,
    EquivLike.comp_injective, AddMonoidHom.coe_toMultiplicative, EquivLike.comp_injective,
    EquivLike.injective_comp, f.finiteProjectiveModulesK0Extend_injective_iff]

/-- The homomorphism of Quillen's `K₀` induced by `f : R →+* S` is surjective exactly when
`K₀(R) → K₀(S)` is surjective on classes of projective modules. -/
theorem map_zero_surjective_iff :
    Function.Surjective (map f 0) ↔ Function.Surjective (KZero.map f) := by
  rw [← EquivLike.surjective_comp (SmallKGroup.exactK0MulEquiv.{u} _),
    map_zero_comp_exactK0MulEquiv, EquivLike.comp_surjective, AddMonoidHom.coe_toMultiplicative,
    EquivLike.comp_surjective, EquivLike.surjective_comp,
    f.finiteProjectiveModulesK0Extend_surjective_iff]

/-- The homomorphism of Quillen's `K₀` induced by `f : R →+* S` is bijective exactly when
`K₀(R) → K₀(S)` is bijective on classes of projective modules. -/
theorem map_zero_bijective_iff :
    Function.Bijective (map f 0) ↔ Function.Bijective (KZero.map f) :=
  and_congr (map_zero_injective_iff f) (map_zero_surjective_iff f)

end TauCeti.AlgebraicKGroup
