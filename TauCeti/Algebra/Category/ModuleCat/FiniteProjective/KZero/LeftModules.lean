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

## Main results

* `TauCeti.KZero.map_injective_iff`, `TauCeti.KZero.map_surjective_iff`: in terms of the group
  completions of `V(R)` and `V(S)`.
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

namespace TauCeti.KZero

/-- In the description of `K₀` as the group completion of the monoid `V` of idempotent matrices,
`K₀(f)` is the group completion of `V(f)`. -/
private theorem coe_map_comp_kZeroEquiv :
    map f ∘ IdempotentMonoid.kZeroEquiv R = IdempotentMonoid.kZeroEquiv S ∘
      GrothendieckAddGroup.lift
        (GrothendieckAddGroup.of.comp (IdempotentMonoid.map f.toNonUnitalRingHom)) := by
  rw [map_eq_splitK0Map]
  exact congrArg DFunLike.coe (IdempotentMonoid.map_comp_kZeroEquiv f)

/-- `K₀(R) → K₀(S)` is injective exactly when the homomorphism of group completions of `V(R)` and
`V(S)` is. -/
theorem map_injective_iff :
    Function.Injective (map f) ↔ Function.Injective (GrothendieckAddGroup.lift
      (GrothendieckAddGroup.of.comp (IdempotentMonoid.map f.toNonUnitalRingHom))) := by
  rw [← EquivLike.injective_comp (IdempotentMonoid.kZeroEquiv R), coe_map_comp_kZeroEquiv,
    EquivLike.comp_injective]

/-- `K₀(R) → K₀(S)` is surjective exactly when the homomorphism of group completions of `V(R)` and
`V(S)` is. -/
theorem map_surjective_iff :
    Function.Surjective (map f) ↔ Function.Surjective (GrothendieckAddGroup.lift
      (GrothendieckAddGroup.of.comp (IdempotentMonoid.map f.toNonUnitalRingHom))) := by
  rw [← EquivLike.surjective_comp (IdempotentMonoid.kZeroEquiv R), coe_map_comp_kZeroEquiv,
    EquivLike.comp_surjective]

end TauCeti.KZero

namespace RingHom

/-- The comparison of the group completion of `V(R)` with the exact Grothendieck group of finitely
generated projective left modules. -/
private noncomputable def exactK0Equiv (R : Type u) [Ring R] :
    GrothendieckAddGroup (IdempotentMonoid R) ≃+
      ExactK0.{u} (finiteProjectiveModulesExactStructure R) :=
  (IdempotentMonoid.splitK0Equiv R).trans (ExactK0.fromSplitEquiv.{u}
    (finiteProjectiveModulesExactStructure_nonempty_splitting_of_conflation R))

private theorem finiteProjectiveModulesK0Extend_comp_exactK0Equiv :
    f.finiteProjectiveModulesK0Extend ∘ exactK0Equiv R = exactK0Equiv S ∘
      GrothendieckAddGroup.lift
        (GrothendieckAddGroup.of.comp (IdempotentMonoid.map f.toNonUnitalRingHom)) := by
  ext x
  have h₁ := DFunLike.congr_fun f.finiteProjectiveModulesK0Extend_comp_fromSplit
    (IdempotentMonoid.splitK0Equiv R x)
  have h₂ := DFunLike.congr_fun (IdempotentMonoid.map_comp_splitK0Equiv f) x
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at h₁ h₂
  simp only [Function.comp_apply, exactK0Equiv, AddEquiv.trans_apply, ExactK0.fromSplitEquiv_apply]
  rw [h₁, h₂]

/-- `K₀(proj R) → K₀(proj S)` is injective on classes of left modules exactly when it is on classes
of right modules. -/
theorem finiteProjectiveModulesK0Extend_injective_iff :
    Function.Injective f.finiteProjectiveModulesK0Extend ↔ Function.Injective (KZero.map f) := by
  rw [← EquivLike.injective_comp (exactK0Equiv R),
    finiteProjectiveModulesK0Extend_comp_exactK0Equiv, EquivLike.comp_injective,
    KZero.map_injective_iff]

/-- `K₀(proj R) → K₀(proj S)` is surjective on classes of left modules exactly when it is on classes
of right modules. -/
theorem finiteProjectiveModulesK0Extend_surjective_iff :
    Function.Surjective f.finiteProjectiveModulesK0Extend ↔ Function.Surjective (KZero.map f) := by
  rw [← EquivLike.surjective_comp (exactK0Equiv R),
    finiteProjectiveModulesK0Extend_comp_exactK0Equiv, EquivLike.comp_surjective,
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
        AddMonoidHom.toMultiplicative f.finiteProjectiveModulesK0Extend :=
  funext fun x ↦ map_exactK0MulEquiv f x.toAdd

/-- The homomorphism of Quillen's `K₀` induced by `f : R →+* S` is injective exactly when
`K₀(R) → K₀(S)` is injective on classes of projective modules. -/
theorem map_zero_injective_iff :
    Function.Injective (map f 0) ↔ Function.Injective (KZero.map f) := by
  rw [← EquivLike.injective_comp (SmallKGroup.exactK0MulEquiv.{u} _), map_zero_comp_exactK0MulEquiv,
    EquivLike.comp_injective, ← f.finiteProjectiveModulesK0Extend_injective_iff]
  -- `AddMonoidHom.toMultiplicative` does not change the underlying function.
  exact Iff.rfl

/-- The homomorphism of Quillen's `K₀` induced by `f : R →+* S` is surjective exactly when
`K₀(R) → K₀(S)` is surjective on classes of projective modules. -/
theorem map_zero_surjective_iff :
    Function.Surjective (map f 0) ↔ Function.Surjective (KZero.map f) := by
  rw [← EquivLike.surjective_comp (SmallKGroup.exactK0MulEquiv.{u} _),
    map_zero_comp_exactK0MulEquiv, EquivLike.comp_surjective,
    ← f.finiteProjectiveModulesK0Extend_surjective_iff]
  -- `AddMonoidHom.toMultiplicative` does not change the underlying function.
  exact Iff.rfl

/-- The homomorphism of Quillen's `K₀` induced by `f : R →+* S` is bijective exactly when
`K₀(R) → K₀(S)` is bijective on classes of projective modules. -/
theorem map_zero_bijective_iff :
    Function.Bijective (map f 0) ↔ Function.Bijective (KZero.map f) :=
  and_congr (map_zero_injective_iff f) (map_zero_surjective_iff f)

end TauCeti.AlgebraicKGroup
