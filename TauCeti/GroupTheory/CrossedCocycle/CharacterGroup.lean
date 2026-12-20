/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.Group.Action.End
public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import TauCeti.GroupTheory.PresentedGroup

/-!
# Crossed cocycles with values in a diagonalizable group

Let a monoid `Γ` act by automorphisms on a commutative group `M`, and let `D(M)` be the
diagonalizable group with character group `M`, whose points in a commutative algebra `R` are the
homomorphisms `M →* Rˣ`. (The construction uses only that `M` is a monoid.) The monoid `Γ` acts on
these points by `(γ • χ)(m) = χ(γ⁻¹ • m)`, where `γ⁻¹ •` is the inverse of the automorphism `γ •`
(`MonoidHom.dualAction`). This file shows that the functor of crossed cocycles of `Γ` with values in
`D(M)` is corepresented by the group algebra `k[X]` of an explicit commutative group `X`. So its
scheme is the underlying scheme of `D(X)`. The statement is a natural bijection of sets: this file
defines no group structure on the crossed cocycles.

A crossed cocycle `c` is a family of values `c(γ)(m)` that is multiplicative in `m` and satisfies
`c(γδ)(m) = c(γ)(m) * c(δ)(γ⁻¹ • m)`. These conditions are linear, so they present a commutative
group `X` with generators `(γ, m)`. The crossed cocycles with values in `Hom(M, A)` are the
homomorphisms `X →* A`, and the group algebra `k[X]` corepresents the crossed cocycles with values
in `D(M)`.

The group algebra `k[X]` is a free module over `k`, for every `k` and every `Γ`. Let `M` be the
cocharacter group of a torus, so that `D(M)` is the dual torus, and let `Γ` be a discrete model of
the Weil group: a discretization of the quotient by an open subgroup of the wild inertia. Then
`k[X]` is the coordinate ring of the scheme of the crossed cocycles of this discrete group. The
comparison with continuous `ℓ`-adic parameters is a separate statement with further hypotheses.
After this comparison, `k[X]` describes only the piece of the parameters that are trivial on the
chosen open subgroup, and not the full scheme of Langlands parameters. This file does not prove it.

For a group `Γ` and the trivial action on `M = ℤ`, the group `X` is the abelianization of `Γ`.

## Main declarations

* `TauCeti.CrossedCocycle.CharacterGroup`: the character group `X`.
* `TauCeti.CrossedCocycle.CharacterGroup.universal`: the universal crossed cocycle.
* `TauCeti.CrossedCocycle.CharacterGroup.homEquiv`: the universal property of `X`.
* `TauCeti.CrossedCocycle.CharacterGroup.algHomEquiv`: the group algebra of `X` corepresents the
  crossed cocycles.
* `TauCeti.CrossedCocycle.CharacterGroup.abelianizationEquiv`: the trivial action on `ℤ`.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §1.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Theorem VIII.1.3.
-/

public section

namespace TauCeti.CrossedCocycle

variable {Γ M A B : Type*} [Monoid Γ] [MulOneClass M] [CommGroup A] [CommGroup B]

variable (β : Γ →* MulAut M)

/-- The relations between the symbols `(γ, m)` that say that they are multiplicative in `m` and
satisfy the crossed cocycle identity in `γ`. -/
private inductive CharacterRel : FreeGroup (Γ × M) → Prop
  | mul (γ : Γ) (m n : M) : CharacterRel
      (FreeGroup.of (γ, m * n) * (FreeGroup.of (γ, m) * FreeGroup.of (γ, n))⁻¹)
  | cocycle (γ δ : Γ) (m : M) : CharacterRel
      (FreeGroup.of (γ * δ, m) * (FreeGroup.of (γ, m) * FreeGroup.of (δ, (β γ).symm m))⁻¹)

/-- **The character group of the crossed cocycles with values in a diagonalizable group.** It is the
commutative group with generators `(γ, m)`, which are multiplicative in `m` and satisfy the crossed
cocycle identity in `γ`. -/
def CharacterGroup : Type _ :=
  Group.Abelianization (PresentedGroup {w | CharacterRel β w})

@[no_expose] instance : CommGroup (CharacterGroup β) :=
  inferInstanceAs (CommGroup (Group.Abelianization _))

namespace CharacterGroup

/-- The projection from the presented group to its abelianization, with values in the type
`CharacterGroup β`. -/
private def of : PresentedGroup {w | CharacterRel β w} →* CharacterGroup β :=
  Group.Abelianization.of

private theorem of_eq {x y : FreeGroup (Γ × M)} (h : CharacterRel β (x * y⁻¹)) :
    of β (PresentedGroup.mk {w | CharacterRel β w} x) =
      of β (PresentedGroup.mk {w | CharacterRel β w} y) :=
  congrArg (of β) (PresentedGroup.mk_eq_mk_of_mul_inv_mem h)

/-- The generators of the character group at an element of `Γ`. -/
def mk (γ : Γ) : M →* CharacterGroup β :=
  MonoidHom.mk' (fun m ↦ of β (PresentedGroup.of (γ, m))) fun m n ↦
    (of_eq β (.mul γ m n)).trans <| by
      rw [map_mul, map_mul, ← PresentedGroup.of_eq_mk_of, ← PresentedGroup.of_eq_mk_of]

private theorem mk_apply (γ : Γ) (m : M) : mk β γ m = of β (PresentedGroup.of (γ, m)) :=
  rfl

/-- The crossed cocycle identity between the generators. -/
theorem mk_mul (γ δ : Γ) (m : M) : mk β (γ * δ) m = mk β γ m * mk β δ ((β γ).symm m) :=
  (of_eq β (.cocycle γ δ m)).trans <| by
    rw [map_mul, map_mul, ← PresentedGroup.of_eq_mk_of, ← PresentedGroup.of_eq_mk_of, mk_apply,
      mk_apply]

/-- Homomorphisms from the character group are determined by their values on the generators. -/
@[ext]
theorem hom_ext {A : Type*} [Monoid A] {f g : CharacterGroup β →* A}
    (h : ∀ γ, f.comp (mk β γ) = g.comp (mk β γ)) : f = g := by
  refine Group.Abelianization.hom_ext _ _ ?_
  refine (MonoidHom.cancel_right (PresentedGroup.mk_surjective _)).1 (FreeGroup.ext_hom _ _ ?_)
  exact fun ⟨γ, m⟩ ↦ DFunLike.congr_fun (h γ) m

/-- The generators form a crossed cocycle, the universal one. -/
def universal : CrossedCocycle (β.dualAction (CharacterGroup β)) where
  toFun := mk β
  map_mul' γ δ := by
    ext m
    rw [MonoidHom.mul_apply, MonoidHom.dualAction_apply, mk_mul]

@[simp]
theorem universal_apply (γ : Γ) : universal β γ = mk β γ :=
  (rfl)

/-- The generators at the identity of `Γ` are trivial. -/
@[simp]
theorem mk_one : mk β 1 = 1 := by
  rw [← universal_apply, CrossedCocycle.apply_one]

/-- The generators at an inverse, through the generators at the element. -/
@[simp]
theorem mk_inv {Γ : Type*} [Group Γ] (β : Γ →* MulAut M) (γ : Γ) (m : M) :
    mk β γ⁻¹ m = (mk β γ (β γ m))⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  have h := mk_mul β γ γ⁻¹ (β γ m)
  rwa [mul_inv_cancel, mk_one, MonoidHom.one_apply, MulEquiv.symm_apply_apply, eq_comm] at h

variable {β}

/-- The homomorphism from the character group that belongs to a crossed cocycle. -/
def lift (c : CrossedCocycle (β.dualAction A)) : CharacterGroup β →* A :=
  Group.Abelianization.lift (PresentedGroup.toGroup (f := fun x : Γ × M ↦ c x.1 x.2) (by
    rintro _ (⟨γ, m, n⟩ | ⟨γ, δ, m⟩)
    · simp
    · simp [c.apply_mul]))

@[simp]
theorem lift_mk (c : CrossedCocycle (β.dualAction A)) (γ : Γ) (m : M) :
    lift c (mk β γ m) = c γ m :=
  (Group.Abelianization.lift_apply_of _ _).trans (PresentedGroup.toGroup.of _)

variable (A β) in
/-- **The crossed cocycles with values in `Hom(M, A)` are the homomorphisms from the character group
to `A`.** -/
def homEquiv : (CharacterGroup β →* A) ≃ CrossedCocycle (β.dualAction A) where
  toFun f := (universal β).map (MonoidHom.compHom f) fun _ _ ↦ rfl
  invFun := lift
  left_inv f := by
    ext γ m
    exact (lift_mk (A := A) _ γ m).trans
      (DFunLike.congr_fun (CrossedCocycle.map_apply _ _ _ γ) m)
  right_inv c := by
    ext γ m
    exact (DFunLike.congr_fun (CrossedCocycle.map_apply _ _ _ γ) m).trans (lift_mk c γ m)

@[simp]
theorem homEquiv_apply (f : CharacterGroup β →* A) (γ : Γ) :
    homEquiv A β f γ = f.comp (mk β γ) :=
  CrossedCocycle.map_apply _ _ _ γ

@[simp]
theorem homEquiv_symm_apply (c : CrossedCocycle (β.dualAction A)) :
    (homEquiv A β).symm c = lift c :=
  (rfl)

/-- The crossed cocycle of the homomorphism that belongs to `c` is `c`. -/
@[simp]
theorem homEquiv_lift (c : CrossedCocycle (β.dualAction A)) : homEquiv A β (lift c) = c :=
  (homEquiv A β).apply_symm_apply c

/-- The homomorphism that belongs to the crossed cocycle of `f` is `f`. -/
@[simp]
theorem lift_homEquiv (f : CharacterGroup β →* A) : lift (homEquiv A β f) = f :=
  (homEquiv A β).symm_apply_apply f

/-- The bijection is natural in the group of values. -/
theorem homEquiv_comp (g : A →* B) (f : CharacterGroup β →* A) (γ : Γ) :
    homEquiv B β (g.comp f) γ = g.comp (homEquiv A β f γ) := by
  rw [homEquiv_apply, homEquiv_apply, MonoidHom.comp_assoc]

section Algebra

variable {k R S : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R] [CommSemiring S]
  [Algebra k S]

variable (k R β) in
/-- **The group algebra of the character group corepresents the crossed cocycles with values in a
diagonalizable group.** For a commutative group `M`, the homomorphisms `M →* Rˣ` are the points of
the diagonalizable group with character group `M`. The bijection is a bijection of sets. -/
noncomputable def algHomEquiv :
    (MonoidAlgebra k (CharacterGroup β) →ₐ[k] R) ≃ CrossedCocycle (β.dualAction Rˣ) :=
  DiagonalizableGroup.pointEquiv.trans (homEquiv Rˣ β)

/-- The crossed cocycle of an algebra map has the values of the map at the generators. -/
@[simp]
theorem algHomEquiv_apply_apply (f : MonoidAlgebra k (CharacterGroup β) →ₐ[k] R) (γ : Γ) (m : M) :
    (algHomEquiv β k R f γ m : R) = f (MonoidAlgebra.single (mk β γ m) 1) := by
  rw [algHomEquiv, Equiv.trans_apply, homEquiv_apply]
  exact DiagonalizableGroup.charOfPoint_apply_coe f (mk β γ m)

/-- The algebra map of a crossed cocycle `c` sends the generator at `(γ, m)` to `c γ m`. -/
@[simp]
theorem algHomEquiv_symm_apply_single (c : CrossedCocycle (β.dualAction Rˣ)) (γ : Γ)
    (m : M) : (algHomEquiv β k R).symm c (MonoidAlgebra.single (mk β γ m) 1) = c γ m := by
  rw [← algHomEquiv_apply_apply, Equiv.apply_symm_apply]

/-- The corepresentation is natural in the coefficient algebra. -/
theorem algHomEquiv_comp (φ : R →ₐ[k] S) (f : MonoidAlgebra k (CharacterGroup β) →ₐ[k] R) (γ : Γ) :
    algHomEquiv β k S (φ.comp f) γ = (Units.map (φ : R →* S)).comp (algHomEquiv β k R f γ) := by
  ext m
  simp

end Algebra

section Trivial

variable {Γ : Type*} [Group Γ]

/-- For the trivial action on the character group `ℤ`, the crossed cocycles are the characters of
`Γ`, and their character group is the abelianization of `Γ`. -/
def abelianizationEquiv :
    Group.Abelianization Γ ≃* CharacterGroup (1 : Γ →* MulAut (Multiplicative ℤ)) :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift <| (zpowersMulHom _).symm.toMonoidHom.comp <| equivMonoidHom <|
      (universal 1).map (.id _) fun γ χ ↦ by rw [MonoidHom.dualAction_one]; rfl)
    (lift <| (equivMonoidHom.symm
      ((zpowersMulHom _).toMonoidHom.comp Group.Abelianization.of)).map (.id _) fun γ χ ↦ by
        rw [MonoidHom.dualAction_one]; rfl)
    (by ext γ; simp)
    (by ext γ; simp)

@[simp]
theorem abelianizationEquiv_of (γ : Γ) :
    abelianizationEquiv (Group.Abelianization.of γ) = mk 1 γ (Multiplicative.ofAdd 1) := by
  simp [abelianizationEquiv]

@[simp]
theorem abelianizationEquiv_symm_mk (γ : Γ) (m : Multiplicative ℤ) :
    abelianizationEquiv.symm (mk 1 γ m) = Group.Abelianization.of γ ^ m.toAdd := by
  simp [abelianizationEquiv]

end Trivial

end CharacterGroup

end TauCeti.CrossedCocycle
