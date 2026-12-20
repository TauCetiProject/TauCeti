/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.GroupTheory.CrossedCocycle.Basic

/-!
# Crossed cocycles with values in a diagonalizable group

Let a group `Γ` act on a commutative group `M`, and let `D(M)` be the diagonalizable group with
character group `M`, whose points in a commutative algebra `R` are the homomorphisms `M →* Rˣ`. The
group `Γ` acts on these points by `(γ • χ)(m) = χ(γ⁻¹ • m)`. This file shows that the functor of
crossed cocycles of `Γ` with values in `D(M)` is again diagonalizable, and it constructs the
character group.

A crossed cocycle `c` is a family of values `c(γ)(m)` that is multiplicative in `m` and satisfies
`c(γδ)(m) = c(γ)(m) * c(δ)(γ⁻¹ • m)`. These conditions are linear, so they present a commutative
group `X` with generators `(γ, m)`. The crossed cocycles with values in `Hom(M, A)` are the
homomorphisms `X →* A`, and the group algebra `k[X]` corepresents the crossed cocycles with values
in `D(M)`.

When `D(M)` is the dual group of a torus, this is the coordinate ring of the scheme of Langlands
parameters of the torus. It is a free module over the base, for every base and every `Γ`, because a
group algebra is free.

Two computations make the group `X` explicit. For the trivial action on `M = ℤ`, it is the
abelianization of `Γ`. The tame relation `F * τ = τ ^ q * F` forces the value at `τ` to satisfy
`F • c(τ) = c(τ) ^ q` when `τ` acts trivially; so this value is a root of unity of order dividing
`q - 1` for the trivial action on the multiplicative group, and `q + 1` for the inversion.

## Main declarations

* `TauCeti.CrossedCocycle.dualAction`: the action on `M →* A`.
* `TauCeti.CrossedCocycle.CharacterGroup`: the character group `X`.
* `TauCeti.CrossedCocycle.CharacterGroup.universal`: the universal crossed cocycle.
* `TauCeti.CrossedCocycle.CharacterGroup.homEquiv`: the universal property of `X`.
* `TauCeti.CrossedCocycle.CharacterGroup.algHomEquiv`: the group algebra of `X` corepresents the
  crossed cocycles.
* `TauCeti.CrossedCocycle.CharacterGroup.abelianizationEquiv`: the trivial action on `ℤ`.
* `TauCeti.CrossedCocycle.smul_apply_eq_pow_of_mul_eq_pow_mul`: the tame relation.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §1.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Theorem VIII.1.3.
-/

public section

namespace TauCeti.CrossedCocycle

section Tame

variable {Γ H : Type*} [Group Γ] [CommGroup H] {α : Γ →* MulAut H}

/-- **The tame relation for commutative values.** Let `F * τ = τ ^ q * F` and let `τ` act
trivially. Then the action of `F` on the value at `τ` is the `q`-th power. For the trivial action
this says that the value is killed by `q - 1`, and for the inversion that it is killed by `q + 1`.
-/
theorem smul_apply_eq_pow_of_mul_eq_pow_mul (c : CrossedCocycle α) {F τ : Γ} {q : ℕ}
    (h : F * τ = τ ^ q * F) (hτ : α τ = 1) : α F (c τ) = c τ ^ q := by
  have hpow (n : ℕ) : c (τ ^ n) = c τ ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, c.apply_mul, ih, map_pow, hτ, one_pow, MulAut.one_apply, pow_succ]
  have h1 := congrArg c h
  rw [c.apply_mul, c.apply_mul, hpow, map_pow, hτ, one_pow, MulAut.one_apply, mul_comm] at h1
  exact mul_right_cancel h1

end Tame

variable {Γ M A B : Type*} [Group Γ] [CommGroup M] [CommGroup A] [CommGroup B]

/-- The action of `Γ` on the homomorphisms `M →* A` that is dual to an action on `M`: the element
`γ` sends `χ` to `m ↦ χ (γ⁻¹ • m)`. -/
@[expose] def dualAction (β : Γ →* MulAut M) (A : Type*) [CommGroup A] : Γ →* MulAut (M →* A) where
  toFun γ :=
    { toFun χ := χ.comp (β γ⁻¹).toMonoidHom
      invFun χ := χ.comp (β γ).toMonoidHom
      left_inv χ := by ext m; simp
      right_inv χ := by ext m; simp
      map_mul' χ ψ := by ext m; simp }
  map_one' := by ext χ m; simp
  map_mul' γ δ := by ext χ m; simp

@[simp]
theorem dualAction_apply (β : Γ →* MulAut M) (γ : Γ) (χ : M →* A) (m : M) :
    dualAction β A γ χ m = χ (β γ⁻¹ m) :=
  (rfl)

variable (β : Γ →* MulAut M)

/-- The relations between the symbols `(γ, m)` that say that they are multiplicative in `m` and
satisfy the crossed cocycle identity in `γ`. -/
inductive CharacterRel : FreeGroup (Γ × M) → Prop
  | mul (γ : Γ) (m n : M) : CharacterRel
      (FreeGroup.of (γ, m * n) * (FreeGroup.of (γ, m) * FreeGroup.of (γ, n))⁻¹)
  | cocycle (γ δ : Γ) (m : M) : CharacterRel
      (FreeGroup.of (γ * δ, m) * (FreeGroup.of (γ, m) * FreeGroup.of (δ, β γ⁻¹ m))⁻¹)

/-- **The character group of the crossed cocycles with values in a diagonalizable group.** It is the
commutative group with generators `(γ, m)`, which are multiplicative in `m` and satisfy the crossed
cocycle identity in `γ`. -/
@[expose] def CharacterGroup : Type _ :=
  Group.Abelianization (PresentedGroup {w | CharacterRel β w})

instance : CommGroup (CharacterGroup β) :=
  inferInstanceAs (CommGroup (Group.Abelianization _))

namespace CharacterGroup

private theorem of_eq {x y : FreeGroup (Γ × M)} (h : CharacterRel β (x * y⁻¹)) :
    Group.Abelianization.of (PresentedGroup.mk {w | CharacterRel β w} x) =
      Group.Abelianization.of (PresentedGroup.mk {w | CharacterRel β w} y) := by
  have h1 := PresentedGroup.one_of_mem (rels := {w | CharacterRel β w}) h
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  rw [h1]

/-- The generators of the character group at an element of `Γ`. -/
def mk (γ : Γ) : M →* CharacterGroup β :=
  MonoidHom.mk' (fun m ↦ Group.Abelianization.of (PresentedGroup.of (γ, m))) fun m n ↦
    (of_eq β (.mul γ m n)).trans (by rw [map_mul, map_mul]; rfl)

/-- The crossed cocycle identity between the generators. -/
theorem mk_mul (γ δ : Γ) (m : M) : mk β (γ * δ) m = mk β γ m * mk β δ (β γ⁻¹ m) :=
  (of_eq β (.cocycle γ δ m)).trans (by rw [map_mul, map_mul]; rfl)

/-- Homomorphisms from the character group are determined by their values on the generators. -/
@[ext]
theorem hom_ext {f g : CharacterGroup β →* A} (h : ∀ γ, f.comp (mk β γ) = g.comp (mk β γ)) :
    f = g := by
  refine Group.Abelianization.hom_ext _ _ (PresentedGroup.ext fun ⟨γ, m⟩ ↦ ?_)
  exact DFunLike.congr_fun (h γ) m

/-- The generators form a crossed cocycle, the universal one. -/
def universal : CrossedCocycle (dualAction β (CharacterGroup β)) where
  toFun := mk β
  map_mul' γ δ := by
    ext m
    exact mk_mul β γ δ m

@[simp]
theorem universal_apply (γ : Γ) : universal β γ = mk β γ :=
  (rfl)

variable {β}

/-- The homomorphism from the character group that belongs to a crossed cocycle. -/
def lift (c : CrossedCocycle (dualAction β A)) : CharacterGroup β →* A :=
  Group.Abelianization.lift (PresentedGroup.toGroup (f := fun x : Γ × M ↦ c x.1 x.2) (by
    rintro _ (⟨γ, m, n⟩ | ⟨γ, δ, m⟩)
    · simp
    · simp [c.apply_mul]))

@[simp]
theorem lift_mk (c : CrossedCocycle (dualAction β A)) (γ : Γ) (m : M) :
    lift c (mk β γ m) = c γ m :=
  (Group.Abelianization.lift_apply_of _ _).trans (PresentedGroup.toGroup.of _)

variable (A β) in
/-- **The crossed cocycles with values in `Hom(M, A)` are the homomorphisms from the character group
to `A`.** -/
def homEquiv : (CharacterGroup β →* A) ≃ CrossedCocycle (dualAction β A) where
  toFun f :=
    { toFun γ := f.comp (mk β γ)
      map_mul' γ δ := by ext m; simp [mk_mul] }
  invFun := lift
  left_inv f := by
    ext γ m
    exact lift_mk _ γ m
  right_inv c := by
    ext γ m
    exact lift_mk c γ m

@[simp]
theorem homEquiv_apply (f : CharacterGroup β →* A) (γ : Γ) :
    homEquiv A β f γ = f.comp (mk β γ) :=
  (rfl)

@[simp]
theorem homEquiv_symm (c : CrossedCocycle (dualAction β A)) : (homEquiv A β).symm c = lift c :=
  (rfl)

/-- The bijection is natural in the group of values. -/
theorem homEquiv_comp (g : A →* B) (f : CharacterGroup β →* A) (γ : Γ) :
    homEquiv B β (g.comp f) γ = g.comp (homEquiv A β f γ) :=
  (rfl)

section Algebra

variable {k R S : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R] [CommSemiring S]
  [Algebra k S]

variable (k R β) in
/-- **The scheme of crossed cocycles with values in a diagonalizable group is diagonalizable.** The
group algebra of the character group corepresents the crossed cocycles with values in the points
`M →* Rˣ` of the diagonalizable group with character group `M`. -/
noncomputable def algHomEquiv :
    (MonoidAlgebra k (CharacterGroup β) →ₐ[k] R) ≃ CrossedCocycle (dualAction β Rˣ) :=
  (MonoidAlgebra.lift k R (CharacterGroup β)).symm.trans
    (MonoidHom.toHomUnitsMulEquiv.toEquiv.trans (homEquiv Rˣ β))

@[simp]
theorem algHomEquiv_apply_apply (f : MonoidAlgebra k (CharacterGroup β) →ₐ[k] R) (γ : Γ) (m : M) :
    (algHomEquiv β k R f γ m : R) = f (MonoidAlgebra.of k _ (mk β γ m)) :=
  (rfl)

/-- The corepresentation is natural in the coefficient algebra. -/
theorem algHomEquiv_comp (φ : R →ₐ[k] S) (f : MonoidAlgebra k (CharacterGroup β) →ₐ[k] R) (γ : Γ) :
    algHomEquiv β k S (φ.comp f) γ = (Units.map (φ : R →* S)).comp (algHomEquiv β k R f γ) := by
  ext m
  simp

end Algebra

section Trivial

/-- For the trivial action on the character group `ℤ`, the crossed cocycles are the characters of
`Γ`, and their character group is the abelianization of `Γ`. -/
def abelianizationEquiv :
    Group.Abelianization Γ ≃* CharacterGroup (1 : Γ →* MulAut (Multiplicative ℤ)) :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift (MonoidHom.mk' (fun γ ↦ mk 1 γ (Multiplicative.ofAdd 1)) fun γ δ ↦ by
      simp [mk_mul]))
    (lift
      { toFun γ := zpowersHom _ (Group.Abelianization.of γ)
        map_mul' γ δ := by ext; simp })
    (by ext γ; simp)
    (by ext γ; simp)

@[simp]
theorem abelianizationEquiv_of (γ : Γ) :
    abelianizationEquiv (Group.Abelianization.of γ) = mk 1 γ (Multiplicative.ofAdd 1) := by
  simp [abelianizationEquiv]

end Trivial

end CharacterGroup

end TauCeti.CrossedCocycle
