/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Colimit
public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Basic
public import TauCeti.GroupTheory.FreeGroup.Basic
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Invariant functions on tuples as invariant functions on crossed cocycles

Let `N` be a group functor on commutative `k`-algebras with an action of a group `Q`. A tuple of
`n` elements of `N ⋊ Q` with second coordinates `q : Fin n → Q` is the same as a crossed cocycle of
the free group on `Fin n` for the action that `q` gives. Under this identification, simultaneous
conjugation by `N` is the gauge action. So the algebra of the invariant functions on `n`-tuples is
the product, over all `q`, of the algebras of the gauge invariant functions on these crossed
cocycles, and the component at `q` is the restriction
`TauCeti.InvariantWordAlgebra.toCocycleInvariants` for `FreeGroup.lift q`. For a homomorphism
`Γ →* Q`, the class of a function on tuples at `γ : Fin n → Γ` in the invariant word algebra
depends only on the component at the image of `γ` in `Q`.

## Main definitions

* `TauCeti.InvariantWordAlgebra.invariantsEquivPiCocycleInvariants`: the isomorphism of the
  invariant functions on tuples with the product of the invariant functions on crossed cocycles.

## Main results

* `TauCeti.InvariantWordAlgebra.invariantsEquivPiCocycleInvariants_substitute`: the isomorphism
  commutes with the substitution of words, and `invariantsEquivPiCocycleInvariants_reindex` is the
  case of a reindexing of the tuples.
* `TauCeti.InvariantWordAlgebra.ιCocycle_invariantsEquivPiCocycleInvariants`: the class of `f` at
  `γ` in the invariant word algebra is the class of the component of `f` at the image of `γ`.
* `TauCeti.InvariantWordAlgebra.exists_val_eq_ite_right_eq`: the indicator function of a component
  is an invariant function on tuples.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Sections VIII.3 and VIII.4.
-/

public section

open CategoryTheory

universe u v w a b

namespace TauCeti.InvariantWordAlgebra

noncomputable section

variable {k : Type u} [CommRing k] {Q : Type v} [Group Q]
variable (N : CommAlgCat.{a} k ⥤ GrpCat.{b})
variable (φ : ∀ R, Q →* MulAut (N.obj R))
variable (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
  N.map a (φ R q n) = φ T q (N.map a n))
variable {m n : ℕ}

/-- The value of a family of functions on crossed cocycles at a tuple, in the component of the
second coordinates of this tuple. -/
private def tupleValue (F : ∀ q : Fin n → Q, cocycleInvariants N φ hφ (FreeGroup.lift q))
    (R : CommAlgCat.{a} k) (x : Fin n → (points N φ hφ).obj R) : R :=
  (F fun i ↦ (x i).right).val R (CrossedCocycle.ofFreeGroup fun i ↦ (x i).left)

/-- If `f` restricts to the component of `F` at `q`, then `F` and `f` have the same value at each
tuple with second coordinates `q`. -/
private theorem tupleValue_eq {F : ∀ q : Fin n → Q, cocycleInvariants N φ hφ (FreeGroup.lift q)}
    {q : Fin n → Q} {f : invariants N φ hφ n}
    (hf : toCocycleInvariants N φ hφ (FreeGroup.lift q) f = F q) {R : CommAlgCat.{a} k}
    (x : Fin n → (points N φ hφ).obj R) (hx : ∀ i, (x i).right = q i) :
    tupleValue N φ hφ F R x = f.val R x := by
  obtain rfl : (fun i ↦ (x i).right) = q := funext hx
  rw [tupleValue, ← hf, toCocycleInvariants_apply,
    CrossedCocycle.toSemidirectHom_ofFreeGroup x fun i ↦ FreeGroup.lift_apply_of.symm]
  exact congrArg (f.val R) (FreeGroup.lift_comp_of x)

private theorem tupleValue_mem
    (F : ∀ q : Fin n → Q, cocycleInvariants N φ hφ (FreeGroup.lift q)) :
    tupleValue N φ hφ F ∈ invariants N φ hφ n := by
  -- On the tuples with second coordinates `q`, the family is an invariant function `f`. A change of
  -- coefficients and the conjugation by a point of `N` do not change the second coordinates.
  refine mem_invariants.mpr ⟨fun {R S} a x ↦ ?_, fun R g x ↦ ?_⟩ <;>
    obtain ⟨f, hf⟩ := toCocycleInvariants_surjective N φ hφ _ (F fun i ↦ (x i).right)
  · have h (i : Fin n) : ((points N φ hφ).map a (x i)).right = (x i).right :=
      points_map_right N φ hφ a (x i)
    rw [tupleValue_eq N φ hφ hf x fun _ ↦ rfl,
      tupleValue_eq N φ hφ hf ((points N φ hφ).map a ∘ x) h]
    exact (mem_invariants.mp f.property).1 a x
  · have h (y : N.obj R ⋊[φ R] Q) : (MulAut.conj (SemidirectProduct.inl g) y).right = y.right :=
      SemidirectProduct.conj_inl_right g y
    rw [tupleValue_eq N φ hφ hf x fun _ ↦ rfl,
      tupleValue_eq N φ hφ hf (MulAut.conj (SemidirectProduct.inl g) ∘ x) fun i ↦ h (x i)]
    exact (mem_invariants.mp f.property).2 R g x

/-- The algebra of the natural functions on `n`-tuples in `N ⋊ Q` that are invariant under
simultaneous conjugation by `N` is the product over `q : Fin n → Q` of the algebras of the gauge
invariant functions on the crossed cocycles of the free group on `Fin n` for `FreeGroup.lift q`.
The component at `q` is the restriction `toCocycleInvariants` for `FreeGroup.lift q`. -/
def invariantsEquivPiCocycleInvariants :
    invariants N φ hφ n ≃ₐ[k] ∀ q : Fin n → Q, cocycleInvariants N φ hφ (FreeGroup.lift q) where
  __ := AlgHom.pi fun q ↦ toCocycleInvariants N φ hφ (FreeGroup.lift q)
  invFun F := ⟨tupleValue N φ hφ F, tupleValue_mem N φ hφ F⟩
  left_inv f := Subtype.ext <| funext fun _ ↦ funext fun x ↦
    tupleValue_eq N φ hφ (F := fun q ↦ toCocycleInvariants N φ hφ (FreeGroup.lift q) f) rfl x
      fun _ ↦ rfl
  right_inv F := funext fun q ↦ by
    obtain ⟨f, hf⟩ := toCocycleInvariants_surjective N φ hφ _ (F q)
    refine Eq.trans (Subtype.ext <| funext fun R ↦ funext fun c ↦ ?_) hf
    have h := tupleValue_eq N φ hφ hf (c.toSemidirectHom ∘ FreeGroup.of) fun _ ↦
      (c.right_toSemidirectHom _).trans FreeGroup.lift_apply_of
    exact (toCocycleInvariants_apply N φ hφ (FreeGroup.lift q)
      ⟨tupleValue N φ hφ F, tupleValue_mem N φ hφ F⟩ R c).trans <|
        h.trans (toCocycleInvariants_apply N φ hφ (FreeGroup.lift q) f R c).symm

/-- The component at `q` of an invariant function on tuples is its restriction to the crossed
cocycles for `FreeGroup.lift q`. Its values are given by `toCocycleInvariants_apply`. -/
@[simp]
theorem invariantsEquivPiCocycleInvariants_apply (f : invariants N φ hφ n) (q : Fin n → Q) :
    invariantsEquivPiCocycleInvariants N φ hφ f q =
      toCocycleInvariants N φ hφ (FreeGroup.lift q) f :=
  (rfl)

/-- The function on tuples of a family `F` takes at a tuple `x` the value of the component at the
second coordinates of `x`, at the crossed cocycle given by the first coordinates. -/
@[simp]
theorem invariantsEquivPiCocycleInvariants_symm_apply
    (F : ∀ q : Fin n → Q, cocycleInvariants N φ hφ (FreeGroup.lift q))
    (R : CommAlgCat.{a} k) (x : Fin n → (points N φ hφ).obj R) :
    ((invariantsEquivPiCocycleInvariants N φ hφ).symm F).val R x =
      (F fun i ↦ (x i).right).val R (CrossedCocycle.ofFreeGroup fun i ↦ (x i).left) :=
  (rfl)

open scoped Classical in
/-- **The indicator function of a component is invariant.** For `r : Fin n → Q`, the function on
`n`-tuples in `N ⋊ Q` that is `1` at the tuples with second coordinates `r`, and `0` at the other
tuples, is an invariant function. It is the idempotent of the component at `r`. -/
theorem exists_val_eq_ite_right_eq (r : Fin n → Q) :
    ∃ f : invariants N φ hφ n, ∀ (R : CommAlgCat.{a} k) (x : Fin n → (points N φ hφ).obj R),
      f.val R x = if (fun i ↦ (x i).right) = r then 1 else 0 := by
  refine ⟨(invariantsEquivPiCocycleInvariants N φ hφ).symm (Pi.single r 1), fun R x ↦ ?_⟩
  rw [invariantsEquivPiCocycleInvariants_symm_apply]
  -- The values of the invariant functions `1` and `0` are `1` and `0` by definition.
  split_ifs with h
  · subst h
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne h]
    rfl

/-- The substitution of words `t` in the tuples corresponds to the following operation on the
products: the component at `q` is the pullback of the component at the values of the words `t` in
`q`, along the homomorphism of free groups that `t` gives. -/
theorem invariantsEquivPiCocycleInvariants_substitute (t : Fin m → FreeGroup (Fin n))
    (f : invariants N φ hφ m) (q : Fin n → Q) :
    invariantsEquivPiCocycleInvariants N φ hφ (substitute N φ hφ t f) q =
      cocycleInvariantsMap N φ hφ (η := FreeGroup.lift (FreeGroup.lift q ∘ t))
        (η' := FreeGroup.lift q) (FreeGroup.lift t) (FreeGroup.comp_lift _ t)
        (invariantsEquivPiCocycleInvariants N φ hφ f (FreeGroup.lift q ∘ t)) := by
  rw [invariantsEquivPiCocycleInvariants_apply, invariantsEquivPiCocycleInvariants_apply,
    cocycleInvariantsMap_toCocycleInvariants, FreeGroup.lift_comp_of]

/-- Reindexing the tuples along `g : Fin m → Fin n` corresponds to the following operation on the
products: the component at `q` is the pullback of the component at `q ∘ g` along the homomorphism
of free groups that `g` induces. -/
theorem invariantsEquivPiCocycleInvariants_reindex (g : Fin m → Fin n) (f : invariants N φ hφ m)
    (q : Fin n → Q) :
    invariantsEquivPiCocycleInvariants N φ hφ (reindex N φ hφ g f) q =
      cocycleInvariantsMap N φ hφ (η := FreeGroup.lift (q ∘ g)) (η' := FreeGroup.lift q)
        (FreeGroup.map g) (FreeGroup.lift_comp_map q g)
        (invariantsEquivPiCocycleInvariants N φ hφ f (q ∘ g)) := by
  have hg : FreeGroup.map g ∘ FreeGroup.of = FreeGroup.of ∘ g := funext fun i ↦ by simp
  rw [invariantsEquivPiCocycleInvariants_apply, invariantsEquivPiCocycleInvariants_apply,
    cocycleInvariantsMap_toCocycleInvariants, hg, substitute_of_comp]

/-- The class of `f` at a tuple `γ` in the invariant word algebra of `q : Γ →* Q` is the class of
the component of `f` at `q ∘ γ`. So it does not depend on the other components of `f`. The map
`cocycleInvariantsMap` along the identity only replaces `FreeGroup.lift (q ∘ γ)` by the equal
homomorphism `q.comp (FreeGroup.lift γ)`. -/
theorem ιCocycle_invariantsEquivPiCocycleInvariants {Γ : Type w} [Group Γ] (q : Γ →* Q)
    (γ : Fin n → Γ) (f : invariants N φ hφ n) :
    ιCocycle N φ hφ q (FreeGroup.lift γ)
        (cocycleInvariantsMap N φ hφ (η := FreeGroup.lift (q ∘ γ)) (MonoidHom.id _)
          ((MonoidHom.comp_id _).trans (FreeGroup.comp_lift q γ))
          (invariantsEquivPiCocycleInvariants N φ hφ f (q ∘ γ))) =
      ι N φ hφ q γ f := by
  have h : substitute N φ hφ (MonoidHom.id (FreeGroup (Fin n)) ∘ FreeGroup.of) f = f := by
    ext R x
    rw [substitute_apply]
    exact congrArg (f.val R) (FreeGroup.lift_comp_of x)
  rw [invariantsEquivPiCocycleInvariants_apply, cocycleInvariantsMap_toCocycleInvariants, h,
    ιCocycle_toCocycleInvariants, FreeGroup.lift_comp_of]

end

end TauCeti.InvariantWordAlgebra
