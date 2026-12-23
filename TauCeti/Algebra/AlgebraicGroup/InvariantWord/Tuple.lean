/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Colimit
public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Basic

/-!
# Invariant functions on tuples as invariant functions on crossed cocycles

Let `N` be a group functor on commutative `k`-algebras with an action of a group `Q`. A tuple of
`n` elements of `N ⋊ Q` with second coordinates `q : Fin n → Q` is the same as a crossed cocycle of
the free group on `Fin n` for the action that `q` gives. Under this identification, simultaneous
conjugation by `N` is the gauge action. So the algebra of the invariant functions on `n`-tuples is
the product, over all `q`, of the algebras of the gauge invariant functions on these crossed
cocycles. This describes the generators of the invariant word algebra by invariant functions on
crossed cocycles of free groups, for which `TauCeti.InvariantWordAlgebra.cocycleInvariantsEquiv`
gives a description by coinvariants of a coordinate ring.

## Main definitions

* `TauCeti.InvariantWordAlgebra.invariantsEquivPiCocycleInvariants`: the isomorphism of the
  invariant functions on tuples with the product of the invariant functions on crossed cocycles.

## Main results

* `TauCeti.InvariantWordAlgebra.invariantsEquivPiCocycleInvariants_reindex`: the isomorphism
  commutes with reindexing of the tuples.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Sections VIII.3 and VIII.4.
-/

public section

open CategoryTheory

universe u v a b

namespace TauCeti.InvariantWordAlgebra

noncomputable section

variable {k : Type u} [CommRing k] {Q : Type v} [Group Q]
variable (N : CommAlgCat.{a} k ⥤ GrpCat.{b})
variable (φ : ∀ R, Q →* MulAut (N.obj R))
variable (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
  N.map a (φ R q n) = φ T q (N.map a n))
variable {m n : ℕ}

/-- The tuple of the elements `(c (of i), q i)` of `N ⋊ Q` of a crossed cocycle `c`. -/
private def toTuple {q : Fin n → Q} {R : CommAlgCat.{a} k}
    (c : CrossedCocycle ((φ R).comp (FreeGroup.lift q))) (i : Fin n) : (points N φ hφ).obj R :=
  c.toSemidirectHom (FreeGroup.of i)

/-- The two coordinates of the conjugate of an element of `N ⋊ Q` by a point of `N`. -/
private theorem conj_inl {R : CommAlgCat.{a} k} (g : N.obj R) (y : N.obj R ⋊[φ R] Q) :
    MulAut.conj (SemidirectProduct.inl g) y = ⟨g * y.left * φ R y.right g⁻¹, y.right⟩ :=
  SemidirectProduct.ext (by simp [MulAut.conj_apply, mul_assoc]) (by simp [MulAut.conj_apply])

/-- The value of a family of functions on crossed cocycles at a tuple, in the component of the
second coordinates of this tuple. -/
private def tupleValue (F : ∀ q : Fin n → Q, cocycleInvariants N φ hφ (FreeGroup.lift q))
    (R : CommAlgCat.{a} k) (x : Fin n → (points N φ hφ).obj R) : R :=
  (F fun i ↦ (x i).right).val R (CrossedCocycle.ofFreeGroup fun i ↦ (x i).left)

private theorem tupleValue_eq (F : ∀ q : Fin n → Q, cocycleInvariants N φ hφ (FreeGroup.lift q))
    {R : CommAlgCat.{a} k} (x : Fin n → (points N φ hφ).obj R) (q : Fin n → Q)
    (h : (fun i ↦ (x i).right) = q) :
    tupleValue N φ hφ F R x =
      (F q).val R (CrossedCocycle.ofFreeGroup fun i ↦ (x i).left) := by
  subst h
  rfl

/-- The algebra of the natural functions on `n`-tuples in `N ⋊ Q` that are invariant under
simultaneous conjugation by `N` is the product over `q : Fin n → Q` of the algebras of the gauge
invariant functions on the crossed cocycles of the free group on `Fin n` for `FreeGroup.lift q`.
The component at `q` is the function whose value at a crossed cocycle `c` is the value at the tuple
of the elements `(c (of i), q i)`. -/
def invariantsEquivPiCocycleInvariants :
    invariants N φ hφ n ≃ₐ[k] ∀ q : Fin n → Q, cocycleInvariants N φ hφ (FreeGroup.lift q) where
  toFun f q := ⟨fun R c ↦ f.val R (toTuple N φ hφ c), mem_cocycleInvariants.mpr ⟨
    fun a c ↦ ((mem_invariants.mp f.property).1 a _).trans <| congrArg (f.val _) <|
      funext fun i ↦ SemidirectProduct.ext
        ((congrArg (N.map a).hom (CrossedCocycle.left_toSemidirectHom c _)).trans
          ((CrossedCocycle.left_toSemidirectHom _ _).trans
            (CrossedCocycle.map_apply (N.map a).hom
              (fun δ n ↦ hφ a (FreeGroup.lift q δ) n) c _)).symm)
        ((CrossedCocycle.right_toSemidirectHom c _).trans
          (CrossedCocycle.right_toSemidirectHom _ _).symm),
    fun R g c ↦ by
      refine (congrArg (f.val R) (funext fun i ↦ ?_)).trans
        ((mem_invariants.mp f.property).2 R g (toTuple N φ hφ c))
      refine .trans ?_ (conj_inl N φ g _).symm
      exact SemidirectProduct.ext (by simp [toTuple, mul_assoc]) (by simp [toTuple])⟩⟩
  invFun F := ⟨tupleValue N φ hφ F, mem_invariants.mpr ⟨
    fun a x ↦ ((mem_cocycleInvariants.mp (F _).property).1 a _).trans <|
      congrArg ((F _).val _) <| CrossedCocycle.ext_freeGroup fun i ↦ by
        rw [CrossedCocycle.map_apply]
        exact (congrArg _ (CrossedCocycle.ofFreeGroup_of _ i)).trans
          (CrossedCocycle.ofFreeGroup_of
            (fun i ↦ ((points N φ hφ).map a (x i)).left) i).symm,
    fun R g x ↦ by
      refine (tupleValue_eq N φ hφ F _ (fun i ↦ (x i).right)
        (funext fun i ↦ (congrArg SemidirectProduct.right (conj_inl N φ g (x i)) :))).trans ?_
      refine (congrArg ((F _).val R) (CrossedCocycle.ext_freeGroup fun i ↦ ?_)).trans
        ((mem_cocycleInvariants.mp (F _).property).2 R g _)
      rw [CrossedCocycle.smul_apply, CrossedCocycle.ofFreeGroup_of,
        CrossedCocycle.ofFreeGroup_of]
      exact (congrArg SemidirectProduct.left (conj_inl N φ g (x i))).trans (by simp)⟩⟩
  left_inv f := Subtype.ext <| funext fun R ↦ funext fun x ↦
    congrArg (f.val R) <| funext fun i ↦
      SemidirectProduct.ext (by simp [toTuple]) (by simp [toTuple])
  right_inv F := funext fun q ↦ Subtype.ext <| funext fun R ↦ funext fun c ↦
    (tupleValue_eq N φ hφ F _ q (by ext i; simp [toTuple])).trans <|
      congrArg ((F q).val R) <| CrossedCocycle.ext_freeGroup fun i ↦ by simp [toTuple]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The component at `q` of an invariant function on tuples, at a crossed cocycle `c`, is the value
of the function at the tuple of the elements `(c (of i), q i)`. -/
@[simp]
theorem invariantsEquivPiCocycleInvariants_apply (f : invariants N φ hφ n) (q : Fin n → Q)
    (R : CommAlgCat.{a} k) (c : CrossedCocycle ((φ R).comp (FreeGroup.lift q))) :
    (invariantsEquivPiCocycleInvariants N φ hφ f q).val R c =
      f.val R (fun i ↦ c.toSemidirectHom (FreeGroup.of i)) :=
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

/-- Reindexing the tuples along `g : Fin m → Fin n` corresponds to the following operation on the
products: the component at `q` is the pullback of the component at `q ∘ g` along the homomorphism
of free groups that `g` induces. -/
theorem invariantsEquivPiCocycleInvariants_reindex (g : Fin m → Fin n) (f : invariants N φ hφ m)
    (q : Fin n → Q) :
    invariantsEquivPiCocycleInvariants N φ hφ (reindex N φ hφ g f) q =
      cocycleInvariantsMap N φ hφ (η := FreeGroup.lift (q ∘ g)) (η' := FreeGroup.lift q)
        (FreeGroup.map g) (FreeGroup.ext_hom _ _ fun i ↦ by simp)
        (invariantsEquivPiCocycleInvariants N φ hφ f (q ∘ g)) := by
  refine Subtype.ext <| funext fun R ↦ funext fun c ↦ ?_
  rw [cocycleInvariantsMap_apply, invariantsEquivPiCocycleInvariants_apply,
    invariantsEquivPiCocycleInvariants_apply]
  refine (reindex_apply N φ hφ g f R (toTuple N φ hφ c)).trans <|
    congrArg (f.val R) (funext fun i ↦ ?_)
  exact SemidirectProduct.ext (by simp [toTuple]) (by simp [toTuple])

end

end TauCeti.InvariantWordAlgebra
