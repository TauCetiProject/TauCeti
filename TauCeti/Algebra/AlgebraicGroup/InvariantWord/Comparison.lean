/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Colimit
import TauCeti.GroupTheory.FreeGroup.Basic

/-!
# Evaluation of the invariant word algebra on crossed cocycles

Let `N` be a group functor on commutative `k`-algebras with an action of `Q`, and let `q : Γ →* Q`
be a homomorphism of groups. An invariant function on `n`-tuples in `N ⋊ Q` and a tuple `γ` in `Γ`
give an invariant function on the crossed cocycles of `Γ` with values in `N`: a crossed cocycle `c`
goes to the value at the tuple of the elements `(c (γ i), q (γ i))`. This file defines the
homomorphism from the invariant word algebra to the invariant functions on crossed cocycles with
these values.

For a free group on `n` letters this homomorphism is an isomorphism, because the tuple of the
letters is a terminal object of the category of marked tuples. For other groups this file makes no
claim. If `Γ` is a quotient of a free group `F`, then the crossed cocycles of `Γ` are a subfunctor
of those of `F`, and an invariant function on this subfunctor need not be the restriction of an
invariant function on the crossed cocycles of `F`.

The evaluation at one crossed cocycle is a homomorphism from the invariant word algebra to the
coefficient algebra. It depends only on the gauge orbit. This is how a Langlands parameter gives a
character of the excursion algebra.

## Main definitions

* `TauCeti.InvariantWordAlgebra.cocycleComparison`: the homomorphism to the invariant functions on
  the crossed cocycles of `Γ`.
* `TauCeti.InvariantWordAlgebra.freeGroupEquiv`: the comparison is an isomorphism for a free group.
* `TauCeti.InvariantWordAlgebra.evalCocycle`: the evaluation at a crossed cocycle.

## Main results

* `TauCeti.InvariantWordAlgebra.cocycleComparison_ι_apply`: the value on a generator class.
* `TauCeti.InvariantWordAlgebra.cocycleComparison_map`: naturality in the group `Γ`.
* `TauCeti.InvariantWordAlgebra.evalCocycle_smul`: gauge invariance of the evaluation.
* `TauCeti.InvariantWordAlgebra.evalCocycle_map`: naturality in the coefficient algebra.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Sections VIII.3 and VIII.4.
-/

public section

open CategoryTheory

universe u v w a b

namespace TauCeti.InvariantWordAlgebra

noncomputable section

variable {k : Type u} [CommRing k] {Q : Type v} [Group Q] {Γ : Type w} [Group Γ]
variable (N : CommAlgCat.{a} k ⥤ GrpCat.{b})
variable (φ : ∀ R, Q →* MulAut (N.obj R))
variable (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
  N.map a (φ R q n) = φ T q (N.map a n))
variable (q : Γ →* Q) {n : ℕ}

private theorem cocycleInvariantsMap_mark_comp {X Y : MarkedTuple Γ} (u : X ⟶ Y) :
    (cocycleInvariantsMap N φ hφ (η' := q) Y.mark rfl).comp
        (cocycleInvariantsMap N φ hφ u.toMonoidHom (q.comp_mark_comp_toMonoidHom u)) =
      cocycleInvariantsMap N φ hφ (η' := q) X.mark rfl := by
  rw [← cocycleInvariantsMap_comp]
  simp only [u.mark_comp]

/-- The homomorphism from the invariant word algebra to the invariant functions on the crossed
cocycles of `Γ`. The class of `f` at a tuple `γ` goes to the function that sends a crossed cocycle
`c` to the value of `f` at the tuple of the elements `(c (γ i), q (γ i))`
(`cocycleComparison_ι_apply`). -/
def cocycleComparison : InvariantWordAlgebra N φ hφ q →ₐ[k] cocycleInvariants N φ hφ q :=
  descCocycle q (fun X ↦ cocycleInvariantsMap N φ hφ X.mark rfl)
    (cocycleInvariantsMap_mark_comp N φ hφ q)

/-- The comparison after a structure map of the colimit is the pullback of invariant functions along
the restriction of crossed cocycles. -/
@[simp]
theorem cocycleComparison_ιCocycle (μ : FreeGroup (Fin n) →* Γ)
    (F : cocycleInvariants N φ hφ (q.comp μ)) :
    cocycleComparison N φ hφ q (ιCocycle N φ hφ q μ F) = cocycleInvariantsMap N φ hφ μ rfl F :=
  descCocycle_ιCocycle q (fun X ↦ cocycleInvariantsMap N φ hφ (η' := q) X.mark rfl)
    (cocycleInvariantsMap_mark_comp N φ hφ q) ⟨n, μ⟩ F

/-- The value of the comparison on a generator class. -/
@[simp]
theorem cocycleComparison_ι_apply (γ : Fin n → Γ) (f : invariants N φ hφ n) (R : CommAlgCat.{a} k)
    (c : CrossedCocycle ((φ R).comp q)) :
    (cocycleComparison N φ hφ q (ι N φ hφ q γ f)).val R c = f.val R (c.toSemidirectHom ∘ γ) := by
  rw [cocycleComparison, descCocycle_ι,
    cocycleInvariantsMap_apply_eq N φ hφ (FreeGroup.lift γ) rfl _ c (c.comap (FreeGroup.lift γ))
      (CrossedCocycle.comap_apply c _), toCocycleInvariants_apply]
  refine congrArg (f.val R) (funext fun i ↦ ?_)
  exact (DFunLike.congr_fun (CrossedCocycle.toSemidirectHom_comap c (FreeGroup.lift γ))
    (FreeGroup.of i)).trans (congrArg c.toSemidirectHom (congrFun (FreeGroup.lift_comp_of γ) i))

/-- The comparison is natural in the group: a homomorphism `g : Γ →* Γ'` over `Q` induces the map of
invariant word algebras and the pullback of invariant functions along the restriction of crossed
cocycles. -/
@[simp]
theorem cocycleComparison_map {Γ' : Type*} [Group Γ'] {q' : Γ' →* Q} (g : Γ →* Γ')
    (hg : q'.comp g = q) (x : InvariantWordAlgebra N φ hφ q) :
    cocycleComparison N φ hφ q' (map N φ hφ g hg x) =
      cocycleInvariantsMap N φ hφ g hg (cocycleComparison N φ hφ q x) := by
  refine AlgHom.congr_fun (φ₁ := (cocycleComparison N φ hφ q').comp (map N φ hφ g hg))
    (φ₂ := (cocycleInvariantsMap N φ hφ g hg).comp (cocycleComparison N φ hφ q))
    (algHom_ext_ιCocycle fun X ↦ AlgHom.ext fun F ↦ ?_) x
  simp only [AlgHom.comp_apply, map_ιCocycle, cocycleComparison_ιCocycle,
    cocycleInvariantsMap_cocycleInvariantsMap, MonoidHom.comp_id]

section FreeGroup

variable (q : FreeGroup (Fin n) →* Q)

/-- **The invariant word algebra of a free group.** For a free group on `n` letters the comparison
with the invariant functions on crossed cocycles is an isomorphism. The inverse is the structure map
at the tuple of the letters. -/
def freeGroupEquiv : InvariantWordAlgebra N φ hφ q ≃ₐ[k] cocycleInvariants N φ hφ q :=
  .ofAlgHom (cocycleComparison N φ hφ q) (ιCocycle N φ hφ q (MonoidHom.id _))
    (AlgHom.ext fun F ↦ (cocycleComparison_ιCocycle N φ hφ q (MonoidHom.id _) F).trans
      (AlgHom.congr_fun (cocycleInvariantsMap_id N φ hφ) F))
    (algHom_ext_ιCocycle fun X ↦ AlgHom.ext fun F ↦
      (congrArg _ (cocycleComparison_ιCocycle N φ hφ q X.mark F)).trans
        (ιCocycle_cocycleInvariantsMap N φ hφ q X.mark (MonoidHom.id_comp _) F))

/-- The isomorphism for a free group is the comparison. -/
@[simp]
theorem freeGroupEquiv_apply (x : InvariantWordAlgebra N φ hφ q) :
    freeGroupEquiv N φ hφ q x = cocycleComparison N φ hφ q x :=
  (rfl)

/-- The inverse of the isomorphism for a free group is the structure map at the identity. -/
@[simp]
theorem freeGroupEquiv_symm_apply (F : cocycleInvariants N φ hφ q) :
    (freeGroupEquiv N φ hφ q).symm F = ιCocycle N φ hφ q (MonoidHom.id _) F :=
  (rfl)

end FreeGroup

section Eval

variable {N φ hφ q} {R S : CommAlgCat.{a} k}

/-- The evaluation of the invariant word algebra at a crossed cocycle `c` with values in `N(R)`. The
class of `f` at `γ` goes to the value of `f` at the tuple of the elements `(c (γ i), q (γ i))`. -/
def evalCocycle (c : CrossedCocycle ((φ R).comp q)) : InvariantWordAlgebra N φ hφ q →ₐ[k] R :=
  ((Pi.evalAlgHom k _ c).comp (Pi.evalAlgHom k _ R)).comp <|
    (cocycleInvariants N φ hφ q).val.comp (cocycleComparison N φ hφ q)

/-- The evaluation at `c` is the value at `c` of the invariant function of the comparison. -/
theorem evalCocycle_apply (c : CrossedCocycle ((φ R).comp q)) (x : InvariantWordAlgebra N φ hφ q) :
    evalCocycle c x = (cocycleComparison N φ hφ q x).val R c :=
  (rfl)

/-- The evaluation of a generator class. -/
@[simp]
theorem evalCocycle_ι (c : CrossedCocycle ((φ R).comp q)) (γ : Fin n → Γ)
    (f : invariants N φ hφ n) :
    evalCocycle c (ι N φ hφ q γ f) = f.val R (c.toSemidirectHom ∘ γ) := by
  rw [evalCocycle_apply, cocycleComparison_ι_apply]

/-- Gauge equivalent crossed cocycles give the same evaluation. -/
@[simp]
theorem evalCocycle_smul (g : N.obj R) (c : CrossedCocycle ((φ R).comp q)) :
    evalCocycle (hφ := hφ) (g • c) = evalCocycle c :=
  AlgHom.ext fun x ↦ by
    rw [evalCocycle_apply, evalCocycle_apply]
    exact (mem_cocycleInvariants.mp (cocycleComparison N φ hφ q x).property).2 R g c

/-- The evaluation is natural in the coefficient algebra. -/
theorem evalCocycle_map (f : R ⟶ S) (c : CrossedCocycle ((φ R).comp q)) :
    evalCocycle (hφ := hφ) (c.map (N.map f).hom fun γ n ↦ hφ f (q γ) n) =
      f.hom.comp (evalCocycle c) :=
  AlgHom.ext fun x ↦ by
    rw [AlgHom.comp_apply, evalCocycle_apply, evalCocycle_apply]
    exact ((mem_cocycleInvariants.mp (cocycleComparison N φ hφ q x).property).1 f c).symm

end Eval

end

end TauCeti.InvariantWordAlgebra
