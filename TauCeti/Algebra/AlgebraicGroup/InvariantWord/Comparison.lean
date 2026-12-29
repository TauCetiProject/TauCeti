/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Colimit
import Mathlib.Algebra.Algebra.Shrink
import TauCeti.GroupTheory.FreeGroup.Basic

/-!
# Evaluation of the invariant word algebra on crossed cocycles

Let `N` be a group functor on commutative `k`-algebras with an action of `Q`, and let `q : Γ →* Q`
be a homomorphism of groups. In this file an *invariant function* is a function on points with
values in the coefficient algebra that is natural in this algebra and invariant under the group
functor `N`. The functor `N` acts on tuples in `N ⋊ Q` by conjugation, and on crossed cocycles by
gauge transformations. Invariance under conjugation by `Q` is not a condition.

An invariant function on `n`-tuples in `N ⋊ Q` and a tuple `γ` in `Γ` give an invariant function on
the crossed cocycles of `Γ` with values in `N`: a crossed cocycle `c` goes to the value at the tuple
of the elements `(c (γ i), q (γ i))`. This file defines the homomorphism from the invariant word
algebra to the invariant functions on crossed cocycles with these values.

For a group with a free basis of `n` letters this homomorphism is an isomorphism, because the tuple
of the letters is a terminal object of the category of marked tuples. For other groups this file
makes no claim. If `Γ` is a quotient of a free group `F`, then the crossed cocycles of `Γ` are a
subfunctor of those of `F`, and an invariant function on this subfunctor need not be the restriction
of an invariant function on the crossed cocycles of `F`.

The evaluation at one crossed cocycle is a homomorphism from the invariant word algebra to the
coefficient algebra. It depends only on the gauge orbit. This is how a Langlands parameter gives a
character of the excursion algebra. The evaluation is also constant along a curve: if a crossed
cocycle over an `R`-algebra `S` becomes gauge equivalent to the constant crossed cocycle of a
crossed cocycle `c` over `R` after an injective map `S → T`, then its evaluation is the evaluation
at `c`.

If `Q` acts trivially on `N`, then a homomorphism `ρ : Γ →* N(R)` is a crossed cocycle, and the
evaluation at `ρ` depends only on the conjugacy class of `ρ`.

## Main definitions

* `TauCeti.InvariantWordAlgebra.cocycleComparison`: the homomorphism to the invariant functions on
  the crossed cocycles of `Γ`.
* `TauCeti.InvariantWordAlgebra.freeGroupEquiv`: the comparison is an isomorphism for a
  free group of finite rank.
* `TauCeti.InvariantWordAlgebra.evalCocycle`: the evaluation at a crossed cocycle.
* `TauCeti.InvariantWordAlgebra.evalOfMonoidHom`: the evaluation at a homomorphism, for the
  trivial action.

## Main results

* `TauCeti.InvariantWordAlgebra.cocycleComparison_ι_apply`: the value on a generator class.
* `TauCeti.InvariantWordAlgebra.cocycleComparison_map`: naturality in the group `Γ`.
* `TauCeti.InvariantWordAlgebra.toCocycleInvariants_val_comapOfEq_lift`: the evaluation of a
  generator class is the value of an invariant function on the crossed cocycles of a free group.
* `TauCeti.InvariantWordAlgebra.evalCocycle_smul`: gauge invariance of the evaluation.
* `TauCeti.InvariantWordAlgebra.evalCocycle_map`: naturality in the coefficient algebra.
* `TauCeti.InvariantWordAlgebra.evalCocycle_comp_map`: naturality in the group `Γ`.
* `TauCeti.InvariantWordAlgebra.evalCocycle_ofMonoidHom`: the evaluation at the crossed cocycle of a
  homomorphism is the evaluation at the homomorphism.
* `TauCeti.InvariantWordAlgebra.evalCocycle_eq_comp_of_smul_map_eq` and
  `TauCeti.InvariantWordAlgebra.evalOfMonoidHom_eq_comp_of_conj_eq`: the evaluation is constant
  along a curve.
* `TauCeti.InvariantWordAlgebra.algebraMap_bijective_of_subsingleton`: for trivial `N`, and `k`
  small in the universe of the coefficient algebras, the invariant word algebra is the base ring.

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

/-- The homomorphism from the invariant word algebra to the functions on the crossed cocycles of `Γ`
that are natural in the coefficient algebra and invariant under the gauge action of `N`. The class
of `f` at a tuple `γ` goes to the function that sends a crossed cocycle `c` to the value of `f` at
the tuple of the elements `(c (γ i), q (γ i))` (`cocycleComparison_ι_apply`). -/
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

/-- The composite of the comparison with a structure map of the colimit. -/
@[simp]
theorem cocycleComparison_comp_ιCocycle (μ : FreeGroup (Fin n) →* Γ) :
    (cocycleComparison N φ hφ q).comp (ιCocycle N φ hφ q μ) = cocycleInvariantsMap N φ hφ μ rfl :=
  AlgHom.ext (cocycleComparison_ιCocycle N φ hφ q μ)

/-- The value of the comparison on a generator class. -/
@[simp]
theorem cocycleComparison_ι_apply (γ : Fin n → Γ) (f : invariants N φ hφ n) (R : CommAlgCat.{a} k)
    (c : CrossedCocycle ((φ R).comp q)) :
    (cocycleComparison N φ hφ q (ι N φ hφ q γ f)).val R c = f.val R (c.toSemidirectHom ∘ γ) := by
  -- The restriction `c.comap (FreeGroup.lift γ)` is a crossed cocycle for the homomorphism
  -- `q.comp (FreeGroup.lift γ)`: the two actions agree by `MonoidHom.comp_assoc`, which is `rfl`.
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
theorem cocycleComparison_comp_map {Γ' : Type*} [Group Γ'] {q' : Γ' →* Q} (g : Γ →* Γ')
    (hg : q'.comp g = q) :
    (cocycleComparison N φ hφ q').comp (map N φ hφ g hg) =
      (cocycleInvariantsMap N φ hφ g hg).comp (cocycleComparison N φ hφ q) :=
  algHom_ext_ιCocycle fun X ↦ AlgHom.ext fun F ↦ by
    simp only [AlgHom.comp_apply, map_ιCocycle, cocycleComparison_ιCocycle,
      cocycleInvariantsMap_cocycleInvariantsMap, MonoidHom.comp_id]

/-- The naturality of the comparison in the group, on elements. -/
@[simp]
theorem cocycleComparison_map {Γ' : Type*} [Group Γ'] {q' : Γ' →* Q} (g : Γ →* Γ')
    (hg : q'.comp g = q) (x : InvariantWordAlgebra N φ hφ q) :
    cocycleComparison N φ hφ q' (map N φ hφ g hg x) =
      cocycleInvariantsMap N φ hφ g hg (cocycleComparison N φ hφ q x) :=
  AlgHom.congr_fun (cocycleComparison_comp_map N φ hφ q g hg) x

section FreeGroup

variable (e : FreeGroup (Fin n) ≃* Γ)

/-- The structure map at a free basis is bijective, because the tuple of the basis is terminal. -/
private theorem bijective_ιCocycle : Function.Bijective (ιCocycle N φ hφ q e.toMonoidHom) := by
  have := (isColimitCocycleInvariantsCocone N φ hφ q).isIso_ι_app_of_isTerminal
    e.toMarkedTuple e.isTerminalToMarkedTuple
  let i := CommAlgCat.algEquivOfIso (asIso ((cocycleInvariantsCocone N φ hφ q).ι.app
    e.toMarkedTuple))
  -- By `cocycleInvariantsCocone_ι_app`, the component of the cocone is the structure map after
  -- `ULift.algEquiv`. The passage from the component to `i`, and the value `F` of `ULift.algEquiv`
  -- at `ULift.up F`, are definitional.
  have hi (F : cocycleInvariants N φ hφ (q.comp e.toMarkedTuple.mark)) :
      i (ULift.up F) = ιCocycle N φ hφ q e.toMarkedTuple.mark F :=
    congrArg (fun f ↦ f.hom (ULift.up F)) (cocycleInvariantsCocone_ι_app N φ hφ q e.toMarkedTuple)
  -- The mark of `e.toMarkedTuple` is `e.toMonoidHom`, by `MulEquiv.toMarkedTuple_mark`.
  refine ⟨fun F G h ↦ ULift.up_injective (i.injective ((hi F).trans (h.trans (hi G).symm))),
    fun x ↦ ?_⟩
  obtain ⟨F, hF⟩ := i.surjective x
  exact ⟨F.down, (hi F.down).symm.trans hF⟩

include e in
/-- For a free group with a finite basis, the comparison is bijective. -/
private theorem bijective_cocycleComparison :
    Function.Bijective (cocycleComparison N φ hφ q) := by
  refine (Function.Bijective.of_comp_iff _ (bijective_ιCocycle N φ hφ q e)).mp ?_
  convert (cocycleInvariantsCongr N φ hφ (η' := q) e rfl).bijective using 1
  exact funext fun F ↦ (cocycleComparison_ιCocycle N φ hφ q e.toMonoidHom F).trans
    (cocycleInvariantsCongr_apply N φ hφ e rfl F).symm

/-- **The invariant word algebra of a free group of finite rank.** If `e` is a free basis of `Γ`
with `n` letters, then the comparison with the invariant functions on crossed cocycles is an
isomorphism.
The inverse is the pullback along `e.symm`, followed by the structure map at `e`
(`freeGroupEquiv_symm_apply`). -/
def freeGroupEquiv : InvariantWordAlgebra N φ hφ q ≃ₐ[k] cocycleInvariants N φ hφ q :=
  .ofBijective (cocycleComparison N φ hφ q) (bijective_cocycleComparison N φ hφ q e)

/-- The isomorphism for a free group of finite rank is the comparison. -/
@[simp]
theorem freeGroupEquiv_apply (x : InvariantWordAlgebra N φ hφ q) :
    freeGroupEquiv N φ hφ q e x = cocycleComparison N φ hφ q x :=
  (rfl)

/-- The isomorphism for a free group of finite rank, as a homomorphism of algebras. -/
@[simp]
theorem toAlgHom_freeGroupEquiv :
    (freeGroupEquiv N φ hφ q e).toAlgHom = cocycleComparison N φ hφ q :=
  AlgHom.ext (freeGroupEquiv_apply N φ hφ q e)

/-- The inverse of the isomorphism for a free group of finite rank is the pullback along `e.symm`,
followed by the structure map at the free basis `e`. -/
@[simp]
theorem freeGroupEquiv_symm_apply (F : cocycleInvariants N φ hφ q) :
    (freeGroupEquiv N φ hφ q e).symm F = ιCocycle N φ hφ q e.toMonoidHom
      (cocycleInvariantsMap N φ hφ e.symm.toMonoidHom (by ext γ; simp) F) := by
  rw [AlgEquiv.symm_apply_eq, freeGroupEquiv_apply, cocycleComparison_ιCocycle,
    ← cocycleInvariantsCongr_apply N φ hφ e rfl, ← cocycleInvariantsCongr_symm_apply N φ hφ e rfl,
    AlgEquiv.apply_symm_apply]

/-- The inverse of the isomorphism for a free group of finite rank, as a homomorphism of
algebras. -/
@[simp]
theorem toAlgHom_symm_freeGroupEquiv :
    (freeGroupEquiv N φ hφ q e).symm.toAlgHom = (ιCocycle N φ hφ q e.toMonoidHom).comp
      (cocycleInvariantsMap N φ hφ e.symm.toMonoidHom (by ext γ; simp)) :=
  AlgHom.ext (freeGroupEquiv_symm_apply N φ hφ q e)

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

/-- The evaluation on the values of a structure map of the colimit. -/
@[simp]
theorem evalCocycle_ιCocycle (c : CrossedCocycle ((φ R).comp q)) (μ : FreeGroup (Fin n) →* Γ)
    (F : cocycleInvariants N φ hφ (q.comp μ)) :
    evalCocycle c (ιCocycle N φ hφ q μ F) = F.val R (c.comap μ) := by
  rw [evalCocycle_apply, cocycleComparison_ιCocycle]
  -- The restriction `c.comap μ` is a crossed cocycle for the homomorphism `q.comp μ`: the two
  -- actions agree by `MonoidHom.comp_assoc`, which is `rfl`.
  exact cocycleInvariantsMap_apply_eq N φ hφ μ rfl F c _ (CrossedCocycle.comap_apply c μ)

/-- Let `γ` be a tuple in `Γ`, and let `θ` be the homomorphism from the free group to `Q` with the
values `q (γ i)`. The value of the restriction of `f` at the pullback of `c` to the free group is
the evaluation of the class of `f` at `γ`. Here `θ` is a variable, so that the pullbacks along
several tuples with the same image in `Q` are crossed cocycles for the same action. -/
theorem toCocycleInvariants_val_comapOfEq_lift (c : CrossedCocycle ((φ R).comp q))
    {γ : Fin n → Γ} {θ : FreeGroup (Fin n) →* Q} (hθ : q.comp (FreeGroup.lift γ) = θ)
    (f : invariants N φ hφ n) :
    (toCocycleInvariants N φ hφ θ f).val R
        (c.comapOfEq (FreeGroup.lift γ) (by rw [MonoidHom.comp_assoc, hθ])) =
      evalCocycle c (ι N φ hφ q γ f) := by
  subst hθ
  rw [CrossedCocycle.comapOfEq_rfl, ← evalCocycle_ιCocycle, ιCocycle_toCocycleInvariants,
    FreeGroup.lift_comp_of]

/-- Gauge equivalent crossed cocycles give the same evaluation. -/
@[simp]
theorem evalCocycle_smul (g : N.obj R) (c : CrossedCocycle ((φ R).comp q)) :
    evalCocycle (hφ := hφ) (g • c) = evalCocycle c :=
  AlgHom.ext fun x ↦ by
    rw [evalCocycle_apply, evalCocycle_apply]
    exact (mem_cocycleInvariants.mp (cocycleComparison N φ hφ q x).property).2 R g c

/-- The evaluation is natural in the coefficient algebra. -/
@[simp]
theorem evalCocycle_map (f : R ⟶ S) (c : CrossedCocycle ((φ R).comp q)) :
    evalCocycle (hφ := hφ) (c.map (N.map f).hom fun γ n ↦ hφ f (q γ) n) =
      f.hom.comp (evalCocycle c) :=
  AlgHom.ext fun x ↦ by
    rw [AlgHom.comp_apply, evalCocycle_apply, evalCocycle_apply]
    exact ((mem_cocycleInvariants.mp (cocycleComparison N φ hφ q x).property).1 f c).symm

/-- The evaluation is natural in the group: for a homomorphism `g : Γ →* Γ'` over `Q`, the
evaluation at `c` after the map of invariant word algebras is the evaluation at the restriction of
`c` along `g`, as a crossed cocycle for the action through `q`. -/
@[simp]
theorem evalCocycle_comp_map {Γ' : Type*} [Group Γ'] {q' : Γ' →* Q} (g : Γ →* Γ')
    (hg : q'.comp g = q) (c : CrossedCocycle ((φ R).comp q')) :
    (evalCocycle c).comp (map N φ hφ g hg) =
      evalCocycle (c.comapOfEq g (by rw [MonoidHom.comp_assoc, hg])) :=
  AlgHom.ext fun x ↦ by
    rw [AlgHom.comp_apply, evalCocycle_apply, evalCocycle_apply, cocycleComparison_map,
      cocycleInvariantsMap_apply]

/-- The naturality of the evaluation in the group, on elements. -/
@[simp]
theorem evalCocycle_comp_map_apply {Γ' : Type*} [Group Γ'] {q' : Γ' →* Q} (g : Γ →* Γ')
    (hg : q'.comp g = q) (c : CrossedCocycle ((φ R).comp q')) (x : InvariantWordAlgebra N φ hφ q) :
    evalCocycle c (map N φ hφ g hg x) =
      evalCocycle (c.comapOfEq g (by rw [MonoidHom.comp_assoc, hg])) x :=
  AlgHom.congr_fun (evalCocycle_comp_map g hg c) x

/-- **The evaluation is constant along a curve.** Let `f : R ⟶ S` be a homomorphism of algebras and
let `j : S ⟶ T` be an injective one. If over `T` the crossed cocycle `P` with values in `N(S)` is
gauge equivalent to the crossed cocycle `c` with values in `N(R)`, then the evaluation at `P` is the
evaluation at `c`, followed by `f`. The gauge transformation needs to exist only over `T`. -/
theorem evalCocycle_eq_comp_of_smul_map_eq {T : CommAlgCat.{a} k} {f : R ⟶ S} {j : S ⟶ T}
    (hj : Function.Injective j.hom) {c : CrossedCocycle ((φ R).comp q)}
    {P : CrossedCocycle ((φ S).comp q)} {g : N.obj T}
    (h : g • c.map (N.map (f ≫ j)).hom (fun γ n ↦ hφ (f ≫ j) (q γ) n) =
      P.map (α' := (φ T).comp q) (N.map j).hom fun γ n ↦ hφ j (q γ) n) :
    evalCocycle (hφ := hφ) P = f.hom.comp (evalCocycle c) := by
  refine AlgHom.ext fun x ↦ hj ?_
  have h' := congrArg (fun d ↦ evalCocycle (hφ := hφ) d x) h
  simp only [evalCocycle_smul, evalCocycle_map, CommAlgCat.hom_comp, AlgHom.comp_apply] at h'
  exact h'.symm

/-- If `N` is trivial and `k` is small in the universe of the coefficient algebras, the invariant
word algebra is the base ring. -/
theorem algebraMap_bijective_of_subsingleton [∀ R, Subsingleton (N.obj R)] [Small.{a} k] :
    Function.Bijective (algebraMap k (InvariantWordAlgebra N φ hφ q)) := by
  let K : CommAlgCat.{a} k := .of k (Shrink.{a} k)
  let ψ := (Shrink.algEquiv k k).toAlgHom.comp
    (evalCocycle (hφ := hφ) (q := q) (R := K) (1 : CrossedCocycle ((φ K).comp q)))
  refine ⟨Function.LeftInverse.injective (g := ψ) ψ.commutes, fun x ↦ ?_⟩
  induction x using induction_on with
  | ι γ f =>
    obtain ⟨g, rfl⟩ := componentFunctions_surjective_of_subsingleton f
    exact ⟨_, (ι_componentFunctions N φ hφ γ g).symm⟩

end Eval

section EvalHom

variable {N q} {R S : CommAlgCat.{a} k}
variable {hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (a : R ⟶ T) (s : Q) (x : N.obj R),
  N.map a ((1 : Q →* MulAut (N.obj R)) s x) = (1 : Q →* MulAut (N.obj T)) s (N.map a x)}

/-- The evaluation of the invariant word algebra at a homomorphism `ρ : Γ →* N(R)`, if `Q` acts
trivially on `N`. The class of `f` at `γ` goes to the value of `f` at the tuple of the elements
`(ρ (γ i), q (γ i))`. -/
def evalOfMonoidHom (ρ : Γ →* N.obj R) : InvariantWordAlgebra N (fun _ ↦ 1) hφ q →ₐ[k] R :=
  evalCocycle (CrossedCocycle.ofMonoidHom ρ fun _ _ ↦ by simp)

/-- The evaluation at the crossed cocycle of a homomorphism is the evaluation at the
homomorphism. -/
@[simp]
theorem evalCocycle_ofMonoidHom (ρ : Γ →* N.obj R) (h) :
    evalCocycle (φ := fun _ ↦ 1) (hφ := hφ) (q := q) (CrossedCocycle.ofMonoidHom ρ h) =
      evalOfMonoidHom ρ :=
  (rfl)

/-- The evaluation of a generator class at a homomorphism. -/
@[simp]
theorem evalOfMonoidHom_ι (ρ : Γ →* N.obj R) (γ : Fin n → Γ) (f : invariants N (fun _ ↦ 1) hφ n) :
    evalOfMonoidHom ρ (ι N (fun _ ↦ 1) hφ q γ f) = f.val R fun i ↦ ⟨ρ (γ i), q (γ i)⟩ := by
  rw [evalOfMonoidHom, evalCocycle_ι]
  exact congrArg (f.val R) <| funext fun i ↦ SemidirectProduct.ext
    ((CrossedCocycle.left_toSemidirectHom _ _).trans (CrossedCocycle.ofMonoidHom_apply ρ _ _))
    (CrossedCocycle.right_toSemidirectHom _ _)

/-- Conjugate homomorphisms give the same evaluation. -/
@[simp]
theorem evalOfMonoidHom_conj (g : N.obj R) (ρ : Γ →* N.obj R) :
    evalOfMonoidHom (hφ := hφ) (q := q) ((MulAut.conj g : N.obj R →* N.obj R).comp ρ) =
      evalOfMonoidHom ρ := by
  refine Eq.trans ?_ (evalCocycle_smul g _)
  exact congrArg _ (CrossedCocycle.ext fun γ ↦ by simp)

/-- The evaluation at a homomorphism is natural in the coefficient algebra. -/
@[simp]
theorem evalOfMonoidHom_map (f : R ⟶ S) (ρ : Γ →* N.obj R) :
    evalOfMonoidHom (hφ := hφ) (q := q) ((N.map f).hom.comp ρ) =
      f.hom.comp (evalOfMonoidHom ρ) := by
  rw [evalOfMonoidHom, evalOfMonoidHom, ← evalCocycle_map]
  exact congrArg _ (CrossedCocycle.ext fun γ ↦ by simp)

/-- The evaluation at a homomorphism is natural in the group. -/
@[simp]
theorem evalOfMonoidHom_comp_map {Γ' : Type*} [Group Γ'] {q' : Γ' →* Q} (g : Γ →* Γ')
    (hg : q'.comp g = q) (ρ : Γ' →* N.obj R) :
    (evalOfMonoidHom ρ).comp (map N (fun _ ↦ 1) hφ g hg) = evalOfMonoidHom (ρ.comp g) := by
  rw [evalOfMonoidHom, evalOfMonoidHom, evalCocycle_comp_map]
  refine congrArg _ (CrossedCocycle.ext fun γ ↦ ?_)
  exact (CrossedCocycle.comapOfEq_apply _ g _ γ).trans <|
    (CrossedCocycle.ofMonoidHom_apply ρ _ _).trans
      (CrossedCocycle.ofMonoidHom_apply (ρ.comp g) _ γ).symm

/-- The naturality of the evaluation at a homomorphism in the group, on elements. -/
@[simp]
theorem evalOfMonoidHom_comp_map_apply {Γ' : Type*} [Group Γ'] {q' : Γ' →* Q} (g : Γ →* Γ')
    (hg : q'.comp g = q) (ρ : Γ' →* N.obj R) (x : InvariantWordAlgebra N (fun _ ↦ 1) hφ q) :
    evalOfMonoidHom ρ (map N (fun _ ↦ 1) hφ g hg x) = evalOfMonoidHom (ρ.comp g) x :=
  AlgHom.congr_fun (evalOfMonoidHom_comp_map g hg ρ) x

/-- **The evaluation at a homomorphism is constant along a curve.** Let `f : R ⟶ S` be a
homomorphism of algebras and let `j : S ⟶ T` be an injective one. If a point of `N(T)` conjugates
the image of `ρ : Γ →* N(R)` to the image of `P : Γ →* N(S)`, then the evaluation at `P` is the
evaluation at `ρ`, followed by `f`. -/
theorem evalOfMonoidHom_eq_comp_of_conj_eq {T : CommAlgCat.{a} k} {f : R ⟶ S} {j : S ⟶ T}
    (hj : Function.Injective j.hom) {ρ : Γ →* N.obj R} {P : Γ →* N.obj S} {g : N.obj T}
    (h : ∀ γ, g * N.map (f ≫ j) (ρ γ) * g⁻¹ = N.map j (P γ)) :
    evalOfMonoidHom (hφ := hφ) (q := q) P = f.hom.comp (evalOfMonoidHom ρ) :=
  evalCocycle_eq_comp_of_smul_map_eq hj (g := g) <| CrossedCocycle.ext fun γ ↦ by
    simpa using h γ

end EvalHom

end

end TauCeti.InvariantWordAlgebra
