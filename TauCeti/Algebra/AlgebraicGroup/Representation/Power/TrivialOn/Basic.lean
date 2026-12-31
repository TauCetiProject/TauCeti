/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Action
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Factor
public import TauCeti.Algebra.Group.Subgroup.Pi
public import TauCeti.CategoryTheory.Action.TrivialOn.Extension
public import TauCeti.CategoryTheory.Monoidal.TensorPow.RetractHull
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric
import TauCeti.Logic.Function.Extend

/-!
# Trivial actions on the values of a coherent action

Let `G` be an affine group over `R`, let `Γ` be a monoid and let `C` be an `R`-linear category. A
coherent action `T : PowerRepAction R H Γ (C ⥤ C)` of the representations of the powers of `G` on
`C` gives, for each object `A` of `C` and each representation `V` of `G^I`, an object `T_V(A)` with
an action of `I → Γ`. When `G` is the dual group and `Γ` is the Weil group, these are the Hecke
operators.

Let `P` be a submonoid of `Γ`. This file studies the representations `V` of `G^I` such that `P^I`
acts trivially on `T_V(A)`. For example, `P` can be an open subgroup of the wild inertia group. The
main statement is that this class is closed under tensor products. This is not formal:
`T_{V ⊗ W}(A)` is `T_W(T_V(A))`, and the hypothesis on `W` is about `T_W(A)` and not about
`T_W(T_V(A))`. The proof first treats the external tensor product `V ⊠ W`, for which `V` and `W`
have separate legs. For the legs of `W` it uses that `T_{V ⊠ W}(A)` is also `T_V(T_W(A))`. The
tensor product `V ⊗ W` is the restriction of `V ⊠ W` to the diagonal.

It follows that, if `P` acts trivially on `T_U(A)` for one representation `U` of `G`, with one leg,
then `P^I` acts trivially on `T_V(A)` for all retracts `V` of finite sums of tensor powers of
`⨁ i, U_i`, where `U_i` is the representation `U` of the factor `i` of `G^I`.

There are also two criteria in a triangulated category `C`. They apply if `R` is a noetherian
`𝔞`-adic ring with `𝔞` in the Jacobson radical, for example `ℤ_ℓ`, and `P` is the image of a group
whose pro-order is invertible in `R`. In the first, `T_V(A)` is the middle of a distinguished
triangle, and the group acts FG-continuously on it through each leg: for each leg, the map from the
group to the `R`-module of endomorphisms is FG-continuous (`TauCeti.FGContinuous`). In the second,
`T_V(A)` is compact and a homotopy colimit of stages on which the group acts in this way. The
triangles and the homotopy colimit are hypotheses: this file does not assume that `T` is exact, and
it does not construct them from an extension or from a resolution of `V`. For equivariantly exact
`T` see `TauCeti.Algebra.AlgebraicGroup.Representation.Power.TrivialOn.Resolution`.

## Main definitions

* `TauCeti.PowerRepAction.actionAt T I A`: the functor `V ↦ T_V(A)` to the objects of `C` with an
  action of `I → Γ`.
* `TauCeti.PowerRepAction.isTrivialOn T P I A`: the class of the representations `V` of `G^I` such
  that `P^I` acts trivially on `T_V(A)`.

## Main results

* `TauCeti.PowerRepAction.isTrivialOn_externalTensor`: if `P^I` acts trivially on `T_V(A)` and `P^J`
  acts trivially on `T_W(A)`, then `P^(I ⊕ J)` acts trivially on `T_{V ⊠ W}(A)`.
* `TauCeti.PowerRepAction.isMonoidal_isTrivialOn`: the class contains the trivial representation and
  is closed under tensor products. It is also closed under retracts and finite sums.
* `TauCeti.PowerRepAction.isTrivialOn_eq_inverseImage_essImage_res`: for a normal subgroup `P`, the
  class consists of the representations for which the action on `T_V(A)` descends to the quotient by
  `P^I`.
* `TauCeti.PowerRepAction.isTrivialOn_repPullbackProjective_iff`: the pullback of representations
  along an injective map of legs preserves and reflects the triviality.
* `TauCeti.PowerRepAction.isTrivialOn_repFactorProjective_iff`: for a representation of a factor of
  `G^I`, only the leg of this factor matters.
* `TauCeti.PowerRepAction.isTrivialOn_mrange_of_distTriang`: under these hypotheses on `R` and `P`,
  if `V' ⟶ V ⟶ V''` gives a distinguished triangle on the values at `A`, the action on `T_V(A)`
  through each leg is FG-continuous, and `P^I` acts trivially on `T_{V'}(A)` and `T_{V''}(A)`, then
  it acts trivially on `T_V(A)`.
* `TauCeti.PowerRepAction.isTrivialOn_mrange_of_filtration`: under the same hypotheses on `R` and
  `P`, let `T_V(A)` be compact and a homotopy colimit of stages on which the action through each leg
  is FG-continuous, and whose successive cones are shifts of `T_{W n}(A)`. If `P^I` acts trivially
  on the first stage and on each `T_{W n}(A)`, then it acts trivially on `T_V(A)`.
* `TauCeti.PowerRepAction.tensorPowRetractHull_le_isTrivialOn`: the reduction to one leg.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Corollary IX.2.4 and Section IX.5](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory Limits MonoidalCategory CommHopfAlgCat Pretriangulated

universe u v w x

attribute [local instance] endofunctorMonoidalCategory

namespace TauCeti.PowerRepAction

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} {Γ : Type v} [Monoid Γ]
  {C : Type w} [Category.{x} C] [Preadditive C] [Linear R C]
  (T : PowerRepAction R H Γ (C ⥤ C)) (P : Submonoid Γ) {I J : Type} [Finite I] [Finite J] (A : C)

variable (I) in
/-- The functor which takes a representation `V` of `G^I` to the object `T_V(A)` with its action of
`I → Γ`. -/
-- An abbreviation, so that the instances for the two functors apply.
noncomputable abbrev actionAt : PowerRep R H I ⥤ Action C (I → Γ) :=
  T.functor I ⋙ ((evaluation C C).obj A).mapAction (I → Γ)

/-- An element of `I → Γ` acts on `T_V(A)` by the component at `A` of its action on `T_V`. -/
theorem actionAt_obj_ρ_asHom (V : PowerRep R H I) (γ : I → Γ) :
    (((T.actionAt I A).obj V).ρ γ).asHom = (((T.functor I).obj V).ρ γ).asHom.app A :=
  Functor.mapAction_obj_ρ_apply_asHom _ _ _ _

variable (I) in
/-- The class of the representations `V` of `G^I` such that `P^I` acts trivially on `T_V(A)`. -/
def isTrivialOn : ObjectProperty (PowerRep R H I) :=
  (Action.trivialOnSet C (Set.univ.pi fun _ : I ↦ (P : Set Γ))).inverseImage
    (T.actionAt I A)

variable {T P A} {V : PowerRep R H I} {W : PowerRep R H J}

theorem isTrivialOn_iff_actionAt : T.isTrivialOn P I A V ↔
    Action.trivialOnSet C (Set.univ.pi fun _ : I ↦ (P : Set Γ)) ((T.actionAt I A).obj V) :=
  (Iff.rfl)

theorem isTrivialOn_iff : T.isTrivialOn P I A V ↔
    ∀ γ : I → Γ, (∀ i, γ i ∈ P) → (((T.functor I).obj V).ρ γ).asHom.app A = 𝟙 _ :=
  Action.trivialOnSet_iff_asHom.trans <| forall_congr' fun γ ↦ imp_congr Set.mem_univ_pi <| by
    rw [actionAt_obj_ρ_asHom]
    -- The two identities are of `T_V(A)`, by `Functor.mapAction_obj_V`.
    rfl

/-- If a submonoid acts trivially, then so does each smaller submonoid. -/
theorem isTrivialOn_antitone : Antitone fun P ↦ T.isTrivialOn P I A :=
  fun _ _ h _ hV ↦ isTrivialOn_iff.mpr fun γ hγ ↦ isTrivialOn_iff.mp hV γ fun i ↦ h (hγ i)

/-- It is enough to test the triviality on the elements of `P` for one leg at a time. -/
theorem isTrivialOn_iff_mulSingle [DecidableEq I] : T.isTrivialOn P I A V ↔
    ∀ i, ∀ x ∈ P, (((T.functor I).obj V).ρ (Pi.mulSingle i x)).asHom.app A = 𝟙 _ := by
  refine ⟨fun h i x hx ↦ isTrivialOn_iff.mp h _ ?_, fun h ↦
    isTrivialOn_iff_actionAt.mpr <| Action.trivialOnSet_pi_iff.mpr fun i ↦
      Action.trivialOnSet_iff_asHom.mpr ?_⟩
  · exact fun j ↦ (Submonoid.mulSingle_mem_pi (I := Set.univ) (S := fun _ ↦ P) i x).mpr
      (fun _ ↦ hx) j trivial
  · rintro _ ⟨x, hx, rfl⟩
    -- The two identities are of `T_V(A)`, by `Functor.mapAction_obj_V`.
    exact (actionAt_obj_ρ_asHom ..).trans (h i x hx)

/-- For the image `P` of a homomorphism `φ : K →* Γ`, it is enough to test the triviality on the
elements `φ x` for one leg at a time. -/
theorem isTrivialOn_mrange_eq {K : Type*} [Monoid K] (φ : K →* Γ) [DecidableEq I] :
    T.isTrivialOn (MonoidHom.mrange φ) I A =
      (Action.trivialOnSet C (Set.range fun p : I × K ↦ Pi.mulSingle p.1 (φ p.2))).inverseImage
        (T.actionAt I A) := by
  ext V
  rw [isTrivialOn_iff_actionAt, Action.trivialOnSet_pi_mrange_iff]
  simp [Action.trivialOnSet_iff]

/-- The class of the representations at which `P` acts trivially is closed under retracts. -/
instance : (T.isTrivialOn P I A).IsStableUnderRetracts :=
  inferInstanceAs (ObjectProperty.inverseImage _ _).IsStableUnderRetracts

/-- The class of the representations at which `P` acts trivially is closed under finite sums. -/
instance : (T.isTrivialOn P I A).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ :=
    { limitsOfShape_le := fun _ ⟨c⟩ ↦ isTrivialOn_iff_actionAt.mpr <|
        Action.trivialOnSet_of_isLimit (c := (T.actionAt I A).mapCone ⟨_, c.π⟩)
          ((isLimitOfPreserves (T.actionAt I A ⋙ Action.forget C (I → Γ)) c.isLimit).ofIsoLimit
            (Functor.mapConeMapCone _).symm)
          fun j ↦ isTrivialOn_iff_actionAt.mp (c.prop_diag_obj j) }

/-- If `P` acts trivially on `T_V(A)`, then it acts trivially on `T_V(B)` for each retract `B` of
`A`. -/
theorem isTrivialOn_of_retract {B : C} (r : Retract B A) (hV : T.isTrivialOn P I A V) :
    T.isTrivialOn P I B V := isTrivialOn_iff.mpr fun γ hγ ↦ by
  rw [← cancel_epi (((T.functor I).obj V).V.map r.r), NatTrans.naturality,
    isTrivialOn_iff.mp hV γ hγ, Category.id_comp, Category.comp_id]

/-- **Descent to the quotient.** A normal subgroup `P` of a group `Γ` acts trivially on `T_V(A)`
through each leg exactly when the action of `I → Γ` on `T_V(A)` comes from an action of the quotient
by `P^I`. -/
theorem isTrivialOn_eq_inverseImage_essImage_res {Γ : Type v} [Group Γ]
    {T : PowerRepAction R H Γ (C ⥤ C)} (P : Subgroup Γ) [P.Normal] :
    T.isTrivialOn P.toSubmonoid I A =
      (Action.res C (QuotientGroup.mk' (Subgroup.pi Set.univ fun _ : I ↦ P))).essImage.inverseImage
        (T.actionAt I A) := by
  rw [isTrivialOn, ← Action.trivialOnSet_eq_essImage_res, Subgroup.coe_pi,
    Subgroup.coe_toSubmonoid]

/-! ### Change of the legs -/

variable (T A) in
/-- The value at `A` of the comparison for a map `f : I → J` of legs: `T_{f^* V}(A)` is `T_V(A)`, on
which `γ : J → Γ` acts as `γ ∘ f`. -/
noncomputable def actionAtPullbackIso (f : I → J) :
    repPullbackProjective R H f ⋙ T.actionAt J A ≅
      T.actionAt I A ⋙ Action.res C (funLeftMonoidHom Γ f) :=
  -- By definition, composition of functors is associative, and restriction of the action commutes
  -- with the evaluation at `A`.
  Functor.isoWhiskerRight (T.pullbackIso f) (((evaluation C C).obj A).mapAction (J → Γ))

/-- The underlying morphism of `actionAtPullbackIso` is the component at `A` of the comparison. -/
@[simp]
theorem actionAtPullbackIso_hom_app_hom (f : I → J) (V : PowerRep R H I) :
    ((T.actionAtPullbackIso A f).hom.app V).hom = ((T.pullbackIso f).hom.app V).hom.app A :=
  (rfl)

/-- The underlying morphism of the inverse of `actionAtPullbackIso` is the component at `A` of the
inverse comparison. -/
@[simp]
theorem actionAtPullbackIso_inv_app_hom (f : I → J) (V : PowerRep R H I) :
    ((T.actionAtPullbackIso A f).inv.app V).hom = ((T.pullbackIso f).inv.app V).hom.app A :=
  (rfl)

/-- The pullback along a map of legs preserves the triviality. -/
theorem isTrivialOn_repPullbackProjective (f : I → J) (hV : T.isTrivialOn P I A V) :
    T.isTrivialOn P J A ((repPullbackProjective R H f).obj V) := by
  rw [isTrivialOn_iff_actionAt] at hV ⊢
  refine (Action.trivialOnSet C _).prop_of_iso ((T.actionAtPullbackIso A f).app V).symm ?_
  rw [Functor.comp_obj, Action.trivialOnSet_res_obj_iff]
  refine Action.trivialOnSet_antitone _ ?_ _ hV
  rintro _ ⟨γ, hγ, rfl⟩ i -
  rw [funLeftMonoidHom_apply]
  exact hγ (f i) trivial

/-- The pullback along an injective map of legs preserves and reflects the triviality. -/
theorem isTrivialOn_repPullbackProjective_iff {f : I → J} (hf : Function.Injective f) :
    T.isTrivialOn P J A ((repPullbackProjective R H f).obj V) ↔ T.isTrivialOn P I A V := by
  refine ⟨fun h ↦ ?_, isTrivialOn_repPullbackProjective f⟩
  rw [isTrivialOn_iff_actionAt] at h ⊢
  have h := (Action.trivialOnSet C _).prop_of_iso ((T.actionAtPullbackIso A f).app V) h
  rw [Functor.comp_obj, Action.trivialOnSet_res_obj_iff] at h
  refine Action.trivialOnSet_antitone _ (fun γ hγ ↦ ?_) _ h
  refine ⟨Function.extend f γ 1, fun j _ ↦ ?_, ?_⟩
  · exact Function.extend_mem (S := fun _ ↦ (P : Set Γ)) f (fun i ↦ hγ i trivial)
      (fun _ ↦ P.one_mem) j
  · rw [funLeftMonoidHom_apply, Function.extend_comp hf]

/-- Let `V` be a representation of `G`. Then `P^I` acts trivially on the value at the representation
`V` of the factor `i` of `G^I` exactly when `P` acts trivially on `T_V(A)`, for one leg. -/
theorem isTrivialOn_repFactorProjective_iff
    {V : (FGComoduleCat.isProjective.{u, u, u} R H).FullSubcategory} (i : I) :
    T.isTrivialOn P I A ((repFactorProjective R H i).obj V) ↔
      T.isTrivialOn P Unit A ((repFactorProjective R H ()).obj V) := by
  rw [← isTrivialOn_repPullbackProjective_iff (f := fun _ : Unit ↦ i)
    (Function.injective_of_subsingleton _)]
  -- The two functors in the comparison are applied to `V` successively, by `Functor.comp_obj`.
  exact ((T.isTrivialOn P I A).prop_iff_of_iso
    ((repFactorProjectivePullbackIso R H (fun _ : Unit ↦ i) ()).app V)).symm

/-! ### Tensor products -/

/-- Let `S` act trivially on `T_X(A)`, and trivially on the functor `T_Y`. Then `S` acts trivially
on `T_{X ⊗ Y}(A)`, which is `T_Y(T_X(A))`. -/
theorem trivialOnSet_actionAt_tensorObj_of_functor_right {S : Set (I → Γ)} {X Y : PowerRep R H I}
    (hX : Action.trivialOnSet C S ((T.actionAt I A).obj X))
    (hY : Action.trivialOnSet (C ⥤ C) S ((T.functor I).obj Y)) :
    Action.trivialOnSet C S ((T.actionAt I A).obj (X ⊗ Y)) :=
  -- By `Functor.comp_obj`, `T.actionAt I A` is evaluation at `A` after `T.functor I`.
  (Action.trivialOnSet C S).prop_of_iso
    ((((evaluation C C).obj A).mapAction (I → Γ)).mapIso (Functor.Monoidal.μIso (T.functor I) X Y))
    (Action.trivialOnSet_mapAction_evaluation_tensorObj hX hY)

/-- Let `S` act trivially on the functor `T_X`, and trivially on `T_Y(A)`. Then `S` acts trivially
on `T_{X ⊗ Y}(A)`. By the symmetry of the tensor product of representations, this object is also
`T_X(T_Y(A))`. -/
theorem trivialOnSet_actionAt_tensorObj_of_functor_left {S : Set (I → Γ)} {X Y : PowerRep R H I}
    (hX : Action.trivialOnSet (C ⥤ C) S ((T.functor I).obj X))
    (hY : Action.trivialOnSet C S ((T.actionAt I A).obj Y)) :
    Action.trivialOnSet C S ((T.actionAt I A).obj (X ⊗ Y)) :=
  (Action.trivialOnSet C S).prop_of_iso ((T.actionAt I A).mapIso (β_ Y X))
    (trivialOnSet_actionAt_tensorObj_of_functor_right hY hX)

/-- **External tensor products.** If `P^I` acts trivially on `T_V(A)` and `P^J` acts trivially on
`T_W(A)`, then `P^(I ⊕ J)` acts trivially on `T_{V ⊠ W}(A)`. -/
theorem isTrivialOn_externalTensor (hV : T.isTrivialOn P I A V) (hW : T.isTrivialOn P J A W) :
    T.isTrivialOn P (I ⊕ J) A (PowerRep.externalTensor V W) := by
  classical
  have hV' := Action.trivialOnSet_pi_iff.mp
    (isTrivialOn_iff_actionAt.mp (isTrivialOn_repPullbackProjective (Sum.inl : I → I ⊕ J) hV))
  have hW' := Action.trivialOnSet_pi_iff.mp
    (isTrivialOn_iff_actionAt.mp (isTrivialOn_repPullbackProjective (Sum.inr : J → I ⊕ J) hW))
  -- A leg of `V` acts trivially on the functor of `W`, and a leg of `W` on the functor of `V`.
  refine isTrivialOn_iff_actionAt.mpr (Action.trivialOnSet_pi_iff.mpr ?_)
  rintro (i | j)
  · refine trivialOnSet_actionAt_tensorObj_of_functor_right (hV' _) (Action.trivialOnSet_iff.mpr ?_)
    rintro _ ⟨x, -, rfl⟩
    exact T.ρ_repPullbackProjective_eq_one (by ext; simp) W
  · refine trivialOnSet_actionAt_tensorObj_of_functor_left (Action.trivialOnSet_iff.mpr ?_) (hW' _)
    rintro _ ⟨x, -, rfl⟩
    exact T.ρ_repPullbackProjective_eq_one (by ext; simp) V

/-- **Tensor products.** The class of the representations `V` of `G^I` such that `P^I` acts
trivially on `T_V(A)` contains the trivial representation and is closed under tensor products. -/
instance isMonoidal_isTrivialOn : (T.isTrivialOn P I A).IsMonoidal where
  prop_unit := isTrivialOn_iff.mpr fun γ _ ↦ by rw [ρ_tensorUnit, NatTrans.id_app]
  prop_tensor V W hV hW := isTrivialOn_iff_actionAt.mpr <|
    -- By `Functor.comp_obj`, `T.actionAt I A` is evaluation at `A` after `T.functor I`.
    (Action.trivialOnSet C _).prop_of_iso
      ((((evaluation C C).obj A).mapAction (I → Γ)).mapIso
        (T.diagonalFusionIso V W ≪≫ Functor.Monoidal.μIso (T.functor I) V W))
      (isTrivialOn_iff_actionAt.mp <|
        isTrivialOn_repPullbackProjective (Sum.elim id id) (isTrivialOn_externalTensor hV hW))

/-! ### Distinguished triangles and homotopy colimits -/

section Continuous

variable [TopologicalSpace R] [IsNoetherianRing R] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {𝔞 : Ideal R} {K : Type*} [Group K] [TopologicalSpace K] {φ : K →* Γ}

/-- **Distinguished triangles.** Let `R` be a noetherian `𝔞`-adic ring with `𝔞` in the Jacobson
radical, and let `K` be a group whose pro-order is invertible in `R`. Let `V' ⟶ V ⟶ V''` be
morphisms of representations which give the first two morphisms of a distinguished triangle on the
values at `A`. Suppose that `K` acts FG-continuously on `T_V(A)` through each leg. Let `P` be the
image of `K`. If `P^I` acts trivially on `T_{V'}(A)` and `T_{V''}(A)`, then it acts trivially on
`T_V(A)`. -/
theorem isTrivialOn_mrange_of_distTriang [DecidableEq I] (h𝔞 : IsAdic 𝔞)
    (h𝔞j : 𝔞 ≤ Ring.jacobson R) (hK : HasUnitProOrder R K) {V' V'' : PowerRep R H I}
    (f : V' ⟶ V) (q : V ⟶ V'')
    {δ : ((T.actionAt I A).obj V'').V ⟶ ((T.actionAt I A).obj V').V⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((T.actionAt I A).map f).hom ((T.actionAt I A).map q).hom δ ∈ distTriang C)
    (hφ : ∀ i, FGContinuous R fun x ↦ ((T.actionAt I A).obj V).ρ (Pi.mulSingle i (φ x)))
    (h' : T.isTrivialOn (MonoidHom.mrange φ) I A V')
    (h'' : T.isTrivialOn (MonoidHom.mrange φ) I A V'') :
    T.isTrivialOn (MonoidHom.mrange φ) I A V := by
  rw [isTrivialOn_iff_actionAt, Action.trivialOnSet_pi_mrange_iff] at h' h'' ⊢
  exact fun i ↦ Action.trivialOnSet_range_of_distTriang h𝔞 h𝔞j hK _ _ hT (hφ i) (h' i) (h'' i)

/-- **Compact homotopy colimits.** Let `R` be a noetherian `𝔞`-adic ring with `𝔞` in the Jacobson
radical, and let `K` be a group whose pro-order is invertible in `R`. Let `T_V(A)` be compact and a
homotopy colimit of a sequential diagram `D` of objects on which `K` acts FG-continuously through
each leg, with equivariant morphisms `D.obj n ⟶ T_V(A)`. Suppose that the cone of
`D.obj n ⟶ D.obj (n + 1)` is a shift of `T_{W n}(A)` for a representation `W n`. Let `P` be the
image of `K`. If `P^I` acts trivially on the first stage `D.obj 0` and on each `T_{W n}(A)`, then it
acts trivially on `T_V(A)`. -/
theorem isTrivialOn_mrange_of_filtration [DecidableEq I] (h𝔞 : IsAdic 𝔞)
    (h𝔞j : 𝔞 ≤ Ring.jacobson R) (hK : HasUnitProOrder R K) {D : ℕ ⥤ Action C (I → Γ)}
    [HasCoproduct (D ⋙ Action.forget C (I → Γ)).obj] {W : ℕ → PowerRep R H I} {a : ℕ → ℤ}
    (q : ∀ n, D.obj (n + 1) ⟶
      ((shiftFunctor C (a n)).mapAction (I → Γ)).obj ((T.actionAt I A).obj (W n)))
    {δ : ∀ n, ((T.actionAt I A).obj (W n)).V⟦a n⟧ ⟶ (D.obj n).V⟦(1 : ℤ)⟧}
    (hT : ∀ n, Triangle.mk (D.map (homOfLE n.le_succ)).hom (q n).hom (δ n) ∈ distTriang C)
    (hφ : ∀ n i, FGContinuous R fun x ↦ (D.obj n).ρ (Pi.mulSingle i (φ x)))
    (h₀ : Action.trivialOnSet C (Set.univ.pi fun _ ↦ (MonoidHom.mrange φ : Set Γ)) (D.obj 0))
    (hW : ∀ n, T.isTrivialOn (MonoidHom.mrange φ) I A (W n))
    (c : ∀ n, D.obj n ⟶ (T.actionAt I A).obj V)
    {ε : ((T.actionAt I A).obj V).V ⟶ (∐ (D ⋙ Action.forget C (I → Γ)).obj)⟦(1 : ℤ)⟧}
    (hV : Triangle.mk (D ⋙ Action.forget C (I → Γ)).telescopeMap
      (Sigma.desc fun n ↦ (c n).hom) ε ∈ distTriang C)
    (hVc : IsCompactForCoproducts ((T.actionAt I A).obj V).V) :
    T.isTrivialOn (MonoidHom.mrange φ) I A V := by
  simp_rw [isTrivialOn_iff_actionAt, Action.trivialOnSet_pi_mrange_iff] at h₀ hW ⊢
  exact fun i ↦ Action.trivialOnSet_range_of_filtration h𝔞 h𝔞j hK q hT (hφ · i) (h₀ i)
    (fun n ↦ Action.trivialOnSet_mapAction_obj _ (hW n i)) c hV hVc

end Continuous

/-! ### Reduction to one leg -/

/-- **Reduction to one leg.** Let `U` be a representation of `G`, with one leg, such that `P` acts
trivially on `T_U(A)`. Let `V` be a retract of a finite sum of tensor powers of `⨁ i, U_i`, where
`U_i` is the representation `U` of the factor `i` of `G^I`. Then `P^I` acts trivially on
`T_V(A)`. -/
theorem tensorPowRetractHull_le_isTrivialOn {U : PowerRep R H Unit}
    (hU : T.isTrivialOn P Unit A U) :
    tensorPowRetractHull (⨁ fun i : I ↦ (repPullbackProjective R H fun _ : Unit ↦ i).obj U) ≤
      T.isTrivialOn P I A :=
  tensorPowRetractHull_le_iff.mpr <| (T.isTrivialOn P I A).prop_of_isLimit_fan
    (biproduct.isLimit _) fun _ ↦ isTrivialOn_repPullbackProjective _ hU

/-- If there is at least one leg, then the condition for one leg in
`tensorPowRetractHull_le_isTrivialOn` is also necessary. -/
theorem tensorPowRetractHull_le_isTrivialOn_iff [Nonempty I] {U : PowerRep R H Unit} :
    tensorPowRetractHull (⨁ fun i : I ↦ (repPullbackProjective R H fun _ : Unit ↦ i).obj U) ≤
      T.isTrivialOn P I A ↔ T.isTrivialOn P Unit A U := by
  refine ⟨fun h ↦ ?_, tensorPowRetractHull_le_isTrivialOn⟩
  let i := Classical.arbitrary I
  let F (i : I) := (repPullbackProjective R H fun _ : Unit ↦ i).obj U
  exact (isTrivialOn_repPullbackProjective_iff (Function.injective_of_subsingleton _)).mp <|
    (T.isTrivialOn P I A).prop_of_retract ((biproduct.bicone F).retract i)
      (tensorPowRetractHull_le_iff.mp h)

end TauCeti.PowerRepAction
