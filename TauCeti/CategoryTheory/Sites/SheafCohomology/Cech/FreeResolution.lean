/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WitnessCocycle
public import TauCeti.CategoryTheory.ObjectProperty.Resolved
public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
public import TauCeti.CategoryTheory.Sites.Hypercover.One
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

/-!
# The free resolution of a covering family

Let `E` be a family of morphisms `E.X i ⟶ U` in a category `C` with a topology, and write `ℤ[V]` for
the free abelian sheaf on `V`. This file defines abelian sheaves `cechFreeSheaf E J n` for `n : ℕ`
and a morphism `cechFreeSheafπ E J` from the one with `n = 1` to `ℤ[U]`. When `E` is a covering, it
proves that this morphism is an epimorphism, and that its kernel has a resolution, in the sense of
`CategoryTheory.ObjectProperty.IsResolved`, by the sheaves with `n ≥ 2`. The resolution is given
only by its existence: the file defines no differentials between these sheaves.

No fibre products need to exist. The sheaf `cechFreeSheaf E J n` is the free abelian sheaf on the
presheaf of sets `cechPresheaf E n`, whose sections over `W` are the morphisms `W ⟶ U` together with
`n` lifts to members of `E`. This is the presheaf `CategoryTheory.Witnessed.functor` of the relation
between a morphism to `U` and its lifts. The free abelian presheaves on these form an exact complex
with the boundary maps `CategoryTheory.Witnessed.boundary`, by
`CategoryTheory.Witnessed.shortExact_boundaryFromCoker`, and sheafification is exact. When the fibre
products of `n` members of `E` over `U` exist, `cechPresheaf E n` is the coproduct of the presheaves
which they represent, so for finite `E` the sheaf `cechFreeSheaf E J n` is the finite biproduct of
the free abelian sheaves on these fibre products.

The files on Čech complexes in `TauCeti/CategoryTheory/Sites/SheafCohomology/Cech` take a family in
a category with finite products. The construction here asks only for the fibre products of members
of `E`, and only for the description of the sheaves as biproducts.

## Main definitions

* `CategoryTheory.PreZeroHypercover.cechLifts`: the presheaf of morphisms to a member of the
  family, with its map `CategoryTheory.PreZeroHypercover.cechLiftsπ` to the presheaf represented
  by `U`.
* `CategoryTheory.PreZeroHypercover.cechPresheaf`: the presheaf of morphisms to `U` with `n` lifts.
* `CategoryTheory.PreZeroHypercover.cechFreeSheaf`: the free abelian sheaf on `cechPresheaf E n`.
* `CategoryTheory.PreZeroHypercover.cechFreeSheafπ`: the augmentation, from the sheaf with one
  lift to the free abelian sheaf on `U`. `cechFreeSheafπ_eq` describes it by the presheaves of
  sets, and `freeSheafFunctor_map_comp_cechFreeSheafπ` computes its composite with the map from
  the free abelian sheaf on `V` given by a lift of `V ⟶ U`.

## Main results

* `CategoryTheory.PreZeroHypercover.isColimitCechCofan`: `cechPresheaf E n` as a coproduct of
  representable presheaves.
* `CategoryTheory.PreZeroHypercover.isBilimitCechFreeSheafBicone`: `cechFreeSheaf E J n` as a finite
  biproduct.
* `CategoryTheory.PreZeroHypercover.exists_shortExact_cechFreeSheafπ`: for a covering family, the
  augmentation is an epimorphism whose kernel is resolved by the sheaves with more lifts.

## References

* [Stacks: Tag 03AU](https://stacks.math.columbia.edu/tag/03AU), Lemma 21.9.6, for the free complex
  of a family.
-/

public section

noncomputable section

universe v u

open CategoryTheory Limits Opposite TauCeti.CategoryTheory

namespace CategoryTheory.PreZeroHypercover

/-! ### The presheaves of lifts to a family of morphisms -/

section Presheaf

variable {C : Type u} [Category.{v} C] {U : C} (E : PreZeroHypercover.{v} U)

variable {E} in
/-- Equal morphisms to the member `i` of the family give equal pairs with first component `i`. -/
private lemma sigmaMk_congr {W : C} {i : E.I₀} {s t : W ⟶ E.X i} (h : s = t) :
    (⟨i, s⟩ : Σ i, (W ⟶ E.X i)) = ⟨i, t⟩ :=
  congrArg _ h

/-- The presheaf whose sections over `W` are the morphisms from `W` to a member of the family `E`:
the coproduct of the presheaves represented by the members. -/
@[expose, simps]
def cechLifts : Cᵒᵖ ⥤ Type v where
  obj W := Σ i : E.I₀, (W.unop ⟶ E.X i)
  map r := TypeCat.ofHom fun x ↦ ⟨x.1, r.unop ≫ x.2⟩
  map_id _ := by
    exact ConcreteCategory.hom_ext _ _ fun x ↦ sigmaMk_congr (Category.id_comp x.2)
  map_comp r s := by
    exact ConcreteCategory.hom_ext _ _ fun x ↦
      sigmaMk_congr (Category.assoc s.unop r.unop x.2)

/-- A morphism to a member of the family `E` gives a morphism to `U`. -/
def cechLiftsπ : cechLifts E ⟶ yoneda.obj U where
  app _ := TypeCat.ofHom fun x ↦ x.2 ≫ E.f x.1
  naturality _ _ r := ConcreteCategory.hom_ext _ _ fun x ↦ Category.assoc r.unop x.2 (E.f x.1)

@[simp]
lemma cechLiftsπ_app_apply {W : C} (x : (cechLifts E).obj (op W)) :
    (cechLiftsπ E).app (op W) x = x.2 ≫ E.f x.1 :=
  (rfl)

/-- The presheaf whose sections over `W` are the morphisms `W ⟶ U` with `n` lifts to members of
the family `E`. It is the coproduct of the presheaves represented by the fibre products over `U` of
`n` members of `E`, when these fibre products exist (`isColimitCechCofan`). -/
abbrev cechPresheaf (n : ℕ) : Cᵒᵖ ⥤ Type v :=
  Witnessed.functor (Subfunctor.graph (cechLiftsπ E)) n

variable {E} in
/-- The lifts in a section of `cechPresheaf E n` lie over its morphism to `U`. -/
lemma cechPresheaf_snd_comp {n : ℕ} {W : C} (x : (cechPresheaf E n).obj (op W)) (k : Fin n) :
    (x.val.2 k).2 ≫ E.f (x.val.2 k).1 = x.val.1 :=
  (Subfunctor.mem_graph_obj _ _).1 (x.property k)

variable {E} in
/-- The wide pullback over `U` of the `n` members `E.X (a 0), …, E.X (a (n - 1))` of the family. -/
abbrev cechWidePullback {n : ℕ} (a : Fin n → E.I₀)
    [HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)] : C :=
  widePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)

variable {n : ℕ} [∀ a : Fin n → E.I₀, HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)]

/-- The morphism from the presheaf represented by a fibre product of `n` members of the family to
`cechPresheaf E n`, given by the structure morphism to `U` and the projections. -/
def cechι (a : Fin n → E.I₀) : yoneda.obj (cechWidePullback a) ⟶ cechPresheaf E n where
  app W := TypeCat.ofHom fun t ↦ ⟨(t ≫ WidePullback.base _, fun k ↦ ⟨a k, t ≫ WidePullback.π _ k⟩),
    fun k ↦ (Subfunctor.mem_graph_obj _ _).2 <| by
      rw [cechLiftsπ_app_apply, Category.assoc, WidePullback.π_arrow]⟩
  naturality _ _ r := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext (Prod.ext ?_ (funext fun k ↦ ?_))
    · exact Category.assoc r.unop t _
    · exact sigmaMk_congr (Category.assoc r.unop t _)

@[simp]
lemma cechι_app_apply_val (a : Fin n → E.I₀) {W : C} (t : W ⟶ cechWidePullback a) :
    ((cechι E a).app (op W) t).val =
      (t ≫ WidePullback.base _, fun k ↦ ⟨a k, t ≫ WidePullback.π _ k⟩) :=
  (rfl)

/-- The morphism to `U` underlying a section of the summand of a fibre product is the structure
morphism. -/
@[reassoc (attr := simp)]
lemma cechι_comp_fst (a : Fin n → E.I₀) :
    cechι E a ≫ Witnessed.fst _ n = yoneda.map (WidePullback.base _) :=
  NatTrans.ext <| funext fun W ↦ ConcreteCategory.hom_ext _ _ fun t ↦
    Witnessed.fst_app _ n W ((cechι E a).app W t)

/-- The morphism to a fibre product of `n` members given by a section of `cechPresheaf E n`. -/
private abbrev cechToWidePullback {W : C} (x : (cechPresheaf E n).obj (op W)) :
    W ⟶ cechWidePullback fun k ↦ (x.val.2 k).1 :=
  WidePullback.lift x.val.1 (fun k ↦ (x.val.2 k).2) (cechPresheaf_snd_comp x)

private lemma cechι_app_cechToWidePullback {W : C} (x : (cechPresheaf E n).obj (op W)) :
    (cechι E fun k ↦ (x.val.2 k).1).app (op W) (cechToWidePullback E x) = x :=
  Subtype.ext <| Prod.ext (WidePullback.lift_base _ _ _ _) (funext fun k ↦
    sigmaMk_congr (WidePullback.lift_π _ _ _ _ k))

private lemma comp_cechToWidePullback {W W' : C} (r : W' ⟶ W) (x : (cechPresheaf E n).obj (op W)) :
    r ≫ cechToWidePullback E x = cechToWidePullback E ((cechPresheaf E n).map r.op x) := by
  have h : r ≫ cechToWidePullback E x =
      WidePullback.lift (r ≫ x.val.1) (fun k ↦ r ≫ (x.val.2 k).2) fun k ↦ by
        rw [Category.assoc, cechPresheaf_snd_comp] :=
    WidePullback.hom_ext _ _ _ (fun j ↦ by simp) (by simp)
  -- Restriction along `r` keeps the members of the family and composes the lifts with `r`, so the
  -- right-hand side of `h` is the morphism given by the restriction of `x`.
  exact h

/-- `cechPresheaf E n` is the coproduct of the presheaves represented by the fibre products of `n`
members of the family. -/
def isColimitCechCofan : IsColimit (Cofan.mk (cechPresheaf E n) (cechι E)) :=
  Cofan.IsColimit.mk _
    (fun t ↦
      { app := fun W ↦ TypeCat.ofHom fun x ↦
          (t.inj fun k ↦ (x.val.2 k).1).app W (cechToWidePullback E x)
        naturality := fun W W' r ↦ ConcreteCategory.hom_ext _ _ fun x ↦
          (congrArg ((t.inj fun k ↦ (x.val.2 k).1).app W')
            (comp_cechToWidePullback E r.unop x).symm).trans
              ((t.inj fun k ↦ (x.val.2 k).1).naturality_apply r (cechToWidePullback E x)) })
    (fun t a ↦ by
      ext W : 2
      refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
      exact congrArg ((t.inj a).app W) (WidePullback.hom_ext _ _ _
        (fun j ↦ WidePullback.lift_π _ _ _ _ _) (WidePullback.lift_base _ _ _ _)))
    (fun t m hm ↦ by
      ext W : 2
      refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      exact (congrArg (m.app W) (cechι_app_cechToWidePullback E x).symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hm fun k ↦ (x.val.2 k).1) W)
          (cechToWidePullback E x)))

end Presheaf

/-! ### The free resolution of sheaves -/

section Sheaf

variable {C : Type u} [Category.{v} C] {U : C} (E : PreZeroHypercover.{v} U)
  (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]

/-- The free abelian sheaf on the presheaf `cechPresheaf E n` of morphisms to `U` with `n` lifts to
members of the family `E`. -/
abbrev cechFreeSheaf (n : ℕ) : Sheaf J AddCommGrpCat.{v} :=
  (freeSheafFunctor J).obj (cechPresheaf E n)

/-- The augmentation from the free abelian sheaf on the morphisms to `U` with one lift to a member
of `E` to the free abelian sheaf on `U`. It forgets the lift. -/
def cechFreeSheafπ : cechFreeSheaf E J 1 ⟶ (freeYonedaSheafFunctor J).obj U :=
  (freeSheafFunctor J).map (Witnessed.fst _ 1)

/-- The augmentation is induced by the morphism of presheaves of sets which forgets the lift. -/
lemma cechFreeSheafπ_eq :
    cechFreeSheafπ E J =
      (freeSheafFunctor J).map (Witnessed.fst (Subfunctor.graph (cechLiftsπ E)) 1) :=
  (rfl)

/-- If a morphism `j` from the presheaf represented by `V` to `cechPresheaf E 1` lies over
`i : V ⟶ U`, then the map which it induces from the free abelian sheaf on `V` lifts the map
`ℤ[V] ⟶ ℤ[U]` along the augmentation. No fibre products are needed. -/
lemma freeSheafFunctor_map_comp_cechFreeSheafπ {V : C} {i : V ⟶ U}
    {j : yoneda.obj V ⟶ cechPresheaf E 1} (hj : j ≫ Witnessed.fst _ 1 = yoneda.map i) :
    (freeSheafFunctor J).map j ≫ cechFreeSheafπ E J = (freeYonedaSheafFunctor J).map i :=
  -- By `freeYonedaSheafFunctor_eq`, which holds by definition, `freeYonedaSheafFunctor J` sends `i`
  -- to the image of `yoneda.map i` under `freeSheafFunctor J`, so this is functoriality of the
  -- latter.
  ((freeSheafFunctor J).map_comp j (Witnessed.fst _ 1)).symm.trans
    (congrArg (freeSheafFunctor J).map hj)

section

variable {n : ℕ} [∀ a : Fin n → E.I₀, HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)]

/-- The sheaf `cechFreeSheaf E J n`, as a colimit cofan on the free abelian sheaves on the
fibre products of `n` members of the family. -/
def isColimitCechFreeSheafCofan :
    IsColimit (Cofan.mk (cechFreeSheaf E J n) fun a : Fin n → E.I₀ ↦
      (freeSheafFunctor J).map (cechι E a)) :=
  isColimitMapCoconeCofanMkEquiv (freeSheafFunctor J) _ _
    (isColimitOfPreserves (freeSheafFunctor J) (isColimitCechCofan E))

/-- The sheaf `cechFreeSheaf E J n`, as a bicone on the free abelian sheaves on the
fibre products of `n` members of the family.

The body is exposed so that the inclusions `(cechFreeSheafBicone E J).ι a` compose with morphisms
out of `cechFreeSheaf E J n`. -/
@[expose]
def cechFreeSheafBicone :
    Bicone fun a : Fin n → E.I₀ ↦ (freeYonedaSheafFunctor J).obj (cechWidePullback a) :=
  Bicone.ofColimitCocone (isColimitCechFreeSheafCofan E J)

@[simp]
lemma cechFreeSheafBicone_pt : (cechFreeSheafBicone E J (n := n)).pt = cechFreeSheaf E J n :=
  rfl

/-- The inclusion of a summand is induced by the morphism `cechι` of presheaves of sets. -/
lemma cechFreeSheafBicone_ι (a : Fin n → E.I₀) :
    (cechFreeSheafBicone E J).ι a = (freeSheafFunctor J).map (cechι E a) :=
  rfl

/-- For a finite family, `cechFreeSheaf E J n` is the biproduct of the free abelian sheaves on the
fibre products of `n` members of the family. -/
def isBilimitCechFreeSheafBicone [Finite E.I₀] : (cechFreeSheafBicone E J (n := n)).IsBilimit :=
  haveI := Fintype.ofFinite (Fin n → E.I₀)
  biconeIsBilimitOfColimitCoconeOfIsColimit _

end

/-- On the summand of a member of the family, the augmentation is the map induced by the structure
morphism to `U`. -/
@[reassoc]
lemma cechFreeSheafBicone_ι_comp_cechFreeSheafπ
    [∀ a : Fin 1 → E.I₀, HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)]
    (a : Fin 1 → E.I₀) :
    (cechFreeSheafBicone E J).ι a ≫ cechFreeSheafπ E J =
      (freeYonedaSheafFunctor J).map (WidePullback.base _) := by
  rw [cechFreeSheafBicone_ι]
  exact freeSheafFunctor_map_comp_cechFreeSheafπ E J (cechι_comp_fst E a)

/-- For a covering family, the augmentation `cechFreeSheafπ` is an epimorphism. -/
lemma epi_cechFreeSheafπ (hE : E.sieve₀ ∈ J U) : Epi (cechFreeSheafπ E J) := by
  refine Preadditive.epi_of_cancel_zero _ fun {F} h hh ↦ ?_
  -- The morphism `h` is a section of `F` over `U`, and it vanishes on the members of `E`.
  apply (freeYonedaSheafSectionsEquiv J U F).injective
  refine E.ext_of_sieve₀_mem F hE fun i ↦ ?_
  -- The identity of `E.X i` is a lift of `E.f i`, so `ℤ[E.X i] ⟶ ℤ[U]` factors through the
  -- augmentation.
  let j : yoneda.obj (E.X i) ⟶ cechPresheaf E 1 :=
    yonedaEquiv.symm ((Witnessed.functorOneGraphIso (cechLiftsπ E)).inv.app _ ⟨i, 𝟙 _⟩)
  have hj : j ≫ Witnessed.fst _ 1 = yoneda.map (E.f i) := by
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Witnessed.fst_app, yonedaEquiv_yoneda_map]
    exact (Witnessed.functorOneGraphIso_inv_app_val_fst (cechLiftsπ E) _ _).trans
      (Category.id_comp _)
  let l : (freeYonedaSheafFunctor J).obj (E.X i) ⟶ cechFreeSheaf E J 1 := (freeSheafFunctor J).map j
  have hl : l ≫ cechFreeSheafπ E J = (freeYonedaSheafFunctor J).map (E.f i) :=
    freeSheafFunctor_map_comp_cechFreeSheafπ E J hj
  rw [← freeYonedaSheafSectionsEquiv_naturality_left, ← hl, Category.assoc, hh, comp_zero, map_zero,
    map_zero, map_zero]

/-- **The free resolution of a covering family.** For a covering family `E` of `U`, the free
abelian sheaf on `U` is the quotient of `cechFreeSheaf E J 1` by a sheaf which has a resolution by
the sheaves `cechFreeSheaf E J n` with `n ≥ 2`. The resolution is stated for any class `P` of
sheaves which contains `cechFreeSheaf E J n` for all `n ≥ 2`. -/
theorem exists_shortExact_cechFreeSheafπ (hE : E.sieve₀ ∈ J U)
    {P : ObjectProperty (Sheaf J AddCommGrpCat.{v})}
    (hP : ∀ n, P (cechFreeSheaf E J (n + 2))) :
    ∃ (N : Sheaf J AddCommGrpCat.{v}) (f : N ⟶ cechFreeSheaf E J 1)
      (w : f ≫ cechFreeSheafπ E J = 0),
        P.IsResolved N ∧ (ShortComplex.mk f (cechFreeSheafπ E J) w).ShortExact := by
  let R := Subfunctor.graph (cechLiftsπ E)
  let a := presheafToSheaf J AddCommGrpCat.{v}
  -- The sheafification of the short exact sequence
  -- `0 ⟶ coker ∂ₙ₊₁ ⟶ ℤ[cechPresheaf E n] ⟶ coker ∂ₙ ⟶ 0`.
  have hS (n : ℕ) := (Witnessed.shortExact_boundaryFromCoker (R := R) n).map_of_exact a
  -- The augmentation is the projection to `coker ∂₁`, followed by a monomorphism to `ℤ[U]`.
  let m : cokernel (Witnessed.boundary R 1) ⟶ yoneda.obj U ⋙ AddCommGrpCat.free :=
    Witnessed.boundaryFromCoker R 0 ≫
      Functor.whiskerRight (Witnessed.functorZeroIso R).hom AddCommGrpCat.free
  have hm : cokernel.π (Witnessed.boundary R 1) ≫ m =
      Functor.whiskerRight (Witnessed.fst R 1) AddCommGrpCat.free := by
    rw [Witnessed.cokernel_π_boundaryFromCoker_assoc, Witnessed.boundary_zero,
      ← Functor.whiskerRight_comp, Witnessed.reindex_elim0_comp_functorZeroIso_hom]
  let m' : a.obj (cokernel (Witnessed.boundary R 1)) ⟶ (freeYonedaSheafFunctor J).obj U := a.map m
  have hm' : a.map (cokernel.π (Witnessed.boundary R 1)) ≫ m' = cechFreeSheafπ E J :=
    (a.map_comp _ _).symm.trans (congrArg a.map hm)
  have hw : a.map (Witnessed.boundaryFromCoker R 1) ≫ cechFreeSheafπ E J = 0 := by
    rw [← hm', ← Category.assoc, ← a.map_comp, Witnessed.boundaryFromCoker_comp_cokernel_π,
      a.map_zero, zero_comp]
  refine ⟨a.obj (cokernel (Witnessed.boundary R 2)), _, hw, ?_, ?_⟩
  · exact .of_forall_shortExact (fun n ↦ a.obj (cokernel (Witnessed.boundary R (n + 2)))) fun n ↦
      ⟨_, _, _, _, hP n, hS (n + 2)⟩
  · let φ : (ShortComplex.mk _ _ (Witnessed.boundaryFromCoker_comp_cokernel_π R 1)).map a ⟶
        ShortComplex.mk _ _ hw := ShortComplex.homMk (𝟙 _) (𝟙 _) m'
          (by simp) (by simpa using hm'.symm)
    have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (a.map m))
    exact { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 (hS 1).exact
            mono_f := (hS 1).mono_f
            epi_g := epi_cechFreeSheafπ E J hE }

end Sheaf

end CategoryTheory.PreZeroHypercover
