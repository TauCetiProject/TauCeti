/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
public import Mathlib.CategoryTheory.Sites.JointlySurjective
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import TauCeti.CategoryTheory.Action.Smooth.Basic
public import TauCeti.CategoryTheory.Action.Sheaf
public import TauCeti.CategoryTheory.Galois.ContAction
import TauCeti.CategoryTheory.Sites.JointlySurjective

/-!
# Sheaves on finite continuous `G`-sets

Let `G` be a topological group. The finite continuous `G`-sets `ContAction FintypeCat G` carry the
*jointly surjective* topology `ContAction.jointlySurjectiveTopology G`, whose covering families are
the families of `G`-maps that are jointly surjective on underlying sets. This file shows that, for
compact `G` (for instance a profinite Galois group), sheaves of sets for this topology are the
same as sets with a `G`-action whose stabilizers are open, the continuous `G`-actions on discrete
sets (`ContAction.sheafEquiv`).

The forgetful functor is a point of the site (`ContAction.point`) in the sense of
`CategoryTheory.GrothendieckTopology.Point`, and `G` acts on it by translation. The equivalence
sends a sheaf to its stalk at this point with the induced `G`-action (`ContAction.fromSheaf`),
and a `G`-set `X` to the sheaf of `G`-maps into `X` (`ContAction.toSheaf`). The germ maps
identify a sheaf with `G`-maps into its stalk: separation and gluing are checked on Galois
objects, on whose underlying set `G` acts transitively. Evaluation of germs identifies the stalk
of `G`-maps into `X` with `X`: every point of `X` lies in a finite orbit, which is a finite
continuous `G`-set because `G` is compact and stabilizers are open.

## Main definitions

* `ContAction.jointlySurjectiveTopology G`: the jointly surjective topology on finite continuous
  `G`-sets.
* `ContAction.point G`: the forgetful functor as a point of the site.
* `ContAction.stalk G`: the stalk of a presheaf at this point, as a `G`-set.
* `ContAction.homPresheaf G`: the presheaf of `G`-maps into a `G`-set.
* `ContAction.sheafEquiv G`: for compact `G`, sheaves of sets on finite continuous `G`-sets are
  equivalent to smooth `G`-sets (`Action.SmoothSet G`, from
  `TauCeti.CategoryTheory.Action.Smooth.Basic`).
* `ContAction.fromSheafFullyFaithful G`: for compact `G`, taking stalks is fully faithful on
  sheaves of sets.

## Main results

* `ContAction.mem_jointlySurjectiveTopology_iff`,
  `ContAction.ofArrows_mem_jointlySurjectiveTopology_iff`: the covering sieves and families are
  the jointly surjective ones.
* `ContAction.isSheaf_homPresheaf`: `G`-maps into a `G`-set form a sheaf.

## References

* [A. Grothendieck, M. Artin, J.-L. Verdier, *SGA 4*, Exposé IV, 2.7 and Exposé VIII, 2]
-/

public section

open CategoryTheory Limits Opposite PreGaloisCategory FintypeCatDiscrete

universe u

namespace ContAction

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The jointly surjective topology on finite continuous `G`-sets: its covering sieves are
those whose maps are jointly surjective on underlying sets. -/
noncomputable abbrev jointlySurjectiveTopology :
    GrothendieckTopology (ContAction FintypeCat.{u} G) :=
  (Types.jointlySurjectivePrecoverage.comap (fiberFunctor G)).toGrothendieck

variable {G}

/-- A sieve covers for the jointly surjective topology exactly when its maps are jointly
surjective on underlying sets. -/
theorem mem_jointlySurjectiveTopology_iff {S : ContAction FintypeCat.{u} G} {R : Sieve S} :
    R ∈ jointlySurjectiveTopology G S ↔
      ∀ s : (fiberFunctor G).obj S, ∃ (T : ContAction FintypeCat.{u} G) (f : T ⟶ S),
        R f ∧ s ∈ Set.range ((fiberFunctor G).map f) :=
  Types.mem_toGrothendieck_comap_jointlySurjectivePrecoverage_iff

/-- A family of maps generates a covering sieve for the jointly surjective topology exactly when
it is jointly surjective on underlying sets. -/
theorem ofArrows_mem_jointlySurjectiveTopology_iff {S : ContAction FintypeCat.{u} G} {ι : Type*}
    {T : ι → ContAction FintypeCat.{u} G} {f : ∀ i, T i ⟶ S} :
    Sieve.ofArrows T f ∈ jointlySurjectiveTopology G S ↔
      ∀ s : (fiberFunctor G).obj S, ∃ i, s ∈ Set.range ((fiberFunctor G).map (f i)) :=
  Types.ofArrows_mem_toGrothendieck_comap_jointlySurjectivePrecoverage_iff

variable (G)

/-- The forgetful functor is a point of the jointly surjective topology. -/
noncomputable abbrev point : (jointlySurjectiveTopology G).Point where
  fiber := fiberFunctor G
  isCofiltered := Functor.isCofiltered_elements _
  initiallySmall := initiallySmall_of_essentiallySmall _
  jointly_surjective R hR s := by
    obtain ⟨T, f, hf, t, rfl⟩ := mem_jointlySurjectiveTopology_iff.1 hR s
    exact ⟨T, f, hf, t, rfl⟩

/-- An element `g : G` acts on the point `point G` by translation. -/
@[expose, simps]
def pointSMul (g : G) : point G ⟶ point G where
  hom :=
    { app S := TypeCat.ofHom fun (s : (fiberFunctor G).obj S) ↦ g • s
      naturality S T f := by ext s; exact (fiberFunctor_map_smul f g s).symm }

variable {G}

/-- The identity acts trivially on the point. -/
theorem pointSMul_one : pointSMul G 1 = 𝟙 _ := by
  ext S s
  exact one_smul G (s : (fiberFunctor G).obj S)

/-- The translations of the point compose as the group law. -/
theorem pointSMul_mul (g h : G) : pointSMul G (g * h) = pointSMul G g ≫ pointSMul G h := by
  ext S s
  exact mul_smul g h (s : (fiberFunctor G).obj S)

variable (G)

/-- The stalk of a presheaf at `point G`, with `G` acting by translating the point. -/
@[expose, simps]
noncomputable def stalk : ((ContAction FintypeCat.{u} G)ᵒᵖ ⥤ Type u) ⥤ Action (Type u) G where
  obj P :=
    { V := (point G).presheafFiber.obj P
      ρ :=
        { toFun g := .of ((pointSMul G g).presheafFiber.app P)
          map_one' := by
            ext1; rw [pointSMul_one, GrothendieckTopology.Point.Hom.presheafFiber_id]; rfl
          map_mul' g h := by
            ext1; rw [pointSMul_mul, GrothendieckTopology.Point.Hom.presheafFiber_comp]; rfl } }
  map f :=
    { hom := (point G).presheafFiber.map f
      comm g := ((pointSMul G g).presheafFiber.naturality f).symm }

variable {G}

/-- The germ at `s` of a section `z` over `S`, as an element of the stalk. -/
noncomputable abbrev germ (P : (ContAction FintypeCat.{u} G)ᵒᵖ ⥤ Type u)
    (S : ContAction FintypeCat.{u} G) (s : (fiberFunctor G).obj S) (z : P.obj (op S)) :
    ((stalk G).obj P).V :=
  (point G).toPresheafFiber S s P z

/-- `G` acts on germs by translating the point. -/
@[simp]
theorem smul_germ (P : (ContAction FintypeCat.{u} G)ᵒᵖ ⥤ Type u)
    (S : ContAction FintypeCat.{u} G) (s : (fiberFunctor G).obj S) (z : P.obj (op S)) (g : G) :
    g • germ P S s z = germ P S (g • s) z := by
  -- By definition of `stalk`, `g` acts on the stalk by the map of fibres that the translation
  -- `pointSMul G g` induces.
  change (pointSMul G g).presheafFiber.app P ((point G).toPresheafFiber S s P z) = _
  exact ConcreteCategory.congr_hom ((point G).toPresheafFiber_presheafFiberDesc (P := P) _ _ S s) z

/-- Germs are compatible with restriction. -/
theorem germ_map (P : (ContAction FintypeCat.{u} G)ᵒᵖ ⥤ Type u)
    {S T : ContAction FintypeCat.{u} G} (f : S ⟶ T) (s : (fiberFunctor G).obj S)
    (z : P.obj (op T)) :
    germ P S s (P.map f.op z) = germ P T ((fiberFunctor G).map f s) z :=
  (point G).toPresheafFiber_w_apply f s P z

/-- The map of stalks induced by a morphism of presheaves commutes with the action of `G`. -/
theorem presheafFiber_map_smul {P Q : (ContAction FintypeCat.{u} G)ᵒᵖ ⥤ Type u} (φ : P ⟶ Q)
    (g : G) (x : ((stalk G).obj P).V) :
    (point G).presheafFiber.map φ (g • x) =
      HSMul.hSMul (β := ((stalk G).obj Q).V) g ((point G).presheafFiber.map φ x) :=
  -- The action on the right is the one on the stalk `((stalk G).obj Q).V`, which is
  -- `(point G).presheafFiber.obj Q` by definition. By definition of `stalk`, the underlying map
  -- of `(stalk G).map φ` is `(point G).presheafFiber.map φ`, and it is a morphism of `G`-sets.
  ConcreteCategory.congr_hom (((stalk G).map φ).comm g) x

/-- The stalk of a presheaf is a smooth `G`-set. -/
theorem isSmooth_stalk (P : (ContAction FintypeCat.{u} G)ᵒᵖ ⥤ Type u) :
    Action.isSmooth G ((stalk G).obj P) := by
  refine (Action.isSmooth_iff _).2 fun p ↦ ?_
  obtain ⟨S, s, z, rfl⟩ := (point G).toPresheafFiber_jointly_surjective (P := P) p
  refine Subgroup.isOpen_mono (fun g hg ↦ MulAction.mem_stabilizer_iff.2 ?_)
    (isOpen_stabilizer S s)
  rw [smul_germ, MulAction.mem_stabilizer_iff.1 hg]

variable (G)

/-- View finite continuous sets as `G`-sets. -/
-- The section types use the underlying sets of the fiber functor.
@[expose]
def toAction : ContAction FintypeCat.{u} G ⥤ Action (Type u) G :=
  (Action.isContinuous FintypeCat G).ι ⋙ FintypeCat.incl.mapAction G

/-- The presheaf of `G`-maps from finite continuous `G`-sets into a fixed `G`-set. -/
-- The stalk and germ constructions use the presheaf on sections.
@[expose]
def homPresheaf : Action (Type u) G ⥤ (ContAction FintypeCat.{u} G)ᵒᵖ ⥤ Type u :=
  Functor.homPresheaf (toAction G)

variable {G}

omit [IsTopologicalGroup G] in
/-- Forgetting the action after inclusion gives the fiber map on points. -/
theorem toAction_map_hom_apply {S T : ContAction FintypeCat.{u} G} (f : T ⟶ S)
    (t : T.obj.V) : ((toAction G).map f).hom t = (fiberFunctor G).map f t :=
  -- mapAction applies FintypeCat.incl to the same underlying map that forget₂
  -- takes in fiberFunctor. Neither changes its value or the carrier.
  (rfl)

/-- A section of `(homPresheaf G).obj X` over `S` is a `G`-map from `S` to `X`. -/
def homPresheafObjEquiv (X : Action (Type u) G) (S : ContAction FintypeCat.{u} G) :
    ((homPresheaf G).obj X).obj (op S) ≃ (S.obj.V →[G] X.V) :=
  Functor.homPresheafObjEquiv (toAction G) X S

omit [IsTopologicalGroup G] in
/-- On finite continuous sets, the section equivalence is the one for `toAction G`. -/
-- Use this comparison explicitly so simp can apply the finite-site restriction
-- and postcomposition laws before passing to the generic equivalence.
theorem homPresheafObjEquiv_toAction (X : Action (Type u) G) (S : ContAction FintypeCat.{u} G) :
    homPresheafObjEquiv X S = Functor.homPresheafObjEquiv (toAction G) X S :=
  (rfl)

omit [IsTopologicalGroup G] in
/-- Restriction of `G`-maps is precomposition. -/
@[simp]
theorem homPresheafObjEquiv_map (X : Action (Type u) G) {S T : ContAction FintypeCat.{u} G}
    (f : T ⟶ S) (φ : ((homPresheaf G).obj X).obj (op S)) (t : T.obj.V) :
    homPresheafObjEquiv X T (((homPresheaf G).obj X).map f.op φ) t =
      homPresheafObjEquiv X S φ ((fiberFunctor G).map f t) :=
  (Functor.homPresheafObjEquiv_map (toAction G) X f φ t).trans
    (congrArg (homPresheafObjEquiv X S φ) (toAction_map_hom_apply f t))

omit [IsTopologicalGroup G] in
/-- A morphism of `G`-sets acts on `G`-maps into its source by postcomposition. -/
@[simp]
theorem homPresheafObjEquiv_map_app {X Y : Action (Type u) G} (f : X ⟶ Y)
    (S : ContAction FintypeCat.{u} G) (φ : ((homPresheaf G).obj X).obj (op S))
    (s : S.obj.V) :
    homPresheafObjEquiv Y S (((homPresheaf G).map f).app (op S) φ) s =
      f.hom (homPresheafObjEquiv X S φ s) :=
  Functor.homPresheafObjEquiv_map_app (toAction G) f S φ s

omit [IsTopologicalGroup G] in
/-- Sections of `(homPresheaf G).obj X` are determined by their values. -/
theorem homPresheafObj_ext {X : Action (Type u) G} {S : ContAction FintypeCat.{u} G}
    {φ ψ : ((homPresheaf G).obj X).obj (op S)}
    (h : ∀ s, homPresheafObjEquiv X S φ s = homPresheafObjEquiv X S ψ s) : φ = ψ :=
  Functor.homPresheafObj_ext (toAction G) h

/-- `G`-maps into a fixed `G`-set form a sheaf for the jointly surjective topology. -/
theorem isSheaf_homPresheaf (X : Action (Type u) G) :
    Presheaf.IsSheaf (jointlySurjectiveTopology G) ((homPresheaf G).obj X) :=
  Functor.isSheaf_homPresheaf (toAction G)
    (fun h s ↦ by
      obtain ⟨T, f, hf, t, ht⟩ := mem_jointlySurjectiveTopology_iff.1 h s
      exact ⟨T, f, hf, t, (toAction_map_hom_apply f t).trans ht⟩)
    (fun f k t v h ↦ by
      have h' := (toAction_map_hom_apply f t).symm.trans (h.trans (toAction_map_hom_apply k v))
      obtain ⟨p, hp, hp'⟩ := exists_fiberFunctor_pullback f k t v h'
      exact ⟨p, (toAction_map_hom_apply (pullback.fst f k) p).trans hp,
        (toAction_map_hom_apply (pullback.snd f k) p).trans hp'⟩) X

/-- Evaluation at a point of a finite continuous set. -/
private def evalAt (X : Action (Type u) G) (S : ContAction FintypeCat.{u} G)
    (s : (point G).fiber.obj S) : ((homPresheaf G).obj X).obj (op S) ⟶ X.V :=
  TypeCat.ofHom fun φ ↦ homPresheafObjEquiv X S φ s

/-- Evaluation at a point is compatible with restriction. -/
private theorem evalStalk_compatible (X : Action (Type u) G)
    ⦃S T : ContAction FintypeCat.{u} G⦄ (f : S ⟶ T) (s : (point G).fiber.obj S) :
    ((homPresheaf G).obj X).map f.op ≫ evalAt X S s = evalAt X T ((point G).fiber.map f s) := by
  ext φ
  exact homPresheafObjEquiv_map X f φ s

/-- Evaluation of germs of `G`-maps into `X` at the point. -/
noncomputable def evalStalk (X : Action (Type u) G) :
    ((stalk G).obj ((homPresheaf G).obj X)).V ⟶ X.V :=
  (point G).presheafFiberDesc (evalAt X) (evalStalk_compatible X)

/-- Evaluating the germ at `s` of a `G`-map `φ` gives `φ s`. -/
@[simp]
theorem evalStalk_germ (X : Action (Type u) G) (S : ContAction FintypeCat.{u} G)
    (s : (fiberFunctor G).obj S) (φ : ((homPresheaf G).obj X).obj (op S)) :
    evalStalk X (germ _ S s φ) = homPresheafObjEquiv X S φ s :=
  ConcreteCategory.congr_hom ((point G).toPresheafFiber_presheafFiberDesc
    (P := (homPresheaf G).obj X) (evalAt X) (evalStalk_compatible X) S s) φ

/-- Evaluation of germs is `G`-equivariant. -/
theorem evalStalk_smul (X : Action (Type u) G) (g : G)
    (p : ((stalk G).obj ((homPresheaf G).obj X)).V) :
    evalStalk X (g • p) = g • evalStalk X p := by
  obtain ⟨S, s, φ, rfl⟩ :=
    (point G).toPresheafFiber_jointly_surjective (P := (homPresheaf G).obj X) p
  rw [smul_germ, evalStalk_germ, evalStalk_germ, map_smul]

/-- Evaluation of germs as a morphism of `G`-sets. -/
noncomputable def evalAction (X : Action (Type u) G) :
    (stalk G).obj ((homPresheaf G).obj X) ⟶ X where
  hom := evalStalk X
  comm g := by ext p; exact evalStalk_smul X g p

/-- The underlying map of `evalAction X` is evaluation of germs. -/
@[simp]
theorem evalAction_hom (X : Action (Type u) G) : (evalAction X).hom = evalStalk X :=
  (rfl)

variable (G)

/-- The `G`-equivariant germs of a section of a presheaf. -/
noncomputable def germHom (P : (ContAction FintypeCat.{u} G)ᵒᵖ ⥤ Type u)
    (S : ContAction FintypeCat.{u} G) (z : P.obj (op S)) :
    (fiberFunctor G).obj S →[G] ((stalk G).obj P).V where
  toFun s := germ P S s z
  map_smul' g s := (smul_germ P S s z g).symm

variable {G}

/-- `germHom G P S z` sends a point to the germ of `z` there. -/
theorem germHom_apply (P : (ContAction FintypeCat.{u} G)ᵒᵖ ⥤ Type u)
    (S : ContAction FintypeCat.{u} G) (z : P.obj (op S)) (s : (fiberFunctor G).obj S) :
    germHom G P S z s = germ P S s z :=
  (rfl)

variable (G)

/-- A presheaf maps to the presheaf of `G`-maps into its stalk, by taking germs. -/
noncomputable def germNatTrans :
    𝟭 ((ContAction FintypeCat.{u} G)ᵒᵖ ⥤ Type u) ⟶ stalk G ⋙ homPresheaf G where
  app P :=
    { app S := TypeCat.ofHom fun z ↦ (homPresheafObjEquiv _ S.unop).symm (germHom G P S.unop z)
      naturality S T f := by
        ext z
        let X := (stalk G).obj P
        let e := homPresheafObjEquiv X T.unop
        let a := (homPresheafObjEquiv X S.unop).symm (germHom G P S.unop z)
        -- Expose the composite functor and the inverse section map by definition.
        change e.symm (germHom G P T.unop (P.map f z)) = ((homPresheaf G).obj X).map f a
        apply e.injective
        rw [Equiv.apply_symm_apply]
        refine MulActionHom.ext fun s ↦ ?_
        refine (germ_map P f.unop s z).trans ?_
        refine (congrArg (fun h ↦ h ((fiberFunctor G).map f.unop s))
          ((homPresheafObjEquiv X S.unop).apply_symm_apply (germHom G P S.unop z))).symm.trans ?_
        exact (homPresheafObjEquiv_map X f.unop a s).symm }
  naturality P Q f := by
    ext S z
    let X := (stalk G).obj P
    let Y := (stalk G).obj Q
    let e := homPresheafObjEquiv Y S.unop
    let a := (homPresheafObjEquiv X S.unop).symm (germHom G P S.unop z)
    -- The composite functor acts by the stalk map before postcomposition.
    change e.symm (germHom G Q S.unop (f.app S z)) =
      ((homPresheaf G).map ((stalk G).map f)).app S a
    apply e.injective
    rw [Equiv.apply_symm_apply]
    refine MulActionHom.ext fun s ↦ ?_
    refine ((point G).toPresheafFiber_naturality_apply f S.unop s z).symm.trans ?_
    refine (congrArg (fun h ↦ ((stalk G).map f).hom (h s))
      ((homPresheafObjEquiv X S.unop).apply_symm_apply (germHom G P S.unop z))).symm.trans ?_
    exact (homPresheafObjEquiv_map_app ((stalk G).map f) S.unop a s).symm

variable {G}

/-- The section of `G`-maps into the stalk given by a section of a presheaf sends a point to the
germ of the section there. -/
theorem homPresheafObjEquiv_germNatTrans_app_app (P : (ContAction FintypeCat.{u} G)ᵒᵖ ⥤ Type u)
    (S : (ContAction FintypeCat.{u} G)ᵒᵖ) (z : P.obj S) :
    homPresheafObjEquiv _ S.unop (((germNatTrans G).app P).app S z) = germHom G P S.unop z :=
  Equiv.apply_symm_apply _ _

/-- Sections of a sheaf are determined by their germs. -/
theorem germ_ext (P : Sheaf (jointlySurjectiveTopology G) (Type u))
    {S : ContAction FintypeCat.{u} G} {z₁ z₂ : P.obj.obj (op S)}
    (h : ∀ s, germ P.obj S s z₁ = germ P.obj S s z₂) : z₁ = z₂ := by
  choose T f t hft hz using fun s ↦
    ((point G).toPresheafFiber_eq_iff' (P := P.obj) S s z₁ z₂).1 (h s)
  have hR : Sieve.ofArrows T f ∈ jointlySurjectiveTopology G S :=
    mem_jointlySurjectiveTopology_iff.2 fun s ↦ ⟨T s, f s, Sieve.ofArrows_mk _ _ s, t s, hft s⟩
  exact (((isSheaf_iff_isSheaf_of_type _ _).1 P.property).isSheafFor _ hR).isSeparatedFor.ext
    fun _ _ ⟨s⟩ ↦ hz s

/-- Every `G`-map into the stalk of a sheaf is given by the germs of a section. -/
theorem germHom_surjective (P : Sheaf (jointlySurjectiveTopology G) (Type u))
    (S : ContAction FintypeCat.{u} G) : Function.Surjective (germHom G P.obj S) := by
  intro φ
  choose T t c hc using
    fun s ↦ (point G).toPresheafFiber_jointly_surjective (P := P.obj) (φ s)
  choose A q a hA hq using fun s ↦ exists_hom_from_galois_of_fiber
    (forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}) (S ⨯ T s)
    ((fiberBinaryProductEquiv (forget₂ _ FintypeCat.{u}) S (T s)).symm (s, t s))
  let p s : A s ⟶ S := q s ≫ prod.fst
  obtain ⟨d, hd_def⟩ : ∃ d : ∀ s, P.obj.obj (op (A s)),
      ∀ s, d s = P.obj.map (q s ≫ prod.snd).op (c s) :=
    ⟨_, fun _ ↦ rfl⟩
  -- `(fiberFunctor G).map` applies `(forget₂ _ FintypeCat).map`, in which `hq` is stated.
  have hpa s : (fiberFunctor G).map (p s) (a s) = s := by
    change (forget₂ _ FintypeCat.{u}).map prod.fst
      ((forget₂ _ FintypeCat.{u}).map (q s) (a s)) = s
    rw [hq, fiberBinaryProductEquiv_symm_fst_apply]
  have hpt s : (fiberFunctor G).map (q s ≫ prod.snd) (a s) = t s := by
    change (forget₂ _ FintypeCat.{u}).map prod.snd
      ((forget₂ _ FintypeCat.{u}).map (q s) (a s)) = t s
    rw [hq, fiberBinaryProductEquiv_symm_snd_apply]
  have hd s b : germ P.obj (A s) b (d s) = φ ((fiberFunctor G).map (p s) b) := by
    refine congr($(mulActionHom_ext_of_isConnected (φ := germHom G P.obj (A s) (d s))
      (ψ := φ.comp (fiberHom (p s))) (a s) ?_) b)
    rw [germHom_apply, MulActionHom.comp_apply, fiberHom_apply, hpa, hd_def, germ_map, hpt]
    exact hc s
  have hR : Sieve.ofArrows A p ∈ jointlySurjectiveTopology G S :=
    mem_jointlySurjectiveTopology_iff.2 fun s ↦ ⟨A s, p s, Sieve.ofArrows_mk _ _ s, a s, hpa s⟩
  obtain ⟨z, hz, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1
    (((isSheaf_iff_isSheaf_of_type _ _).1 P.property).isSheafFor _ hR) d
    fun i j Z gi gj h ↦ germ_ext P fun y ↦ by
      rw [germ_map, germ_map, hd, hd]
      exact congrArg φ congr((fiberFunctor G).map $h y)
  refine ⟨z, MulActionHom.ext fun s ↦ ?_⟩
  rw [germHom_apply, ← hpa s, ← germ_map, hz, hd]

variable (G)

/-- Sheaves on finite continuous `G`-sets give smooth `G`-sets, by taking the stalk. -/
@[expose]
noncomputable def fromSheaf :
    Sheaf (jointlySurjectiveTopology G) (Type u) ⥤ Action.SmoothSet G :=
  ObjectProperty.lift _ (sheafToPresheaf _ _ ⋙ stalk G) fun P ↦ isSmooth_stalk P.obj

/-- Smooth `G`-sets give sheaves on finite continuous `G`-sets, by taking `G`-maps into them. -/
@[expose]
noncomputable def toSheaf : Action.SmoothSet G ⥤ Sheaf (jointlySurjectiveTopology G) (Type u) :=
  ObjectProperty.lift _ ((Action.isSmooth G).ι ⋙ homPresheaf G) fun X ↦ isSheaf_homPresheaf X.obj

variable {G}

/-- The `G`-set underlying `(fromSheaf G).obj P` is the stalk of `P`. -/
@[simp]
theorem fromSheaf_obj_obj (P : Sheaf (jointlySurjectiveTopology G) (Type u)) :
    ((fromSheaf G).obj P).obj = (stalk G).obj P.obj :=
  (rfl)

/-- The presheaf underlying `(toSheaf G).obj X` is the presheaf of `G`-maps into `X`. -/
@[simp]
theorem toSheaf_obj_obj (X : Action.SmoothSet G) :
    ((toSheaf G).obj X).obj = (homPresheaf G).obj X.obj :=
  (rfl)

variable (G)

/-- The unit of `sheafEquiv`: a sheaf maps to `G`-maps into its stalk. -/
noncomputable def sheafEquivUnit : 𝟭 _ ⟶ fromSheaf G ⋙ toSheaf G where
  app P := ObjectProperty.homMk ((germNatTrans G).app P.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ ((germNatTrans G).naturality f.hom)

/-- The counit of `sheafEquiv`: evaluation of germs of `G`-maps into a smooth `G`-set. -/
noncomputable def sheafEquivCounit : toSheaf G ⋙ fromSheaf G ⟶ 𝟭 _ where
  app X := ObjectProperty.homMk (evalAction X.obj)
  naturality X Y f := by
    refine ObjectProperty.hom_ext _ (Action.hom_ext _ _ ?_)
    ext p
    obtain ⟨S, s, φ, rfl⟩ :=
      (point G).toPresheafFiber_jointly_surjective (P := (homPresheaf G).obj X.obj) p
    -- `toSheaf G ⋙ fromSheaf G` sends `f` to the map of stalks induced by postcomposition.
    change evalStalk Y.obj ((point G).presheafFiber.map ((homPresheaf G).map f.hom)
      (germ _ S s φ)) = f.hom.hom (evalStalk X.obj (germ _ S s φ))
    rw [GrothendieckTopology.Point.toPresheafFiber_naturality_apply, evalStalk_germ,
      evalStalk_germ, homPresheafObjEquiv_map_app]

variable {G}

/-- The unit of `sheafEquiv` at a sheaf `P` takes germs of sections of `P`. -/
@[simp]
theorem sheafEquivUnit_app_hom (P : Sheaf (jointlySurjectiveTopology G) (Type u)) :
    ((sheafEquivUnit G).app P).hom = (germNatTrans G).app P.obj :=
  (rfl)

/-- The counit of `sheafEquiv` at a smooth `G`-set `X` evaluates germs. -/
@[simp]
theorem sheafEquivCounit_app_hom (X : Action.SmoothSet G) :
    ((sheafEquivCounit G).app X).hom = evalAction X.obj :=
  (rfl)

variable (G)

instance instIsIsoSheafEquivUnit : IsIso (sheafEquivUnit G) := by
  have (P : Sheaf (jointlySurjectiveTopology G) (Type u)) : IsIso ((sheafEquivUnit G).app P) := by
    have (S : (ContAction FintypeCat.{u} G)ᵒᵖ) : IsIso (((germNatTrans G).app P.obj).app S) :=
      (isIso_iff_bijective _).2 ⟨fun z₁ z₂ h ↦ germ_ext P fun s ↦ by
        have := congr(homPresheafObjEquiv _ _ $h s)
        rwa [homPresheafObjEquiv_germNatTrans_app_app, homPresheafObjEquiv_germNatTrans_app_app,
          germHom_apply, germHom_apply] at this,
        (homPresheafObjEquiv _ S.unop).symm.surjective.comp (germHom_surjective P S.unop)⟩
    have : IsIso ((germNatTrans G).app P.obj) := NatIso.isIso_of_isIso_app _
    have : IsIso ((ObjectProperty.ι _).map ((sheafEquivUnit G).app P)) := by
      rw [ObjectProperty.ι_map, sheafEquivUnit_app_hom]
      exact this
    exact (ObjectProperty.fullyFaithfulι _).isIso_of_isIso_map ((sheafEquivUnit G).app P)
  exact NatIso.isIso_of_isIso_app _

variable {G}

variable [CompactSpace G]

/-- The orbit of a point of a smooth `G`-set, as a finite continuous `G`-set. -/
@[expose]
noncomputable def orbitObj {X : Action (Type u) G} (hX : Action.isSmooth G X) (x : X.V) :
    ContAction FintypeCat.{u} G :=
  have := hX.finite_orbit x
  have := Fintype.ofFinite (MulAction.orbit G x)
  ⟨Action.FintypeCat.ofMulAction G (FintypeCat.of (MulAction.orbit G x)),
    (Action.isContinuous_iff_isOpen_stabilizer _).2 fun y ↦ by
      convert (Action.isSmooth_iff X).1 hX y.val using 2
      ext g
      exact Subtype.ext_iff⟩

/-- The inclusion of an orbit, as a `G`-map. -/
def orbitHom {X : Action (Type u) G} (hX : Action.isSmooth G X) (x : X.V) :
    (fiberFunctor G).obj (orbitObj hX x) →[G] X.V where
  toFun y := (y : MulAction.orbit G x).val
  map_smul' _ _ := rfl

/-- `orbitHom hX x` sends a point of the orbit of `x` to itself. -/
theorem orbitHom_apply {X : Action (Type u) G} (hX : Action.isSmooth G X) (x : X.V)
    (y : (fiberFunctor G).obj (orbitObj hX x)) :
    orbitHom hX x y = (y : MulAction.orbit G x).val :=
  (rfl)

/-- For compact `G`, the stalk of `G`-maps into a smooth `G`-set `X` is `X`. -/
theorem evalStalk_bijective {X : Action (Type u) G} (hX : Action.isSmooth G X) :
    Function.Bijective (evalStalk X) := by
  refine ⟨fun p₁ p₂ h ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨S, s, φ₁, φ₂, rfl, rfl⟩ :=
      (point G).toPresheafFiber_jointly_surjective₂ (P := (homPresheaf G).obj X) p₁ p₂
    rw [evalStalk_germ, evalStalk_germ] at h
    refine ((point G).toPresheafFiber_eq_iff' S s φ₁ φ₂).2 ?_
    obtain ⟨A, f, a, hA, rfl⟩ :=
      exists_hom_from_galois_of_fiber (forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}) S s
    refine ⟨A, f, a, rfl, homPresheafObj_ext fun b ↦ ?_⟩
    simp only [homPresheafObjEquiv_map]
    exact congr($(mulActionHom_ext_of_isConnected
      (φ := (homPresheafObjEquiv X S φ₁).comp (fiberHom f))
      (ψ := (homPresheafObjEquiv X S φ₂).comp (fiberHom f)) a h) b)
  · refine ⟨germ _ (orbitObj hX x) ⟨x, MulAction.mem_orbit_self x⟩
      ((homPresheafObjEquiv X _).symm (orbitHom hX x)), ?_⟩
    refine (evalStalk_germ _ _ _ _).trans ?_
    simp only [Equiv.apply_symm_apply]
    exact orbitHom_apply hX x _

variable (G)

instance instIsIsoSheafEquivCounit : IsIso (sheafEquivCounit G) := by
  have (X : Action.SmoothSet G) : IsIso ((sheafEquivCounit G).app X) := by
    have : IsIso (evalAction X.obj).hom := by
      rw [evalAction_hom, isIso_iff_bijective]
      exact evalStalk_bijective X.property
    have : IsIso ((Action.isSmooth G).ι.map ((sheafEquivCounit G).app X)) := by
      rw [ObjectProperty.ι_map, sheafEquivCounit_app_hom]
      exact Action.isIso_of_hom_isIso (evalAction X.obj)
    exact (ObjectProperty.fullyFaithfulι _).isIso_of_isIso_map ((sheafEquivCounit G).app X)
  exact NatIso.isIso_of_isIso_app _

/-- **Sheaves on finite continuous `G`-sets are smooth `G`-sets.** For a compact group `G`,
sheaves of sets on the site of finite continuous `G`-sets with the jointly surjective topology
are equivalent to sets with a `G`-action whose stabilizers are open. -/
noncomputable def sheafEquiv :
    Sheaf (jointlySurjectiveTopology G) (Type u) ≌ Action.SmoothSet G :=
  .mk (fromSheaf G) (toSheaf G) (asIso (sheafEquivUnit G)) (asIso (sheafEquivCounit G))

/-- The functor of `sheafEquiv` takes stalks. -/
@[simp]
theorem sheafEquiv_functor : (sheafEquiv G).functor = fromSheaf G :=
  (rfl)

/-- The inverse of `sheafEquiv` takes `G`-maps into a smooth `G`-set. -/
@[simp]
theorem sheafEquiv_inverse : (sheafEquiv G).inverse = toSheaf G :=
  (rfl)

/-- For compact `G`, taking stalks is a fully faithful functor from sheaves of sets on finite
continuous `G`-sets to smooth `G`-sets. -/
noncomputable def fromSheafFullyFaithful : (fromSheaf G).FullyFaithful :=
  (sheafEquiv G).fullyFaithfulFunctor

end ContAction
