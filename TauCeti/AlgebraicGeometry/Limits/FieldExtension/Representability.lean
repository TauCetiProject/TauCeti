/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Action
public import TauCeti.CategoryTheory.EffectiveEpi.Representable
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Finite-stage representability over algebraic extensions

The descent datum on a representative of a restricted fpqc sheaf is
effective over a finite intermediate field if the representative over
the algebraic extension is finitely presented. The representative at
that stage uses the original classifying maps after extension of scalars.
-/

public section

open CategoryTheory Limits Opposite TauCeti
open TauCeti.IntermediateField

namespace AlgebraicGeometry

universe u v

section Tower

variable {S T U : Scheme.{u}} {p : U ⟶ S} {r : U ⟶ T} {q : T ⟶ S}
  (w : r ≫ q = p) {P : (Over S)ᵒᵖ ⥤ Type v} {X : Over U}
  (e : ((Over.map p).op ⋙ P).RepresentableBy X)

private noncomputable def representationInTower :
    ((Over.map r).op ⋙ (Over.map q).op ⋙ P).RepresentableBy X :=
  e.ofIso (Functor.isoWhiskerRight
    (NatIso.op (Over.mapCongr p (r ≫ q) w.symm ≪≫ Over.mapComp r q)).symm P)

private lemma representationInTower_sectionsEquiv {Z : Over T} (c : Z.left ⟶ U)
    (hc : c ≫ r = Z.hom)
    (ζ : P.obj (op ((Over.map q).obj Z))) :
    -- Over.map composes the structure morphism with q.
    ((representationInTower w e).sectionsEquiv c hc ζ).left =
      (e.sectionsEquiv (Z := (Over.map q).obj Z) c (by
        change c ≫ p = Z.hom ≫ q
        rw [← w, ← Category.assoc, hc]) ζ).left := by
  suffices h : (representationInTower w e).sectionsEquiv c hc ζ =
      e.sectionsEquiv (Z := (Over.map q).obj Z) c (by
        change c ≫ p = Z.hom ≫ q
        rw [← w, ← Category.assoc, hc]) ζ from congrArg Over.Hom.left h
  rw [Functor.RepresentableBy.sectionsEquiv_apply_eq,
    Functor.RepresentableBy.sectionsEquiv_apply_eq]
  -- The transported representation applies the original hom-equivalence after two restrictions.
  change e.homEquiv.symm (P.map _ (P.map _ ζ)) = e.homEquiv.symm (P.map _ ζ)
  congr 1
  rw [← P.map_comp_apply]
  refine congrArg (fun g ↦ P.map g ζ) ?_
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  simp [NatIso.op]

private theorem representationInTower_action :
    let A := pullback r (X.hom ≫ r)
    let c : A ⟶ U := pullback.fst r (X.hom ≫ r)
    let x : A ⟶ X.left := pullback.snd r (X.hom ≫ r)
    ((representationInTower w e).descentDatum).act =
      pullback.lift c x (by
        rw [← w, ← Category.assoc c, pullback.condition]
        simp only [Category.assoc]
        rfl) ≫ e.descentDatum.act := by
  dsimp only
  let A := pullback r (X.hom ≫ r)
  let c : A ⟶ U := pullback.fst r (X.hom ≫ r)
  let x : A ⟶ X.left := pullback.snd r (X.hom ≫ r)
  let Z := Over.mk (c ≫ r)
  have hx : (x ≫ X.hom) ≫ r = Z.hom :=
    (Category.assoc _ _ _).trans pullback.condition.symm
  let e' := representationInTower w e
  let ζ := (e'.sectionsEquiv (Z := Z) (x ≫ X.hom) hx).symm
    (Over.homMk x : Over.mk (x ≫ X.hom) ⟶ X)
  have hζ : (e'.sectionsEquiv (Z := Z) (x ≫ X.hom) hx ζ).left = x := by simp [ζ]
  have h₁ := e'.lift_act_descentDatum (Z := Z) c (x ≫ X.hom) rfl hx ζ
  have h₁' : pullback.lift c x pullback.condition ≫ e'.descentDatum.act =
      (e'.sectionsEquiv c rfl ζ).left := by
    refine (congrArg (· ≫ e'.descentDatum.act) ?_).trans h₁
    exact pullback.hom_ext (by simp) (by simp [hζ])
  -- The same section over the ground field has the same two lifts.
  have h₂ := e.lift_act_descentDatum (Z := (Over.map q).obj Z) c (x ≫ X.hom)
    (by change c ≫ p = (c ≫ r) ≫ q; rw [← w, Category.assoc])
    (by change (x ≫ X.hom) ≫ p = (c ≫ r) ≫ q; rw [← w, ← Category.assoc, hx]; rfl) ζ
  have h₂' : pullback.lift c x (by
      rw [← w, ← Category.assoc c, pullback.condition]
      simp only [Category.assoc]
      rfl) ≫ e.descentDatum.act =
      (e.sectionsEquiv (Z := (Over.map q).obj Z) c (by
        change c ≫ p = (c ≫ r) ≫ q; rw [← w, Category.assoc]) ζ).left := by
    refine (congrArg (· ≫ e.descentDatum.act) ?_).trans h₂
    apply pullback.hom_ext
    · simp
    · simp only [pullback.lift_snd,
        ← representationInTower_sectionsEquiv w e (x ≫ X.hom) hx ζ]
      exact hζ.symm
  have hid : pullback.lift c x pullback.condition = 𝟙 A :=
    pullback.hom_ext (by simp [c]) (by simp [x])
  rw [hid, Category.id_comp] at h₁'
  exact h₁'.trans ((representationInTower_sectionsEquiv w e c rfl ζ).trans h₂'.symm)

end Tower

section Fields

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

private theorem isSheafFor_counit_of_field (E : FiniteSubextension K L)
    {P : (Over (Spec (.of E.val)))ᵒᵖ ⥤ Type v}
    (hP : Presieve.IsSheaf (Scheme.fpqcTopology.over (Spec (.of E.val))) P)
    (Z : Over (Spec (.of E.val))) :
    Presieve.IsSheafFor P
      (.singleton ((Over.mapPullbackAdj (Spec.algebraMap E.val L)).counit.app Z)) := by
  let r := Spec.algebraMap E.val L
  have : Flat r := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have : Surjective r := ⟨fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  rw [Presieve.isSheafFor_iff_generate]
  apply hP
  rw [GrothendieckTopology.mem_over_iff, ← Presieve.ofArrows_pUnit.{0}]
  -- The singleton sieve is generated by the pullback projection.
  change Sieve.overEquiv _ (Sieve.ofArrows _ _) ∈ _
  rw [Sieve.overEquiv_ofArrows]
  apply Precoverage.generate_mem_toGrothendieck
  rw [Presieve.ofArrows_pUnit, Over.mapPullbackAdj_counit_app]
  exact (pullback.fst Z.hom r).singleton_mem_fpqcPrecoverage

/-- If the restriction of an fpqc sheaf to an algebraic field extension
is represented by a finitely presented scheme, it is already represented
after restriction to some finite intermediate field. The pullback square
identifies the finite model with the original representative. -/
theorem exists_finiteSubextension_representableBy {P : (Over (Spec (.of K)))ᵒᵖ ⥤ Type v}
    (hP : ∀ E : FiniteSubextension K L, Presieve.IsSheaf
      (Scheme.fpqcTopology.over (Spec (.of E.val)))
      ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K E.val)))).op ⋙ P))
    {X : Over (Spec (.of L))}
    (e : ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K L)))).op ⋙ P).RepresentableBy X)
    [LocallyOfFinitePresentation X.hom] [QuasiCompact X.hom] [QuasiSeparated X.hom] :
    ∃ (F : FiniteSubextension K L) (Y : Over (Spec (.of F.val))) (b : X.left ⟶ Y.left),
      IsPullback b X.hom Y.hom (Spec.algebraMap F.val L) ∧
        Nonempty (((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K F.val)))).op ⋙
          P).RepresentableBy Y) := by
  obtain ⟨E, Y, g, hg, _, _, a, ha⟩ := X.hom.exists_isPullback_finiteSubextension K L
  have : LocallyOfFinitePresentation g := hg
  obtain ⟨F, hEF, hact⟩ := exists_finiteSubextension_action_invariant
    e.descentDatum E g a ha.w
  let r := Spec.algebraMap F.val L
  let χ := Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hEF).toRingHom)
  have hχ : r ≫ χ = Spec.algebraMap E.val L := by
    rw [← Spec.map_comp]
    rfl
  let G : Over (Spec (.of F.val)) := Over.mk (pullback.snd g χ)
  have h₀ : a ≫ g = (X.hom ≫ r) ≫ χ := by
    rw [ha.w, Category.assoc, hχ]
  let b := pullback.lift a (X.hom ≫ r) h₀
  have hb : b ≫ G.hom = X.hom ≫ r := pullback.lift_snd _ _ _
  have hb' : IsPullback b X.hom G.hom r := IsPullback.of_right
    (by rw [pullback.lift_fst, hχ]; exact ha) hb (IsPullback.of_hasPullback g χ)
  let e' := representationInTower (Spec.algebraMap_comp_algebraMap K F.val L) e
  let i : X ≅ (Over.pullback r).obj G := Over.isoMk hb'.isoPullback
    (by exact hb'.isoPullback_hom_snd)
  have hi : i.hom.left ≫ pullback.fst G.hom r = b := hb'.isoPullback_hom_fst
  have hi₂ : i.hom.left ≫ pullback.snd G.hom r = X.hom := hb'.isoPullback_hom_snd
  let d : e'.descentDatum.Hom (DescentDatum.baseChange r G) :=
    { hom := i.hom
      map_act := by
        let X' := (Over.pullback r).obj G
        let c := pullback.fst r (X.hom ≫ r)
        let x := pullback.snd r (X.hom ≫ r)
        let m := pullback.map r (X.hom ≫ r) r (X'.hom ≫ r) (𝟙 _) i.hom.left (𝟙 _)
          (by simp) (by
            rw [Category.comp_id]
            exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) (Over.w i.hom))).symm)
        -- Name the comparison map, then check the two projections of the action.
        change m ≫ (DescentDatum.baseChange r G).act = e'.descentDatum.act ≫ i.hom.left
        have hm₁ : m ≫ pullback.fst r (X'.hom ≫ r) = c :=
          (pullback.lift_fst _ _ _).trans (Category.comp_id _)
        have hm₂ : m ≫ pullback.snd r (X'.hom ≫ r) = x ≫ i.hom.left :=
          pullback.lift_snd _ _ _
        apply pullback.hom_ext
        · rw [Category.assoc, DescentDatum.baseChange_act_fst, ← Category.assoc m, hm₂,
            Category.assoc, hi, Category.assoc, hi]
          apply pullback.hom_ext
          -- The model over the larger field is itself a pullback of the first model.
          · change (x ≫ b) ≫ pullback.fst g χ = (e'.descentDatum.act ≫ b) ≫ pullback.fst g χ
            rw [Category.assoc, Category.assoc]
            have hf : b ≫ pullback.fst g χ = a := pullback.lift_fst _ _ _
            rw [hf, representationInTower_action]
            symm
            exact hact c x pullback.condition
          · change (x ≫ b) ≫ G.hom = (e'.descentDatum.act ≫ b) ≫ G.hom
            rw [Category.assoc, Category.assoc, hb, e'.descentDatum.act_hom_assoc]
            exact pullback.condition.symm
        · rw [Category.assoc, DescentDatum.baseChange_act_snd, hm₁, Category.assoc, hi₂]
          exact e'.descentDatum.act_hom.symm }
  have : IsIso d.hom := inferInstanceAs (IsIso i.hom)
  refine ⟨F, G, b, hb', ⟨e'.descend (isSheafFor_counit_of_field F (hP F)) d.inv⟩⟩

end Fields

end AlgebraicGeometry
