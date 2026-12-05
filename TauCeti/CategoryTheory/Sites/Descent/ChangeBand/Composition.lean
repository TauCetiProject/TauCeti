/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.ChangeBand.Hom

/-!
# Composition after extension of an abelian band

For an abelian banding and a homomorphism of coefficient sheaves, composition of local
isomorphisms descends to their extended torsors on a fixed slice site. Locally the formula is
`([p, a], [q, c]) ↦ [p ≫ q, a * c]`, with the multiplicative notation for additive coefficients.

The construction uses the existing isomorphism torsors and extension of structure group.
Composition, identity and inversion are morphisms of sheaves; their laws hold on every object
of the slice. Evaluation at its terminal object gives `ChangeBandFiber`, a groupoid with the
positive coefficient action, simply transitive on parallel arrows, and the comparison functor
`toChangeBandFiber`. Translation of the identity identifies the coefficients with every automorphism
group (`changeBandFiberAutEquiv`). The comparison functor is essentially surjective, and fully
faithful along an isomorphism of coefficient sheaves (`fullyFaithfulToChangeBandFiber`).
Transport of the extended sheaves in their endpoints (`changeBandHomMap`) is
composition with the images of the transporting arrows.

The object and arrow universes of the site and the fibres remain independent. In particular
the construction admits site objects in `Type (u+1)`, site arrows in `Type u`, and fibres in
`Cat.{u, u+1}`. Sheafification is required in the coefficient universe, as for `Torsor.map`.

## References

* [Martin Olsson, *Stacks*](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Theorem 31.7 (reverse construction).
-/

public noncomputable section

universe v u v' u'

open CategoryTheory Opposite Bicategory MonoidalCategory

namespace CategoryTheory.Pseudofunctor.AbelianBanding

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {J : GrothendieckTopology C} {A B : Sheaf J AddCommGrpCat.{v'}}
  (b : F.AbelianBanding J A) (φ : A ⟶ B) {U : C} [F.IsGerbe J]
  [HasWeakSheafify (J.over U) (Type v')]
  [(J.over U).WEqualsLocallyBijective (Type v')]

private abbrev sourceTorsor (x y : F.obj (.mk (op U))) :=
  b.sheafHomTorsor x y (IsGerbe.exists_covering_iso (J := J) x y)

private abbrev sourceEquiv (x y : F.obj (.mk (op U))) (T : (Over U)ᵒᵖ) :=
  b.sheafHomTorsorEquiv (IsGerbe.exists_covering_iso (J := J) x y) T

private abbrev bandMap :=
  (abelianSheafToGrpSheaf (J.over U)).map ((J.overPullback AddCommGrpCat U).map φ)

private abbrev coefficient (T : (Over U)ᵒᵖ) :=
  ((abelianSheafToGrpSheaf (J.over U)).obj
    ((J.overPullback AddCommGrpCat U).obj B)).obj.obj T

private def chart {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.presheafHom x y).obj T) :
    coefficient (B := B) T ≃ ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T :=
  ((abelianSheafToGrpSheafObjEquiv ((J.overPullback AddCommGrpCat U).obj B) T).symm.toEquiv.trans
    Multiplicative.toAdd).trans (b.changeBandHomEquiv φ p)

private lemma chart_apply {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.presheafHom x y).obj T) (a : coefficient (B := B) T) :
    b.chart φ p a = a • (b.toChangeBandHom φ x y).hom.app T p := by
  dsimp only [chart]
  erw [Equiv.trans_apply, Equiv.trans_apply, changeBandHomEquiv_apply]
  exact b.changeBandHomMk_toAdd φ p a

private lemma chart_map {x y : F.obj (.mk (op U))} {T T' : (Over U)ᵒᵖ}
    (f : T ⟶ T') (p : (F.presheafHom x y).obj T) (a : coefficient (B := B) T) :
    ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map f (b.chart φ p a) =
      b.chart φ ((F.presheafHom x y).map f p)
        (((abelianSheafToGrpSheaf (J.over U)).obj
          ((J.overPullback AddCommGrpCat U).obj B)).obj.map f a) := by
  rw [chart_apply, Sheaf.Torsor.map_smul, chart_apply]
  exact congrArg (_ • ·) (NatTrans.naturality_apply (b.toChangeBandHom φ x y).hom f p).symm

private lemma chart_action {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.presheafHom x y).obj T)
    (g : ((abelianSheafToGrpSheaf (J.over U)).obj
      ((J.overPullback AddCommGrpCat U).obj A)).obj.obj T)
    (a : coefficient (B := B) T) :
    b.chart φ (b.homAct p ((abelianSheafToGrpSheafObjEquiv _ T).symm g)) a =
      b.chart φ p (a * (bandMap φ).hom.app T g) := by
  rw [chart_apply, chart_apply, ← b.sheafHomTorsor_smul
    (IsGerbe.exists_covering_iso x y) g p]
  rw [toChangeBandHom_def]
  erw [Sheaf.Torsor.toMap_smul]
  exact (mul_smul _ _ _).symm

private def chartComp {x y z : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.presheafHom x y).obj T) (q : (F.presheafHom y z).obj T)
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T)
    (t : ((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.obj T) :
    ((b.changeBandHomFunctor φ U).obj (op x, z)).sheaf.obj.obj T :=
  b.chart φ ((presheafHomComp x y z).app T (p, q))
    ((b.chart φ p).symm s * (b.chart φ q).symm t)

private lemma chartComp_chart {x y z : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.presheafHom x y).obj T) (q : (F.presheafHom y z).obj T)
    (a c : coefficient (B := B) T) :
    b.chartComp φ p q (b.chart φ p a) (b.chart φ q c) = b.chart φ (p ≫ q) (a * c) := by
  dsimp only [chartComp]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact congrArg (fun r ↦ b.chart φ r (a * c)) (presheafHomComp_app_apply x y z T (p, q))

omit [HasWeakSheafify (J.over U) (Type v')]
  [(J.over U).WEqualsLocallyBijective (Type v')] in
private lemma exists_homAct_eq {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p p' : (F.presheafHom x y).obj T) :
    ∃ g, b.homAct p' ((abelianSheafToGrpSheafObjEquiv
      ((J.overPullback AddCommGrpCat U).obj A) T).symm g) = p := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf (J.over U)).obj
      ((J.overPullback AddCommGrpCat U).obj A)).obj.obj T)
    (b.sourceEquiv x y T p') (b.sourceEquiv x y T p)
  rw [sheafHomTorsorEquiv_smul] at hg
  exact ⟨g, (b.sourceEquiv x y T).injective hg⟩

private lemma chartComp_change {x y z : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p p' : (F.presheafHom x y).obj T) (q q' : (F.presheafHom y z).obj T)
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T)
    (t : ((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.obj T) :
    b.chartComp φ p q s t = b.chartComp φ p' q' s t := by
  obtain ⟨a, rfl⟩ := (b.chart φ p').surjective s
  obtain ⟨c, rfl⟩ := (b.chart φ q').surjective t
  obtain ⟨g, rfl⟩ := b.exists_homAct_eq p' p
  obtain ⟨h, rfl⟩ := b.exists_homAct_eq q' q
  have hc := b.sheafHomTorsor_smul_comp_smul
    (IsGerbe.exists_covering_iso (J := J) x y) (IsGerbe.exists_covering_iso (J := J) y z)
    (b.sourceEquiv x y T p) (b.sourceEquiv y z T q) g h
  simp only [sheafHomTorsorEquiv_smul, Equiv.symm_apply_apply] at hc
  rw [chartComp_chart, hc, chart_action, chart_action, chart_action, chartComp_chart]
  congr 1
  rw [map_mul]
  exact mul_mul_mul_comm _ _ _ _

private lemma chartComp_map {x y z : F.obj (.mk (op U))} {T T' : (Over U)ᵒᵖ}
    (f : T ⟶ T') (p : (F.presheafHom x y).obj T) (q : (F.presheafHom y z).obj T)
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T)
    (t : ((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.obj T) :
    ((b.changeBandHomFunctor φ U).obj (op x, z)).sheaf.obj.map f (b.chartComp φ p q s t) =
      b.chartComp φ ((F.presheafHom x y).map f p) ((F.presheafHom y z).map f q)
        (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map f s)
        (((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.map f t) := by
  obtain ⟨a, rfl⟩ := (b.chart φ p).surjective s
  obtain ⟨c, rfl⟩ := (b.chart φ q).surjective t
  rw [chartComp_chart, chart_map, chart_map, chart_map, chartComp_chart, map_mul]
  congr 2
  exact pullHom_comp p q f.unop.left T'.unop.hom T'.unop.hom T'.unop.hom
    (Over.w f.unop) (Over.w f.unop) (Over.w f.unop)

private def compositionCover (x y z : F.obj (.mk (op U))) (T : Over U) : Sieve T where
  arrows V _ := Nonempty ((F.presheafHom x y).obj (op V)) ∧
    Nonempty ((F.presheafHom y z).obj (op V))
  downward_closed := fun ⟨hp, hq⟩ f ↦
    ⟨hp.map ((F.presheafHom x y).map f.op), hq.map ((F.presheafHom y z).map f.op)⟩

omit [HasWeakSheafify (J.over U) (Type v')]
  [(J.over U).WEqualsLocallyBijective (Type v')] in
private lemma compositionCover_mem (x y z : F.obj (.mk (op U))) (T : Over U) :
    compositionCover (F := F) x y z T ∈ (J.over U) T := by
  apply (J.over U).superset_covering _ ((J.over U).intersection_covering
    ((coversTop_presheafHom (IsGerbe.exists_covering_hom (J := J) x y)) T)
    ((coversTop_presheafHom (IsGerbe.exists_covering_hom (J := J) y z)) T))
  rintro V f ⟨⟨⟨P, ⟨p⟩⟩, ⟨a⟩⟩, ⟨⟨Q, ⟨q⟩⟩, ⟨c⟩⟩⟩
  exact ⟨⟨(F.presheafHom x y).map a.op p⟩, ⟨(F.presheafHom y z).map c.op q⟩⟩

private lemma ext_of_compositionCover (x y z : F.obj (.mk (op U)))
    {w v : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    {s t : ((b.changeBandHomFunctor φ U).obj (op w, v)).sheaf.obj.obj T}
    (h : ∀ (V : Over U) (f : V ⟶ T.unop), compositionCover (F := F) x y z T.unop f →
      ((b.changeBandHomFunctor φ U).obj (op w, v)).sheaf.obj.map f.op s =
        ((b.changeBandHomFunctor φ U).obj (op w, v)).sheaf.obj.map f.op t) : s = t :=
  (((isSheaf_iff_isSheaf_of_type _ _).1
    ((b.changeBandHomFunctor φ U).obj (op w, v)).sheaf.property).isSeparated _
      (compositionCover_mem (J := J) x y z T.unop)).ext h

private def compositionFamily {x y z : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T)
    (t : ((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.obj T) :
    Presieve.FamilyOfElements ((b.changeBandHomFunctor φ U).obj (op x, z)).sheaf.obj
      (compositionCover (F := F) x y z T.unop).arrows :=
  fun _ f hf ↦ b.chartComp φ hf.1.some hf.2.some
    (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map f.op s)
    (((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.map f.op t)

private lemma compositionFamily_compatible {x y z : F.obj (.mk (op U))}
    {T : (Over U)ᵒᵖ}
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T)
    (t : ((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.obj T) :
    (b.compositionFamily φ s t).Compatible := by
  rw [Presieve.compatible_iff_sieveCompatible]
  intro V W f g hf
  dsimp only [compositionFamily]
  rw [chartComp_map, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
  exact b.chartComp_change φ _ _ _ _ _ _

private def compSection {x y z : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T)
    (t : ((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.obj T) :
    ((b.changeBandHomFunctor φ U).obj (op x, z)).sheaf.obj.obj T :=
  (((isSheaf_iff_isSheaf_of_type _ _).1 ((b.changeBandHomFunctor φ U).obj (op x, z)).sheaf.property)
    _ (compositionCover_mem (J := J) x y z T.unop)).amalgamate
      (b.compositionFamily φ s t) (b.compositionFamily_compatible φ s t)

private lemma compSection_restrict {x y z : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T)
    (t : ((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.obj T) {V : Over U}
    (f : V ⟶ T.unop)
    (hf : compositionCover (F := F) x y z T.unop f) :
    ((b.changeBandHomFunctor φ U).obj (op x, z)).sheaf.obj.map f.op (b.compSection φ s t) =
      b.chartComp φ hf.1.some hf.2.some
        (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map f.op s)
        (((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.map f.op t) :=
  Presieve.IsSheafFor.valid_glue _ (b.compositionFamily_compatible φ s t) f hf

private lemma compSection_chart {x y z : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.presheafHom x y).obj T) (q : (F.presheafHom y z).obj T)
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T)
    (t : ((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.obj T) :
    b.compSection φ s t = b.chartComp φ p q s t := by
  apply b.ext_of_compositionCover φ x y z
  intro V f hf
  rw [b.compSection_restrict φ s t f hf, chartComp_map]
  exact b.chartComp_change φ _ _ _ _ _ _

private lemma compSection_map {x y z : F.obj (.mk (op U))} {T T' : (Over U)ᵒᵖ}
    (f : T ⟶ T')
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T)
    (t : ((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.obj T) :
    ((b.changeBandHomFunctor φ U).obj (op x, z)).sheaf.obj.map f (b.compSection φ s t) =
      b.compSection φ (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map f s)
        (((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.map f t) := by
  apply b.ext_of_compositionCover φ x y z
  intro V g hg
  calc
    _ = ((b.changeBandHomFunctor φ U).obj (op x, z)).sheaf.obj.map (f ≫ g.op)
        (b.compSection φ s t) :=
      (Functor.map_comp_apply _ f g.op _).symm
    _ = _ := (b.compSection_restrict φ s t (g ≫ f.unop) hg).trans (by
      rw [b.compSection_restrict φ _ _ g hg]
      congr 1 <;> exact Functor.map_comp_apply _ _ _ _)

private lemma compSection_mk {x y z : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.presheafHom x y).obj T) (q : (F.presheafHom y z).obj T)
    (a c : coefficient (B := B) T) :
    b.compSection φ (b.chart φ p a) (b.chart φ q c) = b.chart φ (p ≫ q) (a * c) :=
  (b.compSection_chart φ p q _ _).trans (b.chartComp_chart φ p q a c)

private def idSection (x : F.obj (.mk (op U))) (T : (Over U)ᵒᵖ) :
    ((b.changeBandHomFunctor φ U).obj (op x, x)).sheaf.obj.obj T :=
  (b.toChangeBandHom φ x x).hom.app T (𝟙 _)

private lemma idSection_chart (x : F.obj (.mk (op U))) (T : (Over U)ᵒᵖ) :
    b.idSection φ x T = b.chart φ (𝟙 ((F.map T.unop.hom.op.toLoc).toFunctor.obj x)) 1 := by
  simp only [idSection, chart_apply, one_smul]

private lemma idSection_map (x : F.obj (.mk (op U))) {T T' : (Over U)ᵒᵖ}
    (f : T ⟶ T') :
    ((b.changeBandHomFunctor φ U).obj (op x, x)).sheaf.obj.map f (b.idSection φ x T) =
      b.idSection φ x T' := by
  unfold idSection
  erw [← NatTrans.naturality_apply]
  exact congrArg ((b.toChangeBandHom φ x x).hom.app T')
    (pullHom_id_self T.unop.hom f.unop.left T'.unop.hom (Over.w f.unop))

private lemma idSection_comp {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T) :
    b.compSection φ (b.idSection φ x T) s = s := by
  apply b.ext_of_compositionCover φ x y y
  intro V f hf
  rw [compSection_map, idSection_map]
  obtain ⟨a, ha⟩ := (b.chart φ hf.1.some).surjective
    (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map f.op s)
  rw [← ha, idSection_chart, compSection_mk, Category.id_comp, one_mul]

private lemma compSection_id {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T) :
    b.compSection φ s (b.idSection φ y T) = s := by
  apply b.ext_of_compositionCover φ x y y
  intro V f hf
  rw [compSection_map, idSection_map]
  obtain ⟨a, ha⟩ := (b.chart φ hf.1.some).surjective
    (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map f.op s)
  rw [← ha, idSection_chart, compSection_mk, Category.comp_id, mul_one]

private lemma compSection_assoc_charts {w x y z : F.obj (.mk (op U))}
    {T : (Over U)ᵒᵖ} (p : (F.presheafHom w x).obj T)
    (q : (F.presheafHom x y).obj T) (r : (F.presheafHom y z).obj T)
    (a c d : coefficient (B := B) T) :
    b.compSection φ (b.compSection φ (b.chart φ p a) (b.chart φ q c)) (b.chart φ r d) =
      b.compSection φ (b.chart φ p a) (b.compSection φ (b.chart φ q c) (b.chart φ r d)) := by
  calc
    _ = b.compSection φ (b.chart φ (p ≫ q) (a * c)) (b.chart φ r d) :=
      congrArg (fun h ↦ b.compSection φ h (b.chart φ r d)) (b.compSection_mk φ p q a c)
    _ = b.chart φ ((p ≫ q) ≫ r) ((a * c) * d) := b.compSection_mk φ (p ≫ q) r _ _
    _ = b.chart φ (p ≫ q ≫ r) (a * (c * d)) := by rw [Category.assoc, mul_assoc]
    _ = b.compSection φ (b.chart φ p a) (b.chart φ (q ≫ r) (c * d)) :=
      (b.compSection_mk φ p (q ≫ r) _ _).symm
    _ = _ := congrArg (b.compSection φ (b.chart φ p a)) (b.compSection_mk φ q r c d).symm

private lemma compSection_assoc_anchors {w x y z : F.obj (.mk (op U))}
    {T : (Over U)ᵒᵖ} (p : (F.presheafHom w x).obj T)
    (q : (F.presheafHom x y).obj T) (r : (F.presheafHom y z).obj T)
    (s : ((b.changeBandHomFunctor φ U).obj (op w, x)).sheaf.obj.obj T)
    (t : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T)
    (v : ((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.obj T) :
    b.compSection φ (b.compSection φ s t) v = b.compSection φ s (b.compSection φ t v) := by
  obtain ⟨a, rfl⟩ := (b.chart φ p).surjective s
  obtain ⟨c, rfl⟩ := (b.chart φ q).surjective t
  obtain ⟨d, rfl⟩ := (b.chart φ r).surjective v
  exact b.compSection_assoc_charts φ p q r a c d

private lemma compSection_assoc {w x y z : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (s : ((b.changeBandHomFunctor φ U).obj (op w, x)).sheaf.obj.obj T)
    (t : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T)
    (r : ((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.obj T) :
    b.compSection φ (b.compSection φ s t) r = b.compSection φ s (b.compSection φ t r) := by
  apply (((isSheaf_iff_isSheaf_of_type _ _).1
    ((b.changeBandHomFunctor φ U).obj (op w, z)).sheaf.property).isSeparated _
      ((J.over U).intersection_covering
        (compositionCover_mem (J := J) w x y T.unop)
        (compositionCover_mem (J := J) x y z T.unop))).ext
  intro V f hf
  simp only [compSection_map]
  exact b.compSection_assoc_anchors φ hf.1.1.some hf.1.2.some hf.2.2.some _ _ _

omit [HasWeakSheafify (J.over U) (Type v')]
  [(J.over U).WEqualsLocallyBijective (Type v')] in
private def presheafHomInv {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.presheafHom x y).obj T) : (F.presheafHom y x).obj T :=
  have : IsGroupoid (F.obj (.mk (op T.unop.left))) := IsGerbe.isGroupoid (J := J) _
  -- A Hom-presheaf section is a morphism between the two pullbacks in the fibre at `T.left`.
  inv p

omit [HasWeakSheafify (J.over U) (Type v')]
  [(J.over U).WEqualsLocallyBijective (Type v')] in
private lemma comp_presheafHomInv {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.presheafHom x y).obj T) : p ≫ presheafHomInv (J := J) p = 𝟙 _ := by
  have : IsGroupoid (F.obj (.mk (op T.unop.left))) := IsGerbe.isGroupoid (J := J) _
  exact IsIso.hom_inv_id _

omit [HasWeakSheafify (J.over U) (Type v')]
  [(J.over U).WEqualsLocallyBijective (Type v')] in
private lemma presheafHomInv_comp {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.presheafHom x y).obj T) : presheafHomInv (J := J) p ≫ p = 𝟙 _ := by
  have : IsGroupoid (F.obj (.mk (op T.unop.left))) := IsGerbe.isGroupoid (J := J) _
  exact IsIso.inv_hom_id _

private lemma chart_eq_idSection {x : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.presheafHom x x).obj T) (a : coefficient (B := B) T)
    (hp : p = 𝟙 _) (ha : a = 1) : b.chart φ p a = b.idSection φ x T := by
  rw [hp, ha, ← idSection_chart]

private def chartInverse {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.presheafHom x y).obj T)
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T) :
    ((b.changeBandHomFunctor φ U).obj (op y, x)).sheaf.obj.obj T :=
  b.chart φ (presheafHomInv (J := J) p) ((b.chart φ p).symm s)⁻¹

private lemma chartInverse_right {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.presheafHom x y).obj T)
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T) :
    b.compSection φ s (b.chartInverse φ p s) = b.idSection φ x T := by
  obtain ⟨a, rfl⟩ := (b.chart φ p).surjective s
  dsimp only [chartInverse]
  rw [Equiv.symm_apply_apply]
  exact (b.compSection_mk φ p (presheafHomInv (J := J) p) a a⁻¹).trans
    (b.chart_eq_idSection φ _ _ (comp_presheafHomInv p) (mul_inv_cancel a))

private lemma chartInverse_left {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.presheafHom x y).obj T)
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T) :
    b.compSection φ (b.chartInverse φ p s) s = b.idSection φ y T := by
  obtain ⟨a, rfl⟩ := (b.chart φ p).surjective s
  dsimp only [chartInverse]
  rw [Equiv.symm_apply_apply]
  exact (b.compSection_mk φ (presheafHomInv (J := J) p) p a⁻¹ a).trans
    (b.chart_eq_idSection φ _ _ (presheafHomInv_comp p) (inv_mul_cancel a))

private lemma inverse_unique {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T)
    (t v : ((b.changeBandHomFunctor φ U).obj (op y, x)).sheaf.obj.obj T)
    (ht : b.compSection φ s t = b.idSection φ x T)
    (hv : b.compSection φ v s = b.idSection φ y T) : t = v := by
  calc
    t = b.compSection φ (b.idSection φ y T) t := (b.idSection_comp φ t).symm
    _ = b.compSection φ (b.compSection φ v s) t := congrArg (b.compSection φ · t) hv.symm
    _ = b.compSection φ v (b.compSection φ s t) := b.compSection_assoc φ v s t
    _ = b.compSection φ v (b.idSection φ x T) := congrArg (b.compSection φ v) ht
    _ = v := b.compSection_id φ v

private lemma chartInverse_map {x y : F.obj (.mk (op U))} {T T' : (Over U)ᵒᵖ}
    (f : T ⟶ T') (p : (F.presheafHom x y).obj T) (p' : (F.presheafHom x y).obj T')
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T) :
    ((b.changeBandHomFunctor φ U).obj (op y, x)).sheaf.obj.map f (b.chartInverse φ p s) =
      b.chartInverse φ p' (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map f s) := by
  apply b.inverse_unique φ (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map f s)
  · rw [← compSection_map, chartInverse_right, idSection_map]
  · exact b.chartInverse_left φ p' _

private def inverseFamily {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T) :
    Presieve.FamilyOfElements ((b.changeBandHomFunctor φ U).obj (op y, x)).sheaf.obj
      (compositionCover (F := F) x y x T.unop).arrows :=
  fun _ f hf ↦ b.chartInverse φ hf.1.some
    (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map f.op s)

private lemma inverseFamily_compatible {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T) :
    (b.inverseFamily φ s).Compatible := by
  rw [Presieve.compatible_iff_sieveCompatible]
  intro V W f g hf
  dsimp only [inverseFamily]
  symm
  rw [op_comp, Functor.map_comp_apply]
  exact b.chartInverse_map φ g.op _ _ _

private def invSection {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T) :
    ((b.changeBandHomFunctor φ U).obj (op y, x)).sheaf.obj.obj T :=
  (((isSheaf_iff_isSheaf_of_type _ _).1 ((b.changeBandHomFunctor φ U).obj (op y, x)).sheaf.property)
    _ (compositionCover_mem (J := J) x y x T.unop)).amalgamate
      (b.inverseFamily φ s) (b.inverseFamily_compatible φ s)

private lemma invSection_restrict {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T) {V : Over U}
    (f : V ⟶ T.unop)
    (hf : compositionCover (F := F) x y x T.unop f) :
    ((b.changeBandHomFunctor φ U).obj (op y, x)).sheaf.obj.map f.op (b.invSection φ s) =
      b.chartInverse φ hf.1.some
        (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map f.op s) :=
  Presieve.IsSheafFor.valid_glue _ (b.inverseFamily_compatible φ s) f hf

private lemma comp_invSection {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T) :
    b.compSection φ s (b.invSection φ s) = b.idSection φ x T := by
  apply b.ext_of_compositionCover φ x y x
  intro V f hf
  rw [compSection_map, invSection_restrict _ _ _ _ hf, idSection_map]
  exact b.chartInverse_right φ _ _

private lemma invSection_comp {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T) :
    b.compSection φ (b.invSection φ s) s = b.idSection φ y T := by
  apply b.ext_of_compositionCover φ x y x
  intro V f hf
  rw [compSection_map, invSection_restrict _ _ _ _ hf, idSection_map]
  exact b.chartInverse_left φ _ _

private lemma invSection_map {x y : F.obj (.mk (op U))} {T T' : (Over U)ᵒᵖ}
    (f : T ⟶ T')
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T) :
    ((b.changeBandHomFunctor φ U).obj (op y, x)).sheaf.obj.map f (b.invSection φ s) =
      b.invSection φ (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map f s) := by
  apply b.inverse_unique φ (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map f s)
  · rw [← compSection_map, comp_invSection, idSection_map]
  · exact b.invSection_comp φ _

private lemma invSection_mk {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.map T.unop.hom.op.toLoc).toFunctor.obj x ≅
      (F.map T.unop.hom.op.toLoc).toFunctor.obj y) (a : coefficient (B := B) T) :
    b.invSection φ (b.chart φ p.hom a) = b.chart φ p.inv a⁻¹ := by
  apply b.inverse_unique φ (b.chart φ p.hom a)
  · exact b.comp_invSection φ _
  · exact (b.compSection_mk φ p.inv p.hom a⁻¹ a).trans
      (b.chart_eq_idSection φ _ _ p.inv_hom_id (inv_mul_cancel a))

private lemma chart_mul {x y : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.presheafHom x y).obj T)
    (a c : coefficient (B := B) T) :
    a • b.chart φ p c = b.chart φ p (a * c) := by
  rw [chart_apply, chart_apply, mul_smul]

private lemma compSection_smul_charts {x y z : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (p : (F.presheafHom x y).obj T) (q : (F.presheafHom y z).obj T)
    (a c d e : coefficient (B := B) T) :
    b.compSection φ (a • b.chart φ p d) (c • b.chart φ q e) =
      (a * c) • b.compSection φ (b.chart φ p d) (b.chart φ q e) := by
  rw [chart_mul, chart_mul, compSection_mk, compSection_mk, chart_mul]
  apply congrArg (b.chart φ (p ≫ q))
  exact mul_mul_mul_comm _ _ _ _

private lemma compSection_smul {x y z : F.obj (.mk (op U))} {T : (Over U)ᵒᵖ}
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T)
    (t : ((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.obj T)
    (a c : coefficient (B := B) T) :
    b.compSection φ (a • s) (c • t) = (a * c) • b.compSection φ s t := by
  apply b.ext_of_compositionCover φ x y z
  intro V f hf
  simp only [compSection_map, Sheaf.Torsor.map_smul, map_mul]
  obtain ⟨d, hd⟩ := (b.chart φ hf.1.some).surjective
    (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map f.op s)
  obtain ⟨e, he⟩ := (b.chart φ hf.2.some).surjective
    (((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.map f.op t)
  rw [← hd, ← he]
  exact b.compSection_smul_charts φ _ _ _ _ d e

/-- Composition on the extended isomorphism sheaves on the fixed slice site.
In local trivializations it sends `([p, a], [q, c])` to `[p ≫ q, a * c]`. -/
def changeBandComp (x y z : F.obj (.mk (op U))) :
    ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf ⊗
      ((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf ⟶
      ((b.changeBandHomFunctor φ U).obj (op x, z)).sheaf :=
  ObjectProperty.homMk
    { app T := TypeCat.ofHom fun p ↦ b.compSection φ p.1 p.2
      naturality T T' f := by
        ext p
        exact (b.compSection_map φ f p.1 p.2).symm }

/-- The identity section of an extended isomorphism sheaf, represented by `[𝟙, 1]`. -/
def changeBandId (x : F.obj (.mk (op U))) :
    𝟙_ (Sheaf (J.over U) (Type v')) ⟶ ((b.changeBandHomFunctor φ U).obj (op x, x)).sheaf :=
  ObjectProperty.homMk
    { app T := TypeCat.ofHom fun _ ↦ b.idSection φ x T
      naturality T T' f := by
        ext _
        exact (b.idSection_map φ x f).symm }

/-- Inversion on extended isomorphism sheaves, locally `[p, a] ↦ [p⁻¹, a⁻¹]`. -/
def changeBandInv (x y : F.obj (.mk (op U))) :
    ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf ⟶
      ((b.changeBandHomFunctor φ U).obj (op y, x)).sheaf :=
  ObjectProperty.homMk
    { app T := TypeCat.ofHom fun s ↦ b.invSection φ s
      naturality T T' f := by
        ext s
        exact (b.invSection_map φ f s).symm }

/-- The composition formula on local representatives, with multiplicative notation for
coefficients of the abelian sheaf. -/
lemma changeBandComp_toMap {x y z : F.obj (.mk (op U))} (T : (Over U)ᵒᵖ)
    (p : (F.presheafHom x y).obj T) (q : (F.presheafHom y z).obj T)
    (a c : ((abelianSheafToGrpSheaf (J.over U)).obj
      ((J.overPullback AddCommGrpCat U).obj B)).obj.obj T) :
    (b.changeBandComp φ x y z).hom.app T
      (a • (b.toChangeBandHom φ x y).hom.app T p,
      c • (b.toChangeBandHom φ y z).hom.app T q) =
        (a * c) • (b.toChangeBandHom φ x z).hom.app T (p ≫ q) := by
  have h := (congrArg₂ (b.compSection φ)
    (b.chart_apply φ p a).symm (b.chart_apply φ q c).symm).trans
      ((b.compSection_mk φ p q a c).trans (b.chart_apply φ (p ≫ q) (a * c)))
  exact h

/-- Composition of additive representatives adds their coefficients. -/
lemma changeBandComp_mk {x y z : F.obj (.mk (op U))} (T : (Over U)ᵒᵖ)
    (p : (F.presheafHom x y).obj T) (q : (F.presheafHom y z).obj T)
    (a c : B.obj.obj (op T.unop.left)) :
    (b.changeBandComp φ x y z).hom.app T
      (b.changeBandHomMk φ p a, b.changeBandHomMk φ q c) =
        b.changeBandHomMk φ (p ≫ q) (a + c) := by
  simp only [changeBandHomMk_def]
  erw [b.changeBandComp_toMap, ← map_mul]
  rfl

/-- The extension maps preserve composition of original local morphisms. -/
lemma changeBandComp_toMap_toMap {x y z : F.obj (.mk (op U))} (T : (Over U)ᵒᵖ)
    (p : (F.presheafHom x y).obj T) (q : (F.presheafHom y z).obj T) :
    (b.changeBandComp φ x y z).hom.app T
      ((b.toChangeBandHom φ x y).hom.app T p,
      (b.toChangeBandHom φ y z).hom.app T q) =
        (b.toChangeBandHom φ x z).hom.app T (p ≫ q) := by
  simpa only [one_mul, one_smul] using b.changeBandComp_toMap φ T p q 1 1

/-- The identity is the image of the original identity morphism. -/
lemma changeBandId_app (x : F.obj (.mk (op U))) (T : (Over U)ᵒᵖ) :
    (b.changeBandId φ x).hom.app T PUnit.unit =
      (b.toChangeBandHom φ x x).hom.app T (𝟙 _) := by
  rfl

/-- The inverse formula on local representatives. -/
@[simp]
lemma changeBandInv_toMap {x y : F.obj (.mk (op U))} (T : (Over U)ᵒᵖ)
    (p : (F.map T.unop.hom.op.toLoc).toFunctor.obj x ≅
      (F.map T.unop.hom.op.toLoc).toFunctor.obj y)
    (a : ((abelianSheafToGrpSheaf (J.over U)).obj
      ((J.overPullback AddCommGrpCat U).obj B)).obj.obj T) :
    (b.changeBandInv φ x y).hom.app T (a • (b.toChangeBandHom φ x y).hom.app T p.hom) =
      a⁻¹ • (b.toChangeBandHom φ y x).hom.app T p.inv := by
  have h := (congrArg (b.invSection φ) (b.chart_apply φ p.hom a).symm).trans
      ((b.invSection_mk φ p a).trans (b.chart_apply φ p.inv a⁻¹))
  exact h

/-- Inversion of an additive representative negates its coefficient. -/
@[simp]
lemma changeBandInv_mk {x y : F.obj (.mk (op U))} (T : (Over U)ᵒᵖ)
    (p : (F.map T.unop.hom.op.toLoc).toFunctor.obj x ≅
      (F.map T.unop.hom.op.toLoc).toFunctor.obj y)
    (a : B.obj.obj (op T.unop.left)) :
    (b.changeBandInv φ x y).hom.app T (b.changeBandHomMk φ p.hom a) =
      b.changeBandHomMk φ p.inv (-a) := by
  simp only [changeBandHomMk_def]
  erw [b.changeBandInv_toMap, ← map_inv]
  rfl

/-- Composition of the extended sheaves is associative on every object of the slice. -/
lemma changeBandComp_assoc (w x y z : F.obj (.mk (op U))) (T : (Over U)ᵒᵖ) :
    ∀
    (s : ((b.changeBandHomFunctor φ U).obj (op w, x)).sheaf.obj.obj T)
      (t : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T)
      (r : ((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.obj T),
      (b.changeBandComp φ w y z).hom.app T ((b.changeBandComp φ w x y).hom.app T (s, t), r) =
        (b.changeBandComp φ w x z).hom.app T (s, (b.changeBandComp φ x y z).hom.app T (t, r)) := by
  intro s t r
  exact b.compSection_assoc φ s t r

/-- The identity section is a left identity for composition of extended sheaves. -/
lemma changeBandId_comp (x y : F.obj (.mk (op U))) (T : (Over U)ᵒᵖ) :
    ∀ s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T,
      (b.changeBandComp φ x x y).hom.app T ((b.changeBandId φ x).hom.app T PUnit.unit, s) = s := by
  intro s
  exact b.idSection_comp φ s

/-- The identity section is a right identity for composition of extended sheaves. -/
lemma changeBandComp_id (x y : F.obj (.mk (op U))) (T : (Over U)ᵒᵖ) :
    ∀ s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T,
      (b.changeBandComp φ x y y).hom.app T (s, (b.changeBandId φ y).hom.app T PUnit.unit) = s := by
  intro s
  exact b.compSection_id φ s

/-- An extended arrow followed by its inverse is the identity section. -/
lemma changeBandComp_inv (x y : F.obj (.mk (op U))) (T : (Over U)ᵒᵖ) :
    ∀ s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T,
      (b.changeBandComp φ x y x).hom.app T (s, (b.changeBandInv φ x y).hom.app T s) =
        (b.changeBandId φ x).hom.app T PUnit.unit := by
  intro s
  exact b.comp_invSection φ s

/-- The inverse of an extended arrow followed by that arrow is the identity section. -/
lemma changeBandInv_comp (x y : F.obj (.mk (op U))) (T : (Over U)ᵒᵖ) :
    ∀ s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T,
      (b.changeBandComp φ y x y).hom.app T ((b.changeBandInv φ x y).hom.app T s, s) =
        (b.changeBandId φ y).hom.app T PUnit.unit := by
  intro s
  exact b.invSection_comp φ s

/-- Composition adds the two coefficient translations. In particular its action has the
positive sign on both factors. -/
lemma changeBandComp_smul (x y z : F.obj (.mk (op U))) (T : (Over U)ᵒᵖ)
    (a c : ((abelianSheafToGrpSheaf (J.over U)).obj
      ((J.overPullback AddCommGrpCat U).obj B)).obj.obj T) :
    ∀
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T)
      (t : ((b.changeBandHomFunctor φ U).obj (op y, z)).sheaf.obj.obj T),
      (b.changeBandComp φ x y z).hom.app T (a • s, c • t) =
        (a * c) • (b.changeBandComp φ x y z).hom.app T (s, t) := by
  intro s t
  exact b.compSection_smul φ s t a c

/-- Inversion negates the coefficient translation on the extended isomorphism sheaves. -/
lemma changeBandInv_smul (x y : F.obj (.mk (op U))) (T : (Over U)ᵒᵖ)
    (a : ((abelianSheafToGrpSheaf (J.over U)).obj
      ((J.overPullback AddCommGrpCat U).obj B)).obj.obj T) :
    ∀ s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T,
      (b.changeBandInv φ x y).hom.app T (a • s) =
        a⁻¹ • (b.changeBandInv φ x y).hom.app T s := by
  intro s
  apply b.inverse_unique φ (a • s)
  · exact b.comp_invSection φ _
  · rw [compSection_smul, inv_mul_cancel, one_smul]
    exact b.changeBandInv_comp φ x y T s

/-- Transport of an extended Hom sheaf along arrows `u : x' ⟶ x` and `w : y ⟶ y'` of the original
fibre: the action of `changeBandHomFunctor` on the pair `(u, w)`, locally
`[p, c] ↦ [u ≫ p ≫ w, c]`. -/
abbrev changeBandHomMap {x x' y y' : F.obj (.mk (op U))} (u : x' ⟶ x) (w : y ⟶ y') :
    ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf ⟶
      ((b.changeBandHomFunctor φ U).obj (op x', y')).sheaf :=
  ((b.changeBandHomFunctor φ U).map (X := (op x, y)) (Y := (op x', y')) (u.op, w)).hom

private lemma transport_naturality {x x' y y' : F.obj (.mk (op U))} (u : x' ⟶ x) (w : y ⟶ y')
    {T T' : (Over U)ᵒᵖ} (f : T ⟶ T')
    (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T) :
    (b.changeBandComp φ x' x y').hom.app T'
        ((b.toChangeBandHom φ x' x).hom.app T' ((F.map T'.unop.hom.op.toLoc).toFunctor.map u),
          (b.changeBandComp φ x y y').hom.app T'
            (((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.map f s,
              (b.toChangeBandHom φ y y').hom.app T'
                ((F.map T'.unop.hom.op.toLoc).toFunctor.map w))) =
      ((b.changeBandHomFunctor φ U).obj (op x', y')).sheaf.obj.map f
        ((b.changeBandComp φ x' x y').hom.app T
          ((b.toChangeBandHom φ x' x).hom.app T ((F.map T.unop.hom.op.toLoc).toFunctor.map u),
            (b.changeBandComp φ x y y').hom.app T
              (s, (b.toChangeBandHom φ y y').hom.app T
                ((F.map T.unop.hom.op.toLoc).toFunctor.map w)))) := by
  have h {z z' : F.obj (.mk (op U))} (m : z ⟶ z') :
      (b.toChangeBandHom φ z z').hom.app T' ((F.map T'.unop.hom.op.toLoc).toFunctor.map m) =
        ((b.changeBandHomFunctor φ U).obj (op z, z')).sheaf.obj.map f
          ((b.toChangeBandHom φ z z').hom.app T ((F.map T.unop.hom.op.toLoc).toFunctor.map m)) := by
    refine Eq.trans (congrArg _ ?_) (NatTrans.naturality_apply (b.toChangeBandHom φ z z').hom f _)
    exact (pullHom_map m _ _ _ (Over.w f.unop)).symm
  rw [h u, h w]
  -- Sections of `changeBandComp` are composed by `compSection`.
  exact (congrArg (b.compSection φ _) (b.compSection_map φ f _ _).symm).trans
    (b.compSection_map φ f _ _).symm

/-- Transport in the endpoints is composition, in the extended Hom sheaves, with the images of
the transporting arrows. -/
lemma changeBandHomMap_hom_app {x x' y y' : F.obj (.mk (op U))} (u : x' ⟶ x) (w : y ⟶ y')
    (T : (Over U)ᵒᵖ) (s : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf.obj.obj T) :
    (b.changeBandHomMap φ u w).hom.app T s =
      (b.changeBandComp φ x' x y').hom.app T
        ((b.toChangeBandHom φ x' x).hom.app T ((F.map T.unop.hom.op.toLoc).toFunctor.map u),
          (b.changeBandComp φ x y y').hom.app T
            (s, (b.toChangeBandHom φ y y').hom.app T
              ((F.map T.unop.hom.op.toLoc).toFunctor.map w))) := by
  let g : ((b.changeBandHomFunctor φ U).obj (op x, y)).sheaf ⟶
      ((b.changeBandHomFunctor φ U).obj (op x', y')).sheaf :=
    ObjectProperty.homMk
      { app T := TypeCat.ofHom fun s ↦ (b.changeBandComp φ x' x y').hom.app T
          ((b.toChangeBandHom φ x' x).hom.app T ((F.map T.unop.hom.op.toLoc).toFunctor.map u),
            (b.changeBandComp φ x y y').hom.app T
              (s, (b.toChangeBandHom φ y y').hom.app T
                ((F.map T.unop.hom.op.toLoc).toFunctor.map w)))
        naturality T T' f := by
          ext s
          exact b.transport_naturality φ u w f s }
  suffices h : b.changeBandHomMap φ u w = g from
    congrArg (fun k ↦ k.hom.app T s) h
  apply b.changeBandHom_hom_ext φ
  intro T p c
  refine (b.changeBandHomFunctor_map_mk φ (p := (op x, y)) (q := (op x', y')) (u.op, w)
    T p c).trans ?_
  -- Evaluate `g` at the representative.
  change _ = (b.changeBandComp φ x' x y').hom.app T
    (_, (b.changeBandComp φ x y y').hom.app T (_, _))
  rw [← b.changeBandHomMk_zero, ← b.changeBandHomMk_zero, b.changeBandComp_mk, b.changeBandComp_mk,
    add_zero, zero_add]
  -- Both representatives are `F(T) u ≫ p ≫ F(T) w`, by definition of `presheafHom`.
  rfl

/-- The objects of the changed-band fibre over `U`. Morphisms are the sections over the
terminal slice object of the extended isomorphism torsors. -/
@[ext]
structure ChangeBandFiber (b : F.AbelianBanding J A) (φ : A ⟶ B) (U : C) where
  /-- The original fibre object. -/
  obj : F.obj (.mk (op U))

/-- The groupoid whose arrows are the extended isomorphism sheaves evaluated at the terminal
slice object. Its morphism types compute to these sections. -/
instance changeBandFiberGroupoid : Groupoid.{v'} (b.ChangeBandFiber φ U) where
  Hom x y :=
    ((b.changeBandHomFunctor φ U).obj (op x.obj, y.obj)).sheaf.obj.obj (op (Over.mk (𝟙 U)))
  id x := (b.changeBandId φ x.obj).hom.app _ PUnit.unit
  comp {x y z} s t := (b.changeBandComp φ x.obj y.obj z.obj).hom.app _ (s, t)
  inv {x y} s := (b.changeBandInv φ x.obj y.obj).hom.app _ s
  id_comp {x y} := b.changeBandId_comp φ x.obj y.obj _
  comp_id {x y} := b.changeBandComp_id φ x.obj y.obj _
  assoc {w x y z} := b.changeBandComp_assoc φ w.obj x.obj y.obj z.obj _
  inv_comp {x y} := b.changeBandInv_comp φ x.obj y.obj _
  comp_inv {x y} := b.changeBandComp_inv φ x.obj y.obj _

namespace ChangeBandFiber

/-- Arrows of the changed-band fibre as terminal sections of the extended Hom torsor.
The groupoid defines its Hom types to be these sections, so this is the identity equivalence. -/
def homEquiv (x y : b.ChangeBandFiber φ U) :
    (x ⟶ y) ≃
      ((b.changeBandHomFunctor φ U).obj (op x.obj, y.obj)).sheaf.obj.obj (op (Over.mk (𝟙 U))) :=
  Equiv.refl _

/-- The fibre identity corresponds to the extended identity section. -/
@[simp]
lemma homEquiv_id (x : b.ChangeBandFiber φ U) :
    homEquiv b φ x x (𝟙 x) =
      (b.changeBandId φ x.obj).hom.app (op (Over.mk (𝟙 U))) PUnit.unit := (rfl)

/-- Fibre composition corresponds to composition of extended torsor sections. -/
@[simp]
lemma homEquiv_comp {x y z : b.ChangeBandFiber φ U} (s : x ⟶ y) (t : y ⟶ z) :
    homEquiv b φ x z (s ≫ t) = (b.changeBandComp φ x.obj y.obj z.obj).hom.app
      (op (Over.mk (𝟙 U))) (homEquiv b φ x y s, homEquiv b φ y z t) := (rfl)

/-- Fibre inversion corresponds to inversion of extended torsor sections. -/
@[simp]
lemma homEquiv_inv {x y : b.ChangeBandFiber φ U} (s : x ⟶ y) :
    homEquiv b φ y x (inv s) = (b.changeBandInv φ x.obj y.obj).hom.app
      (op (Over.mk (𝟙 U))) (homEquiv b φ x y s) :=
  congrArg (homEquiv b φ y x) (Groupoid.inv_eq_inv s).symm

end ChangeBandFiber

/-- The comparison from original arrows to arrows with the extended band. -/
-- Exposed so that the fibre object over `x` is `⟨x⟩` by definition, as needed to compare the
-- pullbacks of its arrows with the images of pulled-back arrows.
@[expose] def toChangeBandFiber : F.obj (.mk (op U)) ⥤ b.ChangeBandFiber φ U where
  obj x := ⟨x⟩
  map {x y} p :=
    (b.toChangeBandHom φ x y).hom.app _ (F.presheafHomObjHomEquiv p)
  map_id x := by
    exact (congrArg _ (F.presheafHomObjHomEquiv_id x)).trans
      (b.changeBandId_app φ x _).symm
  map_comp {x y z} p q := by
    exact (congrArg _ (F.presheafHomObjHomEquiv_comp p q)).trans
      (b.changeBandComp_toMap_toMap φ _ _ _).symm

/-- The positive action of `B(U)` on the arrows of the changed-band fibre. -/
instance changeBandFiberMulAction (x y : b.ChangeBandFiber φ U) :
    MulAction (Multiplicative (B.obj.obj (op U))) (x ⟶ y) :=
  let T := op (Over.mk (𝟙 U))
  let e := abelianSheafToGrpSheafObjEquiv ((J.overPullback AddCommGrpCat U).obj B) T
  letI : MulAction _ (x ⟶ y) := ((b.changeBandHomFunctor φ U).obj (op x.obj, y.obj)).mulAction T
  MulAction.compHom _ e.toMonoidHom

/-- The arrow equivalence intertwines the positive coefficient action and the torsor action. -/
@[simp]
lemma ChangeBandFiber.homEquiv_smul {x y : b.ChangeBandFiber φ U}
    (a : Multiplicative (B.obj.obj (op U))) (s : x ⟶ y) :
    ChangeBandFiber.homEquiv b φ x y (a • s) =
      (abelianSheafToGrpSheafObjEquiv ((J.overPullback AddCommGrpCat U).obj B)
        (op (Over.mk (𝟙 U))) a) • ChangeBandFiber.homEquiv b φ x y s := (rfl)

/-- The two positive translations add under composition in the changed-band fibre. -/
lemma changeBandFiber_smul_comp_smul {x y z : b.ChangeBandFiber φ U}
    (s : x ⟶ y) (t : y ⟶ z) (a c : Multiplicative (B.obj.obj (op U))) :
    (a • s) ≫ (c • t) = (a * c) • (s ≫ t) := by
  apply (ChangeBandFiber.homEquiv b φ x z).injective
  rw [ChangeBandFiber.homEquiv_comp, ChangeBandFiber.homEquiv_smul,
    ChangeBandFiber.homEquiv_smul, b.changeBandComp_smul φ,
    ChangeBandFiber.homEquiv_smul, ChangeBandFiber.homEquiv_comp]
  exact congrArg (fun d ↦ d • (b.changeBandComp φ x.obj y.obj z.obj).hom.app _
    (ChangeBandFiber.homEquiv b φ x y s, ChangeBandFiber.homEquiv b φ y z t))
    (map_mul (abelianSheafToGrpSheafObjEquiv ((J.overPullback AddCommGrpCat U).obj B)
      (op (Over.mk (𝟙 U)))) a c).symm

/-- Translating the first factor of a composite translates the composite. -/
@[simp, reassoc]
lemma changeBandFiber_smul_comp {x y z : b.ChangeBandFiber φ U}
    (a : Multiplicative (B.obj.obj (op U))) (s : x ⟶ y) (t : y ⟶ z) :
    (a • s) ≫ t = a • (s ≫ t) := by
  simpa using b.changeBandFiber_smul_comp_smul φ s t a 1

/-- Translating the second factor of a composite translates the composite. -/
@[simp, reassoc]
lemma changeBandFiber_comp_smul {x y z : b.ChangeBandFiber φ U}
    (a : Multiplicative (B.obj.obj (op U))) (s : x ⟶ y) (t : y ⟶ z) :
    s ≫ (a • t) = a • (s ≫ t) := by
  simpa using b.changeBandFiber_smul_comp_smul φ s t 1 a

/-- Distinct coefficients translate an arrow of the changed-band fibre to distinct arrows. -/
lemma changeBandFiber_smul_left_injective {x y : b.ChangeBandFiber φ U} (s : x ⟶ y) :
    Function.Injective fun a : Multiplicative (B.obj.obj (op U)) ↦ a • s := fun a c h ↦ by
  have h' := congrArg (ChangeBandFiber.homEquiv b φ x y) h
  simp only [ChangeBandFiber.homEquiv_smul] at h'
  exact (abelianSheafToGrpSheafObjEquiv ((J.overPullback AddCommGrpCat U).obj B) _).injective
    (((b.changeBandHomFunctor φ U).obj (op x.obj, y.obj)).smul_left_injective _ h')

/-- Any two parallel arrows of the changed-band fibre differ by a coefficient. -/
instance isPretransitive_changeBandFiber (x y : b.ChangeBandFiber φ U) :
    MulAction.IsPretransitive (Multiplicative (B.obj.obj (op U))) (x ⟶ y) where
  exists_smul_eq s t := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj
        ((J.overPullback AddCommGrpCat U).obj B)).obj.obj (op (Over.mk (𝟙 U))))
      (ChangeBandFiber.homEquiv b φ x y s) (ChangeBandFiber.homEquiv b φ x y t)
    obtain ⟨a, rfl⟩ : ∃ a : Multiplicative (B.obj.obj (op U)), abelianSheafToGrpSheafObjEquiv
        ((J.overPullback AddCommGrpCat U).obj B) (op (Over.mk (𝟙 U))) a = g :=
      (abelianSheafToGrpSheafObjEquiv ((J.overPullback AddCommGrpCat U).obj B) _).surjective g
    exact ⟨a, (ChangeBandFiber.homEquiv b φ x y).injective
      ((ChangeBandFiber.homEquiv_smul b φ a s).trans hg)⟩

/-- The automorphisms of an object of the changed-band fibre over `U` are the coefficients `B(U)`,
acting by translation of the identity. -/
def changeBandFiberAutEquiv (x : b.ChangeBandFiber φ U) :
    Multiplicative (B.obj.obj (op U)) ≃* Aut x :=
  MulEquiv.ofBijective
    ({ toFun := fun a ↦ .of
        { hom := a • 𝟙 x
          inv := a⁻¹ • 𝟙 x
          hom_inv_id := by simp
          inv_hom_id := by simp }
       map_one' := by
         ext
         simp
       map_mul' := fun a c ↦ by
         ext
         simp [mul_smul] } : Multiplicative (B.obj.obj (op U)) →* Aut x)
    ⟨fun _ _ h ↦ b.changeBandFiber_smul_left_injective φ (𝟙 x) congr($(h).asIso.hom), fun e ↦ by
      obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (Multiplicative (B.obj.obj (op U))) (𝟙 x)
        e.asIso.hom
      exact ⟨a, Aut.ext (Iso.ext ha)⟩⟩

/-- The automorphism of a coefficient is the translate of the identity. -/
@[simp]
lemma changeBandFiberAutEquiv_apply_asIso_hom (x : b.ChangeBandFiber φ U)
    (a : Multiplicative (B.obj.obj (op U))) :
    (b.changeBandFiberAutEquiv φ x a).asIso.hom = a • 𝟙 x := (rfl)

/-- Conjugation by an isomorphism preserves the automorphism of a coefficient. -/
lemma autMulEquivOfIso_changeBandFiberAutEquiv {x y : b.ChangeBandFiber φ U} (e : x ≅ y)
    (a : Multiplicative (B.obj.obj (op U))) :
    Aut.autMulEquivOfIso e (b.changeBandFiberAutEquiv φ x a) = b.changeBandFiberAutEquiv φ y a := by
  ext
  simp

/-- Composition of representatives at the terminal slice object multiplies their coefficients. -/
lemma changeBandFiber_smul_toMap_comp_smul_toMap {x y z : b.ChangeBandFiber φ U}
    (p : (F.presheafHom x.obj y.obj).obj (op (Over.mk (𝟙 U))))
    (q : (F.presheafHom y.obj z.obj).obj (op (Over.mk (𝟙 U))))
    (a c : Multiplicative (B.obj.obj (op U))) :
    let T := op (Over.mk (𝟙 U))
    let s := (ChangeBandFiber.homEquiv b φ x y).symm ((b.toChangeBandHom φ x.obj y.obj).hom.app T p)
    let t := (ChangeBandFiber.homEquiv b φ y z).symm ((b.toChangeBandHom φ y.obj z.obj).hom.app T q)
    let r := (ChangeBandFiber.homEquiv b φ x z).symm
      ((b.toChangeBandHom φ x.obj z.obj).hom.app T (p ≫ q))
    (a • s) ≫ (c • t) = (a * c) • r := by
  intro T s t r
  rw [b.changeBandFiber_smul_comp_smul]
  congr 1
  apply (ChangeBandFiber.homEquiv b φ x z).injective
  rw [ChangeBandFiber.homEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact b.changeBandComp_toMap_toMap φ T p q

/-- Inversion negates translations in the changed-band fibre. -/
lemma ChangeBandFiber.inv_smul {x y : b.ChangeBandFiber φ U}
    (a : Multiplicative (B.obj.obj (op U))) (s : x ⟶ y) :
    inv (a • s) = a⁻¹ • inv s := by
  apply (homEquiv b φ y x).injective
  rw [homEquiv_inv, homEquiv_smul, b.changeBandInv_smul φ, homEquiv_smul, homEquiv_inv]
  exact congrArg (fun d ↦ d • (b.changeBandInv φ x.obj y.obj).hom.app _
    (homEquiv b φ x y s))
    (map_inv (abelianSheafToGrpSheafObjEquiv ((J.overPullback AddCommGrpCat U).obj B)
      (op (Over.mk (𝟙 U)))) a).symm

/-- The comparison functor keeps the original fibre object. -/
@[simp]
lemma toChangeBandFiber_obj (x : F.obj (.mk (op U))) :
    (b.toChangeBandFiber φ).obj x = ⟨x⟩ := (rfl)

/-- The comparison on arrows is the torsor extension map at the terminal slice object. -/
@[simp]
lemma ChangeBandFiber.homEquiv_toChangeBandFiber_map {x y : F.obj (.mk (op U))} (p : x ⟶ y) :
    homEquiv b φ ((b.toChangeBandFiber φ).obj x) ((b.toChangeBandFiber φ).obj y)
      ((b.toChangeBandFiber φ).map p) =
        (b.toChangeBandHom φ x y).hom.app (op (Over.mk (𝟙 U))) (F.presheafHomObjHomEquiv p) :=
  (rfl)

/-- The comparison functors to the changed-band fibres are essentially surjective: the two fibres
have the same objects. -/
instance essSurj_toChangeBandFiber : (b.toChangeBandFiber φ (U := U)).EssSurj where
  mem_essImage x := ⟨x.obj, ⟨Iso.refl _⟩⟩

/-- Along an isomorphism of coefficient sheaves the comparison with the changed-band fibre is
fully faithful. -/
def fullyFaithfulToChangeBandFiber [IsIso φ] :
    (b.toChangeBandFiber φ (U := U)).FullyFaithful :=
  let e (x y : F.obj (.mk (op U))) :
      (x ⟶ y) ≃ ((b.toChangeBandFiber φ).obj x ⟶ (b.toChangeBandFiber φ).obj y) :=
    F.presheafHomObjHomEquiv.trans ((((sheafToPresheaf (J.over U) (Type v')).mapIso
      (asIso (b.toChangeBandHom φ x y))).app (op (Over.mk (𝟙 U)))).toEquiv.trans
        (ChangeBandFiber.homEquiv b φ _ _).symm)
  -- `e x y` is the action of the functor on arrows, by `homEquiv_toChangeBandFiber_map`.
  have he {x y : F.obj (.mk (op U))} (p : x ⟶ y) : e x y p = (b.toChangeBandFiber φ).map p :=
    (Equiv.symm_apply_eq _).2 (ChangeBandFiber.homEquiv_toChangeBandFiber_map b φ p).symm
  { preimage := fun {x y} ↦ (e x y).symm
    map_preimage := fun {x y} s ↦ (he _).symm.trans ((e x y).apply_symm_apply s)
    preimage_map := fun {x y} p ↦ (congrArg (e x y).symm (he p).symm).trans
      ((e x y).symm_apply_apply p) }

/-- An arrow between images of original objects, conjugated by images of original arrows,
corresponds to the transported section. -/
lemma ChangeBandFiber.homEquiv_toChangeBandFiber_map_comp_comp
    {x x' y y' : F.obj (.mk (op U))} (u : x' ⟶ x)
    (s : (b.toChangeBandFiber φ).obj x ⟶ (b.toChangeBandFiber φ).obj y) (w : y ⟶ y') :
    homEquiv b φ _ _ ((b.toChangeBandFiber φ).map u ≫ s ≫ (b.toChangeBandFiber φ).map w) =
      (b.changeBandHomMap φ u w).hom.app (op (Over.mk (𝟙 U))) (homEquiv b φ _ _ s) := by
  rw [homEquiv_comp, homEquiv_comp, b.changeBandHomMap_hom_app]
  have h {z z' : F.obj (.mk (op U))} (m : z ⟶ z') :
      homEquiv b φ _ _ ((b.toChangeBandFiber φ).map m) =
        (b.toChangeBandHom φ z z').hom.app (op (Over.mk (𝟙 U)))
          ((F.map (𝟙 U).op.toLoc).toFunctor.map m) :=
    (homEquiv_toChangeBandFiber_map b φ m).trans
      (congrArg ((b.toChangeBandHom φ z z').hom.app _) (presheafHomObjHomEquiv_eq_map F m))
  rw [h u, h w]
  -- The two sides write the structure map of the terminal slice object as `𝟙 U` and as
  -- `(Over.mk (𝟙 U)).hom`.
  rfl

/-- The comparison intertwines the original band action with translation by its image under
the homomorphism of coefficient sheaves. -/
@[simp]
lemma toChangeBandFiber_map_homAct {x y : F.obj (.mk (op U))} (p : x ⟶ y)
    (a : Multiplicative (A.obj.obj (op U))) :
    (b.toChangeBandFiber φ).map (b.homAct p a) =
      Multiplicative.ofAdd (φ.hom.app (op U) a.toAdd) • (b.toChangeBandFiber φ).map p := by
  unfold toChangeBandFiber
  dsimp only
  apply (ChangeBandFiber.homEquiv b φ _ _).injective
  rw [ChangeBandFiber.homEquiv_smul]
  dsimp only [ChangeBandFiber.homEquiv, Equiv.refl]
  have h : F.presheafHomObjHomEquiv (b.homAct p a) =
      b.homAct (F.presheafHomObjHomEquiv p) a := by
    rw [presheafHomObjHomEquiv_eq_map, presheafHomObjHomEquiv_eq_map]
    simp only [homAct_def, Functor.map_comp]
    rw [b.map_mulEquiv_hom (𝟙 U)]
    simp only [op_id, Functor.map_id, AddCommGrpCat.id_apply, ofAdd_toAdd]
    rfl
  rw [h]
  exact (b.toChangeBandHom_homAct φ (F.presheafHomObjHomEquiv p) a.toAdd).trans
    (b.changeBandHomMk_def φ (F.presheafHomObjHomEquiv p) _)

end CategoryTheory.Pseudofunctor.AbelianBanding
