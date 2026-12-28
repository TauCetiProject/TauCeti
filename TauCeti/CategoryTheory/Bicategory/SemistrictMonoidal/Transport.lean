/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Functor
public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Transport of Gray monoids along inverse strict 2-functors

A semistrict monoidal structure can be transported across strict 2-functors which are inverse
on the nose.  The tensor operations are obtained by applying the inverse functor to the operations
in the target.  Exact inverse equations, rather than a general biequivalence, provide all endpoint
equalities needed by the heterogeneous Gray-monoid laws.

## References

* J. Baez, M. Neuchl, *Higher dimensional algebra I: braided monoidal 2-categories*,
  Adv. Math. 121 (1996), §2.1.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*,
  Exercise 2.8.8.
-/

public section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace TauCeti.SemistrictMonoidal

open CategoryTheory Bicategory

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [SemistrictMonoidal B]

section Inverses

variable (F : StrictPseudofunctor A B) (G : StrictPseudofunctor B A)

omit [SemistrictMonoidal B] in
/-- Applying inverse strict 2-functors to an object returns that object. -/
theorem obj_inverse (h : G.comp F = StrictPseudofunctor.id B) (b : B) :
    F.obj (G.obj b) = b :=
  congrArg (fun H : StrictPseudofunctor B B ↦ H.obj b) h

omit [SemistrictMonoidal B] in
/-- Applying inverse strict 2-functors to a 1-morphism returns that 1-morphism. -/
theorem map_inverse (h : G.comp F = StrictPseudofunctor.id B) {a b : B} (f : a ⟶ b) :
    F.map (G.map f) ≍ f :=
  congr_arg_heq (fun H : StrictPseudofunctor B B ↦ H.map f) h

omit [SemistrictMonoidal B] in
/-- Applying inverse strict 2-functors to a 2-morphism returns that 2-morphism. -/
theorem map₂_inverse (h : G.comp F = StrictPseudofunctor.id B) {a b : B} {f g : a ⟶ b}
    (α : f ⟶ g) : F.map₂ (G.map₂ α) ≍ α :=
  congr_arg_heq (fun H : StrictPseudofunctor B B ↦ H.map₂ α) h

omit [SemistrictMonoidal B] in
/-- Applying inverse strict 2-functors to a composite returns that composite. -/
theorem map_comp_inverse (h : G.comp F = StrictPseudofunctor.id B)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    F.map (G.map f ≫ G.map g) ≍ f ≫ g := by
  rw [F.map_comp]
  exact Bicategory.comp_heq (obj_inverse F G h a) (obj_inverse F G h b)
    (obj_inverse F G h c) (map_inverse F G h f) (map_inverse F G h g)

end Inverses

/-- Left tensoring transported to the source of inverse strict 2-functors. -/
@[expose]
def transportedTensorLeft (F : StrictPseudofunctor A B) (G : StrictPseudofunctor B A) (a : A) :
    StrictPseudofunctor A A :=
  (F.comp (tensorLeft (F.obj a))).comp G

/-- Right tensoring transported to the source of inverse strict 2-functors. -/
@[expose]
def transportedTensorRight (F : StrictPseudofunctor A B) (G : StrictPseudofunctor B A) (b : A) :
    StrictPseudofunctor A A :=
  (F.comp (tensorRight (F.obj b))).comp G

private theorem transportedUnit_left_obj (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B) (a : A) :
    F.obj (G.obj tensorUnit) ⊠ F.obj a = F.obj a := by
  rw [obj_inverse F G hGF, tensorUnit_tensorObj]

private theorem transportedUnit_right_obj (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B) (a : A) :
    F.obj a ⊠ F.obj (G.obj tensorUnit) = F.obj a := by
  rw [obj_inverse F G hGF, tensorObj_tensorUnit]

private theorem transportedUnit_left_map (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    {a b : A} (f : a ⟶ b) :
    tensorLeftMap (F.obj (G.obj tensorUnit)) (F.map f) ≍ F.map f := by
  exact (congr_arg_heq (fun b : B ↦ (tensorLeft b).map (F.map f))
    (obj_inverse F G hGF tensorUnit)).trans (tensorLeftMap_tensorUnit (F.map f))

private theorem transportedUnit_left_map₂ (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    {a b : A} {f g : a ⟶ b} (α : f ⟶ g) :
    tensorLeftMap₂ (F.obj (G.obj tensorUnit)) (F.map₂ α) ≍ F.map₂ α := by
  exact (congr_arg_heq (fun b : B ↦ (tensorLeft b).map₂ (F.map₂ α))
    (obj_inverse F G hGF tensorUnit)).trans (tensorLeftMap₂_tensorUnit (F.map₂ α))

private theorem transportedUnit_right_map (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    {a b : A} (f : a ⟶ b) :
    tensorRightMap (F.map f) (F.obj (G.obj tensorUnit)) ≍ F.map f := by
  exact (congr_arg_heq (fun b : B ↦ (tensorRight b).map (F.map f))
    (obj_inverse F G hGF tensorUnit)).trans (tensorRightMap_tensorUnit (F.map f))

private theorem transportedUnit_right_map₂ (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    {a b : A} {f g : a ⟶ b} (α : f ⟶ g) :
    tensorRightMap₂ (F.map₂ α) (F.obj (G.obj tensorUnit)) ≍ F.map₂ α := by
  exact (congr_arg_heq (fun b : B ↦ (tensorRight b).map₂ (F.map₂ α))
    (obj_inverse F G hGF tensorUnit)).trans (tensorRightMap₂_tensorUnit (F.map₂ α))

/-- Transported left tensoring respects the transported object tensor. -/
theorem transportedTensorLeft_tensorObj (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B) (a b : A) :
    transportedTensorLeft F G ((transportedTensorLeft F G a).obj b) =
      (transportedTensorLeft F G b).comp (transportedTensorLeft F G a) := by
  have hobj : F.obj ((transportedTensorLeft F G a).obj b) = F.obj a ⊠ F.obj b := by
    exact obj_inverse F G hGF _
  unfold transportedTensorLeft
  change (F.comp (tensorLeft (F.obj ((transportedTensorLeft F G a).obj b)))).comp G = _
  rw [hobj, tensorLeft_tensorObj]
  simp only [StrictPseudofunctor.comp_assoc]
  rw [← StrictPseudofunctor.comp_assoc G F, hGF, StrictPseudofunctor.id_comp]

/-- Transported right tensoring respects the transported object tensor. -/
theorem transportedTensorRight_tensorObj (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B) (a b : A) :
    transportedTensorRight F G ((transportedTensorLeft F G a).obj b) =
      (transportedTensorRight F G a).comp (transportedTensorRight F G b) := by
  have hobj : F.obj ((transportedTensorLeft F G a).obj b) = F.obj a ⊠ F.obj b := by
    exact obj_inverse F G hGF _
  unfold transportedTensorLeft transportedTensorRight
  change (F.comp (tensorRight (F.obj ((transportedTensorLeft F G a).obj b)))).comp G = _
  rw [hobj, tensorRight_tensorObj]
  simp only [StrictPseudofunctor.comp_assoc]
  rw [← StrictPseudofunctor.comp_assoc G F, hGF, StrictPseudofunctor.id_comp]

/-- Transported left and right tensoring commute. -/
theorem transportedTensorRight_comp_tensorLeft (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B) (a b : A) :
    (transportedTensorRight F G b).comp (transportedTensorLeft F G a) =
      (transportedTensorLeft F G a).comp (transportedTensorRight F G b) := by
  unfold transportedTensorLeft transportedTensorRight
  simp only [StrictPseudofunctor.comp_assoc]
  rw [← StrictPseudofunctor.comp_assoc G F, hGF, StrictPseudofunctor.id_comp]
  rw [← StrictPseudofunctor.comp_assoc G F, hGF, StrictPseudofunctor.id_comp]
  simpa only [StrictPseudofunctor.comp_assoc] using
    congrArg (fun H : StrictPseudofunctor B B ↦ F.comp (H.comp G))
      (tensorRight_comp_tensorLeft (F.obj a) (F.obj b))

/-- The hom of the transported tensorator is heterogeneously equal to the mapped target
tensorator; the two compositors only align its boundaries. -/
theorem transportedTensorator_hom_heq (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') :
    (((G.mapComp (tensorLeftMap (F.obj s) (F.map g))
          (tensorRightMap (F.map f) (F.obj t'))).symm ≪≫
        G.map₂Iso (tensorator (F.map f) (F.map g)) ≪≫
      G.mapComp (tensorRightMap (F.map f) (F.obj s'))
        (tensorLeftMap (F.obj t) (F.map g))).hom) ≍
      G.map₂ (tensorator (F.map f) (F.map g)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, G.mapComp_eq_eqToIso,
    eqToIso.hom, eqToIso.inv, PrelaxFunctor.map₂Iso_hom,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact HEq.rfl

/-- Mapping a transported tensorator back along the forward inverse recovers the original
tensorator. -/
theorem transportedTensorator_roundtrip (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') :
    F.map₂ (((G.mapComp (tensorLeftMap (F.obj s) (F.map g))
          (tensorRightMap (F.map f) (F.obj t'))).symm ≪≫
        G.map₂Iso (tensorator (F.map f) (F.map g)) ≪≫
      G.mapComp (tensorRightMap (F.map f) (F.obj s'))
        (tensorLeftMap (F.obj t) (F.map g))).hom) ≍
      (tensorator (F.map f) (F.map g)).hom := by
  have hmap := F.map₂_congr_heq rfl rfl
    (heq_of_eq (G.map_comp (tensorLeftMap (F.obj s) (F.map g))
      (tensorRightMap (F.map f) (F.obj t'))).symm)
    (heq_of_eq (G.map_comp (tensorRightMap (F.map f) (F.obj s'))
      (tensorLeftMap (F.obj t) (F.map g))).symm)
    (transportedTensorator_hom_heq F G f g)
  exact hmap.trans (map₂_inverse F G hGF (tensorator (F.map f) (F.map g)).hom)

/-- Heterogeneous congruence for tensorator homs. -/
theorem tensorator_hom_congr_heq
    {s t s' t' S T S' T' : B}
    (hs : s = S) (ht : t = T) (hs' : s' = S') (ht' : t' = T')
    {f : s ⟶ t} {f' : S ⟶ T} {g : s' ⟶ t'} {g' : S' ⟶ T'}
    (hf : f ≍ f') (hg : g ≍ g') :
    (tensorator f g).hom ≍ (tensorator f' g').hom := by
  subst hs
  subst ht
  subst hs'
  subst ht'
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

/-- Heterogeneous congruence for left tensoring. -/
theorem tensorLeftMap_congr_heq
    {a A s t S T : B} (ha : a = A) (hs : s = S) (ht : t = T)
    {f : s ⟶ t} {f' : S ⟶ T} (hf : f ≍ f') :
    tensorLeftMap a f ≍ tensorLeftMap A f' := by
  subst ha
  subst hs
  subst ht
  obtain rfl := eq_of_heq hf
  rfl

/-- Heterogeneous congruence for right tensoring. -/
theorem tensorRightMap_congr_heq
    {s t S T b B' : B} (hs : s = S) (ht : t = T) (hb : b = B')
    {f : s ⟶ t} {f' : S ⟶ T} (hf : f ≍ f') :
    tensorRightMap f b ≍ tensorRightMap f' B' := by
  subst hs
  subst ht
  subst hb
  obtain rfl := eq_of_heq hf
  rfl

/-- Heterogeneous congruence for left tensoring of 2-morphisms. -/
theorem tensorLeftMap₂_congr_heq
    {a A s t S T : B} (ha : a = A) (hs : s = S) (ht : t = T)
    {f g : s ⟶ t} {f' g' : S ⟶ T} (hf : f ≍ f') (hg : g ≍ g')
    {α : f ⟶ g} {α' : f' ⟶ g'} (hα : α ≍ α') :
    tensorLeftMap₂ a α ≍ tensorLeftMap₂ A α' := by
  subst ha
  subst hs
  subst ht
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hα
  rfl

/-- Heterogeneous congruence for right tensoring of 2-morphisms. -/
theorem tensorRightMap₂_congr_heq
    {s t S T b B' : B} (hs : s = S) (ht : t = T) (hb : b = B')
    {f g : s ⟶ t} {f' g' : S ⟶ T} (hf : f ≍ f') (hg : g ≍ g')
    {α : f ⟶ g} {α' : f' ⟶ g'} (hα : α ≍ α') :
    tensorRightMap₂ α b ≍ tensorRightMap₂ α' B' := by
  subst hs
  subst ht
  subst hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hα
  rfl

/-- The tensorator transported along inverse strict 2-functors, before it is bundled into
`transport`. -/
private abbrev transportTensorator (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') :=
  (G.mapComp (tensorLeftMap (F.obj s) (F.map g)) (tensorRightMap (F.map f) (F.obj t'))).symm ≪≫
    G.map₂Iso (tensorator (F.map f) (F.map g)) ≪≫
      G.mapComp (tensorRightMap (F.map f) (F.obj s')) (tensorLeftMap (F.obj t) (F.map g))

private theorem transportedLeftMap_comp (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (s : A) {t t' t'' : A}
    (g : t ⟶ t') (g' : t' ⟶ t'') :
    G.map (tensorLeftMap (F.obj s) (F.map (g ≫ g'))) =
      G.map (tensorLeftMap (F.obj s) (F.map g)) ≫ G.map (tensorLeftMap (F.obj s) (F.map g')) := by
  rw [F.map_comp, tensorLeftMap_comp, G.map_comp]

private theorem transportedRightMap_comp (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) {s s' s'' : A}
    (f : s ⟶ s') (f' : s' ⟶ s'') (t : A) :
    G.map (tensorRightMap (F.map (f ≫ f')) (F.obj t)) =
      G.map (tensorRightMap (F.map f) (F.obj t)) ≫ G.map (tensorRightMap (F.map f') (F.obj t)) := by
  rw [F.map_comp, tensorRightMap_comp, G.map_comp]


private theorem transport_tensorator_hom_naturality_left (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) {s t s' t' : A}
    {f f' : s ⟶ t} (α : f ⟶ f') (g : s' ⟶ t') :
    G.map (tensorLeftMap (F.obj s) (F.map g)) ◁ G.map₂ (tensorRightMap₂ (F.map₂ α) (F.obj t')) ≫
        (transportTensorator F G f' g).hom =
      (transportTensorator F G f g).hom ≫
        G.map₂ (tensorRightMap₂ (F.map₂ α) (F.obj s')) ▷
          G.map (tensorLeftMap (F.obj t) (F.map g)) := by
  unfold transportTensorator
  have h := congrArg G.map₂ (tensorator_hom_naturality_left (F.map₂ α) (F.map g))
  simp only [PrelaxFunctor.map₂_comp, G.map₂_whisker_left, G.map₂_whisker_right] at h
  let A := G.mapComp (tensorLeftMap (F.obj s) (F.map g))
    (tensorRightMap (F.map f) (F.obj t'))
  let D' := G.mapComp (tensorRightMap (F.map f') (F.obj s'))
    (tensorLeftMap (F.obj t) (F.map g))
  have k := congrArg (fun q ↦ A.inv ≫ q ≫ D'.hom) h
  simpa [A, D', StrictPseudofunctor.comp, StrictlyUnitaryPseudofunctor.comp,
    Pseudofunctor.comp, LaxFunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
    Prefunctor.comp, Iso.trans_hom,
    Iso.symm_hom, Category.assoc] using k

private theorem transport_tensorator_hom_naturality_right (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) {s t s' t' : A}
    (f : s ⟶ t) {g g' : s' ⟶ t'} (α : g ⟶ g') :
    G.map₂ (tensorLeftMap₂ (F.obj s) (F.map₂ α)) ▷ G.map (tensorRightMap (F.map f) (F.obj t')) ≫
        (transportTensorator F G f g').hom =
      (transportTensorator F G f g).hom ≫
        G.map (tensorRightMap (F.map f) (F.obj s')) ◁
          G.map₂ (tensorLeftMap₂ (F.obj t) (F.map₂ α)) := by
  unfold transportTensorator
  have h := congrArg G.map₂ (tensorator_hom_naturality_right (F.map f) (F.map₂ α))
  simp only [PrelaxFunctor.map₂_comp, G.map₂_whisker_left, G.map₂_whisker_right] at h
  let A := G.mapComp (tensorLeftMap (F.obj s) (F.map g))
    (tensorRightMap (F.map f) (F.obj t'))
  let D' := G.mapComp (tensorRightMap (F.map f) (F.obj s'))
    (tensorLeftMap (F.obj t) (F.map g'))
  have k := congrArg (fun q ↦ A.inv ≫ q ≫ D'.hom) h
  simpa [A, D', StrictPseudofunctor.comp, StrictlyUnitaryPseudofunctor.comp,
    Pseudofunctor.comp, LaxFunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
    Prefunctor.comp, Iso.trans_hom,
    Iso.symm_hom, Category.assoc] using k

private theorem transport_comp_left_source (F : StrictPseudofunctor A B) {s t u s' t' : A}
    (f : s ⟶ t) (g : t ⟶ u) (h : s' ⟶ t') :
    tensorLeftMap (F.obj s) (F.map h) ≫ tensorRightMap (F.map (f ≫ g)) (F.obj t') ≍
      (tensorLeftMap (F.obj s) (F.map h) ≫ tensorRightMap (F.map f) (F.obj t')) ≫
        tensorRightMap (F.map g) (F.obj t') := by
  have hs₀ := congr_arg_heq
    (fun z : F.obj s ⟶ F.obj u ↦
      tensorLeftMap (F.obj s) (F.map h) ≫ tensorRightMap z (F.obj t'))
    (F.map_comp f g)
  have hs₁ := congr_arg_heq
    (fun z ↦ tensorLeftMap (F.obj s) (F.map h) ≫ z)
    (tensorRightMap_comp (F.map f) (F.map g) (F.obj t'))
  have hs₂ := heq_of_eq (Strict.assoc (tensorLeftMap (F.obj s) (F.map h))
    (tensorRightMap (F.map f) (F.obj t'))
    (tensorRightMap (F.map g) (F.obj t'))).symm
  exact hs₀.trans (hs₁.trans hs₂)

private theorem transport_comp_left_target (F : StrictPseudofunctor A B) {s t u s' t' : A}
    (f : s ⟶ t) (g : t ⟶ u) (h : s' ⟶ t') :
    tensorRightMap (F.map (f ≫ g)) (F.obj s') ≫ tensorLeftMap (F.obj u) (F.map h) ≍
      tensorRightMap (F.map f) (F.obj s') ≫ tensorRightMap (F.map g) (F.obj s') ≫
        tensorLeftMap (F.obj u) (F.map h) := by
  have ht₀ := congr_arg_heq
    (fun z : F.obj s ⟶ F.obj u ↦
      tensorRightMap z (F.obj s') ≫ tensorLeftMap (F.obj u) (F.map h))
    (F.map_comp f g)
  have ht₁ := congr_arg_heq
    (fun z ↦ z ≫ tensorLeftMap (F.obj u) (F.map h))
    (tensorRightMap_comp (F.map f) (F.map g) (F.obj s'))
  have ht₂ := heq_of_eq (Strict.assoc
    (tensorRightMap (F.map f) (F.obj s'))
    (tensorRightMap (F.map g) (F.obj s'))
    (tensorLeftMap (F.obj u) (F.map h)))
  exact ht₀.trans (ht₁.trans ht₂)

private theorem transport_tensorator_hom_comp_left (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hFG : F.comp G = StrictPseudofunctor.id A)
    {s t u s' t' : A} (f : s ⟶ t) (g : t ⟶ u) (h : s' ⟶ t') :
    (transportTensorator F G (f ≫ g) h).hom =
      G.map (tensorLeftMap (F.obj s) (F.map h)) ◁ eqToHom (transportedRightMap_comp F G f g t') ≫
        (α_ _ _ _).inv ≫
          (transportTensorator F G f h).hom ▷ G.map (tensorRightMap (F.map g) (F.obj t')) ≫
            (α_ _ _ _).hom ≫
              G.map (tensorRightMap (F.map f) (F.obj s')) ◁ (transportTensorator F G g h).hom ≫
                (α_ _ _ _).inv ≫ eqToHom (transportedRightMap_comp F G f g s').symm ▷
                  G.map (tensorLeftMap (F.obj u) (F.map h)) := by
  unfold transportTensorator
  let _ : Bicategory.Strict A := F.strict_of_comp_eq_id G hFG
  rw [Strict.associator_eqToIso, Strict.associator_eqToIso, Strict.associator_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv]
  apply eq_of_heq
  simp only [Iso.trans_hom, Iso.symm_hom, G.mapComp_eq_eqToIso,
    eqToIso.hom, eqToIso.inv, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  have hs := transport_comp_left_source F f g h
  have ht' := transport_comp_left_target F f g h
  have hcell := (congr_arg_heq
    (fun z : F.obj s ⟶ F.obj u ↦ (tensorator z (F.map h)).hom)
    (F.map_comp f g)).trans
    (tensorator_hom_comp_left_heq (F.map f) (F.map g) (F.map h))
  have hm := G.map₂_congr_heq
    (η := (tensorator (F.map (f ≫ g)) (F.map h)).hom)
    (η' := (tensorator (F.map f) (F.map h)).hom ▷
        tensorRightMap (F.map g) (F.obj t') ≫
      (α_ (tensorRightMap (F.map f) (F.obj s'))
        (tensorLeftMap (F.obj t) (F.map h))
        (tensorRightMap (F.map g) (F.obj t'))).hom ≫
      tensorRightMap (F.map f) (F.obj s') ◁
        (tensorator (F.map g) (F.map h)).hom)
    rfl rfl hs ht' hcell
  simp only [PrelaxFunctor.map₂_comp, G.map₂_whisker_left,
    G.map₂_whisker_right, G.map₂_associator_hom] at hm
  refine hm.trans ?_
  simp only [G.mapComp_eq_eqToIso, Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv]
  erw [Bicategory.whiskerLeft_eqToHom]
  simp only [eqToHom_trans_assoc, eqToHom_trans]
  erw [heq_eqToHom_comp_iff]
  simp only [PrelaxFunctor.map₂Iso_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  simp only [eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_comp_heq_iff]
  simp only [← Category.assoc, comp_eqToHom_heq_iff]
  erw [heq_comp_eqToHom_iff]
  refine Bicategory.comp₂_heq (C := A) rfl rfl
    (by
      exact (congr_arg_heq
        (fun q ↦ q ≫ G.map (tensorRightMap (F.map g) (F.obj t')))
        (G.map_comp (tensorLeftMap (F.obj s) (F.map h))
          (tensorRightMap (F.map f) (F.obj t')))))
    HEq.rfl HEq.rfl ?_ HEq.rfl
  erw [comp_eqToHom_heq_iff, heq_comp_eqToHom_iff, heq_eqToHom_comp_iff]

private theorem transport_comp_right_source (F : StrictPseudofunctor A B) {s t s' t' u' : A}
    (f : s ⟶ t) (g : s' ⟶ t') (h : t' ⟶ u') :
    tensorLeftMap (F.obj s) (F.map (g ≫ h)) ≫ tensorRightMap (F.map f) (F.obj u') ≍
      tensorLeftMap (F.obj s) (F.map g) ≫ tensorLeftMap (F.obj s) (F.map h) ≫
        tensorRightMap (F.map f) (F.obj u') := by
  have hs₀ := congr_arg_heq
    (fun z : F.obj s' ⟶ F.obj u' ↦
      tensorLeftMap (F.obj s) z ≫ tensorRightMap (F.map f) (F.obj u'))
    (F.map_comp g h)
  have hs₁ := congr_arg_heq
    (fun z ↦ z ≫ tensorRightMap (F.map f) (F.obj u'))
    (tensorLeftMap_comp (F.obj s) (F.map g) (F.map h))
  have hs₂ := heq_of_eq (Strict.assoc
    (tensorLeftMap (F.obj s) (F.map g))
    (tensorLeftMap (F.obj s) (F.map h))
    (tensorRightMap (F.map f) (F.obj u')))
  exact hs₀.trans (hs₁.trans hs₂)

private theorem transport_comp_right_target (F : StrictPseudofunctor A B) {s t s' t' u' : A}
    (f : s ⟶ t) (g : s' ⟶ t') (h : t' ⟶ u') :
    tensorRightMap (F.map f) (F.obj s') ≫ tensorLeftMap (F.obj t) (F.map (g ≫ h)) ≍
      (tensorRightMap (F.map f) (F.obj s') ≫ tensorLeftMap (F.obj t) (F.map g)) ≫
        tensorLeftMap (F.obj t) (F.map h) := by
  have ht₀ := congr_arg_heq
    (fun z : F.obj s' ⟶ F.obj u' ↦
      tensorRightMap (F.map f) (F.obj s') ≫ tensorLeftMap (F.obj t) z)
    (F.map_comp g h)
  have ht₁ := congr_arg_heq
    (fun z ↦ tensorRightMap (F.map f) (F.obj s') ≫ z)
    (tensorLeftMap_comp (F.obj t) (F.map g) (F.map h))
  have ht₂ := heq_of_eq (Strict.assoc
    (tensorRightMap (F.map f) (F.obj s'))
    (tensorLeftMap (F.obj t) (F.map g))
    (tensorLeftMap (F.obj t) (F.map h))).symm
  exact ht₀.trans (ht₁.trans ht₂)

private theorem transport_tensorator_hom_comp_right (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hFG : F.comp G = StrictPseudofunctor.id A)
    {s t s' t' u' : A} (f : s ⟶ t) (g : s' ⟶ t') (h : t' ⟶ u') :
    (transportTensorator F G f (g ≫ h)).hom =
      eqToHom (transportedLeftMap_comp F G s g h) ▷ G.map (tensorRightMap (F.map f) (F.obj u')) ≫
        (α_ _ _ _).hom ≫
          G.map (tensorLeftMap (F.obj s) (F.map g)) ◁ (transportTensorator F G f h).hom ≫
            (α_ _ _ _).inv ≫
              (transportTensorator F G f g).hom ▷ G.map (tensorLeftMap (F.obj t) (F.map h)) ≫
                (α_ _ _ _).hom ≫ G.map (tensorRightMap (F.map f) (F.obj s')) ◁
                  eqToHom (transportedLeftMap_comp F G t g h).symm := by
  unfold transportTensorator
  let _ : Bicategory.Strict A := F.strict_of_comp_eq_id G hFG
  rw [Strict.associator_eqToIso, Strict.associator_eqToIso, Strict.associator_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv]
  apply eq_of_heq
  simp only [Iso.trans_hom, Iso.symm_hom, G.mapComp_eq_eqToIso,
    eqToIso.hom, eqToIso.inv, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  have hs := transport_comp_right_source F f g h
  have ht' := transport_comp_right_target F f g h
  have hcell := (congr_arg_heq
    (fun z : F.obj s' ⟶ F.obj u' ↦ (tensorator (F.map f) z).hom)
    (F.map_comp g h)).trans
    (tensorator_hom_comp_right_heq (F.map f) (F.map g) (F.map h))
  have hm := G.map₂_congr_heq
    (η := (tensorator (F.map f) (F.map (g ≫ h))).hom)
    (η' := tensorLeftMap (F.obj s) (F.map g) ◁
        (tensorator (F.map f) (F.map h)).hom ≫
      (α_ (tensorLeftMap (F.obj s) (F.map g))
        (tensorRightMap (F.map f) (F.obj t'))
        (tensorLeftMap (F.obj t) (F.map h))).inv ≫
      (tensorator (F.map f) (F.map g)).hom ▷
        tensorLeftMap (F.obj t) (F.map h))
    rfl rfl hs ht' hcell
  simp only [PrelaxFunctor.map₂_comp, G.map₂_whisker_left,
    G.map₂_whisker_right, G.map₂_associator_inv] at hm
  refine hm.trans ?_
  simp only [G.mapComp_eq_eqToIso, Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv]
  erw [Bicategory.eqToHom_whiskerRight]
  simp only [eqToHom_trans]
  simp only [PrelaxFunctor.map₂Iso_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  simp only [eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_comp_heq_iff]
  simp only [← Category.assoc, comp_eqToHom_heq_iff]
  erw [heq_comp_eqToHom_iff]
  refine Bicategory.comp₂_heq (C := A) rfl rfl
    (by
      have hmap := congr_arg_heq
        (fun z : (F.obj s ⊠ F.obj s') ⟶ (F.obj t ⊠ F.obj u') ↦ G.map z)
        (eq_of_heq hs.symm)
      exact (heq_of_eq (G.map_comp
        (tensorLeftMap (F.obj s) (F.map g))
        (tensorLeftMap (F.obj s) (F.map h) ≫
          tensorRightMap (F.map f) (F.obj u'))).symm).trans
        (hmap.trans (heq_of_eq (G.map_comp
          (tensorLeftMap (F.obj s) (F.map (g ≫ h)))
          (tensorRightMap (F.map f) (F.obj u'))))))
    HEq.rfl HEq.rfl ?_ HEq.rfl
  erw [comp_eqToHom_heq_iff, heq_comp_eqToHom_iff, heq_eqToHom_comp_iff]

private theorem transport_tensorLeftMap_source (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    (a : A) {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') :
    tensorLeftMap (F.obj (G.obj (F.obj a ⊠ F.obj s))) (F.map g) ≫
        tensorRightMap (F.map (G.map (tensorLeftMap (F.obj a) (F.map f)))) (F.obj t') ≍
      tensorLeftMap (F.obj a) (F.map (G.map (tensorLeftMap (F.obj s) (F.map g)) ≫
        G.map (tensorRightMap (F.map f) (F.obj t')))) := by
  have has := obj_inverse F G hGF (F.obj a ⊠ F.obj s)
  have hat := obj_inverse F G hGF (F.obj a ⊠ F.obj t)
  have hss := obj_inverse F G hGF (F.obj s ⊠ F.obj s')
  have htt := obj_inverse F G hGF (F.obj t ⊠ F.obj t')
  have hsource₀ := Bicategory.comp_heq
    (congrArg (· ⊠ F.obj s') has) (congrArg (· ⊠ F.obj t') has)
    (congrArg (· ⊠ F.obj t') hat)
    (tensorLeftMap_congr_heq (f := F.map g) (f' := F.map g)
      has rfl rfl HEq.rfl)
    (tensorRightMap_congr_heq has hat rfl
      (map_inverse F G hGF (tensorLeftMap (F.obj a) (F.map f))))
  have hsource₁ :
      tensorLeftMap (F.obj a ⊠ F.obj s) (F.map g) ≫
          tensorRightMap (tensorLeftMap (F.obj a) (F.map f)) (F.obj t') ≍
        tensorLeftMap (F.obj a)
          (tensorLeftMap (F.obj s) (F.map g) ≫
            tensorRightMap (F.map f) (F.obj t')) := by
    change _ ≍ (tensorLeft (F.obj a)).map
      (tensorLeftMap (F.obj s) (F.map g) ≫
        tensorRightMap (F.map f) (F.obj t'))
    rw [tensorLeft_map, tensorLeftMap_comp]
    exact Bicategory.comp_heq (tensorObj_assoc (F.obj a) (F.obj s) (F.obj s'))
      (tensorObj_assoc (F.obj a) (F.obj s) (F.obj t'))
      (tensorObj_assoc (F.obj a) (F.obj t) (F.obj t'))
      (tensorLeftMap_tensorObj (F.obj a) (F.obj s) (F.map g))
      (tensorLeftMap_tensorRightMap (F.obj a) (F.map f) (F.obj t')).symm
  have hsource₂ := tensorLeftMap_congr_heq
    (a := F.obj a) (A := F.obj a) rfl hss htt
    (map_comp_inverse F G hGF
      (tensorLeftMap (F.obj s) (F.map g))
      (tensorRightMap (F.map f) (F.obj t')))
  exact hsource₀.trans (hsource₁.trans hsource₂.symm)

private theorem transport_tensorLeftMap_target (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    (a : A) {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') :
    tensorRightMap (F.map (G.map (tensorLeftMap (F.obj a) (F.map f)))) (F.obj s') ≫
        tensorLeftMap (F.obj (G.obj (F.obj a ⊠ F.obj t))) (F.map g) ≍
      tensorLeftMap (F.obj a) (F.map (G.map (tensorRightMap (F.map f) (F.obj s')) ≫
        G.map (tensorLeftMap (F.obj t) (F.map g)))) := by
  have has := obj_inverse F G hGF (F.obj a ⊠ F.obj s)
  have hat := obj_inverse F G hGF (F.obj a ⊠ F.obj t)
  have hss := obj_inverse F G hGF (F.obj s ⊠ F.obj s')
  have htt := obj_inverse F G hGF (F.obj t ⊠ F.obj t')
  have htarget₀ := Bicategory.comp_heq
    (congrArg (· ⊠ F.obj s') has) (congrArg (· ⊠ F.obj s') hat)
    (congrArg (· ⊠ F.obj t') hat)
    (tensorRightMap_congr_heq has hat rfl
      (map_inverse F G hGF (tensorLeftMap (F.obj a) (F.map f))))
    (tensorLeftMap_congr_heq (f := F.map g) (f' := F.map g)
      hat rfl rfl HEq.rfl)
  have htarget₁ :
      tensorRightMap (tensorLeftMap (F.obj a) (F.map f)) (F.obj s') ≫
          tensorLeftMap (F.obj a ⊠ F.obj t) (F.map g) ≍
        tensorLeftMap (F.obj a)
          (tensorRightMap (F.map f) (F.obj s') ≫
            tensorLeftMap (F.obj t) (F.map g)) := by
    change _ ≍ (tensorLeft (F.obj a)).map
      (tensorRightMap (F.map f) (F.obj s') ≫
        tensorLeftMap (F.obj t) (F.map g))
    rw [tensorLeft_map, tensorLeftMap_comp]
    exact Bicategory.comp_heq (tensorObj_assoc (F.obj a) (F.obj s) (F.obj s'))
      (tensorObj_assoc (F.obj a) (F.obj t) (F.obj s'))
      (tensorObj_assoc (F.obj a) (F.obj t) (F.obj t'))
      (tensorLeftMap_tensorRightMap (F.obj a) (F.map f) (F.obj s')).symm
      (tensorLeftMap_tensorObj (F.obj a) (F.obj t) (F.map g))
  have htarget₂ := tensorLeftMap_congr_heq
    (a := F.obj a) (A := F.obj a) rfl hss htt
    (map_comp_inverse F G hGF
      (tensorRightMap (F.map f) (F.obj s'))
      (tensorLeftMap (F.obj t) (F.map g)))
  exact htarget₀.trans (htarget₁.trans htarget₂.symm)

private theorem transport_tensorator_hom_tensorLeftMap (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    (a : A) {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') :
    (transportTensorator F G (G.map (tensorLeftMap (F.obj a) (F.map f))) g).hom ≍
      G.map₂ (tensorLeftMap₂ (F.obj a) (F.map₂ (transportTensorator F G f g).hom)) := by
  unfold transportTensorator
  have has := obj_inverse F G hGF (F.obj a ⊠ F.obj s)
  have hat := obj_inverse F G hGF (F.obj a ⊠ F.obj t)
  have hss := obj_inverse F G hGF (F.obj s ⊠ F.obj s')
  have htt := obj_inverse F G hGF (F.obj t ⊠ F.obj t')
  have hassoc : F.obj (G.obj (F.obj a ⊠ F.obj s)) ⊠ F.obj s' =
      F.obj a ⊠ F.obj (G.obj (F.obj s ⊠ F.obj s')) := by
    rw [has, hss, tensorObj_assoc]
  have hatassoc : F.obj (G.obj (F.obj a ⊠ F.obj t)) ⊠ F.obj t' =
      F.obj a ⊠ F.obj (G.obj (F.obj t ⊠ F.obj t')) := by
    rw [hat, htt, tensorObj_assoc]
  have hinner := transportedTensorator_roundtrip F G hGF f g
  have hinnerLeft := tensorLeftMap₂_congr_heq
    (a := F.obj a) (A := F.obj a) rfl hss htt
    (map_comp_inverse F G hGF
      (tensorLeftMap (F.obj s) (F.map g))
      (tensorRightMap (F.map f) (F.obj t')))
    (map_comp_inverse F G hGF
      (tensorRightMap (F.map f) (F.obj s'))
      (tensorLeftMap (F.obj t) (F.map g))) hinner
  have houter := tensorator_hom_congr_heq
    (s' := F.obj s') (t' := F.obj t') (S' := F.obj s') (T' := F.obj t')
    (g := F.map g) (g' := F.map g) has hat rfl rfl
    (map_inverse F G hGF (tensorLeftMap (F.obj a) (F.map f))) HEq.rfl
  have hcell := houter.trans
    ((tensorator_hom_tensorLeftMap (F.obj a) (F.map f) (F.map g)).trans
      hinnerLeft.symm)
  have hsource := transport_tensorLeftMap_source F G hGF a f g
  have htarget := transport_tensorLeftMap_target F G hGF a f g
  have hm := G.map₂_congr_heq hassoc hatassoc hsource htarget hcell
  exact (transportedTensorator_hom_heq F G
    (G.map (tensorLeftMap (F.obj a) (F.map f))) g).trans hm

private theorem transport_tensorRightMap_left_source (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    {s t : A} (f : s ⟶ t) (a : A) {s' t' : A} (g : s' ⟶ t') :
    tensorLeftMap (F.obj (G.obj (F.obj s ⊠ F.obj a))) (F.map g) ≫
        tensorRightMap (F.map (G.map (tensorRightMap (F.map f) (F.obj a)))) (F.obj t') ≍
      tensorLeftMap (F.obj s) (F.map (G.map (tensorLeftMap (F.obj a) (F.map g)))) ≫
        tensorRightMap (F.map f) (F.obj (G.obj (F.obj a ⊠ F.obj t'))) := by
  have hsa := obj_inverse F G hGF (F.obj s ⊠ F.obj a)
  have hta := obj_inverse F G hGF (F.obj t ⊠ F.obj a)
  have has := obj_inverse F G hGF (F.obj a ⊠ F.obj s')
  have hat := obj_inverse F G hGF (F.obj a ⊠ F.obj t')
  have hsourceL := Bicategory.comp_heq
    (congrArg (· ⊠ F.obj s') hsa) (congrArg (· ⊠ F.obj t') hsa)
    (congrArg (· ⊠ F.obj t') hta)
    (tensorLeftMap_congr_heq (f := F.map g) (f' := F.map g)
      hsa rfl rfl HEq.rfl)
    (tensorRightMap_congr_heq hsa hta rfl
      (map_inverse F G hGF (tensorRightMap (F.map f) (F.obj a))))
  have hsourceM :
      tensorLeftMap (F.obj s ⊠ F.obj a) (F.map g) ≫
          tensorRightMap (tensorRightMap (F.map f) (F.obj a)) (F.obj t') ≍
        tensorLeftMap (F.obj s) (tensorLeftMap (F.obj a) (F.map g)) ≫
          tensorRightMap (F.map f) (F.obj a ⊠ F.obj t') := by
    exact Bicategory.comp_heq (tensorObj_assoc (F.obj s) (F.obj a) (F.obj s'))
      (tensorObj_assoc (F.obj s) (F.obj a) (F.obj t'))
      (tensorObj_assoc (F.obj t) (F.obj a) (F.obj t'))
      (tensorLeftMap_tensorObj (F.obj s) (F.obj a) (F.map g))
      (tensorRightMap_tensorObj (F.map f) (F.obj a) (F.obj t')).symm
  have hsourceR := Bicategory.comp_heq
    (congrArg (F.obj s ⊠ ·) has) (congrArg (F.obj s ⊠ ·) hat)
    (congrArg (F.obj t ⊠ ·) hat)
    (tensorLeftMap_congr_heq rfl has hat
      (map_inverse F G hGF (tensorLeftMap (F.obj a) (F.map g))))
    (tensorRightMap_congr_heq (f := F.map f) (f' := F.map f)
      rfl rfl hat HEq.rfl)
  exact hsourceL.trans (hsourceM.trans hsourceR.symm)

private theorem transport_tensorRightMap_left_target (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    {s t : A} (f : s ⟶ t) (a : A) {s' t' : A} (g : s' ⟶ t') :
    tensorRightMap (F.map (G.map (tensorRightMap (F.map f) (F.obj a)))) (F.obj s') ≫
        tensorLeftMap (F.obj (G.obj (F.obj t ⊠ F.obj a))) (F.map g) ≍
      tensorRightMap (F.map f) (F.obj (G.obj (F.obj a ⊠ F.obj s'))) ≫
        tensorLeftMap (F.obj t) (F.map (G.map (tensorLeftMap (F.obj a) (F.map g)))) := by
  have hsa := obj_inverse F G hGF (F.obj s ⊠ F.obj a)
  have hta := obj_inverse F G hGF (F.obj t ⊠ F.obj a)
  have has := obj_inverse F G hGF (F.obj a ⊠ F.obj s')
  have hat := obj_inverse F G hGF (F.obj a ⊠ F.obj t')
  have htargetL := Bicategory.comp_heq
    (congrArg (· ⊠ F.obj s') hsa) (congrArg (· ⊠ F.obj s') hta)
    (congrArg (· ⊠ F.obj t') hta)
    (tensorRightMap_congr_heq hsa hta rfl
      (map_inverse F G hGF (tensorRightMap (F.map f) (F.obj a))))
    (tensorLeftMap_congr_heq (f := F.map g) (f' := F.map g)
      hta rfl rfl HEq.rfl)
  have htargetM :
      tensorRightMap (tensorRightMap (F.map f) (F.obj a)) (F.obj s') ≫
          tensorLeftMap (F.obj t ⊠ F.obj a) (F.map g) ≍
        tensorRightMap (F.map f) (F.obj a ⊠ F.obj s') ≫
          tensorLeftMap (F.obj t) (tensorLeftMap (F.obj a) (F.map g)) := by
    exact Bicategory.comp_heq (tensorObj_assoc (F.obj s) (F.obj a) (F.obj s'))
      (tensorObj_assoc (F.obj t) (F.obj a) (F.obj s'))
      (tensorObj_assoc (F.obj t) (F.obj a) (F.obj t'))
      (tensorRightMap_tensorObj (F.map f) (F.obj a) (F.obj s')).symm
      (tensorLeftMap_tensorObj (F.obj t) (F.obj a) (F.map g))
  have htargetR := Bicategory.comp_heq
    (congrArg (F.obj s ⊠ ·) has) (congrArg (F.obj t ⊠ ·) has)
    (congrArg (F.obj t ⊠ ·) hat)
    (tensorRightMap_congr_heq (f := F.map f) (f' := F.map f)
      rfl rfl has HEq.rfl)
    (tensorLeftMap_congr_heq rfl has hat
      (map_inverse F G hGF (tensorLeftMap (F.obj a) (F.map g))))
  exact htargetL.trans (htargetM.trans htargetR.symm)

private theorem transport_tensorator_hom_tensorRightMap_left (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    {s t : A} (f : s ⟶ t) (a : A) {s' t' : A} (g : s' ⟶ t') :
    (transportTensorator F G (G.map (tensorRightMap (F.map f) (F.obj a))) g).hom ≍
      (transportTensorator F G f (G.map (tensorLeftMap (F.obj a) (F.map g)))).hom := by
  unfold transportTensorator
  have hsa := obj_inverse F G hGF (F.obj s ⊠ F.obj a)
  have hta := obj_inverse F G hGF (F.obj t ⊠ F.obj a)
  have has := obj_inverse F G hGF (F.obj a ⊠ F.obj s')
  have hat := obj_inverse F G hGF (F.obj a ⊠ F.obj t')
  have hassoc : F.obj (G.obj (F.obj s ⊠ F.obj a)) ⊠ F.obj s' =
      F.obj s ⊠ F.obj (G.obj (F.obj a ⊠ F.obj s')) := by
    rw [hsa, has, tensorObj_assoc]
  have htassoc : F.obj (G.obj (F.obj t ⊠ F.obj a)) ⊠ F.obj t' =
      F.obj t ⊠ F.obj (G.obj (F.obj a ⊠ F.obj t')) := by
    rw [hta, hat, tensorObj_assoc]
  have hleft := tensorator_hom_congr_heq
    (s' := F.obj s') (t' := F.obj t') (S' := F.obj s') (T' := F.obj t')
    (g := F.map g) (g' := F.map g) hsa hta rfl rfl
    (map_inverse F G hGF (tensorRightMap (F.map f) (F.obj a))) HEq.rfl
  have hright := tensorator_hom_congr_heq
    (s := F.obj s) (t := F.obj t) (S := F.obj s) (T := F.obj t)
    (f := F.map f) (f' := F.map f) rfl rfl has hat HEq.rfl
    (map_inverse F G hGF (tensorLeftMap (F.obj a) (F.map g)))
  have hcell := hleft.trans
    ((tensorator_hom_tensorRightMap_left (F.map f) (F.obj a) (F.map g)).trans
      hright.symm)
  have hsource := transport_tensorRightMap_left_source F G hGF f a g
  have htarget := transport_tensorRightMap_left_target F G hGF f a g
  have hm := G.map₂_congr_heq hassoc htassoc hsource htarget hcell
  exact (transportedTensorator_hom_heq F G
    (G.map (tensorRightMap (F.map f) (F.obj a))) g).trans
    (hm.trans (transportedTensorator_hom_heq F G f
      (G.map (tensorLeftMap (F.obj a) (F.map g)))).symm)

private theorem transport_tensorRightMap_right_source (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') (a : A) :
    tensorLeftMap (F.obj s) (F.map (G.map (tensorRightMap (F.map g) (F.obj a)))) ≫
        tensorRightMap (F.map f) (F.obj (G.obj (F.obj t' ⊠ F.obj a))) ≍
      tensorRightMap (F.map (G.map (tensorLeftMap (F.obj s) (F.map g)) ≫
        G.map (tensorRightMap (F.map f) (F.obj t')))) (F.obj a) := by
  have hsa := obj_inverse F G hGF (F.obj s' ⊠ F.obj a)
  have hta := obj_inverse F G hGF (F.obj t' ⊠ F.obj a)
  have hss := obj_inverse F G hGF (F.obj s ⊠ F.obj s')
  have htt := obj_inverse F G hGF (F.obj t ⊠ F.obj t')
  have hsource₀ := Bicategory.comp_heq
    (congrArg (F.obj s ⊠ ·) hsa) (congrArg (F.obj s ⊠ ·) hta)
    (congrArg (F.obj t ⊠ ·) hta)
    (tensorLeftMap_congr_heq rfl hsa hta
      (map_inverse F G hGF (tensorRightMap (F.map g) (F.obj a))))
    (tensorRightMap_congr_heq (f := F.map f) (f' := F.map f)
      rfl rfl hta HEq.rfl)
  have hsource₁ :
      tensorLeftMap (F.obj s) (tensorRightMap (F.map g) (F.obj a)) ≫
          tensorRightMap (F.map f) (F.obj t' ⊠ F.obj a) ≍
        tensorRightMap
          (tensorLeftMap (F.obj s) (F.map g) ≫
            tensorRightMap (F.map f) (F.obj t')) (F.obj a) := by
    change _ ≍ (tensorRight (F.obj a)).map
      (tensorLeftMap (F.obj s) (F.map g) ≫
        tensorRightMap (F.map f) (F.obj t'))
    rw [tensorRight_map, tensorRightMap_comp]
    exact Bicategory.comp_heq (tensorObj_assoc (F.obj s) (F.obj s') (F.obj a)).symm
      (tensorObj_assoc (F.obj s) (F.obj t') (F.obj a)).symm
      (tensorObj_assoc (F.obj t) (F.obj t') (F.obj a)).symm
      (tensorLeftMap_tensorRightMap (F.obj s) (F.map g) (F.obj a))
      (tensorRightMap_tensorObj (F.map f) (F.obj t') (F.obj a))
  have hsource₂ := tensorRightMap_congr_heq
    (b := F.obj a) (B' := F.obj a) hss htt rfl
    (map_comp_inverse F G hGF
      (tensorLeftMap (F.obj s) (F.map g))
      (tensorRightMap (F.map f) (F.obj t')))
  exact hsource₀.trans (hsource₁.trans hsource₂.symm)

private theorem transport_tensorRightMap_right_target (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') (a : A) :
    tensorRightMap (F.map f) (F.obj (G.obj (F.obj s' ⊠ F.obj a))) ≫
        tensorLeftMap (F.obj t) (F.map (G.map (tensorRightMap (F.map g) (F.obj a)))) ≍
      tensorRightMap (F.map (G.map (tensorRightMap (F.map f) (F.obj s')) ≫
        G.map (tensorLeftMap (F.obj t) (F.map g)))) (F.obj a) := by
  have hsa := obj_inverse F G hGF (F.obj s' ⊠ F.obj a)
  have hta := obj_inverse F G hGF (F.obj t' ⊠ F.obj a)
  have hss := obj_inverse F G hGF (F.obj s ⊠ F.obj s')
  have htt := obj_inverse F G hGF (F.obj t ⊠ F.obj t')
  have htarget₀ := Bicategory.comp_heq
    (congrArg (F.obj s ⊠ ·) hsa) (congrArg (F.obj t ⊠ ·) hsa)
    (congrArg (F.obj t ⊠ ·) hta)
    (tensorRightMap_congr_heq (f := F.map f) (f' := F.map f)
      rfl rfl hsa HEq.rfl)
    (tensorLeftMap_congr_heq rfl hsa hta
      (map_inverse F G hGF (tensorRightMap (F.map g) (F.obj a))))
  have htarget₁ :
      tensorRightMap (F.map f) (F.obj s' ⊠ F.obj a) ≫
          tensorLeftMap (F.obj t) (tensorRightMap (F.map g) (F.obj a)) ≍
        tensorRightMap
          (tensorRightMap (F.map f) (F.obj s') ≫
            tensorLeftMap (F.obj t) (F.map g)) (F.obj a) := by
    change _ ≍ (tensorRight (F.obj a)).map
      (tensorRightMap (F.map f) (F.obj s') ≫
        tensorLeftMap (F.obj t) (F.map g))
    rw [tensorRight_map, tensorRightMap_comp]
    exact Bicategory.comp_heq (tensorObj_assoc (F.obj s) (F.obj s') (F.obj a)).symm
      (tensorObj_assoc (F.obj t) (F.obj s') (F.obj a)).symm
      (tensorObj_assoc (F.obj t) (F.obj t') (F.obj a)).symm
      (tensorRightMap_tensorObj (F.map f) (F.obj s') (F.obj a))
      (tensorLeftMap_tensorRightMap (F.obj t) (F.map g) (F.obj a))
  have htarget₂ := tensorRightMap_congr_heq
    (b := F.obj a) (B' := F.obj a) hss htt rfl
    (map_comp_inverse F G hGF
      (tensorRightMap (F.map f) (F.obj s'))
      (tensorLeftMap (F.obj t) (F.map g)))
  exact htarget₀.trans (htarget₁.trans htarget₂.symm)

private theorem transport_tensorator_hom_tensorRightMap_right (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') (a : A) :
    (transportTensorator F G f (G.map (tensorRightMap (F.map g) (F.obj a)))).hom ≍
      G.map₂ (tensorRightMap₂ (F.map₂ (transportTensorator F G f g).hom) (F.obj a)) := by
  unfold transportTensorator
  have hsa := obj_inverse F G hGF (F.obj s' ⊠ F.obj a)
  have hta := obj_inverse F G hGF (F.obj t' ⊠ F.obj a)
  have hss := obj_inverse F G hGF (F.obj s ⊠ F.obj s')
  have htt := obj_inverse F G hGF (F.obj t ⊠ F.obj t')
  have hassoc : F.obj s ⊠ F.obj (G.obj (F.obj s' ⊠ F.obj a)) =
      F.obj (G.obj (F.obj s ⊠ F.obj s')) ⊠ F.obj a := by
    rw [hsa, hss, tensorObj_assoc]
  have htassoc : F.obj t ⊠ F.obj (G.obj (F.obj t' ⊠ F.obj a)) =
      F.obj (G.obj (F.obj t ⊠ F.obj t')) ⊠ F.obj a := by
    rw [hta, htt, tensorObj_assoc]
  have hinner := transportedTensorator_roundtrip F G hGF f g
  have hinnerRight := tensorRightMap₂_congr_heq
    (b := F.obj a) (B' := F.obj a) hss htt rfl
    (map_comp_inverse F G hGF
      (tensorLeftMap (F.obj s) (F.map g))
      (tensorRightMap (F.map f) (F.obj t')))
    (map_comp_inverse F G hGF
      (tensorRightMap (F.map f) (F.obj s'))
      (tensorLeftMap (F.obj t) (F.map g))) hinner
  have houter := tensorator_hom_congr_heq
    (s := F.obj s) (t := F.obj t) (S := F.obj s) (T := F.obj t)
    (f := F.map f) (f' := F.map f) rfl rfl hsa hta HEq.rfl
    (map_inverse F G hGF (tensorRightMap (F.map g) (F.obj a)))
  have hcell := houter.trans
    ((tensorator_hom_tensorRightMap_right (F.map f) (F.map g) (F.obj a)).trans
      hinnerRight.symm)
  have hsource := transport_tensorRightMap_right_source F G hGF f g a
  have htarget := transport_tensorRightMap_right_target F G hGF f g a
  have hm := G.map₂_congr_heq hassoc htassoc hsource htarget hcell
  exact (transportedTensorator_hom_heq F G f
    (G.map (tensorRightMap (F.map g) (F.obj a)))).trans hm


/-- Transport a Gray-monoid structure along mutually inverse strict 2-functors. -/
@[instance_reducible, expose]
def transport (F : StrictPseudofunctor A B) (G : StrictPseudofunctor B A)
    (hFG : F.comp G = StrictPseudofunctor.id A)
    (hGF : G.comp F = StrictPseudofunctor.id B) : SemistrictMonoidal A where
  toStrict := F.strict_of_comp_eq_id G hFG
  tensorObj a b := G.obj (F.obj a ⊠ F.obj b)
  tensorUnit := G.obj (tensorUnit (B := B))
  tensorLeftMap a _ _ f := G.map (tensorLeftMap (F.obj a) (F.map f))
  tensorRightMap f b := G.map (tensorRightMap (F.map f) (F.obj b))
  tensorLeftMap₂ a _ _ _ _ α := G.map₂ (tensorLeftMap₂ (F.obj a) (F.map₂ α))
  tensorRightMap₂ α b := G.map₂ (tensorRightMap₂ (F.map₂ α) (F.obj b))
  tensorator f g :=
    (G.mapComp _ _).symm ≪≫ G.map₂Iso (tensorator (F.map f) (F.map g)) ≪≫ G.mapComp _ _
  tensorLeftMap₂_id a _ _ f := by rw [F.map₂_id, tensorLeftMap₂_id, G.map₂_id]
  tensorLeftMap₂_comp a _ _ _ _ _ α β := by
    rw [F.map₂_comp, tensorLeftMap₂_comp, G.map₂_comp]
  tensorLeftMap_id a b := by rw [F.map_id, tensorLeftMap_id, G.map_id]
  tensorLeftMap_comp a _ _ _ f g := by rw [F.map_comp, tensorLeftMap_comp, G.map_comp]
  tensorLeftMap₂_whiskerLeft a _ _ _ f _ _ α := by
    change (transportedTensorLeft F G a).map₂ (f ◁ α) = _
    rw [(transportedTensorLeft F G a).map₂_whisker_left,
      (transportedTensorLeft F G a).mapComp_eq_eqToIso,
      (transportedTensorLeft F G a).mapComp_eq_eqToIso]
    rfl
  tensorLeftMap₂_whiskerRight a _ _ _ _ _ α f := by
    change (transportedTensorLeft F G a).map₂ (α ▷ f) = _
    rw [(transportedTensorLeft F G a).map₂_whisker_right,
      (transportedTensorLeft F G a).mapComp_eq_eqToIso,
      (transportedTensorLeft F G a).mapComp_eq_eqToIso]
    rfl
  tensorRightMap₂_id f b := by rw [F.map₂_id, tensorRightMap₂_id, G.map₂_id]
  tensorRightMap₂_comp α β b := by
    rw [F.map₂_comp, tensorRightMap₂_comp, G.map₂_comp]
  tensorRightMap_id a b := by rw [F.map_id, tensorRightMap_id, G.map_id]
  tensorRightMap_comp f g b := by rw [F.map_comp, tensorRightMap_comp, G.map_comp]
  tensorRightMap₂_whiskerLeft f _ _ α b :=
    by
      change (transportedTensorRight F G b).map₂ (f ◁ α) = _
      rw [(transportedTensorRight F G b).map₂_whisker_left,
        (transportedTensorRight F G b).mapComp_eq_eqToIso,
        (transportedTensorRight F G b).mapComp_eq_eqToIso]
      rfl
  tensorRightMap₂_whiskerRight α f b :=
    by
      change (transportedTensorRight F G b).map₂ (α ▷ f) = _
      rw [(transportedTensorRight F G b).map₂_whisker_right,
        (transportedTensorRight F G b).mapComp_eq_eqToIso,
        (transportedTensorRight F G b).mapComp_eq_eqToIso]
      rfl
  tensorObj_assoc a b c := by
    apply congrArg G.obj
    rw [obj_inverse F G hGF, obj_inverse F G hGF, tensorObj_assoc]
  tensorUnit_tensorObj a := by
    rw [obj_inverse F G hGF, tensorUnit_tensorObj, obj_inverse G F hFG]
  tensorObj_tensorUnit a := by
    rw [obj_inverse F G hGF, tensorObj_tensorUnit, obj_inverse G F hFG]
  tensorLeftMap_tensorUnit f := by
    exact (G.map_congr_heq (transportedUnit_left_obj F G hGF _)
      (transportedUnit_left_obj F G hGF _) (transportedUnit_left_map F G hGF f)).trans
      (map_inverse G F hFG f)
  tensorLeftMap₂_tensorUnit α := by
    exact (G.map₂_congr_heq (transportedUnit_left_obj F G hGF _)
      (transportedUnit_left_obj F G hGF _) (transportedUnit_left_map F G hGF _)
      (transportedUnit_left_map F G hGF _) (transportedUnit_left_map₂ F G hGF α)).trans
      (map₂_inverse G F hFG α)
  tensorRightMap_tensorUnit f := by
    exact (G.map_congr_heq (transportedUnit_right_obj F G hGF _)
      (transportedUnit_right_obj F G hGF _) (transportedUnit_right_map F G hGF f)).trans
      (map_inverse G F hFG f)
  tensorRightMap₂_tensorUnit α := by
    exact (G.map₂_congr_heq (transportedUnit_right_obj F G hGF _)
      (transportedUnit_right_obj F G hGF _) (transportedUnit_right_map F G hGF _)
      (transportedUnit_right_map F G hGF _) (transportedUnit_right_map₂ F G hGF α)).trans
      (map₂_inverse G F hFG α)
  tensorLeftMap_tensorObj a b _ _ f := by
    exact congr_arg_heq (fun H : StrictPseudofunctor A A ↦ H.map f)
      (transportedTensorLeft_tensorObj F G hGF a b)
  tensorLeftMap₂_tensorObj a b _ _ _ _ α := by
    exact congr_arg_heq (fun H : StrictPseudofunctor A A ↦ H.map₂ α)
      (transportedTensorLeft_tensorObj F G hGF a b)
  tensorLeftMap_tensorRightMap a _ _ f b := by
    exact congr_arg_heq (fun H : StrictPseudofunctor A A ↦ H.map f)
      (transportedTensorRight_comp_tensorLeft F G hGF a b)
  tensorLeftMap₂_tensorRightMap₂ a _ _ _ _ α b := by
    exact congr_arg_heq (fun H : StrictPseudofunctor A A ↦ H.map₂ α)
      (transportedTensorRight_comp_tensorLeft F G hGF a b)
  tensorRightMap_tensorObj f a b := by
    exact congr_arg_heq (fun H : StrictPseudofunctor A A ↦ H.map f)
      (transportedTensorRight_tensorObj F G hGF a b)
  tensorRightMap₂_tensorObj α a b := by
    exact congr_arg_heq (fun H : StrictPseudofunctor A A ↦ H.map₂ α)
      (transportedTensorRight_tensorObj F G hGF a b)
  tensorator_hom_naturality_left {s t s' t'} {f f'} α g := by
    exact transport_tensorator_hom_naturality_left F G α g
  tensorator_hom_naturality_right {s t s' t'} f {g g'} α := by
    exact transport_tensorator_hom_naturality_right F G f α
  tensorator_hom_comp_left {s t u s' t'} f g h := by
    exact transport_tensorator_hom_comp_left F G hFG f g h
  tensorator_hom_comp_right {s t s' t' u'} f g h := by
    exact transport_tensorator_hom_comp_right F G hFG f g h
  tensorator_hom_tensorLeftMap a {s t s' t'} f g := by
    exact transport_tensorator_hom_tensorLeftMap F G hGF a f g
  tensorator_hom_tensorRightMap_left {s t} f a {s' t'} g := by
    exact transport_tensorator_hom_tensorRightMap_left F G hGF f a g
  tensorator_hom_tensorRightMap_right {s t s' t'} f g a := by
    exact transport_tensorator_hom_tensorRightMap_right F G hGF f g a

/-- The forward strict 2-functor preserves the Gray-monoid structure transported along its
strict inverse. -/
@[expose]
def transportForward (F : StrictPseudofunctor A B) (G : StrictPseudofunctor B A)
    (hFG : F.comp G = StrictPseudofunctor.id A)
    (hGF : G.comp F = StrictPseudofunctor.id B) :
    letI := transport F G hFG hGF
    SemistrictMonoidalFunctor A B := by
  letI := transport F G hFG hGF
  exact
    { toStrictPseudofunctor := F
      obj_tensorObj a b := obj_inverse F G hGF (F.obj a ⊠ F.obj b)
      obj_tensorUnit := obj_inverse F G hGF tensorUnit
      map_tensorLeftMap a _ _ f :=
        map_inverse F G hGF (tensorLeftMap (F.obj a) (F.map f))
      map_tensorRightMap f b :=
        map_inverse F G hGF (tensorRightMap (F.map f) (F.obj b))
      map₂_tensorLeftMap₂ a _ _ _ _ η :=
        map₂_inverse F G hGF (tensorLeftMap₂ (F.obj a) (F.map₂ η))
      map₂_tensorRightMap₂ η b :=
        map₂_inverse F G hGF (tensorRightMap₂ (F.map₂ η) (F.obj b))
      map₂_tensorator_hom f g := transportedTensorator_roundtrip F G hGF f g }

private theorem transportBackward_map₂_tensorLeftMap₂ (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    (a : B) {b c : B} {f g : b ⟶ c} (η : f ⟶ g) :
    G.map₂ (tensorLeftMap₂ a η) ≍
      G.map₂ (tensorLeftMap₂ (F.obj (G.obj a)) (F.map₂ (G.map₂ η))) := by
  have ha := obj_inverse F G hGF a
  have hb := obj_inverse F G hGF b
  have hc := obj_inverse F G hGF c
  have hf := map_inverse F G hGF f
  have hg := map_inverse F G hGF g
  have hη := map₂_inverse F G hGF η
  exact G.map₂_congr_heq
    (congrArg₂ (fun x y : B ↦ x ⊠ y) ha.symm hb.symm)
    (congrArg₂ (fun x y : B ↦ x ⊠ y) ha.symm hc.symm)
    (tensorLeftMap_congr_heq ha.symm hb.symm hc.symm hf.symm)
    (tensorLeftMap_congr_heq ha.symm hb.symm hc.symm hg.symm)
    (tensorLeftMap₂_congr_heq ha.symm hb.symm hc.symm hf.symm hg.symm hη.symm)

private theorem transportBackward_map₂_tensorRightMap₂ (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    {a b : B} {f g : a ⟶ b} (η : f ⟶ g) (c : B) :
    G.map₂ (tensorRightMap₂ η c) ≍
      G.map₂ (tensorRightMap₂ (F.map₂ (G.map₂ η)) (F.obj (G.obj c))) := by
  have ha := obj_inverse F G hGF a
  have hb := obj_inverse F G hGF b
  have hc := obj_inverse F G hGF c
  have hf := map_inverse F G hGF f
  have hg := map_inverse F G hGF g
  have hη := map₂_inverse F G hGF η
  exact G.map₂_congr_heq
    (congrArg₂ (fun x y : B ↦ x ⊠ y) ha.symm hc.symm)
    (congrArg₂ (fun x y : B ↦ x ⊠ y) hb.symm hc.symm)
    (tensorRightMap_congr_heq ha.symm hb.symm hc.symm hf.symm)
    (tensorRightMap_congr_heq ha.symm hb.symm hc.symm hg.symm)
    (tensorRightMap₂_congr_heq ha.symm hb.symm hc.symm hf.symm hg.symm hη.symm)

/-- The strict inverse carries the target tensorator to the transported tensorator. -/
private theorem transportBackward_map₂_tensorator_hom (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hGF : G.comp F = StrictPseudofunctor.id B)
    {s t s' t' : B} (f : s ⟶ t) (g : s' ⟶ t') :
    G.map₂ (tensorator f g).hom ≍ (transportTensorator F G (G.map f) (G.map g)).hom := by
  unfold transportTensorator
  have hs := obj_inverse F G hGF s
  have ht := obj_inverse F G hGF t
  have hs' := obj_inverse F G hGF s'
  have ht' := obj_inverse F G hGF t'
  have hf := map_inverse F G hGF f
  have hg := map_inverse F G hGF g
  have hsource := Bicategory.comp_heq
    (congrArg₂ (fun x y : B ↦ x ⊠ y) hs.symm hs'.symm)
    (congrArg₂ (fun x y : B ↦ x ⊠ y) hs.symm ht'.symm)
    (congrArg₂ (fun x y : B ↦ x ⊠ y) ht.symm ht'.symm)
    (tensorLeftMap_congr_heq hs.symm hs'.symm ht'.symm hg.symm)
    (tensorRightMap_congr_heq hs.symm ht.symm ht'.symm hf.symm)
  have htarget := Bicategory.comp_heq
    (congrArg₂ (fun x y : B ↦ x ⊠ y) hs.symm hs'.symm)
    (congrArg₂ (fun x y : B ↦ x ⊠ y) ht.symm hs'.symm)
    (congrArg₂ (fun x y : B ↦ x ⊠ y) ht.symm ht'.symm)
    (tensorRightMap_congr_heq hs.symm ht.symm hs'.symm hf.symm)
    (tensorLeftMap_congr_heq ht.symm hs'.symm ht'.symm hg.symm)
  have hcell := tensorator_hom_congr_heq hs.symm ht.symm hs'.symm ht'.symm
    hf.symm hg.symm
  have hm := G.map₂_congr_heq
    (congrArg₂ (fun x y : B ↦ x ⊠ y) hs.symm hs'.symm)
    (congrArg₂ (fun x y : B ↦ x ⊠ y) ht.symm ht'.symm)
    hsource htarget hcell
  exact hm.trans (transportedTensorator_hom_heq F G (G.map f) (G.map g)).symm

/-- The strict inverse also preserves the transported Gray-monoid structure. -/
@[expose]
def transportBackward (F : StrictPseudofunctor A B) (G : StrictPseudofunctor B A)
    (hFG : F.comp G = StrictPseudofunctor.id A)
    (hGF : G.comp F = StrictPseudofunctor.id B) :
    letI := transport F G hFG hGF
    SemistrictMonoidalFunctor B A := by
  letI := transport F G hFG hGF
  exact
    { toStrictPseudofunctor := G
      obj_tensorObj a b := by
        exact (congrArg G.obj (congrArg₂ (fun x y : B ↦ x ⊠ y)
          (obj_inverse F G hGF a) (obj_inverse F G hGF b))).symm
      obj_tensorUnit := rfl
      map_tensorLeftMap a {b c} f := by
        have ha := obj_inverse F G hGF a
        have hb := obj_inverse F G hGF b
        have hc := obj_inverse F G hGF c
        have hf := map_inverse F G hGF f
        exact G.map_congr_heq
          (congrArg₂ (fun x y : B ↦ x ⊠ y) ha.symm hb.symm)
          (congrArg₂ (fun x y : B ↦ x ⊠ y) ha.symm hc.symm)
          (tensorLeftMap_congr_heq ha.symm hb.symm hc.symm hf.symm)
      map_tensorRightMap {a b} f c := by
        have ha := obj_inverse F G hGF a
        have hb := obj_inverse F G hGF b
        have hc := obj_inverse F G hGF c
        have hf := map_inverse F G hGF f
        exact G.map_congr_heq
          (congrArg₂ (fun x y : B ↦ x ⊠ y) ha.symm hc.symm)
          (congrArg₂ (fun x y : B ↦ x ⊠ y) hb.symm hc.symm)
          (tensorRightMap_congr_heq ha.symm hb.symm hc.symm hf.symm)
      map₂_tensorLeftMap₂ a {b c} {f g} η := by
        exact transportBackward_map₂_tensorLeftMap₂ F G hGF a η
      map₂_tensorRightMap₂ {a b} {f g} η c := by
        exact transportBackward_map₂_tensorRightMap₂ F G hGF η c
      map₂_tensorator_hom f g := by
        exact transportBackward_map₂_tensorator_hom F G hGF f g }

@[simp]
theorem transportForward_toStrictPseudofunctor (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hFG : F.comp G = StrictPseudofunctor.id A)
    (hGF : G.comp F = StrictPseudofunctor.id B) :
    letI := transport F G hFG hGF
    (transportForward F G hFG hGF).toStrictPseudofunctor = F := rfl

@[simp]
theorem transportBackward_toStrictPseudofunctor (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hFG : F.comp G = StrictPseudofunctor.id A)
    (hGF : G.comp F = StrictPseudofunctor.id B) :
    letI := transport F G hFG hGF
    (transportBackward F G hFG hGF).toStrictPseudofunctor = G := rfl

/-- The two transported structure-preserving maps compose to the identity on the source. -/
theorem transportForward_comp_transportBackward (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hFG : F.comp G = StrictPseudofunctor.id A)
    (hGF : G.comp F = StrictPseudofunctor.id B) :
    letI := transport F G hFG hGF
    (transportForward F G hFG hGF).comp (transportBackward F G hFG hGF) =
      SemistrictMonoidalFunctor.id A := by
  let _ := transport F G hFG hGF
  apply SemistrictMonoidalFunctor.ext
  rw [SemistrictMonoidalFunctor.comp_toStrictPseudofunctor,
    transportForward_toStrictPseudofunctor, transportBackward_toStrictPseudofunctor,
    SemistrictMonoidalFunctor.id_toStrictPseudofunctor]
  exact hFG

/-- The two transported structure-preserving maps compose to the identity on the target. -/
theorem transportBackward_comp_transportForward (F : StrictPseudofunctor A B)
    (G : StrictPseudofunctor B A) (hFG : F.comp G = StrictPseudofunctor.id A)
    (hGF : G.comp F = StrictPseudofunctor.id B) :
    letI := transport F G hFG hGF
    (transportBackward F G hFG hGF).comp (transportForward F G hFG hGF) =
      SemistrictMonoidalFunctor.id B := by
  let _ := transport F G hFG hGF
  apply SemistrictMonoidalFunctor.ext
  rw [SemistrictMonoidalFunctor.comp_toStrictPseudofunctor,
    transportBackward_toStrictPseudofunctor, transportForward_toStrictPseudofunctor,
    SemistrictMonoidalFunctor.id_toStrictPseudofunctor]
  exact hGF

end TauCeti.SemistrictMonoidal
