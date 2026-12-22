/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.SimplicialHomotopy

/-!
# The Dold–Puppe functor

For an arbitrary (not necessarily additive) functor `F : C ⥤ D` from an idempotent-complete
preadditive category `C` with finite coproducts into a preadditive category `D`, the chain-level
**Dold–Puppe functor** `CategoryTheory.Functor.doldPuppeFunctor F` is
`Idempotents.DoldKan.Γ ⋙ (SimplicialObject.whiskering C D).obj F ⋙ alternatingFaceMapComplex D`,
packaged functorially in `F` as `CategoryTheory.doldPuppe C D`.

Because `Γ` carries chain homotopies to combinatorial simplicial homotopies
(`Idempotents.DoldKan.Γ.mapHomotopy`), levelwise whiskering by *any* functor preserves simplicial
homotopies, and `alternatingFaceMapComplex` returns to chain homotopies, `F.doldPuppeFunctor`
preserves chain homotopies and chain homotopy equivalences with no additivity or projectivity
hypotheses. The projective resolution-independence theorem
`CategoryTheory.Functor.quasiIso_doldPuppeFunctor_map_of_projective` lives in
`TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.Projective`, and the degree-zero and constant-functor
comparisons live in `TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.Const`.

## Main definitions and results

* `doldPuppe`, `Functor.doldPuppeFunctor`:
  `Γ ⋙ (whiskering C D).obj F ⋙ alternatingFaceMapComplex D`, functorial in `F : C ⥤ D`.
* `Functor.doldPuppeMapHomotopy`, `Functor.doldPuppeMapHomotopyEquiv`: preservation of chain
  homotopies and homotopy equivalences for arbitrary functors `F`.
* `Functor.doldPuppeFunctorAdditiveHomotopyEquiv`, `Functor.doldPuppeFunctorAdditiveHom`,
  `Functor.doldPuppeFunctorAdditiveInv`: when `F` is additive, `F.doldPuppeFunctor` is
  naturally chain homotopy equivalent to `F.mapHomologicalComplex (.down ℕ)`.

## References

* A. Dold and D. Puppe, *Homologie nicht-additiver Funktoren. Anwendungen*, Ann. Inst. Fourier 11
  (1961), 201–312, §4 (especially 4.4–4.7).
* D. Quillen, *Homotopical Algebra*, Lecture Notes in Mathematics 43, Springer-Verlag (1967), II.4.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press (1994), §8.4.
-/

public noncomputable section

universe v u v' u'

open CategoryTheory Limits AlgebraicTopology AlgebraicTopology.DoldKan Idempotents.DoldKan
open scoped Simplicial

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C]
  [IsIdempotentComplete C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]

variable (C D) in
/-- **The Dold–Puppe functor** on `C ⥤ D`: sends a functor `F : C ⥤ D` to
`Γ ⋙ (SimplicialObject.whiskering C D).obj F ⋙ alternatingFaceMapComplex D` and a natural
transformation `α : F ⟶ G` to the induced natural transformation between Dold–Puppe functors. -/
@[expose]
def doldPuppe : (C ⥤ D) ⥤ ChainComplex C ℕ ⥤ ChainComplex D ℕ :=
  SimplicialObject.whiskering C D ⋙
    (Functor.whiskeringRight (SimplicialObject C) (SimplicialObject D) (ChainComplex D ℕ)).obj
      (alternatingFaceMapComplex D) ⋙
    (Functor.whiskeringLeft (ChainComplex C ℕ) (SimplicialObject C) (ChainComplex D ℕ)).obj Γ

/-- **The Dold–Puppe chain-complex functor** associated to an arbitrary (not necessarily additive)
functor `F : C ⥤ D`: sends `K : ChainComplex C ℕ` to the alternating face map complex of `F` applied
levelwise to `Idempotents.DoldKan.Γ.obj K`. Evaluating `F.doldPuppeFunctor` on a projective
resolution computes the left derived functor of `F` in the sense of Dold and Puppe. -/
abbrev Functor.doldPuppeFunctor (F : C ⥤ D) : ChainComplex C ℕ ⥤ ChainComplex D ℕ :=
  (doldPuppe C D).obj F

/-- Functor-level characterization of `Functor.doldPuppeFunctor`. -/
theorem Functor.doldPuppeFunctor_eq (F : C ⥤ D) :
    F.doldPuppeFunctor = Γ ⋙ (SimplicialObject.whiskering C D).obj F ⋙
      alternatingFaceMapComplex D := (rfl)

/-- Morphism-level characterization of `Functor.doldPuppeFunctor`. -/
lemma Functor.doldPuppeFunctor_map (F : C ⥤ D) {K L : ChainComplex C ℕ} (φ : K ⟶ L) :
    F.doldPuppeFunctor.map φ =
      (alternatingFaceMapComplex D).map (((SimplicialObject.whiskering C D).obj F).map (Γ.map φ)) :=
  (rfl)

@[simp] lemma Functor.doldPuppeFunctor_obj_X (F : C ⥤ D) (K : ChainComplex C ℕ) (n : ℕ) :
    (F.doldPuppeFunctor.obj K).X n = F.obj ((Γ.obj K) _⦋n⦌) := (rfl)

@[simp] lemma Functor.doldPuppeFunctor_obj_d (F : C ⥤ D) (K : ChainComplex C ℕ) (n : ℕ) :
    (F.doldPuppeFunctor.obj K).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F.map ((Γ.obj K).δ i) := by
  simp [Functor.doldPuppeFunctor, doldPuppe, AlternatingFaceMapComplex.objD, SimplicialObject.δ]

@[simp] lemma Functor.doldPuppeFunctor_map_f (F : C ⥤ D) {K L : ChainComplex C ℕ} (f : K ⟶ L)
    (n : ℕ) : (F.doldPuppeFunctor.map f).f n = F.map ((Γ.map f).app (Opposite.op ⦋n⦌)) := (rfl)

/-- Component-level characterization of `(doldPuppe C D).map α`. -/
lemma doldPuppe_map_app {F G : C ⥤ D} (α : F ⟶ G) (K : ChainComplex C ℕ) :
    ((doldPuppe C D).map α).app K =
      (alternatingFaceMapComplex D).map (((SimplicialObject.whiskering C D).map α).app (Γ.obj K)) :=
  (rfl)

@[simp] lemma doldPuppe_map_app_f {F G : C ⥤ D} (α : F ⟶ G) (K : ChainComplex C ℕ) (n : ℕ) :
    (((doldPuppe C D).map α).app K).f n = α.app ((Γ.obj K) _⦋n⦌) := (rfl)

/-- For *any* functor `F : C ⥤ D` (not necessarily additive), `F.doldPuppeFunctor` preserves chain
homotopies. -/
def Functor.doldPuppeMapHomotopy (F : C ⥤ D) {K L : ChainComplex C ℕ} {φ ψ : K ⟶ L}
    (H : Homotopy φ ψ) : Homotopy (F.doldPuppeFunctor.map φ) (F.doldPuppeFunctor.map ψ) :=
  ((Γ.mapHomotopy H).whiskerRight F).toChainHomotopy

@[simp] lemma Functor.doldPuppeMapHomotopy_hom (F : C ⥤ D) {K L : ChainComplex C ℕ} {φ ψ : K ⟶ L}
    (H : Homotopy φ ψ) (p : ℕ) :
    (F.doldPuppeMapHomotopy H).hom p (p + 1) =
      -∑ k : Fin (p + 1), (-1 : ℤ) ^ (k : ℕ) • F.map ((Γ.mapHomotopy H).h k) := by
  simp [Functor.doldPuppeMapHomotopy, SimplicialObject.Homotopy.toChainHomotopy]; rfl

/-- For *any* functor `F : C ⥤ D` (not necessarily additive), `F.doldPuppeFunctor` preserves chain
homotopy equivalences. -/
def Functor.doldPuppeMapHomotopyEquiv (F : C ⥤ D) {K L : ChainComplex C ℕ} (e : HomotopyEquiv K L) :
    HomotopyEquiv (F.doldPuppeFunctor.obj K) (F.doldPuppeFunctor.obj L) :=
  ((Γ.mapHomotopyEquiv e).whiskerRight F).toChainHomotopyEquiv

@[simp] lemma Functor.doldPuppeMapHomotopyEquiv_hom (F : C ⥤ D) {K L : ChainComplex C ℕ}
    (e : HomotopyEquiv K L) :
    (F.doldPuppeMapHomotopyEquiv e).hom = F.doldPuppeFunctor.map e.hom := by
  rw [Functor.doldPuppeFunctor_map]; dsimp only [Functor.doldPuppeMapHomotopyEquiv]; simp; rfl

@[simp] lemma Functor.doldPuppeMapHomotopyEquiv_inv (F : C ⥤ D) {K L : ChainComplex C ℕ}
    (e : HomotopyEquiv K L) :
    (F.doldPuppeMapHomotopyEquiv e).inv = F.doldPuppeFunctor.map e.inv := by
  rw [Functor.doldPuppeFunctor_map]; dsimp only [Functor.doldPuppeMapHomotopyEquiv]; simp; rfl

@[simp] lemma Functor.doldPuppeMapHomotopyEquiv_homotopyHomInvId_hom (F : C ⥤ D)
    {K L : ChainComplex C ℕ} (e : HomotopyEquiv K L) (p q : ℕ) :
    (F.doldPuppeMapHomotopyEquiv e).homotopyHomInvId.hom p q =
      (F.doldPuppeMapHomotopy e.homotopyHomInvId).hom p q := by
  rcases eq_or_ne (p + 1) q with rfl | hpq
  · simp [Functor.doldPuppeMapHomotopyEquiv, Functor.doldPuppeMapHomotopy,
      SimplicialObject.Homotopy.toChainHomotopy]; rfl
  · simp [Functor.doldPuppeMapHomotopyEquiv, Functor.doldPuppeMapHomotopy,
      SimplicialObject.Homotopy.toChainHomotopy, hpq]; rfl

@[simp] lemma Functor.doldPuppeMapHomotopyEquiv_homotopyInvHomId_hom (F : C ⥤ D)
    {K L : ChainComplex C ℕ} (e : HomotopyEquiv K L) (p q : ℕ) :
    (F.doldPuppeMapHomotopyEquiv e).homotopyInvHomId.hom p q =
      (F.doldPuppeMapHomotopy e.homotopyInvHomId).hom p q := by
  rcases eq_or_ne (p + 1) q with rfl | hpq
  · simp [Functor.doldPuppeMapHomotopyEquiv, Functor.doldPuppeMapHomotopy,
      SimplicialObject.Homotopy.toChainHomotopy]; rfl
  · simp [Functor.doldPuppeMapHomotopyEquiv, Functor.doldPuppeMapHomotopy,
      SimplicialObject.Homotopy.toChainHomotopy, hpq]; rfl

/-- **Agreement with the classical additive derived functor** (Dold–Puppe, Satz 4.7): when
`F : C ⥤ D` is additive, `F.doldPuppeFunctor.obj K` is canonically chain homotopy equivalent to
`(F.mapHomologicalComplex (.down ℕ)).obj K` for every chain complex `K`. -/
def Functor.doldPuppeFunctorAdditiveHomotopyEquiv (F : C ⥤ D) [F.Additive]
    (K : ChainComplex C ℕ) :
    HomotopyEquiv (F.doldPuppeFunctor.obj K) ((F.mapHomologicalComplex (.down ℕ)).obj K) :=
  (HomotopyEquiv.ofIso
      ((alternatingFaceMapComplexCompMapHomologicalComplexIso F).symm.app (Γ.obj K))).trans
    ((F.mapHomotopyEquiv (homotopyEquivNAlternatingFaceMapComplex (Γ.obj K)).symm).trans
      (HomotopyEquiv.ofIso ((F.mapHomologicalComplex (.down ℕ)).mapIso ((η (C := C)).app K))))

@[simp] lemma Functor.doldPuppeFunctorAdditiveHomotopyEquiv_hom (F : C ⥤ D) [F.Additive]
    (K : ChainComplex C ℕ) :
    (F.doldPuppeFunctorAdditiveHomotopyEquiv K).hom =
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app (Γ.obj K) ≫
        (F.mapHomologicalComplex (.down ℕ)).map (PInftyToN.app (Γ.obj K)) ≫
          (F.mapHomologicalComplex (.down ℕ)).map ((η (C := C)).hom.app K) := by
  dsimp only [Functor.doldPuppeFunctorAdditiveHomotopyEquiv, HomotopyEquiv.trans,
    HomotopyEquiv.ofIso]
  rw [Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Functor.mapHomotopyEquiv_hom,
    HomotopyEquiv.symm_hom, homotopyEquivNAlternatingFaceMapComplex_inv]

@[simp] lemma Functor.doldPuppeFunctorAdditiveHomotopyEquiv_inv (F : C ⥤ D) [F.Additive]
    (K : ChainComplex C ℕ) :
    (F.doldPuppeFunctorAdditiveHomotopyEquiv K).inv =
      (F.mapHomologicalComplex (.down ℕ)).map ((η (C := C)).inv.app K) ≫
        (F.mapHomologicalComplex (.down ℕ)).map (inclusionN.app (Γ.obj K)) ≫
          (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app (Γ.obj K) := by
  dsimp only [Functor.doldPuppeFunctorAdditiveHomotopyEquiv, HomotopyEquiv.trans,
    HomotopyEquiv.ofIso]
  rw [Iso.app_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv, Functor.mapHomotopyEquiv_inv,
    HomotopyEquiv.symm_inv, homotopyEquivNAlternatingFaceMapComplex_hom, Category.assoc]

/-- Natural transformation bundling the forward additive comparison
`(F.doldPuppeFunctorAdditiveHomotopyEquiv K).hom` in `K`. -/
def Functor.doldPuppeFunctorAdditiveHom (F : C ⥤ D) [F.Additive] :
    F.doldPuppeFunctor ⟶ F.mapHomologicalComplex (.down ℕ) where
  app K := (F.doldPuppeFunctorAdditiveHomotopyEquiv K).hom
  naturality _ _ φ := by
    have hsq := CommSq.vert_comp
      ⟨(alternatingFaceMapComplexCompMapHomologicalComplexIso F).symm.hom.naturality (Γ.map φ)⟩
      (CommSq.vert_comp
        ((F.mapHomologicalComplex (.down ℕ)).map_commSq ⟨PInftyToN.naturality (Γ.map φ)⟩)
        ((F.mapHomologicalComplex (.down ℕ)).map_commSq ⟨(η (C := C)).hom.naturality φ⟩))
    simp only [Functor.doldPuppeFunctor_map, Functor.doldPuppeFunctorAdditiveHomotopyEquiv_hom]
    exact hsq.w

@[simp] lemma Functor.doldPuppeFunctorAdditiveHom_app (F : C ⥤ D) [F.Additive]
    (K : ChainComplex C ℕ) :
    F.doldPuppeFunctorAdditiveHom.app K = (F.doldPuppeFunctorAdditiveHomotopyEquiv K).hom := (rfl)

/-- Natural transformation bundling the backward additive comparison
`(F.doldPuppeFunctorAdditiveHomotopyEquiv K).inv` in `K`. -/
def Functor.doldPuppeFunctorAdditiveInv (F : C ⥤ D) [F.Additive] :
    F.mapHomologicalComplex (.down ℕ) ⟶ F.doldPuppeFunctor where
  app K := (F.doldPuppeFunctorAdditiveHomotopyEquiv K).inv
  naturality _ _ φ := by
    have hsq := CommSq.vert_comp
      ((F.mapHomologicalComplex (.down ℕ)).map_commSq ⟨(η (C := C)).inv.naturality φ⟩)
      (CommSq.vert_comp
        ((F.mapHomologicalComplex (.down ℕ)).map_commSq ⟨inclusionN.naturality (Γ.map φ)⟩)
        ⟨(alternatingFaceMapComplexCompMapHomologicalComplexIso F).symm.inv.naturality (Γ.map φ)⟩)
    simp only [Functor.doldPuppeFunctor_map, Functor.doldPuppeFunctorAdditiveHomotopyEquiv_inv]
    exact hsq.w

@[simp] lemma Functor.doldPuppeFunctorAdditiveInv_app (F : C ⥤ D) [F.Additive]
    (K : ChainComplex C ℕ) :
    F.doldPuppeFunctorAdditiveInv.app K = (F.doldPuppeFunctorAdditiveHomotopyEquiv K).inv := (rfl)

@[reassoc (attr := simp)]
lemma Functor.doldPuppeFunctorAdditiveInv_comp_hom (F : C ⥤ D) [F.Additive] :
    F.doldPuppeFunctorAdditiveInv ≫ F.doldPuppeFunctorAdditiveHom =
      𝟙 (F.mapHomologicalComplex (.down ℕ)) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  have hL : (F.doldPuppeFunctorAdditiveInv ≫ F.doldPuppeFunctorAdditiveHom).app K =
      ((F.mapHomologicalComplex (.down ℕ)).map ((η (C := C)).inv.app K) ≫
          (F.mapHomologicalComplex (.down ℕ)).map (inclusionN.app (Γ.obj K)) ≫
          (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app (Γ.obj K)) ≫
        ((alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app (Γ.obj K) ≫
          (F.mapHomologicalComplex (.down ℕ)).map (PInftyToN.app (Γ.obj K)) ≫
          (F.mapHomologicalComplex (.down ℕ)).map ((η (C := C)).hom.app K)) := by
    simp only [NatTrans.comp_app, Functor.doldPuppeFunctorAdditiveInv_app,
      Functor.doldPuppeFunctorAdditiveHom_app, Functor.doldPuppeFunctorAdditiveHomotopyEquiv_inv,
      Functor.doldPuppeFunctorAdditiveHomotopyEquiv_hom]; rfl
  rw [hL, NatTrans.id_app]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp]
  rw [reassoc_of% inclusionN_app_comp_PInftyToN_app, Iso.inv_hom_id_app, Functor.map_id]; rfl

/-- Naturality of `(F.doldPuppeFunctorAdditiveHomotopyEquiv K).hom` in `F`. -/
lemma NatTrans.doldPuppeFunctorAdditiveHomotopyEquiv_hom_naturality {F G : C ⥤ D}
    [F.Additive] [G.Additive] (α : F ⟶ G) (K : ChainComplex C ℕ) :
    ((doldPuppe C D).map α).app K ≫ (G.doldPuppeFunctorAdditiveHomotopyEquiv K).hom =
      (F.doldPuppeFunctorAdditiveHomotopyEquiv K).hom ≫
        (α.mapHomologicalComplex (.down ℕ)).app K := by
  have hsq1 : CommSq ((alternatingFaceMapComplex D).map
        (((SimplicialObject.whiskering C D).map α).app (Γ.obj K)))
      ((alternatingFaceMapComplexCompMapHomologicalComplexIso F).inv.app (Γ.obj K))
      ((alternatingFaceMapComplexCompMapHomologicalComplexIso G).inv.app (Γ.obj K))
      ((α.mapHomologicalComplex (.down ℕ)).app ((alternatingFaceMapComplex C).obj (Γ.obj K))) :=
    ⟨by ext n; simp [alternatingFaceMapComplexCompMapHomologicalComplexIso_inv_app_f]⟩
  have hsq2 := CommSq.vert_comp
    ⟨((α.mapHomologicalComplex (.down ℕ)).naturality (PInftyToN.app (Γ.obj K))).symm⟩
    ⟨((α.mapHomologicalComplex (.down ℕ)).naturality ((η (C := C)).hom.app K)).symm⟩
  simp only [doldPuppe_map_app, Functor.doldPuppeFunctorAdditiveHomotopyEquiv_hom]
  exact (CommSq.vert_comp hsq1 hsq2).w

/-- Naturality of `(F.doldPuppeFunctorAdditiveHomotopyEquiv K).inv` in `F`. -/
lemma NatTrans.doldPuppeFunctorAdditiveHomotopyEquiv_inv_naturality {F G : C ⥤ D}
    [F.Additive] [G.Additive] (α : F ⟶ G) (K : ChainComplex C ℕ) :
    (α.mapHomologicalComplex (.down ℕ)).app K ≫ (G.doldPuppeFunctorAdditiveHomotopyEquiv K).inv =
      (F.doldPuppeFunctorAdditiveHomotopyEquiv K).inv ≫ ((doldPuppe C D).map α).app K := by
  have hsq1 : CommSq
      ((α.mapHomologicalComplex (.down ℕ)).app ((alternatingFaceMapComplex C).obj (Γ.obj K)))
      ((alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app (Γ.obj K))
      ((alternatingFaceMapComplexCompMapHomologicalComplexIso G).hom.app (Γ.obj K))
      ((alternatingFaceMapComplex D).map
        (((SimplicialObject.whiskering C D).map α).app (Γ.obj K))) :=
    ⟨by ext n; simp [alternatingFaceMapComplexCompMapHomologicalComplexIso_hom_app_f]⟩
  have hsq2 := CommSq.vert_comp
    ⟨((α.mapHomologicalComplex (.down ℕ)).naturality (inclusionN.app (Γ.obj K))).symm⟩ hsq1
  have hsq := CommSq.vert_comp
    ⟨((α.mapHomologicalComplex (.down ℕ)).naturality ((η (C := C)).inv.app K)).symm⟩ hsq2
  simp only [doldPuppe_map_app, Functor.doldPuppeFunctorAdditiveHomotopyEquiv_inv]
  exact hsq.w

end CategoryTheory
