/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.LiftingGerbe.Restrict

/-!
# Local existence and local uniqueness of lifts of a torsor

Let `φ : B ⟶ D` be a homomorphism of sheaves of groups and `P` a `D`-torsor. Lifts of `P` through
`φ` exist locally, because `P` is locally trivial. If `φ` is locally surjective, two lifts of `P`
are locally isomorphic: where both have sections, the sections can be chosen locally to have the
same image in `P`. These are the two local conditions making the groupoids of lifts over the slice
sites a gerbe. Neither uses commutativity of `B`.

## Main results

* `Torsor.LiftingFiber.exists_mem_forall_exists_app_eq`: two lifts through a locally surjective
  homomorphism have, on a covering sieve of every object, sections with the same image in `P`.
* `Torsor.LiftingFiber.exists_mem_forall_nonempty`: a torsor on the slice site over `U` has lifts
  over the arrows of a covering sieve of `U`.
* `Torsor.LiftingFiber.exists_mem_forall_nonempty_iso`: two lifts on the slice site over `U` through
  a locally surjective homomorphism have isomorphic restrictions along the arrows of a covering
  sieve of `U`.

## References

J. S. Milne, *Étale Cohomology*, IV §2, p. 9, and J. Giraud, *Cohomologie non abélienne*,
Chapitre IV, for the gerbe of lifts.
-/

public noncomputable section

open CategoryTheory Opposite

universe w v u

namespace CategoryTheory.Sheaf.Torsor.LiftingFiber

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Site

variable [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {B D : Sheaf J GrpCat.{w}} {φ : B ⟶ D} {P : Torsor D}

/-- Two lifts of `P` through a locally surjective homomorphism have, on the arrows of a covering
sieve of every object, sections with the same image in `P`. -/
theorem exists_mem_forall_exists_app_eq [Sheaf.IsLocallySurjective φ] (L M : LiftingFiber φ P)
    (X : C) : ∃ S ∈ J X, ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f →
      ∃ (q : L.left.sheaf.obj.obj (op Y)) (r : M.left.sheaf.obj.obj (op Y)),
        L.hom.hom.hom.app (op Y) ((L.left.toMap φ).hom.app (op Y) q) =
          M.hom.hom.hom.app (op Y) ((M.left.toMap φ).hom.app (op Y) r) := by
  -- The sections of the product torsor `T` are the pairs of sections of the two lifts.
  let T := L.left.prod M.left
  have hT (Y : C) (f : Y ⟶ X)
      (hf : Sieve.ofObjects (fun V : {V : C // Nonempty (T.sheaf.obj.obj (op V))} ↦ V.val) X f) :
      Nonempty (L.left.sheaf.obj.obj (op Y) × M.left.sheaf.obj.obj (op Y)) := by
    obtain ⟨⟨V, ⟨z⟩⟩, ⟨a⟩⟩ := hf
    exact ⟨T.sheaf.obj.map a.op z⟩
  let x (Y : C) (f : Y ⟶ X) hf := (hT Y f hf).some
  let α {Y : Cᵒᵖ} (q : L.left.sheaf.obj.obj Y) : P.sheaf.obj.obj Y :=
    L.hom.hom.hom.app Y ((L.left.toMap φ).hom.app Y q)
  let β {Y : Cᵒᵖ} (r : M.left.sheaf.obj.obj Y) : P.sheaf.obj.obj Y :=
    M.hom.hom.hom.app Y ((M.left.toMap φ).hom.app Y r)
  -- The images of the two sections differ by a section of `D`, which lifts locally to `B`.
  refine ⟨Sieve.bind _ fun Y f hf ↦
    Presheaf.imageSieve φ.hom (P.difference (α (x Y f hf).1) (β (x Y f hf).2)),
    J.bind_covering (T.coversTop X) fun Y f hf ↦ Presheaf.imageSieve_mem J φ.hom _, ?_⟩
  rintro Z _ ⟨Y, g, f, hf, ⟨b, hb⟩, rfl⟩
  refine ⟨L.left.sheaf.obj.map g.op (x Y f hf).1, b • M.left.sheaf.obj.map g.op (x Y f hf).2, ?_⟩
  have hα : α (L.left.sheaf.obj.map g.op (x Y f hf).1) = P.sheaf.obj.map g.op (α (x Y f hf).1) :=
    NatTrans.naturality_apply (L.left.toMap φ ≫ L.hom.hom).hom g.op _
  have hβ : β (M.left.sheaf.obj.map g.op (x Y f hf).2) = P.sheaf.obj.map g.op (β (x Y f hf).2) :=
    NatTrans.naturality_apply (M.left.toMap φ ≫ M.hom.hom).hom g.op _
  have hb' (r : M.left.sheaf.obj.obj (op Z)) : β (b • r) = φ.hom.app (op Z) b • β r :=
    (congrArg (M.hom.hom.hom.app (op Z)) (M.left.toMap_smul φ b r)).trans
      (M.hom.map_smul (op Z) _ _)
  refine hα.trans (Eq.trans ?_ (hb' _).symm)
  rw [hβ, hb, ← P.map_smul, P.difference_smul]

end Site

section Slice

variable {U : C} {B D : Sheaf (J.over U) GrpCat.{w}} (φ : B ⟶ D) {P : Torsor D}

/-- A section of a presheaf on `Over U` over an object `Z` receiving a map from `f : V ⟶ U`
restricts to a compatible family of sections over `Over V`. -/
private def sectionsOfHom (F : (Over U)ᵒᵖ ⥤ Type w) {V : C} {f : V ⟶ U} {Z : Over U}
    (e : Over.mk f ⟶ Z) (x : F.obj (op Z)) : ((Over.map f).op ⋙ F).sections where
  val X := F.map ((Over.homMk X.unop.hom : (Over.map f).obj X.unop ⟶ Over.mk f) ≫ e).op x
  property {X Y} g := by
    dsimp only [Functor.comp_map, Functor.op_map]
    rw [← Functor.map_comp_apply, ← op_comp]
    congr 3
    ext
    simp

variable [∀ V, HasWeakSheafify (J.over V) (Type w)]
  [∀ V, (J.over V).WEqualsLocallyBijective (Type w)]

variable (P) in
/-- A torsor on the slice site over `U` has lifts over the arrows of a covering sieve of `U`, for
every homomorphism `φ`. -/
theorem exists_mem_forall_nonempty : ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
    Nonempty (LiftingFiber
      (((Over.map f).sheafPushforwardContinuous GrpCat.{w} (J.over V) (J.over U)).map φ)
      (P.restrict (J.over V) (Over.map f))) := by
  refine ⟨_, (J.mem_over_iff _).mp (P.coversTop (Over.mk (𝟙 U))), fun V f hf ↦ ?_⟩
  obtain ⟨⟨Z, ⟨p⟩⟩, ⟨e⟩⟩ := (Sieve.overEquiv_iff _ _).mp hf
  exact nonempty_of_sections_nonempty _ ⟨_, (sectionsOfHom P.sheaf.obj
    ((Over.homMk (𝟙 V) : Over.mk f ⟶ Over.mk (f ≫ 𝟙 U)) ≫ e) p).property⟩

variable {φ} in
/-- Two lifts of a torsor on the slice site over `U` through a locally surjective homomorphism have
isomorphic restrictions along the arrows of a covering sieve of `U`. -/
theorem exists_mem_forall_nonempty_iso [Sheaf.IsLocallySurjective φ] (L M : LiftingFiber φ P) :
    ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      Nonempty ((restrict (J.over V) (Over.map f) φ P).obj L ≅
        (restrict (J.over V) (Over.map f) φ P).obj M) := by
  obtain ⟨S, hS, h⟩ := exists_mem_forall_exists_app_eq L M (Over.mk (𝟙 U))
  refine ⟨_, (J.mem_over_iff _).mp hS, fun V f hf ↦ ?_⟩
  obtain ⟨q, r, hqr⟩ := h _ ((Sieve.overEquiv_iff _ _).mp hf)
  let e : Over.mk f ⟶ Over.mk (f ≫ 𝟙 U) := Over.homMk (𝟙 V)
  obtain ⟨k, -⟩ := exists_hom_app_eq (L := (restrict (J.over V) (Over.map f) φ P).obj L)
    (M := (restrict (J.over V) (Over.map f) φ P).obj M)
    (sectionsOfHom L.left.sheaf.obj e q) (sectionsOfHom M.left.sheaf.obj e r) fun X ↦
      (restrict_obj_hom_app_toMap _ _ L X _).trans <|
      (NatTrans.naturality_apply (L.left.toMap φ ≫ L.hom.hom).hom _ q).trans <|
      (congrArg (P.sheaf.obj.map _) hqr).trans <|
      (NatTrans.naturality_apply (M.left.toMap φ ≫ M.hom.hom).hom _ r).symm.trans
      (restrict_obj_hom_app_toMap _ _ M X _).symm
  exact ⟨asIso k⟩

end Slice

end CategoryTheory.Sheaf.Torsor.LiftingFiber
