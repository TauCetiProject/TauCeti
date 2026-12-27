/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Shift compatibility of natural transformations and of shift functors

A family of shift comparisons satisfies the addition law if it corresponds under a natural
isomorphism to the comparisons of a functor commuting with shifts
(`CategoryTheory.Functor.commShiftIso_add_of_iso`).

For integral shifts, a natural transformation between functors commuting with shifts is
compatible with every shift as soon as it is compatible with the shift by one. Compatibility
is closed under addition by Mathlib's `NatTrans.CommShiftCore.add`; cancellation of a shift
gives compatibility with negative integers. Compatibility of a natural transformation between
functors out of the target of an essentially surjective functor, such as a localization functor,
can be checked after precomposition with that functor
(`TauCeti.natTrans_commShift_of_whiskerLeft`).

In a preadditive category with an additive shift by `ℤ`, each shift functor `⟦n⟧` commutes with
the shifts through the isomorphisms `X⟦a⟧⟦n⟧ ≅ X⟦n⟧⟦a⟧` of `shiftFunctorComm` multiplied by the
sign `(-1)^(a * n)` (`TauCeti.shiftFunctorCommShift`). The sign is a homomorphism in `a`, so the
twisted isomorphisms still satisfy the coherence conditions of `Functor.CommShift`. For this
structure, each comparison of an additive functor commuting with shifts is itself compatible
with shifts (`CategoryTheory.Functor.commShift_commShiftIso_hom`). The image of a triangle by
`⟦n⟧` is isomorphic to its shift by `n` in the category of triangles
(`TauCeti.shiftFunctorMapTriangleIso`), so `⟦n⟧` is a triangulated functor
(`TauCeti.isTriangulated_shiftFunctor`). With `n = -1`, these are used to make the
shifted mapping cocone `(mappingCone φ)⟦-1⟧` of a morphism of cochain complexes commute with the
shifts compatibly with its projection to the source of `φ`.
-/

public section

namespace CategoryTheory.Functor

/-- A family of shift comparisons inherits the addition law from a naturally isomorphic
functor if the isomorphism intertwines the comparisons. -/
lemma commShiftIso_add_of_iso {C D : Type*} [Category* C] [Category* D]
    {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A]
    (G : C ⥤ D) {F : C ⥤ D} [F.CommShift A] (e : F ≅ G)
    (σ : ∀ a : A, shiftFunctor C a ⋙ G ≅ G ⋙ shiftFunctor D a)
    (h : ∀ a X, (F.commShiftIso a).hom.app X ≫ (e.hom.app X)⟦a⟧' =
      e.hom.app (X⟦a⟧) ≫ (σ a).hom.app X) (a b : A) :
    σ (a + b) = CommShift.isoAdd (σ a) (σ b) := by
  let := CommShift.ofIso e A
  have := CommShift.ofIso_compatibility e A
  have he (c : A) : σ c = G.commShiftIso c := by
    ext X
    rw [← cancel_epi (e.hom.app (X⟦c⟧)), ← h]
    exact NatTrans.shift_app_comm e.hom c X
  simp only [he, commShiftIso_add]

end CategoryTheory.Functor

namespace TauCeti

open CategoryTheory CategoryTheory.Functor

open CategoryTheory.NatTrans

variable {C D : Type*} [Category* C] [Category* D]
variable {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A]
variable {F G : C ⥤ D} [F.CommShift A] [G.CommShift A] {τ : F ⟶ G}

/-- Compatibility with shifts by `b` and `a + b` is equivalent to compatibility with shifts
by `b` and `a`. It suffices that the target shift by `b` is faithful; in particular this holds
for group shifts. -/
lemma natTrans_commShiftCore_add_right_iff {a b : A} [(shiftFunctor D b).Faithful] :
    CommShiftCore τ b ∧ CommShiftCore τ (a + b) ↔ CommShiftCore τ b ∧ CommShiftCore τ a := by
  refine ⟨fun ⟨hb, hab⟩ ↦ ⟨hb, ⟨?_⟩⟩, fun ⟨hb, ha⟩ ↦ ⟨hb, ha.add hb⟩⟩
  ext X
  apply (shiftFunctor D b).map_injective
  have h := hab.shift_app_comm τ X
  have hn := (shiftFunctorAdd D a b).inv.naturality (τ.app X)
  dsimp at h hn ⊢
  simpa only [Functor.commShiftIso_add, Functor.CommShift.isoAdd_hom_app, Category.assoc, ← hn,
    ← τ.naturality_assoc, ← hb.shift_app_comm_assoc, ← Functor.map_comp_assoc, cancel_epi,
    cancel_mono, Functor.comp_obj] using h

/-- A natural transformation is compatible with all integral shifts if and only if it is
compatible with the shift by one. -/
lemma natTrans_commShift_iff_one {F G : C ⥤ D} [HasShift C ℤ] [HasShift D ℤ]
    [F.CommShift ℤ] [G.CommShift ℤ] {τ : F ⟶ G} :
    CommShift τ ℤ ↔ CommShiftCore τ (1 : ℤ) := by
  refine ⟨fun h ↦ ⟨h.shift_comm 1⟩, fun h ↦ CommShift.of_core fun n ↦ ?_⟩
  have hneg : CommShiftCore τ (-1 : ℤ) :=
    (natTrans_commShiftCore_add_right_iff.mp ⟨h, by simpa using CommShiftCore.zero (τ := τ) ℤ⟩).2
  induction n using Int.induction_on with
  | zero => exact CommShiftCore.zero ℤ
  | succ n ih => exact ih.add h
  | pred n ih => simpa only [sub_eq_add_neg] using ih.add hneg

/-- A natural transformation between functors out of the target of an essentially surjective
functor `L` is compatible with the shifts as soon as its precomposition with `L` is. This applies
to localization functors. -/
lemma natTrans_commShift_of_whiskerLeft {E : Type*} [Category* E] [HasShift E A] (L : C ⥤ D)
    [L.EssSurj] [L.CommShift A] {G₁ G₂ : D ⥤ E} [G₁.CommShift A] [G₂.CommShift A]
    {σ : G₁ ⟶ G₂} [CommShift (Functor.whiskerLeft L σ) A] : CommShift σ A where
  shift_comm a := by
    have hL (X : C) : ((G₁.commShiftIso a).hom ≫ Functor.whiskerRight σ _).app (L.obj X) =
        (Functor.whiskerLeft _ σ ≫ (G₂.commShiftIso a).hom).app (L.obj X) := by
      have h := shift_app_comm (Functor.whiskerLeft L σ) a X
      simp only [Functor.whiskerLeft_app, Functor.commShiftIso_comp_hom_app, Category.assoc] at h
      rw [← σ.naturality_assoc] at h
      simpa using (cancel_epi _).1 h
    ext Y
    rw [← cancel_epi ((shiftFunctor D a ⋙ G₁).map (L.objObjPreimageIso Y).hom),
      NatTrans.naturality, NatTrans.naturality, hL]

section ShiftFunctor

variable (C : Type*) [Category* C]

/-- The isomorphism `X⟦a + b⟧⟦n⟧ ≅ X⟦n⟧⟦a + b⟧` is obtained from those for `a` and `b`. -/
lemma shiftFunctorComm_hom_app_add {M : Type*} [AddCommMonoid M] [HasShift C M] (a b n : M)
    (X : C) :
    (shiftFunctorComm C (a + b) n).hom.app X =
      ((shiftFunctorAdd C a b).hom.app X)⟦n⟧' ≫ (shiftFunctorComm C b n).hom.app (X⟦a⟧) ≫
        ((shiftFunctorComm C a n).hom.app X)⟦b⟧' ≫ (shiftFunctorAdd C a b).inv.app (X⟦n⟧) := by
  simp only [← shiftFunctorComm_symm C n, Iso.symm_hom]
  rw [← cancel_epi ((shiftFunctorComm C n (a + b)).hom.app X), Iso.hom_inv_id_app,
    shiftFunctorComm_hom_app_comp_shift_shiftFunctorAdd_hom_app_assoc]
  simp [← Functor.map_comp_assoc]

variable [Preadditive C] [HasShift C ℤ] [∀ a : ℤ, (shiftFunctor C a).Additive]

/-- The shift functor `⟦n⟧` commutes with the shifts through the isomorphisms
`X⟦a⟧⟦n⟧ ≅ X⟦n⟧⟦a⟧` of `shiftFunctorComm` multiplied by the sign `(-1)^(a * n)`. This is not an
instance: without the sign, `shiftFunctorComm` gives another such structure. -/
@[instance_reducible]
noncomputable def shiftFunctorCommShift (n : ℤ) : (shiftFunctor C n).CommShift ℤ where
  commShiftIso a := (a * n).negOnePow • shiftFunctorComm C a n
  commShiftIso_zero := by
    ext X
    simp [shiftFunctorZero_inv_app_shift, ← Functor.map_comp_assoc, ← shiftFunctorComm_symm C n 0]
  commShiftIso_add a b := by
    ext X
    simp [shiftFunctorComm_hom_app_add, mul_add, Int.negOnePow_add, smul_smul, mul_comm,
      Functor.map_units_smul, Linear.comp_units_smul, Linear.units_smul_comp]

lemma shiftFunctorCommShift_commShiftIso_hom_app (n a : ℤ) (X : C) :
    letI := shiftFunctorCommShift C n
    ((shiftFunctor C n).commShiftIso a).hom.app X =
      (a * n).negOnePow • (shiftFunctorComm C a n).hom.app X :=
  (rfl)

attribute [local instance] shiftFunctorCommShift in
/-- For an additive functor commuting with shifts, each comparison is compatible with
the signed shift structures `TauCeti.shiftFunctorCommShift` on source and target. -/
lemma _root_.CategoryTheory.Functor.commShift_commShiftIso_hom {C D : Type*}
    [Category* C] [Category* D] [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ a : ℤ, (shiftFunctor C a).Additive] [∀ a : ℤ, (shiftFunctor D a).Additive]
    (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] (m : ℤ) :
    NatTrans.CommShift (F.commShiftIso m).hom ℤ := by
  constructor
  intro n
  ext X
  simp [commShiftIso_comp_hom_app, shiftFunctorCommShift_commShiftIso_hom_app,
    map_shiftFunctorComm_hom_app, ← Functor.map_comp]

open Pretriangulated in
/-- With the commutation with the shifts `TauCeti.shiftFunctorCommShift`, the image of a
triangle by `⟦n⟧` is isomorphic to its shift `Triangle.shiftFunctor C n`, in which the three
morphisms carry the sign `(-1)^n`. The isomorphism is the identity on the first and third objects
and `(-1)^n` on the second. -/
noncomputable def shiftFunctorMapTriangleIso (n : ℤ) (T : Triangle C) :
    letI := shiftFunctorCommShift C n
    (shiftFunctor C n).mapTriangle.obj T ≅ (Triangle.shiftFunctor C n).obj T :=
  letI := shiftFunctorCommShift C n
  -- The triangles are given explicitly so that the morphisms agree up to reducible unfolding.
  Triangle.isoMk
    (Triangle.mk (T.mor₁⟦n⟧') (T.mor₂⟦n⟧')
      (T.mor₃⟦n⟧' ≫ ((shiftFunctor C n).commShiftIso 1).hom.app T.obj₁))
    (Triangle.mk (n.negOnePow • T.mor₁⟦n⟧') (n.negOnePow • T.mor₂⟦n⟧')
      (n.negOnePow • T.mor₃⟦n⟧' ≫ (shiftFunctorComm C 1 n).hom.app T.obj₁))
    (Iso.refl _) (n.negOnePow • Iso.refl _) (Iso.refl _) (by simp [Preadditive.smul_iso_hom])
    (by simp [Preadditive.smul_iso_hom, smul_smul])
    (by simp [shiftFunctorCommShift_commShiftIso_hom_app])

section MapTriangle

open Limits Pretriangulated

@[simp]
lemma shiftFunctorMapTriangleIso_hom_hom₁ (n : ℤ) (T : Triangle C) :
    (shiftFunctorMapTriangleIso C n T).hom.hom₁ = 𝟙 _ :=
  (rfl)

@[simp]
lemma shiftFunctorMapTriangleIso_hom_hom₂ (n : ℤ) (T : Triangle C) :
    (shiftFunctorMapTriangleIso C n T).hom.hom₂ = n.negOnePow • 𝟙 _ :=
  (rfl)

@[simp]
lemma shiftFunctorMapTriangleIso_hom_hom₃ (n : ℤ) (T : Triangle C) :
    (shiftFunctorMapTriangleIso C n T).hom.hom₃ = 𝟙 _ :=
  (rfl)

@[simp]
lemma shiftFunctorMapTriangleIso_inv_hom₁ (n : ℤ) (T : Triangle C) :
    (shiftFunctorMapTriangleIso C n T).inv.hom₁ = 𝟙 _ :=
  (rfl)

@[simp]
lemma shiftFunctorMapTriangleIso_inv_hom₂ (n : ℤ) (T : Triangle C) :
    (shiftFunctorMapTriangleIso C n T).inv.hom₂ = n.negOnePow • 𝟙 _ := by
  simp only [shiftFunctorMapTriangleIso, Triangle.isoMk_inv, Triangle.homMk_hom₂,
    Preadditive.smul_iso_inv, Int.units_inv_eq_self, Iso.refl_inv]
  -- Both sides are now `n.negOnePow • 𝟙 (T.obj₂⟦n⟧)`; they differ only in how the object
  -- `T.obj₂⟦n⟧` is written in the type of the scalar action, which `simp` cannot rewrite.
  rfl

@[simp]
lemma shiftFunctorMapTriangleIso_inv_hom₃ (n : ℤ) (T : Triangle C) :
    (shiftFunctorMapTriangleIso C n T).inv.hom₃ = 𝟙 _ :=
  (rfl)

/-- With the commutation with the shifts `TauCeti.shiftFunctorCommShift`, the shift functor `⟦n⟧`
of a pretriangulated category is triangulated. -/
lemma isTriangulated_shiftFunctor [HasZeroObject C] [Pretriangulated C] (n : ℤ) :
    letI := shiftFunctorCommShift C n
    (shiftFunctor C n).IsTriangulated :=
  letI := shiftFunctorCommShift C n
  { map_distinguished := fun T hT ↦ isomorphic_distinguished _ (Triangle.shift_distinguished T hT n)
      _ (shiftFunctorMapTriangleIso C n T) }

end MapTriangle

end ShiftFunctor

end TauCeti
