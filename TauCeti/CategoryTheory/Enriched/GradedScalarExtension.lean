/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars.Comp

/-!
# Coherent extension of graded scalars in enrichment

The unit and composition isomorphisms for scalar extension respect the strong symmetric
monoidal structure on graded modules. Their components act on whole Hom objects when
transporting enrichment. A cell viewed as a map out of the tensor unit is transported
by the unit comparison, so its degree-zero representative is the original cell tensored
with the new scalar unit.

## References

* S. Eilenberg and G. M. Kelly, *Closed Categories*, Ch. III §3, pp. 519–520,
  in particular equations (3.7) and (3.8).
* The Stacks Project, Algebra, Tags 00CX, 00D0 and 05G3.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe uk u v

namespace TauCeti.GradedModuleCat

section Identity

variable {k : Type uk} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]

/-- The identity comparison for graded scalar extension is monoidal. -/
instance extendScalarsIdIso_isMonoidal :
    (extendScalarsIdIso.{u} 𝒜).hom.IsMonoidal where
  unit := by
    apply hom_ext
    apply LinearMap.ext
    intro a
    simp only [hom_comp, LinearMap.comp_apply, extendScalars_ε]
    change ((extendScalarsIdIso.{u} 𝒜).hom.app _).hom
      ((extendScalarsUnitIso (𝒜 := 𝒜) (ℬ := 𝒜) (fun {_ _} ha ↦ ha)).inv.hom (a : A)) = a
    rw [extendScalarsUnitIso_inv_apply, extendScalarsIdIso_hom_app_tmul]
    exact mul_one (a : A)
  tensor M N := by
    rw [← cancel_epi (δ (extendScalars (fun {_ _} ha ↦ ha)) M N)]
    apply extendScalars_tensorObj_hom_ext
    intro m n
    simp only [Functor.id_obj, extendScalars_δ, extendScalars_μ, Iso.hom_inv_id_assoc,
      extendScalarsIdIso_hom_app_tmul, one_smul, id_μ, Category.comp_id, hom_comp, LinearMap.coe_comp,
      Function.comp_apply, extendScalarsTensorIso_hom_tmul]
    erw [tensorHom_tmul, extendScalarsIdIso_hom_app_tmul, extendScalarsIdIso_hom_app_tmul]
    simp

end Identity

section GradingTowers

variable {k : Type uk} [CommRing k] {A B C : Type u}
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C]
  [Algebra A B] [Algebra B C] [Algebra A C]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} {𝒞 : ℤ → Submodule k C}

/-- A composite of degree-preserving algebra maps is degree-preserving. -/
theorem algebraMap_mem_piece_trans [IsScalarTower A B C]
    (hAB : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)
    (hBC : ∀ ⦃i : ℤ⦄ ⦃b : B⦄, b ∈ ℬ i → algebraMap B C b ∈ 𝒞 i)
    {i : ℤ} {a : A} (ha : a ∈ 𝒜 i) :
    algebraMap A C a ∈ 𝒞 i := by
  rw [IsScalarTower.algebraMap_apply A B C]
  exact hBC (hAB ha)

end GradingTowers

section Composition

variable {k : Type uk} [CommRing k] {A B C : Type u}
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C]
  [Algebra A B] [Algebra B C] [Algebra A C]
  [IsScalarTower k A B] [IsScalarTower k B C] [IsScalarTower A B C]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} {𝒞 : ℤ → Submodule k C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  (hAB : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)
  (hBC : ∀ ⦃i : ℤ⦄ ⦃b : B⦄, b ∈ ℬ i → algebraMap B C b ∈ 𝒞 i)

/-- The comparison between successive and direct graded scalar extension is monoidal. -/
instance extendScalarsCompIso_isMonoidal :
    (extendScalarsCompIso.{u} hAB hBC).hom.IsMonoidal where
  unit := by
    let : IsScalarTower k A C := IsScalarTower.to₁₂₄ k A B C
    apply hom_ext
    apply LinearMap.ext
    intro c
    simp only [Functor.LaxMonoidal.comp_ε, hom_comp, LinearMap.comp_apply, extendScalars_ε]
    erw [extendScalarsUnitIso_inv_apply hBC (c : C), extendScalars_map_tmul,
      extendScalarsUnitIso_inv_apply hAB (1 : B), extendScalarsCompIso_hom_app_tmul,
      extendScalarsUnitIso_inv_apply]
    rw [one_smul]
  tensor M N := by
    let : IsScalarTower k A C := IsScalarTower.to₁₂₄ k A B C
    rw [← cancel_epi (δ (extendScalars hAB ⋙ extendScalars hBC) M N)]
    apply extendScalars_hom_ext hBC
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b z =>
      induction z using TensorProduct.inductionOn with
      | tmul m n =>
        simp only [Functor.comp_obj, comp_δ, extendScalars_δ, comp_μ, extendScalars_μ,
          Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_map_assoc,
          extendScalarsCompIso_hom_app_tmul, hom_comp, LinearMap.coe_comp, Function.comp_apply,
          extendScalars_map_tmul, extendScalarsTensorIso_hom_tmul]
        erw [extendScalarsTensorIso_hom_tmul, tensorHom_tmul,
          extendScalarsCompIso_hom_app_tmul, extendScalarsCompIso_hom_app_tmul,
          extendScalarsTensorIso_inv_tmul]
        simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

end Composition

section UnitLaws

variable {k : Type uk} [CommRing k] {A B : Type u} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  (hAB : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)

/-- Inserting the identity extension before scalar extension agrees with the left unitor. -/
theorem extendScalarsCompIso_leftUnitor :
    (extendScalarsCompIso.{u} (fun {_ _} ha ↦ ha) hAB).hom =
      Functor.whiskerRight (extendScalarsIdIso.{u} 𝒜).hom (extendScalars hAB) ≫
        (extendScalars hAB).leftUnitor.hom := by
  ext : 1
  funext M
  apply extendScalars_hom_ext hAB
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a m =>
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
      extendScalarsCompIso_hom_app_tmul]
    erw [extendScalars_map_tmul, extendScalarsIdIso_hom_app_tmul]
    exact TensorProduct.smul_tmul (R := A) a (1 : B) m
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

/-- Inserting the identity extension after scalar extension agrees with the right unitor. -/
theorem extendScalarsCompIso_rightUnitor :
    (extendScalarsCompIso.{u} hAB (fun {_ _} ha ↦ ha)).hom =
      Functor.whiskerLeft (extendScalars.{u} hAB) (extendScalarsIdIso.{u} ℬ).hom ≫
        (extendScalars hAB).rightUnitor.hom := by
  ext : 1
  funext M
  apply extendScalars_hom_ext (𝒜 := ℬ) (ℬ := ℬ) (fun {_ _} ha ↦ ha)
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b m =>
    simp [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, smul_eq_mul]
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

end UnitLaws

section Associativity

variable {k : Type uk} [CommRing k] {A B C D : Type u}
  [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]
  [Algebra A B] [Algebra B C] [Algebra C D] [Algebra A C] [Algebra B D] [Algebra A D]
  [IsScalarTower k A B] [IsScalarTower k B C] [IsScalarTower k C D]
  [IsScalarTower A B C] [IsScalarTower B C D] [IsScalarTower A C D]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  {𝒞 : ℤ → Submodule k C} {𝒟 : ℤ → Submodule k D}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞] [GradedAlgebra 𝒟]
  (hAB : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)
  (hBC : ∀ ⦃i : ℤ⦄ ⦃b : B⦄, b ∈ ℬ i → algebraMap B C b ∈ 𝒞 i)
  (hCD : ∀ ⦃i : ℤ⦄ ⦃c : C⦄, c ∈ 𝒞 i → algebraMap C D c ∈ 𝒟 i)

/-- Reassociating three successive graded scalar extensions preserves the comparison with
extension along the composite. -/
theorem extendScalarsCompIso_associativity :
    let _ : IsScalarTower k A C := IsScalarTower.to₁₂₄ k A B C
    let _ : IsScalarTower k B D := IsScalarTower.to₁₂₄ k B C D
    let _ : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply A C D, IsScalarTower.algebraMap_apply B C D,
        IsScalarTower.algebraMap_apply A B C]
    Functor.whiskerRight (extendScalarsCompIso.{u} hAB hBC).hom (extendScalars hCD) ≫
      (extendScalarsCompIso.{u} (fun _ _ ha ↦ algebraMap_mem_piece_trans hAB hBC ha) hCD).hom =
    (Functor.associator (extendScalars.{u} hAB) (extendScalars hBC) (extendScalars hCD)).hom ≫
      Functor.whiskerLeft (extendScalars.{u} hAB) (extendScalarsCompIso.{u} hBC hCD).hom ≫
      (extendScalarsCompIso.{u} hAB (fun _ _ hb ↦ algebraMap_mem_piece_trans hBC hCD hb)).hom := by
  intro _ _ _
  ext : 1
  funext M
  apply extendScalars_hom_ext hCD
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul c z =>
    induction z using TensorProduct.inductionOn with
    | tmul b m =>
      simp [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.associator_hom_app, hom_comp, LinearMap.comp_apply, smul_assoc]
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

end Associativity

section TransportElements

variable {k : Type uk} [CommRing k] {A B : Type u} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  (hAB : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)

/-- Change coefficients of a degree-zero representative, expressed as a map from the
tensor unit. -/
def extendScalarsElement {M : GradedModuleCat.{u} 𝒜}
    (t : 𝟙_ (GradedModuleCat.{u} 𝒜) ⟶ M) :
    𝟙_ (GradedModuleCat.{u} ℬ) ⟶ (extendScalars hAB).obj M :=
  ε (extendScalars hAB) ≫ (extendScalars hAB).map t

/-- The changed representative sends a coefficient to that coefficient tensored with the
value of the original representative at the old unit. -/
theorem extendScalarsElement_apply {M : GradedModuleCat.{u} 𝒜}
    (t : 𝟙_ (GradedModuleCat.{u} 𝒜) ⟶ M) (b : B) :
    (extendScalarsElement hAB t).hom b = b ⊗ₜ[A] t.hom (1 : A) := by
  simp only [extendScalarsElement, hom_comp, LinearMap.comp_apply, extendScalars_ε,
    extendScalarsUnitIso_inv_apply]
  exact extendScalars_map_tmul hAB t b (1 : A)

/-- Transport a supplied whole-Hom binary operation using the tensor comparison
of graded scalar extension. -/
def extendScalarsBinary {M N P : GradedModuleCat.{u} 𝒜} (t : M ⊗ N ⟶ P) :
    (extendScalars hAB).obj M ⊗ (extendScalars hAB).obj N ⟶ (extendScalars hAB).obj P :=
  μ (extendScalars hAB) M N ≫ (extendScalars hAB).map t

/-- A transported binary operation multiplies its coefficients on balanced pure tensors. -/
theorem extendScalarsBinary_tmul {M N P : GradedModuleCat.{u} 𝒜} (t : M ⊗ N ⟶ P)
    (b b' : B) (m : M) (n : N) :
    (extendScalarsBinary hAB t).hom ((b ⊗ₜ[A] m) ⊗ₜ[B] (b' ⊗ₜ[A] n)) =
      (b * b') ⊗ₜ[A] t.hom (m ⊗ₜ[A] n) := by
  simp only [extendScalarsBinary, hom_comp, LinearMap.comp_apply, extendScalars_μ,
    extendScalarsTensorIso_inv_tmul]
  exact extendScalars_map_tmul hAB t (b * b') (m ⊗ₜ[A] n)

/-- Transporting a binary operation and then a unary operation agrees with transporting
their composite as a binary operation. -/
theorem extendScalarsBinary_comp {M N P Q : GradedModuleCat.{u} 𝒜}
    (t : M ⊗ N ⟶ P) (s : P ⟶ Q) :
    extendScalarsBinary hAB t ≫ (extendScalars hAB).map s =
      extendScalarsBinary hAB (t ≫ s) := by
  simp only [extendScalarsBinary, Functor.map_comp, Category.assoc]

end TransportElements

section EnrichedTransport

universe uV uW wV wW

variable {V : Type uV} {W : Type uW} [Category.{wV} V] [Category.{wW} W]
  [MonoidalCategory V] [MonoidalCategory W]
  {F G : V ⥤ W} [F.LaxMonoidal] [G.LaxMonoidal]
  {X : Type v} [EnrichedCategory V X]

/-- The component of a monoidal comparison acts on the entire enriched Hom. -/
private def transportEnrichedHom (α : F ⟶ G) [α.IsMonoidal] :
    EnrichedFunctor W (TransportEnrichment F X) (TransportEnrichment G X) where
  obj x := x
  map x y := α.app ((show X from x) ⟶[V] (show X from y))
  map_id x := by
    change (ε F ≫ F.map (eId V (show X from x))) ≫ _ =
      ε G ≫ G.map (eId V (show X from x))
    rw [Category.assoc, α.naturality, NatTrans.IsMonoidal.unit_assoc]
  map_comp x y z := by
    change (μ F _ _ ≫ F.map (eComp V (show X from x) (show X from y) (show X from z))) ≫ _ =
      _ ≫ μ G _ _ ≫ G.map (eComp V (show X from x) (show X from y) (show X from z))
    rw [Category.assoc, α.naturality, NatTrans.IsMonoidal.tensor_assoc]

end EnrichedTransport

section ReindexTransport

universe uV uW uZ wV wW wZ

variable {V : Type uV} {W : Type uW} {Z : Type uZ}
  [Category.{wV} V] [Category.{wW} W] [Category.{wZ} Z]
  [MonoidalCategory V] [MonoidalCategory W] [MonoidalCategory Z]
  {X : Type v} [EnrichedCategory V X]

open scoped Functor in
/-- Transport along the identity functor has the original enriched operations. -/
private def transportEnrichedId :
    EnrichedFunctor V (TransportEnrichment (𝟭 V) X) X where
  obj x := x
  map _ _ := 𝟙 _
  map_id x := by
    change (ε (𝟭 V) ≫ (𝟭 V).map (eId V (show X from x))) ≫ 𝟙 _ = eId V (show X from x)
    simp
  map_comp x y z := by
    change (μ (𝟭 V) _ _ ≫ (𝟭 V).map
      (eComp V (show X from x) (show X from y) (show X from z))) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V (show X from x) (show X from y) (show X from z)
    simp

/-- Insert identity transport on the original enrichment. -/
private def transportEnrichedIdInv :
    EnrichedFunctor V X (TransportEnrichment (𝟭 V) X) where
  obj x := x
  map _ _ := 𝟙 _
  map_id x := by
    change eId V x ≫ 𝟙 _ = ε (𝟭 V) ≫ (𝟭 V).map (eId V x)
    simp
  map_comp x y z := by
    change eComp V x y z ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (𝟭 V) _ _ ≫ (𝟭 V).map (eComp V x y z)
    simp

variable (F : V ⥤ W) (G : W ⥤ Z) [F.LaxMonoidal] [G.LaxMonoidal]

private theorem transportEnrichedComp_id (x : X) :
    eId (C := TransportEnrichment (F ⋙ G) X) Z x =
      eId (C := TransportEnrichment G (TransportEnrichment F X)) Z x := by
  change ε (F ⋙ G) ≫ G.map (F.map (eId V x)) =
    ε G ≫ G.map (ε F ≫ F.map (eId V x))
  simp only [comp_ε, Functor.map_comp, Category.assoc]

private theorem transportEnrichedComp_comp (x y z : X) :
    eComp (C := TransportEnrichment (F ⋙ G) X) Z x y z =
      eComp (C := TransportEnrichment G (TransportEnrichment F X)) Z x y z := by
  change μ (F ⋙ G) _ _ ≫ G.map (F.map (eComp V x y z)) =
    μ G _ _ ≫ G.map (μ F _ _ ≫ F.map (eComp V x y z))
  simp only [comp_μ, Functor.map_comp, Category.assoc]

/-- Pass from transport along a composite to two successive transports. -/
private def transportEnrichedComp :
    EnrichedFunctor Z (TransportEnrichment (F ⋙ G) X)
      (TransportEnrichment G (TransportEnrichment F X)) where
  obj x := x
  map _ _ := 𝟙 _
  map_id x := by
    rw [Category.comp_id]
    exact transportEnrichedComp_id F G (show X from x)
  map_comp x y z := by
    change eComp (C := TransportEnrichment (F ⋙ G) X) Z x y z ≫ 𝟙 _ =
      (𝟙 (G.obj (F.obj ((show X from x) ⟶[V] (show X from y)))) ⊗ₘ
        𝟙 (G.obj (F.obj ((show X from y) ⟶[V] (show X from z))))) ≫
        eComp (C := TransportEnrichment G (TransportEnrichment F X)) Z x y z
    simpa only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp] using
      transportEnrichedComp_comp F G (show X from x) y z

/-- Pass from two successive transports to transport along the composite. -/
private def transportEnrichedCompInv :
    EnrichedFunctor Z (TransportEnrichment G (TransportEnrichment F X))
      (TransportEnrichment (F ⋙ G) X) where
  obj x := x
  map _ _ := 𝟙 _
  map_id x := by
    rw [Category.comp_id]
    exact (transportEnrichedComp_id F G (show X from x)).symm
  map_comp x y z := by
    change eComp (C := TransportEnrichment G (TransportEnrichment F X)) Z x y z ≫ 𝟙 _ =
      (𝟙 (G.obj (F.obj ((show X from x) ⟶[V] (show X from y)))) ⊗ₘ
        𝟙 (G.obj (F.obj ((show X from y) ⟶[V] (show X from z))))) ≫
        eComp (C := TransportEnrichment (F ⋙ G) X) Z x y z
    simpa only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp] using
      (transportEnrichedComp_comp F G (show X from x) y z).symm

end ReindexTransport

section EnrichedIdentity

variable {k : Type uk} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
  (X : Type v) [EnrichedCategory (GradedModuleCat.{u} 𝒜) X]

/-- Identify the enrichment changed along the identity graded ring map with the original. -/
@[expose]
def extendScalarsIdEnrichedHom : EnrichedFunctor (GradedModuleCat.{u} 𝒜)
    (TransportEnrichment (extendScalars.{u} (𝒜 := 𝒜) (ℬ := 𝒜) (fun {_ _} ha ↦ ha)) X) X :=
  { obj := fun x ↦ x
    map := fun x y ↦ (extendScalarsIdIso.{u} 𝒜).hom.app
      ((show X from x) ⟶[GradedModuleCat.{u} 𝒜] (show X from y))
    map_id := by
      intro x
      let compare := EnrichedFunctor.comp (GradedModuleCat.{u} 𝒜)
        (transportEnrichedHom (X := X) (extendScalarsIdIso.{u} 𝒜).hom) transportEnrichedId
      have h := compare.map_id x
      dsimp only [compare, EnrichedFunctor.comp, transportEnrichedHom, transportEnrichedId] at h
      simpa only [Category.comp_id] using h
    map_comp := by
      intro x y z
      let compare := EnrichedFunctor.comp (GradedModuleCat.{u} 𝒜)
        (transportEnrichedHom (X := X) (extendScalarsIdIso.{u} 𝒜).hom) transportEnrichedId
      have h := compare.map_comp x y z
      dsimp only [compare, EnrichedFunctor.comp, transportEnrichedHom, transportEnrichedId] at h
      simpa only [Category.comp_id] using h }

/-- The inverse identification for scalar extension along the identity graded ring map. -/
@[expose]
def extendScalarsIdEnrichedInv : EnrichedFunctor (GradedModuleCat.{u} 𝒜) X
    (TransportEnrichment (extendScalars.{u} (𝒜 := 𝒜) (ℬ := 𝒜) (fun {_ _} ha ↦ ha)) X) :=
  { obj := fun x ↦ x
    map := fun x y ↦ (extendScalarsIdIso.{u} 𝒜).inv.app (x ⟶[GradedModuleCat.{u} 𝒜] y)
    map_id := by
      intro x
      let compare := EnrichedFunctor.comp (GradedModuleCat.{u} 𝒜) transportEnrichedIdInv
        (transportEnrichedHom (X := X) (extendScalarsIdIso.{u} 𝒜).inv)
      have h := compare.map_id x
      dsimp only [compare, EnrichedFunctor.comp, transportEnrichedHom, transportEnrichedIdInv] at h
      simpa only [Category.id_comp] using h
    map_comp := by
      intro x y z
      let compare := EnrichedFunctor.comp (GradedModuleCat.{u} 𝒜) transportEnrichedIdInv
        (transportEnrichedHom (X := X) (extendScalarsIdIso.{u} 𝒜).inv)
      have h := compare.map_comp x y z
      dsimp only [compare, EnrichedFunctor.comp, transportEnrichedHom, transportEnrichedIdInv] at h
      simpa only [Category.id_comp] using h }

/-- The identity comparison acts by the canonical isomorphism on the entire Hom. -/
@[simp]
theorem extendScalarsIdEnrichedHom_map (x y : X) :
    (extendScalarsIdEnrichedHom 𝒜 X).map x y =
      (extendScalarsIdIso.{u} 𝒜).hom.app (x ⟶[GradedModuleCat.{u} 𝒜] y) :=
  rfl

/-- The inverse identity comparison acts on the entire Hom by the inverse scalar comparison. -/
@[simp]
theorem extendScalarsIdEnrichedInv_map (x y : X) :
    (extendScalarsIdEnrichedInv 𝒜 X).map x y =
      (extendScalarsIdIso.{u} 𝒜).inv.app (x ⟶[GradedModuleCat.{u} 𝒜] y) :=
  rfl

/-- The hom map followed by the inv map is the identity enriched functor. -/
theorem extendScalarsIdEnriched_hom_inv :
    EnrichedFunctor.comp (GradedModuleCat.{u} 𝒜) (extendScalarsIdEnrichedHom 𝒜 X)
      (extendScalarsIdEnrichedInv 𝒜 X) = EnrichedFunctor.id (GradedModuleCat.{u} 𝒜) _ := by
  refine EnrichedFunctor.ext (GradedModuleCat.{u} 𝒜)
    (F := EnrichedFunctor.comp _ (extendScalarsIdEnrichedHom 𝒜 X) (extendScalarsIdEnrichedInv 𝒜 X))
    (G := EnrichedFunctor.id _ _) (fun _ ↦ rfl) ?_
  intro x y
  change ((extendScalarsIdIso.{u} 𝒜).hom.app
      ((show X from x) ⟶[GradedModuleCat.{u} 𝒜] (show X from y)) ≫
    (extendScalarsIdIso.{u} 𝒜).inv.app
      ((show X from x) ⟶[GradedModuleCat.{u} 𝒜] (show X from y))) ≫ eqToHom rfl = 𝟙 _
  rw [Iso.hom_inv_id_app, eqToHom_refl]
  exact Category.comp_id _

/-- The inv map followed by the hom map is the identity enriched functor. -/
theorem extendScalarsIdEnriched_inv_hom :
    EnrichedFunctor.comp (GradedModuleCat.{u} 𝒜) (extendScalarsIdEnrichedInv 𝒜 X)
      (extendScalarsIdEnrichedHom 𝒜 X) = EnrichedFunctor.id (GradedModuleCat.{u} 𝒜) _ := by
  refine EnrichedFunctor.ext (GradedModuleCat.{u} 𝒜)
    (F := EnrichedFunctor.comp _ (extendScalarsIdEnrichedInv 𝒜 X) (extendScalarsIdEnrichedHom 𝒜 X))
    (G := EnrichedFunctor.id _ _) (fun _ ↦ rfl) ?_
  intro x y
  change ((extendScalarsIdIso.{u} 𝒜).inv.app
      ((show X from x) ⟶[GradedModuleCat.{u} 𝒜] (show X from y)) ≫
    (extendScalarsIdIso.{u} 𝒜).hom.app
      ((show X from x) ⟶[GradedModuleCat.{u} 𝒜] (show X from y))) ≫ eqToHom rfl = 𝟙 _
  rw [Iso.inv_hom_id_app, eqToHom_refl]
  exact Category.comp_id _

end EnrichedIdentity

section EnrichedComposition

variable {k : Type uk} [CommRing k] {A B C : Type u}
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C]
  [Algebra A B] [Algebra B C] [Algebra A C]
  [IsScalarTower k A B] [IsScalarTower k B C] [IsScalarTower k A C] [IsScalarTower A B C]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} {𝒞 : ℤ → Submodule k C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  (hAB : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)
  (hBC : ∀ ⦃i : ℤ⦄ ⦃b : B⦄, b ∈ ℬ i → algebraMap B C b ∈ 𝒞 i)
  (X : Type v) [EnrichedCategory (GradedModuleCat.{u} 𝒜) X]

/-- Compare staged and direct scalar extension of an enriched category. -/
@[expose]
def extendScalarsCompEnrichedHom : EnrichedFunctor (GradedModuleCat.{u} 𝒞)
    (TransportEnrichment (extendScalars.{u} (𝒜 := ℬ) (ℬ := 𝒞) hBC)
      (TransportEnrichment (extendScalars.{u} (𝒜 := 𝒜) (ℬ := ℬ) hAB) X))
    (TransportEnrichment (extendScalars.{u} (𝒜 := 𝒜) (ℬ := 𝒞)
      (fun _ _ ha ↦ algebraMap_mem_piece_trans hAB hBC ha)) X) :=
  { obj := fun x ↦ x
    map := fun x y ↦ (extendScalarsCompIso.{u} hAB hBC).hom.app
      ((show X from x) ⟶[GradedModuleCat.{u} 𝒜] (show X from y))
    map_id := by
      intro x
      let compare := EnrichedFunctor.comp (GradedModuleCat.{u} 𝒞)
        (transportEnrichedCompInv (X := X)
          (extendScalars.{u} (𝒜 := 𝒜) (ℬ := ℬ) hAB) (extendScalars.{u} (𝒜 := ℬ) (ℬ := 𝒞) hBC))
        (transportEnrichedHom (extendScalarsCompIso.{u} hAB hBC).hom)
      have h := compare.map_id x
      dsimp only [compare, EnrichedFunctor.comp, transportEnrichedHom, transportEnrichedCompInv] at h
      simpa only [Category.id_comp] using h
    map_comp := by
      intro x y z
      let compare := EnrichedFunctor.comp (GradedModuleCat.{u} 𝒞)
        (transportEnrichedCompInv (X := X)
          (extendScalars.{u} (𝒜 := 𝒜) (ℬ := ℬ) hAB) (extendScalars.{u} (𝒜 := ℬ) (ℬ := 𝒞) hBC))
        (transportEnrichedHom (extendScalarsCompIso.{u} hAB hBC).hom)
      have h := compare.map_comp x y z
      dsimp only [compare, EnrichedFunctor.comp, transportEnrichedHom, transportEnrichedCompInv] at h
      simpa only [Category.id_comp] using h }

/-- Compare direct and staged scalar extension in the reverse direction. -/
@[expose]
def extendScalarsCompEnrichedInv : EnrichedFunctor (GradedModuleCat.{u} 𝒞)
    (TransportEnrichment (extendScalars.{u} (𝒜 := 𝒜) (ℬ := 𝒞)
      (fun _ _ ha ↦ algebraMap_mem_piece_trans hAB hBC ha)) X)
    (TransportEnrichment (extendScalars.{u} (𝒜 := ℬ) (ℬ := 𝒞) hBC)
      (TransportEnrichment (extendScalars.{u} (𝒜 := 𝒜) (ℬ := ℬ) hAB) X)) :=
  { obj := fun x ↦ x
    map := fun x y ↦ (extendScalarsCompIso.{u} hAB hBC).inv.app
      ((show X from x) ⟶[GradedModuleCat.{u} 𝒜] (show X from y))
    map_id := by
      intro x
      let compare := EnrichedFunctor.comp (GradedModuleCat.{u} 𝒞) (transportEnrichedHom (extendScalarsCompIso.{u} hAB hBC).inv)
        (transportEnrichedComp (X := X)
          (extendScalars.{u} (𝒜 := 𝒜) (ℬ := ℬ) hAB) (extendScalars.{u} (𝒜 := ℬ) (ℬ := 𝒞) hBC))
      have h := compare.map_id x
      dsimp only [compare, EnrichedFunctor.comp, transportEnrichedHom, transportEnrichedComp] at h
      simpa only [Category.comp_id] using h
    map_comp := by
      intro x y z
      let compare := EnrichedFunctor.comp (GradedModuleCat.{u} 𝒞) (transportEnrichedHom (extendScalarsCompIso.{u} hAB hBC).inv)
        (transportEnrichedComp (X := X)
          (extendScalars.{u} (𝒜 := 𝒜) (ℬ := ℬ) hAB) (extendScalars.{u} (𝒜 := ℬ) (ℬ := 𝒞) hBC))
      have h := compare.map_comp x y z
      dsimp only [compare, EnrichedFunctor.comp, transportEnrichedHom, transportEnrichedComp] at h
      simpa only [Category.comp_id] using h }

/-- The forward staged comparison acts on the entire Hom by the scalar comparison. -/
@[simp]
theorem extendScalarsCompEnrichedHom_map (x y : X) :
    (extendScalarsCompEnrichedHom hAB hBC X).map x y =
      (extendScalarsCompIso.{u} hAB hBC).hom.app (x ⟶[GradedModuleCat.{u} 𝒜] y) :=
  rfl

/-- The reverse staged comparison acts on the entire Hom by the inverse scalar comparison. -/
@[simp]
theorem extendScalarsCompEnrichedInv_map (x y : X) :
    (extendScalarsCompEnrichedInv hAB hBC X).map x y =
      (extendScalarsCompIso.{u} hAB hBC).inv.app (x ⟶[GradedModuleCat.{u} 𝒜] y) :=
  rfl

/-- The hom map followed by the inv map is the identity enriched functor. -/
theorem extendScalarsCompEnriched_hom_inv :
    EnrichedFunctor.comp (GradedModuleCat.{u} 𝒞) (extendScalarsCompEnrichedHom hAB hBC X)
      (extendScalarsCompEnrichedInv hAB hBC X) = EnrichedFunctor.id (GradedModuleCat.{u} 𝒞) _ := by
  refine EnrichedFunctor.ext (GradedModuleCat.{u} 𝒞)
    (F := EnrichedFunctor.comp _ (extendScalarsCompEnrichedHom hAB hBC X)
      (extendScalarsCompEnrichedInv hAB hBC X))
    (G := EnrichedFunctor.id _ _) (fun _ ↦ rfl) ?_
  intro x y
  change ((extendScalarsCompIso.{u} hAB hBC).hom.app
      ((show X from x) ⟶[GradedModuleCat.{u} 𝒜] (show X from y)) ≫
    (extendScalarsCompIso.{u} hAB hBC).inv.app
      ((show X from x) ⟶[GradedModuleCat.{u} 𝒜] (show X from y))) ≫ eqToHom rfl = 𝟙 _
  rw [Iso.hom_inv_id_app, eqToHom_refl]
  exact Category.comp_id _

/-- The inv map followed by the hom map is the identity enriched functor. -/
theorem extendScalarsCompEnriched_inv_hom :
    EnrichedFunctor.comp (GradedModuleCat.{u} 𝒞) (extendScalarsCompEnrichedInv hAB hBC X)
      (extendScalarsCompEnrichedHom hAB hBC X) = EnrichedFunctor.id (GradedModuleCat.{u} 𝒞) _ := by
  refine EnrichedFunctor.ext (GradedModuleCat.{u} 𝒞)
    (F := EnrichedFunctor.comp _ (extendScalarsCompEnrichedInv hAB hBC X)
      (extendScalarsCompEnrichedHom hAB hBC X))
    (G := EnrichedFunctor.id _ _) (fun _ ↦ rfl) ?_
  intro x y
  change ((extendScalarsCompIso.{u} hAB hBC).inv.app
      ((show X from x) ⟶[GradedModuleCat.{u} 𝒜] (show X from y)) ≫
    (extendScalarsCompIso.{u} hAB hBC).hom.app
      ((show X from x) ⟶[GradedModuleCat.{u} 𝒜] (show X from y))) ≫ eqToHom rfl = 𝟙 _
  rw [Iso.inv_hom_id_app, eqToHom_refl]
  exact Category.comp_id _

end EnrichedComposition

section WholeOperations

variable {k : Type uk} [CommRing k] {A B : Type u} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  (hAB : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)

local notation "F" => extendScalars hAB

/-- Postcompose on an entire Hom object by a supplied degree-zero representative. -/
def postcomposeElement {M N P : GradedModuleCat.{u} 𝒜}
    (t : M ⊗ N ⟶ P) (a : 𝟙_ _ ⟶ N) : M ⟶ P :=
  (ρ_ M).inv ≫ (𝟙 M ⊗ₘ a) ≫ t

/-- Precompose on an entire Hom object by a supplied degree-zero representative. -/
def precomposeElement {M N P : GradedModuleCat.{u} 𝒜}
    (t : M ⊗ N ⟶ P) (a : 𝟙_ _ ⟶ M) : N ⟶ P :=
  (λ_ N).inv ≫ (a ⊗ₘ 𝟙 N) ≫ t

/-- Scalar extension commutes with postcomposition by a degree-zero component on the whole Hom. -/
theorem extendScalars_postcomposeElement {M N P : GradedModuleCat.{u} 𝒜}
    (t : M ⊗ N ⟶ P) (a : 𝟙_ _ ⟶ N) :
    (F).map (postcomposeElement t a) =
      postcomposeElement (extendScalarsBinary hAB t) (extendScalarsElement hAB a) := by
  apply extendScalars_hom_ext hAB
  intro m
  simp only [postcomposeElement, extendScalars_map_tmul, hom_comp, LinearMap.comp_apply,
    rightUnitor_inv_apply]
  erw [tensorHom_tmul (𝟙 M) a m (1 : A),
    tensorHom_tmul (𝟙 ((F).obj M)) (extendScalarsElement hAB a)
      ((1 : B) ⊗ₜ[A] m) (1 : B)]
  change (1 : B) ⊗ₜ[A] t.hom (m ⊗ₜ[A] a.hom (1 : A)) =
    (extendScalarsBinary hAB t).hom
      (((1 : B) ⊗ₜ[A] m) ⊗ₜ[B] (extendScalarsElement hAB a).hom (1 : B))
  erw [extendScalarsElement_apply hAB a (1 : B), extendScalarsBinary_tmul]
  rw [mul_one]

/-- Scalar extension commutes with precomposition by a degree-zero component on the whole Hom. -/
theorem extendScalars_precomposeElement {M N P : GradedModuleCat.{u} 𝒜}
    (t : M ⊗ N ⟶ P) (a : 𝟙_ _ ⟶ M) :
    (F).map (precomposeElement t a) =
      precomposeElement (extendScalarsBinary hAB t) (extendScalarsElement hAB a) := by
  apply extendScalars_hom_ext hAB
  intro n
  simp only [precomposeElement, extendScalars_map_tmul, hom_comp, LinearMap.comp_apply,
    leftUnitor_inv_apply]
  erw [tensorHom_tmul a (𝟙 N) (1 : A) n,
    tensorHom_tmul (extendScalarsElement hAB a) (𝟙 ((F).obj N))
      (1 : B) ((1 : B) ⊗ₜ[A] n)]
  change (1 : B) ⊗ₜ[A] t.hom (a.hom (1 : A) ⊗ₜ[A] n) =
    (extendScalarsBinary hAB t).hom
      ((extendScalarsElement hAB a).hom (1 : B) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] n))
  erw [extendScalarsElement_apply hAB a (1 : B), extendScalarsBinary_tmul]
  rw [one_mul]

/-- An ordered tensoring square with a degree-zero component is preserved on the entire Hom.
The same statement applies to the reverse square with the inverse components and reversed
ordered maps. -/
theorem extendScalars_tensoratorNaturality {H M N P Q R : GradedModuleCat.{u} 𝒜}
    (s : H ⟶ M) (s' : H ⟶ Q) (t : M ⊗ N ⟶ R) (t' : P ⊗ Q ⟶ R)
    (a : 𝟙_ _ ⟶ P) (a' : 𝟙_ _ ⟶ N)
    (h : s ≫ postcomposeElement t a' = s' ≫ precomposeElement t' a) :
    (F).map s ≫ postcomposeElement (extendScalarsBinary hAB t) (extendScalarsElement hAB a') =
      (F).map s' ≫ precomposeElement (extendScalarsBinary hAB t') (extendScalarsElement hAB a) := by
  rw [← extendScalars_postcomposeElement, ← extendScalars_precomposeElement,
    ← Functor.map_comp, ← Functor.map_comp, h]

/-- Transport commutes with applying two supplied unary maps to the two arguments of a
whole-Hom binary map. -/
theorem extendScalarsBinary_tensorHom {L M N P Q : GradedModuleCat.{u} 𝒜}
    (s : L ⟶ N) (s' : M ⟶ P) (t : N ⊗ P ⟶ Q) :
    ((F).map s ⊗ₘ (F).map s') ≫ extendScalarsBinary hAB t =
      extendScalarsBinary hAB ((s ⊗ₘ s') ≫ t) := by
  simp only [extendScalarsBinary, μ_natural_assoc, Functor.map_comp]

/-- A horizontal composition equation with symmetric middle interchange survives scalar
extension on all four Hom objects. Here `a₁` and `a₂` can be the two supplied compositions,
and `t` their supplied horizontal composition. -/
theorem extendScalars_interchange {L₁ L₂ M₁ M₂ N₁ N₂ R : GradedModuleCat.{u} 𝒜}
    (a₁ : L₁ ⊗ M₁ ⟶ N₁) (a₂ : L₂ ⊗ M₂ ⟶ N₂) (t : N₁ ⊗ N₂ ⟶ R) :
    tensorμ ((F).obj L₁) ((F).obj L₂) ((F).obj M₁) ((F).obj M₂) ≫
        (extendScalarsBinary hAB a₁ ⊗ₘ extendScalarsBinary hAB a₂) ≫ extendScalarsBinary hAB t =
      (μ F L₁ L₂ ⊗ₘ μ F M₁ M₂) ≫
        extendScalarsBinary hAB (tensorμ L₁ L₂ M₁ M₂ ≫ (a₁ ⊗ₘ a₂) ≫ t) := by
  simp only [extendScalarsBinary, Functor.map_comp]
  rw [← tensorHom_comp_tensorHom, Category.assoc, μ_natural_assoc,
    tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc]

/-- The order-sensitive pair of horizontal tensoring equations survives on the whole Hom.
The four unary maps are the fixed-object tensorings in their two possible orders.
The two pairs of unit-shaped components are the tensorator and its inverse. -/
theorem extendScalars_orderedTensoratorNaturality
    {H L L' M M' P P' C C' D D' : GradedModuleCat.{u} 𝒜}
    (l : H ⟶ L) (r : L ⟶ M) (r' : H ⟶ L') (l' : L' ⟶ M')
    (t : M ⊗ C' ⟶ P) (t' : C ⊗ M' ⟶ P)
    (s : M' ⊗ D' ⟶ P') (s' : D ⊗ M ⟶ P')
    (a : 𝟙_ _ ⟶ C) (a' : 𝟙_ _ ⟶ C') (b : 𝟙_ _ ⟶ D) (b' : 𝟙_ _ ⟶ D')
    (hf : (l ≫ r) ≫ postcomposeElement t a' = (r' ≫ l') ≫ precomposeElement t' a)
    (hi : (r' ≫ l') ≫ postcomposeElement s b' = (l ≫ r) ≫ precomposeElement s' b) :
    (((F).map l ≫ (F).map r) ≫
        postcomposeElement (extendScalarsBinary hAB t) (extendScalarsElement hAB a') =
      ((F).map r' ≫ (F).map l') ≫
        precomposeElement (extendScalarsBinary hAB t') (extendScalarsElement hAB a)) ∧
    (((F).map r' ≫ (F).map l') ≫
        postcomposeElement (extendScalarsBinary hAB s) (extendScalarsElement hAB b') =
      ((F).map l ≫ (F).map r) ≫
        precomposeElement (extendScalarsBinary hAB s') (extendScalarsElement hAB b)) := by
  constructor
  · simpa only [Functor.map_comp] using extendScalars_tensoratorNaturality hAB _ _ _ _ _ _ hf
  · simpa only [Functor.map_comp] using extendScalars_tensoratorNaturality hAB _ _ _ _ _ _ hi

/-- Scalar change sends a composite of two degree-zero representatives to the composite of
their changed representatives on the changed Hom objects. -/
theorem extendScalarsElement_postcompose {M N P : GradedModuleCat.{u} 𝒜}
    (t : M ⊗ N ⟶ P) (a : 𝟙_ _ ⟶ M) (b : 𝟙_ _ ⟶ N) :
    extendScalarsElement hAB (a ≫ postcomposeElement t b) =
      extendScalarsElement hAB a ≫
        postcomposeElement (extendScalarsBinary hAB t) (extendScalarsElement hAB b) := by
  rw [← extendScalars_postcomposeElement]
  simp only [extendScalarsElement, Functor.map_comp, Category.assoc]

end WholeOperations

section StagedOperations

variable {k : Type uk} [CommRing k] {A B C : Type u}
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C]
  [Algebra A B] [Algebra B C] [Algebra A C]
  [IsScalarTower k A B] [IsScalarTower k B C] [IsScalarTower k A C] [IsScalarTower A B C]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} {𝒞 : ℤ → Submodule k C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  (hAB : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)
  (hBC : ∀ ⦃i : ℤ⦄ ⦃b : B⦄, b ∈ ℬ i → algebraMap B C b ∈ 𝒞 i)

local notation "hAC" => (fun _ _ ha ↦ algebraMap_mem_piece_trans hAB hBC ha)
local notation "F" => (extendScalars (𝒜 := 𝒜) (ℬ := ℬ) hAB)
local notation "G" => (extendScalars (𝒜 := ℬ) (ℬ := 𝒞) hBC)
local notation "H" => (extendScalars (𝒜 := 𝒜) (ℬ := 𝒞) hAC)
local notation "e" => (extendScalarsCompIso (𝒜 := 𝒜) (ℬ := ℬ) (𝒞 := 𝒞) hAB hBC)

/-- A degree-zero representative agrees after direct and staged extension. -/
@[reassoc]
theorem extendScalarsCompIso_element {M : GradedModuleCat.{u} 𝒜} (a : 𝟙_ _ ⟶ M) :
    extendScalarsElement hBC (extendScalarsElement hAB a) ≫ (e).hom.app M =
      extendScalarsElement hAC a := by
  calc
    _ = ε ((F) ⋙ (G)) ≫ ((F) ⋙ (G)).map a ≫ (e).hom.app M := by
      simp only [extendScalarsElement, comp_ε, Functor.comp_map, Functor.map_comp, Category.assoc]
      exact (Category.assoc _ _ _).symm
    _ = _ := by
      rw [(e).hom.naturality a, NatTrans.IsMonoidal.unit_assoc]
      rfl

/-- The inverse comparison takes the direct representative to its iterated representative. -/
@[reassoc]
theorem extendScalarsCompIso_inv_element {M : GradedModuleCat.{u} 𝒜} (a : 𝟙_ _ ⟶ M) :
    extendScalarsElement hAC a ≫ (e).inv.app M =
      extendScalarsElement hBC (extendScalarsElement hAB a) := by
  rw [← extendScalarsCompIso_element (hAB := hAB) (hBC := hBC) a, Category.assoc,
    Iso.hom_inv_id_app]
  exact Category.comp_id _

/-- Compare an entire binary Hom operation after direct and staged coefficient change. -/
@[reassoc]
theorem extendScalarsCompIso_binary {M N P : GradedModuleCat.{u} 𝒜} (t : M ⊗ N ⟶ P) :
    extendScalarsBinary hBC (extendScalarsBinary hAB t) ≫ (e).hom.app P =
      ((e).hom.app M ⊗ₘ (e).hom.app N) ≫ extendScalarsBinary hAC t := by
  calc
    _ = μ ((F) ⋙ (G)) M N ≫ ((F) ⋙ (G)).map t ≫ (e).hom.app P := by
      simp only [extendScalarsBinary, comp_μ, Functor.comp_map, Functor.map_comp, Category.assoc]
      exact (Category.assoc _ _ _).symm
    _ = _ := by
      rw [(e).hom.naturality t, NatTrans.IsMonoidal.tensor_assoc]
      rfl

/-- The inverse coefficient comparisons identify the direct and staged binary operations. -/
@[reassoc]
theorem extendScalarsCompIso_inv_binary {M N P : GradedModuleCat.{u} 𝒜} (t : M ⊗ N ⟶ P) :
    extendScalarsBinary hAC t ≫ (e).inv.app P =
      ((e).inv.app M ⊗ₘ (e).inv.app N) ≫ extendScalarsBinary hBC (extendScalarsBinary hAB t) := by
  rw [← cancel_mono ((e).hom.app P), Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
    Category.assoc, extendScalarsCompIso_binary, ← Category.assoc, tensorHom_comp_tensorHom,
    Iso.inv_hom_id_app, Iso.inv_hom_id_app]
  simp

end StagedOperations

end TauCeti.GradedModuleCat
