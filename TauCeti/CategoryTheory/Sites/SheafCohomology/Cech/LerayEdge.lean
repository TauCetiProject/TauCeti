/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Leray
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge.Basic
import Mathlib.Algebra.Category.Grp.AB

/-!
# The Čech comparison and the Leray edge map

An acyclic direct image can be computed on corresponding Leray covers. The formula
for the Leray edge follows by identifying global sections in degree zero and comparing
the connecting maps in positive degrees.

## References

* The Stacks Project, Lemma 21.14.6 (Tag 0733).
-/

public section

noncomputable section

open CategoryTheory Abelian Limits Opposite

universe v u₁ u₂

namespace TauCeti.CategoryTheory

variable {C : Type u₁} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{v})] {ι : Type v} (U : ι → C)
  {T : C} (hT : IsTerminal T) (hU : J.CoversTop U)

private abbrev lerayOn (F : Sheaf J AddCommGrpCat.{v}) : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ),
    Subsingleton (F.H'.{v} (k + 1) (∏ᶜ fun j ↦ U (a j)))

private abbrev cechOfSheaf :
    Sheaf J AddCommGrpCat.{v} ⥤ CochainComplex AddCommGrpCat.{v} ℕ :=
  sheafToPresheaf _ _ ⋙ cechComplexFunctor U

private theorem lerayOn_cokernel {F : Sheaf J AddCommGrpCat.{v}} (hF : lerayOn U F) :
    lerayOn U (cokernel (Injective.ι F)) :=
  fun m a k ↦ Sheaf.H'.subsingleton_X₃ (injectiveCokernelSequence_shortExact F) _ (k + 1)
    (Ext.subsingleton_of_injective _ _ _) (hF m a (k + 1))

omit [EnoughInjectives (Sheaf J AddCommGrpCat.{v})] in
private theorem shortExact_cechOfSheaf {S : ShortComplex (Sheaf J AddCommGrpCat.{v})}
    (hS : S.ShortExact) (h₁ : lerayOn U S.X₁) :
    (S.map (cechOfSheaf U)).ShortExact :=
  shortExact_map_cechComplexFunctor U (S.map (sheafToPresheaf _ _)) fun m a ↦
    Sheaf.H'.shortExact_map_sheafSections hS _ (h₁ m a 0)

/-- The Čech comparison intertwines the connecting maps of a short exact coefficient
sequence whose first and last terms are acyclic on the intersections of the cover. -/
@[reassoc]
theorem δ_comp_homologyCechComplexIsoH_hom {S : ShortComplex (Sheaf J AddCommGrpCat.{v})}
    (hS : S.ShortExact) (h₁ : ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ),
      Subsingleton (S.X₁.H'.{v} (k + 1) (∏ᶜ fun j ↦ U (a j))))
    (h₃ : ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ),
      Subsingleton (S.X₃.H'.{v} (k + 1) (∏ᶜ fun j ↦ U (a j))))
    (hC : (S.map (sheafToPresheaf J AddCommGrpCat.{v} ⋙ cechComplexFunctor U)).ShortExact)
    (n : ℕ) :
    hC.δ n (n + 1) rfl ≫ (homologyCechComplexIsoH U hT hU S.X₁ h₁ (n + 1)).hom =
      (homologyCechComplexIsoH U hT hU S.X₃ h₃ n).hom ≫
        AddCommGrpCat.ofHom (Sheaf.H.δ hS n (n + 1) rfl) := by
  let I := injectiveCokernelSequence S.X₁
  let φ : S ⟶ I := hS.homOfInjective (𝟙 _)
  have hI := injectiveCokernelSequence_shortExact S.X₁
  have hCI := cechInjectiveCokernelSequence_shortExact U (fun m a ↦ h₁ m a 0)
  have hQ := lerayOn_cokernel U h₁
  have hδC : hC.δ n (n + 1) rfl =
      HomologicalComplex.homologyMap ((cechComplexFunctor U).map φ.τ₃.hom) n ≫
        hCI.δ n (n + 1) rfl := by
    have h := HomologicalComplex.HomologySequence.δ_naturality
      ((cechOfSheaf U).mapShortComplex.map φ) hC hCI n (n + 1) rfl
    have hφ : φ.τ₁ = 𝟙 _ :=
      ShortComplex.ShortExact.homOfInjective_τ₁ (T := I) hS (𝟙 _)
    rw [Functor.mapShortComplex_map_τ₁, Functor.mapShortComplex_map_τ₃, hφ,
      (cechOfSheaf U).map_id] at h
    erw [HomologicalComplex.homologyMap_id, Category.comp_id] at h
    exact h
  have hδH : AddCommGrpCat.ofHom (Sheaf.H.map φ.τ₃ n) ≫
      AddCommGrpCat.ofHom (Sheaf.H.δ hI n (n + 1) rfl) =
      AddCommGrpCat.ofHom (Sheaf.H.δ hS n (n + 1) rfl) := by
    ext x
    simpa only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp,
      Function.comp_apply, φ, ShortComplex.ShortExact.homOfInjective_τ₁,
      Sheaf.H.map_id_apply] using Sheaf.H.δ_naturality n (n + 1) rfl hS hI φ x
  rw [hδC, Category.assoc, δ_comp_homologyCechComplexIsoH_succ_hom U hT hU _ h₁ hQ hCI,
    homologyMap_comp_homologyCechComplexIsoH_hom_assoc U hT hU h₃ hQ φ.τ₃, hδH]

end TauCeti.CategoryTheory

namespace CategoryTheory.Sheaf.H

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v} D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  (u : C ⥤ D) [u.IsContinuous J K]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).IsRightAdjoint] [u.Final]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{v} J K)]

/-- The degree-zero Leray edge is the direct-image identification of global sections. -/
private theorem equiv₀_lerayEdge_sheafPullback {T : C} (hT : IsTerminal T)
    (huT : IsTerminal (u.obj T)) (F : Sheaf K AddCommGrpCat.{v})
    (x : H ((u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).obj F) 0) :
    H.equiv₀ F huT (lerayEdge (u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K)
      (u.sheafPullbackConstantSheafIso AddCommGrpCat.{v} J K _).inv F 0 x) =
        H.equiv₀ ((u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).obj F) hT x := by
  let adj := u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K
  let G := (u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).obj F
  rw [lerayEdge_apply]
  refine (H.equiv₀_naturality huT (adj.counit.app F) _).symm.trans ?_
  refine (congrArg ((adj.counit.app F).hom.app (op (u.obj T)))
    (H.equiv₀_pullback_sheafPullback u hT huT G x)).trans ?_
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (·.hom) (adj.right_triangle_components F)) (op T))
    (H.equiv₀ G hT x)

end CategoryTheory.Sheaf.H

namespace TauCeti.CategoryTheory

open _root_.CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
  {D : Type u₂} [Category.{v} D] [HasFiniteProducts D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify K AddCommGrpCat.{v}]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasExt.{v} (Sheaf K AddCommGrpCat.{v})]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{v})] [EnoughInjectives (Sheaf K AddCommGrpCat.{v})]
  (u : C ⥤ D) [u.IsContinuous J K]
  [(u.sheafPushforwardContinuous AddCommGrpCat.{v} J K).IsRightAdjoint] [u.Final]
  [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{v} J K)]
  {ι : Type v} (U : ι → C)
  (hprod : ∀ (n : ℕ) (a : Fin (n + 1) → ι), IsIso (piComparison u fun j ↦ U (a j)))
  {T : C} (hT : IsTerminal T) (huT : IsTerminal (u.obj T))
  (hU : J.CoversTop U) (huU : K.CoversTop fun i ↦ u.obj (U i))

local notation "pf" => (u.sheafPushforwardContinuous AddCommGrpCat J K)
local notation "V" => fun i ↦ u.obj (U i)

private abbrev edge (F : Sheaf K AddCommGrpCat.{v}) (n : ℕ) :
    AddCommGrpCat.of (((pf).obj F).H n) ⟶ AddCommGrpCat.of (F.H n) :=
  AddCommGrpCat.ofHom (Sheaf.H.lerayEdge (u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K)
    (u.sheafPullbackConstantSheafIso AddCommGrpCat.{v} J K _).inv F n)

private abbrev cechPushforwardIso (F : Sheaf K AddCommGrpCat.{v}) :
    (cechOfSheaf V).obj F ≅ (cechOfSheaf U).obj ((pf).obj F) :=
  cechComplexCompIso u U F.obj hprod

omit [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
  [EnoughInjectives (Sheaf K AddCommGrpCat.{v})] in
private theorem cech_lerayEdge_zero (F : Sheaf K AddCommGrpCat.{v}) :
    (homologyZeroCechIso U hT hU ((pf).obj F)).hom ≫ edge u F 0 =
      HomologicalComplex.homologyMap (cechPushforwardIso (J := J) u U hprod F).inv 0 ≫
        (homologyZeroCechIso V huT huU F).hom := by
  have := quasiIsoAt_cechAugmentation_zero_of_coversTop V huT huU F
  let e := cechPushforwardIso (J := J) u U hprod F
  have haug : cechAugmentation V huT F.obj ≫ e.hom = cechAugmentation U hT ((pf).obj F).obj :=
    cechAugmentation_comp_cechComplexCompIso_hom u U F.obj hprod hT huT
  have hzero :
      ((Sheaf.H.equiv₀ ((pf).obj F) hT).symm.toAddCommGrpIso).hom ≫ edge u F 0 =
        ((Sheaf.H.equiv₀ F huT).symm.toAddCommGrpIso).hom := by
    ext x
    apply (Sheaf.H.equiv₀ F huT).injective
    exact (Sheaf.H.equiv₀_lerayEdge_sheafPullback u hT huT F _).trans
      (((Sheaf.H.equiv₀ ((pf).obj F) hT).apply_symm_apply x).trans
        ((Sheaf.H.equiv₀ F huT).apply_symm_apply x).symm)
  apply (cancel_epi (HomologicalComplex.homologyMap e.hom 0)).mp
  apply (cancel_epi (HomologicalComplex.homologyMap (cechAugmentation V huT F.obj) 0)).mp
  -- Name the comparison on both sides so its forward and inverse maps can cancel.
  change _ ≫ _ ≫ _ ≫ _ = _ ≫ HomologicalComplex.homologyMap e.hom 0 ≫
    HomologicalComplex.homologyMap e.inv 0 ≫ _
  have hleft :
      HomologicalComplex.homologyMap (cechAugmentation V huT F.obj) 0 ≫
        HomologicalComplex.homologyMap e.hom 0 ≫
          (homologyZeroCechIso U hT hU ((pf).obj F)).hom ≫ edge u F 0 =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0
        (((pf).obj F).obj.obj (op T))).hom ≫
          ((Sheaf.H.equiv₀ ((pf).obj F) hT).symm.toAddCommGrpIso).hom ≫ edge u F 0 := by
    rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, haug]
    exact homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom_assoc U hT hU _ _
  refine hleft.trans ?_
  rw [hzero, ← Category.assoc (HomologicalComplex.homologyMap e.hom 0),
    ← HomologicalComplex.homologyMap_comp, e.hom_inv_id,
    HomologicalComplex.homologyMap_id, Category.id_comp]
  exact (homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom V huT huU F).symm

/-- For an acyclic direct image computed on corresponding Leray covers, the two Čech
comparisons intertwine the canonical Leray edge map. -/
theorem homologyCechComplexIsoH_hom_comp_lerayEdge
    (F : Sheaf K AddCommGrpCat.{v})
    (hF : ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ),
      Subsingleton (F.H'.{v} (k + 1) (∏ᶜ fun j ↦ u.obj (U (a j)))))
    (hpf : ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ),
      Subsingleton (((pf).obj F).H'.{v} (k + 1) (∏ᶜ fun j ↦ U (a j))))
    (hRF : ∀ q, IsZero (((pf).rightDerived (q + 1)).obj F)) (n : ℕ) :
    (homologyCechComplexIsoH U hT hU ((pf).obj F) hpf n).hom ≫
      AddCommGrpCat.ofHom (Sheaf.H.lerayEdge (u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K)
        (u.sheafPullbackConstantSheafIso AddCommGrpCat.{v} J K _).inv F n) =
      HomologicalComplex.homologyMap (cechComplexCompIso u U F.obj hprod).inv n ≫
        (homologyCechComplexIsoH V huT huU F hF n).hom := by
  let adj := u.sheafAdjunctionContinuous AddCommGrpCat.{v} J K
  have := adj.right_adjoint_additive
  have := adj.rightAdjoint_preservesLimits.{0, 0}
  induction n generalizing F with
  | zero =>
    simp only [homologyCechComplexIsoH_zero]
    exact cech_lerayEdge_zero u U hprod hT huT hU huU F
  | succ n ih =>
    let S := injectiveCokernelSequence F
    have hS : S.ShortExact := injectiveCokernelSequence_shortExact F
    have hT' : (S.map pf).ShortExact :=
      ((pf).shortExact_map_iff_isZero_rightDerived_one hS).2 (hRF 0)
    have : Injective (S.map pf).X₂ := Injective.injective_of_adjoint adj S.X₂
    have hQ := lerayOn_cokernel V hF
    have hpfQ : lerayOn U ((pf).obj S.X₃) := fun m a k ↦
      Sheaf.H'.subsingleton_X₃ hT' _ (k + 1) (Ext.subsingleton_of_injective _ _ _) (hpf m a (k + 1))
    have hRQ : ∀ q, IsZero (((pf).rightDerived (q + 1)).obj S.X₃) :=
      fun q ↦ ((pf).isZero_rightDerived_obj_X₃_iff hS q).2 (hRF (q + 1))
    have hC := shortExact_cechOfSheaf U hT' hpf
    have hD := shortExact_cechOfSheaf V hS hF
    let e := cechPushforwardIso (J := J) (K := K) u U hprod
    let α : S.map (cechOfSheaf V) ⟶ (S.map pf).map (cechOfSheaf U) :=
      { τ₁ := (e S.X₁).hom
        τ₂ := (e S.X₂).hom
        τ₃ := (e S.X₃).hom
        comm₁₂ := (cechComplexFunctor_map_comp_cechComplexCompIso_hom u U _ hprod S.f.hom).symm
        comm₂₃ := (cechComplexFunctor_map_comp_cechComplexCompIso_hom u U _ hprod S.g.hom).symm }
    have hδ := HomologicalComplex.HomologySequence.δ_naturality α hD hC n (n + 1) rfl
    -- The components of the morphism of short complexes are the Čech comparisons.
    change hD.δ n (n + 1) rfl ≫ HomologicalComplex.homologyMap (e F).hom (n + 1) =
      HomologicalComplex.homologyMap (e S.X₃).hom n ≫ hC.δ n (n + 1) rfl at hδ
    have hδE : AddCommGrpCat.ofHom (Sheaf.H.δ hT' n (n + 1) rfl) ≫ edge u F (n + 1) =
        edge u S.X₃ n ≫ AddCommGrpCat.ofHom (Sheaf.H.δ hS n (n + 1) rfl) := by
      ext x
      exact Sheaf.H.lerayEdge_δ adj _ hS hT' n (n + 1) rfl x
    have : Epi (hD.δ n (n + 1) rfl) :=
      hD.epi_δ n (n + 1) rfl
        (exactAt_cechComplexFunctor_obj_obj_of_injective V S.X₂ n).isZero_homology
    -- Use the same comparison as in the naturality equation for the connecting map.
    change _ ≫ edge u F (n + 1) = HomologicalComplex.homologyMap (e F).inv (n + 1) ≫ _
    apply (cancel_epi (HomologicalComplex.homologyMap (e F).hom (n + 1))).mp
    apply (cancel_epi (hD.δ n (n + 1) rfl)).mp
    rw [reassoc_of% hδ]
    erw [δ_comp_homologyCechComplexIsoH_hom_assoc U hT hU hT' hpf hpfQ hC n]
    rw [hδE]
    erw [← Category.assoc (homologyCechComplexIsoH U hT hU ((pf).obj S.X₃) hpfQ n).hom,
      ih S.X₃ hQ hpfQ hRQ]
    let eQ := HomologicalComplex.homologyMapIso (e S.X₃) n
    let eF := HomologicalComplex.homologyMapIso (e F) (n + 1)
    -- The adjacent homology maps are the hom and inverse of the same isomorphism.
    change eQ.hom ≫ (eQ.inv ≫ _) ≫ _ = _ ≫ eF.hom ≫ eF.inv ≫ _
    rw [Category.assoc eQ.inv, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
      δ_comp_homologyCechComplexIsoH_hom V huT huU hS hF hQ hD]

end TauCeti.CategoryTheory
