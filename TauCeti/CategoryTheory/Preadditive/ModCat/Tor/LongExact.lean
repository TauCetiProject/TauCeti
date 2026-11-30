/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequence
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Basic

import Mathlib.Algebra.Homology.HomologySequenceLemmas
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Adjunction
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Projective

/-!
# The long exact sequence for Tor in the right module

Tensoring a short exact sequence of right modules with a projective resolution of a left
module gives a degreewise short exact sequence of complexes. Its homology sequence yields
`torConnecting`, natural in the short exact sequence and the left module. The degree-zero
comparison with tensor identifies the end of the sequence, which gives the usual kernel
description of `Tor₁` when the middle right module is representable.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161,
  §6 and Corollary 10.2, for the coend tensor and exactness with projective factors.
* U. Oberst and H. Röhrl, *Flat and coherent functors*, J. Algebra 14 (1970), 91–105,
  Theorem 3.2(3), for the use of degree-one Tor with quotient representables.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- Tensoring a right module degreewise with a complex of left modules. Its slices are
definitionally the complexes used by `ProjectiveResolution.isoLeftDerivedObj`. -/
@[expose]
def tensorChainComplex (K : ChainComplex (ModCat.{w} C) ℕ) :
    ModCat.{w} Cᵒᵖ ⥤ ChainComplex AddCommGrpCat.{w} ℕ where
  obj G := ((tensor.obj G).mapHomologicalComplex _).obj K
  map f := (NatTrans.mapHomologicalComplex (tensor.map f) _).app K
  map_id G := by rw [tensor.map_id, NatTrans.mapHomologicalComplex_id, NatTrans.id_app]
  map_comp f g := by rw [tensor.map_comp, NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app]

@[simp]
theorem tensorChainComplex_obj (K : ChainComplex (ModCat.{w} C) ℕ) (G : ModCat.{w} Cᵒᵖ) :
    (tensorChainComplex K).obj G = ((tensor.obj G).mapHomologicalComplex _).obj K :=
  (rfl)

@[simp]
theorem tensorChainComplex_map (K : ChainComplex (ModCat.{w} C) ℕ)
    {G H : ModCat.{w} Cᵒᵖ} (f : G ⟶ H) :
    (tensorChainComplex K).map f = (NatTrans.mapHomologicalComplex (tensor.map f) _).app K :=
  (rfl)

instance (K : ChainComplex (ModCat.{w} C) ℕ) : (tensorChainComplex K).Additive where
  map_add {G H} f g := by
    ext n : 1
    rw [add_f_apply]
    simp only [tensorChainComplex_map, Functor.map_add, NatTrans.mapHomologicalComplex_app_f,
      NatTrans.app_add]
    rfl

/-- Tensoring a short exact sequence of right modules with a complex of projective left
modules gives a short exact sequence of complexes. -/
theorem shortExact_map_tensorChainComplex (K : ChainComplex (ModCat.{w} C) ℕ)
    (hK : ∀ n, Projective (K.X n)) {S : ShortComplex (ModCat.{w} Cᵒᵖ)}
    (hS : S.ShortExact) : (S.map (tensorChainComplex K)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  refine shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  let T := tensor.flip.obj (K.X n)
  have := hK n
  have hT : (S.map T).ShortExact :=
    .mk' (hS.exact.map_of_epi_of_preservesCokernel T hS.epi_g inferInstance)
      (T.map_mono S.f) (T.map_epi S.g)
  -- Evaluating the termwise tensor in degree n gives the tensor with `K.X n`.
  exact hT

variable {S S' : ShortComplex (ModCat.{w} Cᵒᵖ)} {F F' : ModCat.{w} C}

private def torConnectingOfResolution (hS : S.ShortExact) (P : ProjectiveResolution F) (n : ℕ) :
    ((tor (n + 1)).obj S.X₃).obj F ⟶ ((tor n).obj S.X₁).obj F :=
  (P.isoLeftDerivedObj (tensor.obj S.X₃) (n + 1)).hom ≫
    (shortExact_map_tensorChainComplex P.complex P.projective hS).δ (n + 1) n rfl ≫
    (P.isoLeftDerivedObj (tensor.obj S.X₁) n).inv

/-- The connecting map in the long exact sequence of Tor for a short exact sequence of
right modules. Its value can be computed with any projective resolution of the left module. -/
def torConnecting (hS : S.ShortExact) (F : ModCat.{w} C) (n : ℕ) :
    ((tor (n + 1)).obj S.X₃).obj F ⟶ ((tor n).obj S.X₁).obj F :=
  torConnectingOfResolution hS (projectiveResolution F) n

private def tensorChainComplexMap {K L : ChainComplex (ModCat.{w} C) ℕ} (f : K ⟶ L) :
    tensorChainComplex K ⟶ tensorChainComplex L where
  app G := ((tensor.obj G).mapHomologicalComplex _).map f
  naturality _ _ g := ((NatTrans.mapHomologicalComplex (tensor.map g) _).naturality f).symm

private theorem torConnecting_resolution_naturality (hS : S.ShortExact)
    (P : ProjectiveResolution F) (Q : ProjectiveResolution F') (f : F ⟶ F') (n : ℕ) :
    ((tor (n + 1)).obj S.X₃).map f ≫ torConnectingOfResolution hS Q n =
      torConnectingOfResolution hS P n ≫ ((tor n).obj S.X₁).map f := by
  let φ := ProjectiveResolution.lift f P Q
  have hφ := ProjectiveResolution.lift_commutes_zero f P Q
  have h₃ := P.isoLeftDerivedObj_hom_naturality f Q φ hφ (tensor.obj S.X₃) (n + 1)
  have h₁ := P.isoLeftDerivedObj_inv_naturality f Q φ hφ (tensor.obj S.X₁) n
  have hδ := HomologySequence.δ_naturality (S.mapNatTrans (tensorChainComplexMap φ))
    (shortExact_map_tensorChainComplex P.complex P.projective hS)
    (shortExact_map_tensorChainComplex Q.complex Q.projective hS) (n + 1) n rfl
  -- The resolution comparisons turn the two derived maps into homology maps.
  dsimp only [torConnectingOfResolution, tor]
  rw [Category.assoc, reassoc_of% h₃]
  refine (P.isoLeftDerivedObj (tensor.obj S.X₃) (n + 1)).hom ≫= ?_
  calc
    _ = _ := (reassoc_of% hδ.symm) (Q.isoLeftDerivedObj (tensor.obj S.X₁) n).inv
    _ = _ :=
      (shortExact_map_tensorChainComplex P.complex P.projective hS).δ (n + 1) n rfl ≫= h₁.symm
    _ = _ := (Category.assoc _ _ _).symm

/-- The connecting map is natural in the left module. -/
@[reassoc]
theorem torConnecting_naturality (hS : S.ShortExact) (f : F ⟶ F') (n : ℕ) :
    ((tor (n + 1)).obj S.X₃).map f ≫ torConnecting hS F' n =
      torConnecting hS F n ≫ ((tor n).obj S.X₁).map f :=
  torConnecting_resolution_naturality hS _ _ f n

/-- Compute the connecting map with any projective resolution of the left module. -/
theorem torConnecting_eq (hS : S.ShortExact) (P : ProjectiveResolution F) (n : ℕ) :
    torConnecting hS F n =
      (P.isoLeftDerivedObj (tensor.obj S.X₃) (n + 1)).hom ≫
        (shortExact_map_tensorChainComplex P.complex P.projective hS).δ (n + 1) n rfl ≫
        (P.isoLeftDerivedObj (tensor.obj S.X₁) n).inv := by
  have h := torConnecting_resolution_naturality hS P (projectiveResolution F) (𝟙 F) n
  rw [((tor (n + 1)).obj S.X₃).map_id, ((tor n).obj S.X₁).map_id,
    Category.id_comp, Category.comp_id] at h
  exact h

/-- A projective resolution computes Tor naturally in the right module. -/
private def torResolutionIso (P : ProjectiveResolution F) (n : ℕ) :
    (tor n).flip.obj F ≅ tensorChainComplex P.complex ⋙ homologyFunctor _ _ n :=
  NatIso.ofComponents (fun G ↦ P.isoLeftDerivedObj (tensor.obj G) n)
    (fun f ↦ tor_map_app_comp_isoLeftDerivedObj_hom f P n)

@[reassoc]
private theorem torConnecting_comp_resolutionIso_hom (hS : S.ShortExact)
    (P : ProjectiveResolution F) (n : ℕ) :
    torConnecting hS F n ≫ (torResolutionIso P n).hom.app S.X₁ =
      (torResolutionIso P (n + 1)).hom.app S.X₃ ≫
        (shortExact_map_tensorChainComplex P.complex P.projective hS).δ (n + 1) n rfl := by
  rw [torConnecting_eq hS P n]
  let e := P.isoLeftDerivedObj (tensor.obj S.X₁) n
  let e' := P.isoLeftDerivedObj (tensor.obj S.X₃) (n + 1)
  let δ := (shortExact_map_tensorChainComplex P.complex P.projective hS).δ (n + 1) n rfl
  calc
    _ = e'.hom ≫ δ ≫ e.inv ≫ e.hom :=
      (Category.assoc _ _ _).trans (e'.hom ≫= Category.assoc _ _ _)
    _ = _ := e'.hom ≫= (δ ≫= e.inv_hom_id).trans (Category.comp_id δ)

/-- The connecting map is natural in morphisms of short exact sequences. -/
@[reassoc]
theorem torConnecting_naturality_shortComplex (hS : S.ShortExact) (hS' : S'.ShortExact)
    (φ : S ⟶ S') (F : ModCat.{w} C) (n : ℕ) :
    ((tor (n + 1)).map φ.τ₃).app F ≫ torConnecting hS' F n =
      torConnecting hS F n ≫ ((tor n).map φ.τ₁).app F := by
  let P := projectiveResolution F
  rw [← cancel_mono ((torResolutionIso P n).hom.app S'.X₁), Category.assoc,
    Category.assoc, torConnecting_comp_resolutionIso_hom]
  have h₁ := (torResolutionIso P n).hom.naturality φ.τ₁
  have h₃ := (torResolutionIso P (n + 1)).hom.naturality φ.τ₃
  simp only [Functor.flip_obj_map] at h₁ h₃
  rw [h₁, torConnecting_comp_resolutionIso_hom_assoc, reassoc_of% h₃]
  exact (torResolutionIso P (n + 1)).hom.app S.X₃ ≫=
    (HomologySequence.δ_naturality ((tensorChainComplex P.complex).mapShortComplex.map φ)
      (shortExact_map_tensorChainComplex P.complex P.projective hS)
      (shortExact_map_tensorChainComplex P.complex P.projective hS') (n + 1) n rfl).symm

open ComposableArrows in
/-- The six consecutive terms of the Tor sequence in degrees `n + 1` and `n` are exact. -/
theorem tor_exact (hS : S.ShortExact) (F : ModCat.{w} C) (n : ℕ) :
    (mk₅ (((tor (n + 1)).map S.f).app F) (((tor (n + 1)).map S.g).app F)
      (torConnecting hS F n) (((tor n).map S.f).app F) (((tor n).map S.g).app F)).Exact := by
  let P := projectiveResolution F
  let e := torResolutionIso P (n + 1)
  let e' := torResolutionIso P n
  have hT := shortExact_map_tensorChainComplex P.complex P.projective hS
  refine exact_of_iso (Iso.symm ?_) (HomologySequence.composableArrows₅_exact hT (n + 1) n rfl)
  exact isoMk₅
    (e.app S.X₁) (e.app S.X₂) (e.app S.X₃) (e'.app S.X₁) (e'.app S.X₂) (e'.app S.X₃)
    (e.hom.naturality S.f) (e.hom.naturality S.g)
    (torConnecting_comp_resolutionIso_hom hS P n) (e'.hom.naturality S.f) (e'.hom.naturality S.g)

/-- The degree-one boundary with codomain written as the coend tensor product. -/
def torConnectingToTensor (hS : S.ShortExact) (F : ModCat.{w} C) :
    ((tor 1).obj S.X₃).obj F ⟶ tensorObj S.X₁ F :=
  torConnecting hS F 0 ≫ (fromTorZero.app S.X₁).app F

theorem torConnectingToTensor_def (hS : S.ShortExact) (F : ModCat.{w} C) :
    torConnectingToTensor hS F = torConnecting hS F 0 ≫ (fromTorZero.app S.X₁).app F :=
  (rfl)

/-- The degree-one boundary followed by the tensor of the inclusion is zero. -/
@[reassoc (attr := simp)]
theorem torConnectingToTensor_comp (hS : S.ShortExact) (F : ModCat.{w} C) :
    torConnectingToTensor hS F ≫ (tensor.map S.f).app F = 0 := by
  have hz : torConnecting hS F 0 ≫ ((tor 0).map S.f).app F = 0 :=
    (tor_exact hS F 0).zero 2
  rw [torConnectingToTensor_def, Category.assoc, ← NatTrans.comp_app, ← fromTorZero.naturality,
    NatTrans.comp_app, ← Category.assoc, hz, zero_comp]

/-- The Tor sequence is exact at the first tensor product. -/
theorem tor_exactAt_tensor (hS : S.ShortExact) (F : ModCat.{w} C) :
    (ShortComplex.mk (torConnectingToTensor hS F) ((tensor.map S.f).app F)
      (torConnectingToTensor_comp hS F)).Exact := by
  let e := ((flipFunctor _ _ _).mapIso (asIso fromTorZero)).app F
  have h := tor_exact hS F 0
  refine ShortComplex.exact_of_iso (S₁ := h.sc 2)
    (ShortComplex.isoMk (Iso.refl _) (e.app S.X₁) (e.app S.X₂) ?_ ?_) (h.exact 2)
  · simp only [Iso.refl_hom, Category.id_comp]
    exact torConnectingToTensor_def hS F
  · exact (e.hom.naturality S.f).symm

private theorem mono_torConnectingToTensor (hS : S.ShortExact) (F : ModCat.{w} C)
    (h₂ : IsZero (((tor 1).obj S.X₂).obj F)) : Mono (torConnectingToTensor hS F) := by
  have h := tor_exact hS F 0
  have hmono : Mono (torConnecting hS F 0) := (h.exact 1).mono_g (h₂.eq_of_src _ _)
  rw [torConnectingToTensor_def]
  infer_instance

/-- If the middle right module has zero `Tor₁` against `F`, then the boundary identifies
`Tor₁(S.X₃, F)` with the kernel of the tensor of the inclusion. -/
def torOneIsoKernel (hS : S.ShortExact) (F : ModCat.{w} C)
    (h₂ : IsZero (((tor 1).obj S.X₂).obj F)) :
    ((tor 1).obj S.X₃).obj F ≅ kernel ((tensor.map S.f).app F) :=
  have := mono_torConnectingToTensor hS F h₂
  (tor_exactAt_tensor hS F).fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

@[reassoc (attr := simp)]
theorem torOneIsoKernel_hom_comp_ι (hS : S.ShortExact) (F : ModCat.{w} C)
    (h₂ : IsZero (((tor 1).obj S.X₂).obj F)) :
    (torOneIsoKernel hS F h₂).hom ≫ kernel.ι ((tensor.map S.f).app F) =
      torConnectingToTensor hS F := by
  have := mono_torConnectingToTensor hS F h₂
  exact IsLimit.conePointUniqueUpToIso_hom_comp (tor_exactAt_tensor hS F).fIsKernel
    (limit.isLimit _) WalkingParallelPair.zero

end TauCeti.ModCat
