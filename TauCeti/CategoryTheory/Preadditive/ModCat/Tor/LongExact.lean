/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomologySequence
public import TauCeti.Algebra.Homology.Functor.AsFunctor
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Balance
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Basic

import Mathlib.Algebra.Homology.HomologySequenceLemmas
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Adjunction
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Projective

/-!
# The long exact sequences for Tor

Tensoring a short exact sequence of right modules with a projective resolution of a left
module gives a degreewise short exact sequence of complexes
(`TauCeti.ModCat.shortExact_map_tensorChainComplex`, with the mirror statement for left modules
`TauCeti.ModCat.shortExact_map_tensorComplex`). Its homology sequence yields
`CategoryTheory.ShortComplex.ShortExact.torConnecting`, natural in the short exact sequence
and the left module. The degree-zero comparison with tensor identifies the end of the sequence,
which gives the usual kernel description of `Tor₁` when `Tor₁(S.X₂, F)` vanishes for the
middle right module `S.X₂` and the left module `F`. Dimension shifting along projective
presentations gives `TauCeti.ModCat.isZero_tor_succ_of_le`: if `Tor_{n+1}(-, F)` vanishes, so does
`Tor_{m+1}(-, F)` for every `m ≥ n`.

In the left module, `Tor` is computed by tensoring a projective resolution of the right module `G`
(by balance), so a short exact sequence of left modules has the connecting map
`CategoryTheory.ShortComplex.ShortExact.torConnectingObj`, natural in the short exact sequence and
the right module. It is an isomorphism `Tor_{n+1}(G, S.X₃) ≅ Tor_n(G, S.X₁)` when
`Tor_{n+1}(G, S.X₂)` vanishes and `Tor_n(G, S.f)` is zero
(`CategoryTheory.ShortComplex.ShortExact.isIso_torConnectingObj`). In degree one this gives
`CategoryTheory.ShortComplex.ShortExact.torOneIsoTensorObjKernel`: if `Tor₁(G, S.X₂)` vanishes,
then `Tor₁(G, S.X₃)` is the kernel of `G ⊗_C S.X₁ ⟶ G ⊗_C S.X₂`.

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

-- The value at `G` is definitionally the complex used by `ProjectiveResolution.isoLeftDerivedObj`,
-- allowing the comparison maps in `torConnecting_eq` to compose directly with the boundary.
/-- The functor sending a right module `G` to the chain complex obtained by tensoring `G`
with each term and differential of `K`. -/
@[expose]
def tensorChainComplex (K : ChainComplex (ModCat.{w} C) ℕ) :
    ModCat.{w} Cᵒᵖ ⥤ ChainComplex AddCommGrpCat.{w} ℕ :=
  ((tensor.flip.mapHomologicalComplex _).obj K).asFunctor

instance (K : ChainComplex (ModCat.{w} C) ℕ) : (tensorChainComplex K).Additive :=
  inferInstanceAs ((tensor.flip.mapHomologicalComplex _).obj K).asFunctor.Additive

/-- Tensoring a short exact sequence of right modules with a complex of projective left
modules gives a short exact sequence of complexes. -/
theorem shortExact_map_tensorChainComplex (K : ChainComplex (ModCat.{w} C) ℕ)
    (hK : ∀ n, Projective (K.X n)) {S : ShortComplex (ModCat.{w} Cᵒᵖ)}
    (hS : S.ShortExact) : (S.map (tensorChainComplex K)).ShortExact :=
  -- In degree `n` the complex functor is the tensor with the projective module `K.X n`.
  HomologicalComplex.shortExact_map_asFunctor ((tensor.flip.mapHomologicalComplex _).obj K) hS
    (fun n ↦ have := hK n; inferInstanceAs (tensor.flip.obj (K.X n)).PreservesMonomorphisms)
    fun n ↦ inferInstanceAs (PreservesColimit _ (tensor.flip.obj (K.X n)))

/-- Tensoring a short exact sequence of left modules with a complex of projective right modules
gives a short exact sequence of complexes. -/
theorem shortExact_map_tensorComplex (K : ChainComplex (ModCat.{w} Cᵒᵖ) ℕ)
    (hK : ∀ n, Projective (K.X n)) {S : ShortComplex (ModCat.{w} C)} (hS : S.ShortExact) :
    (S.map ((tensor.mapHomologicalComplex _).obj K).asFunctor).ShortExact :=
  -- In degree `n` the complex functor is the tensor with the projective right module `K.X n`.
  HomologicalComplex.shortExact_map_asFunctor ((tensor.mapHomologicalComplex _).obj K) hS
    (fun n ↦ have := hK n; inferInstanceAs (tensor.obj (K.X n)).PreservesMonomorphisms)
    fun n ↦ inferInstanceAs (PreservesColimit _ (tensor.obj (K.X n)))

/-- A projective resolution computes Tor naturally in the right module. -/
@[expose, simps! hom_app]
def torResolutionIso {F : ModCat.{w} C} (P : ProjectiveResolution F) (n : ℕ) :
    (tor n).flip.obj F ≅ tensorChainComplex P.complex ⋙ HomologicalComplex.homologyFunctor _ _ n :=
  NatIso.ofComponents (fun G ↦ P.isoLeftDerivedObj (tensor.obj G) n)
    (fun f ↦ tor_map_app_comp_isoLeftDerivedObj_hom f P n)

end TauCeti.ModCat

namespace CategoryTheory.ShortComplex.ShortExact

open TauCeti (ModCat)
open TauCeti.ModCat (tensor tensorObj tor fromTorZero tensorChainComplex
  shortExact_map_tensorChainComplex torResolutionIso torResolutionIso_hom_app)

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]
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
  torConnectingOfResolution hS (CategoryTheory.projectiveResolution F) n

private theorem torConnecting_resolution_naturality (hS : S.ShortExact)
    (P : ProjectiveResolution F) (Q : ProjectiveResolution F') (f : F ⟶ F') (n : ℕ) :
    ((tor (n + 1)).obj S.X₃).map f ≫ torConnectingOfResolution hS Q n =
      torConnectingOfResolution hS P n ≫ ((tor n).obj S.X₁).map f := by
  let φ := ProjectiveResolution.lift f P Q
  have hφ := ProjectiveResolution.lift_commutes_zero f P Q
  have h₃ := P.isoLeftDerivedObj_hom_naturality f Q φ hφ (tensor.obj S.X₃) (n + 1)
  have h₁ := P.isoLeftDerivedObj_inv_naturality f Q φ hφ (tensor.obj S.X₁) n
  let τ : tensorChainComplex P.complex ⟶ tensorChainComplex Q.complex :=
    complexOfFunctorsToFunctorToComplex.map ((tensor.flip.mapHomologicalComplex _).map φ)
  let φS := S.mapNatTrans τ
  have hδ := HomologySequence.δ_naturality φS
    (shortExact_map_tensorChainComplex P.complex P.projective hS)
    (shortExact_map_tensorChainComplex Q.complex Q.projective hS) (n + 1) n rfl
  let eP₃ := P.isoLeftDerivedObj (tensor.obj S.X₃) (n + 1)
  let eP₁ := P.isoLeftDerivedObj (tensor.obj S.X₁) n
  let eQ₃ := Q.isoLeftDerivedObj (tensor.obj S.X₃) (n + 1)
  let eQ₁ := Q.isoLeftDerivedObj (tensor.obj S.X₁) n
  let δP := (shortExact_map_tensorChainComplex P.complex P.projective hS).δ (n + 1) n rfl
  let δQ := (shortExact_map_tensorChainComplex Q.complex Q.projective hS).δ (n + 1) n rfl
  let m₃ := HomologicalComplex.homologyMap φS.τ₃ (n + 1)
  let m₁ := HomologicalComplex.homologyMap φS.τ₁ n
  let f₃ := ((tensor.obj S.X₃).leftDerived (n + 1)).map f
  let f₁ := ((tensor.obj S.X₁).leftDerived n).map f
  -- State the chain of equalities using the left-derived maps that compute the Tor maps.
  exact calc
    f₃ ≫ eQ₃.hom ≫ δQ ≫ eQ₁.inv = eP₃.hom ≫ m₃ ≫ δQ ≫ eQ₁.inv :=
      (reassoc_of% h₃) (δQ ≫ eQ₁.inv)
    _ = eP₃.hom ≫ δP ≫ m₁ ≫ eQ₁.inv := eP₃.hom ≫= (reassoc_of% hδ.symm) eQ₁.inv
    _ = eP₃.hom ≫ δP ≫ eP₁.inv ≫ f₁ := eP₃.hom ≫= (δP ≫= h₁.symm)
    _ = (eP₃.hom ≫ δP ≫ eP₁.inv) ≫ f₁ :=
      (eP₃.hom ≫= (Category.assoc δP eP₁.inv f₁).symm).trans (Category.assoc _ _ _).symm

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
  have h := torConnecting_resolution_naturality hS P (CategoryTheory.projectiveResolution F) (𝟙 F) n
  rw [((tor (n + 1)).obj S.X₃).map_id, ((tor n).obj S.X₁).map_id,
    Category.id_comp, Category.comp_id] at h
  exact h

@[reassoc]
private theorem torConnecting_comp_resolutionIso_hom (hS : S.ShortExact)
    (P : ProjectiveResolution F) (n : ℕ) :
    torConnecting hS F n ≫ (torResolutionIso P n).hom.app S.X₁ =
      (torResolutionIso P (n + 1)).hom.app S.X₃ ≫
        (shortExact_map_tensorChainComplex P.complex P.projective hS).δ (n + 1) n rfl := by
  rw [torConnecting_eq hS P n, torResolutionIso_hom_app, torResolutionIso_hom_app]
  exact ((P.isoLeftDerivedObj (tensor.obj S.X₁) n).comp_inv_eq.mp (Category.assoc _ _ _)).symm

/-- The connecting map is natural in morphisms of short exact sequences. -/
@[reassoc]
theorem torConnecting_naturality_shortComplex (hS : S.ShortExact) (hS' : S'.ShortExact)
    (φ : S ⟶ S') (F : ModCat.{w} C) (n : ℕ) :
    ((tor (n + 1)).map φ.τ₃).app F ≫ torConnecting hS' F n =
      torConnecting hS F n ≫ ((tor n).map φ.τ₁).app F := by
  let P := CategoryTheory.projectiveResolution F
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
  let P := CategoryTheory.projectiveResolution F
  let e := torResolutionIso P (n + 1)
  let e' := torResolutionIso P n
  have hT := shortExact_map_tensorChainComplex P.complex P.projective hS
  refine ComposableArrows.exact_of_iso (Iso.symm ?_)
    (HomologySequence.composableArrows₅_exact hT (n + 1) n rfl)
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

/-- The degree-one boundary to the coend tensor product is natural in the left module. -/
@[reassoc]
theorem torConnectingToTensor_naturality (hS : S.ShortExact) (f : F ⟶ F') :
    ((tor 1).obj S.X₃).map f ≫ hS.torConnectingToTensor F' =
      hS.torConnectingToTensor F ≫ (tensor.obj S.X₁).map f := by
  simp only [torConnectingToTensor_def, torConnecting_naturality_assoc, Category.assoc,
    (fromTorZero.app S.X₁).naturality]

/-- The degree-one boundary to the coend tensor product is natural in maps of short exact
sequences. -/
@[reassoc]
theorem torConnectingToTensor_naturality_shortComplex (hS : S.ShortExact) (hS' : S'.ShortExact)
    (φ : S ⟶ S') (F : ModCat.{w} C) :
    ((tor 1).map φ.τ₃).app F ≫ hS'.torConnectingToTensor F =
      hS.torConnectingToTensor F ≫ (tensor.map φ.τ₁).app F := by
  have h := congrArg (fun α ↦ α.app F) (fromTorZero.naturality φ.τ₁)
  simp only [NatTrans.comp_app] at h
  rw [torConnectingToTensor_def, torConnectingToTensor_def,
    torConnecting_naturality_shortComplex_assoc hS hS' φ F 0, Category.assoc, h]

/-- The degree-one boundary followed by the tensor of the inclusion is zero. -/
@[reassoc (attr := simp)]
theorem torConnectingToTensor_comp (hS : S.ShortExact) (F : ModCat.{w} C) :
    torConnectingToTensor hS F ≫ (tensor.map S.f).app F = 0 := by
  have hz : torConnecting hS F 0 ≫ ((tor 0).map S.f).app F = 0 :=
    (tor_exact hS F 0).zero 2
  rw [torConnectingToTensor_def, Category.assoc, ← NatTrans.comp_app, ← fromTorZero.naturality,
    NatTrans.comp_app, ← Category.assoc, hz, zero_comp]

/-- The Tor sequence is exact at the first tensor product. -/
theorem torConnectingToTensor_exact (hS : S.ShortExact) (F : ModCat.{w} C) :
    (ShortComplex.mk (torConnectingToTensor hS F) ((tensor.map S.f).app F)
      (torConnectingToTensor_comp hS F)).Exact := by
  have h := tor_exact hS F 0
  refine ShortComplex.exact_of_iso (S₁ := h.sc 2)
    (ShortComplex.isoMk (Iso.refl _) (asIso ((fromTorZero.app S.X₁).app F))
      (asIso ((fromTorZero.app S.X₂).app F)) ?_ ?_) (h.exact 2)
  · rw [Iso.refl_hom, Category.id_comp, asIso_hom]
    exact torConnectingToTensor_def hS F
  · rw [asIso_hom, asIso_hom]
    have h := congrArg (fun α ↦ α.app F) (fromTorZero.naturality S.f)
    simp only [NatTrans.comp_app] at h
    exact h.symm

/-- If `Tor₁(S.X₃, F)` vanishes, then tensoring with `F` preserves the monomorphism `S.f`. -/
theorem mono_tensor_map_app_of_isZero_tor_one (hS : S.ShortExact) (F : ModCat.{w} C)
    (h₃ : IsZero (((tor 1).obj S.X₃).obj F)) : Mono ((tensor.map S.f).app F) :=
  (torConnectingToTensor_exact hS F).mono_g (h₃.eq_of_src _ _)

private theorem mono_torConnectingToTensor (hS : S.ShortExact) (F : ModCat.{w} C)
    (h₂ : IsZero (((tor 1).obj S.X₂).obj F)) : Mono (torConnectingToTensor hS F) := by
  have h := tor_exact hS F 0
  have hmono : Mono (torConnecting hS F 0) := (h.exact 1).mono_g (h₂.eq_of_src _ _)
  rw [torConnectingToTensor_def]
  infer_instance

/-- If the middle right module has zero `Tor₁` against `F`, then the boundary identifies
`Tor₁(S.X₃, F)` with the kernel of the tensor of the inclusion. -/
def torOneIsoTensorKernel (hS : S.ShortExact) (F : ModCat.{w} C)
    (h₂ : IsZero (((tor 1).obj S.X₂).obj F)) :
    ((tor 1).obj S.X₃).obj F ≅ kernel ((tensor.map S.f).app F) :=
  have := mono_torConnectingToTensor hS F h₂
  (torConnectingToTensor_exact hS F).fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

/-- Composing the Tor kernel isomorphism with the kernel inclusion recovers the boundary. -/
@[reassoc (attr := simp)]
theorem torOneIsoTensorKernel_hom_comp_ι (hS : S.ShortExact) (F : ModCat.{w} C)
    (h₂ : IsZero (((tor 1).obj S.X₂).obj F)) :
    (torOneIsoTensorKernel hS F h₂).hom ≫ kernel.ι ((tensor.map S.f).app F) =
      torConnectingToTensor hS F := by
  have := mono_torConnectingToTensor hS F h₂
  exact IsLimit.conePointUniqueUpToIso_hom_comp (torConnectingToTensor_exact hS F).fIsKernel
    (limit.isLimit _) WalkingParallelPair.zero

/-- The degree-one Tor kernel isomorphism is natural in the left module. -/
@[reassoc]
theorem torOneIsoTensorKernel_hom_naturality (hS : S.ShortExact) (f : F ⟶ F')
    (h₂ : IsZero (((tor 1).obj S.X₂).obj F)) (h₂' : IsZero (((tor 1).obj S.X₂).obj F')) :
    ((tor 1).obj S.X₃).map f ≫ (hS.torOneIsoTensorKernel F' h₂').hom =
      (hS.torOneIsoTensorKernel F h₂).hom ≫
        kernel.map ((tensor.map S.f).app F) ((tensor.map S.f).app F')
          ((tensor.obj S.X₁).map f) ((tensor.obj S.X₂).map f)
          ((tensor.map S.f).naturality f).symm := by
  rw [← cancel_mono (kernel.ι ((tensor.map S.f).app F'))]
  simpa only [Category.assoc, kernel.lift_ι, torOneIsoTensorKernel_hom_comp_ι,
    torOneIsoTensorKernel_hom_comp_ι_assoc] using hS.torConnectingToTensor_naturality f

/-- The degree-one Tor kernel isomorphism is natural in maps of short exact sequences. -/
@[reassoc]
theorem torOneIsoTensorKernel_hom_naturality_shortComplex (hS : S.ShortExact) (hS' : S'.ShortExact)
    (φ : S ⟶ S') (F : ModCat.{w} C)
    (h₂ : IsZero (((tor 1).obj S.X₂).obj F)) (h₂' : IsZero (((tor 1).obj S'.X₂).obj F)) :
    ((tor 1).map φ.τ₃).app F ≫ (hS'.torOneIsoTensorKernel F h₂').hom =
      (hS.torOneIsoTensorKernel F h₂).hom ≫
        kernel.map ((tensor.map S.f).app F) ((tensor.map S'.f).app F)
          ((tensor.map φ.τ₁).app F) ((tensor.map φ.τ₂).app F)
          (by simp only [← NatTrans.comp_app, ← Functor.map_comp, φ.comm₁₂]) := by
  rw [← cancel_mono (kernel.ι ((tensor.map S'.f).app F))]
  simpa only [Category.assoc, kernel.lift_ι, torOneIsoTensorKernel_hom_comp_ι,
    torOneIsoTensorKernel_hom_comp_ι_assoc] using
    hS.torConnectingToTensor_naturality_shortComplex hS' φ F

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.ShortComplex.ShortExact

open TauCeti (ModCat)
open TauCeti.ModCat (tensor tensorObj tor fromTorZero torObjIsoHomologyRight
  torIsoHomologyRight_hom_naturality_right shortExact_map_tensorComplex)

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]
variable {S S' : ShortComplex (ModCat.{w} C)} {G G' : ModCat.{w} Cᵒᵖ}

private def torConnectingObjOfResolution (hS : S.ShortExact) (P : ProjectiveResolution G)
    (n : ℕ) : ((tor (n + 1)).obj G).obj S.X₃ ⟶ ((tor n).obj G).obj S.X₁ :=
  ((torObjIsoHomologyRight P (n + 1)).app S.X₃).hom ≫
    (shortExact_map_tensorComplex P.complex P.projective hS).δ (n + 1) n rfl ≫
    ((torObjIsoHomologyRight P n).app S.X₁).inv

/-- The connecting map in the long exact sequence of `Tor` for a short exact sequence of left
modules, computed by tensoring the short exact sequence with the projective resolution of the
right module `G` chosen by `projectiveResolution`. -/
def torConnectingObj (hS : S.ShortExact) (G : ModCat.{w} Cᵒᵖ) (n : ℕ) :
    ((tor (n + 1)).obj G).obj S.X₃ ⟶ ((tor n).obj G).obj S.X₁ :=
  torConnectingObjOfResolution hS (CategoryTheory.projectiveResolution G) n

private theorem torConnectingObj_resolution_naturality (hS : S.ShortExact)
    (P : ProjectiveResolution G) (Q : ProjectiveResolution G') (g : G ⟶ G') (n : ℕ) :
    ((tor (n + 1)).map g).app S.X₃ ≫ torConnectingObjOfResolution hS Q n =
      torConnectingObjOfResolution hS P n ≫ ((tor n).map g).app S.X₁ := by
  let φ := ProjectiveResolution.lift g P Q
  have hφ := ProjectiveResolution.lift_commutes_zero g P Q
  have h₃ := torIsoHomologyRight_hom_naturality_right g P Q φ hφ S.X₃ (n + 1)
  have h₁ := torIsoHomologyRight_hom_naturality_right g P Q φ hφ S.X₁ n
  let τ : ((tensor.mapHomologicalComplex _).obj P.complex).asFunctor ⟶
      ((tensor.mapHomologicalComplex _).obj Q.complex).asFunctor :=
    complexOfFunctorsToFunctorToComplex.map ((tensor.mapHomologicalComplex _).map φ)
  have hδ := HomologySequence.δ_naturality (S.mapNatTrans τ)
    (shortExact_map_tensorComplex P.complex P.projective hS)
    (shortExact_map_tensorComplex Q.complex Q.projective hS) (n + 1) n rfl
  -- Transport `h₁` to the inverses of the identifications with homology.
  have h₁' : HomologicalComplex.homologyMap (S.mapNatTrans τ).τ₁ n ≫
      ((torObjIsoHomologyRight Q n).app S.X₁).inv =
      ((torObjIsoHomologyRight P n).app S.X₁).inv ≫ ((tor n).map g).app S.X₁ := by
    rw [eq_comm, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h₁
  simp only [torConnectingObjOfResolution, Category.assoc]
  rw [← h₁', reassoc_of% hδ]
  exact (reassoc_of% h₃) _

/-- The connecting map is natural in the right module. -/
@[reassoc]
theorem torConnectingObj_naturality (hS : S.ShortExact) (g : G ⟶ G') (n : ℕ) :
    ((tor (n + 1)).map g).app S.X₃ ≫ hS.torConnectingObj G' n =
      hS.torConnectingObj G n ≫ ((tor n).map g).app S.X₁ :=
  torConnectingObj_resolution_naturality hS _ _ g n

/-- Compute the connecting map with any projective resolution of the right module. -/
theorem torConnectingObj_eq (hS : S.ShortExact) (P : ProjectiveResolution G) (n : ℕ) :
    hS.torConnectingObj G n =
      ((torObjIsoHomologyRight P (n + 1)).app S.X₃).hom ≫
        (shortExact_map_tensorComplex P.complex P.projective hS).δ (n + 1) n rfl ≫
        ((torObjIsoHomologyRight P n).app S.X₁).inv := by
  have h := torConnectingObj_resolution_naturality hS P (CategoryTheory.projectiveResolution G)
    (𝟙 G) n
  rw [(tor (n + 1)).map_id, (tor n).map_id, NatTrans.id_app, NatTrans.id_app,
    Category.id_comp, Category.comp_id] at h
  exact h

/-- The connecting map is natural in morphisms of short exact sequences. -/
@[reassoc]
theorem torConnectingObj_naturality_shortComplex (hS : S.ShortExact) (hS' : S'.ShortExact)
    (φ : S ⟶ S') (G : ModCat.{w} Cᵒᵖ) (n : ℕ) :
    ((tor (n + 1)).obj G).map φ.τ₃ ≫ hS'.torConnectingObj G n =
      hS.torConnectingObj G n ≫ ((tor n).obj G).map φ.τ₁ := by
  have hδ := HomologySequence.δ_naturality
    ((((tensor.mapHomologicalComplex _).obj
      (CategoryTheory.projectiveResolution G).complex).asFunctor).mapShortComplex.map φ)
    (shortExact_map_tensorComplex _ (CategoryTheory.projectiveResolution G).projective hS)
    (shortExact_map_tensorComplex _ (CategoryTheory.projectiveResolution G).projective hS')
    (n + 1) n rfl
  have h₃ :=
    (torObjIsoHomologyRight (CategoryTheory.projectiveResolution G) (n + 1)).hom.naturality φ.τ₃
  have h₁ := (torObjIsoHomologyRight (CategoryTheory.projectiveResolution G) n).inv.naturality φ.τ₁
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at h₃ h₁
  simp only [Functor.mapShortComplex_map_τ₁, Functor.mapShortComplex_map_τ₃] at hδ
  simp only [torConnectingObj, torConnectingObjOfResolution, Iso.app_hom, Iso.app_inv,
    Category.assoc]
  rw [reassoc_of% h₃, ← h₁, reassoc_of% hδ]

private theorem torConnectingObj_comp_torObjIsoHomologyRight_hom (hS : S.ShortExact)
    (G : ModCat.{w} Cᵒᵖ) (n : ℕ) :
    hS.torConnectingObj G n ≫
        (torObjIsoHomologyRight (CategoryTheory.projectiveResolution G) n).hom.app S.X₁ =
      (torObjIsoHomologyRight (CategoryTheory.projectiveResolution G) (n + 1)).hom.app S.X₃ ≫
        (shortExact_map_tensorComplex _ (CategoryTheory.projectiveResolution G).projective
          hS).δ (n + 1) n rfl := by
  simp only [torConnectingObj, torConnectingObjOfResolution, Iso.app_hom, Iso.app_inv,
    Category.assoc, Iso.inv_hom_id_app]
  exact _ ≫= Category.comp_id _

open ComposableArrows in
/-- The six consecutive terms of the `Tor` sequence in the left module in degrees `n + 1` and `n`
are exact. -/
theorem tor_obj_exact (hS : S.ShortExact) (G : ModCat.{w} Cᵒᵖ) (n : ℕ) :
    (mk₅ (((tor (n + 1)).obj G).map S.f) (((tor (n + 1)).obj G).map S.g)
      (hS.torConnectingObj G n) (((tor n).obj G).map S.f) (((tor n).obj G).map S.g)).Exact := by
  let Q := CategoryTheory.projectiveResolution G
  let e := torObjIsoHomologyRight Q (n + 1)
  let e' := torObjIsoHomologyRight Q n
  have hT := shortExact_map_tensorComplex Q.complex Q.projective hS
  refine ComposableArrows.exact_of_iso (Iso.symm ?_)
    (HomologySequence.composableArrows₅_exact hT (n + 1) n rfl)
  exact isoMk₅
    (e.app S.X₁) (e.app S.X₂) (e.app S.X₃) (e'.app S.X₁) (e'.app S.X₂) (e'.app S.X₃)
    (e.hom.naturality S.f) (e.hom.naturality S.g)
    (torConnectingObj_comp_torObjIsoHomologyRight_hom hS G n) (e'.hom.naturality S.f)
    (e'.hom.naturality S.g)

/-- **Dimension shifting in the left module.** If `Tor_{n+1}(G, S.X₂)` vanishes and
`Tor_n(G, S.f)` is zero, then the connecting map `Tor_{n+1}(G, S.X₃) ⟶ Tor_n(G, S.X₁)` is an
isomorphism. Both hypotheses hold for every `n ≥ 1` when `S.X₂` is projective. -/
theorem isIso_torConnectingObj (hS : S.ShortExact) (G : ModCat.{w} Cᵒᵖ) (n : ℕ)
    (h₂ : IsZero (((tor (n + 1)).obj G).obj S.X₂)) (hf : ((tor n).obj G).map S.f = 0) :
    IsIso (hS.torConnectingObj G n) :=
  (hS.tor_obj_exact G n).isIso_map' 1 (by decide) (h₂.eq_of_src _ _) hf

/-- The degree-one boundary of `Tor` in the left module, with codomain written as the coend tensor
product: the connecting map `Tor₁(G, S.X₃) ⟶ Tor₀(G, S.X₁) ≅ G ⊗_C S.X₁`. -/
def torConnectingToTensorObj (hS : S.ShortExact) (G : ModCat.{w} Cᵒᵖ) :
    ((tor 1).obj G).obj S.X₃ ⟶ tensorObj G S.X₁ :=
  hS.torConnectingObj G 0 ≫ (fromTorZero.app G).app S.X₁

theorem torConnectingToTensorObj_def (hS : S.ShortExact) (G : ModCat.{w} Cᵒᵖ) :
    hS.torConnectingToTensorObj G = hS.torConnectingObj G 0 ≫ (fromTorZero.app G).app S.X₁ :=
  (rfl)

/-- The degree-one boundary to the coend tensor product is natural in the right module. -/
@[reassoc]
theorem torConnectingToTensorObj_naturality (hS : S.ShortExact) (g : G ⟶ G') :
    ((tor 1).map g).app S.X₃ ≫ hS.torConnectingToTensorObj G' =
      hS.torConnectingToTensorObj G ≫ (tensor.map g).app S.X₁ := by
  have h := congrArg (fun α ↦ α.app S.X₁) (fromTorZero.naturality g)
  simp only [NatTrans.comp_app] at h
  rw [torConnectingToTensorObj_def, torConnectingToTensorObj_def,
    torConnectingObj_naturality_assoc, Category.assoc, h]

/-- The degree-one boundary to the coend tensor product is natural in maps of short exact
sequences. -/
@[reassoc]
theorem torConnectingToTensorObj_naturality_shortComplex (hS : S.ShortExact)
    (hS' : S'.ShortExact) (φ : S ⟶ S') (G : ModCat.{w} Cᵒᵖ) :
    ((tor 1).obj G).map φ.τ₃ ≫ hS'.torConnectingToTensorObj G =
      hS.torConnectingToTensorObj G ≫ (tensor.obj G).map φ.τ₁ := by
  rw [torConnectingToTensorObj_def, torConnectingToTensorObj_def,
    torConnectingObj_naturality_shortComplex_assoc hS hS' φ G 0, Category.assoc,
    (fromTorZero.app G).naturality]

/-- The degree-one boundary followed by `G ⊗_C S.f` is zero. -/
@[reassoc (attr := simp)]
theorem torConnectingToTensorObj_comp (hS : S.ShortExact) (G : ModCat.{w} Cᵒᵖ) :
    hS.torConnectingToTensorObj G ≫ (tensor.obj G).map S.f = 0 := by
  have hz : hS.torConnectingObj G 0 ≫ ((tor 0).obj G).map S.f = 0 :=
    (hS.tor_obj_exact G 0).zero 2
  rw [torConnectingToTensorObj_def, Category.assoc, ← (fromTorZero.app G).naturality,
    reassoc_of% hz, zero_comp]

/-- The `Tor` sequence in the left module is exact at the first tensor product. -/
theorem torConnectingToTensorObj_exact (hS : S.ShortExact) (G : ModCat.{w} Cᵒᵖ) :
    (ShortComplex.mk (hS.torConnectingToTensorObj G) ((tensor.obj G).map S.f)
      (hS.torConnectingToTensorObj_comp G)).Exact := by
  have h := hS.tor_obj_exact G 0
  refine ShortComplex.exact_of_iso (S₁ := h.sc 2)
    (ShortComplex.isoMk (Iso.refl _) (asIso ((fromTorZero.app G).app S.X₁))
      (asIso ((fromTorZero.app G).app S.X₂)) ?_ ?_) (h.exact 2)
  · rw [Iso.refl_hom, Category.id_comp, asIso_hom]
    exact torConnectingToTensorObj_def hS G
  · rw [asIso_hom, asIso_hom]
    exact ((fromTorZero.app G).naturality S.f).symm

/-- If `Tor₁(G, S.X₂)` vanishes for the middle left module, then the degree-one boundary
`Tor₁(G, S.X₃) ⟶ G ⊗_C S.X₁` is a monomorphism. -/
theorem mono_torConnectingToTensorObj (hS : S.ShortExact) (G : ModCat.{w} Cᵒᵖ)
    (h₂ : IsZero (((tor 1).obj G).obj S.X₂)) : Mono (hS.torConnectingToTensorObj G) := by
  have : Mono (hS.torConnectingObj G 0) :=
    ((hS.tor_obj_exact G 0).exact 1).mono_g (h₂.eq_of_src _ _)
  rw [torConnectingToTensorObj_def]
  infer_instance

/-- If the middle left module has zero `Tor₁` against `G`, then the boundary of the long exact
sequence of `Tor` in the left module identifies `Tor₁(G, S.X₃)` with the kernel of
`G ⊗_C S.f`. -/
def torOneIsoTensorObjKernel (hS : S.ShortExact) (G : ModCat.{w} Cᵒᵖ)
    (h₂ : IsZero (((tor 1).obj G).obj S.X₂)) :
    ((tor 1).obj G).obj S.X₃ ≅ kernel ((tensor.obj G).map S.f) :=
  have := hS.mono_torConnectingToTensorObj G h₂
  (hS.torConnectingToTensorObj_exact G).fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

/-- Composing the `Tor₁` kernel isomorphism with the kernel inclusion recovers the boundary. -/
@[reassoc (attr := simp)]
theorem torOneIsoTensorObjKernel_hom_comp_ι (hS : S.ShortExact) (G : ModCat.{w} Cᵒᵖ)
    (h₂ : IsZero (((tor 1).obj G).obj S.X₂)) :
    (hS.torOneIsoTensorObjKernel G h₂).hom ≫ kernel.ι ((tensor.obj G).map S.f) =
      hS.torConnectingToTensorObj G := by
  have := hS.mono_torConnectingToTensorObj G h₂
  exact IsLimit.conePointUniqueUpToIso_hom_comp
    (hS.torConnectingToTensorObj_exact G).fIsKernel (limit.isLimit _) WalkingParallelPair.zero

/-- The degree-one `Tor` kernel isomorphism in the left module is natural in the right module. -/
@[reassoc]
theorem torOneIsoTensorObjKernel_hom_naturality (hS : S.ShortExact) (g : G ⟶ G')
    (h₂ : IsZero (((tor 1).obj G).obj S.X₂)) (h₂' : IsZero (((tor 1).obj G').obj S.X₂)) :
    ((tor 1).map g).app S.X₃ ≫ (hS.torOneIsoTensorObjKernel G' h₂').hom =
      (hS.torOneIsoTensorObjKernel G h₂).hom ≫
        kernel.map ((tensor.obj G).map S.f) ((tensor.obj G').map S.f)
          ((tensor.map g).app S.X₁) ((tensor.map g).app S.X₂) ((tensor.map g).naturality S.f) := by
  rw [← cancel_mono (kernel.ι ((tensor.obj G').map S.f))]
  simpa only [Category.assoc, kernel.lift_ι, torOneIsoTensorObjKernel_hom_comp_ι,
    torOneIsoTensorObjKernel_hom_comp_ι_assoc] using hS.torConnectingToTensorObj_naturality g

/-- The degree-one `Tor` kernel isomorphism in the left module is natural in maps of short exact
sequences. -/
@[reassoc]
theorem torOneIsoTensorObjKernel_hom_naturality_shortComplex (hS : S.ShortExact)
    (hS' : S'.ShortExact) (φ : S ⟶ S') (G : ModCat.{w} Cᵒᵖ)
    (h₂ : IsZero (((tor 1).obj G).obj S.X₂)) (h₂' : IsZero (((tor 1).obj G).obj S'.X₂)) :
    ((tor 1).obj G).map φ.τ₃ ≫ (hS'.torOneIsoTensorObjKernel G h₂').hom =
      (hS.torOneIsoTensorObjKernel G h₂).hom ≫
        kernel.map ((tensor.obj G).map S.f) ((tensor.obj G).map S'.f)
          ((tensor.obj G).map φ.τ₁) ((tensor.obj G).map φ.τ₂)
          (by simp only [← Functor.map_comp, φ.comm₁₂]) := by
  rw [← cancel_mono (kernel.ι ((tensor.obj G).map S'.f))]
  simpa only [Category.assoc, kernel.lift_ι, torOneIsoTensorObjKernel_hom_comp_ι,
    torOneIsoTensorObjKernel_hom_comp_ι_assoc] using
    hS.torConnectingToTensorObj_naturality_shortComplex hS' φ G

end CategoryTheory.ShortComplex.ShortExact

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- Dimension shifting: if `Tor_{n+1}(G, F)` vanishes for every right module `G`, then so does
`Tor_{m+1}(G, F)` for every `m ≥ n`. -/
theorem isZero_tor_succ_of_le {F : ModCat.{w} C} {n : ℕ}
    (h : ∀ G : ModCat.{w} Cᵒᵖ, IsZero (((tor (n + 1)).obj G).obj F)) {m : ℕ} (hnm : n ≤ m)
    (G : ModCat.{w} Cᵒᵖ) : IsZero (((tor (m + 1)).obj G).obj F) := by
  induction m, hnm using Nat.le_induction generalizing G with
  | base => exact h G
  | succ m _ ih =>
    have hS := Projective.kernelShortComplex_shortExact G
    -- `Tor_{m+2}(P, F) → Tor_{m+2}(G, F) → Tor_{m+1}(K, F)` is exact.
    exact ((hS.tor_exact F (m + 1)).exact 1).isZero_X₂
      ((isZero_tor_succ_of_projective_right _ F (m + 1)).eq_of_src _ _)
      ((ih _).eq_of_tgt _ _)

end TauCeti.ModCat
