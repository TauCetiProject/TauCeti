/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Single
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Basic

import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.SingleHomology
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Balance
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.LongExact

/-!
# Dimension shifting for Tor in the left module

`Tor` over an essentially small preadditive category `C` is defined by deriving the tensor product
in the left module, but by balance it is also computed by tensoring a projective resolution `Q` of
the right module `G` with the left module. Since tensoring with a projective right module is
exact, a short exact sequence `0 → F₁ → F₂ → F₃ → 0` of left modules gives a short exact sequence
of complexes `Q ⊗_C F₁ → Q ⊗_C F₂ → Q ⊗_C F₃`, and its connecting map identifies
`Tor_{n+2}(G, F₃)` with `Tor_{n+1}(G, F₁)` whenever `Tor_{n+1}(G, F₂)` and `Tor_{n+2}(G, F₂)`
vanish (`CategoryTheory.ShortComplex.ShortExact.isZero_tor_add_two_X₃_iff`).

Iterating along the syzygies of a complex `K` of left modules that is exact in positive degrees
and whose terms have vanishing positive-degree `Tor` (for instance a projective or a flat
resolution) compares `Tor` of the cokernel `K.opcycles 0` in degree `i + k + 1` with `Tor` of the
`k`-th syzygy `K.opcycles k` in degree `i + 1`
(`TauCeti.ModCat.isZero_tor_opcycles_zero_iff`). For a quasi-isomorphism `K ⟶ F[0]` this gives
`Tor_{n+1}(G, F) = 0 ↔ Tor₁(G, K.opcycles n) = 0`
(`TauCeti.ModCat.isZero_tor_succ_iff_isZero_tor_one_opcycles`), the step used to characterize flat
dimension by syzygies. For a projective resolution `P` this is
`CategoryTheory.ProjectiveResolution.isZero_tor_succ_iff_isZero_tor_one_opcycles`.

In degree one the same long exact sequence describes `Tor₁` itself: if `Tor₁(G, F₂)` vanishes, its
boundary identifies `Tor₁(G, F₃)` with the kernel of `G ⊗_C F₁ ⟶ G ⊗_C F₂`, naturally in maps of
short exact sequences (`CategoryTheory.ShortComplex.ShortExact.torOneIsoTensorObjKernel`). This is
the left-module counterpart of `CategoryTheory.ShortComplex.ShortExact.torOneIsoTensorKernel`.

## References

* H. Cartan and S. Eilenberg, *Homological algebra*, Princeton University Press, 1956,
  Chapter VI, Theorem 1.5a, p. 109, for dimension shifting of `Tor` in the second variable along
  a projective presentation.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe w v u

namespace CategoryTheory.ShortComplex.ShortExact

open TauCeti (ModCat)
open TauCeti.ModCat (tensor tor torObjIsoHomologyRight shortExact_map_tensorComplex)

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- Dimension shifting for `Tor` in the left module: in a short exact sequence
`0 → F₁ → F₂ → F₃ → 0` of left modules, if `Tor_{n+1}(G, F₂)` and `Tor_{n+2}(G, F₂)` vanish,
then `Tor_{n+2}(G, F₃)` vanishes exactly when `Tor_{n+1}(G, F₁)` does. -/
theorem isZero_tor_add_two_X₃_iff {S : ShortComplex (ModCat.{w} C)} (hS : S.ShortExact)
    (G : ModCat.{w} Cᵒᵖ) (n : ℕ) (h₁ : IsZero (((tor (n + 1)).obj G).obj S.X₂))
    (h₂ : IsZero (((tor (n + 2)).obj G).obj S.X₂)) :
    IsZero (((tor (n + 2)).obj G).obj S.X₃) ↔ IsZero (((tor (n + 1)).obj G).obj S.X₁) := by
  let Q := CategoryTheory.projectiveResolution G
  let e (m : ℕ) := torObjIsoHomologyRight Q m
  have hT := shortExact_map_tensorComplex Q.complex Q.projective hS
  -- The connecting map `H_{n+2}(Q ⊗ F₃) ⟶ H_{n+1}(Q ⊗ F₁)` is an isomorphism. The homology of
  -- the image of `S` in degree `m` is by definition the value of the functor in `e m`.
  let δ := hT.δIso (n + 2) (n + 1) rfl (h₂.of_iso ((e (n + 2)).app S.X₂).symm)
    (h₁.of_iso ((e (n + 1)).app S.X₂).symm)
  exact ((e (n + 2)).app S.X₃ ≪≫ δ ≪≫ ((e (n + 1)).app S.X₁).symm).isZero_iff

open TauCeti.ModCat (tensorObj fromTorZero)

variable {S S' : ShortComplex (ModCat.{w} C)}

/-- The degree-one boundary of `Tor` in the left module, with codomain the coend tensor product:
the connecting map `Tor₁(G, S.X₃) ⟶ Tor₀(G, S.X₁) ≅ G ⊗_C S.X₁`, computed on the projective
resolution of `G` chosen by `projectiveResolution`. -/
def torOneToTensorObj (hS : S.ShortExact) (G : ModCat.{w} Cᵒᵖ) :
    ((tor 1).obj G).obj S.X₃ ⟶ tensorObj G S.X₁ :=
  ((torObjIsoHomologyRight (CategoryTheory.projectiveResolution G) 1).app S.X₃).hom ≫
    (shortExact_map_tensorComplex _ (CategoryTheory.projectiveResolution G).projective hS).δ
      1 0 rfl ≫
    ((torObjIsoHomologyRight (CategoryTheory.projectiveResolution G) 0).app S.X₁).inv ≫
    (fromTorZero.app G).app S.X₁

/-- The degree-zero part of the resolution comparison, followed by the comparison of `Tor₀` with
the tensor product, is natural in the left module. -/
private theorem torObjIsoHomologyRight_zero_inv_comp_fromTorZero (G : ModCat.{w} Cᵒᵖ)
    {F F' : ModCat.{w} C} (f : F ⟶ F') :
    HomologicalComplex.homologyMap
        ((((tensor.mapHomologicalComplex _).obj
          (CategoryTheory.projectiveResolution G).complex).asFunctor).map f) 0 ≫
      (torObjIsoHomologyRight (CategoryTheory.projectiveResolution G) 0).inv.app F' ≫
        (fromTorZero.app G).app F' =
      (torObjIsoHomologyRight (CategoryTheory.projectiveResolution G) 0).inv.app F ≫
        (fromTorZero.app G).app F ≫ (tensor.obj G).map f := by
  have h := (torObjIsoHomologyRight (CategoryTheory.projectiveResolution G) 0).inv.naturality f
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at h
  rw [reassoc_of% h, (fromTorZero.app G).naturality f]

/-- The degree-one boundary followed by `G ⊗_C S.f` is zero. -/
@[reassoc (attr := simp)]
theorem torOneToTensorObj_comp (hS : S.ShortExact) (G : ModCat.{w} Cᵒᵖ) :
    hS.torOneToTensorObj G ≫ (tensor.obj G).map S.f = 0 := by
  have hT := shortExact_map_tensorComplex _ (CategoryTheory.projectiveResolution G).projective hS
  have h := hT.δ_comp 1 0 rfl
  simp only [ShortComplex.map_f] at h
  simp only [torOneToTensorObj, Category.assoc, Iso.app_inv]
  rw [← torObjIsoHomologyRight_zero_inv_comp_fromTorZero, reassoc_of% h, zero_comp, comp_zero]

private theorem torOneToTensorObj_exact (hS : S.ShortExact) (G : ModCat.{w} Cᵒᵖ) :
    (ShortComplex.mk _ _ (hS.torOneToTensorObj_comp G)).Exact := by
  let Q := CategoryTheory.projectiveResolution G
  have hT := shortExact_map_tensorComplex Q.complex Q.projective hS
  -- Transport the exactness of `H₁(Q ⊗ S.X₃) ⟶ H₀(Q ⊗ S.X₁) ⟶ H₀(Q ⊗ S.X₂)` along the
  -- identifications of these homology groups with `Tor₁` and with tensor products.
  let e (n : ℕ) (F : ModCat.{w} C) := ((torObjIsoHomologyRight Q n).app F).symm
  let e₀ (F : ModCat.{w} C) := e 0 F ≪≫ asIso ((fromTorZero.app G).app F)
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk (e 1 S.X₃) (e₀ S.X₁) (e₀ S.X₂) ?_ ?_)
    (hT.homology_exact₁ 1 0 rfl)
  · simp only [e, e₀, torOneToTensorObj, Iso.symm_hom, Iso.trans_hom, asIso_hom]
    exact Iso.inv_hom_id_assoc _ _
  · simp only [e₀, e, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, Iso.app_inv]
    exact (torObjIsoHomologyRight_zero_inv_comp_fromTorZero G S.f).symm

private theorem mono_torOneToTensorObj (hS : S.ShortExact) (G : ModCat.{w} Cᵒᵖ)
    (h₂ : IsZero (((tor 1).obj G).obj S.X₂)) : Mono (hS.torOneToTensorObj G) := by
  let Q := CategoryTheory.projectiveResolution G
  have hT := shortExact_map_tensorComplex Q.complex Q.projective hS
  have : Mono (hT.δ 1 0 rfl) := (hT.homology_exact₃ 1 0 rfl).mono_g
    ((h₂.of_iso ((torObjIsoHomologyRight Q 1).app S.X₂).symm).eq_of_src _ _)
  rw [torOneToTensorObj]
  infer_instance

/-- If the middle left module has zero `Tor₁` against `G`, then the boundary of the long exact
sequence of `Tor` in the left module identifies `Tor₁(G, S.X₃)` with the kernel of
`G ⊗_C S.f`. -/
def torOneIsoTensorObjKernel (hS : S.ShortExact) (G : ModCat.{w} Cᵒᵖ)
    (h₂ : IsZero (((tor 1).obj G).obj S.X₂)) :
    ((tor 1).obj G).obj S.X₃ ≅ kernel ((tensor.obj G).map S.f) :=
  have := mono_torOneToTensorObj hS G h₂
  (torOneToTensorObj_exact hS G).fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

/-- Composing the `Tor₁` kernel isomorphism with the kernel inclusion recovers the boundary. -/
@[reassoc (attr := simp)]
theorem torOneIsoTensorObjKernel_hom_comp_ι (hS : S.ShortExact) (G : ModCat.{w} Cᵒᵖ)
    (h₂ : IsZero (((tor 1).obj G).obj S.X₂)) :
    (hS.torOneIsoTensorObjKernel G h₂).hom ≫ kernel.ι ((tensor.obj G).map S.f) =
      hS.torOneToTensorObj G := by
  have := mono_torOneToTensorObj hS G h₂
  exact IsLimit.conePointUniqueUpToIso_hom_comp
    (torOneToTensorObj_exact hS G).fIsKernel (limit.isLimit _)
    WalkingParallelPair.zero

/-- The degree-one boundary of `Tor` in the left module is natural in maps of short exact
sequences. -/
@[reassoc]
theorem torOneToTensorObj_naturality (hS : S.ShortExact) (hS' : S'.ShortExact)
    (φ : S ⟶ S') (G : ModCat.{w} Cᵒᵖ) :
    ((tor 1).obj G).map φ.τ₃ ≫ hS'.torOneToTensorObj G =
      hS.torOneToTensorObj G ≫ (tensor.obj G).map φ.τ₁ := by
  have hδ := HomologySequence.δ_naturality
    ((((tensor.mapHomologicalComplex _).obj
      (CategoryTheory.projectiveResolution G).complex).asFunctor).mapShortComplex.map φ)
    (shortExact_map_tensorComplex _ (CategoryTheory.projectiveResolution G).projective hS)
    (shortExact_map_tensorComplex _ (CategoryTheory.projectiveResolution G).projective hS') 1 0 rfl
  have h₃ := (torObjIsoHomologyRight (CategoryTheory.projectiveResolution G) 1).hom.naturality φ.τ₃
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at h₃
  simp only [Functor.mapShortComplex_map_τ₁, Functor.mapShortComplex_map_τ₃] at hδ
  simp only [torOneToTensorObj, Iso.app_hom, Iso.app_inv, Category.assoc]
  rw [reassoc_of% h₃, ← torObjIsoHomologyRight_zero_inv_comp_fromTorZero, reassoc_of% hδ]

/-- The degree-one `Tor` kernel isomorphism in the left module is natural in maps of short exact
sequences. -/
@[reassoc]
theorem torOneIsoTensorObjKernel_hom_naturality (hS : S.ShortExact) (hS' : S'.ShortExact)
    (φ : S ⟶ S') (G : ModCat.{w} Cᵒᵖ) (h₂ : IsZero (((tor 1).obj G).obj S.X₂))
    (h₂' : IsZero (((tor 1).obj G).obj S'.X₂)) :
    ((tor 1).obj G).map φ.τ₃ ≫ (hS'.torOneIsoTensorObjKernel G h₂').hom =
      (hS.torOneIsoTensorObjKernel G h₂).hom ≫
        kernel.map ((tensor.obj G).map S.f) ((tensor.obj G).map S'.f)
          ((tensor.obj G).map φ.τ₁) ((tensor.obj G).map φ.τ₂)
          (by simp only [← Functor.map_comp, φ.comm₁₂]) := by
  rw [← cancel_mono (kernel.ι ((tensor.obj G).map S'.f))]
  simpa only [Category.assoc, kernel.lift_ι, torOneIsoTensorObjKernel_hom_comp_ι,
    torOneIsoTensorObjKernel_hom_comp_ι_assoc] using hS.torOneToTensorObj_naturality hS' φ G

end CategoryTheory.ShortComplex.ShortExact

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- Dimension shifting along the syzygies of a complex of left modules. Let `K` be exact in every
positive degree, with terms whose `Tor` against every right module vanishes in positive degrees.
Then `Tor_{i+k+1}(G, K.opcycles 0)` vanishes exactly when `Tor_{i+1}(G, K.opcycles k)` does. -/
theorem isZero_tor_opcycles_zero_iff (K : ChainComplex (ModCat.{w} C) ℕ)
    (hK : ∀ k, K.ExactAt (k + 1))
    (hX : ∀ (k m : ℕ) (G : ModCat.{w} Cᵒᵖ), IsZero (((tor (m + 1)).obj G).obj (K.X k)))
    (G : ModCat.{w} Cᵒᵖ) (i k : ℕ) :
    IsZero (((tor (i + k + 1)).obj G).obj (K.opcycles 0)) ↔
      IsZero (((tor (i + 1)).obj G).obj (K.opcycles k)) := by
  induction k generalizing i with
  -- `i + 0 + 1` is `i + 1` by definition of addition.
  | zero => exact Iff.rfl
  | succ k ih =>
    -- The syzygy sequence `0 → K.opcycles (k + 1) → K.X k → K.opcycles k → 0`.
    have hS := K.shortExact_mk_fromOpcycles_pOpcycles (k + 1) k rfl (hK k)
    rw [show i + (k + 1) + 1 = i + 1 + k + 1 by omega, ih (i + 1)]
    exact hS.isZero_tor_add_two_X₃_iff G i (hX k i G) (hX k (i + 1) G)

/-- For a quasi-isomorphism `π : K ⟶ F[0]` from a complex of left modules whose terms have
vanishing positive-degree `Tor`, `Tor_{n+1}(G, F)` vanishes exactly when `Tor₁` of `G` and the
`n`-th syzygy `K.opcycles n` vanishes. -/
theorem isZero_tor_succ_iff_isZero_tor_one_opcycles {K : ChainComplex (ModCat.{w} C) ℕ}
    {F : ModCat.{w} C} (π : K ⟶ (ChainComplex.single₀ _).obj F) [QuasiIso π]
    (hX : ∀ (k m : ℕ) (G : ModCat.{w} Cᵒᵖ), IsZero (((tor (m + 1)).obj G).obj (K.X k)))
    (G : ModCat.{w} Cᵒᵖ) (n : ℕ) :
    IsZero (((tor (n + 1)).obj G).obj F) ↔ IsZero (((tor 1).obj G).obj (K.opcycles n)) := by
  have hK (k : ℕ) : K.ExactAt (k + 1) :=
    (quasiIsoAt_iff_exactAt' π (k + 1) (ChainComplex.exactAt_succ_single_obj F k)).1 inferInstance
  -- The cokernel of the first differential of `K` is `F`.
  let e : K.opcycles 0 ≅ F :=
    K.isoHomologyι₀.symm ≪≫ isoOfQuasiIsoAt π 0 ≪≫ singleObjHomologySelfIso _ _ _
  rw [← (((tor (n + 1)).obj G).mapIso e).isZero_iff, ← isZero_tor_opcycles_zero_iff K hK hX G 0 n,
    Nat.zero_add]

end TauCeti.ModCat

namespace CategoryTheory.ProjectiveResolution

open TauCeti (ModCat)
open TauCeti.ModCat (tor isZero_tor_succ_of_projective)

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- For a projective resolution `P` of a left module `F`, `Tor_{n+1}(G, F)` vanishes exactly when
`Tor₁` of `G` and the `n`-th syzygy `P.complex.opcycles n` vanishes. -/
theorem isZero_tor_succ_iff_isZero_tor_one_opcycles {F : ModCat.{w} C}
    (P : ProjectiveResolution F) (G : ModCat.{w} Cᵒᵖ) (n : ℕ) :
    IsZero (((tor (n + 1)).obj G).obj F) ↔ IsZero (((tor 1).obj G).obj (P.complex.opcycles n)) :=
  TauCeti.ModCat.isZero_tor_succ_iff_isZero_tor_one_opcycles P.π
    (fun _ m G ↦ isZero_tor_succ_of_projective G _ m) G n

end CategoryTheory.ProjectiveResolution
