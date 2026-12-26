/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.SquareZeroLift
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Annihilator
public import TauCeti.AlgebraicGeometry.Modules.ClosedImmersion
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.Modules.Pullback.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.VectorBundle.Thickening.Affine

/-!
# Flat lifts of vector bundles along a square-zero thickening

Let `i : X ⟶ S` be a closed immersion with ideal sheaf `J`. Tensoring with `J` and multiplying is a
natural transformation from `- ⊗ J` to the identity of the category of `𝒪_S`-modules, and for a
quasi-coherent `M` its cokernel is `i_* i^* M`. When `M ⊗ J ⟶ M` is a monomorphism, this makes `M`
a flat lift of `i_* i^* M` in the sense of `CategoryTheory.NatTrans.IsFlatLift`.

If `J ^ 2 = 0` and `i^* M` is a vector bundle, then `M` is a vector bundle as soon as `M ⊗ J ⟶ M` is
a monomorphism. On an affine open, `i^* M` has a lift `F` to a vector bundle, the isomorphism
`i^* F ≅ i^* M` lifts to a morphism `F ⟶ M`, and a morphism of flat lifts is an isomorphism.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.tensorSheafιNatTrans`: the multiplication as a natural
  transformation; it is square-zero if the ideal sheaf is.
* `AlgebraicGeometry.Scheme.Modules.exact_tensorSheafι_unit_app`: `M ⊗ J ⟶ M ⟶ i_* i^* M` is exact
  for quasi-coherent `M`.
* `AlgebraicGeometry.Scheme.Modules.isFlatLift_iff`: characterization of flat lifts of `i_* E`.
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_mono_tensorSheafι`: local freeness of
  flat lifts.

## References

* [Stacks Project, Section 08KY](https://stacks.math.columbia.edu/tag/08KY), deformations of
  modules along first-order thickenings.
* R. Hartshorne, *Deformation Theory*, Graduate Texts in Mathematics 257, Sections 2 and 7.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Scheme.Modules
  TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- The multiplications `M ⊗ I ⟶ M` by an ideal sheaf `I`, as a natural transformation. -/
noncomputable def IdealSheafData.tensorSheafιNatTrans {X : Scheme.{u}} (I : X.IdealSheafData) :
    tensorRight I.sheaf ⟶ 𝟭 X.Modules where
  app := I.tensorSheafι
  naturality _ _ f := I.tensorSheafι_naturality f

/-- The component at `M` is the multiplication `M ⊗ I ⟶ M`. -/
@[simp]
theorem IdealSheafData.tensorSheafιNatTrans_app {X : Scheme.{u}} (I : X.IdealSheafData)
    (M : X.Modules) : I.tensorSheafιNatTrans.app M = I.tensorSheafι M :=
  (rfl)

/-- If `I ^ 2 = ⊥`, multiplication by `I` is a square-zero natural transformation. -/
theorem IdealSheafData.isSquareZero_tensorSheafιNatTrans {X : Scheme.{u}} {I : X.IdealSheafData}
    (hI : I ^ 2 = ⊥) : I.tensorSheafιNatTrans.IsSquareZero where
  map_app := tensorSheafι_whiskerRight_sheaf_eq_zero hI
  app_obj := tensorSheafι_tensor_sheaf_eq_zero hI

namespace Modules

variable {X S : Scheme.{u}} (i : X ⟶ S) [IsClosedImmersion i]

omit [IsClosedImmersion i] in
/-- The ideal sheaf of a closed immersion kills pushforwards. -/
theorem tensorSheafι_pushforward_eq_zero (G : X.Modules) :
    i.ker.tensorSheafι ((pushforward i).obj G) = 0 :=
  (i.ker.tensorSheafι_eq_zero_iff _).2 (i.ker_ideal_le_annihilator_pushforward G)

omit [IsClosedImmersion i] in
/-- `tensorSheafι_pushforward_eq_zero` for the components of the natural transformation. -/
theorem tensorSheafιNatTrans_app_pushforward (G : X.Modules) :
    i.ker.tensorSheafιNatTrans.app ((pushforward i).obj G) = 0 :=
  (i.ker.tensorSheafιNatTrans_app _).trans (tensorSheafι_pushforward_eq_zero i G)

omit [IsClosedImmersion i] in
/-- The multiplication `M ⊗ J ⟶ M` by the ideal sheaf `J` of `i` followed by the unit
`M ⟶ i_* i^* M` is zero. -/
theorem tensorSheafι_unit_app (M : S.Modules) :
    i.ker.tensorSheafι M ≫ (pullbackPushforwardAdjunction i).unit.app M = 0 := by
  rw [← IdealSheafData.tensorSheafι_naturality]
  exact (tensorSheafι_pushforward_eq_zero i _).symm ▸ comp_zero

/-- For quasi-coherent `M`, the unit `M ⟶ i_* i^* M` is an isomorphism if and only if the
multiplication by the ideal sheaf of `i` is zero on `M`. -/
theorem isIso_unit_app_iff_tensorSheafι_eq_zero (M : S.Modules) [M.IsQuasicoherent] :
    IsIso ((pullbackPushforwardAdjunction i).unit.app M) ↔ i.ker.tensorSheafι M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦
    isIso_unit_app_of_ker_ideal_le_annihilator i M ((i.ker.tensorSheafι_eq_zero_iff M).1 h)⟩
  exact (cancel_mono ((pullbackPushforwardAdjunction i).unit.app M)).1
    ((tensorSheafι_unit_app i M).trans zero_comp.symm)

/-- For quasi-coherent `M`, the unit `M ⟶ i_* i^* M` is an epimorphism. -/
instance epi_pullbackPushforwardAdjunction_unit_app (M : S.Modules) [M.IsQuasicoherent] :
    Epi ((pullbackPushforwardAdjunction i).unit.app M) :=
  Hom.epi_of_surjective_on_affineOpens _ fun U hU y ↦ by
    obtain ⟨s, hs⟩ := i.pullbackSections_surjective_of_isClosedImmersion M hU y
    exact ⟨s, (i.pullbackSections_apply M U s).symm.trans hs⟩

/-- For quasi-coherent `M`, the sequence `M ⊗ J ⟶ M ⟶ i_* i^* M` is exact, where `J` is the ideal
sheaf of `i`. -/
theorem exact_tensorSheafι_unit_app (M : S.Modules) [M.IsQuasicoherent] :
    (ShortComplex.mk _ _ (tensorSheafι_unit_app i M)).Exact := by
  let μ := i.ker.tensorSheafι M
  let η := (pullbackPushforwardAdjunction i).unit
  -- the cokernel `Q` of the multiplication is killed by the ideal, so it is a pushforward
  have hQ : i.ker.tensorSheafι (cokernel μ) = 0 := by
    have : (tensorRight i.ker.sheaf).PreservesEpimorphisms := inferInstance
    have : Epi (cokernel.π μ ▷ i.ker.sheaf) :=
      inferInstanceAs (Epi ((tensorRight i.ker.sheaf).map (cokernel.π μ)))
    rw [← cancel_epi (cokernel.π μ ▷ i.ker.sheaf), IdealSheafData.tensorSheafι_naturality,
      cokernel.condition, comp_zero]
  have : (cokernel μ).IsQuasicoherent := inferInstance
  have := (isIso_unit_app_iff_tensorSheafι_eq_zero i (cokernel μ)).2 hQ
  -- so `M ⟶ Q` factors through the unit, and the kernel of the unit is the image of `μ`
  let r := (pushforward i).map ((pullback i).map (cokernel.π μ)) ≫ inv (η.app (cokernel μ))
  have hr : η.app M ≫ r = cokernel.π μ := by
    have h : cokernel.π μ ≫ η.app (cokernel μ) =
      η.app M ≫ (pushforward i).map ((pullback i).map (cokernel.π μ)) := η.naturality _
    rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).2 ?_
  exact (congrArg (kernel.ι (η.app M) ≫ ·) hr).symm.trans
    ((kernel.condition_assoc (η.app M) r).trans zero_comp)

variable {i}

/-- **Flat lifts.** Let `u : M ⟶ i_* E` be a morphism of quasi-coherent `M` whose transpose
`i^* M ⟶ E` is an isomorphism. If the multiplication `M ⊗ J ⟶ M` by the ideal sheaf of `i` is a
monomorphism, then `0 ⟶ M ⊗ J ⟶ M ⟶ i_* E ⟶ 0` is exact. -/
theorem isFlatLift_of_isIso (M : S.Modules) [M.IsQuasicoherent] [Mono (i.ker.tensorSheafι M)]
    {E : X.Modules} (φ : (pullback i).obj M ⟶ E) [IsIso φ] :
    i.ker.tensorSheafιNatTrans.IsFlatLift ((pullbackPushforwardAdjunction i).homEquiv M E φ) := by
  rw [Adjunction.homEquiv_unit]
  have h : i.ker.tensorSheafιNatTrans.IsFlatLift ((pullbackPushforwardAdjunction i).unit.app M) :=
    ⟨tensorSheafι_unit_app i M, .mk' (exact_tensorSheafι_unit_app i M) ‹_› inferInstance⟩
  exact h.comp_iso ((pushforward i).mapIso (asIso φ))

/-- If `u : M ⟶ i_* E` is a flat lift with `M` quasi-coherent, its transpose `i^* M ⟶ E` is an
isomorphism. -/
theorem _root_.CategoryTheory.NatTrans.IsFlatLift.isIso_homEquiv_symm {M : S.Modules}
    [M.IsQuasicoherent] {E : X.Modules} {u : M ⟶ (pushforward i).obj E}
    (h : i.ker.tensorSheafιNatTrans.IsFlatLift u) :
    IsIso (((pullbackPushforwardAdjunction i).homEquiv M E).symm u) := by
  let φ := ((pullbackPushforwardAdjunction i).homEquiv M E).symm u
  have hu : (pullbackPushforwardAdjunction i).unit.app M ≫ (pushforward i).map φ = u := by
    exact ((pullbackPushforwardAdjunction i).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ u)
  have : Mono (i.ker.tensorSheafι M) := h.mono_app
  have := epi_pullbackPushforwardAdjunction_unit_app i M
  -- `u` and the unit are both cokernels of the multiplication `M ⊗ J ⟶ M`
  have := h.epi
  let d := h.shortExact.exact.desc _ (tensorSheafι_unit_app i M)
  have hd : u ≫ d = (pullbackPushforwardAdjunction i).unit.app M :=
    h.shortExact.exact.g_desc _ (tensorSheafι_unit_app i M)
  have : IsIso ((pushforward i).map φ) := ⟨d,
    by rw [← cancel_epi ((pullbackPushforwardAdjunction i).unit.app M), reassoc_of% hu, hd]
       exact (Category.comp_id _).symm,
    by rw [← cancel_epi u, reassoc_of% hd, hu, Category.comp_id]⟩
  exact isIso_of_reflects_iso φ (pushforward i)

/-- **Characterization of flat lifts.** For quasi-coherent `M`, a morphism `u : M ⟶ i_* E` is a flat
lift if and only if `M ⊗ J ⟶ M` is a monomorphism and the transpose `i^* M ⟶ E` of `u` is an
isomorphism. -/
theorem isFlatLift_iff {M : S.Modules} [M.IsQuasicoherent] {E : X.Modules}
    {u : M ⟶ (pushforward i).obj E} :
    i.ker.tensorSheafιNatTrans.IsFlatLift u ↔ Mono (i.ker.tensorSheafι M) ∧
      IsIso (((pullbackPushforwardAdjunction i).homEquiv M E).symm u) := by
  refine ⟨fun h ↦ ⟨h.mono_app, h.isIso_homEquiv_symm⟩, fun ⟨_, _⟩ ↦ ?_⟩
  simpa using isFlatLift_of_isIso M (((pullbackPushforwardAdjunction i).homEquiv M E).symm u)

section LocallyFree

/-- `isFiniteLocallyFree_of_mono_tensorSheafι` over an affine base. -/
private theorem isFiniteLocallyFree_of_mono_tensorSheafι_of_isAffine [IsAffine S]
    (hi : i.ker ^ 2 = ⊥) (M : S.Modules) [M.IsQuasicoherent] [Mono (i.ker.tensorSheafι M)]
    (hM : isFiniteLocallyFree X ((pullback i).obj M)) : isFiniteLocallyFree S M := by
  obtain ⟨F, ⟨e⟩⟩ := FiniteLocallyFreeSheaf.exists_lift_of_isNilpotent_ker i ⟨2, hi⟩ ⟨_, hM⟩
  obtain ⟨f, hf⟩ := pullback_map_surjective_of_isClosedImmersion i F.property (M := M) e.hom
  have := F.obj.isQuasicoherent_of_isFiniteLocallyFree F.property
  have := F.property.1
  have := F.property.2
  have h₁ := isFlatLift_of_isIso (i := i) F.obj e.hom
  have h₂ := isFlatLift_of_isIso (i := i) M (𝟙 _)
  have : IsIso f := h₁.isIso_of_comp_eq h₂
    (IdealSheafData.isSquareZero_tensorSheafιNatTrans hi) (by
      rw [← Adjunction.homEquiv_naturality_left, hf, Category.comp_id])
  exact (isFiniteLocallyFree S).prop_of_iso (asIso f) F.property

/-- **Local freeness of flat lifts.** Let `i : X ⟶ S` be a closed immersion whose ideal sheaf `J`
satisfies `J ^ 2 = ⊥`, and `M` a quasi-coherent `𝒪_S`-module for which `M ⊗ J ⟶ M` is a
monomorphism. If `i^* M` is finite locally free, then so is `M`. -/
theorem isFiniteLocallyFree_of_mono_tensorSheafι (hi : i.ker ^ 2 = ⊥) (M : S.Modules)
    [M.IsQuasicoherent] [Mono (i.ker.tensorSheafι M)]
    (hM : isFiniteLocallyFree X ((pullback i).obj M)) : isFiniteLocallyFree S M := by
  refine (isFiniteLocallyFree_iff_forall_pullback S.affineCover M).2 fun k ↦ ?_
  let j := S.affineCover.f k
  let K := i.ker.comap j
  -- the closed subscheme of the chart cut out by `K` maps to `X`
  let l : K.subscheme ⟶ X := IsClosedImmersion.lift i (K.subschemeι ≫ j)
    (IdealSheafData.le_map_iff_comap_le.2 le_rfl)
  have hl : l ≫ i = K.subschemeι ≫ j := IsClosedImmersion.lift_fac _ _ _
  have hK : K.subschemeι.ker = K := K.ker_subschemeι
  have : Mono (K.subschemeι.ker.tensorSheafι ((pullback j).obj M)) := by
    rw [hK]
    exact i.ker.mono_tensorSheafι_pullback_of_flat j M
  refine isFiniteLocallyFree_of_mono_tensorSheafι_of_isAffine (i := K.subschemeι)
    (by rw [hK, ← IdealSheafData.comap_pow, hi, IdealSheafData.comap_bot]) _ ?_
  exact (isFiniteLocallyFree _).prop_of_iso ((pullbackCompIsoOfCommSq ⟨hl⟩).app M)
    (isFiniteLocallyFree_pullback l hM)

end LocallyFree

end Modules
end AlgebraicGeometry.Scheme
