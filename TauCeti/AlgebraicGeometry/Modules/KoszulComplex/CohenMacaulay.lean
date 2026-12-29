/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.KoszulComplex.Basic
public import TauCeti.RingTheory.CohenMacaulay.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.CohenMacaulay
import TauCeti.Topology.Sets.OpenCover

/-!
# Koszul resolutions from local dimension at the zeros

Let `φ : M ⟶ 𝒪_X` be a functional on a quasi-coherent module on a locally Noetherian
scheme, with a finite basis on each member of an affine open cover. Suppose its values
on each basis generate the ideal of a closed subscheme `i : Z ⟶ X`. If each ambient
local ring at a point of `Z` is Cohen–Macaulay of dimension at least the local
dimension of `Z` plus the rank of `M` there,
the Koszul complex of `φ` resolves `i_* 𝒪_Z`. The rank may vary between charts.
For the dimension bound it suffices that the ambient local dimension at each zero equals
the rank.

Refine each chart by principal opens and reorder the restricted bases so that
their values form weakly regular sequences. On this cover apply
`AlgebraicGeometry.Scheme.IdealSheafData.quasiIso_koszulComplex_augmentation_of_isWeaklyRegular`.
See [Stacks, Tag 062F](https://stacks.math.columbia.edu/tag/062F) for Koszul exactness
of weakly regular sequences.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- **Koszul resolution of a zero scheme.** On a locally Noetherian scheme, let `φ` be a
functional on a quasi-coherent module which vanishes on `i : V(I) ⟶ X`. Suppose on each
member of an affine open cover there is a finite basis whose values generate `I`. If the
ambient stalks on `V(I)` are Cohen–Macaulay of dimension at least the local dimension of
`V(I)` plus the size of the corresponding basis, the Koszul complex of `φ` resolves
`i_* 𝒪_{V(I)}`. -/
theorem quasiIso_koszulComplex_augmentation_of_isCohenMacaulay_of_dim_le {X : Scheme.{u}}
    [IsLocallyNoetherian X] (I : X.IdealSheafData) {M : X.Modules} [M.IsQuasicoherent]
    (φ : M ⟶ Scheme.Modules.unit X) (hφ : φ ≫ I.toPushforwardSubscheme = 0)
    (hcm : ∀ x ∈ I.support, Module.IsCohenMacaulay (X.presheaf.stalk x) (X.presheaf.stalk x))
    {ι : Type*} {V : ι → X.Opens} (hV : ∀ j, IsAffineOpen (V j)) (hcov : ⨆ j, V j = ⊤)
    {d : ι → ℕ} (hdim : ∀ j, ∀ x : V j, (x : X) ∈ I.support →
      ringKrullDim (X.presheaf.stalk x ⧸ I.stalkIdeal x) + d j ≤
        ringKrullDim (X.presheaf.stalk x))
    (b : ∀ j, Module.Basis (Fin (d j)) Γ(X, V j) Γ(M, V j))
    {f : ∀ j, Fin (d j) → Γ(X, V j)} (hf : ∀ j k, Modules.Hom.app φ (V j) (b j k) = f j k)
    (hI : ∀ j, I.ideal ⟨V j, hV j⟩ ≤ Ideal.span (Set.range (f j))) :
    QuasiIso (SheafOfModules.koszulComplex.augmentation (R := X.sheaf) φ
      I.toPushforwardSubscheme hφ) := by
  -- Choose a principal neighbourhood in one chart through each point.
  choose j hj using (Opens.iSup_eq_top_iff_forall_exists_mem V).mp hcov
  have hlocal (x : X) :=
    letI : IsNoetherianRing Γ(X, V (j x)) :=
      IsLocallyNoetherian.component_noetherian ⟨_, hV (j x)⟩
    I.exists_basicOpen_exists_perm_isWeaklyRegular_of_isCohenMacaulay_of_dim_le
      ⟨x, hj x⟩ (hcm x) (hdim (j x) ⟨x, hj x⟩) (hV (j x)) (f := f (j x))
      (by
        rw [I.stalkIdeal_eq_map ⟨_, hV (j x)⟩ x (hj x)]
        refine (Ideal.map_mono (hI (j x))).trans ?_
        rw [Ideal.map_span, Set.range_comp]
        exact Ideal.le_radical)
  choose g hg h using hlocal
  choose e he using h
  let W (x : X) := X.basicOpen (g x)
  have hW (x : X) : IsAffineOpen (W x) := (hV (j x)).basicOpen (g x)
  have hWcov : ⨆ x, W x = ⊤ :=
    (Opens.iSup_eq_top_iff_forall_exists_mem W).mpr fun x ↦ ⟨x, hg x⟩
  -- Restrict the bases and put their entries in the order given by weak regularity.
  let c (x : X) : Module.Basis (Fin (d (j x))) Γ(X, W x) Γ(M, W x) :=
    have := (hV (j x)).isLocalization_basicOpen (g x)
    have := M.isLocalizedModule_basicOpenRestrict (hV (j x)) (g x)
    ((b (j x)).ofIsLocalizedModule Γ(X, X.basicOpen (g x)) (.powers (g x))
      (M.basicOpenRestrict (g x))).reindex (e x).symm
  refine I.quasiIso_koszulComplex_augmentation_of_isWeaklyRegular φ hφ hW hWcov c
    (x := fun x ↦ algebraMap Γ(X, V (j x)) Γ(X, X.basicOpen (g x)) ∘ f (j x) ∘ e x)
    (fun x k ↦ ?_) he (fun x ↦ ?_)
  · simp only [c, Module.Basis.reindex_apply, Equiv.symm_symm,
      Module.Basis.ofIsLocalizedModule_apply, Modules.basicOpenRestrict_apply,
      Modules.Hom.naturality_apply, hf, Modules.presheaf_unit_map_apply,
      Function.comp_apply, Scheme.algebraMap_section_basicOpen]
    -- `CommRingCat.Hom.hom` abbreviates the underlying `ConcreteCategory.hom`.
    rfl
  · -- The affine basic open of `g x` has underlying open `W x`.
    refine (I.map_ideal_basicOpen ⟨V (j x), hV (j x)⟩ (g x)).symm.trans_le ?_
    refine (Ideal.map_mono (hI (j x))).trans ?_
    rw [Ideal.map_span, Set.range_comp, EquivLike.range_comp, Scheme.algebraMap_section_basicOpen]

/-- **Koszul resolution of a zero scheme.** On a locally Noetherian scheme, let `φ` be a
functional on a quasi-coherent module which vanishes on `i : V(I) ⟶ X`. Suppose on each
member of an affine open cover there is a finite basis whose values generate `I`. If the
ambient stalks on `V(I)` are Cohen–Macaulay of dimension the size of the corresponding
basis, the Koszul complex of `φ` resolves `i_* 𝒪_{V(I)}`. -/
theorem quasiIso_koszulComplex_augmentation_of_isCohenMacaulay {X : Scheme.{u}}
    [IsLocallyNoetherian X] (I : X.IdealSheafData) {M : X.Modules} [M.IsQuasicoherent]
    (φ : M ⟶ Scheme.Modules.unit X) (hφ : φ ≫ I.toPushforwardSubscheme = 0)
    (hcm : ∀ x ∈ I.support, Module.IsCohenMacaulay (X.presheaf.stalk x) (X.presheaf.stalk x))
    {ι : Type*} {V : ι → X.Opens} (hV : ∀ j, IsAffineOpen (V j)) (hcov : ⨆ j, V j = ⊤)
    {d : ι → ℕ} (hdim : ∀ j, ∀ x : V j, (x : X) ∈ I.support →
      ringKrullDim (X.presheaf.stalk x) = d j)
    (b : ∀ j, Module.Basis (Fin (d j)) Γ(X, V j) Γ(M, V j))
    {f : ∀ j, Fin (d j) → Γ(X, V j)} (hf : ∀ j k, Modules.Hom.app φ (V j) (b j k) = f j k)
    (hI : ∀ j, I.ideal ⟨V j, hV j⟩ ≤ Ideal.span (Set.range (f j))) :
    QuasiIso (SheafOfModules.koszulComplex.augmentation (R := X.sheaf) φ
      I.toPushforwardSubscheme hφ) := by
  refine I.quasiIso_koszulComplex_augmentation_of_isCohenMacaulay_of_dim_le φ hφ hcm hV hcov
    ?_ b hf hI
  intro j x hx
  have hdx := hdim j x hx
  have hzero := I.ringKrullDim_quotient_stalkIdeal_eq_zero_of_le hx
    ringKrullDim_ne_top fun y hy h ↦
      hdx.trans_le (hdim j ⟨y, h.mem_open (V j).isOpen x.property⟩ hy).ge
  rw [hzero, zero_add, hdx]

end AlgebraicGeometry.Scheme.IdealSheafData
