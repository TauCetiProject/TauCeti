/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

/-!
# Nonvanishing loci in an invertible direct image

Let `f : X ⟶ S` be a morphism of schemes and `M` a sheaf of modules on `X` whose direct image
`f_* M` is invertible. A global section `σ` of `M` is also a global section of `f_* M`. This file
relates the nonvanishing locus of `σ` in `f_* M` to the restrictions of `σ` to the fibres of `f`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullbackSections_pushforward_eq_zero_iff`: when the base
  change morphism of a pullback square is an isomorphism at `M`, a section of `f_* M` pulls back
  to zero exactly when its pullback as a section of `M` is zero.
* `AlgebraicGeometry.Scheme.Modules.mem_nonvanishingLocus_pushforward_iff`: if the formation of
  `f_* M` commutes with base change to the residue field at `s`, then `σ` generates `f_* M` at `s`
  exactly when its restriction to the fibre over `s` is nonzero.
* `AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_pushforward_eq_top_iff`: the global form, so
  `σ` is a basis of `f_* M` exactly when it is nonzero on every fibre.
* `InvertibleSheaf.zeroIdealSheaf_eq_of_nonvanishingLocus_pushforward_eq_top`: two global
  sections of a line bundle `M` that are bases of `f_* M` have the same zero scheme.

## Implementation notes

The pointwise criterion combines the residue-field criterion for nonvanishing loci
(`AlgebraicGeometry.Scheme.Modules.mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero`) with the
compatibility of the base change morphism with pullbacks of sections
(`AlgebraicGeometry.Scheme.Modules.pushforwardBaseChange_app_app_pullbackSections`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

/-- **Pullbacks of sections of a direct image under an isomorphic base change.** For a pullback
square `g' : X' ⟶ X`, `f' : X' ⟶ S'` over `f : X ⟶ S`, `g : S' ⟶ S` whose base change morphism
`g^* f_* M ⟶ f'_* g'^* M` is an isomorphism, a global section `σ` of `M`, viewed as a section of
`f_* M`, pulls back to zero along `g` exactly when it pulls back to zero along `g'`. -/
theorem pullbackSections_pushforward_eq_zero_iff {X S X' S' : Scheme.{u}} {f : X ⟶ S}
    {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X} (H : IsPullback g' f' f g) (M : X.Modules)
    [IsIso ((pushforwardBaseChange H.toCommSq).app M)] (σ : Γ(M, ⊤)) :
    g.pullbackSections ((pushforward f).obj M) ⊤ σ = 0 ↔ g'.pullbackSections M ⊤ σ = 0 := by
  have hinj : Function.Injective
      (((pushforwardBaseChange H.toCommSq).app M).app (g ⁻¹ᵁ ⊤)) :=
    (ConcreteCategory.bijective_of_isIso _).1
  rw [← hinj.eq_iff, pushforwardBaseChange_app_app_pullbackSections H.toCommSq M ⊤ σ, map_zero]
  -- The remaining restriction is along an equality of opens, so it is injective; the two
  -- pullbacks of `σ` along `g'`, over `f⁻¹ ⊤` and over `⊤`, are the same section.
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1

/-- **A section generates the direct image exactly where it is nonzero on the fibre.** Let the
direct image `f_* M` be invertible, and let its formation commute with base change to the residue
field at `s`. A global section `σ` of `M`, viewed as a section of `f_* M`, generates its stalk at
`s` if and only if its restriction to the fibre of `f` over `s` is nonzero. -/
theorem mem_nonvanishingLocus_pushforward_iff {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules)
    [SheafOfModules.isInvertible S ((pushforward f).obj M)] {s : S}
    (H : IsPullback (f.fiberι s) (f.fiberToSpecResidueField s) f (S.fromSpecResidueField s))
    [IsIso ((pushforwardBaseChange H.toCommSq).app M)] (σ : Γ(M, ⊤)) :
    s ∈ ((pushforward f).obj M).nonvanishingLocus (U := ⊤) σ ↔
      (f.fiberι s).pullbackSections M ⊤ σ ≠ 0 := by
  -- The sections of `f_* M` over `⊤` are by definition the sections of `M` over `f⁻¹ ⊤`, which is
  -- `⊤`; this is how the statement reads `σ` as a section of `f_* M`.
  let σN : Γ((pushforward f).obj M, ⊤) := σ
  change s ∈ ((pushforward f).obj M).nonvanishingLocus σN ↔ _
  rw [mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ (TopologicalSpace.Opens.mem_top s),
    Scheme.Hom.pullbackSectionsLE_top]
  exact not_congr (pullbackSections_pushforward_eq_zero_iff H M σ)

/-- **A section is a basis of the direct image exactly when it is nonzero on every fibre.** Let
the direct image `f_* M` be invertible, and let its formation commute with base change to every
residue field of `S`. A global section `σ` of `M` is a basis of `f_* M` if and only if its
restriction to every fibre of `f` is nonzero. -/
theorem nonvanishingLocus_pushforward_eq_top_iff {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules)
    [SheafOfModules.isInvertible S ((pushforward f).obj M)]
    (H : ∀ s : S, IsPullback (f.fiberι s) (f.fiberToSpecResidueField s) f
      (S.fromSpecResidueField s))
    [∀ s : S, IsIso ((pushforwardBaseChange (H s).toCommSq).app M)] (σ : Γ(M, ⊤)) :
    ((pushforward f).obj M).nonvanishingLocus (U := ⊤) σ = ⊤ ↔
      ∀ s : S, (f.fiberι s).pullbackSections M ⊤ σ ≠ 0 := by
  refine ⟨fun h s ↦ (mem_nonvanishingLocus_pushforward_iff f M (H s) σ).1 (by simp [h]),
    fun h ↦ eq_top_iff.2 fun s _ ↦ (mem_nonvanishingLocus_pushforward_iff f M (H s) σ).2 (h s)⟩

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

/-- **Two bases of the direct image have the same zero scheme.** Let `M` be a line bundle on `X`
whose direct image `f_* M` is invertible. If two global sections `σ` and `τ` of `M` are both bases
of `f_* M`, they differ by a unit of `Γ(S, ⊤)`, so they have the same zero scheme. -/
theorem zeroIdealSheaf_eq_of_nonvanishingLocus_pushforward_eq_top {X S : Scheme.{u}}
    (M : InvertibleSheaf X) (f : X ⟶ S)
    [SheafOfModules.isInvertible S ((Scheme.Modules.pushforward f).obj M.obj)] {σ τ : Γ(M.obj, ⊤)}
    (hσ : ((Scheme.Modules.pushforward f).obj M.obj).nonvanishingLocus (U := ⊤) σ = ⊤)
    (hτ : ((Scheme.Modules.pushforward f).obj M.obj).nonvanishingLocus (U := ⊤) τ = ⊤) :
    M.zeroIdealSheaf σ = M.zeroIdealSheaf τ := by
  let N := (Scheme.Modules.pushforward f).obj M.obj
  -- The sections of `f_* M` over `⊤` are by definition the sections of `M` over `f⁻¹ ⊤`, which is
  -- `⊤`; this is how the statement reads `σ` and `τ` as sections of `f_* M`.
  let σN : Γ(N, ⊤) := σ
  let τN : Γ(N, ⊤) := τ
  obtain ⟨a, ha⟩ := Scheme.Modules.exists_units_smul_eq_of_nonvanishingLocus_eq
    (M := N) (s := σN) (t := τN) hσ hτ
  -- A unit of `Γ(S, ⊤)` acts on sections of `f_* M` through `f.app ⊤ : Γ(S, ⊤) ⟶ Γ(X, f⁻¹ ⊤)`;
  -- its image `u` is a unit of `Γ(X, ⊤)` by the same identification `f⁻¹ ⊤ = ⊤`.
  let u : Γ(X, ⊤)ˣ := Units.map (f.app ⊤).hom.toMonoidHom a
  have hu : (u : Γ(X, ⊤)) • τ = σ := by
    rw [Units.coe_map]
    exact (pushforward_obj_smul f M.obj (a : Γ(S, ⊤)) τN).symm.trans ha
  rw [← hu, M.zeroIdealSheaf_units_smul]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
