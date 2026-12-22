/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Basic
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Sites.QuasiCompact
import TauCeti.AlgebraicGeometry.Cover.Sigma
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Affine
import TauCeti.AlgebraicGeometry.Sites.BigZariski
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Fpqc descent of finite locally free and invertible sheaves

Finite local freeness of a quasi-coherent module can be checked on an fpqc covering
family. The ranks may vary across components. For a finite locally free sheaf,
a prescribed rank can also be checked on the cover.

The rank-one case recovers descent of invertibility. Invertible modules and their
morphisms satisfy effective fpqc descent. This also descends quasi-coherent descent
data whose components are invertible.

## References

* The Stacks Project, Proposition 35.5.2 (023T), fpqc descent of quasi-coherent modules.
* The Stacks Project, Lemma 35.7.6 (05B2), descent of finite locally free modules.
-/

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory.Limits hiding pullback
open TauCeti.AlgebraicGeometry

/-- A quasi-coherent module on an affine scheme is finite locally free if its pullbacks
along all arrows in an fpqc covering sieve are finite locally free. -/
private theorem isFiniteLocallyFree_spec_of_mem_fpqcTopology {R : CommRingCat.{u}}
    (M : (Spec R).Modules) [M.IsQuasicoherent] (S : Sieve (Spec R))
    (hS : S ∈ Scheme.fpqcTopology (Spec R))
    (h : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ Spec R), S f →
      isFiniteLocallyFree Y ((pullback f).obj M)) :
    isFiniteLocallyFree (Spec R) M := by
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS
  obtain ⟨Q, hQ, hle⟩ := hS
  rw [Scheme.fpqcPrecoverage] at hQ
  let P : MorphismProperty Scheme.{u} := @Flat
  obtain ⟨𝒰, rfl⟩ :=
    (Precoverage.mem_iff_exists_zeroHypercover (J := Scheme.propQCPrecoverage P)).mp hQ
  -- The finite affine refinement uses the index universe of its input. First choose
  -- a small subcover so its disjoint union exists in the universe of the base.
  let 𝒲 : Scheme.Cover.{u} (Scheme.propQCPrecoverage P) (Spec R) :=
    Precoverage.ZeroHypercover.restrictIndexOfSmall 𝒰
  have hW : 𝒲.forgetQc.presieve₀ ≤ S.arrows := by
    dsimp only [𝒲]
    rw [Scheme.Cover.forgetQc_toPreZeroHypercover,
      Precoverage.ZeroHypercover.restrictIndexOfSmall_toPreZeroHypercover]
    exact (𝒰.presieve₀_restrictIndex_le _).trans hle
  have : IsZariskiLocalAtSource P :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have : MorphismProperty.RespectsLeft P @IsOpenImmersion :=
    IsZariskiLocalAtSource.respectsLeft_isOpenImmersion
  obtain ⟨𝒱, a, hfin, _⟩ := QuasiCompactCover.exists_hom 𝒲.forgetQc
  have hV : 𝒱.cover.sieve₀ ≤ S :=
    a.sieve₀_le_sieve₀.trans ((Sieve.generate_le_iff _ _).mpr hW)
  obtain ⟨A, φ, e, hflat, hsurj, hφ⟩ :=
    Scheme.Cover.exists_specMap_sigma 𝒱.cover
      (fun i ↦ by rw [Scheme.AffineCover.cover_X 𝒱 i]; infer_instance)
      (by rw [Scheme.AffineCover.cover_I₀]; exact hfin)
  have hσ : isFiniteLocallyFree (∐ 𝒱.cover.X) ((pullback (Sigma.desc 𝒱.cover.f)).obj M) := by
    apply (isFiniteLocallyFree_iff_forall_pullback (sigmaOpenCover 𝒱.cover.X) _).2
    -- The summand has source 𝒱.cover.X i. Rewriting the source separately
    -- would ill-type the pullback, so rewrite the inclusion with its source fixed.
    intro (i : 𝒱.cover.I₀)
    rw [sigmaOpenCover_f 𝒱.cover.X i]
    apply (isFiniteLocallyFree_pullback_comp_iff M (Sigma.desc 𝒱.cover.f) (Sigma.ι 𝒱.cover.X i)).1
    exact (isFiniteLocallyFree _).prop_of_iso
      ((pullbackCongr (Sigma.ι_comp_desc 𝒱.cover.f i)).app M).symm
      (h (𝒱.cover.f i) (hV _ (𝒱.cover.sieve₀_f i)))
  refine isFiniteLocallyFree_of_pullback_specMap φ
    ((flat_and_surjective_SpecMap_iff φ).mp ⟨hflat, hsurj⟩) M ?_
  rw [hφ]
  exact (isFiniteLocallyFree_pullback_comp_iff M _ _).2 (isFiniteLocallyFree_pullback e.hom hσ)

/-- A quasi-coherent module is finite locally free if its pullback along every
arrow in an fpqc covering sieve is finite locally free. -/
theorem isFiniteLocallyFree_of_mem_fpqcTopology {X : Scheme.{u}}
    (M : X.Modules) [M.IsQuasicoherent] {S : Sieve X}
    (hS : S ∈ Scheme.fpqcTopology X)
    (h : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ X), S f →
      isFiniteLocallyFree Y ((pullback f).obj M)) :
    isFiniteLocallyFree X M := by
  have hAffine {Y : Scheme.{u}} (f : Y ⟶ X) (hY : ∃ R : CommRingCat.{u}, Y = Spec R) :
      isFiniteLocallyFree Y ((pullback f).obj M) := by
    obtain ⟨R, rfl⟩ := hY
    refine isFiniteLocallyFree_spec_of_mem_fpqcTopology _ _
      (Scheme.fpqcTopology.pullback_stable f hS) (fun {_} g hg ↦ ?_)
    rw [Sieve.pullback_apply] at hg
    exact (isFiniteLocallyFree_pullback_comp_iff M f g).1 (h (g ≫ f) hg)
  exact (isFiniteLocallyFree_iff_forall_pullback X.affineCover M).2 fun i ↦
    hAffine (X.affineCover.f i) (X.exists_spec_affineCover_X i)

variable {ι : Type v} {X : Scheme.{u}} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
  (hf : Sieve.ofArrows Y f ∈ Scheme.fpqcTopology X)

include hf

/-- Finite local freeness of a quasi-coherent module is fpqc local on the base. -/
theorem isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology
    (M : X.Modules) [M.IsQuasicoherent] :
    isFiniteLocallyFree X M ↔ ∀ i, isFiniteLocallyFree (Y i) ((pullback (f i)).obj M) := by
  refine ⟨fun h i ↦ isFiniteLocallyFree_pullback (f i) h,
    fun h ↦ isFiniteLocallyFree_of_mem_fpqcTopology M hf ?_⟩
  intro Z g hg
  rw [← Sieve.ofArrows.fac hg]
  exact (isFiniteLocallyFree_pullback_comp_iff M _ _).2
    (isFiniteLocallyFree_pullback _ (h (Sieve.ofArrows.i hg)))

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

/-- A finite locally free sheaf has rank `n` everywhere if and only if every pullback
in the fpqc covering family has rank `n` everywhere. -/
theorem FiniteLocallyFreeSheaf.forall_rank_eq_iff_forall_pullback_of_mem_fpqcTopology
    {ι : Type v} {X : Scheme.{u}} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
    (hf : Sieve.ofArrows Y f ∈ Scheme.fpqcTopology X)
    (E : FiniteLocallyFreeSheaf X) (n : ℕ) :
    (∀ x, E.rank x = n) ↔
      ∀ i y, ((FiniteLocallyFreeSheaf.pullback (f i)).obj E).rank y = n :=
  E.forall_rank_eq_iff_forall_pullback_of_jointlySurjective f
    (Scheme.jointlySurjective_of_mem_fpqcTopology hf) n

open CategoryTheory.Limits

namespace SheafOfModules

/-- A quasi-coherent module is invertible if its pullback along every arrow in an fpqc
covering sieve is invertible. -/
theorem isInvertible_of_mem_fpqcTopology {X : Scheme.{u}}
    (M : X.Modules) [M.IsQuasicoherent] {S : Sieve X}
    (hS : S ∈ Scheme.fpqcTopology X)
    (h : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ X), S f →
      isInvertible Y ((Scheme.Modules.pullback f).obj M)) :
    isInvertible X M := by
  have hfin : Scheme.Modules.isFiniteLocallyFree X M := by
    apply Scheme.Modules.isFiniteLocallyFree_of_mem_fpqcTopology M hS
    intro Y f hf
    exact Y.isInvertible_le_isFiniteLocallyFree _ (h f hf)
  let E : FiniteLocallyFreeSheaf X := ⟨M, hfin⟩
  apply E.isInvertible_iff_forall_rank_eq_one.mpr
  apply (E.forall_rank_eq_iff_forall_pullback_of_mem_fpqcTopology
    (fun (i : S.arrows.category) ↦ i.obj.hom)
    (by rwa [Sieve.ofArrows_category]) 1).mpr
  intro i
  apply ((FiniteLocallyFreeSheaf.pullback _).obj E).isInvertible_iff_forall_rank_eq_one.mp
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
  exact h _ i.property

/-- Invertibility of a quasi-coherent module can be checked on any fpqc covering family. -/
theorem isInvertible_iff_forall_pullback_of_mem_fpqcTopology {ι : Type v}
    {X : Scheme.{u}} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
    (hf : Sieve.ofArrows Y f ∈ Scheme.fpqcTopology X) (M : X.Modules)
    [M.IsQuasicoherent] :
    isInvertible X M ↔ ∀ i, isInvertible (Y i) ((Scheme.Modules.pullback (f i)).obj M) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ isInvertible_of_mem_fpqcTopology M hf ?_⟩
  · have := h
    exact isInvertible_pullback (f i) M
  · intro Z g hg
    rw [← Sieve.ofArrows.fac hg]
    exact isInvertible_pullback_comp M _ _ (hM := h (Sieve.ofArrows.i hg))

end SheafOfModules

namespace Descent

private noncomputable def invertibleInclusionFullyFaithful (U : Scheme.{u}) :
    ((Pseudofunctor.ObjectProperty.ι isInvertible).app (.mk (op U))).toFunctor.FullyFaithful :=
  (isInvertible.prop (.mk (op U))).fullyFaithfulι

/-- Invertible modules and their morphisms descend across any fpqc covering family. -/
private theorem invertiblePseudofunctor_isEquivalence_toDescentData
    {ι : Type v} {X : Scheme.{u}} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
    (hf : Sieve.ofArrows Y f ∈ Scheme.fpqcTopology X) :
    (invertiblePseudofunctor.toDescentData f).IsEquivalence := by
  have := qcohPseudofunctor.isEquivalence_toDescentData f hf
  apply (Pseudofunctor.ObjectProperty.ι isInvertible).isEquivalence_toDescentData_of_essImage f
    invertibleInclusionFullyFaithful
  intro M hM
  have : M.obj.IsQuasicoherent := M.property
  refine ⟨⟨M, (isInvertible_prop_iff _ _).mpr
    ((SheafOfModules.isInvertible_iff_forall_pullback_of_mem_fpqcTopology f hf M.obj).2 ?_)⟩,
    ⟨Iso.refl _⟩⟩
  intro j
  obtain ⟨N, ⟨e⟩⟩ := hM j
  let e' := (_root_.SheafOfModules.isQuasicoherent (Y j).ringCatSheaf).ι.mapIso e
  have hp := qcohPseudofunctor_map_toFunctor_obj_obj (f j).op.toLoc M
  exact (SheafOfModules.isInvertible (Y j)).prop_of_iso (e' ≪≫ eqToIso hp)
    ((isInvertible_prop_iff _ _).mp N.property)

/-- The pseudofunctor of invertible modules is an fpqc stack. -/
instance invertiblePseudofunctor_isStack_fpqcTopology :
    invertiblePseudofunctor.{u}.IsStack Scheme.fpqcTopology :=
  .of_isStackFor fun _ R hR ↦
    (Pseudofunctor.isStackFor_iff _ _).2
      (invertiblePseudofunctor_isEquivalence_toDescentData _
        (by simpa only [Sieve.ofArrows_category', Sieve.generate_sieve] using hR))

/-- Quasi-coherent descent data with invertible components over an fpqc covering family
come from an invertible sheaf, compatibly with all transition maps. -/
theorem exists_invertibleSheaf_nonempty_iso_of_mem_fpqcTopology {ι : Type v}
    {X : Scheme.{u}} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
    (hf : Sieve.ofArrows Y f ∈ Scheme.fpqcTopology X) (D : qcohPseudofunctor.DescentData f)
    (hD : ∀ i, SheafOfModules.isInvertible (Y i) (D.obj i).obj) :
    ∃ L : InvertibleSheaf X,
      Nonempty ((qcohPseudofunctor.toDescentData f).obj
        ((InvertibleSheaf.toQuasicoherent X).obj L) ≅ D) := by
  let η := Pseudofunctor.ObjectProperty.ι isInvertible.{u}
  let M (i : ι) : invertiblePseudofunctor.obj (.mk (op (Y i))) :=
    ⟨D.obj i, (isInvertible_prop_iff _ _).mpr (hD i)⟩
  let e (i : ι) : (η.app (.mk (op (Y i)))).toFunctor.obj (M i) ≅ D.obj i := Iso.refl _
  have : (isInvertible.fullsubcategory.toDescentData f).IsEquivalence :=
    invertiblePseudofunctor.isEquivalence_toDescentData f hf
  have hImage :
      ((η.app (.mk (op X))).toFunctor ⋙ qcohPseudofunctor.toDescentData f).essImage D := by
    rw [← Functor.essImage_eq_of_natIso (η.toDescentDataCompMapDescentDataIso f),
      Functor.essImage_comp_of_essSurj]
    exact ⟨η.liftDescentData f invertibleInclusionFullyFaithful D e,
      ⟨η.mapDescentDataLiftDescentDataIso f invertibleInclusionFullyFaithful D e⟩⟩
  obtain ⟨L, ⟨eL⟩⟩ := hImage
  refine ⟨⟨L.obj.obj, (isInvertible_prop_iff _ _).mp L.property⟩, ⟨?_⟩⟩
  -- Forgetting the line-bundle proof retains the same quasi-coherent module as the inclusion.
  exact eL

end Descent

end TauCeti.AlgebraicGeometry
