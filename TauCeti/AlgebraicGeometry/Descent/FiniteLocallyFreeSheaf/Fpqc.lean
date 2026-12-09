/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Sites.QuasiCompact
import TauCeti.AlgebraicGeometry.Cover.Sigma
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Affine
import TauCeti.AlgebraicGeometry.Sites.BigZariski
import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# Fpqc descent of invertible sheaves

An invertible sheaf can be recognized among quasi-coherent modules by its pullbacks along
an fpqc covering family. Invertible quasi-coherent descent data therefore come from an
invertible sheaf on the base via `qcohPseudofunctor_isStack_fpqcTopology`.

## References

* The Stacks Project, Proposition 35.5.2 (023T), fpqc descent of quasi-coherent modules.
* The Stacks Project, Lemma 35.7.6 (05B2), descent of finite locally free modules.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u v

namespace SheafOfModules

/-- Over an affine base, an fpqc covering sieve with invertible pullbacks contains a finite
affine refinement whose disjoint union detects invertibility. -/
private theorem isInvertible_spec_of_mem_fpqcTopology {R : CommRingCat.{u}}
    (M : (Spec R).Modules) [M.IsQuasicoherent] (S : Sieve (Spec R))
    (hS : S ∈ Scheme.fpqcTopology (Spec R))
    (h : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ Spec R), S f →
      isInvertible Y ((Scheme.Modules.pullback f).obj M)) :
    isInvertible (Spec R) M := by
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS
  obtain ⟨Q, hQ, hle⟩ := hS
  obtain ⟨𝒰, hqc, rfl⟩ := (Scheme.mem_propQCPrecoverage_iff_exists_quasiCompactCover.mp hQ)
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have : (MorphismProperty.RespectsLeft @Flat.{u} @IsOpenImmersion) :=
    IsZariskiLocalAtSource.respectsLeft_isOpenImmersion
  obtain ⟨𝒱, a, hfin, _⟩ := QuasiCompactCover.exists_hom 𝒰
  have hV (i : 𝒱.cover.I₀) : isInvertible (𝒱.cover.X i)
      ((Scheme.Modules.pullback (𝒱.cover.f i)).obj M) := by
    rw [← a.w₀ i]
    exact isInvertible_pullback_comp M (𝒰.f (a.s₀ i)) (a.h₀ i)
      (hM := h _ (hle _ _ (Presieve.ofArrows.mk (a.s₀ i))))
  have : Finite 𝒱.cover.I₀ := hfin
  let _ : Fintype 𝒱.cover.I₀ := Fintype.ofFinite _
  -- The finite refinement can index a scheme coproduct after reindexing by Fin.
  let k := (Fintype.equivFin 𝒱.cover.I₀).symm
  let 𝒲 := 𝒱.cover.reindex k
  have hWfinite : Finite 𝒲.I₀ := inferInstanceAs (Finite (Fin (Fintype.card 𝒱.cover.I₀)))
  obtain ⟨A, φ, e, hflat, hsurj, hφ⟩ :=
    Scheme.Cover.exists_specMap_sigma 𝒲
      (fun _ ↦ inferInstanceAs (IsAffine (Spec _))) hWfinite
  have hσ : isInvertible (∐ 𝒲.X)
      ((Scheme.Modules.pullback (Sigma.desc 𝒲.f)).obj M) := by
    apply (isInvertible_iff_forall_pullback (sigmaOpenCover 𝒲.X) _).2
    intro i
    apply (isInvertible_pullback_comp_iff M (Sigma.desc 𝒲.f) (Sigma.ι 𝒲.X i)).1
    exact (isInvertible (𝒲.X i)).prop_of_iso
      ((Scheme.Modules.pullbackCongr (Sigma.ι_comp_desc 𝒲.f i)).app M).symm (hV (k i))
  refine isInvertible_of_pullback_specMap φ
    ((flat_and_surjective_SpecMap_iff φ).mp ⟨hflat, hsurj⟩) M ?_
  rw [hφ]
  exact isInvertible_pullback_comp M _ e.hom (hM := hσ)

/-- A quasi-coherent module is invertible if its pullback along every arrow in an fpqc
covering sieve is invertible. -/
theorem isInvertible_of_mem_fpqcTopology {X : Scheme.{u}}
    (M : X.Modules) [M.IsQuasicoherent] {S : Sieve X}
    (hS : S ∈ Scheme.fpqcTopology X)
    (h : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ X), S f →
      isInvertible Y ((Scheme.Modules.pullback f).obj M)) :
    isInvertible X M := by
  have hAffine {Y : Scheme.{u}} (f : Y ⟶ X) (hY : ∃ R : CommRingCat.{u}, Y = Spec R) :
      isInvertible Y ((Scheme.Modules.pullback f).obj M) := by
    obtain ⟨R, rfl⟩ := hY
    refine isInvertible_spec_of_mem_fpqcTopology _ _ (Scheme.fpqcTopology.pullback_stable f hS)
      (fun {_} g hg ↦ ?_)
    exact (isInvertible_pullback_comp_iff M f g).1 (h _ hg)
  exact (isInvertible_iff_forall_pullback X.affineCover M).2 fun i ↦
    hAffine (X.affineCover.f i) (X.exists_spec_affineCover_X i)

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

/-- Quasi-coherent descent data with invertible components over an fpqc covering family
come from an invertible sheaf, compatibly with all transition maps. -/
theorem exists_invertibleSheaf_nonempty_iso_of_mem_fpqcTopology {ι : Type v}
    {X : Scheme.{u}} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
    (hf : Sieve.ofArrows Y f ∈ Scheme.fpqcTopology X) (D : qcohPseudofunctor.DescentData f)
    (hD : ∀ i, SheafOfModules.isInvertible (Y i) (D.obj i).obj) :
    ∃ L : InvertibleSheaf X,
      Nonempty ((qcohPseudofunctor.toDescentData f).obj
        ((InvertibleSheaf.toQuasicoherent X).obj L) ≅ D) := by
  have := qcohPseudofunctor.isEquivalence_toDescentData f hf
  let F := qcohPseudofunctor.toDescentData f
  let M := F.objPreimage D
  let e := F.objObjPreimageIso D
  have : M.obj.IsQuasicoherent := M.property
  have hM : SheafOfModules.isInvertible X M.obj := by
    apply (SheafOfModules.isInvertible_iff_forall_pullback_of_mem_fpqcTopology f hf M.obj).2
    intro i
    let ei := Pseudofunctor.DescentData.isoApp e i
    let e' := ((_root_.SheafOfModules.isQuasicoherent (Y i).ringCatSheaf).ι).mapIso ei
    have hp : ((F.obj M).obj i).obj = (Scheme.Modules.pullback (f i)).obj M.obj :=
      qcohPseudofunctor_map_toFunctor_obj_obj (f i).op.toLoc M
    exact (SheafOfModules.isInvertible (Y i)).prop_of_iso (e'.symm ≪≫ eqToIso hp) (hD i)
  exact ⟨⟨M.obj, hM⟩, ⟨e⟩⟩

end Descent

end TauCeti.AlgebraicGeometry
