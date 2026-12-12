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
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Fpqc descent of invertible sheaves

An invertible sheaf can be recognized among quasi-coherent modules by its pullbacks along
an fpqc covering family. Invertible modules and their morphisms satisfy effective fpqc
descent. This also descends quasi-coherent descent data whose components are invertible.

## References

* The Stacks Project, Proposition 35.5.2 (023T), fpqc descent of quasi-coherent modules.
* The Stacks Project, Lemma 35.7.6 (05B2), descent of finite locally free modules.
-/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry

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

/-- Invertibility as a pullback-stable property of quasi-coherent modules. -/
def isInvertible : qcohPseudofunctor.{u}.ObjectProperty where
  prop T M := SheafOfModules.isInvertible T.as.unop M.obj

/-- The fibrewise property is invertibility of the underlying module. -/
@[simp]
theorem isInvertible_prop_iff (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (M : qcohPseudofunctor.obj T) :
    isInvertible.prop T M ↔ SheafOfModules.isInvertible T.as.unop M.obj := Iff.rfl

instance : isInvertible.{u}.IsClosedUnderMapObj where
  map_obj {_ _} M hM f := by
    have : SheafOfModules.isInvertible _ M.obj := (isInvertible_prop_iff _ _).mp hM
    exact (isInvertible_prop_iff _ _).mpr (SheafOfModules.isInvertible_pullback f.as.unop M.obj)

/-- The category-valued pseudofunctor of invertible modules and all their morphisms.
The fibre type is the full subcategory of invertible quasi-coherent modules. -/
@[expose]
noncomputable def invertiblePseudofunctor : SchPseudofunctor.{u} :=
  isInvertible.fullsubcategory

/-- The fibre consists of the invertible quasi-coherent modules. -/
@[simp]
theorem invertiblePseudofunctor_obj (X : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    invertiblePseudofunctor.obj X = Cat.of (isInvertible.Obj X) := (rfl)

/-- The pullback functor restricts to the full subcategory of invertible modules. -/
@[simp]
theorem invertiblePseudofunctor_map {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : X ⟶ Y) :
    invertiblePseudofunctor.map f = (isInvertible.map f).toCatHom := (rfl)

/-- Invertible modules and their morphisms descend across any fpqc covering family. -/
theorem invertiblePseudofunctor_isEquivalence_toDescentData
    {ι : Type v} {X : Scheme.{u}} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
    (hf : Sieve.ofArrows Y f ∈ Scheme.fpqcTopology X) :
    (invertiblePseudofunctor.toDescentData f).IsEquivalence := by
  have := qcohPseudofunctor.isEquivalence_toDescentData f hf
  apply (Pseudofunctor.ObjectProperty.ι isInvertible).isEquivalence_toDescentData_of_essImage f
    (fun U ↦ (isInvertible.prop (.mk (op U))).fullyFaithfulι)
  intro M hM
  have : M.obj.IsQuasicoherent := M.property
  refine ⟨⟨M, (isInvertible_prop_iff _ _).mpr
    ((SheafOfModules.isInvertible_iff_forall_pullback_of_mem_fpqcTopology f hf M.obj).2 ?_)⟩,
    ⟨Iso.refl _⟩⟩
  intro j
  obtain ⟨N, ⟨e⟩⟩ := hM j
  exact (SheafOfModules.isInvertible (Y j)).prop_of_iso
    ((_root_.SheafOfModules.isQuasicoherent (Y j).ringCatSheaf).ι.mapIso e)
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
  have hη (U : Scheme.{u}) : (η.app (.mk (op U))).toFunctor.FullyFaithful :=
    (isInvertible.prop (.mk (op U))).fullyFaithfulι
  have := invertiblePseudofunctor_isEquivalence_toDescentData f hf
  let D' := η.liftDescentData f hη D e
  let F := invertiblePseudofunctor.toDescentData f
  let L := F.objPreimage D'
  refine ⟨⟨L.obj.obj, (isInvertible_prop_iff _ _).mp L.property⟩, ⟨?_⟩⟩
  exact (η.toDescentDataCompMapDescentDataIso f).symm.app L ≪≫
    (η.mapDescentData f).mapIso (F.objObjPreimageIso D') ≪≫
      η.mapDescentDataLiftDescentDataIso f hη D e

end Descent

end TauCeti.AlgebraicGeometry
