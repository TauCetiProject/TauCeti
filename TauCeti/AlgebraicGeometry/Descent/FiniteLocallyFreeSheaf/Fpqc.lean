/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Basic
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
public import TauCeti.CategoryTheory.Sites.Descent.ObjectProperty
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Sites.QuasiCompact
import TauCeti.AlgebraicGeometry.Cover.Sigma
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Affine
import TauCeti.AlgebraicGeometry.Sites.BigZariski
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.CategoryTheory.Sites.Descent.Pair
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Fpqc descent of finite locally free and invertible sheaves

Finite local freeness of a quasi-coherent module can be checked on an fpqc covering
family. The ranks may vary across components. For a finite locally free sheaf,
a prescribed rank can also be checked on the cover. So for a quasi-coherent module, being a vector
bundle of rank `n` can be checked on a covering sieve
(`AlgebraicGeometry.Scheme.Modules.isVectorBundleOfRank_of_mem_fpqcTopology`) or a covering family
(`AlgebraicGeometry.Scheme.Modules.isVectorBundleOfRank_iff_forall_pullback_of_mem_fpqcTopology`).

Two finite locally free sheaves on the members of a covering by two monomorphisms, with an
isomorphism over the intersection, glue
(`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exists_glue_of_pair`).

The rank-one case recovers descent of invertibility. Invertible modules and their
morphisms satisfy effective fpqc descent.

Quasi-coherent descent data on an fpqc covering family come from a finite locally free
sheaf exactly when their components are finite locally free. The rank of a component at a
point is the rank of that sheaf at the image point. A given quasi-coherent sheaf inducing the
datum is finite locally free exactly when the components are
(`TauCeti.AlgebraicGeometry.Descent.isFiniteLocallyFree_iff_forall_obj_of_toDescentData_iso`).
Descent data with invertible components come from an invertible sheaf.

## References

* The Stacks Project, Proposition 35.5.2 (023T), fpqc descent of quasi-coherent modules.
* The Stacks Project, Lemma 35.7.6 (05B2), descent of finite locally free modules.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII,
  Théorème 1.1, Proposition 1.10 and Remarque 1.12, effective descent of finite locally free
  modules along one faithfully flat quasi-compact morphism.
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
  -- The finite affine refinement uses the index universe of its input, so that the disjoint union
  -- exists in the universe of the base. Therefore start from a family indexed in that universe.
  obtain ⟨ι, Z, g, -, hgS, hg⟩ := Scheme.exists_flat_ofArrows_mem_fpqcPrecoverage hS
  rw [Scheme.fpqcPrecoverage] at hg
  let P : MorphismProperty Scheme.{u} := @Flat
  obtain ⟨𝒲, hW⟩ : ∃ 𝒲 : Scheme.Cover.{u} (Scheme.propQCPrecoverage P) (Spec R),
      𝒲.forgetQc.presieve₀ ≤ S.arrows := ⟨⟨⟨ι, Z, g⟩, hg⟩, Presieve.ofArrows_le_iff.mpr hgS⟩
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

/-- **Finite locally free sheaves glue along two monomorphisms.** Let `f : U ⟶ X` and `g : V ⟶ X` be
monomorphisms generating an fpqc covering, with intersection `W`. Finite locally free sheaves `E` on
`U` and `F` on `V` with an isomorphism `e` over `W` glue to a finite locally free sheaf on `X`,
compatibly with `e`. -/
theorem FiniteLocallyFreeSheaf.exists_glue_of_pair {X U V W : Scheme.{u}} {f : U ⟶ X} {g : V ⟶ X}
    {a : W ⟶ U} {b : W ⟶ V} [Mono f] [Mono g] (H : IsPullback a b f g)
    (hf : Sieve.ofTwoArrows f g ∈ Scheme.fpqcTopology X) {E : U.Modules} {F : V.Modules}
    (hE : Scheme.Modules.isFiniteLocallyFree U E) (hF : Scheme.Modules.isFiniteLocallyFree V F)
    (e : (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback b).obj F) :
    ∃ (G : FiniteLocallyFreeSheaf X) (s : (Scheme.Modules.pullback f).obj G.obj ≅ E)
      (t : (Scheme.Modules.pullback g).obj G.obj ≅ F),
      (Scheme.Modules.pullback a).map s.hom ≫ e.hom =
        (Scheme.Modules.pullbackCompIsoOfCommSq H.toCommSq).hom.app G.obj ≫
          (Scheme.Modules.pullback b).map t.hom := by
  obtain ⟨⟨(P : X.Modules), hP⟩, s, t, hst⟩ := Descent.exists_glue_of_pair H hf
    ⟨E, E.isQuasicoherent_of_isFiniteLocallyFree hE⟩
    ⟨F, F.isQuasicoherent_of_isFiniteLocallyFree hF⟩ e
  have : P.IsQuasicoherent := hP
  exact ⟨⟨P, (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology
    (Limits.pairArrows f g) hf P).mpr fun
      | .left => (Scheme.Modules.isFiniteLocallyFree U).prop_of_iso s.symm hE
      | .right => (Scheme.Modules.isFiniteLocallyFree V).prop_of_iso t.symm hF⟩, s, t, hst⟩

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

/-- A quasi-coherent module is a vector bundle of rank `n` if its pullback along every arrow in an
fpqc covering sieve is a vector bundle of rank `n`. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isVectorBundleOfRank_of_mem_fpqcTopology
    {X : Scheme.{u}} {n : ℕ} (M : X.Modules) [M.IsQuasicoherent] {S : Sieve X}
    (hS : S ∈ Scheme.fpqcTopology X)
    (h : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ X), S f →
      Scheme.Modules.isVectorBundleOfRank Y n ((Scheme.Modules.pullback f).obj M)) :
    Scheme.Modules.isVectorBundleOfRank X n M := by
  choose h₁ h₂ using fun (Y : Scheme.{u}) (f : Y ⟶ X) (hf : S f) ↦
    Scheme.Modules.isVectorBundleOfRank_iff.1 (h f hf)
  have hfin := Scheme.Modules.isFiniteLocallyFree_of_mem_fpqcTopology M hS h₁
  refine Scheme.Modules.isVectorBundleOfRank_iff.2 ⟨hfin,
    (FiniteLocallyFreeSheaf.isConstantRank_iff _ n).2 <|
      (FiniteLocallyFreeSheaf.forall_rank_eq_iff_forall_pullback_of_mem_fpqcTopology
        (fun g : S.arrows.category ↦ g.obj.hom) (by rwa [Sieve.ofArrows_category])
        ⟨M, hfin⟩ n).2 fun g y ↦ ?_⟩
  rw [FiniteLocallyFreeSheaf.rank_pullback_apply,
    ← FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply g.obj.hom ⟨M, hfin⟩
      (h₁ _ _ g.property) y]
  exact (FiniteLocallyFreeSheaf.isConstantRank_iff _ n).1 (h₂ _ _ g.property) y

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

/-- Being a vector bundle of rank `n` can be checked on any fpqc covering family, for quasi-coherent
modules. -/
theorem isVectorBundleOfRank_iff_forall_pullback_of_mem_fpqcTopology {ι : Type v}
    {X : Scheme.{u}} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
    (hf : Sieve.ofArrows Y f ∈ Scheme.fpqcTopology X) (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    isVectorBundleOfRank X n M ↔ ∀ i, isVectorBundleOfRank (Y i) n ((pullback (f i)).obj M) := by
  refine ⟨fun h i ↦ isVectorBundleOfRank_pullback (f i) h,
    fun h ↦ isVectorBundleOfRank_of_mem_fpqcTopology M hf fun Z g hg ↦ ?_⟩
  obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff Y f g).1 hg
  exact (isVectorBundleOfRank Z n).prop_of_iso ((pullbackComp a (f i)).app M)
    (isVectorBundleOfRank_pullback a (h i))

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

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
  simp only [← Scheme.Modules.isVectorBundleOfRank_one] at h ⊢
  exact Scheme.Modules.isVectorBundleOfRank_of_mem_fpqcTopology M hS h

/-- Invertibility of a quasi-coherent module can be checked on any fpqc covering family. -/
theorem isInvertible_iff_forall_pullback_of_mem_fpqcTopology {ι : Type v}
    {X : Scheme.{u}} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
    (hf : Sieve.ofArrows Y f ∈ Scheme.fpqcTopology X) (M : X.Modules)
    [M.IsQuasicoherent] :
    isInvertible X M ↔ ∀ i, isInvertible (Y i) ((Scheme.Modules.pullback (f i)).obj M) := by
  simpa only [Scheme.Modules.isVectorBundleOfRank_one] using
    Scheme.Modules.isVectorBundleOfRank_iff_forall_pullback_of_mem_fpqcTopology f hf M 1

end SheafOfModules

namespace Descent

private noncomputable def invertibleInclusionFullyFaithful (U : Scheme.{u}) :
    ((Pseudofunctor.ObjectProperty.ι isInvertible).app (.mk (op U))).toFunctor.FullyFaithful :=
  (isInvertible.prop (.mk (op U))).fullyFaithfulι

/-- Invertibility of quasi-coherent modules is local for the fpqc topology. -/
instance isLocal_isInvertible : isInvertible.{u}.IsLocal Scheme.fpqcTopology where
  prop_of_covering {_ M _} hR h :=
    have : M.obj.IsQuasicoherent := M.property
    (isInvertible_prop_iff _ _).2 (SheafOfModules.isInvertible_of_mem_fpqcTopology M.obj hR
      fun _ f hf ↦ (isInvertible_prop_iff _ _).1 (h f hf))

/-- The pseudofunctor of invertible modules is an fpqc stack. -/
instance invertiblePseudofunctor_isStack_fpqcTopology :
    invertiblePseudofunctor.{u}.IsStack Scheme.fpqcTopology :=
  inferInstanceAs (isInvertible.fullsubcategory.IsStack Scheme.fpqcTopology)

/-- If a quasi-coherent sheaf `M` induces the descent datum `D` along an fpqc covering family, then
`M` is finite locally free if and only if every component of `D` is. -/
theorem isFiniteLocallyFree_iff_forall_obj_of_toDescentData_iso {ι : Type v}
    {X : Scheme.{u}} {Y : ι → Scheme.{u}} {f : ∀ i, Y i ⟶ X}
    (hf : Sieve.ofArrows Y f ∈ Scheme.fpqcTopology X) {D : qcohPseudofunctor.DescentData f}
    {M : QuasicoherentSheaf X} (e : (qcohPseudofunctor.toDescentData f).obj M ≅ D) :
    Scheme.Modules.isFiniteLocallyFree X M.obj ↔
      ∀ i, Scheme.Modules.isFiniteLocallyFree (Y i) (D.obj i).obj := by
  have : M.obj.IsQuasicoherent := M.property
  exact (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology f hf
    M.obj).trans <| forall_congr' fun i ↦
      (Scheme.Modules.isFiniteLocallyFree (Y i)).prop_iff_of_iso
        (qcohPullbackIsoOfToDescentDataIso e i)

/-- Quasi-coherent descent data over an fpqc covering family come from a finite locally free
sheaf, compatibly with all transition maps, if and only if every component is finite locally
free. -/
theorem exists_finiteLocallyFreeSheaf_nonempty_iso_iff_of_mem_fpqcTopology {ι : Type v}
    {X : Scheme.{u}} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
    (hf : Sieve.ofArrows Y f ∈ Scheme.fpqcTopology X) (D : qcohPseudofunctor.DescentData f) :
    (∃ E : FiniteLocallyFreeSheaf X,
      Nonempty ((qcohPseudofunctor.toDescentData f).obj
        ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) ≅ D)) ↔
      ∀ i, Scheme.Modules.isFiniteLocallyFree (Y i) (D.obj i).obj := by
  -- In both directions `FiniteLocallyFreeSheaf.toQuasicoherent` only forgets local freeness, so the
  -- underlying module of its value at `E` is `E.obj` (`toQuasicoherent_obj_obj`).
  refine ⟨fun ⟨E, ⟨e⟩⟩ ↦
    (isFiniteLocallyFree_iff_forall_obj_of_toDescentData_iso hf e).1 E.property, fun hD ↦ ?_⟩
  have := qcohPseudofunctor.isEquivalence_toDescentData f hf
  let M := (qcohPseudofunctor.toDescentData f).objPreimage D
  let e := (qcohPseudofunctor.toDescentData f).objObjPreimageIso D
  exact ⟨⟨M.obj, (isFiniteLocallyFree_iff_forall_obj_of_toDescentData_iso hf e).2 hD⟩, ⟨e⟩⟩

/-- If a finite locally free sheaf `E` induces the descent datum `D` along the family `f`, then
the rank of the component `D.obj i` at `y` is the rank of `E` at `f i y`. -/
theorem rank_mk_obj_apply_of_toDescentData_iso {ι : Type v}
    {X : Scheme.{u}} {Y : ι → Scheme.{u}} {f : ∀ i, Y i ⟶ X}
    {D : qcohPseudofunctor.DescentData f} {E : FiniteLocallyFreeSheaf X}
    (e : (qcohPseudofunctor.toDescentData f).obj
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) ≅ D) (i : ι)
    (hD : Scheme.Modules.isFiniteLocallyFree (Y i) (D.obj i).obj) (y : Y i) :
    FiniteLocallyFreeSheaf.rank ⟨(D.obj i).obj, hD⟩ y = E.rank (f i y) := by
  have h := Scheme.Modules.isFiniteLocallyFree_pullback (f i) E.property
  -- The source of the comparison is the pullback of `E.obj`, by
  -- `FiniteLocallyFreeSheaf.toQuasicoherent_obj_obj`.
  rw [← FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply (f i) E h y,
    FiniteLocallyFreeSheaf.rank_eq_of_iso (E := ⟨_, h⟩) (F := ⟨_, hD⟩)
      (qcohPullbackIsoOfToDescentDataIso e i)]

/-- Quasi-coherent descent data with invertible components over an fpqc covering family
come from an invertible sheaf, compatibly with all transition maps. -/
theorem exists_invertibleSheaf_nonempty_iso_of_mem_fpqcTopology {ι : Type v}
    {X : Scheme.{u}} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
    (hf : Sieve.ofArrows Y f ∈ Scheme.fpqcTopology X) (D : qcohPseudofunctor.DescentData f)
    (hD : ∀ i, SheafOfModules.isInvertible (Y i) (D.obj i).obj) :
    ∃ L : InvertibleSheaf X,
      Nonempty ((qcohPseudofunctor.toDescentData f).obj
        ((InvertibleSheaf.toQuasicoherent X).obj L) ≅ D) := by
  obtain ⟨E, ⟨e⟩⟩ :=
    (exists_finiteLocallyFreeSheaf_nonempty_iso_iff_of_mem_fpqcTopology f hf D).2
      fun i ↦ (Y i).isInvertible_le_isFiniteLocallyFree _ (hD i)
  have : E.obj.IsQuasicoherent := E.obj.isQuasicoherent_of_isFiniteLocallyFree E.property
  -- The line bundle and `E` have the same underlying quasi-coherent module, so `e` serves for both.
  exact ⟨⟨E.obj, (SheafOfModules.isInvertible_iff_forall_pullback_of_mem_fpqcTopology f hf
    E.obj).2 fun i ↦ (SheafOfModules.isInvertible (Y i)).prop_of_iso
      (qcohPullbackIsoOfToDescentDataIso e i).symm (hD i)⟩, ⟨e⟩⟩

end Descent

end TauCeti.AlgebraicGeometry
