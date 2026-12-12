/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCrossings.Strict
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Gluing
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent
import TauCeti.RingTheory.RegularLocalRing.AssociatedGraded

/-!
# Normal crossings divisors

An ideal sheaf `D` on a scheme `X` is a *normal crossings divisor* (`IsNormalCrossings`) if it
becomes a strict normal crossings divisor (`IsStrictNormalCrossings`) after base change along some
surjective étale morphism `f : X' ⟶ X` (de Jong 1996, 2.4). Unlike strict normal crossings,
components of `D` may cross themselves: a nodal curve on a surface is normal crossings, even when
irreducible.

Because strict normal crossings divisors pull back along smooth morphisms, normal crossings
divisors pull back along smooth morphisms and satisfy étale descent
(`IsNormalCrossings.comap`, `IsNormalCrossings.of_etale_of_surjective`). Along a normal crossings
divisor, the local rings of `X` are regular, so on a locally Noetherian scheme `D` is an effective
Cartier divisor, and at every point `x` the stalk order `D.stalkOrder x` is bounded above by the
local Krull dimension `dim 𝒪_{X,x}` (`IsNormalCrossings.stalkOrder_le_ringKrullDim`).

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.IsNormalCrossings`: `D` pulls back to a strict normal
  crossings divisor along a surjective étale morphism.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.IsStrictNormalCrossings.isNormalCrossings`: every
  strict normal crossings divisor is a normal crossings divisor.
* `AlgebraicGeometry.Scheme.IdealSheafData.isNormalCrossings_top`: the empty divisor is normal
  crossings.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsNormalCrossings.isRegularLocalRing_stalk`: the
  ambient scheme has regular local rings at every point of a normal crossings divisor.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsNormalCrossings.isEffectiveCartier`: on a locally
  Noetherian scheme, a normal crossings divisor is an effective Cartier divisor.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsNormalCrossings.comap` and
  `AlgebraicGeometry.Scheme.IdealSheafData.isNormalCrossings_iff_of_etale_of_surjective`: smooth
  pullback and étale descent.
* `AlgebraicGeometry.Scheme.IdealSheafData.isStrictNormalCrossings_sigma`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isStrictNormalCrossings_sigma_iff`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isNormalCrossings_of_finite_etale_cover`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isNormalCrossings_iff_of_finite_etale_cover`, and
  `AlgebraicGeometry.Scheme.IdealSheafData.isNormalCrossings_of_forall_exists_etale`: finite
  disjoint unions and étale covers.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsStrictNormalCrossings.stalkOrder_le_ringKrullDim` and
  `AlgebraicGeometry.Scheme.IdealSheafData.IsNormalCrossings.stalkOrder_le_ringKrullDim`: the
  multiplicity at any point is at most the Krull dimension of the local ring.

## References

* A. J. de Jong, *Smoothness, semi-stability and alterations*, Publ. Math. IHÉS 83 (1996),
  2.4.
* [Stacks Project, Tag 0CBN](https://stacks.math.columbia.edu/tag/0CBN).
-/

public section

open CategoryTheory Limits IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

/-- An ideal sheaf `D` on `X` is a *normal crossings divisor* if there is a surjective étale
morphism `f : X' ⟶ X` such that `D.comap f` is a strict normal crossings divisor. -/
def IsNormalCrossings (D : X.IdealSheafData) : Prop :=
  ∃ (X' : Scheme.{u}) (f : X' ⟶ X), Etale f ∧ Surjective f ∧ (D.comap f).IsStrictNormalCrossings

theorem isNormalCrossings_iff {D : X.IdealSheafData} :
    D.IsNormalCrossings ↔
      ∃ (X' : Scheme.{u}) (f : X' ⟶ X),
        Etale f ∧ Surjective f ∧ (D.comap f).IsStrictNormalCrossings :=
  Iff.rfl

/-- **Every strict normal crossings divisor is normal crossings.** -/
theorem IsStrictNormalCrossings.isNormalCrossings {D : X.IdealSheafData}
    (hD : D.IsStrictNormalCrossings) : D.IsNormalCrossings :=
  ⟨X, 𝟙 X, inferInstance, inferInstance, by simpa only [comap_id] using hD⟩

/-- **The empty divisor is normal crossings.** -/
@[simp]
theorem isNormalCrossings_top : (⊤ : X.IdealSheafData).IsNormalCrossings :=
  isStrictNormalCrossings_top.isNormalCrossings

/-- **The ambient scheme is regular along a normal crossings divisor.** -/
theorem IsNormalCrossings.isRegularLocalRing_stalk {D : X.IdealSheafData}
    (hD : D.IsNormalCrossings) {x : X} (hx : x ∈ D.support) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨X', f, _, _, hSNC⟩ := hD
  obtain ⟨x', rfl⟩ := f.surjective x
  have hx' : x' ∈ (D.comap f).support := (support_comap D f).symm ▸ hx
  obtain ⟨C, -, hreg, -⟩ := isStrictNormalCrossings_iff.mp hSNC
  have := hreg x' hx'
  exact f.isRegularLocalRing_stalk_of_flat x'

/-- **On a locally Noetherian scheme, a normal crossings divisor is an effective Cartier
divisor.** -/
theorem IsNormalCrossings.isEffectiveCartier [IsLocallyNoetherian X] {D : X.IdealSheafData}
    (hD : D.IsNormalCrossings) : D.IsEffectiveCartier := by
  obtain ⟨X', f, _, _, hSNC⟩ := hD
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact IsEffectiveCartier.of_comap f hSNC.isEffectiveCartier

/-- **Normal crossings divisors pull back along smooth morphisms.** -/
theorem IsNormalCrossings.comap {D : Y.IdealSheafData} (hD : D.IsNormalCrossings)
    (f : X ⟶ Y) [Smooth f] : (D.comap f).IsNormalCrossings := by
  obtain ⟨Y', g, _, _, hSNC⟩ := hD
  refine ⟨pullback f g, pullback.fst f g, inferInstance, inferInstance, ?_⟩
  rw [← comap_comp, pullback.condition, comap_comp]
  exact hSNC.comap (pullback.snd f g)

/-- **Étale descent for normal crossings divisors.** If the inverse image of `D` along a
surjective étale morphism is normal crossings, then `D` is normal crossings. -/
theorem IsNormalCrossings.of_etale_of_surjective {D : Y.IdealSheafData} (f : X ⟶ Y)
    [Etale f] [Surjective f] (hD : (D.comap f).IsNormalCrossings) : D.IsNormalCrossings := by
  obtain ⟨X', g, _, _, hSNC⟩ := hD
  exact ⟨X', g ≫ f, inferInstance, inferInstance, (comap_comp D g f).symm ▸ hSNC⟩

/-- **Étale invariance of normal crossings divisors.** Along a surjective étale morphism, `D` is
normal crossings if and only if its inverse image is normal crossings. -/
theorem isNormalCrossings_iff_of_etale_of_surjective {D : Y.IdealSheafData} (f : X ⟶ Y)
    [Etale f] [Surjective f] : (D.comap f).IsNormalCrossings ↔ D.IsNormalCrossings :=
  ⟨IsNormalCrossings.of_etale_of_surjective f, fun h ↦ h.comap f⟩

section Coproduct

private theorem extendSigma_compat {ι : Type u} (X : ι → Scheme.{u}) (i : ι)
    (K : (X i).IdealSheafData) (j k : ι) {W : Scheme.{u}} (a : W ⟶ X j) (b : W ⟶ X k)
    (hab : a ≫ Sigma.ι X j = b ≫ Sigma.ι X k) :
    (by classical exact (if h : j = i then h ▸ K else ⊤).comap a) =
      (by classical exact (if h : k = i then h ▸ K else ⊤).comap b) := by
  by_cases hjk : j = k
  · subst hjk
    have heq : a = b := (cancel_mono (Sigma.ι X j)).mp hab
    subst heq
    rfl
  · have hEmpty : IsEmpty W := isEmpty_of_commSq_sigmaι_of_ne ⟨hab⟩ hjk
    exact le_antisymm (le_iff_forall_stalkIdeal_le.mpr fun w ↦ hEmpty.elim w)
      (le_iff_forall_stalkIdeal_le.mpr fun w ↦ hEmpty.elim w)

private noncomputable def extendSigma {ι : Type u} (X : ι → Scheme.{u}) (i : ι)
    (K : (X i).IdealSheafData) : (∐ X).IdealSheafData := by
  classical
  exact (existsUnique_comap_eq_of_isOpenImmersion (Sigma.ι X)
    (sigmaOpenCover X).iSup_opensRange
    (fun j ↦ if h : j = i then h ▸ K else ⊤) (extendSigma_compat X i K)).exists.choose

private theorem comap_extendSigma_eq_self {ι : Type u} (X : ι → Scheme.{u}) (i : ι)
    (K : (X i).IdealSheafData) :
    (extendSigma X i K).comap (Sigma.ι X i) = K := by
  classical
  have hspec := (existsUnique_comap_eq_of_isOpenImmersion (Sigma.ι X)
    (sigmaOpenCover X).iSup_opensRange
    (fun j ↦ if h : j = i then h ▸ K else ⊤) (extendSigma_compat X i K)).exists.choose_spec i
  simpa [extendSigma] using hspec

private theorem comap_extendSigma_of_ne {ι : Type u} (X : ι → Scheme.{u}) {i j : ι}
    (hij : j ≠ i) (K : (X i).IdealSheafData) :
    (extendSigma X i K).comap (Sigma.ι X j) = ⊤ := by
  classical
  have hspec := (existsUnique_comap_eq_of_isOpenImmersion (Sigma.ι X)
    (sigmaOpenCover X).iSup_opensRange
    (fun k ↦ if h : k = i then h ▸ K else ⊤) (extendSigma_compat X i K)).exists.choose_spec j
  simpa [extendSigma, hij] using hspec

private noncomputable def sigmaSNCData {ι : Type u} [Fintype ι] (X : ι → Scheme.{u})
    (C : ∀ i, (X i).SNCData) : (∐ X).SNCData where
  ι := Σ i, (C i).ι
  comp p := extendSigma X p.1 ((C p.1).comp p.2)

private theorem comap_divisor_sigmaSNCData {ι : Type u} [Fintype ι] (X : ι → Scheme.{u})
    (C : ∀ i, (X i).SNCData) (i : ι) :
    (sigmaSNCData X C).divisor.comap (Sigma.ι X i) = (C i).divisor := by
  classical
  rw [SNCData.divisor_def, SNCData.divisor_def, comap_prod]
  calc
    ∏ p : (sigmaSNCData X C).ι, ((sigmaSNCData X C).comp p).comap (Sigma.ι X i)
      = ∏ p ∈ Finset.univ.filter (fun p : (sigmaSNCData X C).ι ↦ p.1 = i),
          ((sigmaSNCData X C).comp p).comap (Sigma.ι X i) := by
        refine (Finset.prod_filter_of_ne fun p _ hp ↦ ?_).symm
        by_contra hpi
        exact hp (comap_extendSigma_of_ne X (Ne.symm hpi) _)
    _ = ∏ q : (C i).ι, (C i).comp q := by
        refine (Finset.prod_bij (fun q _ ↦ (⟨i, q⟩ : (sigmaSNCData X C).ι))
          (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          (fun _ _ _ _ h ↦ (Function.Embedding.sigmaMk (β := fun j ↦ (C j).ι) i).injective h)
          (fun p hp ↦ ?_)
          (fun q _ ↦ (comap_extendSigma_eq_self X i ((C i).comp q)).symm)).symm
        rcases p with ⟨j, q⟩
        obtain rfl : j = i := (Finset.mem_filter.mp hp).2
        exact ⟨q, Finset.mem_univ _, rfl⟩

private theorem comap_stratum_sigmaSNCData_of_ne {ι : Type u} [Fintype ι] (X : ι → Scheme.{u})
    (C : ∀ i, (X i).SNCData) {J : Finset (sigmaSNCData X C).ι} {i : ι}
    (hi : ∃ p ∈ J, p.1 ≠ i) :
    ((sigmaSNCData X C).stratum J).comap (Sigma.ι X i) = ⊤ := by
  obtain ⟨p, hp, hpi⟩ := hi
  rw [SNCData.stratum_def, ← Finset.sup_eq_iSup]
  have hcomp : ((sigmaSNCData X C).comp p).comap (Sigma.ι X i) = ⊤ :=
    comap_extendSigma_of_ne X hpi.symm _
  have hle : ((sigmaSNCData X C).comp p).comap (Sigma.ι X i) ≤
      (J.sup (sigmaSNCData X C).comp).comap (Sigma.ι X i) :=
    comap_mono (Sigma.ι X i) (Finset.le_sup hp)
  exact top_unique (hcomp ▸ hle)

private theorem comap_stratum_sigmaSNCData_of_all_eq {ι : Type u} [Fintype ι]
    (X : ι → Scheme.{u}) (C : ∀ i, (X i).SNCData) {J : Finset (sigmaSNCData X C).ι}
    (i : ι) (hi : ∀ p ∈ J, p.1 = i) :
    ((sigmaSNCData X C).stratum J).comap (Sigma.ι X i) =
      (C i).stratum (J.preimage (Function.Embedding.sigmaMk (β := fun j ↦ (C j).ι) i)
        (Function.Embedding.sigmaMk (β := fun j ↦ (C j).ι) i).injective.injOn) := by
  classical
  rw [SNCData.stratum_def, SNCData.stratum_def, ← Finset.sup_eq_iSup, ← Finset.sup_eq_iSup]
  refine le_antisymm ?_ ?_
  · rw [← le_map_iff_comap_le]
    refine Finset.sup_le fun p hp ↦ le_map_iff_comap_le.mpr ?_
    obtain ⟨q, rfl⟩ : ∃ q : (C i).ι, (⟨i, q⟩ : (sigmaSNCData X C).ι) = p := by
      cases p with | mk j q => cases hi ⟨j, q⟩ hp; exact ⟨q, rfl⟩
    have hcomp : ((sigmaSNCData X C).comp ⟨i, q⟩).comap (Sigma.ι X i) = (C i).comp q :=
      comap_extendSigma_eq_self X i _
    rw [hcomp]
    exact Finset.le_sup (Finset.mem_preimage.mpr hp)
  · exact Finset.sup_le fun q hq ↦ by
      have hcomp : (C i).comp q = ((sigmaSNCData X C).comp ⟨i, q⟩).comap (Sigma.ι X i) :=
        (comap_extendSigma_eq_self X i _).symm
      rw [hcomp]
      exact comap_mono (Sigma.ι X i) (Finset.le_sup (Finset.mem_preimage.mp hq))

private theorem isIso_subschemeMap_sigma {ι : Type u} [Fintype ι] (X : ι → Scheme.{u})
    (C : ∀ i, (X i).SNCData) {J : Finset (sigmaSNCData X C).ι} {i : ι}
    (hJ : J.Nonempty) (hmix : ∀ p ∈ J, p.1 = i) (J' : Finset (C i).ι)
    (hcomap : ((sigmaSNCData X C).stratum J).comap (Sigma.ι X i) = (C i).stratum J') :
    IsIso (subschemeMap ((C i).stratum J') ((sigmaSNCData X C).stratum J) (Sigma.ι X i)
      (le_map_iff_comap_le.mpr hcomap.le)) := by
  let I := (sigmaSNCData X C).stratum J
  let I' := (C i).stratum J'
  let g := subschemeMap I' I (Sigma.ι X i) (le_map_iff_comap_le.mpr hcomap.le)
  let g₀ := subschemeMap (I.comap (Sigma.ι X i)) I (Sigma.ι X i) (I.le_map_comap _)
  have hg₀eq : (I.comapIso (Sigma.ι X i)).hom ≫ pullback.snd _ _ = g₀ :=
    comapIso_hom_snd I (Sigma.ι X i)
  have hg₀ : IsOpenImmersion g₀ := by rw [← hg₀eq]; infer_instance
  have hfac : g = eqToHom (congrArg subscheme hcomap.symm) ≫ g₀ := by
    rw [← cancel_mono I.subschemeι, Category.assoc, subschemeMap_subschemeι,
      subschemeMap_subschemeι, eqToHom_subschemeι_assoc]
    exact hcomap.symm
  have : IsOpenImmersion g := by rw [hfac]; infer_instance
  refine (isIso_iff_isOpenImmersion_and_surjective g).mpr ⟨this, ⟨fun y ↦ ?_⟩⟩
  obtain ⟨(j : ι), (z : X j), hz⟩ := (sigmaOpenCover X).exists_eq (I.subschemeι y)
  have hz₀ : Sigma.ι X j z = I.subschemeι y := hz
  clear hz
  have hmem : Sigma.ι X j z ∈ I.support := by
    rw [hz₀, ← SetLike.mem_coe, ← range_subschemeι]
    exact ⟨y, rfl⟩
  have hzj : z ∈ (I.comap (Sigma.ι X j)).support := by
    rw [support_comap]
    exact hmem
  have hji : j = i := by
    by_contra hne
    obtain ⟨p, hp⟩ := hJ
    have htop := comap_stratum_sigmaSNCData_of_ne X C
      ⟨p, hp, fun h ↦ hne (h.symm.trans (hmix p hp))⟩
    rw [htop, support_top] at hzj
    exact hzj
  clear hmem
  revert z hz₀ hzj
  rw [hji]
  intro z hz₀ hzj
  have hz' : z ∈ I'.support := by
    dsimp only [I']
    rw [← hcomap]
    exact hzj
  obtain ⟨y', hy'⟩ : z ∈ Set.range I'.subschemeι := by rwa [range_subschemeι]
  refine ⟨y', I.subschemeι.isClosedEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, subschemeMap_subschemeι, Scheme.Hom.comp_apply, hy', hz₀]

private theorem isTransverse_sigmaSNCData {ι : Type u} [Fintype ι] (X : ι → Scheme.{u})
    (C : ∀ i, (X i).SNCData) (hC : ∀ i, (C i).IsTransverse) :
    (sigmaSNCData X C).IsTransverse := by
  classical
  refine (SNCData.isTransverse_iff _).mpr fun J hJ ↦ ?_
  obtain ⟨p₀, hp₀⟩ := hJ
  by_cases hmix : ∃ p ∈ J, p.1 ≠ p₀.1
  · have htop : (sigmaSNCData X C).stratum J = ⊤ :=
      ext_of_comap_openCover (sigmaOpenCover X) fun i ↦ by
        rw [comap_top]
        by_cases hi : p₀.1 = i
        · exact comap_stratum_sigmaSNCData_of_ne X C
            (let ⟨p, hp, hpi⟩ := hmix; ⟨p, hp, hi ▸ hpi⟩)
        · exact comap_stratum_sigmaSNCData_of_ne X C ⟨p₀, hp₀, hi⟩
    have : IsEmpty ((sigmaSNCData X C).stratum J).subscheme := htop ▸ inferInstance
    exact ⟨⟨fun y ↦ IsEmpty.elim this y⟩, fun y ↦ IsEmpty.elim this y⟩
  · push Not at hmix
    let J' := J.preimage (Function.Embedding.sigmaMk (β := fun j ↦ (C j).ι) p₀.1)
      (Function.Embedding.sigmaMk (β := fun j ↦ (C j).ι) p₀.1).injective.injOn
    have hJ' : J'.Nonempty := ⟨p₀.2, Finset.mem_preimage.mpr hp₀⟩
    have hcard : J'.card = J.card := by
      refine Finset.card_bij (fun q _ ↦ ⟨p₀.1, q⟩) (fun _ hq ↦ Finset.mem_preimage.mp hq)
        (fun _ _ _ _ h ↦
          (Function.Embedding.sigmaMk (β := fun j ↦ (C j).ι) p₀.1).injective h) fun p hp ↦ ?_
      rcases p with ⟨j, r⟩
      obtain rfl : j = p₀.1 := hmix ⟨j, r⟩ hp
      exact ⟨r, Finset.mem_preimage.mpr hp, rfl⟩
    let I := (sigmaSNCData X C).stratum J
    let I' := (C p₀.1).stratum J'
    have hcomap : I.comap (Sigma.ι X p₀.1) = I' :=
      comap_stratum_sigmaSNCData_of_all_eq X C p₀.1 hmix
    let g := subschemeMap I' I (Sigma.ι X p₀.1) (le_map_iff_comap_le.mpr hcomap.le)
    have : IsIso g := isIso_subschemeMap_sigma X C ⟨p₀, hp₀⟩ hmix J' hcomap
    obtain ⟨_, hdim⟩ := (SNCData.isTransverse_iff _).mp (hC p₀.1) J' hJ'
    refine ⟨TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion (inv g), fun y ↦ ?_⟩
    let y' := (inv g) y
    have hy : g y' = y := by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
    have hxy : I.subschemeι (g y') = Sigma.ι X p₀.1 (I'.subschemeι y') := by
      rw [← Scheme.Hom.comp_apply, subschemeMap_subschemeι]; rfl
    calc
      ringKrullDim ((∐ X).presheaf.stalk (I.subschemeι y))
        = ringKrullDim ((∐ X).presheaf.stalk (Sigma.ι X p₀.1 (I'.subschemeι y'))) := by
          rw [← hy, hxy]
      _ = ringKrullDim ((X p₀.1).presheaf.stalk (I'.subschemeι y')) :=
          ringKrullDim_eq_of_ringEquiv
            (asIso ((Sigma.ι X p₀.1).stalkMap (I'.subschemeι y'))).commRingCatIsoToRingEquiv
      _ = ringKrullDim (I'.subscheme.presheaf.stalk y') + J'.card := hdim y'
      _ = ringKrullDim (I.subscheme.presheaf.stalk y) + J.card := by
          rw [← hy, hcard, ringKrullDim_eq_of_ringEquiv
            (asIso (g.stalkMap y')).commRingCatIsoToRingEquiv]

/-- **Finite disjoint unions of strict normal crossings divisors are strict normal crossings.** -/
theorem isStrictNormalCrossings_sigma {ι : Type u} [Finite ι] (X : ι → Scheme.{u})
    {D : (∐ X).IdealSheafData}
    (hD : ∀ i, (D.comap (Sigma.ι X i)).IsStrictNormalCrossings) :
    D.IsStrictNormalCrossings := by
  cases nonempty_fintype ι
  simp only [isStrictNormalCrossings_iff] at hD
  choose C hCdiv hCreg hCtrans using hD
  refine isStrictNormalCrossings_iff.mpr ⟨sigmaSNCData X C, ?_, ?_,
    isTransverse_sigmaSNCData X C hCtrans⟩
  · exact ext_of_comap_openCover (sigmaOpenCover X) fun i ↦
      (hCdiv i).trans (comap_divisor_sigmaSNCData X C i).symm
  · intro x hx
    obtain ⟨(i : ι), (y : X i), rfl⟩ := (sigmaOpenCover X).exists_eq x
    have hy : y ∈ (D.comap (Sigma.ι X i)).support := by
      rw [support_comap]
      exact hx
    have : IsRegularLocalRing ((X i).presheaf.stalk y) := hCreg i y hy
    exact (TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_isOpenImmersion
      (Sigma.ι X i) y).mpr inferInstance

/-- **Finite disjoint unions characterize strict normal crossings divisors.** -/
theorem isStrictNormalCrossings_sigma_iff {ι : Type u} [Finite ι] (X : ι → Scheme.{u})
    {D : (∐ X).IdealSheafData} :
    D.IsStrictNormalCrossings ↔ ∀ i, (D.comap (Sigma.ι X i)).IsStrictNormalCrossings :=
  ⟨fun h i ↦ h.comap (Sigma.ι X i), isStrictNormalCrossings_sigma X⟩

end Coproduct

section Cover

/-- **Finite étale covers detect normal crossings divisors.** -/
theorem isNormalCrossings_of_finite_etale_cover {ι : Type u} [Finite ι] {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ X) [∀ i, Etale (f i)] (hcov : ⋃ i, Set.range (f i) = Set.univ)
    {D : X.IdealSheafData} (hD : ∀ i, (D.comap (f i)).IsNormalCrossings) :
    D.IsNormalCrossings := by
  simp only [isNormalCrossings_iff] at hD
  choose V g hgE hgS hgSNC using hD
  let q : (∐ V) ⟶ X := Sigma.desc fun i ↦ g i ≫ f i
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  have hqE : Etale q := IsZariskiLocalAtSource.sigmaDesc fun _ ↦ inferInstance
  have hqS : Surjective q := by
    refine Surjective.sigmaDesc_of_union_range_eq_univ ?_
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ i, Set.range (f i) := hcov.symm ▸ Set.mem_univ x
    obtain ⟨i, u, rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨v, rfl⟩ := (g i).surjective u
    exact ⟨i, v, rfl⟩
  refine ⟨∐ V, q, hqE, hqS, isStrictNormalCrossings_sigma V fun i ↦ ?_⟩
  rw [← comap_comp, Sigma.ι_comp_desc, comap_comp]
  exact hgSNC i

/-- **Finite étale covers characterize normal crossings divisors.** -/
theorem isNormalCrossings_iff_of_finite_etale_cover {ι : Type u} [Finite ι] {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ X) [∀ i, Etale (f i)] (hcov : ⋃ i, Set.range (f i) = Set.univ)
    {D : X.IdealSheafData} :
    D.IsNormalCrossings ↔ ∀ i, (D.comap (f i)).IsNormalCrossings :=
  ⟨fun h i ↦ h.comap (f i), isNormalCrossings_of_finite_etale_cover f hcov⟩

/-- **Étale locality on quasi-compact schemes.** On a quasi-compact scheme, an ideal sheaf that is
étale locally normal crossings around every point is a normal crossings divisor. -/
theorem isNormalCrossings_of_forall_exists_etale [CompactSpace X] {D : X.IdealSheafData}
    (hD : ∀ x : X, ∃ (U : Scheme.{u}) (f : U ⟶ X),
      Etale f ∧ x ∈ Set.range f ∧ (D.comap f).IsNormalCrossings) :
    D.IsNormalCrossings := by
  choose U f hfE hxf hfNC using hD
  have hopen : ∀ x : X, IsOpen (Set.range (f x)) := fun x ↦
    (f x).isOpenMap.isOpen_range
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ Set.range (f x)) hopen
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxf x⟩
  let ι := ULift.{u} {x : X // x ∈ s}
  refine isNormalCrossings_of_finite_etale_cover (ι := ι) (fun i ↦ f i.down.val) ?_
    fun i ↦ hfNC i.down.val
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨⟨⟨y, hy⟩⟩, hyx⟩

end Cover

section OrderBound

/-- **Multiplicity bound for strict normal crossings divisors.** At any point `x`, the stalk order
of a strict normal crossings divisor is at most the Krull dimension of `𝒪_{X,x}`. -/
theorem IsStrictNormalCrossings.stalkOrder_le_ringKrullDim {D : X.IdealSheafData}
    (hD : D.IsStrictNormalCrossings) (x : X) :
    (D.stalkOrder x : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := by
  by_cases hx : x ∈ D.support
  · obtain ⟨C, -, hreg, -⟩ := isStrictNormalCrossings_iff.mp hD
    have : IsRegularLocalRing (X.presheaf.stalk x) := hreg x hx
    obtain ⟨n, f, hli, hDx⟩ := hD.exists_stalkIdeal_eq_span_prod x
    have hfactor : ∀ i : Fin n, (Ideal.span {(f i : X.presheaf.stalk x)}).localOrder = 1 := by
      intro i
      have h1 : ((1 : ℕ) : ℕ∞) ≤ (Ideal.span {(f i : X.presheaf.stalk x)}).localOrder := by
        rw [Ideal.natCast_le_localOrder_iff, pow_one, Ideal.span_singleton_le_iff_mem]
        exact (f i).property
      have h2 : ¬ (((2 : ℕ) : ℕ∞) ≤ (Ideal.span {(f i : X.presheaf.stalk x)}).localOrder) := by
        rw [Ideal.natCast_le_localOrder_iff, Ideal.span_singleton_le_iff_mem,
          ← (maximalIdeal (X.presheaf.stalk x)).toCotangent_eq_zero]
        exact hli.ne_zero i
      have hlt : (Ideal.span {(f i : X.presheaf.stalk x)}).localOrder < (1 : ℕ∞) + 1 := by
        simpa [one_add_one_eq_two] using lt_of_not_ge h2
      exact le_antisymm (Order.le_of_lt_add_one hlt) (by simpa using h1)
    have hord : D.stalkOrder x = (n : ℕ∞) := by
      rw [stalkOrder_def, hDx, ← Ideal.prod_span_singleton, Ideal.localOrder_prod]
      simp [hfactor]
    have hfin : n ≤ (maximalIdeal (X.presheaf.stalk x)).spanFinrank := by
      rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
      simpa using hli.fintype_card_le_finrank
    rw [hord, ← IsRegularLocalRing.spanFinrank_maximalIdeal]
    exact_mod_cast hfin
  · rw [D.stalkOrder_eq_zero_iff x |>.mpr hx]
    exact ringKrullDim_nonneg_of_nontrivial

/-- **Multiplicity bound for normal crossings divisors.** At any point `x`, the stalk order of a
normal crossings divisor is at most the Krull dimension of `𝒪_{X,x}`. -/
theorem IsNormalCrossings.stalkOrder_le_ringKrullDim {D : X.IdealSheafData}
    (hD : D.IsNormalCrossings) (x : X) :
    (D.stalkOrder x : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := by
  by_cases hx : x ∈ D.support
  · have : IsRegularLocalRing (X.presheaf.stalk x) := hD.isRegularLocalRing_stalk hx
    obtain ⟨X', f, _, _, hSNC⟩ := hD
    obtain ⟨x', rfl⟩ := f.surjective x
    have hle : D.stalkOrder (f x') ≤ (D.comap f).stalkOrder x' := by
      rw [stalkOrder_def, Ideal.localOrder_def]
      refine iSup₂_le fun n hn ↦ ?_
      rw [natCast_le_stalkOrder_iff, stalkIdeal_comap, Ideal.map_le_iff_le_comap]
      have hloc := f.isLocalHom_stalkMap_toAlgebra x'
      have hpow : maximalIdeal (X.presheaf.stalk (f x')) ^ n ≤
          (maximalIdeal (X'.presheaf.stalk x') ^ n).comap (f.stalkMap x').hom := by
        rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
        exact pow_le_pow_left (Ideal.map_le_iff_le_comap.mpr
          (maximalIdeal_comap (f.stalkMap x').hom).ge) n
      exact hn.trans hpow
    have hbound := hSNC.stalkOrder_le_ringKrullDim x'
    rw [← f.ringKrullDim_stalk_eq_of_etale x'] at hbound
    exact (WithBot.coe_le_coe.mpr hle).trans hbound
  · rw [D.stalkOrder_eq_zero_iff x |>.mpr hx]
    exact ringKrullDim_nonneg_of_nontrivial

end OrderBound

end AlgebraicGeometry.Scheme.IdealSheafData
