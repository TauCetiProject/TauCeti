/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
public import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Basic

import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.FinitePresentation

/-!
# Pseudo-coherent complexes on a scheme

An object `K` of the derived category `D(𝒪_X)` of `𝒪_X`-modules on a scheme `X` is
*pseudo-coherent* when every point of `X` has an open neighbourhood `U` such that the restriction
`K|_U` is isomorphic in `D(𝒪_U)` to a bounded above complex
`⋯ → 𝒪_U^{a_{n-1}} → 𝒪_U^{a_n} → 0` of free `𝒪_U`-modules of finite rank. There is no lower
bound on the complex. This is a condition on the complex itself, not on its cohomology sheaves.
It is the finiteness condition on complexes for non-Noetherian schemes: for instance, derived
internal Homs `RHom(K, L)` out of a pseudo-coherent `K` into a bounded below complex `L` with
quasi-coherent cohomology again have quasi-coherent cohomology (Stacks, Lemma 36.10.8).

The local derived categories `D(𝒪_U)` are Mathlib's standard model
`HasDerivedCategory.standard`; the derived category `D(𝒪_X)` of `X` is any model.

## Main definitions

* `TauCeti.AlgebraicGeometry.PseudoCoherence.IsPseudoCoherentComplex K`: `K ∈ D(𝒪_X)` is
  locally represented by bounded above complexes of free modules of finite rank.

## Main results

* `IsPseudoCoherentComplex.of_iso`, `IsPseudoCoherentComplex.of_isZero`: invariance under
  isomorphism, and zero objects are pseudo-coherent.
* `IsPseudoCoherentComplex.restrict`: pseudo-coherence is preserved by derived restriction along
  open immersions, and `isPseudoCoherentComplex_iff_of_isOpenCover`: it is local on `X`. It may
  be tested on open immersions into `X` (`isPseudoCoherentComplex_iff_exists_isOpenImmersion`).
* `AlgebraicGeometry.Scheme.Hom.exists_iso_derivedRestrict_of_iso_derivedRestrict`: if the
  restriction of `K` along an open immersion is represented by a bounded above complex of free
  modules of finite rank, then so is its restriction along any open immersion factoring through it.
* `IsPseudoCoherentComplex.exists_isAffineOpen`: the open neighbourhoods on which `K` is
  represented by a bounded above complex of free modules of finite rank may be taken affine.
* `IsPseudoCoherentComplex.shift`: pseudo-coherence is preserved by shifts.
* `isPseudoCoherentComplex_singleFunctor_obj`: a pseudo-coherent module sheaf `F` placed in any
  degree `n` is a pseudo-coherent complex: its local finite free resolutions represent `F[-n]`.
  For instance `𝒪_X^m[-n]` is pseudo-coherent.
  The converse, `isPseudoCoherentComplex_singleFunctor_obj_iff`, is in
  `TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Single`.
* `TauCeti.AlgebraicGeometry.Coherent.DQCoh.of_isPseudoCoherentComplex`: a pseudo-coherent
  complex lies in `D_QCoh(𝒪_X)`, that is, all its cohomology sheaves are quasi-coherent.

## References

* [Stacks: Section 36.10](https://stacks.math.columbia.edu/tag/08E4), pseudo-coherent complexes
  on schemes.
-/

public section

open CategoryTheory Limits DerivedCategory ZeroObject

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules

universe w w' w'' u

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

namespace PseudoCoherence

/-- An object `K` of `D(𝒪_X)` is *pseudo-coherent* when every point of `X` has an open
neighbourhood `U` such that `K|_U` is isomorphic in `D(𝒪_U)` to a bounded above complex of free
`𝒪_U`-modules of finite rank (Stacks, Section 36.10, Tag 08E4). Here `D(𝒪_U)` is Mathlib's
standard model `HasDerivedCategory.standard` of the derived category. -/
def IsPseudoCoherentComplex (K : DerivedCategory X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ (P : CochainComplex U.toScheme.Modules ℤ),
    (∃ n : ℤ, P.IsStrictlyLE n) ∧
    (∀ i, ∃ ι : Type u, Finite ι ∧
      Nonempty (P.X i ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) ι)) ∧
    letI := HasDerivedCategory.standard U.toScheme.Modules
    Nonempty (U.ι.derivedRestrict.obj K ≅ Q.obj P)

variable {K L : DerivedCategory X.Modules}

/-- Unfolding of `IsPseudoCoherentComplex`: every point has an open neighbourhood `U` on which `K`
is represented by a bounded above complex of free modules of finite rank. -/
theorem isPseudoCoherentComplex_iff : IsPseudoCoherentComplex K ↔
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ (P : CochainComplex U.toScheme.Modules ℤ),
      (∃ n : ℤ, P.IsStrictlyLE n) ∧
      (∀ i, ∃ ι : Type u, Finite ι ∧
        Nonempty (P.X i ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) ι)) ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      Nonempty (U.ι.derivedRestrict.obj K ≅ Q.obj P) :=
  Iff.rfl

/-- If the derived restriction of `K` along an open immersion `g : V ⟶ X` is represented by a
bounded above complex of free modules of finite rank on `V`, then for every open immersion
`φ : W ⟶ V` the derived restriction of `K` along `k = φ ≫ g` is represented by a bounded above
complex of free modules of finite rank on `W`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_iso_derivedRestrict_of_iso_derivedRestrict
    {V W : Scheme.{u}}
    [HasDerivedCategory.{w'} V.Modules] [HasDerivedCategory.{w''} W.Modules] (g : V ⟶ X)
    [IsOpenImmersion g] (φ : W ⟶ V) [IsOpenImmersion φ] (k : W ⟶ X) [IsOpenImmersion k]
    (hk : φ ≫ g = k) {P : CochainComplex V.Modules ℤ} (hP : ∃ n : ℤ, P.IsStrictlyLE n)
    (hfree : ∀ i, ∃ ι : Type u, Finite ι ∧
      Nonempty (P.X i ≅ SheafOfModules.free (R := V.ringCatSheaf) ι))
    (e : g.derivedRestrict.obj K ≅ Q.obj P) :
    ∃ P' : CochainComplex W.Modules ℤ, (∃ n : ℤ, P'.IsStrictlyLE n) ∧
      (∀ i, ∃ ι : Type u, Finite ι ∧
        Nonempty (P'.X i ≅ SheafOfModules.free (R := W.ringCatSheaf) ι)) ∧
      Nonempty (k.derivedRestrict.obj K ≅ Q.obj P') := by
  obtain ⟨n, hn⟩ := hP
  let G := restrictFunctor φ
  refine ⟨(G.mapHomologicalComplex _).obj P,
    ⟨n, (CochainComplex.isStrictlyLE_iff _ n).2 fun i hi ↦
      G.map_isZero (P.isZero_of_isStrictlyLE n i hi)⟩, fun i ↦ ?_, ⟨?_⟩⟩
  · obtain ⟨ι, hι, ⟨e'⟩⟩ := hfree i
    exact ⟨ι, hι, ⟨G.mapIso e' ≪≫ restrictFreeIso _ ι⟩⟩
  · exact (Scheme.Hom.restrictIsoDerivedRestrict g φ k hk e.symm).symm

/-- The pseudo-coherence of `K` may be tested on open immersions into `X`: every point lies in the
image of an open immersion `g : V ⟶ X` along which the derived restriction of `K` is represented
by a bounded above complex of free modules of finite rank. -/
theorem isPseudoCoherentComplex_iff_exists_isOpenImmersion : IsPseudoCoherentComplex K ↔
    ∀ x : X, ∃ (V : Scheme.{u}) (g : V ⟶ X) (_ : IsOpenImmersion g), x ∈ g.opensRange ∧
      ∃ (P : CochainComplex V.Modules ℤ), (∃ n : ℤ, P.IsStrictlyLE n) ∧
        (∀ i, ∃ ι : Type u, Finite ι ∧
          Nonempty (P.X i ≅ SheafOfModules.free (R := V.ringCatSheaf) ι)) ∧
        letI := HasDerivedCategory.standard V.Modules
        Nonempty (g.derivedRestrict.obj K ≅ Q.obj P) := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨U, hx, P, hP, hfree, he⟩ := h x
    exact ⟨U, U.ι, inferInstance, by rwa [Scheme.Opens.opensRange_ι], P, hP, hfree, he⟩
  · obtain ⟨V, g, _, hx, P, hP, hfree, ⟨e⟩⟩ := h x
    let := HasDerivedCategory.standard V.Modules
    let := HasDerivedCategory.standard g.opensRange.toScheme.Modules
    -- Transport the complex along the isomorphism of `V` with the open image of `g`.
    obtain ⟨P', hP', hfree', he'⟩ := g.exists_iso_derivedRestrict_of_iso_derivedRestrict
      g.isoOpensRange.inv _ g.isoOpensRange_inv_comp hP hfree e
    exact ⟨g.opensRange, hx, P', hP', hfree', he'⟩

namespace IsPseudoCoherentComplex

/-- A bounded above complex of globally free modules of finite rank represents a
pseudo-coherent derived object. -/
theorem _root_.CochainComplex.isPseudoCoherentComplex_Q_obj_of_finite_free
    (P : CochainComplex X.Modules ℤ) (b : ℤ) [P.IsStrictlyLE b]
    (hfree : ∀ i, ∃ ι : Type u, Finite ι ∧
      Nonempty (P.X i ≅ SheafOfModules.free (R := X.ringCatSheaf) ι)) :
    IsPseudoCoherentComplex (Q.obj P) := by
  refine isPseudoCoherentComplex_iff_exists_isOpenImmersion.2 fun x ↦ ?_
  refine ⟨X, 𝟙 X, inferInstance, ⟨x, rfl⟩, P, ⟨b, inferInstance⟩, hfree, ⟨?_⟩⟩
  exact X.derivedRestrictIdObjQObjIsoStandard P

/-- Pseudo-coherence is invariant under isomorphism in `D(𝒪_X)`. -/
theorem of_iso (e : K ≅ L) (h : IsPseudoCoherentComplex K) : IsPseudoCoherentComplex L := by
  intro x
  obtain ⟨U, hx, P, hP, hfree, ⟨e'⟩⟩ := h x
  let := HasDerivedCategory.standard U.toScheme.Modules
  exact ⟨U, hx, P, hP, hfree, ⟨U.ι.derivedRestrict.mapIso e.symm ≪≫ e'⟩⟩

/-- A zero object of `D(𝒪_X)` is pseudo-coherent: it is represented by the zero complex. -/
theorem of_isZero (hK : IsZero K) : IsPseudoCoherentComplex K := by
  intro x
  let := HasDerivedCategory.standard (⊤ : X.Opens).toScheme.Modules
  have h0 (i : ℤ) : IsZero ((0 : CochainComplex (⊤ : X.Opens).toScheme.Modules ℤ).X i) :=
    (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _)
  exact ⟨⊤, trivial, 0, ⟨0, (CochainComplex.isStrictlyLE_iff _ 0).2 fun i _ ↦ h0 i⟩,
    fun i ↦ ⟨PEmpty, inferInstance, ⟨(h0 i).iso (TauCeti.SheafOfModules.isZero_free PEmpty)⟩⟩,
    ⟨(Functor.map_isZero _ hK).iso (Q.map_isZero (isZero_zero _))⟩⟩

/-- Pseudo-coherence is preserved by derived restriction along an open immersion. -/
theorem restrict [HasDerivedCategory.{w'} Y.Modules] (h : IsPseudoCoherentComplex K) (f : Y ⟶ X)
    [IsOpenImmersion f] : IsPseudoCoherentComplex (f.derivedRestrict.obj K) := by
  intro y
  obtain ⟨U, hy, P, hP, hfree, ⟨e⟩⟩ := h (f y)
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  -- Both restrictions of `K` to `f ⁻¹ᵁ U` factor through `U`, along `f ∣_ U`.
  obtain ⟨P', hP', hfree', ⟨e'⟩⟩ := U.ι.exists_iso_derivedRestrict_of_iso_derivedRestrict
    (f ∣_ U) _ (morphismRestrict_ι f U) hP hfree e
  exact ⟨f ⁻¹ᵁ U, hy, P', hP', hfree',
    ⟨(Scheme.Hom.derivedRestrictComp (f ⁻¹ᵁ U).ι f _ rfl).app K ≪≫ e'⟩⟩

/-- The open neighbourhoods in the definition of pseudo-coherence may be taken affine: every point
has an affine open neighbourhood `U` such that `K|_U` is isomorphic in `D(𝒪_U)` to a bounded above
complex of free `𝒪_U`-modules of finite rank. -/
theorem exists_isAffineOpen (h : IsPseudoCoherentComplex K) (x : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∃ (P : CochainComplex U.toScheme.Modules ℤ),
      (∃ n : ℤ, P.IsStrictlyLE n) ∧
      (∀ i, ∃ ι : Type u, Finite ι ∧
        Nonempty (P.X i ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) ι)) ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      Nonempty (U.ι.derivedRestrict.obj K ≅ Q.obj P) := by
  obtain ⟨U, hx, P, hP, hfree, ⟨e⟩⟩ := h x
  obtain ⟨V, hV, hxV, hVU⟩ : ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ V ≤ U :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens hx
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard V.toScheme.Modules
  -- Restrict the complex representing `K|_U` to the affine open `V ⊆ U`.
  obtain ⟨P', hP', hfree', he'⟩ := U.ι.exists_iso_derivedRestrict_of_iso_derivedRestrict
    (X.homOfLE hVU) V.ι (X.homOfLE_ι hVU) hP hfree e
  exact ⟨V, hV, hxV, P', hP', hfree', he'⟩

/-- Pseudo-coherence is preserved by shifts. -/
theorem shift (h : IsPseudoCoherentComplex K) (a : ℤ) : IsPseudoCoherentComplex (K⟦a⟧) := by
  intro x
  obtain ⟨U, hx, P, ⟨n, hn⟩, hfree, ⟨e⟩⟩ := h x
  let := HasDerivedCategory.standard U.toScheme.Modules
  refine ⟨U, hx, P⟦a⟧, ⟨n - a, P.isStrictlyLE_shift n a (n - a) (by lia)⟩, fun i ↦ ?_, ⟨?_⟩⟩
  · obtain ⟨ι, hι, ⟨e'⟩⟩ := hfree (i + a)
    exact ⟨ι, hι, ⟨P.shiftFunctorObjXIso a i (i + a) rfl ≪≫ e'⟩⟩
  · exact (U.ι.derivedRestrict.commShiftIso a).app K ≪≫ (shiftFunctor _ a).mapIso e ≪≫
      ((Q.commShiftIso a).app P).symm

end IsPseudoCoherentComplex

/-- Pseudo-coherence is local: for an open cover `U` of `X`, an object of `D(𝒪_X)` is
pseudo-coherent exactly when its derived restriction to every `U i` is. -/
theorem isPseudoCoherentComplex_iff_of_isOpenCover {ι : Type*} {U : ι → X.Opens}
    (hU : TopologicalSpace.IsOpenCover U) [∀ i, HasDerivedCategory.{w'} (U i).toScheme.Modules] :
    IsPseudoCoherentComplex K ↔
      ∀ i, IsPseudoCoherentComplex ((U i).ι.derivedRestrict.obj K) := by
  refine ⟨fun h i ↦ h.restrict _, fun h ↦ isPseudoCoherentComplex_iff_exists_isOpenImmersion.2
    fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hU.exists_mem x
  obtain ⟨V, hV, P, hP, hfree, ⟨e⟩⟩ := h i ⟨x, hi⟩
  let := HasDerivedCategory.standard V.toScheme.Modules
  exact ⟨V, V.ι ≫ (U i).ι, inferInstance, ⟨⟨⟨x, hi⟩, hV⟩, rfl⟩, P, hP, hfree,
    ⟨((Scheme.Hom.derivedRestrictComp V.ι (U i).ι _ rfl).app K).symm ≪≫ e⟩⟩

/-- A pseudo-coherent module sheaf placed in degree `0` is a pseudo-coherent complex: on an open
where `F` has a finite free resolution `P ⟶ F`, the resolution, reindexed in nonpositive degrees,
represents `F[0]`. The construction follows Mathlib's `ProjectiveResolution.cochainComplex` and
`ProjectiveResolution.π'`. -/
private theorem isPseudoCoherentComplex_singleFunctor_obj_zero {F : X.Modules}
    (hF : F.IsPseudoCoherent) : IsPseudoCoherentComplex ((singleFunctor X.Modules 0).obj F) := by
  intro x
  obtain ⟨U, hx, hU⟩ := isPseudoCoherent_iff.1 hF x
  obtain ⟨P, π, hP, hπ⟩ := hasFiniteFreeResolution_iff.1 hU
  let := HasDerivedCategory.standard U.toScheme.Modules
  let e := ComplexShape.embeddingDownNat
  let π' : P.extend e ⟶ (CochainComplex.singleFunctor _ 0).obj (F.restrict U.ι) :=
    HomologicalComplex.extendMap π e ≫
      (HomologicalComplex.extendSingleIso e _ 0 0 (by simp [e])).hom
  have : QuasiIso π' := by dsimp [π']; infer_instance
  refine ⟨U, hx, P.extend e, ⟨0, inferInstance⟩, fun i ↦ ?_, ⟨?_⟩⟩
  · by_cases hi : i ≤ 0
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hi
      obtain ⟨ι, hι, ⟨e'⟩⟩ := hP k
      exact ⟨ι, hι, ⟨P.extendXIso e (by simp [e]) ≪≫ e'⟩⟩
    · exact ⟨PEmpty, inferInstance, ⟨(CochainComplex.isZero_of_isStrictlyLE _ 0 i (by lia)).iso
        (TauCeti.SheafOfModules.isZero_free PEmpty)⟩⟩
  · exact ((restrictFunctor U.ι).mapDerivedCategorySingleFunctor 0).app F ≪≫
      (singleFunctorIsoCompQ _ 0).app _ ≪≫ (asIso (Q.map π')).symm

/-- A pseudo-coherent module sheaf placed in any degree `n` is a pseudo-coherent complex: locally,
its finite free resolutions, shifted to end in degree `n`, represent `F[-n]`. -/
theorem isPseudoCoherentComplex_singleFunctor_obj {F : X.Modules} (hF : F.IsPseudoCoherent)
    (n : ℤ) : IsPseudoCoherentComplex ((singleFunctor X.Modules n).obj F) :=
  ((isPseudoCoherentComplex_singleFunctor_obj_zero hF).shift (-n)).of_iso
    (((singleFunctors X.Modules).shiftIso (-n) n 0 (by simp)).app F)

end PseudoCoherence

namespace Coherent

open PseudoCoherence

/-- A pseudo-coherent object of `D(𝒪_X)` lies in `D_QCoh(𝒪_X)`: locally it is represented by a
complex of free modules of finite rank, whose cohomology sheaves are quasi-coherent. -/
theorem DQCoh.of_isPseudoCoherentComplex {K : DerivedCategory X.Modules}
    (h : IsPseudoCoherentComplex K) : DQCoh X K := by
  choose U hxU P _ hfree he using h
  let (x : X) : HasDerivedCategory (U x).toScheme.Modules := HasDerivedCategory.standard _
  refine (DQCoh.mem_iff_of_iSup_eq_top U
    (eq_top_iff.2 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxU x⟩) K).2 fun x ↦ ?_
  obtain ⟨e⟩ := he x
  have hP (i : ℤ) : ((P x).X i).IsQuasicoherent := by
    obtain ⟨ι, hι, ⟨e'⟩⟩ := hfree x i
    exact (isQuasicoherent _).prop_of_iso e'.symm (isPseudoCoherent_free ι).isQuasicoherent
  exact (DQCoh _).prop_of_iso e.symm (DQCoh.mem_iff.2
    ((homologyIn_iff _).1 (homologyIn_Q_obj (P := isQuasicoherent _) hP)))

end Coherent

end TauCeti.AlgebraicGeometry
