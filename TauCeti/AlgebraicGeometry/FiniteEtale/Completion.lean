/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Extension
public import TauCeti.AlgebraicGeometry.Scheme.Sections.BaseChange
public import TauCeti.RingTheory.Depth.Flat
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.RingTheory.Etale.FiniteDescent
import TauCeti.RingTheory.FormalGlueing.Algebras
import TauCeti.RingTheory.Localization.Module

/-!
# Extending finite étale covers after a flat local base change

Let `A → A'` be a flat local homomorphism of Noetherian local rings such that the closed point is
the only point of `Spec A'` over the closed point of `Spec A`, for instance the completion of `A`
at its maximal ideal. Then the punctured spectrum `U'` of `A'` is the preimage of the punctured
spectrum `U` of `A` (`TauCeti.IsLocalRing.preimage_puncturedSpectrum`). If `A` has depth at
least two, a finite étale cover `V` of `U` extends to a finite étale cover of `Spec A` if and only
if its base change to `U'` extends to a finite étale cover of `Spec A'`.

By the criterion `TauCeti.IsLocalRing.extends_iff_sections_finiteEtale` (Stacks 0BLK), applied to
`A` and to `A'` (whose depth is at least that of `A`, by the depth formula for flat local
homomorphisms), both conditions say that the ring of global sections is finite étale. Flat base
change for sections of the structure sheaf identifies the global sections of the base change of `V`
with `A' ⊗[A] Γ(V, 𝒪_V)`, and finite étale algebras are stable under base change and descend along
the faithfully flat map `A → A'`
(`CommRingCat.finite_and_etale_iff_of_isPushout_of_faithfullyFlat`).

For the `𝔪`-adic completion `Â` of `A` no depth hypothesis is needed (Stacks 0BLL). Suppose the
base change of `V` to `U'` is the restriction of a finite étale `Y'` over `Spec Â`, and let `C`
and `N` be the rings of functions of `V` and of `Y'`, and `P` that of the restriction `W'` of `Y'`
to `U'`. Flat base change gives `P = Â ⊗[A] C`. Restriction `N → P` becomes bijective after
inverting any `r` in the maximal ideal of `A`, as both sides are then the functions on the part of
`Y'` over the basic open `D(r) ⊆ U'`. Formal glueing along `A → Â` then applies to the algebra
`B ⊆ C × N` of pairs with the same image in `P`: its base change to `Â` is `N`
(`AlgHom.isBaseChange_snd_equalizer_of_adicCompletion`), so `B` is finite étale over `A` by
faithfully flat descent, and the projection `B → C` becomes bijective after inverting any element
of the maximal ideal (`AlgHom.bijective_localizedMap_fst_equalizer`). As the basic opens of these
elements cover `U`, `V` is the restriction of `Spec B`
(`TauCeti.AlgebraicGeometry.Spec.isPullback_toSpecΓ_of_bijective_awayMap`).

## Main results

* `TauCeti.IsLocalRing.isPushout_appTop_pullback_of_flat`: the global sections of the base change
  of a finite étale cover `V` of `U` to `U'` are `A' ⊗[A] Γ(V, 𝒪_V)`.
* `TauCeti.IsLocalRing.extends_iff_extends_pullback_of_flat`: for `A` of depth at least two, a
  finite étale cover of `U` extends to `Spec A` if and only if its base change to `U'` extends to
  `Spec A'`.
* `TauCeti.IsLocalRing.extends_of_bijective_awayMap`: a finite étale cover of `U` whose ring of
  functions agrees with a finite étale `A`-algebra `B` after inverting each element of the
  maximal ideal is the restriction of `Spec B`.
* `TauCeti.IsLocalRing.extends_iff_completion_extends`: a finite étale cover of `U` extends to
  `Spec A` if and only if its base change to the punctured spectrum of the completion `Â` extends
  to `Spec Â`. This is Stacks, Lemma 58.20.4 (0BLL).

## References

* [The Stacks Project, Lemma 58.20.4](https://stacks.math.columbia.edu/tag/0BLL).
* [The Stacks Project, Lemma 58.19.3](https://stacks.math.columbia.edu/tag/0BLH), the extension of
  finite covers from the completion, whose algebraic step is formal glueing of algebras.
* [The Stacks Project, Lemma 58.20.2](https://stacks.math.columbia.edu/tag/0BLK).
* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH), flat base change.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

universe u

namespace TauCeti.IsLocalRing

variable {A A' : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [CommRing A'] [IsLocalRing A'] [Algebra A A'] [Module.Flat A A']

/-- **Flat base change for the sections of a finite étale cover of the punctured spectrum.** Let
`A → A'` be a flat homomorphism of local rings, with `A` Noetherian, such that the closed point is
the only point of `Spec A'` over the closed point of `Spec A`. For a finite étale cover `V` of the
punctured spectrum of `A`, with base change `V'` to the punctured spectrum of `A'`, the square of
global sections exhibits `Γ(V', 𝒪)` as `A' ⊗[A] Γ(V, 𝒪)`. -/
theorem isPushout_appTop_pullback_of_flat
    (h : ((maximalIdeal A).map (algebraMap A A')).radical = maximalIdeal A')
    (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme) :
    IsPushout ((Scheme.ΓSpecIso (.of A)).inv ≫ (V.obj.hom ≫ (puncturedSpectrum A).ι).appTop)
      (CommRingCat.ofHom (algebraMap A A'))
      (pullback.fst V.obj.hom ((Spec.map (CommRingCat.ofHom (algebraMap A A'))).resLE
        (puncturedSpectrum A) (puncturedSpectrum A') (preimage_puncturedSpectrum h).ge)).appTop
      ((Scheme.ΓSpecIso (.of A')).inv ≫ (pullback.snd V.obj.hom
        ((Spec.map (CommRingCat.ofHom (algebraMap A A'))).resLE (puncturedSpectrum A)
          (puncturedSpectrum A') (preimage_puncturedSpectrum h).ge) ≫
        (puncturedSpectrum A').ι).appTop) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap A A'))
  let U := puncturedSpectrum A
  let U' := puncturedSpectrum A'
  let r := f.resLE U U' (preimage_puncturedSpectrum h).ge
  -- The base change of `V` to `U'` is its base change to `Spec A'`.
  have hU : IsPullback r U'.ι U.ι f := IsOpenImmersion.isPullback _ _ _ _
    (Scheme.Hom.resLE_comp_ι _ _).symm (by simpa using preimage_puncturedSpectrum h)
  let : V.obj.left.Over (Spec (.of A)) := ⟨V.obj.hom ≫ U.ι⟩
  let : (pullback V.obj.hom r).Over (Spec (.of A')) := ⟨pullback.snd V.obj.hom r ≫ U'.ι⟩
  have H : IsPullback (pullback.fst V.obj.hom r) (pullback V.obj.hom r ↘ Spec (.of A'))
      (V.obj.left ↘ Spec (.of A)) f :=
    (IsPullback.of_hasPullback V.obj.hom r).paste_vert hU
  -- `V` is quasi-compact, as it is finite over the quasi-compact `U`, and quasi-separated.
  have : CompactSpace V.obj.left := QuasiCompact.compactSpace_of_compactSpace V.obj.hom
  have : QuasiSeparatedSpace V.obj.left :=
    quasiSeparatedSpace_of_quasiSeparated (V.obj.hom ≫ U.ι)
  have hpush := TauCeti.AlgebraicGeometry.isPushout_baseRingToStructurePresheaf_app_of_flat H
    (W := ⊤) isCompact_univ isQuasiSeparated_univ (W' := ⊤) rfl
  -- `Scheme.Hom.app_eq_appLE` states this with the open `g ⁻¹ᵁ ⊤`, which is `⊤` up to defeq.
  have happ {X Y : Scheme.{u}} (g : X ⟶ Y) : g.appLE ⊤ ⊤ le_top = g.appTop :=
    (Scheme.Hom.app_eq_appLE g).symm
  rwa [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
    Scheme.baseRingToStructurePresheaf_app_eq_appLE, happ, happ, happ] at hpush

/-- Let `A → A'` be a flat homomorphism of Noetherian local rings such that the closed point is
the only point of `Spec A'` over the closed point of `Spec A`. If `A` has depth at least two, a
finite étale cover of the punctured spectrum of `A` extends across the closed point if and only if
its base change to the punctured spectrum of `A'` extends across the closed point. -/
theorem extends_iff_extends_pullback_of_flat [IsNoetherianRing A']
    (h : ((maximalIdeal A).map (algebraMap A A')).radical = maximalIdeal A')
    (hdepth : 2 ≤ depth (ModuleCat.of A A))
    (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme) :
    (∃ Y : FiniteEtaleScheme (Spec (.of A)), Nonempty ((restrictPunctured A).obj Y ≅ V)) ↔
      ∃ Y : FiniteEtaleScheme (Spec (.of A')),
        Nonempty ((restrictPunctured A').obj Y ≅ (pullbackPunctured h).obj V) := by
  have : IsLocalHom (algebraMap A A') :=
    ((local_hom_tfae (algebraMap A A')).out 1 3).mpr (h ▸ Ideal.le_radical)
  have : Module.FaithfullyFlat A A' := .of_flat_of_isLocalHom
  have hdepth' : 2 ≤ depth (ModuleCat.of A' A') := by
    rw [depth_eq_add_of_flat (R := A)]
    exact hdepth.trans le_self_add
  rw [extends_iff_sections_finiteEtale A hdepth, extends_iff_sections_finiteEtale A' hdepth']
  -- The criterion uses the algebra structures given by the ring maps of
  -- `isPushout_appTop_pullback_of_flat`, and `RingHom.Finite` and `RingHom.Etale` unfold to
  -- `Module.Finite` and `Algebra.Etale` for those structures.
  exact CommRingCat.finite_and_etale_iff_of_isPushout_of_faithfullyFlat
    (isPushout_appTop_pullback_of_flat h V)
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)

omit [CommRing A'] [IsLocalRing A'] [Algebra A A'] [Module.Flat A A'] in
/-- Let `V` be a finite étale cover of the punctured spectrum of a Noetherian local ring `A`, and
`B` a finite étale `A`-algebra with a map `h : B → Γ(V, 𝒪)` of `A`-algebras that becomes bijective
after inverting each element of the maximal ideal. Then `V` is the restriction of `Spec B`, and in
particular extends across the closed point. -/
theorem extends_of_bijective_awayMap (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme)
    {B : Type u} [CommRing B] [Algebra A B]
    (hB : (algebraMap A B).Finite ∧ (algebraMap A B).Etale) (h : B →+* Γ(V.obj.left, ⊤))
    (hh : h.comp (algebraMap A B) =
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (V.obj.hom ≫ (puncturedSpectrum A).ι).appTop).hom)
    (hs : ∀ r ∈ maximalIdeal A, Function.Bijective (Localization.awayMap h (algebraMap A B r))) :
    ∃ Y : FiniteEtaleScheme (Spec (.of A)), Nonempty ((restrictPunctured A).obj Y ≅ V) := by
  have hpb := AlgebraicGeometry.Spec.isPullback_toSpecΓ_of_bijective_awayMap V.obj.hom
    (g := CommRingCat.ofHom (algebraMap A B)) (h := CommRingCat.ofHom h)
    (CommRingCat.hom_ext hh) (s := (maximalIdeal A : Set A))
    (puncturedSpectrum_eq_iSup_basicOpen A (by
      rw [Ideal.span_eq]; exact (maximalIdeal.isMaximal A).isPrime.radical)) hs
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    (IsFinite.SpecMap_iff _).mpr hB.1
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hB.2
  refine ⟨FiniteEtaleScheme.ofHom (Spec.map (CommRingCat.ofHom (algebraMap A B))),
    ⟨ObjectProperty.isoMk _ ?_⟩⟩
  simp only [restrictPunctured, FiniteEtaleScheme.pullback_obj_obj, FiniteEtaleScheme.ofHom_obj]
  exact Over.isoMk hpb.flip.isoPullback.symm hpb.flip.isoPullback_inv_snd

/-- If a finite étale cover of the punctured spectrum of `A'` is identified with the base change of
a finite étale cover `V` of the punctured spectrum of `A`, its ring of functions is
`A' ⊗[A] Γ(V, 𝒪)`, through that identification. -/
private theorem isPushout_appTop_of_iso_pullbackPunctured
    (h : ((maximalIdeal A).map (algebraMap A A')).radical = maximalIdeal A')
    (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme)
    {Y' : FiniteEtaleScheme (Spec (.of A'))}
    (e : (restrictPunctured A').obj Y' ≅ (pullbackPunctured h).obj V) :
    IsPushout ((Scheme.ΓSpecIso (.of A)).inv ≫ (V.obj.hom ≫ (puncturedSpectrum A).ι).appTop)
      (CommRingCat.ofHom (algebraMap A A'))
      ((pullback.fst V.obj.hom ((Spec.map (CommRingCat.ofHom (algebraMap A A'))).resLE
        (puncturedSpectrum A) (puncturedSpectrum A') (preimage_puncturedSpectrum h).ge)).appTop ≫
          e.hom.hom.left.appTop)
      ((Scheme.ΓSpecIso (.of A')).inv ≫
        (pullback.snd Y'.obj.hom (puncturedSpectrum A').ι ≫ (puncturedSpectrum A').ι).appTop) := by
  let κ := (Spec.map (CommRingCat.ofHom (algebraMap A A'))).resLE (puncturedSpectrum A)
    (puncturedSpectrum A') (preimage_puncturedSpectrum h).ge
  have hε : e.hom.hom.left ≫ pullback.snd V.obj.hom κ =
      pullback.snd Y'.obj.hom (puncturedSpectrum A').ι :=
    Over.w e.hom.hom
  refine (isPushout_appTop_pullback_of_flat h V).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Scheme.Γ.mapIso ((Over.forget _).mapIso ((ObjectProperty.ι _).mapIso e)).op)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm ?_
  -- The objects of `e` are pullbacks only up to unfolding the base change functors, so the
  -- composites are compared in term mode rather than by rewriting.
  exact ((Category.assoc _ _ _).trans (congrArg ((Scheme.ΓSpecIso (.of A')).inv ≫ ·)
    ((Scheme.Hom.comp_appTop e.hom.hom.left _).symm.trans
      (congrArg Scheme.Hom.appTop ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (puncturedSpectrum A').ι) hε)))))).trans (Category.id_comp _).symm

omit [CommRing A'] [IsLocalRing A'] [Algebra A A'] [Module.Flat A A'] in
/-- **Extension across the closed point is detected on the completion.** For a Noetherian local
ring `A`, a finite étale cover of the punctured spectrum of `A` extends across the closed point if
and only if its base change to the punctured spectrum of the `𝔪`-adic completion `Â` extends
across the closed point of `Spec Â`. -/
@[stacks 0BLL]
theorem extends_iff_completion_extends (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme) :
    (∃ Y : FiniteEtaleScheme (Spec (.of A)), Nonempty ((restrictPunctured A).obj Y ≅ V)) ↔
      ∃ Y : FiniteEtaleScheme (Spec (.of (AdicCompletion (maximalIdeal A) A))),
        Nonempty ((restrictPunctured (AdicCompletion (maximalIdeal A) A)).obj Y ≅
          (pullbackPunctured (A' := AdicCompletion (maximalIdeal A) A) (by
            rw [← AdicCompletion.maximalIdeal_eq_map]
            exact (maximalIdeal.isMaximal _).isPrime.radical)).obj V) := by
  refine ⟨extends_pullbackPunctured_of_extends _, fun ⟨Y', ⟨e⟩⟩ ↦ ?_⟩
  set Â := AdicCompletion (maximalIdeal A) A
  let U' := puncturedSpectrum Â
  -- The rings of the glueing datum: the functions `C` on `V`, `N` on `Y'` and `P` on the
  -- restriction of `Y'` to `U'`, which is `Â ⊗[A] C`.
  let C := Γ(V.obj.left, ⊤)
  let N := Γ(Y'.obj.left, ⊤)
  let P := Γ(pullback Y'.obj.hom U'.ι, ⊤)
  have hsq := isPushout_appTop_of_iso_pullbackPunctured _ V e
  let := ((Scheme.ΓSpecIso (.of A)).inv ≫
    (V.obj.hom ≫ (puncturedSpectrum A).ι).appTop).hom.toAlgebra
  let φP : CommRingCat.of Â ⟶ P :=
    (Scheme.ΓSpecIso (.of Â)).inv ≫ (pullback.snd Y'.obj.hom U'.ι ≫ U'.ι).appTop
  let := φP.hom.toAlgebra
  let fCP : C ⟶ P := (pullback.fst V.obj.hom _).appTop ≫ e.hom.hom.left.appTop
  let := fCP.hom.toAlgebra
  let := (φP.hom.comp (algebraMap A Â)).toAlgebra
  have : IsScalarTower A Â P := .of_algebraMap_eq' rfl
  have : IsScalarTower A C P := .of_algebraMap_eq' congr(($(hsq.w)).hom).symm
  have hf : IsBaseChange Â (IsScalarTower.toAlgHom A C P).toLinearMap :=
    (CommRingCat.isPushout_iff_isPushout (R := A) (R' := Â) (S := C) (S' := P)).mp hsq.flip |>.out
  let φN : CommRingCat.of Â ⟶ N := (Scheme.ΓSpecIso (.of Â)).inv ≫ Y'.obj.hom.appTop
  let := φN.hom.toAlgebra
  let := (φN.hom.comp (algebraMap A Â)).toAlgebra
  have : IsScalarTower A Â N := .of_algebraMap_eq' rfl
  -- Restriction of functions from `Y'` to its part over `U'` is a map of `Â`-algebras, which
  -- becomes bijective after inverting any element of the maximal ideal of `A`.
  let g : N →ₐ[Â] P := { (pullback.fst Y'.obj.hom U'.ι).appTop.hom with
    commutes' x := congr(($(show φN ≫ (pullback.fst Y'.obj.hom U'.ι).appTop = φP by
      rw [Category.assoc, ← Scheme.Hom.comp_appTop, pullback.condition])).hom x) }
  have : IsAffine Y'.obj.left := isAffine_of_isAffineHom Y'.obj.hom
  have hloc (r : A) (hr : r ∈ maximalIdeal A) : Function.Bijective
      (LocalizedModule.map (.powers (algebraMap A Â r)) g.toLinearMap) :=
    (AlgHom.bijective_localizedModule_map_iff_bijective_awayMap g _).mpr
      (AlgebraicGeometry.Spec.bijective_awayMap_appTop_pullback_fst_ι (U := U') Y'.obj.hom
        fun p hp ↦ (mem_puncturedSpectrum_iff Â p).mpr fun he ↦ hp (he ▸ map_nonunit _ r hr))
  -- The glued algebra `B ⊆ C × N` of pairs with the same image in `P` has base change `N` to `Â`,
  -- so it is finite étale over `A` by faithfully flat descent.
  let f := IsScalarTower.toAlgHom A C P
  let B := (f.comp (AlgHom.fst A C N)).equalizer ((g.restrictScalars A).comp (AlgHom.snd A C N))
  let := ((AlgHom.snd A C N).comp B.val).toRingHom.toAlgebra
  have : IsScalarTower A B N :=
    .of_algebraMap_eq fun x ↦ (((AlgHom.snd A C N).comp B.val).commutes x).symm
  have : Algebra.IsPushout A Â B N :=
    ⟨AlgHom.isBaseChange_snd_equalizer_of_adicCompletion f g hf hloc⟩
  refine extends_of_bijective_awayMap V
    ((CommRingCat.finite_and_etale_iff_of_isPushout_of_faithfullyFlat
      (CommRingCat.isPushout_of_isPushout A Â B N).flip
      (RingHom.faithfullyFlat_algebraMap_iff.mpr .of_flat_of_isLocalHom)).mpr
        ⟨(RingHom.finite_respectsIso.cancel_left_isIso _ _).mpr Y'.obj.hom.finite_appTop,
          (RingHom.Etale.respectsIso.cancel_left_isIso _ _).mpr
            (HasRingHomProperty.appTop @Etale Y'.obj.hom inferInstance)⟩)
    -- The `A`-algebra structure of `C` is by definition the map `A → C` that `hh` asks for.
    ((AlgHom.fst A C N).comp B.val).toRingHom ((AlgHom.fst A C N).comp B.val).comp_algebraMap
    -- The projection `B → C` becomes bijective after inverting any element of the maximal ideal.
    fun r hr ↦ (AlgHom.bijective_localizedModule_map_iff_bijective_awayMap _ r).mp
      (AlgHom.bijective_localizedMap_fst_equalizer f g (.powers r)
        (Algebra.algebraMapSubmonoid_powers (S := Â) r ▸ hloc r hr))

end TauCeti.IsLocalRing
