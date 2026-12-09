/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Henselian
public import TauCeti.AlgebraicGeometry.FiniteEtale.PuncturedSpectrum
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Regular.Flat
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.FiniteEtale.Completion
import TauCeti.AlgebraicGeometry.FiniteEtale.Sections
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf.Basic
import TauCeti.AlgebraicGeometry.PuncturedSpectrum.Sections
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.Etale.HartogsLifting
import TauCeti.RingTheory.LocalRing.Quotient
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RingHom.Quotient
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Extending finite étale covers from a henselian section

Let `A → A'` be a homomorphism of local rings such that the closed point is the only point of
`Spec A'` over the closed point of `Spec A`, so that the punctured spectrum `U'` of `A'` maps to
the punctured spectrum `U` of `A`. Restricting a finite étale scheme over `Spec A` to `U` and then
pulling back to `U'` agrees with pulling back to `Spec A'` and then restricting to `U'`
(`TauCeti.IsLocalRing.restrictPuncturedCompPullbackIso`).

Suppose every finite étale scheme over `Spec A'` comes from `Spec A`, and pullback of finite étale
covers from `U` to `U'` is fully faithful. Then a finite étale cover `V` of `U` extends across the
closed point of `Spec A` as soon as its pullback to `U'` extends across the closed point of
`Spec A'`. Indeed, if `Y'` over `Spec A'` extends the pullback of `V`, choose `Y` over `Spec A`
whose pullback is `Y'`; the restriction of `Y` to `U` and `V` have isomorphic pullbacks to `U'`,
so they are isomorphic.

The main case is the quotient `A' = A ⧸ I` by an ideal for which `(A, I)` is a henselian pair,
where every finite étale scheme over `Spec (A ⧸ I)` lifts
(`TauCeti.FiniteEtaleScheme.essSurj_pullback_quotient`). For `I = (f)` this is the reduction, in
the proof of the local Lefschetz extension theorem (Stacks, Lemma 58.20.7 (0BLM)), of the
extension of a cover `V` whose restriction to the hypersurface section extends, to the full
faithfulness of restriction to the punctured spectrum of `A ⧸ (f)` (Stacks, Lemma 58.19.7 (0BLJ),
for depth at least three). The same argument shows that purity (`TauCeti.IsLocalRing.PurityHolds`)
passes from `A ⧸ I` to `A` under the full faithfulness hypothesis; for a henselian pair `(A, (f))`
this is the shape of the inductive step in the proof of purity for regular local rings (Stacks,
Lemma 58.21.3 (0BMA)).

The general statements, for any such `A → A'`, are
`TauCeti.IsLocalRing.extends_iff_extends_pullback` and
`TauCeti.IsLocalRing.purityHolds_of_purityHolds_of_fullyFaithful`, and the restriction to the
punctured spectrum of `A ⧸ I` is `TauCeti.IsLocalRing.restrictPuncturedQuotient`; this file
specialises them to henselian pairs.

When `A` is Noetherian of depth at least three and complete along an `A`-regular element `f` of
its maximal ideal, the extension holds with no full faithfulness hypothesis. Lift the extension
over `Spec (A ⧸ (f))` along the henselian pair `(A, (f))` to the spectrum of a finite étale
`A`-algebra `R`. The isomorphism over the punctured spectrum of `A ⧸ (f)` between the
restrictions of `Spec R` and `V` amounts to an `A`-algebra map from the ring `C` of sections of
`V` to `R ⧸ f R`: `V` is the restriction of `Spec C`
(`TauCeti.IsLocalRing.isPullback_puncturedSpectrum_toSpecΓ`), and
`R ⧸ f R` is recovered from its sections over that punctured spectrum, `A ⧸ (f)` having depth at
least two. Choosing `a, b` with `f, a, b` weakly regular, `C_a` and `C_b` are formally étale over
`A`, so this map lifts uniquely to `C → R` by
`Ideal.existsUnique_lift_of_isAdicComplete`. The lift is a morphism over the punctured spectrum
of `A` restricting to the given isomorphism, hence an isomorphism, as restriction reflects
isomorphisms in depth at least two. Purity therefore passes from `A ⧸ (f)` to `A`.

Completeness along `f` can then be dropped. For `A` Noetherian of depth at least three, a finite
étale cover of the punctured spectrum extends exactly when its base change to the punctured
spectrum of the `𝔪`-adic completion `Â` extends
(`TauCeti.IsLocalRing.extends_iff_completion_extends_of_two_le_depth`). The completion is flat
over `A`, so it again has depth at least three and `f` stays regular on it, and it is complete
along `f`. Pulling the extension over `Spec (A ⧸ (f))` back to `Spec (Â ⧸ (f))`, through the
square of local rings `A → A ⧸ (f) → Â ⧸ (f)` and `A → Â → Â ⧸ (f)`
(`TauCeti.IsLocalRing.pullbackPuncturedComp`), the complete case applies to `Â`.

## Main results

* `TauCeti.IsLocalRing.extends_iff_extends_quotient`: for a henselian pair `(A, I)` such that
  restriction from `U` to the punctured spectrum of `A ⧸ I` is fully faithful, a finite étale
  cover of `U` extends to `Spec A` if and only if its restriction to the punctured spectrum of
  `A ⧸ I` extends to `Spec (A ⧸ I)`.
* `TauCeti.IsLocalRing.purityHolds_of_purityHolds_quotient`: for a henselian pair `(A, I)` such
  that restriction from `U` to the punctured spectrum of `A ⧸ I` is fully faithful, purity for
  `A ⧸ I` implies purity for `A`.
* `TauCeti.IsLocalRing.extends_of_extends_quotient_of_isAdicComplete`: for `A` of depth at least
  three, complete along an `A`-regular element `f` of its maximal ideal, a finite étale cover of
  `U` extends to `Spec A` once its restriction to the punctured spectrum of `A ⧸ (f)` extends.
* `TauCeti.IsLocalRing.extends_of_extends_quotient_span_singleton`: the local Lefschetz extension
  theorem, for `A` Noetherian local of depth at least three and `f` an `A`-regular element of its
  maximal ideal, with no completeness hypothesis.
* `TauCeti.IsLocalRing.purityHolds_of_purityHolds_quotient_span_singleton`: for such `A` and `f`,
  purity for `A ⧸ (f)` implies purity for `A`.

## References

* [The Stacks Project, Lemma 58.20.7](https://stacks.math.columbia.edu/tag/0BLM), the local
  Lefschetz extension theorem.
* [The Stacks Project, Lemma 58.20.4](https://stacks.math.columbia.edu/tag/0BLL), extension of
  covers is detected on the completion.
* [The Stacks Project, Lemma 58.19.7](https://stacks.math.columbia.edu/tag/0BLJ), full
  faithfulness of restriction to the punctured spectrum of a hypersurface section.
* The complete case follows the route of T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  `9a20b3f351446d64e6015d704198bc71c7002008` (Apache-2.0),
  `lean/Pcf/Stacks/Purity/HypersurfaceLiftingComplete.lean`: lifting maps from the sections of the
  cover through the formal étale lifting of `TauCeti.RingTheory.Etale.HartogsLifting`, in place of
  Stacks' full faithfulness of restriction to the hypersurface section.
* [The Stacks Project, Lemma 15.13.2](https://stacks.math.columbia.edu/tag/09ZL), finite étale
  algebras over a henselian pair.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Opposite RingTheory.Sequence

open scoped Pointwise

universe u

namespace TauCeti.IsLocalRing

section Quotient

variable {A : Type u} [CommRing A] [IsLocalRing A] (I : Ideal A) [IsLocalRing (A ⧸ I)]
  [HenselianRing A I]

/-- `TauCeti.FiniteEtaleScheme.essSurj_pullback_quotient`, stated for `algebraMap A (A ⧸ I)`,
which is `Ideal.Quotient.mk I`. -/
local instance : (FiniteEtaleScheme.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))))).EssSurj := by
  rw [Ideal.Quotient.algebraMap_eq]
  infer_instance

variable [(restrictPuncturedQuotient I).Full] [(restrictPuncturedQuotient I).Faithful]

/-- **Extension from a henselian section.** Let `(A, I)` be a henselian pair with `A` local, and
suppose restriction of finite étale covers from the punctured spectrum of `A` to that of `A ⧸ I`
is fully faithful. Then a finite étale cover of the punctured spectrum of `A` extends across the
closed point if and only if its restriction to the punctured spectrum of `A ⧸ I` extends across
the closed point of `Spec (A ⧸ I)`. For `I = (f)`, full faithfulness is Stacks, Lemma 58.19.7
(0BLJ), and the statement is then Stacks, Lemma 58.20.7 (0BLM) for henselian pairs. -/
theorem extends_iff_extends_quotient (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme) :
    (∃ Y : FiniteEtaleScheme (Spec (.of A)), Nonempty ((restrictPunctured A).obj Y ≅ V)) ↔
      ∃ Y₀ : FiniteEtaleScheme (Spec (.of (A ⧸ I))),
        Nonempty ((restrictPunctured (A ⧸ I)).obj Y₀ ≅
          (restrictPuncturedQuotient I).obj V) :=
  extends_iff_extends_pullback _ V

/-- **Purity from a henselian section.** Let `(A, I)` be a henselian pair with `A` local, and
suppose restriction of finite étale covers from the punctured spectrum of `A` to that of `A ⧸ I`
is fully faithful. If purity holds for `A ⧸ I`, then purity holds for `A`. -/
theorem purityHolds_of_purityHolds_quotient (hI : PurityHolds (A ⧸ I)) : PurityHolds A :=
  purityHolds_of_purityHolds_of_fullyFaithful _ hI

end Quotient

section Complete

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

section Lifting

variable (I : Ideal A) [IsLocalRing (A ⧸ I)]

/-- The inclusion of the punctured spectrum of `A ⧸ I` into that of `A`. -/
private noncomputable abbrev ι₀ :
    (puncturedSpectrum (A ⧸ I)).toScheme ⟶ (puncturedSpectrum A).toScheme :=
  (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))).resLE
    (puncturedSpectrum A) (puncturedSpectrum (A ⧸ I))
    (preimage_puncturedSpectrum (radical_map_maximalIdeal_quotient I)).ge

/-- Let `R` be a flat `A`-algebra. The restriction of `Spec R` to the punctured spectrum of
`A ⧸ I` maps to `Spec (R ⧸ I R)` by a morphism inducing an isomorphism on global functions, when
`A ⧸ I` has depth at least two. -/
private lemma exists_isIso_appTop_quotient
    (hdepth : 2 ≤ depth (ModuleCat.of (A ⧸ I) (A ⧸ I)))
    (R : Type u) [CommRing R] [Algebra A R] [Module.Flat A R] :
    ∃ j : pullback (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A R)))
        (puncturedSpectrum A).ι) (ι₀ I) ⟶
        Spec (.of (R ⧸ I.map (algebraMap A R))),
      IsIso j.appTop ∧
        j ≫ Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I.map (algebraMap A R)))) =
        pullback.fst _ _ ≫ pullback.fst _ _ := by
  set U := puncturedSpectrum A
  set U₀ := puncturedSpectrum (A ⧸ I)
  set R₀ := R ⧸ I.map (algebraMap A R)
  have : Algebra.IsPushout A R (A ⧸ I) R₀ := TauCeti.quotient_map_isPushout R I
  have : Module.Flat (A ⧸ I) R₀ := by
    have := (RingHom.Flat.isStableUnderBaseChange).quotientMap (algebraMap A R) I
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
    exact RingHom.flat_algebraMap_iff.mp this
  -- `Spec R₀` is the pullback of `Spec R` to `Spec (A ⧸ I)`.
  have hQ : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R R₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) R₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap A R)))
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))) :=
    isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isPushout A R (A ⧸ I) R₀)
  -- The two pullback squares defining the source paste to a pullback of `Spec R`.
  have hout := (IsPullback.of_hasPullback (pullback.snd _ U.ι) (ι₀ I)).paste_horiz
    (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap A R))) U.ι)
  rw [Scheme.Hom.resLE_comp_ι] at hout
  obtain ⟨j, hj₁, hj₂⟩ :=
    hQ.exists_lift _ (pullback.snd _ _ ≫ U₀.ι) (by rw [hout.w, Category.assoc])
  have hsq : IsPullback j (pullback.snd _ _) (Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) R₀)))
      U₀.ι := IsPullback.of_right (by rwa [hj₁]) hj₂ hQ
  -- Base change along the flat `Spec R₀ ⟶ Spec (A ⧸ I)` preserves the isomorphism on global
  -- functions of the inclusion of `U₀`.
  have : CompactSpace U₀.toScheme := isCompact_iff_compactSpace.mp
    (isCompact_puncturedSpectrum_of_fg_maximalIdeal _ (IsNoetherian.noetherian _))
  have : IsIso U₀.ι.appTop := isIso_appTop_ι_puncturedSpectrum _ hdepth
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) R₀))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  exact ⟨j, TauCeti.AlgebraicGeometry.isIso_appTop_of_isPullback_of_flat hsq.flip, hj₁⟩

/-- For an `A`-algebra `R` and a scheme `V` over the punctured spectrum of `A`: every `A`-algebra
map from the sections of `V` to `R ⧸ I R` lifts to an `A`-algebra map to `R`. -/
private def LiftsSections (R : Type u) [CommRing R] [Algebra A R] {V : Scheme.{u}}
    (v : V ⟶ (puncturedSpectrum A).toScheme) : Prop :=
  ∀ ψ : Γ(V, ⊤) ⟶ CommRingCat.of (R ⧸ I.map (algebraMap A R)),
    (Scheme.ΓSpecIso (.of A)).inv ≫ (v ≫ (puncturedSpectrum A).ι).appTop ≫ ψ =
      CommRingCat.ofHom (algebraMap A _) →
    ∃ φ : Γ(V, ⊤) ⟶ CommRingCat.of R,
      φ ≫ CommRingCat.ofHom (algebraMap R _) = ψ ∧
      (Scheme.ΓSpecIso (.of A)).inv ≫ (v ≫ (puncturedSpectrum A).ι).appTop ≫ φ =
        CommRingCat.ofHom (algebraMap A R)

/-- Let `R` be a flat `A`-algebra and `V` affine over the punctured spectrum of `A`. Suppose that
every `A`-algebra map from the sections of `V` to `R ⧸ I R` lifts to `R`. Then every morphism over
the punctured spectrum of `A ⧸ I` from the restriction of `Spec R` to that of `V` is the
restriction of a morphism over the punctured spectrum of `A`. -/
private lemma exists_lift_of_lift (hdepth : 2 ≤ depth (ModuleCat.of A A))
    (hdepth₀ : 2 ≤ depth (ModuleCat.of (A ⧸ I) (A ⧸ I)))
    (R : Type u) [CommRing R] [Algebra A R] [Module.Flat A R]
    {V : Scheme.{u}} (v : V ⟶ (puncturedSpectrum A).toScheme) [IsAffineHom v]
    (hlift : LiftsSections I R v)
    (g₀ : pullback (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A R)))
        (puncturedSpectrum A).ι) (ι₀ I) ⟶ pullback v (ι₀ I))
    (hg₀ : g₀ ≫ pullback.snd v (ι₀ I) = pullback.snd _ _) :
    ∃ g : pullback (Spec.map (CommRingCat.ofHom (algebraMap A R))) (puncturedSpectrum A).ι ⟶ V,
      g ≫ v = pullback.snd _ _ ∧ pullback.fst _ (ι₀ I) ≫ g = g₀ ≫ pullback.fst v (ι₀ I) := by
  have hV := isPullback_puncturedSpectrum_toSpecΓ A hdepth v
  obtain ⟨j, hj, hjR⟩ := exists_isIso_appTop_quotient I hdepth₀ R
  -- The given morphism, followed by the projection to `V`, is a morphism over `U`.
  have h₀V : (g₀ ≫ pullback.fst v (ι₀ I)) ≫ v = pullback.snd _ _ ≫ ι₀ I := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hg₀]
  -- Its composite with `V ⟶ Spec Γ(V)` extends along `j` to `Spec (R ⧸ I R)`.
  obtain ⟨ψ, hψ⟩ : ∃ ψ, j ≫ Spec.map ψ = (g₀ ≫ pullback.fst v (ι₀ I)) ≫ V.toSpecΓ :=
    ⟨Spec.preimage ((j.precompEquivOfIsIsoAppTop _).symm _), by
      rw [Spec.map_preimage, Scheme.Hom.comp_precompEquivOfIsIsoAppTop_symm_apply]⟩
  -- `ψ` is a map of `A`-algebras, as both composites with `j` lie over `Spec A`.
  have hψA : ((Scheme.ΓSpecIso (.of A)).inv ≫ (v ≫ (puncturedSpectrum A).ι).appTop) ≫ ψ =
      CommRingCat.ofHom (algebraMap A (R ⧸ I.map (algebraMap A R))) := by
    refine Spec.map_injective (j.eq_of_comp_eq_of_mono_appTop ?_)
    have hw := hV.w
    rw [IsScalarTower.algebraMap_eq A R (R ⧸ I.map (algebraMap A R)), CommRingCat.ofHom_comp]
    simp only [Spec.map_comp, Category.assoc] at hw ⊢
    rw [reassoc_of% hψ]
    rw [← hw, reassoc_of% h₀V, reassoc_of% hjR, pullback.condition, pullback.condition_assoc]
  obtain ⟨φ, hφ, hφA⟩ := hlift ψ (by rwa [Category.assoc] at hψA)
  have hw : pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A R))) (puncturedSpectrum A).ι ≫
        (puncturedSpectrum A).ι = (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A R)))
          (puncturedSpectrum A).ι ≫ Spec.map φ) ≫ Spec.map ((Scheme.ΓSpecIso (.of A)).inv ≫
        (v ≫ (puncturedSpectrum A).ι).appTop) := by
    rw [Category.assoc, ← Spec.map_comp, Category.assoc, hφA]
    exact pullback.condition.symm
  refine ⟨hV.lift _ _ hw, hV.lift_fst _ _ hw, hV.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hV.lift_fst, pullback.condition, ← h₀V, Category.assoc]
  · rw [Category.assoc, hV.lift_snd, ← Category.assoc, ← hjR, Category.assoc, ← Spec.map_comp,
      hφ, hψ, Category.assoc]

/-- `exists_lift_of_lift` for finite étale schemes: under the same lifting hypothesis, a morphism
from the restriction of `Spec R` to that of `V`, over the punctured spectrum of `A ⧸ I`, is the
restriction of a morphism over the punctured spectrum of `A`. -/
private lemma exists_map_eq_of_lift (hdepth : 2 ≤ depth (ModuleCat.of A A))
    (hdepth₀ : 2 ≤ depth (ModuleCat.of (A ⧸ I) (A ⧸ I)))
    (R : Type u) [CommRing R] [Algebra A R] [Module.Finite A R] [Algebra.Etale A R]
    (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme)
    (hlift : LiftsSections I R V.obj.hom)
    (g₀ : (restrictPuncturedQuotient I).obj ((restrictPunctured A).obj
      (FiniteEtaleScheme.ofHom (Spec.map (CommRingCat.ofHom (algebraMap A R))))) ⟶
      (restrictPuncturedQuotient I).obj V) :
    ∃ g, (restrictPuncturedQuotient I).map g = g₀ := by
  obtain ⟨g, hgV, hg⟩ := exists_lift_of_lift I hdepth hdepth₀ R V.obj.hom hlift g₀.hom.left
    (Over.w g₀.hom)
  refine ⟨ObjectProperty.homMk (Over.homMk g hgV), ObjectProperty.hom_ext _ ?_⟩
  ext1
  refine pullback.hom_ext ?_ ?_
  · exact (pullback.lift_fst _ _ _).trans hg
  · exact (pullback.lift_snd _ _ _).trans (Over.w g₀.hom).symm

/-- The lifting hypothesis of `exists_map_eq_of_lift` for `I = (f)`, when `A` is `f`-adically
complete and `f, a, b` is a weakly regular sequence in the maximal ideal: maps from the sections
of a finite étale cover of the punctured spectrum to `R ⧸ f R` lift to `R`, for `R` finite flat. -/
private lemma exists_lift_sections_of_isAdicComplete (hdepth : 2 ≤ depth (ModuleCat.of A A))
    {f a b : A} (hf : f ∈ maximalIdeal A) (ha : a ∈ maximalIdeal A) (hb : b ∈ maximalIdeal A)
    (hfab : IsWeaklyRegular A [f, a, b]) [IsAdicComplete (Ideal.span {f}) A]
    (R : Type u) [CommRing R] [Algebra A R] [Module.Finite A R] [Module.Flat A R]
    (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme) :
    LiftsSections (Ideal.span {f}) R V.obj.hom := by
  intro ψ hψ
  let := (((Scheme.ΓSpecIso (.of A)).inv ≫
    (V.obj.hom ≫ (puncturedSpectrum A).ι).appTop).hom).toAlgebra
  have := formallyEtale_away_sections_puncturedSpectrum hdepth V ha
  have := formallyEtale_away_sections_puncturedSpectrum hdepth V hb
  let J := (Ideal.span {f}).map (algebraMap A R)
  have : IsAdicComplete J R :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr (IsAdicComplete.of_finite _ R)
  -- `f, a, b` stays weakly regular on the flat `A`-module `R`, so `a, b` is weakly regular on
  -- every `R ⧸ J ^ (n + 1)`.
  have hR : IsWeaklyRegular R [f, a, b] :=
    (isWeaklyRegular_map_algebraMap_iff R R _).mp hfab.of_flat
  have : IsNoetherian A R := isNoetherian_of_isNoetherianRing_of_finite A R
  have hreg (n : ℕ) : IsWeaklyRegular (R ⧸ J ^ (n + 1)) [a, b] := by
    have hJ : (f ^ (n + 1) • ⊤ : Submodule A R) = (J ^ (n + 1)).restrictScalars A := by
      ext x
      simp [J, Submodule.mem_smul_pointwise_iff_exists, Ideal.map_span, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton', Algebra.smul_def, mul_comm]
    exact (Submodule.quotEquivOfEq _ _ hJ ≪≫ₗ Submodule.Quotient.restrictScalarsEquiv A _
      ).isWeaklyRegular_congr [a, b] |>.mp
      (hR.isWeaklyRegular_quotSMulTop_pow hf ha hb n)
  obtain ⟨φ, hφ, -⟩ := Ideal.existsUnique_lift_of_isAdicComplete J hreg
    { ψ.hom with
      commutes' r := by simpa [RingHom.algebraMap_toAlgebra] using congr($(hψ).hom r) }
  refine ⟨CommRingCat.ofHom φ.toRingHom, ?_, ?_⟩
  · ext x
    simpa using congr($hφ x)
  · ext r
    simpa [RingHom.algebraMap_toAlgebra] using φ.commutes r

end Lifting

variable {f : A} [IsLocalRing (A ⧸ Ideal.span {f})]

/-- The pullback of finite étale schemes along `Spec (A ⧸ (f)) ⟶ Spec A` is essentially surjective
when `A` is `f`-adically complete, by `TauCeti.FiniteEtaleScheme.essSurj_pullback_quotient`. -/
local instance [IsAdicComplete (Ideal.span {f}) A] : (FiniteEtaleScheme.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ Ideal.span {f}))))).EssSurj := by
  have := IsAdicComplete.henselianRing A (Ideal.span {f})
  rw [Ideal.Quotient.algebraMap_eq]
  infer_instance

/-- **Local Lefschetz extension for a complete local ring.** Let `A` be a Noetherian local ring of
depth at least three, complete along an `A`-regular element `f` of its maximal ideal. A finite
étale cover of the punctured spectrum of `A` extends across the closed point as soon as its
restriction to the punctured spectrum of `A ⧸ (f)` extends across the closed point of
`Spec (A ⧸ (f))`. -/
@[stacks 0BLM "for `A` complete along a regular element `f`"]
theorem extends_of_extends_quotient_of_isAdicComplete (hf : IsSMulRegular A f)
    [IsAdicComplete (Ideal.span {f}) A] (hdepth : 3 ≤ depth (ModuleCat.of A A))
    (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme)
    (hV : ∃ Y₀ : FiniteEtaleScheme (Spec (.of (A ⧸ Ideal.span {f}))),
      Nonempty ((restrictPunctured (A ⧸ Ideal.span {f})).obj Y₀ ≅
        (restrictPuncturedQuotient (Ideal.span {f})).obj V)) :
    ∃ Y : FiniteEtaleScheme (Spec (.of A)), Nonempty ((restrictPunctured A).obj Y ≅ V) := by
  have hfm : f ∈ maximalIdeal A := (mem_maximalIdeal f).mpr fun hu ↦
    (Ideal.Quotient.nontrivial_iff.mp inferInstance) (Ideal.span_singleton_eq_top.mpr hu)
  have hdepth₂ : 2 ≤ depth (ModuleCat.of A A) := le_trans (by norm_num) hdepth
  have hdepth₀ : 2 ≤ depth (ModuleCat.of (A ⧸ Ideal.span {f}) (A ⧸ Ideal.span {f})) :=
    (ENat.add_le_add_iff_right ENat.one_ne_top).mp
      (depth_quotient_span_singleton_add_one_eq_depth hf hfm ▸ hdepth)
  obtain ⟨rs, hlen, hmem, hfab⟩ :=
    exists_isWeaklyRegular_cons_of_le_depth (n := 2) hf hfm (by exact_mod_cast hdepth)
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
  have hdim₀ : 0 < ringKrullDim (A ⧸ Ideal.span {f}) := by
    have := depth_le_supportDim (R := A ⧸ Ideal.span {f}) (M := A ⧸ Ideal.span {f})
    rw [Module.supportDim_self_eq_ringKrullDim] at this
    exact lt_of_lt_of_le (by norm_num) ((WithBot.coe_le_coe.mpr hdepth₀).trans this)
  -- Lift the extension of the restriction of `V` along the henselian pair `(A, (f))`, to the
  -- spectrum of a finite étale `A`-algebra `R`.
  obtain ⟨Y₀, ⟨e₀⟩⟩ := hV
  let F := FiniteEtaleScheme.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ Ideal.span {f}))))
  have : (FiniteEtaleScheme.spec (.of A)).EssSurj := FiniteEtaleScheme.essSurj_spec _
  let R := ((FiniteEtaleScheme.spec (.of A)).objPreimage (F.objPreimage Y₀)).unop
  let eR : FiniteEtaleScheme.ofHom (Spec.map (CommRingCat.ofHom (algebraMap A R.obj))) ≅
      F.objPreimage Y₀ :=
    ObjectProperty.isoMk _ (FiniteEtaleScheme.specObjObjIso _ R).symm ≪≫
      (FiniteEtaleScheme.spec (.of A)).objObjPreimageIso _
  let ε : (restrictPuncturedQuotient (Ideal.span {f})).obj ((restrictPunctured A).obj
      (FiniteEtaleScheme.ofHom (Spec.map (CommRingCat.ofHom (algebraMap A R.obj))))) ≅
      (restrictPuncturedQuotient (Ideal.span {f})).obj V :=
    (restrictPuncturedCompPullbackIso (radical_map_maximalIdeal_quotient _)).app _ ≪≫
        (restrictPunctured _).mapIso (F.mapIso eR ≪≫ F.objObjPreimageIso Y₀) ≪≫ e₀
  -- The isomorphism over the punctured spectrum of `A ⧸ (f)` lifts to a morphism over the
  -- punctured spectrum of `A`, which is an isomorphism as restriction reflects isomorphisms.
  obtain ⟨g, hg⟩ := exists_map_eq_of_lift _ hdepth₂ hdepth₀ R V
    (exists_lift_sections_of_isAdicComplete hdepth₂ hfm (hmem a (by simp)) (hmem b (by simp)) hfab
      R.obj V) ε.hom
  have := pullbackPunctured_reflectsIsomorphisms (radical_map_maximalIdeal_quotient _) hdepth₂
    hdim₀
  have : IsIso ((restrictPuncturedQuotient (Ideal.span {f})).map g) := hg ▸ inferInstance
  have := isIso_of_reflects_iso g (restrictPuncturedQuotient (Ideal.span {f}))
  exact ⟨_, ⟨asIso g⟩⟩

end Complete

section Hypersurface

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {f : A}
  [IsLocalRing (A ⧸ Ideal.span {f})]

/-- **Local Lefschetz extension.** Let `A` be a Noetherian local ring of depth at least three and
`f` an `A`-regular element of its maximal ideal. A finite étale cover of the punctured spectrum of
`A` extends across the closed point as soon as its restriction to the punctured spectrum of
`A ⧸ (f)` extends across the closed point of `Spec (A ⧸ (f))`. -/
@[stacks 0BLM "for a regular element `f`"]
theorem extends_of_extends_quotient_span_singleton (hf : IsSMulRegular A f)
    (hdepth : 3 ≤ depth (ModuleCat.of A A))
    (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme)
    (hV : ∃ Y₀ : FiniteEtaleScheme (Spec (.of (A ⧸ Ideal.span {f}))),
      Nonempty ((restrictPunctured (A ⧸ Ideal.span {f})).obj Y₀ ≅
        (restrictPuncturedQuotient (Ideal.span {f})).obj V)) :
    ∃ Y : FiniteEtaleScheme (Spec (.of A)), Nonempty ((restrictPunctured A).obj Y ≅ V) := by
  let Â := AdicCompletion (maximalIdeal A) A
  let f' := algebraMap A Â f
  have hfm : f ∈ maximalIdeal A := (mem_maximalIdeal f).mpr fun hu ↦
    (Ideal.Quotient.nontrivial_iff.mp inferInstance) (Ideal.span_singleton_eq_top.mpr hu)
  have hÂ : ((maximalIdeal A).map (algebraMap A Â)).radical = maximalIdeal Â := by
    rw [← AdicCompletion.maximalIdeal_eq_map]
    exact (maximalIdeal.isMaximal _).isPrime.radical
  have hf'm : f' ∈ maximalIdeal Â := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.mem_map_of_mem _ hfm
  -- The completion `Â` has depth at least three, `f` stays regular on it, and `Â` is complete
  -- along `f`, so the complete case applies to `Â`.
  have : IsLocalRing (Â ⧸ Ideal.span {f'}) := TauCeti.isLocalRing_quotient
    fun h ↦ (mem_maximalIdeal f').mp hf'm (Ideal.span_singleton_eq_top.mp h)
  have : IsAdicComplete (Ideal.span {f'}) Â := IsAdicComplete.span_singleton_of_mem hf'm
  have hdepth' : 3 ≤ depth (ModuleCat.of Â Â) := by
    rw [depth_eq_add_of_flat (R := A)]
    exact hdepth.trans le_self_add
  rw [extends_iff_completion_extends_of_two_le_depth (le_trans (by norm_num) hdepth) V]
  refine extends_of_extends_quotient_of_isAdicComplete hf.of_flat hdepth' _ ?_
  -- Pull the extension over `Spec (A ⧸ (f))` back to `Spec (Â ⧸ (f))`, through the square of
  -- local rings `A → A ⧸ (f) → Â ⧸ (f)` and `A → Â → Â ⧸ (f)`.
  let : Algebra (A ⧸ Ideal.span {f}) (Â ⧸ Ideal.span {f'}) :=
    Ideal.Quotient.algebraQuotientOfLEComap ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self f')))
  have : IsScalarTower A (A ⧸ Ideal.span {f}) (Â ⧸ Ideal.span {f'}) :=
    .of_algebraMap_eq fun x ↦ by
      rw [← Ideal.Quotient.mk_algebraMap]
      exact (Ideal.quotientMap_mk ..).symm
  have hq := radical_map_maximalIdeal_quotient (Ideal.span {f})
  have hq' := radical_map_maximalIdeal_quotient (Ideal.span {f'})
  have h₀ := (radical_map_maximalIdeal_iff_of_isScalarTower hq).mpr
    ((radical_map_maximalIdeal_iff_of_isScalarTower hÂ).mp hq')
  obtain ⟨Y₀', ⟨e⟩⟩ := extends_pullbackPunctured_of_extends h₀ hV
  exact ⟨Y₀', ⟨e ≪≫ ((pullbackPuncturedComp hq h₀).symm ≪≫ pullbackPuncturedComp hÂ hq').app V⟩⟩

/-- **Purity from a hypersurface section.** Let `A` be a Noetherian local ring of depth at least
three and `f` an `A`-regular element of its maximal ideal. If purity holds for `A ⧸ (f)`, then it
holds for `A`. -/
theorem purityHolds_of_purityHolds_quotient_span_singleton (hf : IsSMulRegular A f)
    (hdepth : 3 ≤ depth (ModuleCat.of A A)) (h : PurityHolds (A ⧸ Ideal.span {f})) :
    PurityHolds A :=
  (purityHolds_iff A).mpr fun V ↦
    extends_of_extends_quotient_span_singleton hf hdepth V ((purityHolds_iff _).mp h _)

end Hypersurface

end TauCeti.IsLocalRing
