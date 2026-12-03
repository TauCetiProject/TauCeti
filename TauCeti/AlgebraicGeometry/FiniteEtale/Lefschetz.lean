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
import TauCeti.AlgebraicGeometry.FiniteEtale.Extension
import TauCeti.AlgebraicGeometry.PuncturedSpectrum.Sections
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.Etale.HartogsLifting
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RingHom.Quotient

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
* `TauCeti.IsLocalRing.purityHolds_of_purityHolds_quotient_of_isAdicComplete`: for such `A` and
  `f`, purity for `A ⧸ (f)` implies purity for `A`.

## References

* [The Stacks Project, Lemma 58.20.7](https://stacks.math.columbia.edu/tag/0BLM), the local
  Lefschetz extension theorem.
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
    (preimage_puncturedSpectrum (radical_map_maximalIdeal_of_surjective
      (Ideal.Quotient.algebraMap_eq I ▸ Ideal.Quotient.mk_surjective))).ge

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
  have : Algebra.IsPushout A R (A ⧸ I) R₀ := Algebra.isPushout_quotient_map I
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
  exact ⟨j, isIso_appTop_of_isPullback_of_flat _ hdepth hsq, hj₁⟩

/-- Let `R` be a flat `A`-algebra and `V` affine over the punctured spectrum of `A`. Suppose that
every `A`-algebra map from the sections of `V` to `R ⧸ I R` lifts to `R`. Then every morphism over
the punctured spectrum of `A ⧸ I` from the restriction of `Spec R` to that of `V` is the
restriction of a morphism over the punctured spectrum of `A`. -/
private lemma exists_lift_of_lift (hdepth : 2 ≤ depth (ModuleCat.of A A))
    (hdepth₀ : 2 ≤ depth (ModuleCat.of (A ⧸ I) (A ⧸ I)))
    (R : Type u) [CommRing R] [Algebra A R] [Module.Flat A R]
    {V : Scheme.{u}} (v : V ⟶ (puncturedSpectrum A).toScheme) [IsAffineHom v]
    (hlift : ∀ ψ : Γ(V, ⊤) ⟶ CommRingCat.of (R ⧸ I.map (algebraMap A R)),
      (Scheme.ΓSpecIso (.of A)).inv ≫ (v ≫ (puncturedSpectrum A).ι).appTop ≫ ψ =
        CommRingCat.ofHom (algebraMap A _) →
      ∃ φ : Γ(V, ⊤) ⟶ CommRingCat.of R,
        φ ≫ CommRingCat.ofHom (algebraMap R _) = ψ ∧
        (Scheme.ΓSpecIso (.of A)).inv ≫ (v ≫ (puncturedSpectrum A).ι).appTop ≫ φ =
          CommRingCat.ofHom (algebraMap A R))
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

omit [IsNoetherianRing A] in
/-- The spectrum of a finite étale `A`-algebra `R`, as a finite étale scheme over `Spec A` whose
structure morphism is `Spec.map` of the algebra map. -/
private noncomputable abbrev specOf (R : Type u) [CommRing R] [Algebra A R] [Module.Finite A R]
    [Algebra.Etale A R] : FiniteEtaleScheme (Spec (.of A)) :=
  ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A R))), (finiteEtaleSchemeProperty_iff _).mpr
    ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance),
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)⟩⟩

/-- `exists_lift_of_lift` for finite étale schemes: under the same lifting hypothesis, a morphism
from the restriction of `Spec R` to that of `V`, over the punctured spectrum of `A ⧸ I`, is the
restriction of a morphism over the punctured spectrum of `A`. -/
private lemma exists_map_eq_of_lift (hdepth : 2 ≤ depth (ModuleCat.of A A))
    (hdepth₀ : 2 ≤ depth (ModuleCat.of (A ⧸ I) (A ⧸ I)))
    (R : Type u) [CommRing R] [Algebra A R] [Module.Finite A R] [Algebra.Etale A R]
    (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme)
    (hlift : ∀ ψ : Γ(V.obj.left, ⊤) ⟶ CommRingCat.of (R ⧸ I.map (algebraMap A R)),
      (Scheme.ΓSpecIso (.of A)).inv ≫ (V.obj.hom ≫ (puncturedSpectrum A).ι).appTop ≫ ψ =
        CommRingCat.ofHom (algebraMap A _) →
      ∃ φ : Γ(V.obj.left, ⊤) ⟶ CommRingCat.of R,
        φ ≫ CommRingCat.ofHom (algebraMap R _) = ψ ∧
        (Scheme.ΓSpecIso (.of A)).inv ≫ (V.obj.hom ≫ (puncturedSpectrum A).ι).appTop ≫ φ =
          CommRingCat.ofHom (algebraMap A R))
    (g₀ : (restrictPuncturedQuotient I).obj ((restrictPunctured A).obj (specOf R)) ⟶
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
    (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme)
    (ψ : Γ(V.obj.left, ⊤) ⟶ CommRingCat.of (R ⧸ (Ideal.span {f}).map (algebraMap A R)))
    (hψ : (Scheme.ΓSpecIso (.of A)).inv ≫ (V.obj.hom ≫ (puncturedSpectrum A).ι).appTop ≫ ψ =
        CommRingCat.ofHom (algebraMap A _)) :
    ∃ φ : Γ(V.obj.left, ⊤) ⟶ CommRingCat.of R,
      φ ≫ CommRingCat.ofHom (algebraMap R _) = ψ ∧
      (Scheme.ΓSpecIso (.of A)).inv ≫ (V.obj.hom ≫ (puncturedSpectrum A).ι).appTop ≫ φ =
        CommRingCat.ofHom (algebraMap A R) := by
  let := (((Scheme.ΓSpecIso (.of A)).inv ≫
    (V.obj.hom ≫ (puncturedSpectrum A).ι).appTop).hom).toAlgebra
  have := formallyEtale_localization_away_sections A hdepth V ha
  have := formallyEtale_localization_away_sections A hdepth V hb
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
    { ψ.hom with commutes' := fun r ↦ (congr($(hψ).hom r) :) }
  exact ⟨CommRingCat.ofHom φ.toRingHom, by ext x; exact congr($hφ x),
    by ext r; exact φ.commutes r⟩

end Lifting

variable {f : A} [IsLocalRing (A ⧸ Ideal.span {f})]

/-- The pullback of finite étale schemes along `Spec (A ⧸ (f)) ⟶ Spec A` is essentially surjective
when `A` is `f`-adically complete, by `TauCeti.FiniteEtaleScheme.essSurj_pullback_quotient`. -/
local instance [IsAdicComplete (Ideal.span {f}) A] : (FiniteEtaleScheme.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ Ideal.span {f}))))).EssSurj := by
  have := IsAdicComplete.henselianRing A (Ideal.span {f})
  rw [Ideal.Quotient.algebraMap_eq]
  infer_instance

omit [IsLocalRing (A ⧸ Ideal.span {f})] in
/-- If `A` has depth at least three and `f` is an `A`-regular element of the maximal ideal, then
`f` extends to a weakly regular sequence `f, a, b` in the maximal ideal. -/
private lemma exists_isWeaklyRegular_of_three_le_depth (hf : IsSMulRegular A f)
    (hfm : f ∈ maximalIdeal A) (hdepth : 3 ≤ depth (ModuleCat.of A A)) :
    ∃ a b : A, a ∈ maximalIdeal A ∧ b ∈ maximalIdeal A ∧ IsWeaklyRegular A [f, a, b] := by
  have h₂ : (2 : ℕ∞) ≤ depth (ModuleCat.of A (QuotSMulTop f A)) :=
    (ENat.add_le_add_iff_right ENat.one_ne_top).mp (depth_quotSMulTop_succ_eq_depth hf hfm ▸ hdepth)
  obtain ⟨rs, hlen, hmem, hrs⟩ :=
    exists_isWeaklyRegular_of_le_depth (ModuleCat.of A (QuotSMulTop f A)) h₂
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
  exact ⟨a, b, hmem a (by simp), hmem b (by simp),
    (isWeaklyRegular_cons_iff A f [a, b]).mpr ⟨hf, hrs⟩⟩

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
      (depth_quotient_span_singleton_add_one hf hfm ▸ hdepth)
  obtain ⟨a, b, ha, hb, hfab⟩ := exists_isWeaklyRegular_of_three_le_depth hf hfm hdepth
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
  let eR : specOf R.obj ≅ F.objPreimage Y₀ :=
    ObjectProperty.isoMk _ (FiniteEtaleScheme.specObjObjIso _ R).symm ≪≫
      (FiniteEtaleScheme.spec (.of A)).objObjPreimageIso _
  let ε : (restrictPuncturedQuotient (Ideal.span {f})).obj ((restrictPunctured A).obj
      (specOf R.obj)) ≅ (restrictPuncturedQuotient (Ideal.span {f})).obj V :=
    (restrictPuncturedCompPullbackIso (radical_map_maximalIdeal_of_surjective
      (Ideal.Quotient.algebraMap_eq (Ideal.span {f}) ▸ Ideal.Quotient.mk_surjective))).app _ ≪≫
        (restrictPunctured _).mapIso (F.mapIso eR ≪≫ F.objObjPreimageIso Y₀) ≪≫ e₀
  -- The isomorphism over the punctured spectrum of `A ⧸ (f)` lifts to a morphism over the
  -- punctured spectrum of `A`, which is an isomorphism as restriction reflects isomorphisms.
  obtain ⟨g, hg⟩ := exists_map_eq_of_lift _ hdepth₂ hdepth₀ R V
    (exists_lift_sections_of_isAdicComplete hdepth₂ hfm ha hb hfab R.obj V) ε.hom
  have := pullbackPunctured_reflectsIsomorphisms (radical_map_maximalIdeal_of_surjective
    (Ideal.Quotient.algebraMap_eq (Ideal.span {f}) ▸ Ideal.Quotient.mk_surjective)) hdepth₂ hdim₀
  have : IsIso ((restrictPuncturedQuotient (Ideal.span {f})).map g) := hg ▸ inferInstance
  exact ⟨specOf R.obj, ⟨@asIso _ _ _ _ g
    (isIso_of_reflects_iso g (restrictPuncturedQuotient (Ideal.span {f})))⟩⟩

/-- **Purity from a hypersurface section of a complete local ring.** Let `A` be a Noetherian local
ring of depth at least three, complete along an `A`-regular element `f` of its maximal ideal. If
purity holds for `A ⧸ (f)`, then it holds for `A`. -/
theorem purityHolds_of_purityHolds_quotient_of_isAdicComplete (hf : IsSMulRegular A f)
    [IsAdicComplete (Ideal.span {f}) A] (hdepth : 3 ≤ depth (ModuleCat.of A A))
    (h : PurityHolds (A ⧸ Ideal.span {f})) : PurityHolds A :=
  (purityHolds_iff A).mpr fun V ↦
    extends_of_extends_quotient_of_isAdicComplete hf hdepth V ((purityHolds_iff _).mp h _)



end Complete

end TauCeti.IsLocalRing
