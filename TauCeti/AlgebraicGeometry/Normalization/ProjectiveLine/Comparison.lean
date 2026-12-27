/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Normalization.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.AlgebraicGeometry.Cover.Open
import TauCeti.AlgebraicGeometry.Morphisms.Integral.TargetLocal
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.SpecIntegralClosure
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.RingTheory.IntegralClosure.Transfer

/-!
# Relative normalization and the two charts of the projective line

For an `R`-algebra `B` and a unit `u : Bˣ`, the polynomial chart point `t ↦ u` defines a
morphism from `Spec B` to the projective line over `R`. Its relative normalization is the scheme
`projectiveLineNormalization R u` glued from the two integral-closure charts. The comparison
identifies both the projection to the projective line and the map from `Spec B`. It applies to
algebras that are products of fields as well as to individual fields.

## References

* The Stacks Project, Lemma 29.54.4 (tag 035I) and Lemma 37.19.2 (tag 03GV).
* Mathlib's `AlgebraicGeometry.Scheme.Hom.normalizationDesc` and
  `AlgebraicGeometry.Scheme.Hom.normalizationPullback`.
-/

public section

noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry Algebra Polynomial

namespace TauCeti.AlgebraicGeometry.projectiveLineNormalization

open projectiveLine

universe u

variable (R : Type u) {B : Type u} [CommRing R] [CommRing B] [Algebra R B] (u : Bˣ)

private abbrev finiteMap :=
  Spec.map (CommRingCat.ofHom (finiteChartRestriction R u).toRingHom)

private abbrev infinityMap :=
  Spec.map (CommRingCat.ofHom (infinityChartRestriction R u).toRingHom)

private theorem polynomialPoint_glue :
    finiteMap R u ≫ polynomialPoint R (algebraMap R _) 0 (u.integralClosureAdjoinGen R) =
      infinityMap R u ≫ polynomialPoint R (algebraMap R _) 1 (u⁻¹.integralClosureAdjoinGen R) := by
  rw [SpecMap_polynomialPoint, SpecMap_polynomialPoint]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
  have hrev : (0 : Fin 2).rev = 1 := by decide
  rw [← hrev]
  exact polynomialPoint_rev_of_mul_eq_one R _ 0 (by apply Subtype.ext; simp)

/-- The map to the projective line, given on the finite chart by the coordinate `u` and on the
chart at infinity by `u⁻¹`. -/
def toProjectiveLine : projectiveLineNormalization R u ⟶ projectiveLine R :=
  (isPushout R u).desc _ _ (polynomialPoint_glue R u)

/-- On the finite chart the map to the projective line evaluates the coordinate at `u`. -/
@[reassoc (attr := simp)]
lemma ιFinite_toProjectiveLine :
    ιFinite R u ≫ toProjectiveLine R u =
      polynomialPoint R (algebraMap R (finiteChart R u)) 0 (u.integralClosureAdjoinGen R) :=
  (isPushout R u).inl_desc _ _ _

/-- On the chart at infinity the map to the projective line evaluates the coordinate at `u⁻¹`. -/
@[reassoc (attr := simp)]
lemma ιInfinity_toProjectiveLine :
    ιInfinity R u ≫ toProjectiveLine R u =
      polynomialPoint R (algebraMap R (infinityChart R u)) 1 (u⁻¹.integralClosureAdjoinGen R) :=
  (isPushout R u).inr_desc _ _ _

/-- The projection to the projective line is a morphism over `Spec R`. -/
@[simp]
lemma toProjectiveLine_over :
    toProjectiveLine R u ≫ (projectiveLine R ↘ Spec (.of R)) =
      (projectiveLineNormalization R u ↘ Spec (.of R)) := by
  apply (isPushout R u).hom_ext
  · rw [ιFinite_toProjectiveLine_assoc, polynomialPoint_over, ιFinite_over]
  · rw [ιInfinity_toProjectiveLine_assoc, polynomialPoint_over, ιInfinity_over]

/-- The canonical point of the glued normalization over `B`, defined by the inclusion of the
finite chart ring in `B`. -/
def fromSpec : Spec (.of B) ⟶ projectiveLineNormalization R u :=
  Spec.algebraMap (finiteChart R u) B ≫ ιFinite R u

/-- The canonical point factors through the finite chart via its inclusion in `B`. -/
lemma fromSpec_eq_finite :
    fromSpec R u = Spec.algebraMap (finiteChart R u) B ≫ ιFinite R u :=
  (rfl)

/-- The canonical point also factors through the chart at infinity via its inclusion in `B`. -/
lemma fromSpec_eq_infinity :
    fromSpec R u = Spec.algebraMap (infinityChart R u) B ≫ ιInfinity R u := by
  have h₀ : Spec.algebraMap (overlapChart R u) B ≫ finiteMap R u =
      Spec.algebraMap (finiteChart R u) B := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext (coe_finiteChartRestriction R u))
  have hInf : Spec.algebraMap (overlapChart R u) B ≫ infinityMap R u =
      Spec.algebraMap (infinityChart R u) B := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext (coe_infinityChartRestriction R u))
  rw [fromSpec, ← h₀, Category.assoc, condition, ← Category.assoc, hInf]

/-- The canonical point lies over the polynomial chart point with coordinate `u`. -/
@[reassoc (attr := simp)]
lemma fromSpec_toProjectiveLine :
    fromSpec R u ≫ toProjectiveLine R u = polynomialPoint R (algebraMap R B) 0 (u : B) := by
  rw [fromSpec, Category.assoc, ιFinite_toProjectiveLine, SpecMap_polynomialPoint]
  rw [← IsScalarTower.algebraMap_eq R (finiteChart R u) B]
  exact congrArg (polynomialPoint R (algebraMap R B) 0) (u.coe_integralClosureAdjoinGen (R := R))

private lemma range_finiteMap :
    Set.range (finiteMap R u) =
      (PrimeSpectrum.basicOpen (u.integralClosureAdjoinGen R)).carrier := by
  let := (finiteChartRestriction R u).toRingHom.toAlgebra
  have := isLocalization_away_finiteChartRestriction R u
  exact PrimeSpectrum.localization_away_comap_range (overlapChart R u) _

private lemma range_infinityMap :
    Set.range (infinityMap R u) =
      (PrimeSpectrum.basicOpen (u⁻¹.integralClosureAdjoinGen R)).carrier := by
  let := (infinityChartRestriction R u).toRingHom.toAlgebra
  have := isLocalization_away_infinityChartRestriction R u
  exact PrimeSpectrum.localization_away_comap_range (overlapChart R u) _

private lemma toProjectiveLine_preimage_chart {A C : Type u} [CommRing A] [CommRing C]
    [Algebra R A] [Algebra R C] {i j : Fin 2} (a : A) (b : C)
    {V : Scheme.{u}} {f : V ⟶ Spec (.of A)} {g : V ⟶ Spec (.of C)}
    {ι : Spec (.of A) ⟶ projectiveLineNormalization R u}
    {κ : Spec (.of C) ⟶ projectiveLineNormalization R u} [IsOpenImmersion ι]
    (hcover : Set.range ι ∪ Set.range κ = Set.univ) (hp : IsPullback f g ι κ)
    (hι : ι ≫ toProjectiveLine R u = polynomialPoint R (algebraMap R A) i a)
    (hκ : κ ≫ toProjectiveLine R u = polynomialPoint R (algebraMap R C) j b)
    (hg : Set.range g = (PrimeSpectrum.basicOpen b).carrier) (hji : j ≠ i) :
    toProjectiveLine R u ⁻¹ᵁ (polynomialChartι R i).opensRange = ι.opensRange := by
  apply SetLike.ext
  intro x
  have hx : x ∈ Set.range ι ∪ Set.range κ := hcover ▸ Set.mem_univ x
  rcases hx with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hι]
    exact iff_of_true (polynomialPoint_mem_range_polynomialChartι ..) ⟨q, rfl⟩
  · rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hκ]
    have h := Set.ext_iff.mp (hg.symm.trans (Scheme.Pullback.range_snd_of_isPullback hp)) q
    exact (polynomialPoint_mem_range_polynomialChartι_iff_of_ne R _ hji _ _).trans h

/-- The preimage of the standard finite chart is the finite integral-closure chart. -/
lemma toProjectiveLine_preimage_finite :
    toProjectiveLine R u ⁻¹ᵁ (polynomialChartι R 0).opensRange = (ιFinite R u).opensRange :=
  toProjectiveLine_preimage_chart R u _ _
    (range_ιFinite_union_range_ιInfinity R u) (isPullback R u)
    (ιFinite_toProjectiveLine R u) (ιInfinity_toProjectiveLine R u) (range_infinityMap R u)
    (by decide)

/-- The preimage of the standard chart at infinity is the integral-closure chart at infinity. -/
lemma toProjectiveLine_preimage_infinity :
    toProjectiveLine R u ⁻¹ᵁ (polynomialChartι R 1).opensRange = (ιInfinity R u).opensRange :=
  toProjectiveLine_preimage_chart R u _ _
    ((Set.union_comm _ _).trans (range_ιFinite_union_range_ιInfinity R u)) (isPullback R u).flip
    (ιInfinity_toProjectiveLine R u) (ιFinite_toProjectiveLine R u) (range_finiteMap R u)
    (by decide)

/-- The finite integral-closure chart is the base change along the standard finite chart. -/
theorem isPullback_ιFinite_toProjectiveLine :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Polynomial.eval₂RingHom (algebraMap R _) (u.integralClosureAdjoinGen R))))
      (ιFinite R u) (polynomialChartι R 0) (toProjectiveLine R u) :=
  IsOpenImmersion.isPullback _ _ _ _ (by rw [ιFinite_toProjectiveLine, polynomialPoint_def])
    (toProjectiveLine_preimage_finite R u)

/-- The integral-closure chart at infinity is the pullback of the standard chart at infinity. -/
theorem isPullback_ιInfinity_toProjectiveLine :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Polynomial.eval₂RingHom (algebraMap R _) (u⁻¹.integralClosureAdjoinGen R))))
      (ιInfinity R u) (polynomialChartι R 1) (toProjectiveLine R u) :=
  IsOpenImmersion.isPullback _ _ _ _ (by rw [ιInfinity_toProjectiveLine, polynomialPoint_def])
    (toProjectiveLine_preimage_infinity R u)

private abbrev evalAdjoin : R[X] →ₐ[R] adjoin R {(u : B)} :=
  Polynomial.aeval ⟨u, self_mem_adjoin_singleton R (u : B)⟩

private lemma evalAdjoin_comp_algebraMap :
    (algebraMap (adjoin R {(u : B)}) (finiteChart R u)).comp (evalAdjoin R u).toRingHom =
      Polynomial.eval₂RingHom (algebraMap R _) (u.integralClosureAdjoinGen R) := by
  let x : adjoin R {(u : B)} := ⟨u, self_mem_adjoin_singleton R (u : B)⟩
  have hx : algebraMap (adjoin R {(u : B)}) (finiteChart R u) x =
      u.integralClosureAdjoinGen R :=
    Subtype.ext (u.coe_integralClosureAdjoinGen (R := R)).symm
  exact RingHom.ext fun p ↦ by
    simpa only [hx, RingHom.comp_apply, evalAdjoin, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      Polynomial.aeval_def, Polynomial.coe_eval₂RingHom] using
      (Polynomial.aeval_algebraMap_apply (finiteChart R u) x p).symm

private lemma isIntegral_eval_chart :
    (Polynomial.eval₂RingHom (algebraMap R _) (u.integralClosureAdjoinGen R)).IsIntegral := by
  rw [← evalAdjoin_comp_algebraMap R u]
  exact RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective (evalAdjoin R u).toRingHom
      ((AlgHom.range_eq_top _).mp (by
        rw [evalAdjoin, ← Algebra.adjoin_singleton_eq_range_aeval]
        exact Algebra.adjoin_singleton_subtype_mk_eq_top (u : B))))
    (algebraMap_isIntegral_iff.mpr inferInstance)

private abbrev evalChart :=
  Polynomial.eval₂RingHom (algebraMap R (finiteChart R u)) (u.integralClosureAdjoinGen R)

private abbrev evalBase :=
  Polynomial.eval₂RingHom (algebraMap R B) (u : B)

private lemma evalAdjoin_comp_algebraMap_base :
    (algebraMap (adjoin R {(u : B)}) B).comp (evalAdjoin R u).toRingHom = evalBase R u := by
  exact RingHom.ext fun p ↦ (Polynomial.aeval_algebraMap_apply B
    (⟨u, self_mem_adjoin_singleton R (u : B)⟩ : adjoin R {(u : B)}) p).symm

private lemma exists_chartNormalizationIso :
    ∃ e : (Spec.map (CommRingCat.ofHom (evalBase R u))).normalization ≅
        Spec (.of (finiteChart R u)),
      (Spec.map (CommRingCat.ofHom (evalBase R u))).toNormalization ≫ e.hom =
        Spec.algebraMap (finiteChart R u) B ∧
      e.hom ≫ Spec.map (CommRingCat.ofHom (evalChart R u)) =
        (Spec.map (CommRingCat.ofHom (evalBase R u))).fromNormalization := by
  let A := adjoin R {(u : B)}
  let C := finiteChart R u
  let := (evalAdjoin R u).toRingHom.toAlgebra
  let := (evalBase R u).toAlgebra
  let := (evalChart R u).toAlgebra
  have : IsScalarTower R[X] A B := .of_algebraMap_eq' (evalAdjoin_comp_algebraMap_base R u).symm
  have : IsScalarTower R[X] A C := .of_algebraMap_eq' (evalAdjoin_comp_algebraMap R u).symm
  have : IsScalarTower R[X] C B := .of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R[X] A B, IsScalarTower.algebraMap_eq R[X] A C,
      ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq A C B])
  have : Algebra.IsIntegral R[X] A :=
    algebraMap_isIntegral_iff.mp (RingHom.isIntegral_of_surjective (evalAdjoin R u).toRingHom
      ((AlgHom.range_eq_top _).mp (by
        rw [evalAdjoin, ← Algebra.adjoin_singleton_eq_range_aeval]
        exact Algebra.adjoin_singleton_subtype_mk_eq_top (u : B))))
  have : IsIntegralClosure C R[X] B := TauCeti.IsIntegralClosure.tower_bot (A := A)
  exact ⟨normalizationSpecIso R[X] B C, toNormalization_normalizationSpecIso_hom,
    normalizationSpecIso_hom_algebraMap⟩

/-- The map from the glued normalization to the projective line is integral. -/
instance : IsIntegralHom (toProjectiveLine R u) := by
  refine (polynomialCover R).of_forall_isPullback (@IsIntegralHom : MorphismProperty Scheme.{u})
    fun i ↦ ?_
  have hi : ∀ i : Fin 2, ∃ (T : Scheme.{u}) (a : T ⟶ projectiveLineNormalization R u)
      (b : T ⟶ Spec (.of R[X])),
      IsPullback a b (toProjectiveLine R u) (polynomialChartι R i) ∧ IsIntegralHom b := by
    intro j
    fin_cases j
    · exact ⟨_, ιFinite R u, _, (isPullback_ιFinite_toProjectiveLine R u).flip,
        IsIntegralHom.SpecMap_iff.mpr (isIntegral_eval_chart R u)⟩
    · exact ⟨_, ιInfinity R u, _, (isPullback_ιInfinity_toProjectiveLine R u).flip,
        IsIntegralHom.SpecMap_iff.mpr (isIntegral_eval_chart R u⁻¹)⟩
  exact hi i

private abbrev point := polynomialPoint R (algebraMap R B) 0 (u : B)

private abbrev comparisonHom : (point R u).normalization ⟶ projectiveLineNormalization R u :=
  (point R u).normalizationDesc (fromSpec R u) (toProjectiveLine R u)
    (fromSpec_toProjectiveLine R u).symm

private theorem exists_isPullback_chart (v : Bˣ) (i : Fin 2)
    (ι : Spec (.of (finiteChart R v)) ⟶ projectiveLineNormalization R u)
    (hι : fromSpec R u = Spec.algebraMap (finiteChart R v) B ≫ ι)
    (hc : IsPullback ι (Spec.map (CommRingCat.ofHom (evalChart R v)))
      (toProjectiveLine R u) (polynomialChartι R i)) :
    ∃ (a : Spec (.of (finiteChart R v)) ⟶ (point R u).normalization),
      IsPullback a (𝟙 _) (comparisonHom R u) ι := by
  let f := point R u
  let d := comparisonHom R u
  have hd : d ≫ toProjectiveLine R u = f.fromNormalization := f.normalizationDesc_comp ..
  have hfd : f.toNormalization ≫ d = fromSpec R u := f.toNormalization_normalizationDesc ..
  let j := polynomialChartι R i
  let p := Spec.map (CommRingCat.ofHom (evalBase R v))
  obtain ⟨c, hcB, hcP⟩ := exists_chartNormalizationIso R v
  -- Name the affine point as `p` so its normalization maps match the rewrites below.
  change p.toNormalization ≫ c.hom = _ at hcB
  change c.hom ≫ _ = p.fromNormalization at hcP
  have hf : f = p ≫ j := by
    rw [← p.toNormalization_fromNormalization, ← hcP, ← Category.assoc, hcB,
      Category.assoc, ← hc.w, ← Category.assoc, ← hι]
    exact (fromSpec_toProjectiveLine R u).symm
  have H : IsPullback (𝟙 (Spec (.of B))) p f j :=
    IsPullback.of_horiz_isIso_mono ⟨by simpa using hf⟩
  -- After pulling back to the polynomial chart, the source is still `Spec B`.
  let e := H.isoPullback
  let n := p.normalizationMap (pullback.snd f j) e.hom H.isoPullback_hom_snd
  let n' := (pullback.snd f j).normalizationMap p e.inv H.isoPullback_inv_snd
  have : IsIso n := ⟨⟨n', by simp [n, n', Scheme.Hom.normalizationMap_comp],
    by simp [n, n', Scheme.Hom.normalizationMap_comp]⟩⟩
  -- Transport the affine normalization along smooth base change.
  let m := c.inv ≫ n ≫ f.normalizationPullback j
  let a := m ≫ pullback.fst f.fromNormalization j
  have hm : m ≫ pullback.snd f.fromNormalization j =
      Spec.map (CommRingCat.ofHom (evalChart R v)) := by
    simp only [m, n, Category.assoc, Scheme.Hom.normalizationPullback_snd,
      Scheme.Hom.normalizationMap_fromNormalization, ← hcP, Iso.inv_hom_id_assoc]
  have ha : IsPullback a (Spec.map (CommRingCat.ofHom (evalChart R v))) f.fromNormalization j :=
    IsPullback.of_iso_pullback ⟨by
      rw [← hm, Category.assoc, pullback.condition, ← Category.assoc]⟩ (asIso m) rfl hm
  have hcomp : Spec.algebraMap (finiteChart R v) B ≫ a = f.toNormalization := by
    calc
      _ = p.toNormalization ≫ n ≫ f.normalizationPullback j ≫
          pullback.fst f.fromNormalization j := by simp [a, m, ← hcB]
      _ = _ := by
        dsimp only [n]
        rw [p.toNormalization_normalizationMap_assoc, f.toNormalization_normalizationPullback_fst,
          H.isoPullback_hom_fst_assoc, Category.id_comp]
  have hdom : IsSchemeTheoreticallyDominant (Spec.algebraMap (finiteChart R v) B) := by
    exact (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr Subtype.val_injective
  -- The inclusion into `B` makes the chart comparison unique.
  have had : a ≫ d = ι := ext_of_isSchemeTheoreticallyDominant _ (toProjectiveLine R u)
    (by rw [Category.assoc, hd, ha.w, hc.w])
    (by rw [← Category.assoc, hcomp, hfd, hι])
  have houter : IsPullback a (𝟙 _ ≫ Spec.map (CommRingCat.ofHom (evalChart R v)))
      (d ≫ toProjectiveLine R u) j := by simpa only [Category.id_comp, hd] using ha
  exact ⟨a, houter.of_bot (by simpa only [Category.id_comp] using had) hc⟩

private theorem isIso_comparisonHom : IsIso (comparisonHom R u) := by
  let d := comparisonHom R u
  have localIso {W : Scheme.{u}} (ι : W ⟶ projectiveLineNormalization R u)
      [IsOpenImmersion ι] (h : ∃ a : W ⟶ (point R u).normalization, IsPullback a (𝟙 _) d ι) :
      IsIso (d ∣_ ι.opensRange) := by
    obtain ⟨a, h⟩ := h
    exact IsZariskiLocalAtTarget.morphismRestrict_of_isPullback (P := .isomorphisms _)
      h (show IsIso (𝟙 W) by infer_instance)
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro x
  have hx : x ∈ Set.range (ιFinite R u) ∪ Set.range (ιInfinity R u) := by
    rw [range_ιFinite_union_range_ιInfinity]
    trivial
  rcases hx with hx | hx
  · exact ⟨_, hx, localIso _ (exists_isPullback_chart R u u 0 (ιFinite R u)
      (fromSpec_eq_finite R u) (isPullback_ιFinite_toProjectiveLine R u).flip)⟩
  · exact ⟨_, hx, localIso _ (exists_isPullback_chart R u u⁻¹ 1 (ιInfinity R u)
      (fromSpec_eq_infinity R u) (isPullback_ιInfinity_toProjectiveLine R u).flip)⟩

/-- The normalization in the polynomial chart point `t ↦ u` is the glued integral-closure
model. This isomorphism identifies the projection and the map from `Spec B`. -/
def normalizationIso :
    (polynomialPoint R (algebraMap R B) 0 (u : B)).normalization ≅
      projectiveLineNormalization R u :=
  have := isIso_comparisonHom R u
  asIso (comparisonHom R u)

/-- The comparison is an isomorphism over the projective line. -/
@[reassoc (attr := simp)]
lemma normalizationIso_hom_toProjectiveLine :
    (normalizationIso R u).hom ≫ toProjectiveLine R u =
      (polynomialPoint R (algebraMap R B) 0 (u : B)).fromNormalization :=
  (point R u).normalizationDesc_comp _ _ (fromSpec_toProjectiveLine R u).symm

/-- The comparison identifies the two canonical maps from `Spec B`. -/
@[reassoc (attr := simp)]
lemma toNormalization_normalizationIso_hom :
    (polynomialPoint R (algebraMap R B) 0 (u : B)).toNormalization ≫
      (normalizationIso R u).hom = fromSpec R u :=
  (point R u).toNormalization_normalizationDesc _ _ (fromSpec_toProjectiveLine R u).symm

end TauCeti.AlgebraicGeometry.projectiveLineNormalization
