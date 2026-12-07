/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Gluing.Separated
public import TauCeti.AlgebraicGeometry.ValuativeCriterion
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Ring.Hom

/-!
# The normalized projective line is a proper, flat, normal model

Let `R` be a commutative ring, `B` a commutative `R`-algebra, `u` a unit of `B`, and
`X = projectiveLineNormalization R u` the normalization of `ℙ¹_R` in `B` along `t ↦ u`, glued from
`Spec A₀` and `Spec A∞` along `Spec A₀∞`, where `A₀`, `A∞` and `A₀∞` are the integral closures in
`B` of `R[u]`, `R[u⁻¹]` and `R[u, u⁻¹]`. This file proves the model properties of `X` over
`Spec R`:

* `X` is **separated**, with no hypothesis on `R`, `B` or `u`. The charts meet in `Spec A₀∞`, and
  `A₀ ⊗_R A∞ → A₀∞` is surjective: every element of `A₀∞` is `(uⁿ z) · (u⁻¹)ⁿ` with `uⁿ z ∈ A₀`.
* `X → Spec R` is **universally closed**, again with no hypothesis, by the existence part of the
  valuative criterion. A point of `X` over the fraction field `K` of a valuation ring `V` lies on
  a chart, say `Spec A₀`, and is a ring map `φ : A₀ → K`. If `φ u ∈ V`, then `φ` maps `R[u]` into
  `V`, hence all of `A₀`, which is integral over `R[u]`, into the integrally closed ring `V`. If
  not, `(φ u)⁻¹ ∈ V`, and the point lies on the overlap, so on the chart at infinity, where the same
  argument applies to `u⁻¹`.
* `X → Spec R` is **proper** as soon as `A₀` and `A∞` are finitely generated `R`-algebras, for
  instance when the normalization map to `ℙ¹_R` is finite, that is, when `A₀` is a finite
  `R[u]`-module and `A∞` a finite `R[u⁻¹]`-module. If moreover `R` is Noetherian, then `X` is a
  Noetherian scheme, and `X → Spec R` is locally of finite presentation by Mathlib's instance for
  morphisms locally of finite type to a locally Noetherian scheme.
* `X → Spec R` is **flat** as soon as `A₀` and `A∞` are flat `R`-modules. Over a Dedekind domain
  `R` this holds whenever `B` is a torsion-free `R`-module, for instance a field containing `R`:
  the charts are torsion-free, being contained in `B`.
* `X` is a **normal** scheme when `B` is an integrally closed domain, for instance a field: the
  charts are integrally closed in `B`.

For a Dedekind domain `R` with fraction field `K`, a one-variable function field `F ⊇ K(t)` and
`u = t`, `X` is the normalized model `X_{F,t}` of `F` over `Spec R`. Its normalization map to
`ℙ¹_R` is finite, for instance, when `F / K(t)` is finite separable or when `R` is excellent; that
finiteness is not proved here. Given it, the results above make `X` a normal, Noetherian, proper and
flat model of `F` over `Spec R`, of finite presentation.

The proofs of separatedness and universal closedness follow those for the two-chart model of a
function field over a field (`TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Separated` and
`TauCeti.AlgebraicGeometry.Curves.TwoChartModel.UniversallyClosed`), with integral closures of
`R[u]` and `R[u⁻¹]` in place of holomorphy rings.

## Main results

* the instance `(projectiveLineNormalization R u).IsSeparated`.
* `TauCeti.AlgebraicGeometry.projectiveLineNormalization.valuativeCriterion_existence` and the
  instance `UniversallyClosed (projectiveLineNormalization R u ↘ Spec (.of R))`.
* the instances `LocallyOfFiniteType (projectiveLineNormalization R u ↘ Spec (.of R))`,
  `IsProper (projectiveLineNormalization R u ↘ Spec (.of R))` and, for Noetherian `R`,
  `IsNoetherian (projectiveLineNormalization R u)`, when `A₀` and `A∞` are of finite type over `R`.
* `TauCeti.AlgebraicGeometry.projectiveLineNormalization.finiteType_finiteChart` and
  `TauCeti.AlgebraicGeometry.projectiveLineNormalization.finiteType_infinityChart`: the charts
  are of finite type over `R` when they are finite over `R[u]` and `R[u⁻¹]`.
* the instance `Flat (projectiveLineNormalization R u ↘ Spec (.of R))`, when `A₀` and `A∞` are
  flat over `R`, and the instances making them flat over a Dedekind domain `R` when `B` is
  torsion-free.
* the instance `IsNormalScheme (projectiveLineNormalization R u)`, when `B` is an integrally closed
  domain.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorems II.4.3 and II.4.7 (the
  valuative criteria of separatedness and properness) and Exercise II.2.12 (gluing).
* The Stacks Project, Section 29.54 (Tag 0BAK), relative normalization, and Lemma 29.54.4
  (Tag 035I), its description over affine opens.
* The Stacks Project, Lemma 15.22.11 (Tag 0AUW): over a Dedekind domain, flat means torsion-free.
-/

public section

open CategoryTheory Limits _root_.AlgebraicGeometry Algebra

namespace TauCeti.AlgebraicGeometry.projectiveLineNormalization

universe u

variable (R : Type u) {B : Type u} [CommRing R] [CommRing B] [Algebra R B] (u : Bˣ)

/-- The two structure maps of the charts to `Spec R` agree on the overlap. -/
private theorem specMap_algebraMap_condition :
    Spec.map (CommRingCat.ofHom (finiteChartRestriction R u).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (finiteChart R u))) =
      Spec.map (CommRingCat.ofHom (infinityChartRestriction R u).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (infinityChart R u))) := by
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
    AlgHom.comp_algebraMap]

/-- The structure morphism of `projectiveLineNormalization R u`, read through the canonical
isomorphism with the pushout of the charts, is the morphism glued from the structure maps of the
two charts. -/
private theorem over_eq :
    haveI := isOpenImmersion_specMap_finiteChartRestriction R u
    haveI := isOpenImmersion_specMap_infinityChartRestriction R u
    (projectiveLineNormalization R u ↘ Spec (.of R)) =
      (isPushout R u).isoPushout.hom ≫ pushout.desc _ _ (specMap_algebraMap_condition R u) := by
  have := isOpenImmersion_specMap_finiteChartRestriction R u
  have := isOpenImmersion_specMap_infinityChartRestriction R u
  apply (isPushout R u).hom_ext
  · rw [← Category.assoc, IsPushout.inl_isoPushout_hom, pushout.inl_desc]
    exact ιFinite_over R u
  · rw [← Category.assoc, IsPushout.inr_isoPushout_hom, pushout.inr_desc]
    exact ιInfinity_over R u

/-- A property of morphisms that is local at the source holds for the structure morphism of
`projectiveLineNormalization R u` once it holds for `Spec` of the structure maps of `A₀` and
`A∞`. -/
private theorem over_of_isZariskiLocalAtSource (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtSource P]
    (hfin : P (Spec.map (CommRingCat.ofHom (algebraMap R (finiteChart R u)))))
    (hinf : P (Spec.map (CommRingCat.ofHom (algebraMap R (infinityChart R u))))) :
    P (projectiveLineNormalization R u ↘ Spec (.of R)) := by
  have := isOpenImmersion_specMap_finiteChartRestriction R u
  have := isOpenImmersion_specMap_infinityChartRestriction R u
  rw [over_eq, P.cancel_left_of_respectsIso]
  exact IsZariskiLocalAtSource.pushout_desc _ _ _ _ _ hfin hinf

/-! ### Separatedness -/

/-- The functions on the overlap are generated by those on the two charts: `z ∈ A₀∞` is
`(uⁿ z) · (u⁻¹)ⁿ` with `uⁿ z ∈ A₀`. -/
private theorem lift_surjective :
    Function.Surjective (Algebra.TensorProduct.lift (finiteChartRestriction R u)
      (infinityChartRestriction R u) fun _ _ ↦ .all _ _) := by
  intro z
  obtain ⟨n, hn⟩ := u.exists_isIntegral_adjoin_pow_mul (R := R) z.property
  refine ⟨.tmul R (⟨_, hn⟩ : finiteChart R u) (u⁻¹.integralClosureAdjoinGen R ^ n),
    Subtype.ext ?_⟩
  simp [mul_right_comm _ (z : B), ← mul_pow]

/-- The overlap of the two charts is a closed subscheme of their product over `R`. -/
private theorem isClosedImmersion_lift :
    IsClosedImmersion (pullback.lift _ _ (specMap_algebraMap_condition R u)) := by
  -- Through `Spec A₀ ×_R Spec A∞ ≅ Spec (A₀ ⊗_R A∞)`, the overlap map is `Spec` of the
  -- multiplication `A₀ ⊗_R A∞ → A₀∞`.
  have e : pullback.lift _ _ (specMap_algebraMap_condition R u) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lift (finiteChartRestriction R u)
        (infinityChartRestriction R u) fun _ _ ↦ .all _ _).toRingHom) ≫
        (pullbackSpecIso R _ _).inv := by
    apply pullback.hom_ext
    · simp only [AlgHom.toRingHom_eq_coe, Category.assoc, limit.lift_π, PullbackCone.mk_pt,
        PullbackCone.mk_π_app, pullbackSpecIso_inv_fst, ← Spec.map_comp]
      congr 1
      ext
      simp
    · simp only [AlgHom.toRingHom_eq_coe, Category.assoc, limit.lift_π, PullbackCone.mk_pt,
        PullbackCone.mk_π_app, pullbackSpecIso_inv_snd, ← Spec.map_comp]
      congr 1
      ext
      simp
  rw [e, MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)]
  exact .spec_of_surjective _ (lift_surjective R u)

/-- **The normalized projective line is separated.** By Mathlib's instances, every morphism out
of it, in particular its structure morphism to `Spec R`, is then separated. -/
instance : (projectiveLineNormalization R u).IsSeparated := by
  have := isOpenImmersion_specMap_finiteChartRestriction R u
  have := isOpenImmersion_specMap_infinityChartRestriction R u
  have : IsSeparated (pushout.desc _ _ (specMap_algebraMap_condition R u)) :=
    (IsSeparated.pushout_desc_iff _ _ _ _ _).mpr (isClosedImmersion_lift R u)
  have : IsSeparated (projectiveLineNormalization R u ↘ Spec (.of R)) := by
    rw [over_eq]
    infer_instance
  -- `Spec R` is separated, so separatedness over `R` is absolute separatedness.
  exact ⟨terminal.comp_from (projectiveLineNormalization R u ↘ Spec (.of R)) ▸ inferInstance⟩

/-! ### Universal closedness -/

/-- A point of a scheme `X` over `Spec R`, over the fraction field `K` of a valuation ring `V`,
that factors as `Spec φ` through a chart `Spec (integral closure of R[v] in B)` lying over `Spec R`
extends to a `V`-point as soon as `φ v ∈ V`: then `φ` maps `R[v]` into `V`, and the integral
closure of `R[v]` into the integrally closed ring `V`. -/
private theorem hasLift_of_isInteger {X : Scheme.{u}} [X.Over (Spec (.of R))]
    (S : ValuativeCommSq (X ↘ Spec (.of R))) (v : Bˣ)
    (c : Spec (.of (integralClosure (adjoin R {(v : B)}) B)) ⟶ X)
    (hc : c ≫ (X ↘ Spec (.of R)) = Spec.map (CommRingCat.ofHom (algebraMap R _)))
    (φ : CommRingCat.of (integralClosure (adjoin R {(v : B)}) B) ⟶ .of S.K)
    (hφ : Spec.map φ ≫ c = S.i₁)
    (hv : IsLocalization.IsInteger S.R (φ (v.integralClosureAdjoinGen R))) :
    S.commSq.HasLift := by
  have := (ValuationRing.integers S.R S.K).isIntegrallyClosed
  -- The functions pulled back from `Spec R` go to `V`, through the given `V`-point of `Spec R`.
  obtain ⟨κ, hκ⟩ := Spec.map_surjective S.i₂
  have hR : CommRingCat.ofHom (algebraMap R _) ≫ φ =
      κ ≫ CommRingCat.ofHom (algebraMap S.R S.K) := by
    -- Both sides induce the composite `Spec K ⟶ Spec R` around the valuative square.
    have h : Spec.map φ ≫ c ≫ (X ↘ Spec (.of R)) = S.i₁ ≫ (X ↘ Spec (.of R)) := by
      rw [reassoc_of% hφ]
    rw [← Spec.map_inj]
    simpa [hκ, ← hc, h] using S.commSq.w
  -- `φ` sends `R[v]`, generated by `v` over `R`, into `V`.
  let g := φ.hom.comp (algebraMap (adjoin R {(v : B)}) (integralClosure (adjoin R {(v : B)}) B))
  have hg (b : adjoin R {(v : B)}) : IsLocalization.IsInteger S.R (g b) := by
    obtain ⟨b, hb⟩ := b
    induction hb using Algebra.adjoin_induction with
    | mem y hy =>
      obtain rfl := Set.mem_singleton_iff.mp hy
      have hgen : algebraMap (adjoin R {(v : B)}) (integralClosure (adjoin R {(v : B)}) B)
          ⟨v, subset_adjoin hy⟩ = v.integralClosureAdjoinGen R := by
        rw [← SetLike.coe_eq_coe, Units.coe_integralClosureAdjoinGen]
        rfl
      simpa only [g, RingHom.comp_apply, hgen] using hv
    | algebraMap r => exact ⟨κ r, congr($hR r).symm⟩
    | add y w hy hw hy' hw' =>
      rw [← AddMemClass.mk_add_mk (hx := hy) (hy := hw), map_add]
      exact add_mem hy' hw'
    | mul y w hy hw hy' hw' =>
      rw [← MulMemClass.mk_mul_mk (hx := hy) (hy := hw), map_mul]
      exact mul_mem hy' hw'
  let g' := g.codRestrictOfInjective (algebraMap S.R S.K) (IsFractionRing.injective S.R S.K) hg
  refine S.hasLift_of_specMap_comp c φ hφ fun a ↦ IsIntegrallyClosed.isIntegral_iff.mp <|
    (integralClosure.isIntegral a).map_of_comp_eq g' φ.hom ?_
  ext b
  exact g.codRestrictOfInjective_comp_apply _ _ hg b

/-- Moving a point between two charts through their overlap: let `Spec A₁₂` be the overlap of
charts `Spec A₁` and `Spec A₂` of `X`, where `A₁ → A₁₂` is the localization away from `s`, and let
`s' ∈ A₂` restrict to the inverse of `s`. A `K`-point `Spec φ` of the first chart with `φ s ≠ 0`
lies in the overlap, so it is a `K`-point `Spec ψ` of the second chart, and `ψ s' = (φ s)⁻¹`. -/
private theorem exists_specMap_comp_eq {X : Scheme.{u}} {A₁ A₂ A₁₂ : CommRingCat.{u}}
    (r₁ : A₁ ⟶ A₁₂) (r₂ : A₂ ⟶ A₁₂) (c₁ : Spec A₁ ⟶ X) (c₂ : Spec A₂ ⟶ X)
    (w : Spec.map r₁ ≫ c₁ = Spec.map r₂ ≫ c₂) (s : A₁) (s' : A₂)
    (hloc : letI := r₁.hom.toAlgebra; IsLocalization.Away s A₁₂) (hss' : r₁ s * r₂ s' = 1)
    {K : Type u} [Field K] (φ : A₁ ⟶ .of K) (hφ : φ s ≠ 0) :
    ∃ ψ : A₂ ⟶ .of K, Spec.map ψ ≫ c₂ = Spec.map φ ≫ c₁ ∧ ψ s' = (φ s)⁻¹ := by
  let := r₁.hom.toAlgebra
  -- `φ` extends to the overlap, the localization of `A₁` away from `s`.
  have hu : IsUnit (φ s) := isUnit_iff_ne_zero.mpr hφ
  let l := IsLocalization.Away.lift s (S := A₁₂) (g := φ.hom) hu
  have hl : r₁ ≫ CommRingCat.ofHom l = φ :=
    CommRingCat.hom_ext (IsLocalization.Away.lift_comp s hu)
  have hls : l (r₂ s') * φ s = 1 := by
    rw [← IsLocalization.Away.lift_eq (S := A₁₂) s hu s, ← map_mul, mul_comm]
    exact (congrArg l hss').trans (map_one l)
  refine ⟨r₂ ≫ CommRingCat.ofHom l, ?_, eq_inv_of_mul_eq_one_left hls⟩
  rw [Spec.map_comp_assoc, ← w, ← Spec.map_comp_assoc, hl]

/-- **The normalized projective line satisfies the existence part of the valuative criterion**
over `Spec R`: for a valuation ring `V` with fraction field `K`, every `K`-point of
`projectiveLineNormalization R u` over a `V`-point of `Spec R` extends to a `V`-point. -/
theorem valuativeCriterion_existence :
    ValuativeCriterion.Existence (projectiveLineNormalization R u ↘ Spec (.of R)) := by
  intro S
  -- `Spec K` is a single point, so the `K`-point factors through any chart containing its image.
  obtain ⟨q⟩ : Nonempty (Spec (.of S.K)) := inferInstanceAs (Nonempty (PrimeSpectrum S.K))
  have hsub {Y : Scheme.{u}} (ι : Y ⟶ projectiveLineNormalization R u)
      (h : S.i₁ q ∈ Set.range ι) : Set.range S.i₁ ⊆ Set.range ι := by
    rintro _ ⟨q', rfl⟩
    rwa [Subsingleton.elim (α := PrimeSpectrum S.K) q' q]
  -- `u` on the finite chart and `u⁻¹` on the chart at infinity are inverse on the overlap.
  have huu : finiteChartRestriction R u (u.integralClosureAdjoinGen R) *
      infinityChartRestriction R u (u⁻¹.integralClosureAdjoinGen R) = 1 :=
    Subtype.ext (by simp)
  rcases (Set.ext_iff.mp (range_ιFinite_union_range_ιInfinity R u) (S.i₁ q)).mpr trivial with
    hq | hq
  · let φ := Spec.preimage (IsOpenImmersion.lift (ιFinite R u) S.i₁ (hsub _ hq))
    have hφ : Spec.map φ ≫ ιFinite R u = S.i₁ := by
      simp only [φ, Spec.map_preimage, IsOpenImmersion.lift_fac]
    by_cases hV : IsLocalization.IsInteger S.R (φ (u.integralClosureAdjoinGen R))
    · exact hasLift_of_isInteger R S u _ (ιFinite_over R u) φ hφ hV
    -- Otherwise `φ u` is nonzero with inverse in `V`, and the point lies on the chart at infinity.
    have h0 : φ (u.integralClosureAdjoinGen R) ≠ 0 := fun h ↦ hV (h ▸ IsLocalization.isInteger_zero)
    obtain ⟨ψ, hψ, hψu⟩ := exists_specMap_comp_eq _ _ _ _ (condition R u) _ _
      (isLocalization_away_finiteChartRestriction R u) huu φ h0
    refine hasLift_of_isInteger R S u⁻¹ _ (ιInfinity_over R u) ψ (hψ.trans hφ) ?_
    exact hψu ▸ (ValuationRing.isInteger_or_isInteger S.R (φ _)).resolve_left hV
  · let ψ := Spec.preimage (IsOpenImmersion.lift (ιInfinity R u) S.i₁ (hsub _ hq))
    have hψ : Spec.map ψ ≫ ιInfinity R u = S.i₁ := by
      simp only [ψ, Spec.map_preimage, IsOpenImmersion.lift_fac]
    by_cases hV : IsLocalization.IsInteger S.R (ψ (u⁻¹.integralClosureAdjoinGen R))
    · exact hasLift_of_isInteger R S u⁻¹ _ (ιInfinity_over R u) ψ hψ hV
    -- Otherwise `ψ u⁻¹` is nonzero with inverse in `V`, and the point lies on the finite chart.
    have h0 : ψ (u⁻¹.integralClosureAdjoinGen R) ≠ 0 :=
      fun h ↦ hV (h ▸ IsLocalization.isInteger_zero)
    obtain ⟨φ, hφ, hφu⟩ := exists_specMap_comp_eq _ _ _ _ (condition R u).symm _ _
      (isLocalization_away_infinityChartRestriction R u) (by rw [mul_comm]; exact huu) ψ h0
    refine hasLift_of_isInteger R S u _ (ιFinite_over R u) φ (hφ.trans hψ) ?_
    exact hφu ▸ (ValuationRing.isInteger_or_isInteger S.R (ψ _)).resolve_left hV

/-- **The normalized projective line is universally closed over `Spec R`**, by the valuative
criterion: it is quasi-compact, being covered by two affine charts. -/
instance : UniversallyClosed (projectiveLineNormalization R u ↘ Spec (.of R)) :=
  UniversallyClosed.of_valuativeCriterion _ (valuativeCriterion_existence R u)

/-! ### Finite type and properness -/

/-- **The normalized projective line is locally of finite type over `Spec R`** when both chart
rings `A₀` and `A∞` are finitely generated `R`-algebras. -/
instance [FiniteType R (finiteChart R u)] [FiniteType R (infinityChart R u)] :
    LocallyOfFiniteType (projectiveLineNormalization R u ↘ Spec (.of R)) := by
  -- Instance search does not find that `LocallyOfFiniteType` is local at the source, so the
  -- instance coming from its ring-hom property is supplied by hand.
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
  exact over_of_isZariskiLocalAtSource R u _
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance))
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance))

/-- **The normalized projective line is proper over `Spec R`** when both chart rings `A₀` and `A∞`
are finitely generated `R`-algebras: it is separated and universally closed in general. -/
instance [FiniteType R (finiteChart R u)] [FiniteType R (infinityChart R u)] :
    IsProper (projectiveLineNormalization R u ↘ Spec (.of R)) :=
  { }

/-- If the normalization is finite over the finite chart `Spec R[u]` of `ℙ¹_R`, that is, `A₀` is a
finite `R[u]`-module, then `A₀` is a finitely generated `R`-algebra. -/
theorem finiteType_finiteChart [Module.Finite (adjoin R {(u : B)}) (finiteChart R u)] :
    FiniteType R (finiteChart R u) :=
  .trans (S := adjoin R {(u : B)}) inferInstance inferInstance

/-- If the normalization is finite over the chart `Spec R[u⁻¹]` at infinity of `ℙ¹_R`, that is,
`A∞` is a finite `R[u⁻¹]`-module, then `A∞` is a finitely generated `R`-algebra. -/
theorem finiteType_infinityChart
    [Module.Finite (adjoin R {((u⁻¹ : Bˣ) : B)}) (infinityChart R u)] :
    FiniteType R (infinityChart R u) :=
  .trans (S := adjoin R {((u⁻¹ : Bˣ) : B)}) inferInstance inferInstance

/-- **The normalized projective line is a Noetherian scheme** when `R` is Noetherian and both chart
rings `A₀` and `A∞` are finitely generated `R`-algebras. -/
instance [IsNoetherianRing R] [FiniteType R (finiteChart R u)] [FiniteType R (infinityChart R u)] :
    IsNoetherian (projectiveLineNormalization R u) where
  toIsLocallyNoetherian :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveLineNormalization R u ↘ Spec (.of R))

/-! ### Normality -/

/-- **The normalized projective line is a normal scheme** when `B` is an integrally closed domain,
for instance a field: its chart rings `A₀` and `A∞` are integrally closed in `B`, hence integrally
closed domains. -/
instance [IsDomain B] [IsIntegrallyClosed B] : IsNormalScheme (projectiveLineNormalization R u) :=
  have : IsIntegrallyClosed (finiteChart R u) :=
    .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ B
  have : IsIntegrallyClosed (infinityChart R u) :=
    .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ B
  .of_forall_exists_isOpenImmersion fun x ↦ by
    rcases (Set.ext_iff.mp (range_ιFinite_union_range_ιInfinity R u) x).mpr trivial with hx | hx
    · exact ⟨_, ιFinite R u, inferInstance, isNormalScheme_Spec _, hx⟩
    · exact ⟨_, ιInfinity R u, inferInstance, isNormalScheme_Spec _, hx⟩

/-! ### Flatness -/

/-- Over a Dedekind domain `R`, the chart ring `A₀` is a flat `R`-module when `B` is a
torsion-free `R`-module: `A₀` is torsion-free, being contained in `B`. -/
instance [IsDedekindDomain R] [Module.IsTorsionFree R B] : Module.Flat R (finiteChart R u) :=
  have : Module.IsTorsionFree R (finiteChart R u) :=
    Subtype.val_injective.moduleIsTorsionFree _ fun _ _ ↦ rfl
  inferInstance

/-- Over a Dedekind domain `R`, the chart ring `A∞` is a flat `R`-module when `B` is a
torsion-free `R`-module: `A∞` is torsion-free, being contained in `B`. -/
instance [IsDedekindDomain R] [Module.IsTorsionFree R B] : Module.Flat R (infinityChart R u) :=
  have : Module.IsTorsionFree R (infinityChart R u) :=
    Subtype.val_injective.moduleIsTorsionFree _ fun _ _ ↦ rfl
  inferInstance

/-- **The normalized projective line is flat over `Spec R`** when both chart rings `A₀` and `A∞`
are flat `R`-modules, for instance when `R` is a Dedekind domain and `B` a torsion-free
`R`-module. -/
instance [Module.Flat R (finiteChart R u)] [Module.Flat R (infinityChart R u)] :
    Flat (projectiveLineNormalization R u ↘ Spec (.of R)) :=
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat)
  over_of_isZariskiLocalAtSource R u _
    (Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance))
    (Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance))

end TauCeti.AlgebraicGeometry.projectiveLineNormalization
