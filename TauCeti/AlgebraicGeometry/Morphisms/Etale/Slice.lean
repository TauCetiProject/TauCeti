/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Etale.Basic
import TauCeti.AlgebraicGeometry.AffineSpace.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Coordinates
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Differentials
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift
import TauCeti.RingTheory.Etale.Coordinates.Basic
import TauCeti.RingTheory.Etale.Coordinates.InSet
import TauCeti.RingTheory.Etale.PolynomialPoint

/-!
# Étale slices of a smooth morphism

Let `t : R ⟶ U` and `s : R ⟶ V` be morphisms of schemes such that `t` is smooth and the morphism
`(t, s) : R ⟶ U × V` is unramified. This file shows that near every point of `R` one can cut `V`
down to an étale slice: there is a morphism `W ⟶ V` such that an open part of `R ×_V W` is étale
over `U` and contains a point with the same image in `U` as the given point
(`AlgebraicGeometry.exists_etale_slice`).

For the groupoid `R = U ×_𝒳 U` of a smooth atlas `U ⟶ 𝒳` of an algebraic stack, the hypothesis on
`(t, s)` says that the diagonal of `𝒳` is unramified, and the slices `W ⟶ U` are what one needs to
replace the smooth atlas by an étale one.

The construction is local. Choose affine opens `U₀ ⊆ U` and `V₀ ⊆ V` around the images of the given
point, and an affine open `R₀ ⊆ R` around the point that maps into both. The differentials of the
functions on `V₀` generate `Ω[R₀⁄U₀]`, so étale coordinates of `R₀` over `U₀` near the point can be
chosen among these functions. So a neighbourhood of the point in `R₀` is étale over affine space
`𝔸ⁿ_U`, by a morphism whose coordinates come from `x : V₀ ⟶ 𝔸ⁿ_ℤ`. An étale `ℤ`-scheme `E` with a
morphism `E ⟶ 𝔸ⁿ_ℤ` through a suitable point then gives the slice `W = V₀ ×_{𝔸ⁿ} E ⟶ V₀ ⟶ V`: the
open part of `R ×_V W` lying over the coordinate neighbourhood is étale over `U × E`, so over `U`.
Since `E` is étale over `ℤ`, no assumption on the residue fields of `U` is needed.

## Main results

* `AlgebraicGeometry.AffineSpace.exists_etale_homOfVector_mem`: every nonempty open subset of `𝔸ⁿ_U`
  contains field-valued points whose coordinates come from an étale `ℤ`-algebra, over the image in
  `U` of any of its points.
* `AlgebraicGeometry.exists_etale_pullback_fst_comp_of_etale_homOfVector`: étale slices when étale
  coordinates are given.
* `AlgebraicGeometry.exists_etale_slice`: étale slices of a smooth morphism.
* `AlgebraicGeometry.exists_etale_slice_surjective`: a disjoint union of étale slices through all
  points.

## References

* [Stacks Project, Theorem 101.21.6](https://stacks.math.columbia.edu/tag/06N3): an algebraic stack
  is Deligne-Mumford if and only if its diagonal is unramified.
  `AlgebraicGeometry.exists_etale_slice` is the scheme-theoretic input to the implication from an
  unramified diagonal to an étale atlas.
* G. Laumon, L. Moret-Bailly, *Champs algébriques*, Théorème 8.1, and M. Olsson, *Algebraic Spaces
  and Stacks*, Theorem 8.3.3, prove the same criterion. The proof here follows their plan: functions
  whose differentials form a basis of the relative differentials at a point are étale coordinates
  near it, and the atlas is sliced by pulling back along a morphism to affine space. Here that
  morphism comes from an étale `ℤ`-scheme, with coordinates that are roots of unity.
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

open AffineSpace

/-- Let `O` be an open subset of the affine space `𝔸(n; U)` that contains a point over `u : U`.
There are an étale `ℤ`-algebra `E` with elements `eᵢ`, a field-valued point `k : Spec K ⟶ U` at `u`
and a homomorphism `χ : E → K` such that `O` contains the point over `k` with coordinates `χ eᵢ`. -/
theorem AffineSpace.exists_etale_homOfVector_mem {n : Type u} {U : Scheme.{u}}
    (O : 𝔸(n; U).Opens) {z : 𝔸(n; U)} (hz : z ∈ O) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra.Etale ℤ E) (e : n → E)
      (K : Type u) (_ : Field K) (k : Spec (.of K) ⟶ U) (χ : E →+* K) (y : Spec (.of K)),
      k y = (𝔸(n; U) ↘ U) z ∧
        homOfVector k (fun i ↦ (Scheme.ΓSpecIso (.of K)).inv (χ (e i))) y ∈ O := by
  let u := (𝔸(n; U) ↘ U) z
  let K := AlgebraicClosure (U.residueField u)
  let k : Spec (.of K) ⟶ U :=
    Spec.map (CommRingCat.ofHom (algebraMap (U.residueField u) K)) ≫ U.fromSpecResidueField u
  have hk (y) : k y = u := by
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  -- The preimage of `O` in `Spec K[Xᵢ]` is not empty, so it contains some `D(P)` with `P ≠ 0`.
  obtain ⟨z', hz', -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_map (n := n) k) z
    (IsLocalRing.closedPoint K) (hk _).symm
  have hO' : (SpecIso n (.of K)).hom z' ∈ ((SpecIso n (.of K)).inv ≫ map n k) ⁻¹ᵁ O := by
    rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
    exact hz' ▸ hz
  obtain ⟨_, ⟨_, ⟨P, rfl⟩, rfl⟩, hP, hPO⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hO' (Opens.isOpen _)
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hP (zero_mem _)
  let : Algebra (ULift.{u} ℤ) K := ULift.algebra' ℤ K
  obtain ⟨E, _, _, _, e, χ, hχ⟩ := MvPolynomial.exists_etale_eval_ne_zero (ULift.{u} ℤ) hP0
  have : Algebra.Etale ℤ (ULift.{u} ℤ) := .of_equiv ULift.algEquiv.symm
  have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ULift.{u} ℤ) (A := E) (RingHom.ext_int _ _)
  have : Algebra.Etale ℤ E := .comp ℤ (ULift.{u} ℤ) E
  let p : Spec (.of K) := IsLocalRing.closedPoint K
  refine ⟨E, _, inferInstance, e, K, _, k, χ, p, hk _, ?_⟩
  have h : Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := K) (χ ∘ e)).toRingHom) ≫
      (SpecIso n (.of K)).inv ≫ map n k =
        homOfVector k (fun i ↦ (Scheme.ΓSpecIso (.of K)).inv (χ (e i))) := by
    rw [← Category.assoc, ← homOfAlgebra_def, homOfAlgebra_eq_homOfVector, homOfVector_map,
      homOfVector_inj]
    exact ⟨by simp, rfl⟩
  have hy : Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := K) (χ ∘ e)).toRingHom) p ∈
      ((SpecIso n (.of K)).inv ≫ map n k) ⁻¹ᵁ O := by
    refine hPO ((PrimeSpectrum.mem_basicOpen P _).2 ?_)
    rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    simpa [p, IsLocalRing.closedPoint] using hχ
  rwa [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, h] at hy

/-- **Étale slices in coordinates.** Let `b : B ⟶ U` be a morphism of schemes and `x : B ⟶ 𝔸ⁿ_ℤ`
finitely many functions on `B` which are étale coordinates of `B` over `U`. For every point `r` of
`B` there is a morphism `e : E ⟶ 𝔸ⁿ_ℤ`, locally of finite presentation, such that the slice
`B ×_{𝔸ⁿ} E` is étale over `U` and has a point over `b r`. -/
theorem exists_etale_pullback_fst_comp_of_etale_homOfVector {n : Type u} [Finite n]
    {B U : Scheme.{u}} (b : B ⟶ U) (x : n → Γ(B, ⊤)) [Etale (homOfVector b x)] (r : B) :
    ∃ (E : Scheme.{u}) (e : E ⟶ Spec (.of (MvPolynomial n (ULift.{u} ℤ)))),
      LocallyOfFinitePresentation e ∧
      Etale (pullback.fst ((toSpecMvPolyIntEquiv n).symm x) e ≫ b) ∧
      ∃ q : ↥(pullback ((toSpecMvPolyIntEquiv n).symm x) e),
        (pullback.fst ((toSpecMvPolyIntEquiv n).symm x) e ≫ b) q = b r := by
  obtain ⟨E, _, _, e, K, _, k, χ, y, hky, c, hc⟩ := exists_etale_homOfVector_mem
    ⟨Set.range (homOfVector b x), (homOfVector b x).isOpenMap.isOpen_range⟩ ⟨r, rfl⟩
  let ε : Spec (.of E) ⟶ Spec (.of (MvPolynomial n (ULift.{u} ℤ))) := (toSpecMvPolyIntEquiv n).symm
    fun i ↦ (Scheme.ΓSpecIso (.of E)).inv (e i)
  have : Etale (terminal.from (Spec (.of E))) := (etale_terminal_from_Spec_iff _).2 ‹_›
  have : LocallyOfFinitePresentation (ε ≫ terminal.from _) := by
    rw [terminal.comp_from]
    infer_instance
  have : Algebra.FinitePresentation ℤ (ULift.{u} ℤ) := .equiv ULift.algEquiv.symm
  have : LocallyOfFinitePresentation (terminal.from (Spec (.of (MvPolynomial n (ULift.{u} ℤ))))) :=
    (CommRingCat.locallyOfFinitePresentation_terminal_from_Spec_iff _).2
      (.trans ℤ (ULift.{u} ℤ) (MvPolynomial n (ULift.{u} ℤ)))
  -- `B ×_{𝔸ⁿ} E` is the base change of `B ⟶ 𝔸(n; U)` along `U × E ⟶ 𝔸(n; U)`.
  have hQ := isPullback_homOfVector (f := b)
    (IsPullback.of_hasPullback ((toSpecMvPolyIntEquiv n).symm x) ε)
  have hb : pullback.lift (pullback.fst ((toSpecMvPolyIntEquiv n).symm x) ε ≫ b) (pullback.snd _ _)
      (terminal.hom_ext _ _) ≫ pullback.fst (terminal.from U) (terminal.from (Spec (.of E))) =
        pullback.fst ((toSpecMvPolyIntEquiv n).symm x) ε ≫ b := pullback.lift_fst _ _ _
  refine ⟨_, ε, locallyOfFinitePresentation_of_comp ε (terminal.from _), ?_, ?_⟩
  · have := MorphismProperty.of_isPullback (P := @Etale) hQ ‹Etale (homOfVector b x)›
    rw [← hb]
    infer_instance
  · let m : Spec (.of K) ⟶ pullback (terminal.from U) (terminal.from (Spec (.of E))) :=
      pullback.lift k (Spec.map (CommRingCat.ofHom χ)) (terminal.hom_ext _ _)
    have hm : m ≫ homOfVector (pullback.fst _ _) (toSpecMvPolyIntEquiv n (pullback.snd _ _ ≫ ε)) =
        homOfVector k (fun i ↦ (Scheme.ΓSpecIso (.of K)).inv (χ (e i))) := by
      rw [pullbackLift_comp_homOfVector, specMap_comp_toSpecMvPolyIntEquiv_symm,
        Equiv.apply_symm_apply, ConcreteCategory.hom_ofHom]
    obtain ⟨q, -, hq⟩ := Scheme.exists_preimage_of_isPullback hQ c (m y)
      (hc.trans congr($hm y).symm)
    refine ⟨q, ?_⟩
    rw [← hb, Scheme.Hom.comp_apply, hq, ← Scheme.Hom.comp_apply, pullback.lift_fst, hky,
      ← Scheme.Hom.comp_apply, homOfVector_over]

/-- The existence of étale slices in charts: `Spec B`, `Spec A` and `Spec C` are compatible affine
open charts of `R`, `U` and `V`, and the slice is found at a point `q` of the chart `Spec B`. -/
private theorem exists_etale_slice_of_charts {R U V : Scheme.{u}} {A B C : Type u} [CommRing A]
    [CommRing B] [CommRing C] [Algebra A B] [Algebra C B] [Algebra.Smooth A B]
    (t : R ⟶ U) (s : R ⟶ V) [FormallyUnramified (prod.lift t s)]
    (ι : Spec (.of B) ⟶ R) (a : Spec (.of A) ⟶ U) (c : Spec (.of C) ⟶ V) [IsOpenImmersion ι]
    [IsOpenImmersion a] [IsOpenImmersion c]
    (ha : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ a = ι ≫ t)
    (hc : Spec.map (CommRingCat.ofHom (algebraMap C B)) ≫ c = ι ≫ s) (q : Spec (.of B)) :
    ∃ (W : Scheme.{u}) (i : W ⟶ V) (L : Scheme.{u}) (j : L ⟶ pullback s i),
      LocallyOfFinitePresentation i ∧ IsOpenImmersion j ∧
        Etale (j ≫ pullback.fst s i ≫ t) ∧
          ∃ l : L, (j ≫ pullback.fst s i ≫ t) l = (ι ≫ t) q := by
  have : FormallyUnramified (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ a)
      (Spec.map (CommRingCat.ofHom (algebraMap C B)) ≫ c)) := by
    rw [ha, hc, ← prod.comp_lift]
    exact MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance inferInstance
  have : (PrimeSpectrum.asIdeal q).IsPrime := PrimeSpectrum.isPrime q
  obtain ⟨n, x, f, hx, hf, hxf⟩ := Algebra.exists_etale_aeval_away_of_span_D_image_eq_top
    (FormallyUnramified.span_D_image_range_algebraMap_eq_top a c) (PrimeSpectrum.asIdeal q)
  choose y hy using hx
  obtain rfl : (fun i ↦ algebraMap C B (y i)) = x := funext hy
  let T := Localization.Away f
  let ι' : Spec (.of T) ⟶ R := Spec.map (CommRingCat.ofHom (algebraMap B T)) ≫ ι
  have hι' : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B T))) := inferInstance
  obtain ⟨q', hq'⟩ : ∃ q', Spec.map (CommRingCat.ofHom (algebraMap B T)) q' = q := by
    obtain ⟨q', hq'⟩ : q ∈ Set.range (PrimeSpectrum.comap (algebraMap B T)) := by
      rw [PrimeSpectrum.localization_away_comap_range T f]
      exact (PrimeSpectrum.mem_basicOpen f q).2 hf
    exact ⟨q', (Spec.map_apply (CommRingCat.ofHom (algebraMap B T)) q').trans hq'⟩
  -- The functions `yᵢ` on `Spec C` are étale coordinates of `Spec T` over `U`.
  let v : ULift.{u} (Fin n) → Γ(Spec (.of T), ⊤) := fun i ↦
    (Scheme.ΓSpecIso (.of T)).inv (CommRingCat.ofHom (algebraMap C T) (y i.down))
  have hv : Etale (homOfVector (ι' ≫ t) v) := by
    have h := AffineSpace.etale_homOfVector_of_etale_aeval
      (RingHom.Etale.aeval_comp_equiv hxf Equiv.ulift) a
    have hv' : (Scheme.ΓSpecIso (.of T)).inv ∘ (algebraMap B T ∘ fun i ↦ algebraMap C B (y i)) ∘
        Equiv.ulift = v := by
      funext i
      simp only [v, Function.comp_apply, Equiv.ulift_apply, CommRingCat.hom_ofHom,
        IsScalarTower.algebraMap_apply C B T]
    rwa [hv', IsScalarTower.algebraMap_eq A B T, CommRingCat.ofHom_comp, Spec.map_comp,
      Category.assoc, ha, ← Category.assoc] at h
  have h := exists_etale_pullback_fst_comp_of_etale_homOfVector (ι' ≫ t) v q'
  -- The morphism `Spec T ⟶ 𝔸ⁿ_ℤ` given by the `yᵢ` factors through `Spec C`.
  let σ : Spec (.of T) ⟶ Spec (.of C) := Spec.map (CommRingCat.ofHom (algebraMap C T))
  have hσ : (toSpecMvPolyIntEquiv _).symm v = σ ≫ (toSpecMvPolyIntEquiv _).symm
      fun i ↦ (Scheme.ΓSpecIso (.of C)).inv (y i.down) := by
    simp only [v, σ, specMap_comp_toSpecMvPolyIntEquiv_symm]
  rw [hσ] at h
  obtain ⟨E, e, _, hE, l, hl⟩ := h
  have hs : ι' ≫ s = σ ≫ c := by
    simp [ι', σ, ← hc, IsScalarTower.algebraMap_eq C B T]
  have hL := IsPullback.pullbackLift_fst_comp_of_mono hs
    ((toSpecMvPolyIntEquiv _).symm fun i ↦ (Scheme.ΓSpecIso (.of C)).inv (y i.down)) e
  have hj := hL.w
  refine ⟨_, _, _, _, inferInstance, MorphismProperty.of_isPullback hL.flip inferInstance, ?_, l,
    ?_⟩
  · rwa [reassoc_of% hj]
  · rw [reassoc_of% hj]
    exact hl.trans (by simp [ι', ← hq'])

/-- **Étale slices.** Let `t : R ⟶ U` and `s : R ⟶ V` be morphisms of schemes such that `t` is
smooth and `(t, s) : R ⟶ U × V` is unramified. For every point `r` of `R` there is a morphism `i : W
⟶ V`, locally of finite presentation, and an open subscheme `L` of the slice `R ×_V W` which is
étale over `U` and has a point over `t r`. -/
theorem exists_etale_slice {R U V : Scheme.{u}} (t : R ⟶ U) (s : R ⟶ V) [Smooth t]
    [FormallyUnramified (prod.lift t s)] (r : R) :
    ∃ (W : Scheme.{u}) (i : W ⟶ V) (L : Scheme.{u}) (j : L ⟶ pullback s i),
      LocallyOfFinitePresentation i ∧ IsOpenImmersion j ∧
        Etale (j ≫ pullback.fst s i ≫ t) ∧ ∃ l : L, (j ≫ pullback.fst s i ≫ t) l = t r := by
  obtain ⟨U₀, hU, hrU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (t r))
  obtain ⟨V₀, hV, hrV, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (s r))
  obtain ⟨R₀, hR, hrR, hR₀⟩ := exists_isAffineOpen_mem_and_subset
    (x := r) (U := t ⁻¹ᵁ U₀ ⊓ s ⁻¹ᵁ V₀) ⟨hrU, hrV⟩
  let f := t.appLE U₀ R₀ (hR₀.trans inf_le_left)
  let g := s.appLE V₀ R₀ (hR₀.trans inf_le_right)
  have hf : Spec.map f ≫ hU.fromSpec = hR.fromSpec ≫ t := hU.SpecMap_appLE_fromSpec t hR _
  have hg : Spec.map g ≫ hV.fromSpec = hR.fromSpec ≫ s := hV.SpecMap_appLE_fromSpec s hR _
  have hfs : f.hom.Smooth := HasRingHomProperty.appLE (P := @Smooth) t inferInstance ⟨U₀, hU⟩
    ⟨R₀, hR⟩ _
  obtain ⟨q, rfl⟩ : r ∈ Set.range hR.fromSpec := by rwa [hR.range_fromSpec]
  algebraize [f.hom, g.hom]
  exact exists_etale_slice_of_charts t s hR.fromSpec hU.fromSpec hV.fromSpec hf hg q

/-- The slice `W ⟶ V` in `exists_etale_slice` can be replaced by the open image of `L` in it, if
`s` is universally open. -/
private theorem exists_etale_slice_surjective_snd {R U V : Scheme.{u}} (t : R ⟶ U) (s : R ⟶ V)
    [Smooth t] [UniversallyOpen s] [FormallyUnramified (prod.lift t s)] (r : R) :
    ∃ (W : Scheme.{u}) (i : W ⟶ V) (L : Scheme.{u}) (j : L ⟶ pullback s i),
      LocallyOfFinitePresentation i ∧ IsOpenImmersion j ∧ Surjective (j ≫ pullback.snd s i) ∧
        Etale (j ≫ pullback.fst s i ≫ t) ∧ ∃ l : L, (j ≫ pullback.fst s i ≫ t) l = t r := by
  obtain ⟨W, i, L, j, _, _, hE, l, hl⟩ := exists_etale_slice t s r
  let O : W.Opens := ⟨Set.range (j ≫ pullback.snd s i),
    (j ≫ pullback.snd s i).isOpenMap.isOpen_range⟩
  have hO : Set.range (j ≫ pullback.snd s i) ⊆ Set.range O.ι := by
    rw [Scheme.Opens.range_ι, Opens.coe_mk]
  let p : L ⟶ O := IsOpenImmersion.lift O.ι (j ≫ pullback.snd s i) hO
  have hp : p ≫ O.ι = j ≫ pullback.snd s i := IsOpenImmersion.lift_fac _ _ _
  let j' : L ⟶ pullback s (O.ι ≫ i) :=
    pullback.lift (j ≫ pullback.fst s i) p <| by
      rw [reassoc_of% hp, Category.assoc, pullback.condition]
  have hj' : j' ≫ pullback.map s (O.ι ≫ i) s i (𝟙 _) O.ι (𝟙 _) (by simp) (by simp) = j := by
    apply pullback.hom_ext <;> simp [j', hp]
  have hfst : j' ≫ pullback.fst s (O.ι ≫ i) ≫ t = j ≫ pullback.fst s i ≫ t := by
    simp [j']
  have : IsOpenImmersion (j' ≫
      pullback.map s (O.ι ≫ i) s i (𝟙 _) O.ι (𝟙 _) (by simp) (by simp)) := by rwa [hj']
  refine ⟨O, O.ι ≫ i, L, j', inferInstance,
    .of_comp j' (pullback.map s (O.ι ≫ i) s i (𝟙 _) O.ι (𝟙 _) _ _), ?_, by rwa [hfst], l,
    by rw [hfst, hl]⟩
  rw [pullback.lift_snd]
  refine ⟨Scheme.Opens.forall_toScheme.2 fun x ⟨y, hy⟩ ↦ ⟨y, O.ι.injective ?_⟩⟩
  rw [← Scheme.Hom.comp_apply, hp, hy, Scheme.Opens.ι_apply]

/-- **Étale slices through all points.** Let `t : R ⟶ U` and `s : R ⟶ V` be morphisms of schemes
such that `t` is smooth, `s` is universally open and `(t, s) : R ⟶ U × V` is unramified. There are a
morphism `i : W ⟶ V`, locally of finite presentation, and a scheme `L` étale over the slice
`R ×_V W` such that `L` is surjective over `W` and étale over `U`, with the same image in `U` as
`R`. -/
theorem exists_etale_slice_surjective {R U V : Scheme.{u}} (t : R ⟶ U) (s : R ⟶ V) [Smooth t]
    [UniversallyOpen s] [FormallyUnramified (prod.lift t s)] :
    ∃ (W : Scheme.{u}) (i : W ⟶ V) (L : Scheme.{u}) (j : L ⟶ pullback s i),
      LocallyOfFinitePresentation i ∧ Etale j ∧ Surjective (j ≫ pullback.snd s i) ∧
        Etale (j ≫ pullback.fst s i ≫ t) ∧
          Set.range (j ≫ pullback.fst s i ≫ t) = Set.range t := by
  choose W i L j hi hj hs hE l hl using exists_etale_slice_surjective_snd t s
  let J (r : R) : L r ⟶ pullback s (Sigma.desc i) :=
    j r ≫ pullback.map s (i r) s (Sigma.desc i) (𝟙 _) (Sigma.ι W r) (𝟙 _) (by simp) (by simp)
  have (r : R) : IsOpenImmersion (J r) := inferInstance
  have hfst (r : R) : Sigma.ι L r ≫ Sigma.desc J ≫ pullback.fst s (Sigma.desc i) ≫ t =
      j r ≫ pullback.fst s (i r) ≫ t := by simp [J]
  have hsnd (r : R) : Sigma.ι L r ≫ Sigma.desc J ≫ pullback.snd s (Sigma.desc i) =
      (j r ≫ pullback.snd s (i r)) ≫ Sigma.ι W r := by simp [J]
  let _ := HasRingHomProperty.instIsZariskiLocalAtSource
    (P := (@Etale : MorphismProperty Scheme.{u})) (Q := @RingHom.Etale)
  let _ := HasRingHomProperty.instIsZariskiLocalAtSource
    (P := (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}))
    (Q := @RingHom.FinitePresentation)
  refine ⟨∐ W, Sigma.desc i, ∐ L, Sigma.desc J, IsZariskiLocalAtSource.sigmaDesc hi,
    IsZariskiLocalAtSource.sigmaDesc fun r ↦ inferInstance, ⟨fun x ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨r, x, rfl⟩ := (sigmaOpenCover W).exists_eq x
    obtain ⟨y, rfl⟩ := (hs r).surj x
    exact ⟨Sigma.ι L r y, congr($(hsnd r) y)⟩
  · have : Sigma.desc J ≫ pullback.fst s (Sigma.desc i) ≫ t =
        Sigma.desc fun r ↦ j r ≫ pullback.fst s (i r) ≫ t :=
      Sigma.hom_ext _ _ fun r ↦ by rw [hfst, Sigma.ι_comp_desc]
    rw [this]
    exact IsZariskiLocalAtSource.sigmaDesc hE
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨(Sigma.desc J ≫ pullback.fst s (Sigma.desc i)) x, by simp⟩
    · rintro _ ⟨r, rfl⟩
      exact ⟨Sigma.ι L r (l r), congr($(hfst r) (l r)).trans (hl r)⟩

end AlgebraicGeometry
