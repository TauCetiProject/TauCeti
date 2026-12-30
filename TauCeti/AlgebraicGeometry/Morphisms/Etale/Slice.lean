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
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import TauCeti.RingTheory.Etale.Coordinates
import TauCeti.RingTheory.Etale.CoordinatesInSet
import TauCeti.RingTheory.Etale.PolynomialPoint
import TauCeti.RingTheory.Kaehler.BaseChange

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

The étale coordinates of `R` over `U` can be chosen among the functions on `V`, since the
differentials of these generate `Ω[R⁄U]`. So near the given point `R` is étale over affine space
`𝔸ⁿ_U`, by a morphism whose coordinates come from `x : V ⟶ 𝔸ⁿ_ℤ`. An étale `ℤ`-scheme `E` with a
morphism `E ⟶ 𝔸ⁿ_ℤ` through a suitable point then gives the slice `W = V ×_{𝔸ⁿ} E`: the open part
of `R ×_V W` lying over the coordinate neighbourhood is étale over `U × E`, so over `U`. Since `E`
is étale over `ℤ`, no assumption on the residue fields of `U` is needed.

## Main results

* `AlgebraicGeometry.AffineSpace.exists_etale_homOfVector_mem`: every nonempty open subset of `𝔸ⁿ_U`
  contains field-valued points whose coordinates come from an étale `ℤ`-algebra, over the image in
  `U` of any of its points.
* `AlgebraicGeometry.exists_etale_pullback_fst_comp_of_etale_homOfVector`: étale slices when étale
  coordinates are given.
* `AlgebraicGeometry.exists_etale_slice`: étale slices of a smooth morphism.
-/

public section

open CategoryTheory Limits TopologicalSpace TensorProduct

universe u

namespace AlgebraicGeometry

open AffineSpace

/-- The morphism from the spectrum of an étale `ℤ`-algebra to the terminal scheme is étale. -/
private theorem etale_terminal_from_spec (E : Type u) [CommRing E]
    [Algebra (ULift.{u} ℤ) E] [Algebra.Etale (ULift.{u} ℤ) E] :
    Etale (terminal.from (Spec (.of E))) := by
  have := isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal (terminal.from _)
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) E))) :=
    HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)
  rw [← terminal.comp_from (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) E)))]
  infer_instance

/-- Let `O` be an open subset of the affine space `𝔸(n; U)` that contains a point over `u : U`.
There are an étale `ℤ`-algebra `E` with elements `eᵢ`, a field-valued point `k : Spec K ⟶ U` at `u`
and a homomorphism `χ : E → K` such that `O` contains the point over `k` with coordinates `χ eᵢ`. -/
theorem AffineSpace.exists_etale_homOfVector_mem {n : Type u} {U : Scheme.{u}}
    (O : 𝔸(n; U).Opens) {z : 𝔸(n; U)} (hz : z ∈ O) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra (ULift.{u} ℤ) E)
      (_ : Algebra.Etale (ULift.{u} ℤ) E) (e : n → E)
      (K : Type u) (_ : Field K) (k : Spec (.of K) ⟶ U) (χ : E →+* K) (y : Spec (.of K)),
      k y = (𝔸(n; U) ↘ U) z ∧
        homOfVector k (fun i ↦ (Scheme.ΓSpecIso (.of K)).inv (χ (e i))) y ∈ O := by
  let u := (𝔸(n; U) ↘ U) z
  let K := AlgebraicClosure (U.residueField u)
  let k : Spec (.of K) ⟶ U :=
    Spec.map (CommRingCat.ofHom (algebraMap (U.residueField u) K)) ≫ U.fromSpecResidueField u
  have hk (y) : k y = u := U.fromSpecResidueField_apply u _
  -- The preimage of `O` in `Spec K[Xᵢ]` is not empty, so it contains some `D(P)` with `P ≠ 0`.
  obtain ⟨z', hz', -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_map (n := n) k) z
    (IsLocalRing.closedPoint K) (hk _).symm
  let O' : (Spec (.of (MvPolynomial n K))).Opens := ((SpecIso n (.of K)).inv ≫ map n k) ⁻¹ᵁ O
  have hO' : (SpecIso n (.of K)).hom z' ∈ O' := by
    change ((SpecIso n (.of K)).hom ≫ (SpecIso n (.of K)).inv ≫ map n k) z' ∈ O
    rw [Iso.hom_inv_id_assoc]
    exact hz' ▸ hz
  obtain ⟨_, ⟨_, ⟨P, rfl⟩, rfl⟩, hP, hPO⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hO' O'.isOpen
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hP (zero_mem _)
  let : Algebra (ULift.{u} ℤ) K := ((algebraMap ℤ K).comp ULift.ringEquiv.toRingHom).toAlgebra
  obtain ⟨E, _, _, _, e, χ, hχ⟩ := MvPolynomial.exists_etale_aeval_ne_zero (ULift.{u} ℤ) hP0
  refine ⟨E, _, _, inferInstance, e, K, _, k, χ, IsLocalRing.closedPoint K, hk _, ?_⟩
  have h : homOfVector k (fun i ↦ (Scheme.ΓSpecIso (.of K)).inv (χ (e i))) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := K) (χ ∘ e)).toRingHom) ≫
        (SpecIso n (.of K)).inv ≫ map n k := by
    rw [← Category.assoc, ← homOfAlgebra_def]
    refine AffineSpace.hom_ext ?_ fun i ↦ ?_
    · simp
    · simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, homOfVector_appTop_coord,
        map_appTop_coord, homOfAlgebra_appTop_coord, Function.comp_apply]
  have hy : Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := K) (χ ∘ e)).toRingHom)
      (IsLocalRing.closedPoint K) ∈ O' := hPO fun hmem ↦ hχ <| by
    have : MvPolynomial.aeval (χ ∘ e) P ∈ IsLocalRing.maximalIdeal K := hmem
    simpa using this
  exact congr($h (IsLocalRing.closedPoint K)) ▸ hy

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
  obtain ⟨E, _, _, _, e, K, _, k, χ, y, hky, c, hc⟩ := exists_etale_homOfVector_mem
    ⟨Set.range (homOfVector b x), (homOfVector b x).isOpenMap.isOpen_range⟩ ⟨r, rfl⟩
  let X := Spec (.of (MvPolynomial n (ULift.{u} ℤ)))
  let ε : Spec (.of E) ⟶ X := (toSpecMvPolyIntEquiv n).symm
    fun i ↦ (Scheme.ΓSpecIso (.of E)).inv (e i)
  have hE : Etale (ε ≫ terminal.from X) := by
    rw [terminal.comp_from]
    exact etale_terminal_from_spec E
  have : LocallyOfFinitePresentation (terminal.from X) := by
    have := isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal (terminal.from _)
    have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom
        (algebraMap (ULift.{u} ℤ) (MvPolynomial n (ULift.{u} ℤ))))) :=
      HasRingHomProperty.Spec_iff.2 (RingHom.finitePresentation_algebraMap.2 inferInstance)
    rw [← terminal.comp_from (Spec.map (CommRingCat.ofHom
      (algebraMap (ULift.{u} ℤ) (MvPolynomial n (ULift.{u} ℤ)))))]
    infer_instance
  -- `B ×_{𝔸ⁿ} E` is the base change of `B ⟶ 𝔸(n; U)` along `U × E ⟶ 𝔸(n; U)`.
  have hQ := (IsPullback.of_hasPullback ((toSpecMvPolyIntEquiv n).symm x) ε).lift_comp_snd
    (pA := terminal.from U) (pX := terminal.from X) (b := b) (terminal.hom_ext _ _)
  refine ⟨_, ε, locallyOfFinitePresentation_of_comp ε (terminal.from X), ?_, ?_⟩
  · have := MorphismProperty.of_isPullback (P := @Etale) hQ
      (inferInstanceAs (Etale (homOfVector b x)))
    rw [← pullback.lift_fst (pullback.fst ((toSpecMvPolyIntEquiv n).symm x) ε ≫ b)
      (pullback.snd _ _) (terminal.hom_ext (_ ≫ terminal.from U) (_ ≫ ε ≫ terminal.from X))]
    infer_instance
  · let m : Spec (.of K) ⟶ pullback (terminal.from U) (ε ≫ terminal.from X) :=
      pullback.lift k (Spec.map (CommRingCat.ofHom χ)) (terminal.hom_ext _ _)
    have hm : m ≫ pullback.map _ _ (terminal.from U) (terminal.from X) (𝟙 U) ε (𝟙 _) (by simp)
        (by simp) = homOfVector k (fun i ↦ (Scheme.ΓSpecIso (.of K)).inv (χ (e i))) := by
      apply pullback.hom_ext
      · exact Eq.trans (by simp [m]) (homOfVector_over _ _).symm
      · refine Eq.trans (b := Spec.map (CommRingCat.ofHom χ) ≫ ε) (by simp [m]) ?_
        refine Eq.trans ?_ (homOfVector_toSpecMvPoly _ _).symm
        rw [comp_toSpecMvPolyIntEquiv_symm]
        congr 1
        ext i
        exact congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom χ)) (e i)).symm
    obtain ⟨q, -, hq⟩ := Scheme.exists_preimage_of_isPullback hQ c (m y)
      (hc.trans congr($hm y).symm)
    refine ⟨q, ?_⟩
    calc (pullback.fst ((toSpecMvPolyIntEquiv n).symm x) ε ≫ b) q
        = (m ≫ pullback.fst _ _) y := by
          rw [← pullback.lift_fst (pullback.fst ((toSpecMvPolyIntEquiv n).symm x) ε ≫ b)
            (pullback.snd _ _) (terminal.hom_ext (_ ≫ terminal.from U) (_ ≫ ε ≫ terminal.from X))]
          exact congrArg (pullback.fst (terminal.from U) (ε ≫ terminal.from X)) hq
      _ = k y := congr($(show m ≫ pullback.fst _ _ = k from pullback.lift_fst _ _ _) y)
      _ = (homOfVector b x ≫ 𝔸(n; U) ↘ U) r := hky
      _ = b r := congr($(homOfVector_over b x) r)

/-- Let `ι : B ⟶ R` and `s : R ⟶ V` be such that `ι ≫ s` factors as `σ : B ⟶ V₀` followed by a
monomorphism `V₀ ⟶ V`. For `V₀ ⟶ X` and `e : E ⟶ X`, the induced morphism
`B ×_X E ⟶ R ×_V (V₀ ×_X E)` is the base change of `ι`. -/
private theorem isPullback_lift_slice {R V B V₀ X E : Scheme.{u}} {ι : B ⟶ R} {s : R ⟶ V}
    {σ : B ⟶ V₀} {j : V₀ ⟶ V} [Mono j] (h : ι ≫ s = σ ≫ j) (x : V₀ ⟶ X) (e : E ⟶ X) :
    IsPullback
      (pullback.lift (pullback.fst (σ ≫ x) e ≫ ι)
        (pullback.lift (pullback.fst (σ ≫ x) e ≫ σ) (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition])) (by simp [h]) :
        pullback (σ ≫ x) e ⟶ pullback s (pullback.fst x e ≫ j))
      (pullback.fst (σ ≫ x) e) (pullback.fst s (pullback.fst x e ≫ j)) ι := by
  have h₁ := (IsPullback.pullbackLift_fst_comp σ x e).comp_mono j
  rw [← h] at h₁
  exact h₁.flip.pullback_lift

/-- If the morphism `Spec B ⟶ U × V` given by `Spec A ⟶ U` and `Spec C ⟶ V` is unramified, the
differentials of the elements of `C` generate `Ω[B⁄A]`. -/
private theorem span_D_image_range_eq_top {U V : Scheme.{u}} {A B C : Type u} [CommRing A]
    [CommRing B] [CommRing C] [Algebra A B] [Algebra C B] (a : Spec (.of A) ⟶ U)
    (c : Spec (.of C) ⟶ V)
    [FormallyUnramified (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ a)
      (Spec.map (CommRingCat.ofHom (algebraMap C B)) ≫ c))] :
    Submodule.span B (KaehlerDifferential.D A B '' Set.range (algebraMap C B)) = ⊤ := by
  let φ : A ⊗[ℤ] C →ₐ[A] B :=
    Algebra.TensorProduct.lift (Algebra.ofId A B) (algebraMap C B).toIntAlgHom fun _ _ ↦ .all _ _
  algebraize [φ.toRingHom]
  have : IsScalarTower A (A ⊗[ℤ] C) B := .of_algHom φ
  have hφ (x : C) : algebraMap (A ⊗[ℤ] C) B (1 ⊗ₜ x) = algebraMap C B x := by
    simp [RingHom.algebraMap_toAlgebra, φ]
  -- `Spec B ⟶ U × V` factors through `Spec (A ⊗ C)`.
  have : FormallyUnramified (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      prod.lift (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[ℤ] C))) ≫ a)
        (Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := ℤ) (A := A) (B := C)).toRingHom) ≫ c)) := by
    convert ‹FormallyUnramified (prod.lift (_ ≫ a) (_ ≫ c))› using 1
    rw [prod.comp_lift, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    congr 5
    · exact φ.comp_algebraMap
    · ext x
      exact hφ x
  have := FormallyUnramified.of_comp (Spec.map (CommRingCat.ofHom φ.toRingHom))
    (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[ℤ] C))) ≫ a) (Spec.map
      (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := A) (B := C)).toRingHom) ≫ c))
  have : Algebra.FormallyUnramified (A ⊗[ℤ] C) B :=
    RingHom.formallyUnramified_algebraMap.1 (HasRingHomProperty.Spec_iff.1 this)
  simpa only [hφ, ← Set.range_comp, Function.comp_def] using
    TauCeti.KaehlerDifferential.span_range_D_algebraMap_one_tmul_eq_top_of_formallyUnramified
      ℤ A C B

/-- If the elements `vᵢ` of `T` make `T` étale over `A[Xᵢ]`, they are étale coordinates of `Spec T`
over any `U` in which `Spec A` is open. -/
private theorem etale_homOfVector_of_etale_aeval {U : Scheme.{u}} {A T n : Type u} [CommRing A]
    [CommRing T] [Algebra A T] {v : n → T} (hv : (MvPolynomial.aeval (R := A) v).toRingHom.Etale)
    (a : Spec (.of A) ⟶ U) [IsOpenImmersion a] :
    Etale (homOfVector (Spec.map (CommRingCat.ofHom (algebraMap A T)) ≫ a)
      ((Scheme.ΓSpecIso (.of T)).inv ∘ v)) := by
  have h₁ : Etale (homOfAlgebra A v) := by
    have : Etale (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := A) v).toRingHom)) :=
      HasRingHomProperty.Spec_iff.2 hv
    rw [homOfAlgebra_def]
    infer_instance
  have h₂ : Etale (map n a) :=
    MorphismProperty.of_isPullback (isPullback_map a).flip inferInstance
  have h₃ : homOfVector (Spec.map (CommRingCat.ofHom (algebraMap A T)) ≫ a)
      ((Scheme.ΓSpecIso (.of T)).inv ∘ v) = homOfAlgebra A v ≫ map _ a := by
    refine AffineSpace.hom_ext (by simp) fun i ↦ ?_
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, homOfVector_appTop_coord,
      map_appTop_coord, homOfAlgebra_appTop_coord, Function.comp_apply]
  rw [h₃]
  infer_instance

/-- The existence of étale slices when `R`, `U` and `V` are covered by the spectra of `B`, `A` and
`C`. -/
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
    (span_D_image_range_eq_top a c) (PrimeSpectrum.asIdeal q)
  choose y hy using hx
  obtain rfl : (fun i ↦ algebraMap C B (y i)) = x := funext hy
  let T := Localization.Away f
  let ι' : Spec (.of T) ⟶ R := Spec.map (CommRingCat.ofHom (algebraMap B T)) ≫ ι
  have hι' : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B T))) := inferInstance
  obtain ⟨q', hq'⟩ : ∃ q', Spec.map (CommRingCat.ofHom (algebraMap B T)) q' = q := by
    have : q ∈ Set.range (PrimeSpectrum.comap (algebraMap B T)) := by
      rw [PrimeSpectrum.localization_away_comap_range T f]
      exact hf
    exact this
  -- The functions `yᵢ` on `V` are étale coordinates of `Spec T` over `U`.
  let v : ULift.{u} (Fin n) → T := fun i ↦ algebraMap C T (y i.down)
  let v' : ULift.{u} (Fin n) → Γ(Spec (.of T), ⊤) := (Scheme.ΓSpecIso (.of T)).inv ∘ v
  have hv : Etale (homOfVector (ι' ≫ t) v') := by
    have h := etale_homOfVector_of_etale_aeval (RingHom.Etale.aeval_comp_equiv hxf Equiv.ulift) a
    rwa [IsScalarTower.algebraMap_eq A B T, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
      ha, ← Category.assoc] at h
  have h := exists_etale_pullback_fst_comp_of_etale_homOfVector (ι' ≫ t) v' q'
  -- The morphism `Spec T ⟶ 𝔸ⁿ_ℤ` given by the `yᵢ` factors through `Spec C`.
  let σ : Spec (.of T) ⟶ Spec (.of C) := Spec.map (CommRingCat.ofHom (algebraMap C T))
  have hσ : (toSpecMvPolyIntEquiv _).symm v' = σ ≫ (toSpecMvPolyIntEquiv _).symm
      fun i ↦ (Scheme.ΓSpecIso (.of C)).inv (y i.down) := by
    rw [comp_toSpecMvPolyIntEquiv_symm]
    congr 1
    ext i
    exact congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap C T))) (y i.down))
  rw [hσ] at h
  obtain ⟨E, e, _, hE, l, hl⟩ := h
  have hs : ι' ≫ s = σ ≫ c := by
    simp [ι', σ, ← hc, IsScalarTower.algebraMap_eq C B T]
  have hL := isPullback_lift_slice hs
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

end AlgebraicGeometry
