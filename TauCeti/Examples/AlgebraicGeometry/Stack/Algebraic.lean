/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.SchemeOverSpf.FunctorOfPoints
public import TauCeti.AlgebraicGeometry.Stack.Algebraic
public import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Smooth atlases of schemes and formal spectra

* An open immersion of schemes is a smooth atlas exactly when it is surjective
  (`smoothAtlas_ofSheafMap_yoneda_map_iff_surjective`), although every open immersion has étale
  locally the property of being surjective (`etaleLocal_surjective_yoneda_map`).
* Let `A` be a nonzero adic ring whose topology is `t`-adic for a nonzerodivisor `t`, for instance
  `A = k⟦X⟧` with `t = X`. The fppf sheaf of `Spf A` has no smooth atlas, so its stack is not
  algebraic (`not_exists_smoothAtlas_ofSpf`, `not_isAlgebraicStack_ofSpf`,
  `not_exists_smoothAtlas_ofSpf_powerSeries`).
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack StackInGroupoids FormalScheme

universe u

/-! ### Open immersions -/

/-- An open immersion of schemes induces a smooth atlas exactly when it is surjective. -/
theorem smoothAtlas_ofSheafMap_yoneda_map_iff_surjective {U V : Scheme.{u}} (j : U ⟶ V)
    [IsOpenImmersion j] :
    SmoothAtlas (X := (ofScheme V).toSchPseudofunctor) (U := U)
      (ofSheafMap (Scheme.fppfTopology.yoneda.map j)) ↔ Surjective j :=
  (smoothAtlas_ofSheafMap_yoneda_map_iff j).trans (and_iff_right inferInstance)

/-- Every étale morphism of schemes, for instance an open immersion, has the property `Surjective`
étale locally, whether it is surjective or not: the identity of its source is a chart. So
`Spaces.EtaleLocal @Surjective` is not surjectivity. -/
theorem etaleLocal_surjective_yoneda_map {U V : Scheme.{u}} (j : U ⟶ V) [Etale j] :
    Spaces.EtaleLocal @Surjective (yoneda.map j) :=
  Spaces.EtaleLocal.iff_exists_square.2 ⟨U, U, 𝟙 _, yoneda.map j, 𝟙 U, .of_isIso _,
    MorphismProperty.relative_map (F := yoneda) ‹Etale j›, by simp, inferInstance⟩

/-! ### Formal spectra -/

/-- A flat algebra over a ring in which `t ^ n * a = 0` implies `t ∣ a` is zero as soon as `t ^ n`
is zero in it. -/
private lemma subsingleton_of_flat {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Flat R B] {t : R} {n : ℕ} (ht : ∀ a, t ^ n * a = 0 → t ∣ a)
    (h : algebraMap R B (t ^ n) = 0) : Subsingleton B := by
  -- The relation `t ^ n • 1 = 0` in `B` is trivial, so `1` is a multiple of `t`.
  obtain ⟨κ, a, y, hy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (R := R) (M := B) (ι := Unit) (f := fun _ ↦ t ^ n) (x := fun _ ↦ 1)
    (by simp [Algebra.smul_def, h])
  have h1 : algebraMap R B t ∣ 1 := by
    rw [show (1 : B) = _ from hy ()]
    refine Finset.dvd_sum fun k _ ↦ ?_
    rw [Algebra.smul_def]
    exact (map_dvd (algebraMap R B) (ht _ (by simpa using ha k))).mul_right _
  have h0 : IsUnit (0 : B) := by
    rw [← h, map_pow]
    exact (isUnit_of_dvd_one h1).pow n
  exact subsingleton_of_zero_eq_one (isUnit_zero_iff.1 h0)

/-- Let `α : U ⟶ F` be a morphism from a scheme to an fppf sheaf which is representable by algebraic
spaces and smooth, and `q : T ⟶ F` a monomorphism from a scheme. If the restriction of `α` to an
open subscheme `W` of `U` factors through a morphism `j : W ⟶ T`, then `j` is smooth: `W` is open in
`U ×_F T`. -/
private lemma smooth_of_comp_mono {F : Sheaf Scheme.fppfTopology.{u} (Type u)} {U T W : Scheme.{u}}
    {α : Scheme.fppfTopology.yoneda.obj U ⟶ F}
    (hα : RepresentableProperty (Spaces.EtaleLocal @Smooth) (ofSheafMap α)) (i : W ⟶ U)
    [IsOpenImmersion i] (q : yoneda.obj T ⟶ F.obj) [Mono q] (j : W ⟶ T)
    (h : yoneda.map i ≫ α.hom = yoneda.map j ≫ q) : Smooth j := by
  have : (Spaces.EtaleLocal @Smooth.{u}).RespectsIso := Spaces.EtaleLocal.respectsIso _
  obtain ⟨hP, hs⟩ := (representableProperty_ofSheafMap_iff α).1 hα q
  -- `W` is the base change of `i` along the projection `U ×_F T ⟶ U`.
  have sq : IsPullback (𝟙 (yoneda.obj W)) (pullback.lift (yoneda.map i) (yoneda.map j) h)
      (yoneda.map i) (pullback.fst α.hom q) :=
    ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst) (fun s ↦ by simp)
      (fun s ↦ by
        refine pullback.hom_ext (by simpa using s.condition) ((cancel_mono q).1 ?_)
        simp only [Category.assoc, pullback.lift_snd, ← h, ← pullback.condition]
        rw [← Category.assoc, ← Category.assoc, s.condition])
      (fun s m h₁ _ ↦ by simpa using h₁)⟩⟩
  refine Spaces.EtaleLocal.yoneda_map_iff.1 ?_
  rw [← pullback.lift_snd (yoneda.map i) (yoneda.map j) h]
  exact .comp (.of_isPullback sq hP.exists_etaleAtlas (.yoneda_map inferInstance)) hs

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

/-- The thickening `Spec (A ⧸ J) ⟶ Spf A` of an ideal of definition, as a morphism of presheaves on
schemes. -/
private noncomputable def thickening {J : Ideal A} (hJ : IsAdic J) :
    yoneda.obj (Spec (.of (A ⧸ J))) ⟶ (spfSheaf A).obj :=
  yonedaEquiv.symm (specQuotientι hJ)

private lemma thickening_app_apply {J : Ideal A} (hJ : IsAdic J) {W : Scheme.{u}}
    (g : W ⟶ Spec (.of (A ⧸ J))) :
    (thickening hJ).app (op W) g = FormalScheme.ofScheme.map g ≫ specQuotientι hJ := (rfl)

private instance {J : Ideal A} (hJ : IsAdic J) : Mono (thickening hJ) := by
  exact (NatTrans.mono_iff_mono_app _).2 fun W ↦ (mono_iff_injective _).2 fun _ _ h ↦
    FormalScheme.ofScheme.map_injective ((cancel_mono (specQuotientι hJ)).1 h)

/-- The source of a smooth atlas of `Spf A` is nonempty when `A` is nonzero: `Spec (A ⧸ I)` is
nonempty for an ideal of definition `I`, and its points lift. -/
private lemma nonempty_of_smoothAtlas_ofSpf [Nontrivial A] {I : Ideal A} (hI : IsAdic I)
    {U : Scheme.{u}} {α : Scheme.fppfTopology.yoneda.obj U ⟶ spfSheaf A}
    (ha : SmoothAtlas (X := (ofSheaf (spfSheaf A)).toSchPseudofunctor) (U := U) (ofSheafMap α)) :
    Nonempty U := by
  have : Nontrivial (A ⧸ I) := by
    refine Ideal.Quotient.nontrivial_iff.2 fun h ↦ ?_
    have : IsAdicComplete (⊤ : Ideal A) A := h ▸ hI.isAdicComplete
    exact not_subsingleton A this.toIsHausdorff.subsingleton
  let T := Spec (.of (A ⧸ I))
  let x : T := Nonempty.some inferInstance
  obtain ⟨L, _, _, y, -⟩ := Spaces.SurjectiveOnPoints.iff_forall_exists.1
    ((representableProperty_ofSheafMap_iff α).1 ha.surjective (thickening hI)).2 (T.residueField x)
      (yoneda.map (T.fromSpecResidueField x))
  exact ⟨yoneda.preimage (y ≫ pullback.fst _ _) default⟩

/-- **A formal spectrum with no smooth atlas.** Let `A` be a nonzero adic ring with ideal of
definition generated by a nonzerodivisor `t`. No morphism from a scheme to the stack of `Spf A` is a
smooth atlas. -/
theorem not_exists_smoothAtlas_ofSpf [Nontrivial A] {t : A} (ht : t ∈ nonZeroDivisors A)
    (hI : IsAdic (Ideal.span {t})) :
    ¬ ∃ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶
      (ofSheaf (spfSheaf A)).toSchPseudofunctor), SmoothAtlas a := by
  rintro ⟨U, a, ha⟩
  obtain ⟨α, rfl⟩ := exists_ofSheafMap_eq a
  have hU : Nonempty U := nonempty_of_smoothAtlas_ofSpf hI ha
  -- On a nonempty affine open subscheme `Spec R` of `U` some power `t ^ (n + 1)` vanishes, whereas
  -- `R` is flat over `A ⧸ t ^ (n + 2)`.
  obtain ⟨R, i, _, ⟨x, -⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := U) (U := ⊤) (x := hU.some) trivial
  let f : FormalScheme.ofScheme.obj (Spec R) ⟶ ofSpf A := yonedaEquiv (yoneda.map i ≫ α.hom)
  obtain ⟨n, hn⟩ := hI.exists_pow_succ_le (isOpen_ker_sectionsHom f)
  have hJ : IsAdic (Ideal.span {t} ^ (n + 2)) := is_ideal_adic_pow hI (by lia)
  obtain ⟨j, hj⟩ := (exists_ofScheme_map_comp_specQuotientι_eq_iff hJ f).2
    ((Ideal.pow_le_pow_right (by lia)).trans hn)
  have hs : Smooth j := smooth_of_comp_mono ha.smooth i (thickening hJ) j <|
    yonedaEquiv.injective <| hj.symm.trans <| (thickening_app_apply hJ j).symm.trans <| by
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective j
  have hψ : ψ.hom.Flat := Flat.SpecMap_iff.1 inferInstance
  algebraize [ψ.hom]
  have h0 : ψ.hom (Ideal.Quotient.mk _ t ^ (n + 1)) = 0 := by
    have h := hn (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) (n + 1))
    rw [RingHom.mem_ker, ← hj, sectionsHom_ofScheme_map_comp_apply,
      sectionsHom_specQuotientι_apply] at h
    refine (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).1 ?_
    rw [map_zero, ← map_pow]
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality ψ) _).trans h
  have hR : Subsingleton R := subsingleton_of_flat (R := A ⧸ Ideal.span {t} ^ (n + 2))
    (t := Ideal.Quotient.mk _ t) (n := n + 1) (fun a h ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton, pow_succ t (n + 1)] at h
      exact ((dvd_cancel_left_mem_nonZeroDivisors (pow_mem ht _)).1 h).elim fun c hc ↦
        ⟨Ideal.Quotient.mk _ c, by rw [hc, map_mul]⟩) h0
  exact not_subsingleton_iff_nontrivial.2 (PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨x⟩) hR

/-- The stack of `Spf A` is not algebraic, for a nonzero adic ring `A` with ideal of definition
generated by a nonzerodivisor. -/
theorem not_isAlgebraicStack_ofSpf [Nontrivial A] {t : A} (ht : t ∈ nonZeroDivisors A)
    (hI : IsAdic (Ideal.span {t})) : ¬ IsAlgebraicStack (ofSheaf (spfSheaf A)) :=
  fun h ↦ not_exists_smoothAtlas_ofSpf ht hI h.atlas

open scoped PowerSeries in
/-- **`Spf k⟦X⟧` has no smooth atlas**, for a nonzero ring `k` and the `X`-adic topology on
`k⟦X⟧`. -/
theorem not_exists_smoothAtlas_ofSpf_powerSeries (k : Type u) [CommRing k] [Nontrivial k]
    [TopologicalSpace k⟦X⟧] [IsTopologicalRing k⟦X⟧]
    (hX : IsAdic (Ideal.span {(PowerSeries.X : k⟦X⟧)})) :
    have : IsAdicRing k⟦X⟧ := ⟨_, Submodule.fg_span_singleton _, hX, inferInstance⟩
    ¬ ∃ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶
      (ofSheaf (spfSheaf k⟦X⟧)).toSchPseudofunctor), SmoothAtlas a :=
  have : IsAdicRing k⟦X⟧ := ⟨_, Submodule.fg_span_singleton _, hX, inferInstance⟩
  not_exists_smoothAtlas_ofSpf (mem_nonZeroDivisors_iff_right.2 fun _ hf ↦
    PowerSeries.mul_X_cancel (hf.trans (zero_mul _).symm)) hX

end TauCeti.AlgebraicGeometry
