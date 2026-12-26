/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
public import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration
public import TauCeti.AlgebraicTopology.Quasicategory.Isom
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Categorical fibrations, cores and restriction of functors

Let `p : X ⟶ Y` be a categorical fibration over a quasicategory. The induced map of cores
`X.core ⟶ Y.core` is a Kan fibration: inner horns lift because `p` is an inner fibration, the
horns `Λ[n + 2, 0]` by the relative form of Joyal's theorem on special outer horns, and the horn
`Λ[1, 0]` because equivalences lift along `p`.

The basic example is restriction of functors. For a monomorphism `i : K ⟶ L` and a quasicategory
`E`, restriction `Fun(L, E) ⟶ Fun(K, E)` is a categorical fibration: a natural equivalence out of
the restriction of a functor on `L` extends to a natural equivalence of functors on `L`.

## Main results

* `SSet.CategoricalFibration.fibration_core_map`: a categorical fibration over a quasicategory
  induces a Kan fibration of cores.
* `SSet.categoricalFibration_pre_app`: restriction of functors to a quasicategory along a
  monomorphism is a categorical fibration.
* `SSet.exists_comp_eq_of_isEquivalence`: a map that extends along a monomorphism up to equivalence
  extends strictly.

## References

* A. Joyal, *Quasi-categories and Kan complexes*, J. Pure Appl. Algebra 175 (2002).
* J. Lurie, *Kerodon*, Sections 4.4.3 and 4.4.5.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  MorphismProperty HomotopicalAlgebra Opposite Simplicial

namespace SSet

open modelCategoryQuillen

variable {X Y : SSet.{u}}

namespace CategoricalFibration

/-- A lifting problem of a horn inclusion against the map of cores induced by `p` has a solution
when the underlying lifting problem against `p` does and the horn inclusion lifts against the
inclusion of the core. -/
private lemma hasLift_core_map {n : ℕ} {i : Fin (n + 1)} (p : X ⟶ Y)
    [HasLiftingProperty Λ[n, i].ι X.core.ι] {a : (Λ[n, i] : SSet) ⟶ X.core} {b : Δ[n] ⟶ Y.core}
    (sq : CommSq a Λ[n, i].ι (core.map p) b)
    (h : ∀ sq' : CommSq (a ≫ X.core.ι) Λ[n, i].ι p (b ≫ Y.core.ι), sq'.HasLift) : sq.HasLift := by
  have sq₁ : CommSq (a ≫ X.core.ι) Λ[n, i].ι p (b ≫ Y.core.ι) :=
    ⟨by rw [Category.assoc, ← core.map_ι, sq.w_assoc]⟩
  have := h sq₁
  have sq₂ : CommSq a Λ[n, i].ι X.core.ι sq₁.lift := ⟨sq₁.fac_left.symm⟩
  refine ⟨⟨{ l := sq₂.lift, fac_left := sq₂.fac_left, fac_right := ?_ }⟩⟩
  rw [← cancel_mono Y.core.ι, Category.assoc, core.map_ι, sq₂.fac_right_assoc, sq₁.fac_right]

/-- The horn `Λ[1, 0]` lifts along the map of cores induced by a categorical fibration, since
equivalences lift with prescribed source. -/
private lemma hasLiftingProperty_horn_one_zero_core_map (p : X ⟶ Y) [CategoricalFibration p] :
    HasLiftingProperty Λ[1, 0].ι (core.map p) where
  sq_hasLift {a b} sq := by
    let x := yonedaEquiv (horn.ι 0 1 (by decide) ≫ a ≫ X.core.ι)
    have hx : Y.δ 1 (yonedaEquiv (b ≫ Y.core.ι)) = p.app _ x := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (n := 0) 0 1 (by decide),
        ← sq.w_assoc, core.map_ι, ← yonedaEquiv_comp, Category.assoc, Category.assoc]
    let e : Edge (p.app _ x) (Y.δ 0 (yonedaEquiv (b ≫ Y.core.ι))) := Edge.mk _ hx rfl
    have he : e.IsEquivalence :=
      (Edge.isEquivalence_mk'_edge_iff e).1
        ((range_le_core_iff_isEquivalence_yonedaEquiv (b ≫ Y.core.ι)).1
        ((Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le))
    obtain ⟨_, e', he', hpe'⟩ := exists_isEquivalence_lift x e he
    have hr : Subcomplex.range (yonedaEquiv.symm e'.edge) ≤ X.core := by
      rw [range_le_core_iff_isEquivalence_yonedaEquiv, Equiv.apply_symm_apply]
      exact (Edge.isEquivalence_mk'_edge_iff e').2 he'
    refine ⟨⟨{ l := Subcomplex.lift _ hr, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [← cancel_mono X.core.ι, Category.assoc, Subcomplex.lift_ι]
      refine horn.hom_ext' fun j hj ↦ ?_
      obtain rfl : j = 1 := by fin_cases j <;> simp_all
      rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e'.src_eq]
      exact yonedaEquiv.symm_apply_apply _
    · rw [← cancel_mono Y.core.ι, Category.assoc, core.map_ι, Subcomplex.lift_ι_assoc,
        yonedaEquiv_symm_comp, hpe']
      exact yonedaEquiv.symm_apply_apply _

/-- **A categorical fibration over a quasicategory induces a Kan fibration of cores.** -/
instance fibration_core_map [Quasicategory Y] (p : X ⟶ Y) [CategoricalFibration p] :
    Fibration (core.map p) :=
  have := quasicategory_of_innerFibration p
  have : LeftFibration (core.map p) := by
    rw [leftFibration_iff_hasLiftingProperty]
    rintro (_ | _ | n) i hi
    · exact absurd hi (by simp)
    · obtain rfl : i = 0 := by fin_cases i <;> simp_all
      exact hasLiftingProperty_horn_one_zero_core_map p
    by_cases h0 : i = 0
    · subst h0
      have := hasLiftingProperty_horn_zero_ι_core_ι (C := X) n
      exact ⟨fun {a _} sq ↦ hasLift_core_map p sq fun sq' ↦ InnerFibration.hasLift_horn_zero p sq'
        ((Edge.edge_mem_core_iff (Edge.mk' _)).1 (a.app _ _).property)⟩
    · have h0 := Fin.pos_iff_ne_zero.2 h0
      have := mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions h0 hi)
      have := hasLiftingProperty_horn_ι_core_ι (X := X) i h0 hi
      exact ⟨fun sq ↦ hasLift_core_map p sq fun _ ↦ inferInstance⟩
  LeftFibration.fibration_of_kanComplex _

end CategoricalFibration

/-- **Restriction of functors to a quasicategory along a monomorphism is a categorical
fibration.** -/
instance categoricalFibration_pre_app {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (E : SSet.{u})
    [Quasicategory E] : CategoricalFibration ((pre i).app E) where
  mem := mem_innerFibrations _
  exists_isEquivalence_lift x₀ y₁ e he := by
    -- The components of `e` form a family of equivalences parametrized by `K`, whose sources extend
    -- to `L`. Extend it to a family parametrized by `L`.
    let ε : Δ[1] ⟶ (ihom K).obj E := yonedaEquiv.symm e.edge
    have hε : Subcomplex.range (ihomSwapEquiv K Δ[1] E ε) ≤ isom E := by
      rw [range_ihomSwapEquiv_le_isom_iff, Equiv.apply_symm_apply]
      exact (Edge.isEquivalence_mk'_edge_iff e).2 he
    have := isom.rlp_evalAt (C := E) 0 i (monomorphisms.infer_property i)
    have sq : CommSq (Subcomplex.lift _ hε) i
        ((isom E).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) E) (ihomObj₀Equiv L E x₀) := ⟨by
      rw [← Category.assoc, Subcomplex.lift_ι, ihomSwapEquiv_evalAt,
        e.yonedaEquiv_symm_edge_app_zero]
      obtain ⟨g, rfl⟩ := (ihomObj₀Equiv L E).symm.surjective x₀
      simp⟩
    let H : Δ[1] ⟶ (ihom L).obj E := (ihomSwapEquiv L Δ[1] E).symm (sq.lift ≫ (isom E).ι)
    have hH : H ≫ (pre i).app E = ε := by
      apply (ihomSwapEquiv K Δ[1] E).injective
      rw [ihomSwapEquiv_comp_pre_app, Equiv.apply_symm_apply, ← Category.assoc, sq.fac_left,
        Subcomplex.lift_ι]
    have hH₀ : H.app _ (stdSimplex.obj₀Equiv.symm 0) = x₀ := by
      apply (ihomObj₀Equiv L E).injective
      rw [← ihomSwapEquiv_evalAt]
      simpa only [H, Equiv.apply_symm_apply, Category.assoc] using sq.fac_right
    have hH₁ : ((ihom L).obj E).δ 1 (yonedaEquiv H) = x₀ := by
      rw [← hH₀, ← (Edge.mk' (yonedaEquiv H)).yonedaEquiv_symm_edge_app_zero, Edge.mk'_edge,
        Equiv.symm_apply_apply]
    let e' : Edge x₀ _ := Edge.mk (yonedaEquiv H) hH₁ rfl
    refine ⟨_, e', ?_, ?_⟩
    · refine (Edge.isEquivalence_mk'_edge_iff e').1
        ((range_ihomSwapEquiv_le_isom_iff H).1 ?_)
      rw [Equiv.apply_symm_apply]
      exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
    · exact (yonedaEquiv_comp H _).symm.trans (by rw [hH, Equiv.apply_symm_apply])

section Pullback

variable {X S X' S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S}
  [Quasicategory S] [Quasicategory S']

/-- Taking cores preserves pullbacks of quasicategories along inner fibrations. -/
theorem core.isPullback_map (sq : IsPullback t p' p b) [InnerFibration p] :
    IsPullback (core.map t) (core.map p') (core.map p) (core.map b) := by
  refine IsPullback.mk' (by rw [← core.map_comp, sq.w, core.map_comp]) ?_ ?_
  · intro T a a' h₁ h₂
    rw [← cancel_mono X'.core.ι]
    apply sq.hom_ext
    · simpa using h₁ =≫ X.core.ι
    · simpa using h₂ =≫ S'.core.ι
  · intro T a c h
    obtain ⟨l, hl, hl'⟩ := sq.exists_lift (a ≫ X.core.ι) (c ≫ S'.core.ι)
      (by simpa using h =≫ S.core.ι)
    have hr : Subcomplex.range l ≤ X'.core := by
      have ht : Subcomplex.range (l ≫ t) ≤ X.core := by
        rw [hl]
        exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
      have hp : Subcomplex.range (l ≫ p') ≤ S'.core := by
        rw [hl']
        exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
      exact (range_le_core_iff l).2 fun s ↦ Edge.isEquivalence_of_isPullback sq _
        ((Edge.isEquivalence_mk'_edge_iff _).1 ((range_le_core_iff _).1 ht s))
        ((Edge.isEquivalence_mk'_edge_iff _).1 ((range_le_core_iff _).1 hp s))
    refine ⟨Subcomplex.lift l hr, ?_, ?_⟩
    · rw [← cancel_mono X.core.ι, Category.assoc, core.map_ι, Subcomplex.lift_ι_assoc, hl]
    · rw [← cancel_mono S'.core.ι, Category.assoc, core.map_ι, Subcomplex.lift_ι_assoc, hl']

/-- Base change of a categorical fibration along a functor between quasicategories. -/
theorem CategoricalFibration.of_isPullback (sq : IsPullback t p' p b)
    [CategoricalFibration p] : CategoricalFibration p' where
  toInnerFibration := InnerFibration.of_isPullback sq
  exists_isEquivalence_lift x _ e he := by
    have hx : b.app _ (p'.app _ x) = p.app _ (t.app _ x) := by
      simpa using (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) x).symm
    obtain ⟨_, g, hg, hge⟩ := CategoricalFibration.exists_isEquivalence_lift (p := p) (t.app _ x)
      ((e.map b).ofEq hx rfl) ((Edge.isEquivalence_ofEq_iff _ _).2 (he.map b))
    obtain ⟨_, f, hft, hfp⟩ := Edge.exists_map_edge_eq_of_isPullback sq g e
      (hge.trans (Edge.ofEq_edge _ _ _))
    exact ⟨_, f, Edge.isEquivalence_of_isPullback sq f
      ((Edge.isEquivalence_iff_of_edge_eq hft).2 hg)
      ((Edge.isEquivalence_iff_of_edge_eq hfp).2 he), hfp⟩

end Pullback

/-- On diagrams of any shape `K`, restriction along a monomorphism is still a categorical
fibration. -/
instance categoricalFibration_ihom_map_pre_app {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (X K : SSet.{u}) [Quasicategory X] :
    CategoricalFibration ((ihom K).map ((pre i).app X)) := by
  have h : (pre (i ▷ K)).app X ≫ (ihomCurryIso A K X).hom =
      (ihomCurryIso B K X).hom ≫ (ihom K).map ((pre i).app X) := by
    apply uncurry_injective
    apply uncurry_injective
    rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_pre, uncurry_natural_right,
      uncurry_pre_app, ihomCurryIso_hom, uncurry_uncurry_ihomCurry,
      associator_inv_naturality_left_assoc]
  rw [← (Iso.inv_comp_eq _).mpr h]
  have : Mono (i ▷ K) := (tensorRight K).map_mono i
  infer_instance

/-- **Extension along a monomorphism up to equivalence is enough.** Let `i : K ⟶ L` be a
monomorphism and `g : L ⟶ E` a map to a quasicategory. If the restriction `i ≫ g` is equivalent to
`f : K ⟶ E`, then `g` is equivalent to a map whose restriction to `K` is equal to `f`. -/
theorem exists_comp_eq_of_isEquivalence {K L : SSet.{u}} (i : K ⟶ L) [Mono i] {E : SSet.{u}}
    [Quasicategory E] (g : L ⟶ E) {f : K ⟶ E}
    (e : Edge ((ihomObj₀Equiv K E).symm (i ≫ g)) ((ihomObj₀Equiv K E).symm f))
    (he : e.IsEquivalence) :
    ∃ (g' : L ⟶ E) (e' : Edge ((ihomObj₀Equiv L E).symm g) ((ihomObj₀Equiv L E).symm g')),
      e'.IsEquivalence ∧ i ≫ g' = f := by
  revert e
  rw [← pre_app_app_ihomObj₀Equiv_symm i g]
  intro e he
  obtain ⟨y, e', he', hy⟩ := CategoricalFibration.exists_isEquivalence_lift _ e he
  obtain ⟨g', rfl⟩ := (ihomObj₀Equiv L E).symm.surjective y
  refine ⟨g', e', he', (ihomObj₀Equiv K E).symm.injective ?_⟩
  rw [← pre_app_app_ihomObj₀Equiv_symm, ← (e'.map ((pre i).app E)).tgt_eq, Edge.map_edge, hy,
    e.tgt_eq]

end SSet
