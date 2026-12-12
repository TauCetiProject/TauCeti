/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Line
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# A Koszul criterion for lines

Let `Y` be a functor on `TimesBNat C = C × Bℕ`, with restriction `Y₀ = incl C ⋙ Y` to `C` and with
`γ : Y₀ ⟶ Y₀` the action of `1 ∈ ℕ` (`CategoryTheory.TimesBNat.actionOne`). The Wang sequence
`0 ⟶ ind ℤ[Y₀] ⟶ ind ℤ[Y₀] ⟶ ℤ[Y] ⟶ 0` (`CategoryTheory.TimesBNat.shortExact_wangComplex`) and
Shapiro's lemma for `ℕ` (`CategoryTheory.TimesBNat.isExtComparisonBijective_indProj`) compute the
cohomology of `Y` on `C × Bℕ` from that of `Y₀` on `C` and the action of `γ`, as a two-term Koszul
complex computes the continuous cohomology of `ℤ_p`.

This gives a criterion for lines (`CategoryTheory.TimesBNat.IsLineFor.of_koszulExact`). Suppose
that `Y₀` is `Hom(E, ψ -)` for a functor `ψ : C ⥤ C'`, that `γ` is precomposition with
`g : E ⟶ E`, and that `q : Y ⟶ Hom(A, -)` is induced by `i : ψ A ⟶ E`. If `F'` is acyclic at `E`
along `ψ` and `F'(i)`, `F'(g)` are *Koszul-exact* (`Function.KoszulExact`: `F'(i)` is injective,
the fixed points of `F'(g)` lie in its range, and `F'(g) - 1` is onto), then `ℤ[Y]` has the
cohomology of `Hom(A, -)` with coefficients `F' ∘ ψ`, namely `F'(ψ A)` in degree `0` and nothing
above, and `q` is a line.

## Main definitions

* `Function.KoszulExact i g`: `i` and `g` are Koszul-exact.

## Main results

* `CategoryTheory.TimesBNat.IsLineFor.of_koszulExact`: the criterion for lines.

## References

* G. Faltings, *p-adic Hodge theory*, J. Amer. Math. Soc. 1 (1988); P. Scholze, *p-adic Hodge
  theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013), Lemmas 4.5 and 5.5; B. Bhatt,
  M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math. IHÉS 128 (2018), Lemma 7.3;
  the Stacks Project, Tag 0EBS: Koszul complexes computing the continuous cohomology of `ℤ_p^d`,
  which the Wang sequence replaces here one coordinate and one endomorphism at a time.
* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `src/Lib/PadicComparison/ToricTower.lean`
  (declarations `New.Variety.KoszulExact`, `New.Variety.IsLine.of_acyclic`); Apache 2.0,
  Copyright 2026 Anthropic, PBC. The statements are adapted from these declarations, and the proof
  of the criterion follows the same route.
-/

public section

open CategoryTheory Limits Abelian Functor

universe t t' t'' w v u v' u'

/-- A map `i : X₁ → X₂` and a self-map `g` of the additive group `X₂` are *Koszul-exact* if `i` is
injective, every fixed point of `g` lies in the range of `i`, and `z ↦ g z - z` is onto. When the
range of `i` consists of fixed points of `g`, this says that the sequence
`0 → X₁ → X₂ → X₂ → 0` with maps `i` and `g - 1` is exact. -/
structure Function.KoszulExact {X₁ X₂ : Type*} [AddGroup X₂] (i : X₁ → X₂) (g : X₂ → X₂) :
    Prop where
  injective : Function.Injective i
  mem_range_of_apply_eq {z : X₂} : g z = z → z ∈ Set.range i
  surjective_sub : Function.Surjective fun z ↦ g z - z

namespace CategoryTheory.TimesBNat

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] {ψ : C ⥤ C'}
  {F' : C' ⥤ AddCommGrpCat.{w}} {R : C' ⥤ Type w} {Y : TimesBNat C ⥤ Type w}

/-- Under `e`, the action `γ` of `1 ∈ ℕ` is precomposition with `g`. -/
private lemma actionOne_comp_hom {E : C'} (hR : R.CorepresentableBy E) (e : incl C ⋙ Y ≅ ψ ⋙ R)
    (g : E ⟶ E)
    (hg : ∀ (c : C) (y : (incl C ⋙ Y).obj c),
      hR.homEquiv.symm (e.hom.app c ((actionOne Y).app c y)) =
        g ≫ hR.homEquiv.symm (e.hom.app c y)) :
    actionOne Y ≫ e.hom = e.hom ≫ ψ.whiskerLeft (hR.precompEndo g) := by
  ext c y
  exact (hR.homEquiv.symm_apply_eq.1 (hg c y)).trans (hR.precompEndo_app_apply g _ _).symm

/-- In degree `0`: the element `a` of `F'(ψ A)`, pulled back along the restriction
`(incl C).whiskerLeft q : Y₀ ⟶ Q` of `q`, is the element `F'(i) a` of `F'(E)`, restricted along
`ψ` and pulled back along `e`. -/
private lemma whiskerRight_whiskerLeft_incl_comp {A : C} {E : C'} (hR : R.CorepresentableBy E)
    {Q : C ⥤ Type w} (hQ : Q.CorepresentableBy A) (e : incl C ⋙ Y ≅ ψ ⋙ R) (i : ψ.obj A ⟶ E)
    (q : Y ⟶ proj C ⋙ Q)
    (hq : ∀ (c : C) (y : (incl C ⋙ Y).obj c),
      ψ.map (hQ.homEquiv.symm (q.app ((incl C).obj c) y)) = i ≫ hR.homEquiv.symm (e.hom.app c y))
    (a : F'.obj (ψ.obj A)) :
    whiskerRight ((incl C).whiskerLeft q) AddCommGrpCat.free ≫
        (hQ.freeHomAddEquiv (ψ ⋙ F')).symm a =
      whiskerRight e.hom AddCommGrpCat.free ≫
        ψ.whiskerLeft ((hR.freeHomAddEquiv F').symm (F'.map i a)) := by
  refine AddCommGrpCat.free_natTrans_ext fun c y ↦ ?_
  rw [AddCommGrpCat.freeMk_eq_of]
  calc _ = ((hQ.freeHomAddEquiv (ψ ⋙ F')).symm a).app c
        (FreeAddCommGroup.of (q.app ((incl C).obj c) y)) :=
        congrArg (((hQ.freeHomAddEquiv (ψ ⋙ F')).symm a).app c)
          (AddCommGrpCat.whiskerRight_free_app_of ((incl C).whiskerLeft q) c y)
    _ = F'.map (ψ.map (hQ.homEquiv.symm (q.app ((incl C).obj c) y))) a :=
        hQ.freeHomAddEquiv_symm_apply_app_of (ψ ⋙ F') a (q.app ((incl C).obj c) y)
    _ = F'.map (i ≫ hR.homEquiv.symm (e.hom.app c y)) a :=
        congrArg (fun f ↦ F'.map f a) (hq c y)
    _ = F'.map (hR.homEquiv.symm (e.hom.app c y)) (F'.map i a) :=
        Functor.map_comp_apply F' i _ a
    _ = ((hR.freeHomAddEquiv F').symm (F'.map i a)).app (ψ.obj c)
          (FreeAddCommGroup.of (e.hom.app c y)) :=
        (hR.freeHomAddEquiv_symm_apply_app_of F' (F'.map i a) (e.hom.app c y)).symm
    _ = _ := (congrArg (((hR.freeHomAddEquiv F').symm (F'.map i a)).app (ψ.obj c))
        (AddCommGrpCat.whiskerRight_free_app_of e.hom c y)).symm

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (TimesBNat C ⥤ AddCommGrpCat.{w})]
  [HasExt.{t''} (C' ⥤ AddCommGrpCat.{w})]

/-- The composite `Extⁿ(ℤ[R], F') ⟶ Extⁿ(ℤ[Y₀], F' ∘ ψ) ⟶ Extⁿ(ind ℤ[Y₀], F' ∘ ψ ∘ proj)` of the
comparison along `ψ` and `ℤ[e]` and the comparison along `indProj` of Shapiro's lemma. -/
private noncomputable def wangTheta (e : incl C ⋙ Y ≅ ψ ⋙ R) (n : ℕ) :
    Ext.{t''} (R ⋙ AddCommGrpCat.free) F' n →+
      Ext.{t'} ((ind C).obj (incl C ⋙ Y ⋙ AddCommGrpCat.free)) (proj C ⋙ ψ ⋙ F') n :=
  (extComparison.{t, t'} (proj C) (𝟙 (proj C ⋙ ψ ⋙ F'))
      (indProj (incl C ⋙ Y ⋙ AddCommGrpCat.free)) n).comp
    (extComparison.{t'', t} (N := R ⋙ AddCommGrpCat.free) (N' := incl C ⋙ Y ⋙ AddCommGrpCat.free)
      ψ (𝟙 (ψ ⋙ F')) (whiskerRight e.hom AddCommGrpCat.free) n)

private lemma wangTheta_apply (e : incl C ⋙ Y ≅ ψ ⋙ R) (n : ℕ)
    (y : Ext.{t''} (R ⋙ AddCommGrpCat.free) F' n) :
    wangTheta e n y = extComparison.{t, t'} (proj C) (𝟙 (proj C ⋙ ψ ⋙ F'))
      (indProj (incl C ⋙ Y ⋙ AddCommGrpCat.free)) n
        (extComparison.{t'', t} (N := R ⋙ AddCommGrpCat.free)
          (N' := incl C ⋙ Y ⋙ AddCommGrpCat.free) ψ (𝟙 (ψ ⋙ F'))
          (whiskerRight e.hom AddCommGrpCat.free) n y) :=
  rfl

private lemma wangTheta_bijective (e : incl C ⋙ Y ≅ ψ ⋙ R)
    (hF' : IsExtComparisonBijective.{t'', t} (N := R ⋙ AddCommGrpCat.free) ψ
      (𝟙 (ψ ⋙ F')) (𝟙 (ψ ⋙ R ⋙ AddCommGrpCat.free))) (n : ℕ) :
    Function.Bijective (wangTheta (F' := F') e n) :=
  ((isExtComparisonBijective_indProj.{t, t'} (incl C ⋙ Y ⋙ AddCommGrpCat.free)
    (ψ ⋙ F')).bijective n).comp
    -- The comparison along `ψ` and `ℤ[e]` is that along `ψ` and `𝟙`, composed with that along
    -- `𝟭 C` and the isomorphism `ℤ[e]`: whiskering by `𝟭 C` and composing with `𝟙` are the
    -- identity by definition.
    ((hF'.comp (isExtComparisonBijective_id_of_isIso.{t} (𝟙 (ψ ⋙ F'))
      (whiskerRight e.hom AddCommGrpCat.free))).bijective n)

/-- **Pull-back along the Wang differential.** Through `wangTheta`, pull-back along the first map
of the Wang sequence is pull-back along `ℤ[hR.precompEndo g]` minus the identity. -/
private lemma mk₀_wangSub_comp_wangTheta {E : C'} (hR : R.CorepresentableBy E)
    (e : incl C ⋙ Y ≅ ψ ⋙ R) (g : E ⟶ E)
    (hg : actionOne Y ≫ e.hom = e.hom ≫ ψ.whiskerLeft (hR.precompEndo g)) {n : ℕ}
    (y : Ext.{t''} (R ⋙ AddCommGrpCat.free) F' n) :
    (Ext.mk₀ (wangSub (Y ⋙ AddCommGrpCat.free))).comp (wangTheta e n y) (zero_add n) =
      wangTheta e n ((Ext.mk₀ (whiskerRight (hR.precompEndo g) AddCommGrpCat.free)).comp y
        (zero_add n)) - wangTheta e n y := by
  have hγ : actionOne (Y ⋙ AddCommGrpCat.free) ≫ whiskerRight e.hom AddCommGrpCat.free =
      whiskerRight e.hom AddCommGrpCat.free ≫
        ψ.whiskerLeft (whiskerRight (hR.precompEndo g) AddCommGrpCat.free) := by
    rw [actionOne_comp, ← whiskerRight_comp, hg, whiskerRight_comp]
    -- `ℤ[ψ.whiskerLeft p]` and `ψ.whiskerLeft ℤ[p]` both have the components `ℤ[p_{ψ c}]`.
    rfl
  simp only [wangTheta_apply]
  rw [mk₀_comp_extComparison (proj C) _ (wangSub_comp_indProj _), Ext.mk₀_sub, Ext.sub_comp,
    Ext.mk₀_id_comp, _root_.map_sub, mk₀_comp_extComparison ψ _ hγ]

/-- `ind ℤ[Y₀]` has no cohomology in positive degrees. -/
private lemma ext_ind_eq_zero {E : C'} (hR : R.CorepresentableBy E) (e : incl C ⋙ Y ≅ ψ ⋙ R)
    (hF' : IsExtComparisonBijective.{t'', t} (N := R ⋙ AddCommGrpCat.free) ψ
      (𝟙 (ψ ⋙ F')) (𝟙 (ψ ⋙ R ⋙ AddCommGrpCat.free))) {n : ℕ}
    (z : Ext.{t'} ((ind C).obj (incl C ⋙ Y ⋙ AddCommGrpCat.free)) (proj C ⋙ ψ ⋙ F') (n + 1)) :
    z = 0 := by
  have := hR.isCorepresentable
  obtain ⟨y, rfl⟩ := (wangTheta_bijective e hF' (n + 1)).2 z
  exact (congrArg (wangTheta e (n + 1)) (Ext.eq_zero_of_projective y)).trans (_root_.map_zero _)

/-- In degree `0`, pull-back along the first map of the Wang sequence is onto. -/
private lemma exists_mk₀_wangSub_comp_eq {E : C'} (hR : R.CorepresentableBy E)
    (e : incl C ⋙ Y ≅ ψ ⋙ R) (g : E ⟶ E)
    (hg : actionOne Y ≫ e.hom = e.hom ≫ ψ.whiskerLeft (hR.precompEndo g))
    (hF' : IsExtComparisonBijective.{t'', t} (N := R ⋙ AddCommGrpCat.free) ψ
      (𝟙 (ψ ⋙ F')) (𝟙 (ψ ⋙ R ⋙ AddCommGrpCat.free)))
    (hK : Function.Surjective fun z ↦ F'.map g z - z)
    (z : Ext.{t'} ((ind C).obj (incl C ⋙ Y ⋙ AddCommGrpCat.free)) (proj C ⋙ ψ ⋙ F') 0) :
    ∃ w : Ext.{t'} ((ind C).obj (incl C ⋙ Y ⋙ AddCommGrpCat.free)) (proj C ⋙ ψ ⋙ F') 0,
      (Ext.mk₀ (wangSub (Y ⋙ AddCommGrpCat.free))).comp w (zero_add 0) = z := by
  obtain ⟨y, rfl⟩ := (wangTheta_bijective e hF' 0).2 z
  obtain ⟨b, hb⟩ := hK (hR.extZeroAddEquiv F' y)
  refine ⟨wangTheta e 0 ((hR.extZeroAddEquiv F').symm b), ?_⟩
  rw [mk₀_wangSub_comp_wangTheta hR e g hg, ← _root_.map_sub]
  congr 1
  apply (hR.extZeroAddEquiv F').injective
  rw [_root_.map_sub, Functor.CorepresentableBy.extZeroAddEquiv_mk₀_whiskerRight_precompEndo_comp,
    AddEquiv.apply_symm_apply]
  exact hb

/-- `ℤ[Y]` has no cohomology in positive degrees: by the Wang sequence, its cohomology in degree
`n + 1` is cut out of that of `ind ℤ[Y₀]` in degree `n + 1` and the cokernel of pull-back along
the first map of the Wang sequence in degree `n`. -/
private lemma ext_free_eq_zero {E : C'} (hR : R.CorepresentableBy E)
    (e : incl C ⋙ Y ≅ ψ ⋙ R) (g : E ⟶ E)
    (hg : actionOne Y ≫ e.hom = e.hom ≫ ψ.whiskerLeft (hR.precompEndo g))
    (hF' : IsExtComparisonBijective.{t'', t} (N := R ⋙ AddCommGrpCat.free) ψ
      (𝟙 (ψ ⋙ F')) (𝟙 (ψ ⋙ R ⋙ AddCommGrpCat.free)))
    (hK : Function.Surjective fun z ↦ F'.map g z - z) {n : ℕ}
    (z : Ext.{t'} (Y ⋙ AddCommGrpCat.free) (proj C ⋙ ψ ⋙ F') (n + 1)) : z = 0 := by
  obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₃
    (shortExact_wangComplex (Y ⋙ AddCommGrpCat.free)) _ z (ext_ind_eq_zero hR e hF' _)
    (add_comm 1 n)
  cases n with
  | zero =>
    obtain ⟨w, rfl⟩ := exists_mk₀_wangSub_comp_eq hR e g hg hF' hK x
    exact (shortExact_wangComplex _).extClass_comp_assoc w
  | succ n => rw [ext_ind_eq_zero hR e hF' x, Ext.comp_zero]

/-- In degree `0`, the line map of `q` followed by pull-back along `ind ℤ[Y₀] ⟶ ℤ[Y]` is `F'(i)`,
read through `wangTheta` and the additive Yoneda lemma for `R` and for `Q`. -/
private lemma mk₀_wangPow_comp_extComparison {A : C} {E : C'}
    (hR : R.CorepresentableBy E) {Q : C ⥤ Type w} (hQ : Q.CorepresentableBy A)
    (e : incl C ⋙ Y ≅ ψ ⋙ R) (i : ψ.obj A ⟶ E) (q : Y ⟶ proj C ⋙ Q)
    (hq : ∀ (c : C) (y : (incl C ⋙ Y).obj c),
      ψ.map (hQ.homEquiv.symm (q.app ((incl C).obj c) y)) = i ≫ hR.homEquiv.symm (e.hom.app c y))
    (a : F'.obj (ψ.obj A)) :
    (Ext.mk₀ (wangPow (Y ⋙ AddCommGrpCat.free))).comp
        (extComparison.{t, t'} (N := Q ⋙ AddCommGrpCat.free) (proj C) (𝟙 (proj C ⋙ ψ ⋙ F'))
          (whiskerRight q AddCommGrpCat.free) 0
          (Ext.mk₀ ((hQ.freeHomAddEquiv (ψ ⋙ F')).symm a))) (zero_add 0) =
      wangTheta e 0 (Ext.mk₀ ((hR.freeHomAddEquiv F').symm (F'.map i a))) := by
  rw [mk₀_comp_extComparison (proj C) _ (wangPow_comp (N := Q ⋙ AddCommGrpCat.free)
      (whiskerRight q AddCommGrpCat.free)),
    Ext.mk₀_comp_mk₀, wangTheta_apply, extComparison_mk₀ ψ, Category.comp_id]
  exact congrArg (fun f ↦ extComparison.{t, t'} (proj C) (𝟙 (proj C ⋙ ψ ⋙ F'))
    (indProj (incl C ⋙ Y ⋙ AddCommGrpCat.free)) 0 (Ext.mk₀ f))
    (whiskerRight_whiskerLeft_incl_comp hR hQ e i q hq a)

/-- The pull-back to `ind ℤ[Y₀]` of a class of `ℤ[Y]` in degree `0` is fixed by `F'(g)`, read
through `wangTheta` and the additive Yoneda lemma: the first map of the Wang sequence kills it. -/
private lemma map_extZeroAddEquiv_eq_of_wangTheta_eq {E : C'} (hR : R.CorepresentableBy E)
    (e : incl C ⋙ Y ≅ ψ ⋙ R) (g : E ⟶ E)
    (hg : actionOne Y ≫ e.hom = e.hom ≫ ψ.whiskerLeft (hR.precompEndo g))
    (hF' : IsExtComparisonBijective.{t'', t} (N := R ⋙ AddCommGrpCat.free) ψ
      (𝟙 (ψ ⋙ F')) (𝟙 (ψ ⋙ R ⋙ AddCommGrpCat.free)))
    (z : Ext.{t'} (Y ⋙ AddCommGrpCat.free) (proj C ⋙ ψ ⋙ F') 0)
    (y : Ext.{t''} (R ⋙ AddCommGrpCat.free) F' 0)
    (hy : wangTheta e 0 y = (Ext.mk₀ (wangPow (Y ⋙ AddCommGrpCat.free))).comp z (zero_add 0)) :
    F'.map g (hR.extZeroAddEquiv F' y) = hR.extZeroAddEquiv F' y := by
  rw [← Functor.CorepresentableBy.extZeroAddEquiv_mk₀_whiskerRight_precompEndo_comp]
  congr 1
  refine (wangTheta_bijective e hF' 0).1 (sub_eq_zero.1 ?_)
  rw [← mk₀_wangSub_comp_wangTheta hR e g hg, hy, Ext.mk₀_comp_mk₀_assoc, wangSub_comp_wangPow,
    Ext.mk₀_zero, Ext.zero_comp]

/-- **A criterion for lines.** Let `ψ : C ⥤ C'`, `A : C`, `E : C'`, `F' : C' ⥤ AddCommGrpCat`, and
let `R` and `Q` be corepresented by `E` and `A`. Let `Y` be a functor on `C × Bℕ` whose restriction
to `C` is identified by `e` with `R ∘ ψ = Hom(E, ψ -)`, the action `γ` of `1 ∈ ℕ` becoming
precomposition with `g : E ⟶ E`, and let `q : Y ⟶ Q` be induced by `i : ψ A ⟶ E`, in the sense
that `ψ (q y) = i ≫ y` for `y : E ⟶ ψ c`. If `F'` is acyclic at `E` along `ψ` (restriction along
`ψ` is bijective on `Extⁿ(ℤ[R], F')` for every `n`) and `F'(i)`, `F'(g)` are Koszul-exact, then `q`
is a line for `F' ∘ ψ`. -/
theorem IsLineFor.of_koszulExact {A : C} {E : C'} (hR : R.CorepresentableBy E) {Q : C ⥤ Type w}
    (hQ : Q.CorepresentableBy A) (e : incl C ⋙ Y ≅ ψ ⋙ R) (g : E ⟶ E) (i : ψ.obj A ⟶ E)
    (hg : ∀ (c : C) (y : (incl C ⋙ Y).obj c),
      hR.homEquiv.symm (e.hom.app c ((actionOne Y).app c y)) =
        g ≫ hR.homEquiv.symm (e.hom.app c y))
    (q : Y ⟶ proj C ⋙ Q)
    (hq : ∀ (c : C) (y : (incl C ⋙ Y).obj c),
      ψ.map (hQ.homEquiv.symm (q.app ((incl C).obj c) y)) = i ≫ hR.homEquiv.symm (e.hom.app c y))
    (hF' : IsExtComparisonBijective.{t'', t} (N := R ⋙ AddCommGrpCat.free) ψ
      (𝟙 (ψ ⋙ F')) (𝟙 (ψ ⋙ R ⋙ AddCommGrpCat.free)))
    (hK : Function.KoszulExact (F'.map i) (F'.map g)) :
    IsLineFor.{t, t'} (ψ ⋙ F') q := by
  have hg' := actionOne_comp_hom hR e g hg
  have hΘ := wangTheta_bijective e hF' 0
  have := hQ.isCorepresentable
  have := (shortExact_wangComplex (Y ⋙ AddCommGrpCat.free)).epi_g
  -- Through the additive Yoneda lemma for `Q`, in degree `0` the line map of `q` followed by the
  -- injective pull-back along `ind ℤ[Y₀] ⟶ ℤ[Y]` is `wangTheta` after `F'(i)`.
  let Υ : F'.obj (ψ.obj A) ≃+ Ext.{t} (Q ⋙ AddCommGrpCat.free) (ψ ⋙ F') 0 :=
    (hQ.extZeroAddEquiv (ψ ⋙ F')).symm
  have hp₀ : Function.Injective fun z : Ext.{t'} (Y ⋙ AddCommGrpCat.free) (proj C ⋙ ψ ⋙ F') 0 ↦
      (Ext.mk₀ (wangPow (Y ⋙ AddCommGrpCat.free))).comp z (zero_add 0) :=
    Ext.precomp_mk₀_injective_of_epi _ _
  refine ((isLineFor_iff _ _).trans (isExtComparisonBijective_iff _ _ _)).2 fun n ↦ ?_
  cases n with
  | zero =>
    refine ⟨fun x x' hxx' ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Υ.surjective x
      obtain ⟨a', rfl⟩ := Υ.surjective x'
      have h := congrArg (fun z ↦ (Ext.mk₀ (wangPow (Y ⋙ AddCommGrpCat.free))).comp z
        (zero_add 0)) hxx'
      simp only [Υ, Functor.CorepresentableBy.extZeroAddEquiv_symm_apply,
        mk₀_wangPow_comp_extComparison hR hQ e i q hq] at h
      rw [hK.injective ((hR.freeHomAddEquiv F').symm.injective (Ext.mk₀_bijective _ _ |>.1
        (hΘ.1 h)))]
    · obtain ⟨y, hy⟩ := hΘ.2 ((Ext.mk₀ (wangPow (Y ⋙ AddCommGrpCat.free))).comp z (zero_add 0))
      -- `y` is fixed by `F'(g)`, hence comes from `F'(ψ A)`.
      obtain ⟨a, ha⟩ := hK.mem_range_of_apply_eq
        (map_extZeroAddEquiv_eq_of_wangTheta_eq hR e g hg' hF' z y hy)
      refine ⟨Υ a, hp₀ ?_⟩
      simp only [Υ, Functor.CorepresentableBy.extZeroAddEquiv_symm_apply,
        mk₀_wangPow_comp_extComparison hR hQ e i q hq, ha]
      rw [← hy, ← Functor.CorepresentableBy.extZeroAddEquiv_symm_apply,
        AddEquiv.symm_apply_apply]
  | succ n =>
    exact ⟨fun x x' _ ↦ (Ext.eq_zero_of_projective x).trans (Ext.eq_zero_of_projective x').symm,
      fun z ↦ ⟨0, (_root_.map_zero _).trans
        (ext_free_eq_zero hR e g hg' hF' hK.surjective_sub z).symm⟩⟩

end CategoryTheory.TimesBNat
