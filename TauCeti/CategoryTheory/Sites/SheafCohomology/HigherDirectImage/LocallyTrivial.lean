/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ULift.Detection

/-!
# Classes equalized over `X ×_Y X` are locally trivial over `Y`

Let `(C, J)` be a site, `f : X ⟶ Y` a morphism of `C` along which pullbacks exist, and `F` an
abelian sheaf on `C`, with values in `AddCommGrpCat.{max w v}` so that the big sites of a scheme
are included. Cohomology of an object `U` is `Hⁿ(U, F) = Extⁿ(ℤ_U, F)` for the free abelian sheaf
`ℤ_U = TauCeti.CategoryTheory.uliftFreeYonedaSheafFunctor J U`, and a class restricts along
`U' ⟶ U` by precomposition with `ℤ_{U'} ⟶ ℤ_U`.

The presheaf `CategoryTheory.Sheaf.higherDirectImagePresheaf F f n` on the localized site
`(Over Y, J.over Y)` sends `V ⟶ Y` to `Hⁿ(V ×_Y X, F)`. Its sheafification is the higher direct
image `Rⁿ f_* (F|_X)` along the morphism of localized sites `C/X ⟶ C/Y` (Stacks, Lemmas 21.7.1
(03F3) and 21.7.4 (072W)). This file proves two facts about it.

* A class `ξ ∈ Hⁿ⁺¹(V, F)` of positive degree pulled back to `V ×_Y X` vanishes locally on `V`
  (`CategoryTheory.Sheaf.higherDirectImagePresheaf_equalizerSieve_zero_mem`): on a covering sieve
  of `V` the class `ξ` itself vanishes, by
  `TauCeti.CategoryTheory.exists_mem_ext_uliftFreeYonedaSheaf_restrict_eq_zero`.
* **Stacks, Lemma 21.30.6 (0EZD).** Let `θ ∈ Hⁿ⁺¹(X, F)` have equal pullbacks along the two
  projections `X ×_Y X ⟶ X`. If a sheaf `G` on `Over Y` receiving a locally injective map from
  `higherDirectImagePresheaf F f (n + 1)`, such as its sheafification, has injective restriction
  `G(Y) ⟶ G(X)`, then `θ` restricts to zero on `V ×_Y X` for every member `V ⟶ Y` of some covering
  sieve of `Y` (`CategoryTheory.Sheaf.exists_mem_ext_pullbackSnd_eq_zero_of_isLocallyInjective`,
  and `CategoryTheory.Sheaf.exists_mem_ext_pullbackSnd_eq_zero` for the sheafification).

The proof of the second follows Stacks. Over `X`, the restriction of `θ` to `X ×_Y X` along the
second projection is its pullback along the first, a class pulled back from the base, so it
vanishes locally and its image in `G(X)` is zero. That image is the restriction of the image
`θ_Y ∈ G(Y)` of `θ`, so `θ_Y = 0` by injectivity, and since the map to `G` is locally injective, `θ`
vanishes locally on `Y` in `higherDirectImagePresheaf F f (n + 1)`.

In the comparison of two topologies `τ' ⊆ τ` of Stacks, Section 21.30 (0EZ1), `J` is the coarser
topology `τ'`, `f` is a morphism of the class `𝒫` with `{X ⟶ Y}` a `τ`-covering, and the
injectivity of `G(Y) ⟶ G(X)` for `G = R^{n+1} f_* (F|_X)` holds because `G` lies in `𝒜'_Y` and is
a `τ`-sheaf (Situation 21.30.1 (3), (4)). The lemma is the second input, with Lemma 21.30.5
(`CategoryTheory.Sheaf.H.mem_range_lerayEdge_iff`), of the induction `(V_n) ⇒ (V_{n+1})` of
Lemma 21.30.7, which compares the cohomology of the big fppf and the big étale sites of a scheme
(Stacks, Lemmas 59.100.5–59.100.6).

## Main declarations

* `CategoryTheory.Sheaf.higherDirectImagePresheaf`: the presheaf `V ↦ Hⁿ(V ×_Y X, F)` on
  `Over Y`, with restriction maps described by
  `CategoryTheory.Sheaf.higherDirectImagePresheaf_map_pullbackFst` and
  `CategoryTheory.Sheaf.higherDirectImagePresheaf_map_pullbackSnd` on classes pulled back along
  the two projections.
* `CategoryTheory.Sheaf.higherDirectImagePresheaf_equalizerSieve_zero_mem`: classes pulled back
  from the base vanish locally.
* `CategoryTheory.Sheaf.exists_mem_ext_pullbackSnd_eq_zero_of_isLocallyInjective`,
  `CategoryTheory.Sheaf.exists_mem_ext_pullbackSnd_eq_zero`: Stacks, Lemma 21.30.6.

## References

* [Stacks Project, Lemma 21.30.6](https://stacks.math.columbia.edu/tag/0EZD).
* [Stacks Project, Section 21.30](https://stacks.math.columbia.edu/tag/0EZ1), *Comparing two
  topologies*.
* [Stacks Project, Lemma 21.7.1](https://stacks.math.columbia.edu/tag/03F3).
* [Stacks Project, Lemma 21.7.4](https://stacks.math.columbia.edu/tag/072W).
-/

public noncomputable section

open CategoryTheory Limits Opposite Abelian TauCeti.CategoryTheory

universe w v

namespace CategoryTheory.Sheaf

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
  (F : Sheaf J AddCommGrpCat.{max w v}) {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f] (n : ℕ)

/-- The presheaf `V ↦ Hⁿ(V ×_Y X, F)` on the localized site `Over Y`, for a morphism
`f : X ⟶ Y`. A morphism `V' ⟶ V` over `Y` acts by restriction along `V' ×_Y X ⟶ V ×_Y X`. By
Stacks, Lemmas 21.7.1 and 21.7.4, its sheafification for `J.over Y` is the higher direct image
`Rⁿ f_* (F|_X)` along the morphism of localized sites `C/X ⟶ C/Y`.

Like Mathlib's `CategoryTheory.Sheaf.cohomologyPresheaf`, this is an abbreviation, so that a
section over `V` is literally a class in `Extⁿ(ℤ_{V ×_Y X}, F)`. -/
abbrev higherDirectImagePresheaf : (Over Y)ᵒᵖ ⥤ AddCommGrpCat.{max w v} where
  obj V := AddCommGrpCat.of
    (Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj (pullback V.unop.hom f)) F n)
  map {V V'} k := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x ↦
    (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map
      (pullback.lift (pullback.fst V'.unop.hom f ≫ k.unop.left) (pullback.snd V'.unop.hom f)
        (by simp [pullback.condition])))).comp x (zero_add n)) (by simp))
  map_id V := by
    ext x
    simp
  map_comp k k' := by
    ext x
    simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp,
      Function.comp_apply, AddMonoidHom.mk'_apply, Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp]
    congr 3
    ext <;> simp

/-- The restriction maps of `higherDirectImagePresheaf` are precomposition with the maps
`V' ×_Y X ⟶ V ×_Y X` of free sheaves. -/
lemma higherDirectImagePresheaf_map_apply {V V' : (Over Y)ᵒᵖ} (k : V ⟶ V')
    (x : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj (pullback V.unop.hom f)) F n) :
    (F.higherDirectImagePresheaf f n).map k x =
      (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map
        (pullback.lift (pullback.fst V'.unop.hom f ≫ k.unop.left) (pullback.snd V'.unop.hom f)
          (by simp [pullback.condition])))).comp x (zero_add n) :=
  (rfl)

/-- Restricting a class pulled back from `V'` along `V' ×_Y X ⟶ V'` to `V ×_Y X` is pulling back
its restriction to `V` along `V ×_Y X ⟶ V`. -/
lemma higherDirectImagePresheaf_map_pullbackFst {V V' : Over Y} (k : V ⟶ V')
    (ξ : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj V'.left) F n) :
    (F.higherDirectImagePresheaf f n).map k.op
      ((Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map (pullback.fst V'.hom f))).comp ξ
        (zero_add n)) =
      (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map (pullback.fst V.hom f))).comp
        ((Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map k.left)).comp ξ (zero_add n))
        (zero_add n) := by
  rw [higherDirectImagePresheaf_map_apply, Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp,
    pullback.lift_fst, Functor.map_comp, ← Ext.mk₀_comp_mk₀_assoc, Quiver.Hom.unop_op]

/-- Restricting a class pulled back from `X` along `V' ×_Y X ⟶ X` to `V ×_Y X` is pulling it back
along `V ×_Y X ⟶ X`. -/
lemma higherDirectImagePresheaf_map_pullbackSnd {V V' : Over Y} (k : V ⟶ V')
    (θ : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj X) F n) :
    (F.higherDirectImagePresheaf f n).map k.op
      ((Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map (pullback.snd V'.hom f))).comp θ
        (zero_add n)) =
      (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map (pullback.snd V.hom f))).comp θ
        (zero_add n) := by
  rw [higherDirectImagePresheaf_map_apply, Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp,
    pullback.lift_snd]

variable {F f n}

/-- **Classes pulled back from the base vanish locally.** For `V` over `Y` and a class
`ξ ∈ Hⁿ⁺¹(V, F)` of positive degree, the pullback of `ξ` along `V ×_Y X ⟶ V` restricts to zero on
the members of a covering sieve of `V` in `J.over Y`. So its image in the sheafification of
`higherDirectImagePresheaf F f (n + 1)`, the higher direct image `Rⁿ⁺¹ f_* (F|_X)`, is zero. -/
theorem higherDirectImagePresheaf_equalizerSieve_zero_mem (V : Over Y)
    (ξ : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj V.left) F (n + 1)) :
    Presheaf.equalizerSieve (F := F.higherDirectImagePresheaf f (n + 1)) (X := op V)
      ((Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map (pullback.fst V.hom f))).comp ξ
        (zero_add _)) 0 ∈ J.over Y V := by
  obtain ⟨S, hS, hξ⟩ := exists_mem_ext_uliftFreeYonedaSheaf_restrict_eq_zero ξ
  rw [GrothendieckTopology.mem_over_iff]
  refine J.superset_covering (fun W h hh ↦ ?_) hS
  rw [Sieve.overEquiv_iff, Presheaf.equalizerSieve_apply, map_zero,
    higherDirectImagePresheaf_map_pullbackFst]
  dsimp only [Over.homMk_left]
  rw [hξ h hh, Ext.comp_zero]

/-- **Classes equalized over `X ×_Y X` are locally trivial over `Y`** (Stacks, Lemma 21.30.6). Let
`θ ∈ Hⁿ⁺¹(X, F)` have equal pullbacks along the two projections `X ×_Y X ⟶ X`, and let
`φ : higherDirectImagePresheaf F f (n + 1) ⟶ G` be a locally injective map to a sheaf on
`Over Y` whose restriction `G(Y) ⟶ G(X)` along `f` is injective. Then `θ` restricts to zero on
`V ×_Y X` for every member `V ⟶ Y` of some covering sieve of `Y`. -/
theorem exists_mem_ext_pullbackSnd_eq_zero_of_isLocallyInjective
    {G : Sheaf (J.over Y) AddCommGrpCat.{max w v}}
    (φ : F.higherDirectImagePresheaf f (n + 1) ⟶ G.obj)
    [Presheaf.IsLocallyInjective (J.over Y) φ]
    (hG : Function.Injective (G.obj.map (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 Y)).op))
    (θ : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj X) F (n + 1))
    (hθ : (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map (pullback.fst f f))).comp θ
        (zero_add _) =
      (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map (pullback.snd f f))).comp θ
        (zero_add _)) :
    ∃ R ∈ J Y, ∀ ⦃V : C⦄ (g : V ⟶ Y), R g →
      (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map (pullback.snd g f))).comp θ
        (zero_add _) = 0 := by
  let P := F.higherDirectImagePresheaf f (n + 1)
  let T : Over Y := Over.mk (𝟙 Y)
  let θY : P.obj (op T) :=
    (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map (pullback.snd T.hom f))).comp θ (zero_add _)
  -- the restriction of `θ` to `X ×_Y X`, a class pulled back from `X`, vanishes locally on `X`
  have h₁ : φ.app _ (P.map (Over.homMk f : Over.mk f ⟶ T).op θY) = 0 := by
    have e : P.map (Over.homMk f : Over.mk f ⟶ T).op θY =
        (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map (pullback.fst f f))).comp θ
          (zero_add _) := by
      rw [higherDirectImagePresheaf_map_pullbackSnd]
      exact hθ.symm
    have hx : Presheaf.equalizerSieve (F := P)
        (P.map (Over.homMk f : Over.mk f ⟶ T).op θY) 0 ∈ J.over Y (Over.mk f) := by
      rw [e]
      exact higherDirectImagePresheaf_equalizerSieve_zero_mem (Over.mk f) θ
    refine (Sheaf.isSeparated G _ _ hx _ _ fun W h hh ↦ ?_).trans (map_zero (φ.app _).hom)
    rw [← NatTrans.naturality_apply φ, ← NatTrans.naturality_apply φ]
    exact congrArg (φ.app _) hh
  -- so the image of `θ` in `G(Y)` restricts to zero on `X`, and is zero
  have h₂ : φ.app _ θY = φ.app _ 0 := by
    rw [map_zero]
    apply hG
    rw [map_zero, ← NatTrans.naturality_apply φ]
    exact h₁
  -- as `φ` is locally injective, `θ` vanishes on `V ×_Y X` for the members `V` of a covering of `Y`
  have hR := Presheaf.equalizerSieve_mem (J.over Y) φ θY 0 h₂
  rw [GrothendieckTopology.mem_over_iff] at hR
  refine ⟨_, hR, fun V g hg ↦ ?_⟩
  rw [Sieve.overEquiv_iff] at hg
  let k : Over.mk g ⟶ Over.mk (g ≫ 𝟙 Y) := Over.homMk (𝟙 V)
  let k' : Over.mk (g ≫ 𝟙 Y) ⟶ T := Over.homMk g
  have h₃ : P.map (k ≫ k').op θY = P.map (k ≫ k').op 0 :=
    (Presheaf.equalizerSieve θY 0).downward_closed hg k
  rwa [map_zero, higherDirectImagePresheaf_map_pullbackSnd] at h₃

/-- **Classes equalized over `X ×_Y X` are locally trivial over `Y`** (Stacks, Lemma 21.30.6), for
the sheafification of `higherDirectImagePresheaf F f (n + 1)`, the higher direct image
`Rⁿ⁺¹ f_* (F|_X)`. If its restriction from `Y` to `X` is injective, every `θ ∈ Hⁿ⁺¹(X, F)` with
equal pullbacks along the two projections `X ×_Y X ⟶ X` restricts to zero on `V ×_Y X` for the
members `V ⟶ Y` of some covering sieve of `Y`. -/
theorem exists_mem_ext_pullbackSnd_eq_zero
    (hG : Function.Injective (((presheafToSheaf (J.over Y) AddCommGrpCat.{max w v}).obj
      (F.higherDirectImagePresheaf f (n + 1))).obj.map
        (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 Y)).op))
    (θ : Ext.{max w v} ((uliftFreeYonedaSheafFunctor.{w} J).obj X) F (n + 1))
    (hθ : (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map (pullback.fst f f))).comp θ
        (zero_add _) =
      (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map (pullback.snd f f))).comp θ
        (zero_add _)) :
    ∃ R ∈ J Y, ∀ ⦃V : C⦄ (g : V ⟶ Y), R g →
      (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{w} J).map (pullback.snd g f))).comp θ
        (zero_add _) = 0 :=
  exists_mem_ext_pullbackSnd_eq_zero_of_isLocallyInjective
    (toSheafify (J.over Y) (F.higherDirectImagePresheaf f (n + 1))) hG θ hθ

end CategoryTheory.Sheaf
