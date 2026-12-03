/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Nakayama

import TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.FiniteFree
import TauCeti.CategoryTheory.Preadditive.ModCat.Projective
import TauCeti.CategoryTheory.Preadditive.Radical.Functor

/-!
# The radical of a projective module over a preadditive category

For a preadditive category `C`, the radical `J(C)` acts on every module `M : ModCat C`, giving the
submodule `J(C) · M`. This file describes `J(C) · P` for a projective module `P` over an
essentially small `C`, with no hypothesis on `J(C)` such as T-nilpotence, and without assuming
that `P` is finitely generated.

* An element of `P` at `c`, viewed as a morphism `f : Hom(-, c) ⟶ P`, lies in `J(C) · P` exactly
  when `f` lies in the radical of the category `ModCat C`.
* Every superfluous submodule of `P` lies in `J(C) · P`, since a morphism from a representable
  with image in a superfluous submodule of a projective module is radical.
* **Bass's theorem**: `J(C) · P = P` only when `P = 0`.

For finitely generated `P` the last statement is Nakayama's lemma
(`TauCeti.ModCat.isSuperfluous_jacobson_smul_of_isFinitelyGeneratedFunctor`). In general, a
morphism `Hom(-, c) ⟶ P` factors through a finite sum `V` of representables as `f = f ≫ s ≫ r`
with `s : P ⟶ V` and `r : V ⟶ P`, and if `J(C) · P = P` then `𝟙 V - r ≫ s` is invertible by
Nakayama's lemma on `V`, which forces `f ≫ s = 0` and hence `f = 0`.

## Main results

* `TauCeti.ModCat.range_le_jacobson_smul_iff_mem_jacobsonRadical`: a morphism from a
  representable to a projective module has image in `J(C) · P` exactly when it lies in the
  radical of `ModCat C`.
* `TauCeti.ModCat.le_jacobson_smul_of_isSuperfluous`: every superfluous submodule of a
  projective module `P` lies in `J(C) · P`.
* `TauCeti.ModCat.jacobson_smul_eq_top_iff_isZero` and
  `TauCeti.ModCat.jacobson_smul_ne_top_of_projective`: for projective `P`, `J(C) · P = P` holds
  only for `P = 0`.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488, Proposition 2.7, p. 474.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Springer GTM 131 (2001),
  (24.4) (1), p. 359, and Theorem (24.7), p. 360, for right modules over a ring.
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A morphism from a representable module whose image lies in `J(C) · M` lies in the radical of
the category of modules. -/
theorem mem_jacobsonRadical_of_range_le_jacobson_smul {M : ModCat.{v} C} {c : C}
    {f : (yoneda C).obj c ⟶ M}
    (hf : Submodule.range f ≤ (jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul M) :
    f ∈ jacobsonRadical ((yoneda C).obj c) M := by
  -- The element of `M` represented by `f` is a sum of elements `M(g)(y)` with `g` radical, and
  -- the morphism representing each `M(g)(y)` factors through the radical morphism `Hom(-, g)`.
  rw [Submodule.range_yoneda, Submodule.spanSingleton_le_iff] at hf
  obtain ⟨n, Y, g, y, hg, hsum⟩ := (LeftMorphismIdeal.mem_smul_iff_exists_sum _ M).1 hf
  have hmap {d : C} (g : c ⟶ d) (y : M.obj.obj (op d)) :
      yonedaHomEquiv.symm (M.obj.map g.op y) = (yoneda C).map g ≫ yonedaHomEquiv.symm y := by
    apply yonedaHomEquiv.injective
    rw [AddEquiv.apply_symm_apply, yonedaHomEquiv_comp, yonedaHomEquiv_apply]
    simp
  rw [← yonedaHomEquiv.symm_apply_apply f, ← hsum, map_sum]
  refine AddSubgroup.sum_mem _ fun i _ ↦ ?_
  rw [← Quiver.Hom.op_unop (g i), hmap]
  refine comp_mem_jacobsonRadical_right ?_ _
  rw [Functor.map_mem_jacobsonRadical_iff]
  simpa using hg i

/-- **The radical of a projective module.** Over an essentially small preadditive category, a
morphism from a representable module to a projective module `P` has image in `J(C) · P` exactly
when it lies in the radical of the category of modules. -/
theorem range_le_jacobson_smul_iff_mem_jacobsonRadical [EssentiallySmall.{v} C]
    {P : ModCat.{v} C} [Projective P] {c : C} {f : (yoneda C).obj c ⟶ P} :
    Submodule.range f ≤ (jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul P ↔
      f ∈ jacobsonRadical ((yoneda C).obj c) P := by
  refine ⟨mem_jacobsonRadical_of_range_le_jacobson_smul, fun hf ↦ ?_⟩
  -- Write `f = f ≫ s ≫ r` through a finite biproduct `V` of representables. Each component
  -- `Hom(-, c) ⟶ Hom(-, Y j)` of `f ≫ s` is radical, hence induced by a radical morphism of `C`,
  -- whose image lies in `J(C) · Hom(-, Y j)`; so each summand of `f` has image in `J(C) · P`.
  obtain ⟨V, hV, s, r, hsr⟩ := exists_finiteFree_factorization_fixing_map_of_projective
    (isFinitelyGeneratedFunctor_preadditiveYoneda_obj c) f
  obtain ⟨n, Y, ⟨e⟩⟩ := isFiniteFree_iff_exists_iso_biproduct.1 hV
  let B (j : Fin n) := (yoneda C).obj (Y j)
  have hsum : f = ∑ j, (f ≫ s ≫ e.hom ≫ biproduct.π B j) ≫ (biproduct.ι B j ≫ e.inv ≫ r) := by
    have htot : ∑ j, biproduct.π B j ≫ biproduct.ι B j ≫ e.inv ≫ r = e.inv ≫ r := by
      simpa only [Preadditive.sum_comp, Category.assoc, Category.id_comp] using
        biproduct.total (f := B) =≫ (e.inv ≫ r)
    simp only [Category.assoc, ← Preadditive.comp_sum, htot, e.hom_inv_id_assoc, hsr]
  rw [Submodule.range_yoneda, Submodule.spanSingleton_le_iff, hsum, map_sum]
  refine AddSubgroup.sum_mem _ fun j _ ↦ ?_
  rw [← Submodule.spanSingleton_le_iff, ← Submodule.range_yoneda]
  have hj : f ≫ s ≫ e.hom ≫ biproduct.π B j ∈ jacobsonRadical _ _ :=
    comp_mem_jacobsonRadical_right hf _
  obtain ⟨g, hg⟩ := (yoneda C).map_surjective (f ≫ s ≫ e.hom ≫ biproduct.π B j)
  rw [← hg, Functor.map_mem_jacobsonRadical_iff] at hj
  rw [← hg]
  have hle := LeftMorphismIdeal.range_yoneda_map_le_smul
    (jacobsonRadicalIdeal C : LeftMorphismIdeal C) (f := g) (by simpa using hj)
  rw [← Submodule.lift_ι _ _ hle, Category.assoc]
  exact (Submodule.range_comp_le _ _).trans (LeftMorphismIdeal.range_smul_ι_comp_le _ _)

/-- A morphism into a projective module whose image lies in a superfluous submodule lies in the
radical of the category of modules. The module values may lie in any universe. -/
theorem mem_jacobsonRadical_of_range_le_of_isSuperfluous {A P : ModCat.{w} C} [Projective P]
    {K : Submodule P} (hK : IsSuperfluous K) {f : A ⟶ P} (hf : Submodule.range f ≤ K) :
    f ∈ jacobsonRadical A P := by
  -- For `g : P ⟶ A`, the endomorphism `𝟙 P - g ≫ f` is the identity modulo `K`.
  refine mem_jacobsonRadical_iff_isIso_id_sub_comp_left.2 fun g ↦ ?_
  refine isIso_of_range_sub_id_le_of_isSuperfluous hK ?_
  rw [sub_sub_cancel_left, ← Preadditive.neg_comp]
  exact (Submodule.range_comp_le _ _).trans hf

/-- **Superfluous submodules of a projective module lie in its radical.** Over an essentially
small preadditive category, every superfluous submodule of a projective module `P` lies in
`J(C) · P`. -/
theorem le_jacobson_smul_of_isSuperfluous [EssentiallySmall.{v} C] {P : ModCat.{v} C}
    [Projective P] {K : Submodule P} (hK : IsSuperfluous K) :
    K ≤ (jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul P := by
  refine Submodule.le_def.2 fun ⟨c⟩ x hx ↦ ?_
  have hf : Submodule.range (yonedaHomEquiv.symm x) ≤ K := by
    rwa [Submodule.range_yoneda, Submodule.spanSingleton_le_iff, AddEquiv.apply_symm_apply]
  have := range_le_jacobson_smul_iff_mem_jacobsonRadical.2
    (mem_jacobsonRadical_of_range_le_of_isSuperfluous hK hf)
  rwa [Submodule.range_yoneda, Submodule.spanSingleton_le_iff, AddEquiv.apply_symm_apply] at this

/-- **Bass's theorem.** Over an essentially small preadditive category, a projective module `P`
satisfies `J(C) · P = P` exactly when it is zero. -/
theorem jacobson_smul_eq_top_iff_isZero [EssentiallySmall.{v} C] {P : ModCat.{v} C}
    [Projective P] :
    (jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul P = ⊤ ↔ IsZero P := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- Every morphism `f : Hom(-, c) ⟶ P` vanishes: write `f = f ≫ s ≫ r` through a finite sum
    -- `V` of representables; then `𝟙 V - r ≫ s` is invertible, being the identity modulo
    -- `J(C) · V`, and it kills `f ≫ s`.
    rw [IsZero.iff_id_eq_zero]
    refine isSeparating_yoneda _ _ ?_
    rintro _ ⟨c⟩ f
    rw [Category.comp_id, comp_zero]
    obtain ⟨V, hV, s, r, hsr⟩ := exists_finiteFree_factorization_fixing_map_of_projective
      (isFinitelyGeneratedFunctor_preadditiveYoneda_obj c) f
    have := projective_of_isFiniteFree hV
    have hu : IsIso (𝟙 V - r ≫ s) := by
      refine isIso_of_range_sub_id_le_jacobson_smul
        (isFinitelyPresentedFunctor_of_isFiniteFree hV).isFinitelyGeneratedFunctor ?_
      rw [sub_sub_cancel_left, ← Preadditive.neg_comp,
        ← Submodule.lift_ι _ (-r) (h ▸ le_top), Category.assoc]
      exact (Submodule.range_comp_le _ _).trans (LeftMorphismIdeal.range_smul_ι_comp_le _ _)
    have hs : f ≫ s = 0 := by
      rw [← cancel_mono (𝟙 V - r ≫ s), zero_comp, Preadditive.comp_sub, Category.comp_id,
        Category.assoc, reassoc_of% hsr, sub_self]
    rw [← hsr, reassoc_of% hs, zero_comp]
  · refine eq_top_iff.2 (Submodule.le_def.2 fun X x _ ↦ ?_)
    have hx : x = 0 := by
      simpa using congr_arg (fun φ : P ⟶ P ↦ φ.hom.app X x) (h.eq_of_src (𝟙 P) 0)
    rw [hx]
    exact zero_mem _

/-- **Bass's theorem.** Over an essentially small preadditive category, every nonzero projective
module `P` satisfies `J(C) · P ≠ P`. -/
theorem jacobson_smul_ne_top_of_projective [EssentiallySmall.{v} C] {P : ModCat.{v} C}
    [Projective P] (hP : ¬ IsZero P) :
    (jacobsonRadicalIdeal C : LeftMorphismIdeal C).smul P ≠ ⊤ :=
  mt jacobson_smul_eq_top_iff_isZero.1 hP

end TauCeti.ModCat
