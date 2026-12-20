/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Quotient
public import TauCeti.RingTheory.Regular.LinearMap

/-!
# The degree two operator of a hypersurface

Let `f` be an element of a commutative ring `R` and let `K` be a complex of modules over `R ⧸ f`
whose terms lift to projective modules over `R`. Lift also the differentials of `K`. The lifted
differential `d` need not have square zero, but `d² = f • t` for maps `t` of degree two. If `f` is a
nonzerodivisor on the morphisms between the terms, `t` commutes with `d`. The reduction of `t` is
then a morphism of complexes `K ⟶ K⟦2⟧`, the **degree two operator** of the hypersurface `f = 0`.
For a complete intersection cut out by `f₁, …, f_c`, the operators of the `f_k` induce an action of
a polynomial ring in `c` degree-two variables on the self-extensions of the complex (Eisenbud §1).
This action defines singular support (Fargues–Scholze §VIII.2). This file treats one equation and
constructs its chain map, without constructing the action on the self-extensions.

This file constructs the operator for a functor `F : C ⥤ D` that kills the multiples of `f`; the
case of interest is `F = (R ⧸ f) ⊗[R] -` on projective modules. Let `F` be additive, and let `f` be
a nonzerodivisor on the morphisms between the terms. If each morphism between reductions lifts, and
each morphism with reduction zero is a multiple of `f`, the operator is natural up to homotopy. In
particular, two lifts with isomorphic reductions have the same operator up to homotopy, after the
identification of the reductions by the isomorphism.

## Main definitions

* `TauCeti.HypersurfaceLift`: graded objects with maps `d` and `t` such that `d² = f • t`.
* `TauCeti.HypersurfaceLift.reduce`: the complex with differential `F d`.
* `TauCeti.HypersurfaceLift.operator`: the operator `F t` from the reduction to its shift by `2`.
* `TauCeti.HypersurfaceLift.ofReduced`: the lift of a complex whose terms are in the image of `F`,
  if the morphisms of degree one lift and those of degree two with reduction zero are multiples of
  `f`.
* `TauCeti.HypersurfaceLift.reduceOfReducedIso`: the reduction of `ofReduced` is the given complex.

## Main results

* `TauCeti.HypersurfaceLift.t_comp_d`: `t` commutes with `d`.
* `TauCeti.HypersurfaceLift.nonempty_homotopy_comp_operator`: the operator is natural up to
  homotopy.
* `TauCeti.HypersurfaceLift.nonempty_homotopy_comp_operator_extendScalars`: the case of projective
  modules and the reduction modulo `f`.

## References

* D. Eisenbud, *Homological algebra on a complete intersection, with an application to group
  representations*, Trans. Amer. Math. Soc. 260 (1980), §1.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  §VIII.2.2](https://arxiv.org/abs/2102.13459)
-/

public section

namespace TauCeti

open CategoryTheory

variable {R : Type*} [Semiring R] {C D : Type*} [Category* C] [Preadditive C] [Linear R C]
  [Category* D]

/-- A sequence of objects with maps `d` of degree one and `t` of degree two such that
`d ≫ d = f • t`. The maps `d i j` and `t i j` are zero except for `i + 1 = j` and for
`i + 2 = j`. -/
@[ext]
structure HypersurfaceLift (C : Type*) [Category* C] [Preadditive C] [Linear R C] (f : R) where
  /-- The terms. -/
  X : ℤ → C
  /-- The maps of degree one. -/
  d (i j : ℤ) : X i ⟶ X j
  /-- The maps of degree two. -/
  t (i j : ℤ) : X i ⟶ X j
  /-- The map `d i j` is zero except for `i + 1 = j`. -/
  d_shape (i j : ℤ) (hij : i + 1 ≠ j) : d i j = 0
  /-- The map `t i j` is zero except for `i + 2 = j`. -/
  t_shape (i j : ℤ) (hij : i + 2 ≠ j) : t i j = 0
  /-- The square of `d` is `f` times `t`. -/
  d_comp_d (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) : d i j ≫ d j k = f • t i k

namespace HypersurfaceLift

attribute [simp] d_shape t_shape

variable {f : R} (L L' : HypersurfaceLift C f)

/-- If `f` is a nonzerodivisor on the morphisms of degree three `L.X i ⟶ L.X l`, `t` commutes with
`d` there. -/
theorem t_comp_d {i j k l : ℤ} (hf : IsSMulRegular (L.X i ⟶ L.X l) f)
    (hij : i + 1 = j) (hjk : j + 1 = k) (hkl : k + 1 = l) :
    L.t i k ≫ L.d k l = L.d i j ≫ L.t j l := by
  refine sub_eq_zero.mp (hf.right_eq_zero_of_smul ?_)
  rw [smul_sub, ← Linear.smul_comp, ← Linear.comp_smul, ← L.d_comp_d i j k hij hjk,
    ← L.d_comp_d j k l hjk hkl, Category.assoc, sub_self]

section Reduce

section Complex

variable [Limits.HasZeroMorphisms D] (F : C ⥤ D)
  (hF : ∀ {X Y : C} (g : X ⟶ Y), F.map (f • g) = 0)

/-- The reduction of a lift: the complex with terms `F (X i)` and differential `F d`. -/
@[expose]
def reduce : CochainComplex D ℤ :=
  CochainComplex.of (fun i ↦ F.obj (L.X i)) (fun i ↦ F.map (L.d i (i + 1))) fun i ↦ by
    rw [← F.map_comp, L.d_comp_d i (i + 1) (i + 1 + 1) rfl rfl, hF]

/-- The terms of the reduction. -/
@[simp]
theorem reduce_X (i : ℤ) : (L.reduce F hF).X i = F.obj (L.X i) :=
  (rfl)

/-- The differential of the reduction. -/
@[simp]
theorem reduce_d (i j : ℤ) : (L.reduce F hF).d i j = F.map (L.d i j) := by
  by_cases hij : i + 1 = j
  · subst hij
    exact CochainComplex.of_d (fun i ↦ F.obj (L.X i)) (fun i ↦ F.map (L.d i (i + 1))) i
  · have h : F.map (0 : L.X i ⟶ L.X j) = 0 := by simpa using hF (0 : L.X i ⟶ L.X j)
    rw [L.d_shape i j hij, h]
    exact CochainComplex.of_d_ne (fun i ↦ F.obj (L.X i)) (fun i ↦ F.map (L.d i (i + 1))) hij

end Complex

variable [Preadditive D] (F : C ⥤ D) (hF : ∀ {X Y : C} (g : X ⟶ Y), F.map (f • g) = 0)

/-- The differential of the shift by two has no sign. This is not a simp lemma, because the general
lemma on the differential of a shift simplifies the left side. -/
theorem reduce_shift_d (i j : ℤ) :
    ((L.reduce F hF)⟦(2 : ℤ)⟧).d i j = F.map (L.d (i + 2) (j + 2)) := by
  rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_even 2 even_two]
  exact (one_smul _ _).trans (L.reduce_d F hF _ _)

/-- The **degree two operator** `F t` from the reduction of a lift to its shift by two. -/
def operator (hf : ∀ i, IsSMulRegular (L.X i ⟶ L.X (i + 3)) f) :
    L.reduce F hF ⟶ (L.reduce F hF)⟦(2 : ℤ)⟧ :=
  CochainComplex.ofHom (fun i ↦ F.map (L.t i (i + 2))) fun i ↦ by
    have hf' : IsSMulRegular (L.X i ⟶ L.X (i + 1 + 2)) f := by
      rw [show i + 1 + 2 = i + 3 by lia]
      exact hf i
    rw [L.reduce_shift_d F hF, L.reduce_d F hF]
    have h := congrArg F.map (L.t_comp_d hf' rfl (show i + 1 + 1 = i + 2 by lia)
      (show i + 2 + 1 = i + 1 + 2 by lia))
    simp only [F.map_comp] at h
    -- The terms of the reduction are `F.obj (L.X _)` by definition (`reduce_X`).
    exact h.symm

@[simp]
theorem operator_f (hf : ∀ i, IsSMulRegular (L.X i ⟶ L.X (i + 3)) f) (i : ℤ) :
    (L.operator F hF hf).f i = F.map (L.t i (i + 2)) :=
  (rfl)

variable {L L'}

/-- If `φ ≫ d = d ≫ φ + f • h` and `f` is a nonzerodivisor on the morphisms `L.X i ⟶ L'.X k`, then
`φ ≫ t = d ≫ h + h ≫ d + t ≫ φ`. -/
theorem comp_t_eq {i j k : ℤ} (hf : IsSMulRegular (L.X i ⟶ L'.X k) f)
    (φ : ∀ i, L.X i ⟶ L'.X i) (h : ∀ i j, L.X i ⟶ L'.X j)
    (hφ : ∀ i j, i + 1 = j → φ i ≫ L'.d i j = L.d i j ≫ φ j + f • h i j)
    (hij : i + 1 = j) (hjk : j + 1 = k) :
    φ i ≫ L'.t i k = L.d i j ≫ h j k + h i j ≫ L'.d j k + L.t i k ≫ φ k := by
  refine sub_eq_zero.mp (hf.right_eq_zero_of_smul ?_)
  have h1 : f • (φ i ≫ L'.t i k) = (φ i ≫ L'.d i j) ≫ L'.d j k := by
    rw [← Linear.comp_smul, ← L'.d_comp_d i j k hij hjk, Category.assoc]
  have h2 : f • (L.t i k ≫ φ k) = L.d i j ≫ L.d j k ≫ φ k := by
    rw [← Linear.smul_comp, ← L.d_comp_d i j k hij hjk, Category.assoc]
  simp only [smul_sub, smul_add, h1, h2, hφ i j hij, hφ j k hjk, Preadditive.add_comp,
    Preadditive.comp_add, Category.assoc, Linear.comp_smul, Linear.smul_comp]
  abel

/-- **The degree two operator is natural up to homotopy.** Let `F` be additive. Suppose that `f` is
a nonzerodivisor on the morphisms of degree three between the terms of `L` and between the terms of
`L'`, and on the morphisms of degree two from the terms of `L` to the terms of `L'`. Suppose also
that each morphism of degree zero between the reductions of the terms lifts, and that each morphism
of degree one with reduction zero is a multiple of `f`. Then the operators commute with each
morphism of reductions up to homotopy. For an isomorphism of reductions, this says that the operator
does not depend on the lift, up to homotopy and after the identification of the reductions. -/
theorem nonempty_homotopy_comp_operator [F.Additive]
    (hL : ∀ i, IsSMulRegular (L.X i ⟶ L.X (i + 3)) f)
    (hL' : ∀ i, IsSMulRegular (L'.X i ⟶ L'.X (i + 3)) f)
    (hf : ∀ i, IsSMulRegular (L.X i ⟶ L'.X (i + 2)) f)
    (hsurj : ∀ i (g : F.obj (L.X i) ⟶ F.obj (L'.X i)), ∃ g', F.map g' = g)
    (hker : ∀ i (g : L.X i ⟶ L'.X (i + 1)), F.map g = 0 → ∃ h, g = f • h)
    (α : L.reduce F hF ⟶ L'.reduce F hF) :
    Nonempty (Homotopy (α ≫ L'.operator F hF hL') (L.operator F hF hL ≫ α⟦(2 : ℤ)⟧')) := by
  choose φ hφ using fun i ↦ hsurj i (α.f i)
  have key (i j : ℤ) : ∃ h : L.X i ⟶ L'.X j,
      i + 1 = j → φ i ≫ L'.d i j = L.d i j ≫ φ j + f • h := by
    by_cases hij : i + 1 = j
    · subst hij
      obtain ⟨h, hh⟩ := hker i (φ i ≫ L'.d i (i + 1) - L.d i (i + 1) ≫ φ (i + 1)) (by
        have := α.comm i (i + 1)
        rw [L.reduce_d F hF, L'.reduce_d F hF] at this
        rw [F.map_sub, F.map_comp, F.map_comp, hφ, hφ, sub_eq_zero]
        exact this)
      exact ⟨h, fun _ ↦ by rw [← hh]; abel⟩
    · exact ⟨0, fun h ↦ absurd h hij⟩
  choose h hh using key
  let H (i j : ℤ) (_ : (ComplexShape.up ℤ).Rel j i) :
      (L.reduce F hF).X i ⟶ ((L'.reduce F hF)⟦(2 : ℤ)⟧).X j := F.map (h i (j + 2))
  refine ⟨Homotopy.equivSubZero.symm ((Homotopy.ofEq ?_).trans (Homotopy.nullHomotopy' H))⟩
  ext i
  rw [Homotopy.nullHomotopicMap'_f (ComplexShape.up_mk (i - 1) i (sub_add_cancel i 1))
      (ComplexShape.up_mk i (i + 1) rfl)]
  simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.comp_f, operator_f,
    CochainComplex.shiftFunctor_map_f', reduce_d, reduce_shift_d]
  rw [sub_eq_iff_eq_add]
  -- The homotopy formula has the index `i - 1 + 2` in place of `i + 1`. It occurs in the types of
  -- the maps, so the equality of the two composites is stated for a variable index `j`.
  have hj (j : ℤ) (hj : j = i + 1) :
      h i j ≫ L'.d j (i + 2) = h i (i + 1) ≫ L'.d (i + 1) (i + 2) := by rw [hj]
  have h1 := comp_t_eq (hf i) φ h hh (rfl : i + 1 = i + 1) (show i + 1 + 1 = i + 2 by lia)
  rw [← hj (i - 1 + 2) (by lia)] at h1
  have h2 := congrArg F.map h1
  simp only [F.map_add, F.map_comp, hφ] at h2
  -- The terms of the reductions are `F.obj (L.X _)` and `F.obj (L'.X _)` by definition.
  exact h2

end Reduce

section OfReduced

variable [Limits.HasZeroMorphisms D] (F : C ⥤ D) (K : CochainComplex D ℤ) (X : ℤ → C)
  (e : ∀ i, K.X i ≅ F.obj (X i))
  (hsurj : ∀ i (g : F.obj (X i) ⟶ F.obj (X (i + 1))), ∃ g', F.map g' = g)
  (hker : ∀ i (g : X i ⟶ X (i + 2)), F.map g = 0 → ∃ h, g = f • h)

/-- Choose a lift of the transported differential in degree `i`. -/
@[expose]
noncomputable def liftedDifferential (i : ℤ) : X i ⟶ X (i + 1) :=
  (hsurj i ((e i).inv ≫ K.d i (i + 1) ≫ (e (i + 1)).hom)).choose

/-- The chosen lift reduces to the transported differential on consecutive indices. -/
theorem map_liftedDifferential (i j : ℤ) (h : i + 1 = j) :
    F.map (CochainComplex.of.d X (liftedDifferential F K X e hsurj) i j) =
      (e i).inv ≫ K.d i j ≫ (e j).hom := by
  subst h
  rw [CochainComplex.of_d]
  exact (hsurj i _).choose_spec

/-- The lift of a complex `K` with terms `F (X i)`, if the morphisms of degree one lift and each
morphism of degree two with reduction zero is a multiple of `f`. Its reduction is `K`: see
`TauCeti.HypersurfaceLift.reduceOfReducedIso`. -/
@[expose]
noncomputable def ofReduced : HypersurfaceLift C f :=
  let d₁ := liftedDifferential F K X e hsurj
  let d := CochainComplex.of.d X d₁
  have hd := map_liftedDifferential F K X e hsurj
  have ht (i k : ℤ) : ∃ t : X i ⟶ X k,
      (∀ j, i + 1 = j → j + 1 = k → d i j ≫ d j k = f • t) ∧
        (i + 2 ≠ k → t = 0) := by
    by_cases hik : i + 2 = k
    · subst hik
      obtain ⟨t, ht⟩ := hker i (d i (i + 1) ≫ d (i + 1) (i + 2)) (by
        rw [F.map_comp, hd i _ rfl, hd (i + 1) (i + 2) (by lia)]
        simp)
      exact ⟨t, by rintro _ rfl _; exact ht, fun h ↦ absurd rfl h⟩
    · exact ⟨0, fun j hij hjk ↦ absurd (by lia) hik, fun _ ↦ rfl⟩
  { X := X
    d := d
    t := fun i k ↦ (ht i k).choose
    d_shape := fun _ _ h ↦ CochainComplex.of_d_ne X d₁ h
    t_shape := fun i k ↦ (ht i k).choose_spec.2
    d_comp_d := fun i j k ↦ (ht i k).choose_spec.1 j }

@[simp]
theorem ofReduced_X (i : ℤ) : (ofReduced F K X e hsurj hker).X i = X i :=
  (rfl)

/-- The maps of degree one of `ofReduced` lift the differential of the complex. -/
@[simp]
theorem map_ofReduced_d (i j : ℤ) :
    F.map ((ofReduced F K X e hsurj hker).d i j) = (e i).inv ≫ K.d i j ≫ (e j).hom := by
  by_cases hij : i + 1 = j
  · exact map_liftedDifferential F K X e hsurj i j hij
  · rw [d_shape _ i j hij, K.shape i j hij, Limits.zero_comp, Limits.comp_zero]
    -- Factor zero through a lift of zero because F need not preserve zero morphisms.
    obtain ⟨g, hg⟩ := hsurj i 0
    have h := F.map_comp g (0 : X (i + 1) ⟶ X j)
    rw [Limits.comp_zero, hg, Limits.zero_comp] at h
    exact h

/-- **Recovery of the complex.** The reduction of `ofReduced` is the given complex. -/
noncomputable def reduceOfReducedIso (hF : ∀ {Y Z : C} (g : Y ⟶ Z), F.map (f • g) = 0) :
    (ofReduced F K X e hsurj hker).reduce F hF ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun i ↦ (e i).symm) fun i j _ ↦ by
    have h : (e i).inv ≫ K.d i j = ((e i).inv ≫ K.d i j ≫ (e j).hom) ≫ (e j).inv := by simp
    rw [reduce_d _ F hF, map_ofReduced_d F K X e hsurj hker i j]
    -- The terms of the reduction are `F.obj (X _)` by definition (`reduce_X`, `ofReduced_X`).
    exact h

@[simp]
theorem reduceOfReducedIso_hom_f (hF : ∀ {Y Z : C} (g : Y ⟶ Z), F.map (f • g) = 0) (i : ℤ) :
    (reduceOfReducedIso F K X e hsurj hker hF).hom.f i = (e i).inv :=
  (rfl)

@[simp]
theorem reduceOfReducedIso_inv_f (hF : ∀ {Y Z : C} (g : Y ⟶ Z), F.map (f • g) = 0) (i : ℤ) :
    (reduceOfReducedIso F K X e hsurj hker hF).inv.f i = (e i).hom :=
  (rfl)

end OfReduced

section Module

universe u v

variable {S : Type u} [CommRing S] {r : S} {L L' : HypersurfaceLift (ModuleCat.{v} S) r}

/-- **The case of projective modules.** Let the terms of `L` be projective, and let `r` be regular
on each term of `L` and `L'`. Then the degree two operators on the reductions modulo `r` are
natural up to homotopy. -/
theorem nonempty_homotopy_comp_operator_extendScalars [∀ i, Module.Projective S (L.X i)]
    (hL : ∀ i, IsSMulRegular (L.X i) r) (hL' : ∀ i, IsSMulRegular (L'.X i) r)
    (α : L.reduce (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {r})))
        (Ideal.extendScalars_mk_map_smul_eq_zero (Ideal.mem_span_singleton_self r)) ⟶
      L'.reduce (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {r})))
        (Ideal.extendScalars_mk_map_smul_eq_zero (Ideal.mem_span_singleton_self r))) :
    Nonempty (Homotopy
      (α ≫ L'.operator _ _ (fun i ↦
        (ModuleCat.homLinearEquiv.isSMulRegular_congr r).2 (hL' (i + 3)).linearMap))
      (L.operator _ _ (fun i ↦
        (ModuleCat.homLinearEquiv.isSMulRegular_congr r).2 (hL (i + 3)).linearMap) ≫
        α⟦(2 : ℤ)⟧')) :=
  nonempty_homotopy_comp_operator _ _
    (fun i ↦ (ModuleCat.homLinearEquiv.isSMulRegular_congr r).2 (hL (i + 3)).linearMap)
    (fun i ↦ (ModuleCat.homLinearEquiv.isSMulRegular_congr r).2 (hL' (i + 3)).linearMap)
    (fun i ↦ (ModuleCat.homLinearEquiv.isSMulRegular_congr r).2 (hL' (i + 2)).linearMap)
    (fun _ g ↦ Ideal.exists_extendScalars_mk_map_eq g)
    (fun _ g ↦ Ideal.exists_eq_smul_of_extendScalars_mk_map_eq_zero g) α

end Module

end HypersurfaceLift

end TauCeti
