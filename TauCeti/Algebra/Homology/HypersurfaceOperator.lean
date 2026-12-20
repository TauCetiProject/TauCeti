/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The degree two operator of a hypersurface

Let `f` be an element of a commutative ring `R` and let `K` be a complex of modules over `R ⧸ f`.
Lift the terms and the differentials of `K` to `R`. The lifted differential `d` need not have
square zero, but `d² = f • t` for maps `t` of degree two. If `f` is a nonzerodivisor on the terms,
`t` commutes with `d`. The reduction of `t` is then a morphism of complexes `K ⟶ K⟦2⟧`, the
**degree two operator** of the hypersurface `f = 0`. These operators give the action of
`Sym H¹(L^∨)` on the self-extensions of a complex on a complete intersection, which defines its
singular support.

This file constructs the operator for a functor `F : C ⥤ D` that kills the multiples of `f`; the
case of interest is `F = (R ⧸ f) ⊗[R] -` on projective modules. If each morphism between reductions
lifts, and each morphism with reduction zero is a multiple of `f`, the operator is natural up to
homotopy. In particular it does not depend on the lift.

## Main definitions

* `TauCeti.HypersurfaceLift`: graded objects with maps `d` and `t` such that `d² = f • t`.
* `TauCeti.HypersurfaceLift.reduce`: the complex with differential `F d`.
* `TauCeti.HypersurfaceLift.operator`: the operator `F t` from the reduction to its shift by `2`.
* `TauCeti.HypersurfaceLift.ofReduced`: the lift of a complex whose terms are in the image of `F`.

## Main results

* `TauCeti.HypersurfaceLift.reduce_ofReduced_d`: the reduction of `ofReduced` is the given complex.
* `TauCeti.HypersurfaceLift.t_comp_d`: `t` commutes with `d`.
* `TauCeti.HypersurfaceLift.nonempty_homotopy_comp_operator`: the operator is natural up to
  homotopy.
* `TauCeti.exists_extendScalars_map_eq`, `TauCeti.exists_eq_smul_of_extendScalars_map_eq_zero`: the
  hypotheses on `F` hold for the reduction of projective modules.

## References

* D. Eisenbud, *Homological algebra on a complete intersection, with an application to group
  representations*, Trans. Amer. Math. Soc. 260 (1980), §1.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  §VIII.2.2](https://arxiv.org/abs/2102.13459)
-/

public section

namespace TauCeti

open CategoryTheory

universe u

variable {R : Type*} [CommRing R] {C D : Type*} [Category* C] [Preadditive C] [Linear R C]
  [Category* D] [Preadditive D]

/-- A sequence of objects with maps `d` of degree one and `t` of degree two such that
`d ≫ d = f • t`. The maps `d i j` and `t i j` are relevant only for `i + 1 = j` and for
`i + 2 = j`. -/
structure HypersurfaceLift (C : Type*) [Category* C] [Preadditive C] [Linear R C] (f : R) where
  /-- The terms. -/
  X : ℤ → C
  /-- The maps of degree one. -/
  d (i j : ℤ) : X i ⟶ X j
  /-- The maps of degree two. -/
  t (i j : ℤ) : X i ⟶ X j
  /-- The square of `d` is `f` times `t`. -/
  d_comp_d (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) : d i j ≫ d j k = f • t i k

namespace HypersurfaceLift

variable {f : R} (L L' : HypersurfaceLift C f)

/-- If `f` is a nonzerodivisor on the morphisms between the terms, `t` commutes with `d`. -/
theorem t_comp_d (hf : ∀ i j (g : L.X i ⟶ L.X j), f • g = 0 → g = 0) {i j k l : ℤ}
    (hij : i + 1 = j) (hjk : j + 1 = k) (hkl : k + 1 = l) :
    L.t i k ≫ L.d k l = L.d i j ≫ L.t j l := by
  refine sub_eq_zero.mp (hf _ _ _ ?_)
  rw [smul_sub, ← Linear.smul_comp, ← Linear.comp_smul, ← L.d_comp_d i j k hij hjk,
    ← L.d_comp_d j k l hjk hkl, Category.assoc, sub_self]

section Reduce

variable (F : C ⥤ D) (hF : ∀ {X Y : C} (g : X ⟶ Y), F.map (f • g) = 0)

/-- The reduction of a lift: the complex with terms `F (X i)` and differential `F d`. -/
@[expose]
def reduce : CochainComplex D ℤ where
  X i := F.obj (L.X i)
  d i j := if i + 1 = j then F.map (L.d i j) else 0
  shape i j hij := ite_eq_right hij
  d_comp_d' i j k hij hjk := by
    have hij : i + 1 = j := hij
    have hjk : j + 1 = k := hjk
    rw [ite_eq_left hij, ite_eq_left hjk, ← F.map_comp, L.d_comp_d i j k hij hjk, hF]

theorem reduce_d {i j : ℤ} (hij : i + 1 = j) : (L.reduce F hF).d i j = F.map (L.d i j) :=
  ite_eq_left hij

/-- The differential of the shift by two has no sign. -/
theorem reduce_shift_d {i j : ℤ} (hij : i + 1 = j) :
    ((L.reduce F hF)⟦(2 : ℤ)⟧).d i j = F.map (L.d (i + 2) (j + 2)) := by
  rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_even 2 even_two]
  exact (one_smul _ _).trans (L.reduce_d F hF (by lia))

/-- The **degree two operator** `F t` from the reduction of a lift to its shift by two. -/
def operator (hf : ∀ i j (g : L.X i ⟶ L.X j), f • g = 0 → g = 0) :
    L.reduce F hF ⟶ (L.reduce F hF)⟦(2 : ℤ)⟧ where
  f i := F.map (L.t i (i + 2))
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    rw [L.reduce_shift_d F hF hij', L.reduce_d F hF hij']
    have h := congrArg F.map (L.t_comp_d hf hij' (show j + 1 = i + 2 by lia)
      (show i + 2 + 1 = j + 2 by lia))
    rw [F.map_comp, F.map_comp] at h
    exact h

@[simp]
theorem operator_f (hf : ∀ i j (g : L.X i ⟶ L.X j), f • g = 0 → g = 0) (i : ℤ) :
    (L.operator F hF hf).f i = F.map (L.t i (i + 2)) :=
  (rfl)

variable {L L'}

/-- Lifts `φ` of a morphism of reductions satisfy `φ ≫ d - d ≫ φ = f • h`, and
`φ ≫ t = t ≫ φ + (d ≫ h + h ≫ d)`. -/
theorem comp_t_eq (hf : ∀ i j (g : L.X i ⟶ L'.X j), f • g = 0 → g = 0)
    (φ : ∀ i, L.X i ⟶ L'.X i) (h : ∀ i j, L.X i ⟶ L'.X j)
    (hφ : ∀ i j, i + 1 = j → φ i ≫ L'.d i j = L.d i j ≫ φ j + f • h i j) {i j k : ℤ}
    (hij : i + 1 = j) (hjk : j + 1 = k) :
    φ i ≫ L'.t i k = L.d i j ≫ h j k + h i j ≫ L'.d j k + L.t i k ≫ φ k := by
  refine sub_eq_zero.mp (hf _ _ _ ?_)
  have h1 : f • (φ i ≫ L'.t i k) = (φ i ≫ L'.d i j) ≫ L'.d j k := by
    rw [← Linear.comp_smul, ← L'.d_comp_d i j k hij hjk, Category.assoc]
  have h2 : f • (L.t i k ≫ φ k) = L.d i j ≫ L.d j k ≫ φ k := by
    rw [← Linear.smul_comp, ← L.d_comp_d i j k hij hjk, Category.assoc]
  rw [smul_sub, h1, hφ i j hij, Preadditive.add_comp, Category.assoc, hφ j k hjk, smul_add,
    smul_add, h2, Preadditive.comp_add, Linear.comp_smul, Linear.smul_comp]
  abel

/-- **The degree two operator is natural up to homotopy.** Suppose that each morphism between
the reductions of the terms lifts, and that each morphism of terms with reduction zero is a
multiple of `f`. Then the operators commute with each morphism of reductions up to homotopy. For
an isomorphism of reductions, this is the independence of the lift. -/
theorem nonempty_homotopy_comp_operator [F.Additive]
    (hL : ∀ i j (g : L.X i ⟶ L.X j), f • g = 0 → g = 0)
    (hL' : ∀ i j (g : L'.X i ⟶ L'.X j), f • g = 0 → g = 0)
    (hf : ∀ i j (g : L.X i ⟶ L'.X j), f • g = 0 → g = 0)
    (hsurj : ∀ i (g : F.obj (L.X i) ⟶ F.obj (L'.X i)), ∃ g', F.map g' = g)
    (hker : ∀ i j (g : L.X i ⟶ L'.X j), F.map g = 0 → ∃ h, g = f • h)
    (α : L.reduce F hF ⟶ L'.reduce F hF) :
    Nonempty (Homotopy (α ≫ L'.operator F hF hL') (L.operator F hF hL ≫ α⟦(2 : ℤ)⟧')) := by
  choose φ hφ using fun i ↦ hsurj i (α.f i)
  have key (i j : ℤ) : ∃ h : L.X i ⟶ L'.X j,
      i + 1 = j → φ i ≫ L'.d i j = L.d i j ≫ φ j + f • h := by
    by_cases hij : i + 1 = j
    · obtain ⟨h, hh⟩ := hker i j (φ i ≫ L'.d i j - L.d i j ≫ φ j) (by
        have := α.comm i j
        rw [L.reduce_d F hF hij, L'.reduce_d F hF hij] at this
        rw [F.map_sub, F.map_comp, F.map_comp, hφ, hφ, sub_eq_zero]
        exact this)
      exact ⟨h, fun _ ↦ by rw [← hh]; abel⟩
    · exact ⟨0, fun h ↦ absurd h hij⟩
  choose h hh using key
  obtain ⟨H, hH0, hH1⟩ : ∃ H : ∀ i j, (L.reduce F hF).X i ⟶ ((L'.reduce F hF)⟦(2 : ℤ)⟧).X j,
      (∀ i j, ¬ j + 1 = i → H i j = 0) ∧ ∀ i j, j + 1 = i → H i j = F.map (h i (j + 2)) :=
    ⟨fun i j ↦ if j + 1 = i then F.map (h i (j + 2)) else 0, fun _ _ hij ↦ ite_eq_right hij,
      fun _ _ hij ↦ ite_eq_left hij⟩
  refine ⟨{ hom := H, zero := hH0, comm := fun i ↦ ?_ }⟩
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1),
    hH1 _ _ rfl, hH1 _ _ (sub_add_cancel i 1), L.reduce_d F hF rfl,
    L'.reduce_shift_d F hF (sub_add_cancel i 1)]
  have hj (j : ℤ) (hj : j = i + 1) :
      h i j ≫ L'.d j (i + 2) = h i (i + 1) ≫ L'.d (i + 1) (i + 2) := by rw [hj]
  have h1 := comp_t_eq hf φ h hh (rfl : i + 1 = i + 1) (show i + 1 + 1 = i + 2 by lia)
  rw [← hj (i - 1 + 2) (by lia)] at h1
  have h2 := congrArg F.map h1
  rw [F.map_add, F.map_add, F.map_comp, F.map_comp, F.map_comp, F.map_comp, hφ, hφ] at h2
  exact h2

end Reduce

section OfReduced

variable (F : C ⥤ D) (X : ℤ → C) (δ : ∀ i j, F.obj (X i) ⟶ F.obj (X j))
  (hδ : ∀ i j k, i + 1 = j → j + 1 = k → δ i j ≫ δ j k = 0)
  (hsurj : ∀ i j (g : F.obj (X i) ⟶ F.obj (X j)), ∃ g', F.map g' = g)
  (hker : ∀ i j (g : X i ⟶ X j), F.map g = 0 → ∃ h, g = f • h)

/-- The lift of a complex with terms `F (X i)` and differential `δ`. Its reduction is this complex:
see `TauCeti.HypersurfaceLift.reduce_ofReduced_d`. -/
@[expose]
noncomputable def ofReduced : HypersurfaceLift C f :=
  have key (i k : ℤ) : ∃ h : X i ⟶ X k, ∀ j, i + 1 = j → j + 1 = k →
      (hsurj i j (δ i j)).choose ≫ (hsurj j k (δ j k)).choose = f • h := by
    by_cases hik : i + 1 + 1 = k
    · obtain ⟨h, hh⟩ := hker i k ((hsurj i (i + 1) (δ i (i + 1))).choose ≫
        (hsurj (i + 1) k (δ (i + 1) k)).choose) (by
          rw [F.map_comp, (hsurj _ _ _).choose_spec, (hsurj _ _ _).choose_spec, hδ _ _ _ rfl hik])
      exact ⟨h, by rintro _ rfl _; exact hh⟩
    · exact ⟨0, by rintro _ rfl h; exact absurd h hik⟩
  { X := X
    d := fun i j ↦ (hsurj i j (δ i j)).choose
    t := fun i k ↦ (key i k).choose
    d_comp_d := fun i j k hij hjk ↦ (key i k).choose_spec j hij hjk }

@[simp]
theorem ofReduced_X (i : ℤ) : (ofReduced F X δ hδ hsurj hker).X i = X i :=
  (rfl)

/-- The maps of degree one of `ofReduced` lift the given differential. -/
@[simp]
theorem map_ofReduced_d (i j : ℤ) : F.map ((ofReduced F X δ hδ hsurj hker).d i j) = δ i j :=
  (hsurj i j (δ i j)).choose_spec

/-- **Recovery of the complex.** The reduction of `ofReduced` has the terms `F (X i)` and the given
differential `δ`. -/
theorem reduce_ofReduced_d (hF : ∀ {Y Z : C} (g : Y ⟶ Z), F.map (f • g) = 0) {i j : ℤ}
    (hij : i + 1 = j) : ((ofReduced F X δ hδ hsurj hker).reduce F hF).d i j = δ i j :=
  ((ofReduced F X δ hδ hsurj hker).reduce_d F hF hij).trans
    (map_ofReduced_d F X δ hδ hsurj hker i j)

end OfReduced

end HypersurfaceLift

/-! ### The reduction of projective modules -/

section Module

open scoped TensorProduct

variable {S : Type u} [CommRing S] (f : S) {P Q : ModuleCat.{u} S}

/-- A pure tensor `1 ⊗ q` in the reduction of `Q` modulo `f` is zero exactly when `f` divides
`q`. -/
private theorem one_tmul_eq_zero_iff (q : Q) :
    ((1 : S ⧸ Ideal.span {f}) ⊗ₜ[S] q : (S ⧸ Ideal.span {f}) ⊗[S] Q) = 0 ↔ ∃ q', f • q' = q := by
  rw [← (TensorProduct.quotTensorEquivQuotSMul Q (Ideal.span {f})).map_eq_zero_iff,
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

/-- The reduction modulo `f` kills the multiples of `f`. -/
theorem extendScalars_map_smul (g : P ⟶ Q) :
    (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {f}))).map (f • g) = 0 := by
  refine ModuleCat.ExtendScalars.hom_ext fun m ↦ ?_
  exact (ModuleCat.ExtendScalars.map_tmul _ (f • g) 1 m).trans
    ((one_tmul_eq_zero_iff f _).mpr ⟨g m, rfl⟩)

/-- Each morphism between the reductions modulo `f` lifts if the source is projective. -/
theorem exists_extendScalars_map_eq [Module.Projective S P]
    (g : (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {f}))).obj P ⟶
      (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {f}))).obj Q) :
    ∃ g' : P ⟶ Q, (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {f}))).map g' = g := by
  let u (M : ModuleCat.{u} S) : M →ₗ[S] (S ⧸ Ideal.span {f}) ⊗[S] M := TensorProduct.mk S _ _ 1
  have hu : Function.Surjective (u Q) :=
    _root_.TensorProduct.mk_surjective S Q _ Ideal.Quotient.mk_surjective
  let v : P →ₗ[S] (S ⧸ Ideal.span {f}) ⊗[S] Q :=
    { toFun := fun p ↦ g (u P p)
      map_add' := fun p p' ↦ by rw [map_add]; exact map_add g.hom _ _
      map_smul' := fun s p ↦ by
        rw [map_smul]
        exact (g.hom.map_smul (Ideal.Quotient.mk _ s) _) }
  obtain ⟨g', hg'⟩ := Module.projective_lifting_property (u Q) v hu
  refine ⟨ModuleCat.ofHom g', ModuleCat.ExtendScalars.hom_ext fun m ↦ ?_⟩
  exact (ModuleCat.ExtendScalars.map_tmul _ _ 1 m).trans (LinearMap.congr_fun hg' m)

/-- A morphism from a projective module with reduction zero modulo `f` is a multiple of `f`. -/
theorem exists_eq_smul_of_extendScalars_map_eq_zero [Module.Projective S P] (g : P ⟶ Q)
    (hg : (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {f}))).map g = 0) :
    ∃ h : P ⟶ Q, g = f • h := by
  let m : Q →ₗ[S] Q := LinearMap.lsmul S Q f
  have hm (p : P) : g p ∈ LinearMap.range m := by
    refine (one_tmul_eq_zero_iff f (g p)).mp ?_
    exact congrArg (fun k ↦ k.hom ((1 : S ⧸ Ideal.span {f}) ⊗ₜ[S] p)) hg
  obtain ⟨h, hh⟩ := Module.projective_lifting_property m.rangeRestrict
    (g.hom.codRestrict (LinearMap.range m) hm) m.surjective_rangeRestrict
  refine ⟨ModuleCat.ofHom h, ModuleCat.hom_ext (LinearMap.ext fun p ↦ ?_)⟩
  exact (congrArg Subtype.val (LinearMap.congr_fun hh p)).symm

end Module

end TauCeti
