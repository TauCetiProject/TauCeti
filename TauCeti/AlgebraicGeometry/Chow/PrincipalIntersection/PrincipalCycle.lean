/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.PrincipalIntersection.Restriction
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.RingTheory.Ideal.UFD
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Scheme.Regular

/-!
# The principal cycle of a regular function

Let `X` be an integral locally Noetherian scheme and `f` a regular function on `X`. The principal
cycle `Chow.principalCycle f` is the intersection of `f` with the cycle `[X]`: its coefficients are
the orders of vanishing of `f`. For `f ≠ 0` it is the cycle `AlgebraicCycle.div` of `f` as a
rational function.

## Main declarations

* `Chow.principalCycle`: the principal cycle of a regular function, additive on products of nonzero
  functions (`Chow.principalCycle_mul`);
* `Chow.principalCycle_eq_iff_associated`: on a normal scheme, nonzero functions have the same
  principal cycle exactly when they differ by a unit;
* `Chow.exists_principalCycle_eq_single`: on an affine scheme whose ring of functions is a unique
  factorization domain, every integral closed subscheme of codimension one is a principal cycle;
* `Chow.principalRestriction_principalCycle`: over a field, the restriction of the principal cycle
  of `f` to an integral closed subscheme `D` with one equation is the principal cycle of the
  restriction of `f` to `D`, if that restriction is not zero.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Section 1.3 and Theorem 2.4.
* R. Hartshorne, *Algebraic Geometry*, Chapter II, Proposition 6.2.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Order
open AlgebraicGeometry.Scheme.IdealSheafData (ofIdealTop vanishingIdeal)

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

open scoped Classical in
/-- The **principal cycle** of a regular function `f` on an integral scheme `X`: the intersection
of `f` with the cycle `[X]`. Its coefficients are the orders of vanishing of `f`, and it is zero for
`f = 0`. -/
def principalCycle (f : Γ(X, ⊤)) : AlgebraicCycle X ℤ :=
  principalIntersection f (Function.locallyFinsuppWithin.single (genericPoint X) 1)

/-- The principal cycle of `f` is the intersection of `f` with the cycle `[X]`. -/
lemma principalCycle_def [DecidableEq X] (f : Γ(X, ⊤)) : principalCycle f =
    principalIntersection f (Function.locallyFinsuppWithin.single (genericPoint X) 1) := by
  rw [principalCycle]
  congr!

/-- The coefficients of the principal cycle of `f` are the orders of vanishing of `f`. -/
@[simp]
lemma principalCycle_apply (f : Γ(X, ⊤)) (x : X) :
    principalCycle f x = X.ord (X.germToFunctionField ⊤ f) x := by
  classical
  rw [principalCycle_def, principalIntersection_single_genericPoint_apply]

/-- The principal cycle of a nonzero function is its principal cycle as a rational function. -/
lemma principalCycle_eq_div {f : Γ(X, ⊤)} (hf : X.germToFunctionField ⊤ f ≠ 0) :
    principalCycle f = AlgebraicCycle.div (Units.mk0 _ hf) := by
  ext x
  rw [principalCycle_apply, AlgebraicCycle.div_apply, Units.val_mk0]

/-- The principal cycle of the zero function is zero, by convention. -/
@[simp]
lemma principalCycle_zero : principalCycle (0 : Γ(X, ⊤)) = 0 := by
  rw [principalCycle, principalIntersection_zero, zero_apply]

/-- The components of the principal cycle of `f` lie on the zero locus of `f`. -/
lemma support_principalCycle_subset (f : Γ(X, ⊤)) :
    (principalCycle f).support ⊆ (X.basicOpen f : Set X)ᶜ :=
  support_principalIntersection_subset _ _

/-- The principal cycle of a unit is zero. -/
lemma principalCycle_eq_zero_of_isUnit {f : Γ(X, ⊤)} (hf : IsUnit f) : principalCycle f = 0 := by
  ext x
  refine Function.notMem_support.mp fun hx ↦ support_principalCycle_subset f hx ?_
  rw [X.basicOpen_of_isUnit hf]
  exact Set.mem_univ x

/-- The principal cycle of a product is the sum of the principal cycles. -/
lemma principalCycle_mul {f g : Γ(X, ⊤)} (hf : f ≠ 0) (hg : g ≠ 0) :
    principalCycle (f * g) = principalCycle f + principalCycle g := by
  have h {f : Γ(X, ⊤)} (hf : f ≠ 0) : X.germToFunctionField ⊤ f ≠ 0 :=
    (map_ne_zero_iff _ (Scheme.germToFunctionField_injective X ⊤)).mpr hf
  rw [principalCycle_eq_div (h hf), principalCycle_eq_div (h hg),
    principalCycle_eq_div (h (mul_ne_zero hf hg)), ← AlgebraicCycle.div_mul]
  congr 1
  ext
  simp

/-- **Functions with the same principal cycle.** On a normal scheme, two nonzero functions have the
same principal cycle exactly when they differ by a unit. -/
theorem principalCycle_eq_iff_associated [IsNormalScheme X] {f g : Γ(X, ⊤)} (hf : f ≠ 0)
    (hg : g ≠ 0) : principalCycle f = principalCycle g ↔ Associated f g := by
  have hinj := Scheme.germToFunctionField_injective X ⊤
  have hf' := (map_ne_zero_iff _ hinj).mpr hf
  have hg' := (map_ne_zero_iff _ hinj).mpr hg
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [principalCycle_eq_div hf', principalCycle_eq_div hg'] at h
    obtain ⟨a, ha⟩ := Scheme.exists_unit_germToFunctionField_eq_of_ord_eq_zero_of_isIntegrallyClosed
      (X := X) (U := ⊤) (fun _ _ ↦ inferInstance) (f := Units.mk0 _ hg' * (Units.mk0 _ hf')⁻¹)
      fun y _ ↦ by
        rw [← AlgebraicCycle.div_apply, AlgebraicCycle.div_mul, AlgebraicCycle.div_inv, h,
          add_neg_cancel]
        rfl
    refine ⟨a, hinj ?_⟩
    rw [map_mul, ha]
    simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
    field_simp
  · rintro ⟨a, rfl⟩
    rw [principalCycle_mul hf a.isUnit.ne_zero, principalCycle_eq_zero_of_isUnit a.isUnit, add_zero]

omit [IsLocallyNoetherian X] in
/-- On an integral scheme locally of finite type over a field, the zeros of a nonzero function have
smaller dimension than the scheme. -/
lemma height_lt_height_genericPoint_of_notMem_basicOpen (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] {f : Γ(X, ⊤)} (hf : f ≠ 0)
    {x : X} (hx : x ∉ X.basicOpen f) : height x < height (genericPoint X) := by
  have hgen : genericPoint X ∈ X.basicOpen f :=
    ((genericPoint_spec X).mem_open_set_iff (X.basicOpen f).isOpen).mpr <| by
      rw [Set.univ_inter, ← Set.ne_empty_iff_nonempty, ne_eq, TopologicalSpace.Opens.coe_eq_empty,
        basicOpen_eq_bot_iff]
      exact hf
  refine height_strictMono (lt_of_le_not_ge ?_ fun h ↦ hx ?_) (height_ne_top k x).lt_top
  · exact Scheme.le_iff_specializes.mpr (genericPoint_specializes x)
  · exact (Scheme.le_iff_specializes.mp h).mem_open (X.basicOpen f).isOpen hgen

/-- **Points of codimension one on a factorial affine scheme.** On an integral affine Noetherian
scheme with factorial ring of functions, the closure of a point `x` of codimension one is the zero
locus of a function `f`, and the principal cycle of `f` is that closure with multiplicity one. -/
theorem exists_principalCycle_eq_single [DecidableEq X] [IsAffine X]
    [UniqueFactorizationMonoid Γ(X, ⊤)] {x : X} (hx : coheight x = 1) :
    ∃ f : Γ(X, ⊤), f ≠ 0 ∧ principalCycle f = Function.locallyFinsuppWithin.single x 1 ∧
      ∀ y, y ∉ X.basicOpen f ↔ x ⤳ y := by
  have hU := isAffineOpen_top X
  have : IsNoetherianRing Γ(X, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, hU⟩
  set q := hU.primeIdealOf ⟨x, trivial⟩
  have hq : q.asIdeal.height = 1 := by
    refine (idealHeight_eq_coheight Γ(X, ⊤) q).trans
      ((coheight_eq_of_isOpenImmersion hU.fromSpec).symm.trans ?_)
    rw [hU.fromSpec_primeIdealOf, hx]
  obtain ⟨f, hf : _ = Ideal.span {f}⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hq
  -- The ideal sheaf of the closure of `x` is generated by `f`.
  have hI : vanishingIdeal ⟨closure {x}, isClosed_closure⟩ = ofIdealTop (Ideal.span {f}) := by
    refine Scheme.IdealSheafData.ext_of_isAffine ?_
    rw [← hf]
    refine (Scheme.IdealSheafData.vanishingIdeal_closure_singleton_ideal x ⟨⊤, hU⟩ trivial).trans ?_
    simp [q, Scheme.IdealSheafData.ofIdealTop_ideal]
  have hf0 : f ≠ 0 := by
    rintro rfl
    refine Ideal.ne_bot_of_height_eq_one hq ?_
    rw [hf, Ideal.span_singleton_eq_bot]
  refine ⟨f, hf0, ?_, fun y ↦ ?_⟩
  · rw [principalCycle_def, principalIntersection_single_genericPoint_of_vanishingIdeal_eq hf0 hI]
  · rw [specializes_iff_mem_closure,
      ← TopologicalSpace.Closeds.coe_mk (closure {x}) isClosed_closure,
      ← Scheme.IdealSheafData.coe_support_vanishingIdeal, hI,
      Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span,
      Scheme.zeroLocus_singleton, Set.mem_compl_iff, SetLike.mem_coe]

/-- **Restriction of principal cycles.** Let `X` be locally of finite type over a field, and `D` an
integral closed subscheme with one equation `t`. If the restriction of `f` to `D` is not zero, its
principal cycle is the restriction of the principal cycle of `f`. -/
theorem principalRestriction_principalCycle (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] {D : Scheme.{u}} [IsIntegral D]
    [IsLocallyNoetherian D] {i : D ⟶ X}
    [IsClosedImmersion i] {t : Γ(X, ⊤)} (hi : i.ker = ofIdealTop (Ideal.span {t})) (ht : t ≠ 0)
    {f : Γ(X, ⊤)} (hf : i.appTop f ≠ 0) :
    principalRestriction i t (principalCycle f) = principalCycle (i.appTop f) := by
  classical
  have hrange : Set.range i = closure {i (genericPoint D)} := by
    rw [← Set.image_singleton, i.isClosedEmbedding.closure_image_eq, (genericPoint_spec D).def,
      Set.image_univ]
  -- `t · [X]` is the cycle of `D`.
  have hD : principalCycle t = AlgebraicCycle.map i height height
      (Function.locallyFinsuppWithin.single (genericPoint D) 1) := by
    rw [AlgebraicCycle.map_height_single_of_isClosedImmersion, principalCycle_def]
    refine principalIntersection_single_genericPoint_of_vanishingIdeal_eq ht ?_
    rw [← hi, i.ker_eq_vanishingIdeal_closure_range]
    congr 1
    ext1
    rw [TopologicalSpace.Closeds.coe_mk, TopologicalSpace.Closeds.coe_closure, hrange,
      closure_closure]
  ext y
  rw [principalRestriction_apply, principalCycle_def, principalIntersection_comm k,
    ← principalCycle_def, hD, ← map_principalIntersection,
    AlgebraicCycle.map_height_apply_of_isClosedImmersion, principalCycle_def]
  -- Both functions vanish only at points of dimension at most `dim D - 1 = dim X - 2`.
  intro v hv x hvx hxt hxf
  obtain ⟨z, rfl⟩ := (i.mem_range_iff_of_ker_eq_ofIdealTop_span_singleton hi).mpr hxt
  obtain rfl : v = genericPoint X := by
    by_contra h
    exact hv (by rw [Function.locallyFinsuppWithin.single_apply, ite_eq_right h])
  have hz : z ∉ D.basicOpen (i.appTop f) := by
    rwa [← Scheme.preimage_basicOpen_top, Scheme.Hom.mem_preimage]
  let _ : D.Over (Spec (.of k)) := ⟨i ≫ X ↘ Spec (.of k)⟩
  have : LocallyOfFiniteType (D ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (i ≫ X ↘ Spec (.of k)))
  have h1 := height_lt_height_genericPoint_of_notMem_basicOpen k hf hz
  have h2 := height_lt_height_genericPoint_of_notMem_basicOpen k ht
    ((i.mem_range_iff_of_ker_eq_ofIdealTop_span_singleton hi).mp ⟨genericPoint D, rfl⟩)
  rw [i.height_apply_eq_height] at h2 ⊢
  exact ((Order.add_one_le_of_lt h1).trans_lt h2).ne

end TauCeti.AlgebraicGeometry.Chow
