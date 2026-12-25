/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.StabilityFunction.HNProperty
import Mathlib.Order.WellFoundedSet
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.StabilityFunction

/-!
# The Harder–Narasimhan property from finiteness of central charges

Let `Z` be a stability function on an abelian category. If for every object `E` the subobjects `X`
of `E` with `Re Z(X) < max {0, Re Z(E)}` have only finitely many central charges, then `Z` has the
Harder–Narasimhan property. This is Bayer's Corollary 3.6, stated for all objects at once and for
central charges in place of classes in a lattice `Λ`. Bayer applies it to a deformation of the
central charge of a stability condition with the heart `P((0, 1])` kept fixed, where the support
property bounds the classes of the subobjects in question (Bayer, Lemma 5.6).

Bayer deduces it from the Harder–Narasimhan polygon of `E`, the convex hull of the central charges
of the subobjects of `E`. Here it follows from Bridgeland's Proposition 2.4
(`CategoryTheory.StabilityFunction.hasHNProperty_of_wellFounded`) and one inequality: a subobject
`X` of `Y` of larger phase than `Y` has `Im Z(X) ≤ Im Z(Y)`, and so `Re Z(X) < max {0, Re Z(Y)}`.
Along a chain of subobjects with strictly increasing phases, all central charges after the first
are therefore in a finite set, although their phases are distinct, so the chain is finite. For a
chain of quotients with strictly decreasing phases the same applies to the kernels of the maps from
its first term.

## Main results

* `CategoryTheory.StabilityFunction.re_centralCharge_lt_of_phase_lt`: `Re Z(X) < max {0, Re Z(Y)}`
  for a subobject `X` of `Y` of larger phase.
* `CategoryTheory.StabilityFunction.hasHNProperty_of_finite`: the Harder–Narasimhan property from
  finiteness of the central charges of subobjects.

## References

* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), Corollary 3.6 and Lemma 5.6.
* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Proposition 2.4.
-/

public section

open TauCeti

namespace CategoryTheory.StabilityFunction

open Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]
  (Z : StabilityFunction C) {X Y : C}

/-- A subobject `X` of `Y` of larger phase than `Y` has `Re Z(X) < max {0, Re Z(Y)}`. -/
theorem re_centralCharge_lt_of_phase_lt (i : X ⟶ Y) [Mono i] (h : Z.phase Y < Z.phase X) :
    (Z.centralCharge (AbelianK0.of X)).re < max 0 (Z.centralCharge (AbelianK0.of Y)).re := by
  have him (E : C) : 0 ≤ (Z.centralCharge (AbelianK0.of E)).im := by
    simpa using Z.toWeakStabilityFunction.im_centralCharge_nonneg E
  have hX : ¬ IsZero X := fun hX ↦ h.not_ge <| by
    rw [Z.phase_eq_zero_of_isZero hX, phase_apply]
    exact div_nonneg (Complex.arg_nonneg_iff.2 (him Y)) Real.pi_pos.le
  have hdet := mt (Z.phase_le_iff_determinant hX fun hY ↦ hX (hY.of_mono i)).2 h.not_ge
  have hXY : (Z.centralCharge (AbelianK0.of X)).im ≤ (Z.centralCharge (AbelianK0.of Y)).im := by
    rw [AbelianK0.of_eq_add_of_cokernel i, map_add, Complex.add_im]
    exact le_add_of_nonneg_right (him _)
  rw [not_le, sub_neg] at hdet
  rcases le_or_gt (Z.centralCharge (AbelianK0.of Y)).re 0 with hY | hY
  · exact lt_max_of_lt_left (neg_of_mul_neg_left
      (hdet.trans_le (mul_nonpos_of_nonneg_of_nonpos (him X) hY)) (him Y))
  · refine lt_max_of_lt_right (lt_of_mul_lt_mul_right (hdet.trans_le ?_) (him Y))
    rw [mul_comm (Z.centralCharge (AbelianK0.of Y)).re]
    exact mul_le_mul_of_nonneg_right hXY hY.le

/-- A transitive relation `r` is well-founded if some real function `f` increases strictly along
it, `f b < f a` for `r a b`, and takes finitely many values on the elements related to each `b`. -/
private lemma wellFounded_of_finite_image {α : Type*} {r : α → α → Prop} [IsTrans α r] (f : α → ℝ)
    (hf : ∀ a b, r a b → f b < f a) (h : ∀ b, (f '' {a | r a b}).Finite) : WellFounded r :=
  ⟨fun b ↦ (Set.WellFoundedOn.acc_iff_wellFoundedOn.out 1 3).2 <| by
    rw [Relation.transGen_eq_self]
    exact (Set.wellFoundedOn_image.1 ((h b).wellFoundedOn (r := (· > ·)))).mono'
      fun a _ b _ ↦ hf a b⟩

/-- **Bayer, Corollary 3.6**, for all objects at once. A stability function `Z` has the
Harder–Narasimhan property if, for every object `E`, the subobjects `X` of `E` with
`Re Z(X) < max {0, Re Z(E)}` have only finitely many central charges. -/
theorem hasHNProperty_of_finite {Z : StabilityFunction C}
    (h : ∀ E : C, {z : ℂ | z.re < max 0 (Z.centralCharge (AbelianK0.of E)).re ∧
      ∃ X : Subobject E, Z.centralCharge (AbelianK0.of (X : C)) = z}.Finite) :
    Z.HasHNProperty := by
  refine hasHNProperty_of_wellFounded (fun E ↦ ?_) (fun E ↦ ?_)
  · have : IsTrans (Subobject E) fun A B ↦ A < B ∧ Z.phase (B : C) < Z.phase (A : C) :=
      ⟨fun _ _ _ hAB hBD ↦ ⟨hAB.1.trans hBD.1, hBD.2.trans hAB.2⟩⟩
    refine wellFounded_of_finite_image (fun A ↦ Z.phase (A : C)) (fun _ _ hAB ↦ hAB.2) fun B ↦
      ((h (B : C)).image fun z ↦ z.arg / Real.pi).subset ?_
    rintro _ ⟨A, ⟨hAB, hlt⟩, rfl⟩
    let i := Subobject.ofLE A B hAB.le
    exact ⟨_, ⟨Z.re_centralCharge_lt_of_phase_lt i hlt, Subobject.mk i,
      congrArg Z.centralCharge (AbelianK0.of_congr (Subobject.underlyingIso i))⟩,
      (Z.phase_apply _).symm⟩
  · have : IsTrans (Subobject E) fun A B ↦
        B < A ∧ Z.phase (cokernel A.arrow) < Z.phase (cokernel B.arrow) :=
      ⟨fun _ _ _ hAB hBD ↦ ⟨hBD.1.trans hAB.1, hAB.2.trans hBD.2⟩⟩
    refine wellFounded_of_finite_image (fun A ↦ -Z.phase (cokernel A.arrow))
      (fun _ _ hAB ↦ neg_lt_neg hAB.2) fun B ↦ .subset (.insert 0 <|
        (h (cokernel B.arrow)).image fun z ↦
          -((Z.centralCharge (AbelianK0.of (cokernel B.arrow)) - z).arg / Real.pi)) ?_
    rintro _ ⟨A, ⟨hBA, hlt⟩, rfl⟩
    -- The zero quotient has phase `0`.
    by_cases hA : IsZero (cokernel A.arrow)
    · exact Or.inl (by simp only [Z.phase_eq_zero_of_isZero hA, neg_zero])
    -- The kernel of `E / B ⟶ E / A` has larger phase than `E / B`, by the see-saw.
    let q : cokernel B.arrow ⟶ cokernel A.arrow := cokernel.desc _ (cokernel.π A.arrow) (by
      rw [← Subobject.ofLE_arrow hBA.le, Category.assoc, cokernel.condition, comp_zero])
    have : Epi q := epi_of_epi_fac (cokernel.π_desc _ _ _)
    have hq := (lt_iff_lt_of_le_iff_le
      (Z.phase_le_phase_iff_of_shortExact (kernelSequence_shortExact q) hA)).2 hlt
    refine Or.inr ⟨_, ⟨Z.re_centralCharge_lt_of_phase_lt (kernel.ι q) hq, Subobject.mk (kernel.ι q),
      congrArg Z.centralCharge (AbelianK0.of_congr (Subobject.underlyingIso (kernel.ι q)))⟩, ?_⟩
    simp only [AbelianK0.of_eq_of_kernel_add q, map_add, add_sub_cancel_left, phase_apply]

end CategoryTheory.StabilityFunction
