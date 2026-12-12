/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Coproduct

import TauCeti.Algebra.FreeAlgebra
import TauCeti.Algebra.Star.Free
import TauCeti.Data.Finsupp.Multiset
import TauCeti.QuantumGroups.HalfAlgebra.Grading
import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative

/-!
# Families satisfying the relations of Lusztig's radical

A family `a : I → A` of elements of an algebra satisfies the relations of Lusztig's radical `J`
when the algebra map `θᵢ ↦ aᵢ` from the free algebra vanishes on `J`. These are the families of
images of the generators under algebra maps out of the half algebra. This file constructs new
such families from given ones, using only the general properties of `J`:

* the zero family, since `J` consists of elements with zero constant term;
* the family `aᵢ` in the opposite algebra, since `J` is stable under word reversal;
* the family `κᵢ aᵢ`, for commuting elements `κᵢ` with `aᵢ κⱼ = c i j κⱼ aᵢ` for a symmetric matrix
  `c`, since `J` is homogeneous: the two evaluations are proportional on every multidegree;
* the family `aᵢ + bᵢ`, when `bⱼ aᵢ = χ(αⱼ, αᵢ) aᵢ bⱼ`, since `J` is a coideal for the braided
  coproduct.

The antipode of a quantized enveloping algebra uses the second and the third, and its coproduct the
last two.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §§3.1 and 3.3.
-/

public section

namespace TauCeti

open FreeAlgebra TauCeti.GradedAlgebra

variable {R I A : Type*}

section Families

variable [CommSemiring R] [DecidableEq I] [Semiring A] [Algebra R A] {χ : I → I → R}

/-- The zero family satisfies the relations of Lusztig's radical. -/
theorem lift_zero_eq_zero_of_mem_halfRadical {x : FreeAlgebra R I} (hx : x ∈ halfRadical χ) :
    lift R (0 : I → A) x = 0 := by
  have h : lift R (0 : I → A) = (Algebra.ofId R A).comp algebraMapInv :=
    FreeAlgebra.hom_ext (funext fun i => by simp)
  rw [h, AlgHom.comp_apply, algebraMapInv_eq_zero_of_mem_halfRadical hx, map_zero]

/-- A family satisfying the relations of Lusztig's radical for a symmetric `χ` satisfies them in
the opposite algebra. -/
theorem lift_op_eq_zero_of_mem_halfRadical (hχ : ∀ i j, χ i j = χ j i) {a : I → A}
    (ha : ∀ x ∈ halfRadical χ, lift R a x = 0) {x : FreeAlgebra R I} (hx : x ∈ halfRadical χ) :
    lift R (fun i => MulOpposite.op (a i)) x = 0 := by
  have h : lift R (fun i => MulOpposite.op (a i)) =
      (AlgHom.op (lift R a)).comp FreeAlgebra.starHom.toAlgHom :=
    FreeAlgebra.hom_ext (funext fun i => by simp [starHom_apply])
  rw [h]
  simp [starHom_apply, ha _ ((star_mem_halfRadical_iff hχ).2 hx)]

/-- The scalar by which moving the letters `κ` to the left of a word in the `κᵢ aᵢ` multiplies
it. -/
private def twistWeight (c : I → I → R) : List I → R
  | [] => 1
  | i :: w => (w.map (c i)).prod * twistWeight c w

omit [DecidableEq I] in
private theorem twistWeight_perm {c : I → I → R} (hc : ∀ i j, c i j = c j i) {u v : List I}
    (h : u.Perm v) : twistWeight c u = twistWeight c v := by
  induction h with
  | nil => rfl
  | cons i h ih => rw [twistWeight, twistWeight, ih, (h.map (c i)).prod_eq]
  | swap i j w => simp only [twistWeight, List.map_cons, List.prod_cons, hc j i]; ac_rfl
  | trans _ _ ih ih' => exact ih.trans ih'

omit [DecidableEq I] in
private theorem list_prod_map_mul {a κ : I → A} {c : I → I → R}
    (haκ : ∀ i j, a i * κ j = c i j • (κ j * a i)) (w : List I) :
    (w.map fun i => κ i * a i).prod =
      twistWeight c w • ((w.map κ).prod * (w.map a).prod) := by
  induction w with
  | nil => simp [twistWeight]
  | cons i w ih =>
    have h := mul_lift_eq_lift_diagScale_mul (c i) (haκ i) (w.map (ι R)).prod
    rw [diagScale_list_prod, map_smul] at h
    simp only [map_list_prod, List.map_map, Function.comp_def, lift_ι_apply, smul_mul_assoc] at h
    simp only [List.map_cons, List.prod_cons, ih, twistWeight]
    rw [mul_smul_comm, mul_assoc (κ i), ← mul_assoc (a i), h, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_comm (twistWeight c w)]
    simp only [mul_assoc]

/-- **Twisting a family by commuting elements.** If `a` satisfies the relations of Lusztig's
radical and the commuting elements `κⱼ` satisfy `aᵢ κⱼ = c i j κⱼ aᵢ` for a symmetric matrix `c`,
then the family `κᵢ aᵢ` satisfies the relations of Lusztig's radical. -/
theorem lift_mul_eq_zero_of_mem_halfRadical {a κ : I → A} {c : I → I → R}
    (hc : ∀ i j, c i j = c j i) (hκ : ∀ i j, Commute (κ i) (κ j))
    (haκ : ∀ i j, a i * κ j = c i j • (κ j * a i))
    (ha : ∀ x ∈ halfRadical χ, lift R a x = 0) {x : FreeAlgebra R I} (hx : x ∈ halfRadical χ) :
    lift R (fun i => κ i * a i) x = 0 := by
  refine map_eq_zero_of_mem_halfRadical χ _ (fun ν x hν hx => ?_) hx
  suffices h : ∃ (r : R) (z : A), ∀ y ∈ wordSpan R (ι R : I → FreeAlgebra R I)
      (fun i => Finsupp.single i 1) ν, lift R (fun i => κ i * a i) y = r • (z * lift R a y) by
    obtain ⟨r, z, h⟩ := h
    rw [h x hν, ha x hx, mul_zero, smul_zero]
  by_cases hw : ∃ w : List I, (w.map fun i => Finsupp.single i (1 : ℕ)).sum = ν
  · obtain ⟨w, rfl⟩ := hw
    refine ⟨twistWeight c w, (w.map κ).prod, fun y hy => ?_⟩
    induction hy using wordSpan_induction with
    | word u hu =>
      have hperm : u.Perm w := List.perm_iff_count.2 fun i => by
        simpa [List.sum_map_single_one_apply] using DFunLike.congr_fun hu i
      have hprod : (u.map κ).prod = (w.map κ).prod :=
        (hperm.map κ).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall hκ))
      simp only [map_list_prod, List.map_map, Function.comp_def, lift_ι_apply]
      rw [list_prod_map_mul haκ, twistWeight_perm hc hperm, hprod]
    | zero => simp
    | add y y' _ _ hy hy' => simp [hy, hy', mul_add]
    | smul s y _ hy => simp [hy, smul_comm s]
  · refine ⟨0, 0, fun y hy => ?_⟩
    induction hy using wordSpan_induction with
    | word u hu => exact absurd ⟨u, hu⟩ hw
    | zero => simp
    | add y y' _ _ hy hy' => simp [hy, hy']
    | smul s y _ hy => simp [hy]

end Families

section Coproduct

variable {G : Type*} [CommRing R] [DecidableEq I] [Semiring A] [Algebra R A] [AddCommMonoid G]
  [DecidableEq G] (𝒯 : G → Submodule R (FreeAlgebra R I)) [GradedAlgebra 𝒯] {deg : I → G}
  (hι : ∀ i, ι R i ∈ 𝒯 (deg i)) (χ : AddChar G (AddChar G R))

omit [DecidableEq I] in
include hι in
/-- Families satisfying a braided commutation relation satisfy it on homogeneous elements of the
free algebra. -/
private theorem lift_mul_lift {a b : I → A}
    (hab : ∀ i j, b j * a i = χ (deg j) (deg i) • (a i * b j)) {m n : G} {x y : FreeAlgebra R I}
    (hx : x ∈ 𝒯 m) (hy : y ∈ 𝒯 n) :
    lift R b y * lift R a x = χ n m • (lift R a x * lift R b y) := by
  rw [grade_eq_wordSpan 𝒯 (ι R) deg (adjoin_range_ι R I) hι] at hx hy
  have h₁ (j : I) : b j * lift R a x = χ (deg j) m • (lift R a x * b j) := by
    rw [mul_lift_eq_lift_diagScale_mul (fun i => χ (deg j) (deg i)) (fun i => hab i j) x,
      AlgHom.apply_eq_smul_of_mem_wordSpan _ (χ (deg j)) (fun i => diagScale_ι _ i) hx, map_smul,
      smul_mul_assoc]
  let ψ : AddChar G R := ⟨fun l => χ l m, by simp, fun _ _ => by simp [AddChar.map_add_eq_mul]⟩
  have h₂ : diagScale (fun j => χ (deg j) m) y = χ n m • y :=
    AlgHom.apply_eq_smul_of_mem_wordSpan _ ψ (fun j => diagScale_ι _ j) hy
  rw [lift_mul_eq_mul_lift_diagScale (fun j => χ (deg j) m) h₁ y, h₂, map_smul, mul_smul_comm]

include hι in
/-- **The sum of two braided commuting families.** If `a` and `b` satisfy the relations of
Lusztig's radical for the bicharacter `χ` on the degrees of the generators, and
`bⱼ aᵢ = χ(αⱼ, αᵢ) aᵢ bⱼ`, then the family `aᵢ + bᵢ` satisfies the relations of Lusztig's
radical, as the radical is a coideal for the braided coproduct. -/
theorem lift_add_eq_zero_of_mem_halfRadical
    (hχ : ∀ i j, χ (deg i) (deg j) = χ (deg j) (deg i))
    [Module.Projective R (Half (fun i j => χ (deg i) (deg j)) hχ)] {a b : I → A}
    (hab : ∀ i j, b j * a i = χ (deg j) (deg i) • (a i * b j))
    (ha : ∀ x ∈ halfRadical (fun i j => χ (deg i) (deg j)), lift R a x = 0)
    (hb : ∀ x ∈ halfRadical (fun i j => χ (deg i) (deg j)), lift R b x = 0) {x : FreeAlgebra R I}
    (hx : x ∈ halfRadical (fun i j => χ (deg i) (deg j))) : lift R (a + b) x = 0 := by
  let Φ := BraidedTensorProduct.lift 𝒯 𝒯 χ (lift R a) (lift R b)
    fun _ _ _ hx _ hy => lift_mul_lift 𝒯 hι χ hab hx hy
  have hΦ : lift R (a + b) = Φ.comp (freeBraidedComul 𝒯 hι χ).toAlgHom :=
    FreeAlgebra.hom_ext (funext fun i => by simp [Φ, freeBraidedComul_toAlgHom])
  -- Both evaluations factor through the half algebra, hence so does the map on the tensor square.
  have hfactor (z : BraidedTensorProduct R 𝒯 𝒯 χ) : Φ z =
      (LinearMap.mul' R A ∘ₗ TensorProduct.map (halfLift _ hχ (lift R a) ha).toLinearMap
        (halfLift _ hχ (lift R b) hb).toLinearMap)
        (TensorProduct.map (halfMk _ hχ).toLinearMap (halfMk _ hχ).toLinearMap
          z.toTensorProduct) := by
    induction z using BraidedTensorProduct.inductionOn with
    | tmul x y => simp [Φ]
    | add x y hx hy => rw [map_add, hx, hy, BraidedTensorProduct.toTensorProduct_add, map_add,
        map_add]
  rw [hΦ, AlgHom.comp_apply, hfactor, GradedAlgHom.coe_toAlgHom,
    map_halfMk_freeBraidedComul_eq_zero 𝒯 hι χ hχ hx, map_zero]

end Coproduct

end TauCeti
