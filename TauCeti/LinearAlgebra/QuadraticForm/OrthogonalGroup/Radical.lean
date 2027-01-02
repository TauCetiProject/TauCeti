/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.Prod

/-!
# Counting isometries of a quadratic map with radical

In a decomposition into a regular part and the radical, an isometry is block lower
triangular. Its diagonal blocks are an isometry of the regular part and an arbitrary
automorphism of the radical. The free block is a linear map from the regular part to
the radical. This gives the order of the orthogonal group in terms of the regular
quotient, including for cones in characteristic two where the kernel of the polar
form can strictly contain the radical.

The block decomposition uses `LinearEquiv.exists_skewProd_eq_iff`. The intrinsic
formula `QuadraticMap.natCard_orthogonalGroup_eq_natCard_lift_mul` uses
`QuadraticMap.IsometryEquiv.prodRadicalLiftOfIsCompl` to identify the regular part.
-/

public section

open QuadraticMap

namespace TauCeti.QuadraticMap

/-- Adjoining a zero summand to a quadratic map with trivial radical multiplies the
order of its orthogonal group by the number of automorphisms of the summand and
the number of linear maps into it. -/
theorem natCard_orthogonalGroup_prod_zero {R V P : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup P] [Module R P]
    {Q : QuadraticMap R V P} (hQ : Q.radical = ⊥) (W : Type*) [AddCommGroup W] [Module R W] :
    Nat.card (orthogonalGroup (Q.prod (0 : QuadraticMap R W P))) =
      Nat.card (orthogonalGroup Q) * Nat.card (W ≃ₗ[R] W) * Nat.card (V →ₗ[R] W) := by
  let S := Q.prod (0 : QuadraticMap R W P)
  have hrad : S.radical = LinearMap.range (LinearMap.inr R V W) := by
    rw [← (IsometryEquiv.prodComm (0 : QuadraticMap R W P) Q).map_radical,
      radical_zero_prod, hQ]
    ext ⟨x, y⟩
    simp [IsometryEquiv.prodComm]
  let block : (orthogonalGroup Q × (W ≃ₗ[R] W)) × (V →ₗ[R] W) → orthogonalGroup S :=
    fun p ↦ ⟨p.1.1.val.skewProd p.1.2 p.2, mem_orthogonalGroup_iff.mpr fun v ↦ by
      simp [S, LinearEquiv.skewProd_apply, map_app_of_mem_orthogonalGroup p.1.1.property]⟩
  have hbij : Function.Bijective block := by
    constructor
    · rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ h
      have heq := DFunLike.congr_fun (congrArg Subtype.val h)
      simp only [block, LinearEquiv.skewProd_apply, Prod.mk.injEq] at heq
      refine Prod.ext (Prod.ext (Subtype.ext (LinearEquiv.ext fun x ↦ (heq (x, 0)).1))
        (LinearEquiv.ext fun y ↦ ?_)) (LinearMap.ext fun x ↦ ?_)
      · simpa using (heq (0, y)).2
      · simpa using (heq (x, 0)).2
    · intro g
      have hg := ((orthogonalGroupEquivIsometryEquiv S) g).map_radical
      rw [hrad, _root_.QuadraticMap.toLinearEquiv_orthogonalGroupEquivIsometryEquiv] at hg
      obtain ⟨a, b, c, habc⟩ := (LinearEquiv.exists_skewProd_eq_iff
        (g := g.val)).mpr hg
      have ha : a ∈ orthogonalGroup Q := by
        refine mem_orthogonalGroup_iff.mpr fun x ↦ ?_
        have hx := map_app_of_mem_orthogonalGroup g.property (x, 0)
        simpa [S, ← habc, LinearEquiv.skewProd_apply] using hx
      exact ⟨((⟨a, ha⟩, b), c), Subtype.ext habc⟩
  rw [← Nat.card_eq_of_bijective block hbij, Nat.card_prod, Nat.card_prod]

end TauCeti.QuadraticMap

namespace QuadraticMap

open TauCeti.QuadraticMap

/-- When the radical has a complement, the order of the orthogonal group factors into
the order for the radical quotient, the number of automorphisms of the radical and
the number of linear maps from the quotient to the radical. -/
theorem natCard_orthogonalGroup_eq_natCard_lift_mul_of_isCompl {R V P : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup P] [Module R P] (Q : QuadraticMap R V P)
    {W : Submodule R V} (hW : IsCompl Q.radical W) :
    Nat.card (orthogonalGroup Q) =
      Nat.card (orthogonalGroup (Q.lift Q.radical le_rfl)) *
        Nat.card (Q.radical ≃ₗ[R] Q.radical) * Nat.card ((V ⧸ Q.radical) →ₗ[R] Q.radical) := by
  let e := (IsometryEquiv.prodComm (Q.lift Q.radical le_rfl)
    (0 : QuadraticMap R Q.radical P)).trans (IsometryEquiv.prodRadicalLiftOfIsCompl Q W hW)
  rw [← Nat.card_congr e.orthogonalGroupCongr.toEquiv,
    natCard_orthogonalGroup_prod_zero Q.radical_lift_radical]

/-- Over a field, the order of the orthogonal group in terms of the form induced on the quotient
by the radical. The two extra factors count the diagonal action on the radical and
the shears into it. -/
theorem natCard_orthogonalGroup_eq_natCard_lift_mul {K V P : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup P] [Module K P] (Q : QuadraticMap K V P) :
    Nat.card (orthogonalGroup Q) =
      Nat.card (orthogonalGroup (Q.lift Q.radical le_rfl)) *
        Nat.card (Q.radical ≃ₗ[K] Q.radical) * Nat.card ((V ⧸ Q.radical) →ₗ[K] Q.radical) := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl Q.radical
  exact Q.natCard_orthogonalGroup_eq_natCard_lift_mul_of_isCompl hW

end QuadraticMap
