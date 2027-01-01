/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Central.Defs
public import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import Mathlib.Algebra.Central.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Units

/-!
# Isometries acting on the even Clifford algebra as conjugation by an even unit

Let `Q` be a quadratic form on a projective module `M` over a commutative ring `R`, and let `g` be
an isometry of `Q` whose action on the even Clifford algebra is conjugation by an even unit `u`. If
the even Clifford algebra is central and `Q` takes a unit value, then `g` is conjugation by `u` on
the vectors up to a scalar of square one
(`CliffordAlgebra.exists_forall_ι_eq_smul_conj_of_forall_mem_even`).

## Proof

Let `Q e` be a unit, and let `τ(x) = u⁻¹ g(x) u`, which fixes the even algebra. The even element
`s = e τ(e)` satisfies `Q(e) τ(v) = v s` for every vector `v`, and it commutes with the even
algebra, so it is a scalar `c`. Hence `τ(v) = Q(e)⁻¹ c v`. Comparing the squares of `e` and `g(e)`
shows that the scalar `Q(e)⁻¹ c` has square one.
-/

public section

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `Q e` is a unit and a vector `e'` with `Q e' = Q e` is `r u e u⁻¹` in the Clifford algebra,
for a unit `u` and a scalar `r`, then `r² = 1`: compare the squares. -/
private theorem mul_self_eq_one_of_ι_eq_smul_conj [Module.Projective R M] {Q : QuadraticForm R M}
    {e e' : M} (he : IsUnit (Q e)) (hQ : Q e' = Q e) {u : (CliffordAlgebra Q)ˣ} {r : R}
    (h : ι Q e' = r • (u * ι Q e * ↑u⁻¹)) : r * r = 1 := by
  have h1 := ι_sq_scalar Q e'
  have h2 : (u * ι Q e * ↑u⁻¹ : CliffordAlgebra Q) * (u * ι Q e * ↑u⁻¹) =
      algebraMap R _ (Q e) := by
    calc _ = u * (ι Q e * ι Q e) * ↑u⁻¹ := by simp only [mul_assoc, Units.inv_mul_cancel_left]
      _ = _ := by rw [ι_sq_scalar, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
  rw [h, hQ, smul_mul_smul_comm, h2, Algebra.smul_def, ← map_mul] at h1
  exact he.mul_right_cancel
    ((algebraMap_injective_of_projective Q h1).trans (one_mul _).symm)

/-- An isometry `g` which acts on the even Clifford algebra as conjugation by an even unit `u` acts
on the vectors as conjugation by `u` up to a scalar `r` with `r² = 1`, if some `Q e` is a unit and
the even Clifford algebra is central. -/
theorem exists_forall_ι_eq_smul_conj_of_forall_mem_even [Module.Projective R M]
    {Q : QuadraticForm R M} [Algebra.IsCentral R (even Q)] {e : M} (he : IsUnit (Q e))
    (g : Q.IsometryEquiv Q) {u : (CliffordAlgebra Q)ˣ} (hu : (u : CliffordAlgebra Q) ∈ even Q)
    (h : ∀ x ∈ even Q, equivOfIsometry g x = u * x * ↑u⁻¹) :
    ∃ r : R, r * r = 1 ∧ ∀ v, ι Q (g v) = r • (u * ι Q v * ↑u⁻¹) := by
  obtain ⟨d, hd⟩ := he
  have hu' : ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ even Q := by
    rw [← Subalgebra.mem_toSubmodule, even_toSubmodule] at hu ⊢
    simpa only [neg_zero] using u.val_inv_mem_graded (𝒜 := evenOdd Q) hu
  -- `τ(x) = u⁻¹ g(x) u` fixes the even algebra
  obtain ⟨τ, hτdef⟩ : ∃ τ : CliffordAlgebra Q → CliffordAlgebra Q,
      ∀ x, τ x = ↑u⁻¹ * equivOfIsometry g x * u := ⟨_, fun _ ↦ rfl⟩
  have hτ (x : CliffordAlgebra Q) (hx : x ∈ even Q) : τ x = x := by
    rw [hτdef, h x hx]
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have hτmul (x y : CliffordAlgebra Q) : τ (x * y) = τ x * τ y := by
    simp only [hτdef, map_mul, mul_assoc, Units.mul_inv_cancel_left]
  have hconj (v w : M) (x : CliffordAlgebra Q) (hx : x ∈ even Q) : ι Q v * x * ι Q w ∈ even Q :=
    SetLike.mul_mem_graded (SetLike.mul_mem_graded (ι_mem_evenOdd_one Q v) hx)
      (ι_mem_evenOdd_one Q w)
  -- the even element `s = e τ(e)` satisfies `d τ(v) = v s` on vectors, where `d = Q e`
  set E := ι Q e with hEdef
  have hE : E * E = algebraMap R _ (d : R) := by rw [hd]; exact ι_sq_scalar Q e
  have hτE : τ E * τ E = algebraMap R _ (d : R) := by
    rw [← hτmul, hE, hτ _ (Subalgebra.algebraMap_mem _ _)]
  have hτι (v : M) : (d : R) • τ (ι Q v) = ι Q v * (E * τ E) := by
    rw [← mul_assoc, ← hτ _ (ι_mul_ι_mem_evenOdd_zero Q v e), hτmul, mul_assoc, hτE,
      Algebra.smul_def, Algebra.commutes]
  have hs : E * τ E ∈ even Q := by
    have h1 : E * τ E = E * ↑u⁻¹ * ι Q (g e) * u := by
      rw [hτdef, hEdef, equivOfIsometry_ι]
      simp only [mul_assoc]
    exact h1 ▸ mul_mem (hconj _ _ _ hu') hu
  -- it is central in the even algebra, hence a scalar
  have hcomm (x : CliffordAlgebra Q) (hx : x ∈ even Q) : x * (E * τ E) = E * τ E * x := by
    have h1 : τ E * x * τ E = E * x * E := by
      rw [← hτ _ (hconj e e x hx), hτmul, hτmul, hτ x hx]
    refine d.isUnit.smul_left_cancel.mp ?_
    calc (d : R) • (x * (E * τ E)) = E * (E * x * E) * τ E := by
          simp only [Algebra.smul_def, ← hE, mul_assoc]
      _ = E * τ E * x * (τ E * τ E) := by simp only [← h1, mul_assoc]
      _ = (d : R) • (E * τ E * x) := by rw [hτE, Algebra.smul_def, Algebra.commutes]
  obtain ⟨c, hc⟩ := (Algebra.IsCentral.mem_center_iff R (x := (⟨_, hs⟩ : even Q))).mp
    (Subalgebra.mem_center_iff.mpr fun x ↦ Subtype.ext (hcomm x x.property))
  replace hc : E * τ E = algebraMap R _ c := congrArg Subtype.val hc
  have hr (v : M) : ι Q (g v) = (↑d⁻¹ * c) • (u * ι Q v * ↑u⁻¹) := by
    have h1 : τ (ι Q v) = (↑d⁻¹ * c) • ι Q v := by
      rw [mul_smul, ← Units.smul_def, eq_inv_smul_iff, Units.smul_def, hτι, hc, Algebra.smul_def,
        Algebra.commutes]
    rw [← smul_mul_assoc, ← mul_smul_comm, ← h1, hτdef, equivOfIsometry_ι]
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  exact ⟨_, mul_self_eq_one_of_ι_eq_smul_conj ⟨d, hd⟩ (g.map_app e) (hr e), hr⟩

end CliffordAlgebra
