/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Unitization
public import TauCeti.Analysis.CStarAlgebra.Projection.Equivalence
import TauCeti.Algebra.Algebra.Unitization

/-!
# Unitization descent for rectangular Murray–von Neumann equivalence

Descent of `CStarMatrix.MurrayVonNeumannEquiv` from `Unitization R A` back to `A` for any
non-unital star semiring `A` with compatible commutative star semiring `R`
(`IsStarProjection.murrayVonNeumannEquiv_of_conj_unitization` and
`IsStarProjection.murrayVonNeumannEquiv_of_unitary_conj_unitization`).
Ref: B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., §4.6.
-/

public section

namespace CStarMatrix
variable {m n R A : Type*} [Fintype m] [Fintype n]
/-- Rectangular unitization descent: over `Unitization R A` for a commutative star semiring `R`
acting compatibly on `A`, if `u : CStarMatrix n m (Unitization R A)` satisfies
`uᴴ * u * p.map ι = p.map ι` and `u * p.map ι * uᴴ = q.map ι` for projections `p, q` over `A`,
then `p ∼ q`. -/
theorem _root_.IsStarProjection.murrayVonNeumannEquiv_of_conj_unitization
    [NonUnitalSemiring A] [StarRing A] {p : CStarMatrix m m A} (hp : IsStarProjection p)
    (R : Type*) [CommSemiring R] [StarRing R] [Module R A] [IsScalarTower R A A]
    [SMulCommClass R A A] [StarModule R A] {q : CStarMatrix n n A}
    (u : CStarMatrix n m (Unitization R A))
    (hu_init : u.conjTranspose * u * p.map (Unitization.inrNonUnitalStarAlgHom R A) =
      p.map (Unitization.inrNonUnitalStarAlgHom R A))
    (hu_conj : u * p.map (Unitization.inrNonUnitalStarAlgHom R A) * u.conjTranspose =
      q.map (Unitization.inrNonUnitalStarAlgHom R A)) : p.MurrayVonNeumannEquiv q := by
  let ι := Unitization.inrNonUnitalStarAlgHom R A
  let w : CStarMatrix n m (Unitization R A) := u * p.map ι
  let v : CStarMatrix n m A := ofMatrix fun i j => (w i j).snd
  have hw_fst : ∀ i j, (w i j).fst = 0 := by
    have h0 : w.map (Unitization.fstHom R A) = 0 := by
      rw [show w = u * p.map ι from rfl, CStarMatrix.map_mul]
      have hp0 : (p.map ι).map (Unitization.fstHom R A) = 0 := by
        ext i j; simp [ι, Unitization.fst_inr]
      rw [hp0, CStarMatrix.mul_zero]
    intro i j
    simpa [Unitization.fstHom_apply] using congrFun (congrFun h0 i) j
  have hv_map : v.map ι = w := CStarMatrix.ext fun i j =>
    Unitization.inr_snd_of_fst_eq_zero (hw_fst i j)
  have hpι : IsStarProjection (p.map ι) := by rw [← mapₙₐ_eq_map]; exact hp.map (mapₙₐ ι)
  have hv : v.IsPartialIsometry := isPartialIsometry_iff.mpr <|
    CStarMatrix.map_injective (f := ⇑ι) Unitization.inr_injective <| by
      simpa only [map_mul, map_conjTranspose, hv_map, ι, w] using
        (IsPartialIsometry.mul_of_conjTranspose_mul_self_mul_eq_of_isStarProjection
          hu_init hpι).mul_conjTranspose_mul_self
  have hvp : v.conjTranspose * v = p :=
    CStarMatrix.map_injective (f := ⇑ι) Unitization.inr_injective <| by
      simpa only [map_mul, map_conjTranspose, hv_map, ι, w] using
        hpι.conjTranspose_mul_self_mul_of_conjTranspose_mul_self_mul_eq hu_init
  have hvq : v * v.conjTranspose = q :=
    CStarMatrix.map_injective (f := ⇑ι) Unitization.inr_injective <| by
      simpa only [map_mul, map_conjTranspose, hv_map, ι, w] using
        (self_mul_conjTranspose_mul_of_isStarProjection u hpι).trans hu_conj
  exact hvp ▸ hvq ▸ hv.murrayVonNeumannEquiv
/-- Unitary conjugacy over `Unitization R A` (for a commutative star semiring `R` acting
compatibly on `A`) between projections from `A` gives `p ∼ q`. -/
theorem _root_.IsStarProjection.murrayVonNeumannEquiv_of_unitary_conj_unitization
    [DecidableEq n] [NonUnitalSemiring A] [StarRing A] {p q : CStarMatrix n n A}
    (hp : IsStarProjection p) (R : Type*) [CommSemiring R] [StarRing R] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (u : unitary (CStarMatrix n n (Unitization R A)))
    (hu : (u : CStarMatrix n n (Unitization R A)) * p.map (Unitization.inrNonUnitalStarAlgHom R A) *
        star (u : CStarMatrix n n (Unitization R A)) =
      q.map (Unitization.inrNonUnitalStarAlgHom R A)) : p.MurrayVonNeumannEquiv q :=
  hp.murrayVonNeumannEquiv_of_conj_unitization R (u : CStarMatrix n n (Unitization R A))
    (by rw [← star_eq_conjTranspose, Unitary.coe_star_mul_self, CStarMatrix.one_mul])
    (by rwa [← star_eq_conjTranspose])
end CStarMatrix
