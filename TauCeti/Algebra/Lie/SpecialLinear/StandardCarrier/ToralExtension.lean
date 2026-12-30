/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.Basic
public import TauCeti.Algebra.Lie.SpecialLinear.StandardCarrier.Datum

/-!
# The diagonal torus of `GL_{r+1}` as a toral extension

The standard Chevalley datum of type `A_r` (`TauCeti.SlStd.chevalleyDatum`) realizes `SL_{r+1}` on
the lattice `ℤ^{r+1}`, with the torus of diagonal matrices of determinant one. Here that torus is
enlarged to all invertible diagonal matrices: the character of the `j`-th standard basis vector is
the `j`-th coordinate `ε_j` of `ℤ^{r+1}`, and the simple roots are `ε_i - ε_{i+1}`. This is the
root datum of `GL_{r+1}`. Every root vanishes on the scalar matrices, so they form a central torus,
and this torus is not contained in the torus of the datum.

## Main definitions

* `TauCeti.SlStd.toralExtension`: the diagonal torus of `GL_{r+1}` as a toral extension of the
  standard datum of type `A_r`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, Part II, 1.21.
-/

public section

namespace TauCeti.SlStd

open TauCeti.UniversalEnvelopingAlgebra

variable (r : ℕ) (ht : (DynkinType.A r).Valid)

/-- The roots `ε_i - ε_{i+1}` and their negatives are the shifts of the characters `ε_j` under the
numbered root generators. -/
private theorem single_eq_add_of_rep_rootGenerator_ne_zero {i : Fin r ⊕ Fin r} {j k : Fin (r + 1)}
    (h : rep r (_root_.UniversalEnvelopingAlgebra.ι ℚ (rootGenerator r i)) (Pi.single j 1) k ≠ 0) :
    (Pi.single k 1 : Fin (r + 1) → ℤ) = Pi.single j 1 +
      Sum.elim (fun i : Fin r => (Pi.single i.castSucc 1 - Pi.single i.succ 1 : Fin (r + 1) → ℤ))
        (-fun i : Fin r => (Pi.single i.castSucc 1 - Pi.single i.succ 1 : Fin (r + 1) → ℤ)) i := by
  rw [rep_rootGenerator_apply, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at h
  obtain rfl : rootSource r i = j := by_contra fun hj => h.1 (Pi.single_eq_of_ne hj _)
  obtain rfl : k = rootTarget r i := by_contra fun hk => h.2 (Pi.single_eq_of_ne hk _)
  rcases i with i | i <;> simp

/-- The matrix entries of the numbered root operators of the standard datum are those of the
standard module. -/
private theorem intCast_repr_kostantRootOperator (i : Fin (DynkinType.A r).rank ⊕
      Fin (DynkinType.A r).rank) (j k : Fin (r + 1)) :
    (((chevalleyDatum r ht).basis.repr (kostantRootOperator
      ((DynkinType.A r).lieBasis ht).rootGenerator ((DynkinType.A r).lieBasis ht).h
      (chevalleyDatum r ht).representation (chevalleyDatum r ht).lattice
      (chevalleyDatum r ht).representation_mem_lattice i ((chevalleyDatum r ht).basis j)) k : ℤ) :
        ℚ) =
      rep r (_root_.UniversalEnvelopingAlgebra.ι ℚ (rootGenerator r i)) (Pi.single j 1) k := by
  -- The carrier, lattice and basis of the datum are `Fin (r + 1) → ℚ`, `lattice r` and
  -- `latticeBasis r` by definition.
  refine (intCast_latticeBasis_repr r _ k).trans (congrFun (a := k) ?_)
  refine (coe_kostantRootOperator_apply (V := (chevalleyDatum r ht).carrier) _ _
    (chevalleyDatum r ht).representation _ _ _ _).trans ?_
  rw [coe_chevalleyDatum_basis, chevalleyDatum_representation]
  exact congrArg (fun T => T (Pi.single j 1)) (pinnedRepresentation_ι_rootGenerator r ht i)

/-- **The diagonal torus of `GL_{r+1}`**, as a toral extension of the standard datum of type `A_r`:
the weights are the standard basis `ε_0, …, ε_r` of `ℤ^{r+1}` and the simple roots are
`ε_i - ε_{i+1}`. A character `μ` restricts to the character of the torus of `SL_{r+1}` with
fundamental-weight coordinates `μ_i - μ_{i+1}`. -/
noncomputable def toralExtension : (chevalleyDatum r ht).ToralExtension (Fin (r + 1)) where
  weight := fun j : Fin (r + 1) => Pi.single j 1
  simpleRoot := fun i : Fin r => Pi.single i.castSucc 1 - Pi.single i.succ 1
  weight_eq_add_of_repr_ne_zero i j k h :=
    single_eq_add_of_rep_rootGenerator_ne_zero r fun h0 => h <| Int.cast_eq_zero.mp <|
      (intCast_repr_kostantRootOperator r ht i j k).trans h0
  restrict := LinearMap.funLeft ℤ ℤ (Fin.castSucc : Fin r → _) -
    LinearMap.funLeft ℤ ℤ (Fin.succ : Fin r → _)
  restrict_weight := fun j : Fin (r + 1) => by
    rw [chevalleyDatum_coordinateWeight]
    have h (i : Fin r) : (LinearMap.funLeft ℤ ℤ (Fin.castSucc : Fin r → _) -
        LinearMap.funLeft ℤ ℤ (Fin.succ : Fin r → _)) (Pi.single j 1) i = weight r j i := by
      simp only [weight_def, LinearMap.sub_apply, Pi.sub_apply, LinearMap.funLeft_apply,
        Pi.single_apply, eq_comm]
    -- The index type `Fin (DynkinType.A r).rank` of the goal is `Fin r` by definition.
    exact funext h
  span_range_weight_eq_top := by
    have h : (fun j : Fin (r + 1) => (Pi.single j 1 : Fin (r + 1) → ℤ)) =
        Pi.basisFun ℤ (Fin (r + 1)) := funext fun j => (Pi.basisFun_apply ..).symm
    -- The index type `Fin (chevalleyDatum r ht).dim` of the goal is `Fin (r + 1)` by definition.
    exact h ▸ (Pi.basisFun ℤ (Fin (r + 1))).span_eq

/-- The weight of the `j`-th standard basis vector is `ε_j`. -/
@[simp]
theorem toralExtension_weight (j : Fin (r + 1)) :
    (toralExtension r ht).weight j = Pi.single j 1 :=
  (rfl)

/-- The `i`-th simple root is `ε_i - ε_{i+1}`. -/
@[simp]
theorem toralExtension_simpleRoot (i : Fin r) :
    (toralExtension r ht).simpleRoot i = Pi.single i.castSucc 1 - Pi.single i.succ 1 :=
  (rfl)

/-- Restriction to the diagonal torus of `SL_{r+1}`, in fundamental-weight coordinates. -/
@[simp↓]
theorem toralExtension_restrict_apply (μ : Fin (r + 1) → ℤ) (i : Fin r) :
    (toralExtension r ht).restrict μ i = μ i.castSucc - μ i.succ := by
  -- The restriction map is this difference, and `Fin (DynkinType.A r).rank` is `Fin r`, by
  -- definition.
  change (LinearMap.funLeft ℤ ℤ (Fin.castSucc : Fin r → _) -
    LinearMap.funLeft ℤ ℤ (Fin.succ : Fin r → _)) μ i = _
  rw [LinearMap.sub_apply, Pi.sub_apply, LinearMap.funLeft_apply, LinearMap.funLeft_apply]

end TauCeti.SlStd
