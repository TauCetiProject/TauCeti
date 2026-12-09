/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Residue representatives at a split level place

On the side of a conjugate pair where the neighbour matrix has a pole, only the two marked
rows can contribute nonintegral entries. The second row's principal part is determined by the
first. This identifies the cosets modulo integral columns with one residue per column, even
when the matrix denominator is a unit multiple of the denominator used for the representatives.

## Main results

* `TauCeti.ThetaLift.neighborLevelTranslation_mem_range`: every residue translation is the shear
  of an integral column.
* `TauCeti.ThetaLift.neighborLevelColumn_sub_neighborLevelTranslation_mem_iff`: a sheared column
  differs from a residue translation by an integral column exactly when the residue is the
  normalized first entry.
* `TauCeti.ThetaLift.existsUnique_forall_neighborLevelColumn_sub_neighborLevelTranslation_mem`:
  a matrix of sheared columns differs from exactly one residue-indexed translation matrix by
  integral entries. This is the uniqueness of the translation `T_y` in ShortGRH
  ThetaLiftChainsAndTheSeesawIdentity §3.9; the fixed class representative is not treated here.

## Provenance

* `New.Seesaw.neighbourTranslation` and `New.Seesaw.existsUnique_sub_neighbourCosetRep_mem` in
  `grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0).
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #50965](https://github.com/TauCetiProject/TauCeti/pull/50965).
-/

public section

namespace TauCeti.ThetaLift

variable {K : Type*} [Field K] {R : Subring K}

/-- In `K`, the inverse of a unit of a subring `R` is the inverse of its image. -/
private theorem coe_coe_units_inv (u : Rˣ) : ((↑(u⁻¹ : Rˣ) : R) : K) = ((u : R) : K)⁻¹ :=
  map_units_inv R.subtype u

/-- The two marked entries after the lower triangular neighbour shear. The matrix denominator
is `c * p`, with `c` an integral unit. The slope of its pole is `-η⁻¹`. -/
def neighborLevelColumn (p : R) (c η : Rˣ) (u v : R) : K × K :=
  (((↑(c⁻¹ : Rˣ) * u : R) : K) / p,
    (v : K) - ((↑(η⁻¹ : Rˣ) : R) : K) * (((↑(c⁻¹ : Rˣ) * u : R) : K) / p - u))

/-- The first marked entry of the shear. -/
@[simp]
theorem neighborLevelColumn_fst (p : R) (c η : Rˣ) (u v : R) :
    (neighborLevelColumn p c η u v).1 = ((↑(c⁻¹ : Rˣ) * u : R) : K) / p :=
  (rfl)

/-- The second marked entry of the shear. -/
@[simp]
theorem neighborLevelColumn_snd (p : R) (c η : Rˣ) (u v : R) :
    (neighborLevelColumn p c η u v).2 =
      (v : K) - ((↑(η⁻¹ : Rˣ) : R) : K) * (((↑(c⁻¹ : Rˣ) * u : R) : K) / p - u) :=
  (rfl)

/-- In the triangular matrix formula the first entry is divided by `c * p`. -/
theorem neighborLevelColumn_fst_eq_div (p : R) (c η : Rˣ) (u v : R) :
    (neighborLevelColumn p c η u v).1 = (u : K) / ((↑c * p : R) : K) := by
  simp only [neighborLevelColumn_fst, Subring.coe_mul, coe_coe_units_inv]
  ring

/-- The marked entries of the translation associated to an integral lift `r` of a residue. -/
def neighborLevelTranslation (p : R) (η : Rˣ) (r : R) : K × K :=
  (((↑η * r : R) : K) / p, -(r : K) / p)

/-- The first entry of a residue translation. -/
@[simp]
theorem neighborLevelTranslation_fst (p : R) (η : Rˣ) (r : R) :
    (neighborLevelTranslation p η r).1 = ((↑η * r : R) : K) / p :=
  (rfl)

/-- The second entry of a residue translation. -/
@[simp]
theorem neighborLevelTranslation_snd (p : R) (η : Rˣ) (r : R) :
    (neighborLevelTranslation p η r).2 = -(r : K) / p :=
  (rfl)

/-- Every residue translation lies in the image of the integral columns under the shear. -/
theorem neighborLevelTranslation_mem_range (p : R) (c η : Rˣ) (r : R) :
    neighborLevelTranslation p η r ∈ Set.range (fun uv : R × R ↦
      neighborLevelColumn p c η uv.1 uv.2) := by
  let u : R := ↑c * (↑η * r)
  refine ⟨(u, -(↑(η⁻¹ : Rˣ) * u)), ?_⟩
  have hu : ↑(c⁻¹ : Rˣ) * u = (↑η * r : R) := Units.inv_mul_cancel_left c _
  have hη : ((η : R) : K) ≠ 0 := by simp
  ext
  · simp [hu]
  · simp only [neighborLevelColumn_snd, neighborLevelTranslation_snd, hu,
      u, Subring.coe_mul, Subring.coe_neg, coe_coe_units_inv]
    field_simp
    ring

/-- The difference between a sheared column and a residue translation is integral precisely
when the residue is the normalized first entry, after multiplication by `η⁻¹`. -/
theorem neighborLevelColumn_sub_neighborLevelTranslation_mem_iff {p : R} (hp : p ≠ 0)
    (c η : Rˣ) (u v r : R) :
    neighborLevelColumn p c η u v - neighborLevelTranslation p η r ∈ R.prod R ↔
      Ideal.Quotient.mk (Ideal.span {p}) r =
        Ideal.Quotient.mk (Ideal.span {p}) (↑(η⁻¹ : Rˣ) * (↑(c⁻¹ : Rˣ) * u)) := by
  let D : K := ((↑(η⁻¹ : Rˣ) * (↑(c⁻¹ : Rˣ) * u) - r : R) : K) / p
  have hpK : (p : K) ≠ 0 := Subtype.coe_injective.ne hp
  have hηK : ((η : R) : K) ≠ 0 := by simp
  have hfst : (neighborLevelColumn p c η u v - neighborLevelTranslation p η r).1 =
      ((η : R) : K) * D := by
    simp only [D, Prod.fst_sub, neighborLevelColumn_fst, neighborLevelTranslation_fst]
    push_cast [coe_coe_units_inv]
    field_simp
  have hsnd : (neighborLevelColumn p c η u v - neighborLevelTranslation p η r).2 =
      (v : K) + ((↑(η⁻¹ : Rˣ) : R) : K) * u - ((↑(η⁻¹ : Rˣ) : R) : K) *
        (neighborLevelColumn p c η u v - neighborLevelTranslation p η r).1 := by
    simp only [Prod.fst_sub, Prod.snd_sub, neighborLevelColumn_snd, neighborLevelColumn_fst,
      neighborLevelTranslation_fst, neighborLevelTranslation_snd]
    push_cast [coe_coe_units_inv]
    field_simp
    ring
  rw [Subring.mem_prod, hsnd]
  refine (and_iff_left_of_imp fun h₁ ↦ R.sub_mem (R.add_mem v.property
    (R.mul_mem (↑(η⁻¹ : Rˣ) : R).property u.property))
    (R.mul_mem (↑(η⁻¹ : Rˣ) : R).property h₁)).trans ?_
  have hdm : ((η : R) : K) * D ∈ R ↔ D ∈ R := by
    refine ⟨fun hx ↦ ?_, R.mul_mem (η : R).property⟩
    simpa [coe_coe_units_inv, hηK] using R.mul_mem (↑(η⁻¹ : Rˣ) : R).property hx
  rw [hfst, hdm, eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton']
  constructor
  · intro hm
    exact ⟨⟨_, hm⟩, Subtype.ext (by rw [Subring.coe_mul]; exact div_mul_cancel₀ _ hpK)⟩
  · rintro ⟨z, hz⟩
    rw [show D = ((z * p : R) : K) / p by rw [hz], Subring.coe_mul, mul_div_cancel_right₀ _ hpK]
    exact z.property

/-- For any choice of lifts of the residues, a matrix of sheared columns differs from exactly
one residue-indexed translation matrix by integral entries. Columns are independent, so the
index type need not be finite. -/
theorem existsUnique_forall_neighborLevelColumn_sub_neighborLevelTranslation_mem {J : Type*}
    {p : R} (hp : p ≠ 0) (c η : Rˣ) (u v : J → R) (lift : R ⧸ Ideal.span {p} → R)
    (hlift : Function.RightInverse lift (Ideal.Quotient.mk (Ideal.span {p}))) :
    ∃! y : J → R ⧸ Ideal.span {p}, ∀ j,
      neighborLevelColumn p c η (u j) (v j) - neighborLevelTranslation p η (lift (y j)) ∈
        R.prod R := by
  let y : J → R ⧸ Ideal.span {p} := fun j ↦
    Ideal.Quotient.mk (Ideal.span {p}) (↑(η⁻¹ : Rˣ) * (↑(c⁻¹ : Rˣ) * u j))
  refine ⟨y, fun j ↦ (neighborLevelColumn_sub_neighborLevelTranslation_mem_iff hp c η _ _ _).mpr
    (hlift (y j)), fun z hz ↦ funext fun j ↦ ?_⟩
  exact (hlift (z j)).symm.trans
    ((neighborLevelColumn_sub_neighborLevelTranslation_mem_iff hp c η _ _ _).mp (hz j))

end TauCeti.ThetaLift
