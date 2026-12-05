/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.LinearCombination

/-!
# Residue representatives at a split level place

On the side of a conjugate pair where the neighbour matrix has a pole, only the two marked
rows can contribute nonintegral entries. The second row's principal part is determined by the
first. This identifies the cosets modulo integral columns with one residue per column, even
when the matrix denominator is a unit multiple of the denominator used for the representatives.

The two-row representatives are those of `New.Seesaw.neighbourTranslation` and
`New.Seesaw.existsUnique_sub_neighbourCosetRep_mem` in
[lsernau/grh-lean, `New/UpperBound/Seesaw/NeighbourLattice.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean
-/

public section

namespace TauCeti.ThetaLift

variable {K : Type*} [Field K] {R : Subring K}

/-- The two marked entries after the lower triangular neighbour shear. The matrix denominator
is `c * p`, with `c` an integral unit. The slope of its pole is `-η⁻¹`. -/
def neighbourLevelColumn (p : R) (c η : Rˣ) (u v : R) : K × K :=
  let x := ((↑(c⁻¹ : Rˣ) * u : R) : K) / (p : K)
  (x, (v : K) - ((↑(η⁻¹ : Rˣ) : R) : K) * (x - (u : K)))

/-- The marked entries of the shear, in terms of its normalized first coordinate. -/
theorem neighbourLevelColumn_def (p : R) (c η : Rˣ) (u v : R) :
    neighbourLevelColumn p c η u v =
      let x := ((↑(c⁻¹ : Rˣ) * u : R) : K) / (p : K)
      (x, (v : K) - ((↑(η⁻¹ : Rˣ) : R) : K) * (x - (u : K))) := (rfl)

/-- In the triangular matrix formula the first entry is divided by `c * p`, before the
second row is updated. -/
theorem neighbourLevelColumn_eq_div (p : R) (c η : Rˣ) (u v : R) :
    neighbourLevelColumn p c η u v =
      let x := (u : K) / ((↑c * p : R) : K)
      (x, (v : K) - ((↑(η⁻¹ : Rˣ) : R) : K) * (x - (u : K))) := by
  have hc : (↑(↑(c⁻¹ : Rˣ) : R) : K) = (↑(↑c : R) : K)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← Subring.coe_mul, Units.inv_mul]
    rfl
  have hx : ((↑(c⁻¹ : Rˣ) * u : R) : K) / (p : K) = (u : K) / ((↑c * p : R) : K) := by
    simp only [Subring.coe_mul, hc, div_eq_mul_inv, mul_inv_rev]
    ring
  simp only [neighbourLevelColumn_def, hx]

/-- The marked entries of the translation associated to an integral lift `r` of a residue. -/
def neighbourLevelTranslation (p : R) (η : Rˣ) (r : R) : K × K :=
  (((↑η * r : R) : K) / (p : K), -(r : K) / (p : K))

/-- The two entries of a residue translation. -/
theorem neighbourLevelTranslation_def (p : R) (η : Rˣ) (r : R) :
    neighbourLevelTranslation p η r =
      (((↑η * r : R) : K) / (p : K), -(r : K) / (p : K)) := (rfl)

/-- Every residue translation lies in the image of the integral columns under the shear. -/
theorem neighbourLevelTranslation_mem_range (p : R) (c η : Rˣ) (r : R) :
    neighbourLevelTranslation p η r ∈ Set.range (fun uv : R × R ↦
      neighbourLevelColumn p c η uv.1 uv.2) := by
  let u : R := ↑c * (↑η * r)
  refine ⟨(u, -(↑(η⁻¹ : Rˣ) * u)), ?_⟩
  have hu : ↑(c⁻¹ : Rˣ) * u = (↑η * r : R) := Units.inv_mul_cancel_left c _
  have hr : (↑(↑(η⁻¹ : Rˣ) : R) : K) * ((↑η * r : R) : K) = (r : K) := by
    rw [← Subring.coe_mul, Units.inv_mul_cancel_left]
  simp only [neighbourLevelColumn_def, neighbourLevelTranslation_def, hu]
  refine Prod.ext rfl ?_
  push_cast at hr ⊢
  linear_combination -hr / (p : K)

/-- The difference between a sheared column and a residue translation is integral precisely
when the residue is the normalized first entry, after multiplication by `η⁻¹`. -/
theorem neighbourLevelColumn_sub_translation_mem_iff {p : R} (hp : p ≠ 0)
    (c η : Rˣ) (u v r : R) :
    neighbourLevelColumn p c η u v - neighbourLevelTranslation p η r ∈ R.prod R ↔
      Ideal.Quotient.mk (Ideal.span {p}) r =
        Ideal.Quotient.mk (Ideal.span {p}) (↑(η⁻¹ : Rˣ) * (↑(c⁻¹ : Rˣ) * u)) := by
  let a : R := ↑(η⁻¹ : Rˣ)
  let w : R := ↑(c⁻¹ : Rˣ) * u
  let d : K := (w : K) / (p : K) - ((↑η * r : R) : K) / (p : K)
  have hη : a * (↑η * r) = r := Units.inv_mul_cancel_left η r
  have h := congrArg (fun z : R ↦ (z : K)) hη
  push_cast at h
  have hd : (a : K) * d = ((a * w - r : R) : K) / (p : K) := by
    dsimp only [d]
    push_cast
    linear_combination -h / (p : K)
  have h₂ : (v : K) - (a : K) * ((w : K) / (p : K) - (u : K)) - (-(r : K) / (p : K)) =
      (v : K) + (a : K) * (u : K) - (a : K) * d := by
    dsimp only [d]
    push_cast
    linear_combination -h / (p : K)
  rw [neighbourLevelColumn_def, neighbourLevelTranslation_def, Subring.mem_prod,
    Prod.fst_sub, Prod.snd_sub, h₂]
  refine (and_iff_left_of_imp fun h₁ ↦ R.sub_mem (R.add_mem v.property
    (R.mul_mem a.property u.property)) (R.mul_mem a.property h₁)).trans ?_
  have hdm : d ∈ R ↔ (a : K) * d ∈ R := by
    refine ⟨R.mul_mem a.property, fun hx ↦ ?_⟩
    have he : (↑(↑η : R) : K) * (a : K) = 1 := congrArg (fun z : R ↦ (z : K)) η.mul_inv
    simpa only [← mul_assoc, he, one_mul] using R.mul_mem (↑η : R).property hx
  rw [hdm, hd, eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton']
  have hpK : (p : K) ≠ 0 := Subtype.coe_injective.ne hp
  constructor
  · intro hm
    exact ⟨⟨_, hm⟩, Subtype.ext (div_mul_cancel₀ _ hpK)⟩
  · rintro ⟨z, hz⟩
    have he := congrArg (fun t : R ↦ (t : K)) hz
    rw [← he, Subring.coe_mul, mul_div_cancel_right₀ _ hpK]
    exact z.property

/-- For any choice of lifts of the residues, a matrix of sheared columns differs from exactly
one residue-indexed translation matrix by integral entries. Columns are independent, so the
index type need not be finite. -/
theorem existsUnique_neighbourLevelResidues {J : Type*} {p : R} (hp : p ≠ 0)
    (c η : Rˣ) (u v : J → R) (lift : R ⧸ Ideal.span {p} → R)
    (hlift : Function.RightInverse lift (Ideal.Quotient.mk (Ideal.span {p}))) :
    ∃! y : J → R ⧸ Ideal.span {p}, ∀ j,
      neighbourLevelColumn p c η (u j) (v j) - neighbourLevelTranslation p η (lift (y j)) ∈
        R.prod R := by
  let y : J → R ⧸ Ideal.span {p} := fun j ↦
    Ideal.Quotient.mk (Ideal.span {p}) (↑(η⁻¹ : Rˣ) * (↑(c⁻¹ : Rˣ) * u j))
  refine ⟨y, fun j ↦ (neighbourLevelColumn_sub_translation_mem_iff hp c η _ _ _).mpr
    (hlift (y j)), fun z hz ↦ funext fun j ↦ ?_⟩
  exact (hlift (z j)).symm.trans
    ((neighbourLevelColumn_sub_translation_mem_iff hp c η _ _ _).mp (hz j))

end TauCeti.ThetaLift
