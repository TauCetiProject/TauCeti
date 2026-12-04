/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.RingTheory.MarkedIdeal.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Topology.LocalAtTarget
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.RingTheory.Derivation.Order.Topology

/-!
# Stalk-order threshold loci of ideal sheaves for marked ideals

`IdealSheafData.cosupport` extends the positive-mark threshold condition of the
ring-level `TauCeti.MarkedIdeal.cosupport` to arbitrary schemes and also allows mark zero.
On an affine chart, `IdealSheafData.mem_cosupport_iff_orderAt` computes membership using
the order of the ideal of sections at the corresponding prime, and
`IdealSheafData.mem_cosupport_iff_mem_cosupport_of_mem` identifies it with ring-level
cosupport membership for positive marks
(cf. Bierstone–Milman, *Canonical desingularization in characteristic zero*, §§4.1–4.2).

On a smooth scheme over a characteristic-zero field, stalk order is upper semicontinuous.
In particular, every cosupport is Zariski closed.

## References

* AxiomMath, *MMP*, `MMP/AlgebraicGeometry/Resolution/OrderUpperSemicontinuous.lean`,
  `isClosed_setOf_le_multAt` at commit `53e5ba1a99cff54a19cae10b910942ef991710e2`.
-/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

/-- The set of points of `X` where the stalk order of `I` is at least the mark `d`.
The zero mark imposes no order condition. -/
def cosupport (I : X.IdealSheafData) (d : ℕ) : Set X :=
  {x | (d : ℕ∞) ≤ I.stalkOrder x}

/-- The defining stalk-order threshold locus of `IdealSheafData.cosupport`.
Use the membership and special-mark equations for simplification without unfolding. -/
theorem cosupport_def (I : X.IdealSheafData) (d : ℕ) :
    I.cosupport d = {x | (d : ℕ∞) ≤ I.stalkOrder x} := (rfl)

/-- Membership in `I.cosupport d` is the stalk order inequality with threshold `d`. -/
@[simp]
theorem mem_cosupport_iff (I : X.IdealSheafData) (d : ℕ) (x : X) :
    x ∈ I.cosupport d ↔ (d : ℕ∞) ≤ I.stalkOrder x := (Iff.rfl)

/-- On an affine chart `U`, membership in `I.cosupport d` is the order inequality
for the ideal of sections at the corresponding prime. This is not `@[simp]` because
the chart `U` cannot be inferred from the left-hand side. -/
theorem mem_cosupport_iff_orderAt (I : X.IdealSheafData) (d : ℕ) (U : X.affineOpens)
    {x : X} (hxU : x ∈ U.val) :
    x ∈ I.cosupport d ↔ (d : ℕ∞) ≤ (I.ideal U).orderAt (U.property.primeIdealOf ⟨x, hxU⟩) := by
  rw [mem_cosupport_iff, I.stalkOrder_eq_orderAt U x hxU]

/-- At a positive mark, cosupport membership on an affine chart agrees with
membership in the `TauCeti.MarkedIdeal.cosupport` of the ideal of sections.
This is not `@[simp]` because the chart `U` cannot be inferred from the left-hand side. -/
theorem mem_cosupport_iff_mem_cosupport_of_mem (I : X.IdealSheafData) {d : ℕ}
    (hd : 0 < d) (U : X.affineOpens) {x : X} (hxU : x ∈ U.val) :
    x ∈ I.cosupport d ↔
      U.property.primeIdealOf ⟨x, hxU⟩ ∈
        (⟨I.ideal U, d, hd⟩ : TauCeti.MarkedIdeal _).cosupport := by
  rw [I.mem_cosupport_iff_orderAt d U hxU, TauCeti.MarkedIdeal.mem_cosupport_iff]

/-- Increasing the mark can only shrink the cosupport of an ideal sheaf. -/
theorem cosupport_antitone (I : X.IdealSheafData) : Antitone I.cosupport := by
  intro d e hde x hx
  have hdeENat : (d : ℕ∞) ≤ e := by exact_mod_cast hde
  exact (I.mem_cosupport_iff d x).2 (hdeENat.trans ((I.mem_cosupport_iff e x).1 hx))

/-- Enlarging the ideal sheaf can only shrink its cosupport at a fixed mark. -/
theorem cosupport_anti {I J : X.IdealSheafData} (h : I ≤ J) (d : ℕ) :
    J.cosupport d ⊆ I.cosupport d := by
  intro x hx
  exact (I.mem_cosupport_iff d x).2 (((J.mem_cosupport_iff d x).1 hx).trans (stalkOrder_anti h x))

/-- The cosupport of the sum of two ideal sheaves at a fixed mark is the intersection
of their cosupports at that mark. -/
@[simp]
theorem cosupport_sup (I J : X.IdealSheafData) (d : ℕ) :
    (I ⊔ J).cosupport d = I.cosupport d ∩ J.cosupport d := by
  ext x
  simp only [Set.mem_inter_iff, mem_cosupport_iff, stalkOrder_sup, le_min_iff]

/-- The zero ideal sheaf has full `cosupport` at every mark. -/
@[simp]
theorem cosupport_bot (d : ℕ) : (⊥ : X.IdealSheafData).cosupport d = Set.univ := by
  ext x
  simp only [mem_cosupport_iff, stalkOrder_bot, le_top, Set.mem_univ]

/-- Every ideal sheaf has full `cosupport` at mark zero. -/
@[simp]
theorem cosupport_zero (I : X.IdealSheafData) : I.cosupport 0 = Set.univ := by
  ext x
  simp only [mem_cosupport_iff, ENat.natCast_zero, zero_le, Set.mem_univ]

/-- At mark one, the cosupport of an ideal sheaf is its support. -/
@[simp]
theorem cosupport_one (I : X.IdealSheafData) : I.cosupport 1 = I.support := by
  ext x
  simp only [mem_cosupport_iff, ENat.natCast_one, one_le_stalkOrder_iff, SetLike.mem_coe]

/-- The unit ideal sheaf has empty `cosupport` at any positive mark `d`. -/
@[simp]
theorem cosupport_top {d : ℕ} (hd : 0 < d) : (⊤ : X.IdealSheafData).cosupport d = ∅ := by
  have hdENat : (0 : ℕ∞) < d := by exact_mod_cast hd
  ext x
  simp only [mem_cosupport_iff, stalkOrder_top, not_le.mpr hdENat, Set.mem_empty_iff_false]

open CategoryTheory Opposite in
/-- The stalk order of an ideal sheaf on a smooth scheme over a characteristic-zero field is
upper semicontinuous, including at the infinite threshold. -/
theorem upperSemicontinuous_stalkOrder {k : Type u} [Field k] [CharZero k]
    (I : X.IdealSheafData) (f : X ⟶ Spec (.of k)) [Smooth f] :
    UpperSemicontinuous I.stalkOrder := by
  refine upperSemicontinuous_iff_isClosed_preimage.mpr fun r ↦
    (TopologicalSpace.IsOpenCover.isClosed_iff_coe_preimage (iSup_affineOpens_eq_top X)).mpr ?_
  intro U
  let : X.Over (Spec (.of k)) := ⟨f⟩
  let : Smooth (X ↘ Spec (.of k)) := ‹Smooth f›
  let φ : k →+* Γ(X, U.val) := ((X.baseRingToStructurePresheaf k).app (op U.val)).hom
  have hφ : φ.Smooth :=
    TauCeti.AlgebraicGeometry.smooth_baseRingToStructurePresheaf_app k U.property
  algebraize [φ]
  have heq : (Subtype.val ⁻¹' (I.stalkOrder ⁻¹' Set.Ici r) : Set U.val) =
      U.property.primeIdealOf ⁻¹' {p | r ≤ (I.ideal U).orderAt p} := by
    exact Set.ext fun x ↦ Iff.of_eq (congrArg (r ≤ ·)
      (I.stalkOrder_eq_orderAt U x.val x.property))
  exact heq.symm ▸ (Ideal.isClosed_setOf_le_orderAt_of_smooth k (I.ideal U) r).preimage
    U.property.isoSpec.hom.continuous

open CategoryTheory in
/-- Every marked-ideal cosupport on a smooth scheme over a characteristic-zero field is
Zariski closed. -/
theorem isClosed_cosupport {k : Type u} [Field k] [CharZero k]
    (I : X.IdealSheafData) (f : X ⟶ Spec (.of k)) [Smooth f] (d : ℕ) :
    IsClosed (I.cosupport d) := by
  rw [I.cosupport_def]
  exact (I.upperSemicontinuous_stalkOrder f).isClosed_preimage (d : ℕ∞)

end AlgebraicGeometry.Scheme.IdealSheafData
