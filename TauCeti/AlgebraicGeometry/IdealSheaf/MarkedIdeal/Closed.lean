/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.MarkedIdeal.Basic

import Mathlib.Topology.LocalAtTarget
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.RingTheory.Derivation.Order.Topology

/-!
# Zariski closedness of ideal sheaf cosupports

On a smooth scheme over a characteristic-zero field, stalk order is upper semicontinuous.
In particular, every cosupport is Zariski closed.

## Main results

* `IdealSheafData.upperSemicontinuous_stalkOrder`: upper semicontinuity of stalk order,
  including at the infinite threshold.
* `IdealSheafData.isClosed_cosupport`: Zariski closedness of cosupport at every natural mark.

## References

* AxiomMath, *MMP*, `MMP/AlgebraicGeometry/Resolution/OrderUpperSemicontinuous.lean`,
  `isClosed_setOf_le_multAt` at commit `53e5ba1a99cff54a19cae10b910942ef991710e2`.
-/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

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
  -- The local `Over` instance makes `X ↘ Spec (.of k)` the supplied map `f`.
  let : Smooth (X ↘ Spec (.of k)) := ‹Smooth f›
  let φ : k →+* Γ(X, U.val) := ((X.baseRingToStructurePresheaf k).app (op U.val)).hom
  have hφ : φ.Smooth :=
    TauCeti.AlgebraicGeometry.smooth_baseRingToStructurePresheaf_app k U.property
  algebraize [φ]
  have heq : (Subtype.val ⁻¹' (I.stalkOrder ⁻¹' Set.Ici r) : Set {x : X // x ∈ U.val}) =
      U.property.primeIdealOf ⁻¹' {p | r ≤ (I.ideal U).orderAt p} := by
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq,
      I.stalkOrder_eq_orderAt U x hx]
  have hcontinuous : Continuous U.property.primeIdealOf := by
    -- The open subscheme has the subtype topology on the affine open.
    unfold IsAffineOpen.primeIdealOf
    exact U.property.isoSpec.hom.continuous
  rw [heq]
  exact (Ideal.isClosed_setOf_le_orderAt_of_smooth k (I.ideal U) r).preimage hcontinuous

open CategoryTheory in
/-- Every marked-ideal cosupport on a smooth scheme over a characteristic-zero field is
Zariski closed. -/
theorem isClosed_cosupport {k : Type u} [Field k] [CharZero k]
    (I : X.IdealSheafData) (f : X ⟶ Spec (.of k)) [Smooth f] (d : ℕ) :
    IsClosed (I.cosupport d) := by
  rw [I.cosupport_def]
  exact (I.upperSemicontinuous_stalkOrder f).isClosed_preimage (d : ℕ∞)

end AlgebraicGeometry.Scheme.IdealSheafData
