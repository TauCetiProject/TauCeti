/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup.Split
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Split.Coordinates
import TauCeti.Algebra.Group.Prod

/-!
# General unitary groups over the split quadratic algebra

Let `F` be a field and `H` a signed Hermitian space over `F × F` that is finite-dimensional
over `F`. If `A` is the first idempotent summand, restriction to `A` and the multiplier
identify the similitude group with `GL(A) × Fˣ`.

In the coordinates of `SignedHermitianSpace.splitCoordinates` the inverse
sends `(g, c)` to the action `(x, ℓ) ↦ (g x, c • (ℓ ∘ g⁻¹))` with multiplier `c`. This gives
the split coordinates for unitary doubling, including the independent multiplier at rank zero.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  §§4.1.1 and 4.3.1.
-/

public section

namespace TauCeti.SignedHermitianSpace

variable {F V : Type*} [Field F] [AddCommGroup V] [Module (F × F) V] [Module F V]
  [IsScalarTower F (F × F) V] [Module.Finite F V] {ε : ℤˣ}
  (H : SignedHermitianSpace (F × F) V (RingEquiv.prodComm : F × F ≃+* F × F) ε)

/-- Split general unitary coordinates, given by the action on the first idempotent
summand and the recorded multiplier. -/
noncomputable def splitSimilitudeGroupEquiv :
    H.form.similitudeGroup F ≃* (splitFst F V ≃ₗ[F] splitFst F V) × Fˣ :=
  H.form.splitSimilitudeEquiv.trans (H.splitIsometryGroupEquiv.prodCongr (.refl _))

/-- The second coordinate is the multiplier, also when the module is zero. -/
@[simp]
theorem splitSimilitudeGroupEquiv_snd (e : H.form.similitudeGroup F) :
    (H.splitSimilitudeGroupEquiv e).2 = e.val.2 :=
  H.form.splitSimilitudeEquiv_snd e

/-- The inverse realizes the specified multiplier. -/
@[simp]
theorem coe_splitSimilitudeGroupEquiv_symm_snd
    (p : (splitFst F V ≃ₗ[F] splitFst F V) × Fˣ) :
    (H.splitSimilitudeGroupEquiv.symm p).val.2 = p.2 :=
  H.form.coe_splitSimilitudeEquiv_symm_snd (H.splitIsometryGroupEquiv.symm p.1, p.2)

/-- A pair acts on the functional coordinate by the inverse dual times the multiplier. -/
@[simp]
theorem splitCoordinates_splitSimilitudeGroupEquiv_symm_apply
    (p : (splitFst F V ≃ₗ[F] splitFst F V) × Fˣ) (v : V) :
    H.splitCoordinates ((H.splitSimilitudeGroupEquiv.symm p).val.1 v) =
      (p.1 (H.splitCoordinates v).1, p.2 • p.1.symm.dualMap (H.splitCoordinates v).2) := by
  rw [splitSimilitudeGroupEquiv, MulEquiv.symm_trans_apply,
    LinearMap.coe_splitSimilitudeEquiv_symm_fst_apply, splitCoordinates_smul]
  simp [Units.smul_def]

/-- The two coordinates of the action of a given similitude. -/
theorem splitCoordinates_similitude (e : H.form.similitudeGroup F) (v : V) :
    H.splitCoordinates (e.val.1 v) =
      ((H.splitSimilitudeGroupEquiv e).1 (H.splitCoordinates v).1,
        e.val.2 • (H.splitSimilitudeGroupEquiv e).1.symm.dualMap (H.splitCoordinates v).2) := by
  simpa only [MulEquiv.symm_apply_apply, splitSimilitudeGroupEquiv_snd] using
    H.splitCoordinates_splitSimilitudeGroupEquiv_symm_apply (H.splitSimilitudeGroupEquiv e) v

/-- The general linear coordinate is restriction to the first idempotent summand. -/
@[simp]
theorem coe_splitSimilitudeGroupEquiv_fst_apply (e : H.form.similitudeGroup F)
    (x : splitFst F V) :
    ((H.splitSimilitudeGroupEquiv e).1 x : V) = e.val.1 x := by
  rw [splitSimilitudeGroupEquiv, MulEquiv.trans_apply, MulEquiv.prodCongr_apply]
  simp only [coe_splitIsometryGroupEquiv_apply, LinearMap.coe_splitSimilitudeEquiv_fst_apply]
  rw [← map_smul, ← mem_splitFst_iff.mp x.property, smul_smul]
  simp

/-- The inclusion of the unitary group is the inclusion of the first factor. -/
@[simp]
theorem splitSimilitudeGroupEquiv_isometryToSimilitude (g : H.form.isometryGroup) :
    H.splitSimilitudeGroupEquiv (H.form.isometryToSimilitude F g) =
      (H.splitIsometryGroupEquiv g, 1) := by
  simp [splitSimilitudeGroupEquiv]

end TauCeti.SignedHermitianSpace
