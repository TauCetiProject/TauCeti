/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.BottPeriodicity
import TauCeti.LinearAlgebra.CliffordAlgebra.QuaternionPlane

/-!
# The negative-plane recurrence for real Clifford algebras

Adjoining a hyperbolic plane to a real quadratic module tensors its Clifford algebra with
`M₂(ℝ)` and leaves the form alone (`CliffordAlgebra.hyperbolicEquivTensor`). This file proves the
companion step for the **negative definite** plane: adjoining two generators which both square to
`-1` tensors the Clifford algebra with `Cliff(0,2) ≅ ℍ` **and negates the form**,

`Cliff(Q ⊥ ⟨-1, -1⟩) ≅ Cliff(-Q) ⊗ᵣ ℍ`.

The mechanism is the plane's volume element `ω = e₀e₁`. It squares to `-1` — rather than to `+1`,
as the hyperbolic volume element does — and it commutes with the old generators while
anticommuting with the two new ones, so `m ↦ ι m · ω` turns the old generators into generators
for the *negated* form. On the standard signature forms this reads

`Cliff(p, q + 2) ≅ Cliff(q, p) ⊗ᵣ ℍ`,

the negative-plane companion of `TauCeti.realCliffordSignatureSwitchRecurrenceEquiv`
(`Cliff(p + 2, q) ≅ Cliff(q, p) ⊗ᵣ M₂(ℝ)`). The two recurrences are what the eightfold
periodicity table of the real Clifford algebras is assembled from; composing them across four
negative generators already gives the signature-preserving four-step recurrence

`Cliff(p, q + 4) ≅ Cliff(p, q) ⊗ᵣ M₂(ℝ) ⊗ᵣ ℍ`

proved at the end of the file.

## Implementation notes

The generic recurrence is the case `a = b = -1` of the quaternion-plane splitting
`CliffordAlgebra.quaternionPlaneEquivTensor`, `C(⟨a, b⟩ ⊥ Q) ≅ ℍ[R, a, b] ⊗ C(-a⁻¹b⁻¹ · Q)`, whose
rescaled form `-a⁻¹b⁻¹ · Q` is then `-Q`. `CliffordAlgebra.negativePlaneEquivQuaternion` moves the
plane to the front along `TauCeti.realCliffordZeroTwoIsometry`, applies that splitting, and swaps
the two tensor factors back; `CliffordAlgebra.negativePlaneEquivTensor` then reads the quaternion
factor as `Cliff(0,2)` through `TauCeti.realCliffordZeroTwoEquivQuaternion`. The general splitting
is stated for units, and its coefficients `((-1 : ℝˣ) : ℝ)` are definitionally the `-1` of `ℍ[ℝ]`.

## Main definitions

* `TauCeti.realCliffordZeroTwoVolume`: the volume element `e₀e₁` of `Cliff(0,2)`, with its square
  and its anticommutation with the generators;
* `TauCeti.realCliffordNegativePlaneSplitIsometry`: the coordinate isometry separating the last
  two negative coordinates of a standard signature form;
* `CliffordAlgebra.negativePlaneEquivQuaternion`: `Cliff(Q ⊥ ⟨-1, -1⟩) ≅ Cliff(-Q) ⊗ᵣ ℍ` for an
  arbitrary real quadratic module, and `CliffordAlgebra.negativePlaneEquivTensor` for its form
  with `Cliff(0,2)` in place of `ℍ`;
* `TauCeti.realCliffordQuaternionRecurrenceEquiv`: the standard-signature recurrence
  `Cliff(p, q + 2) ≅ Cliff(q, p) ⊗ᵣ ℍ`;
* `TauCeti.realCliffordFourNegativeRecurrenceEquiv`:
  `Cliff(p, q + 4) ≅ Cliff(p, q) ⊗ᵣ M₂(ℝ) ⊗ᵣ ℍ`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I, Proposition 4.2.
-/

public section

open Module QuadraticMap
open scoped Quaternion TensorProduct
open CliffordAlgebra

namespace TauCeti

/-! ### The volume element of the negative definite plane -/

/-- The **volume element** of the negative definite plane: the product of the two coordinate
generators of `Cliff(0,2)`. It squares to `-1` and anticommutes with every generator, which is
what drives the negative-plane recurrence below. -/
noncomputable def realCliffordZeroTwoVolume : CliffordAlgebra (realCliffordForm 0 2) :=
  ι _ (Pi.single 0 1) * ι _ (Pi.single 1 1)

/-- The defining equation of the volume element: it is the product of the two coordinate
generators of `Cliff(0,2)`. This is deliberately not a `simp` lemma — the volume element is the
normal form, and the lemmas below which mention it do so in that form. -/
theorem realCliffordZeroTwoVolume_def :
    realCliffordZeroTwoVolume =
      ι (realCliffordForm 0 2) (Pi.single 0 1) *
        ι (realCliffordForm 0 2) (Pi.single 1 1) := (rfl)

/-- Under `Cliff(0,2) ≅ ℍ` the volume element is the quaternion unit `k = ij`. -/
@[simp]
theorem realCliffordZeroTwoEquivQuaternion_volume :
    realCliffordZeroTwoEquivQuaternion realCliffordZeroTwoVolume = ⟨0, 0, 0, 1⟩ := by
  have h : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ := by ext <;> simp
  rw [realCliffordZeroTwoVolume_def, map_mul, realCliffordZeroTwoEquivQuaternion_ι,
    realCliffordZeroTwoEquivQuaternion_ι]
  exact h

/-- The volume element of the negative definite plane squares to `-1`. -/
@[simp]
theorem realCliffordZeroTwoVolume_sq :
    realCliffordZeroTwoVolume * realCliffordZeroTwoVolume = -1 := by
  have h : (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) * ⟨0, 0, 0, 1⟩ = -1 := by ext <;> simp
  apply realCliffordZeroTwoEquivQuaternion.injective
  rw [map_mul, map_neg, map_one, realCliffordZeroTwoEquivQuaternion_volume]
  exact h

/-- The volume element of the negative definite plane anticommutes with every generator. -/
theorem realCliffordZeroTwoVolume_anticomm (v : Fin (0 + 2) → ℝ) :
    realCliffordZeroTwoVolume * ι (realCliffordForm 0 2) v +
      ι (realCliffordForm 0 2) v * realCliffordZeroTwoVolume = 0 := by
  have h : ∀ a b : ℝ, (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) * ⟨0, a, b, 0⟩ + ⟨0, a, b, 0⟩ * ⟨0, 0, 0, 1⟩ = 0 := by
    intro a b
    ext <;> simp
  apply realCliffordZeroTwoEquivQuaternion.injective
  rw [map_add, map_mul, map_mul, map_zero, realCliffordZeroTwoEquivQuaternion_volume,
    realCliffordZeroTwoEquivQuaternion_ι]
  exact h (v 0) (v 1)

/-! ### The negative-plane coordinate splitter -/

/-- The coordinate isometry which separates the last two negative coordinates of a standard
signature form as a negative definite plane. -/
def realCliffordNegativePlaneSplitIsometry (p q : ℕ) :
    (realCliffordForm p (q + 1 + 1)).IsometryEquiv
      ((realCliffordForm p q).prod (realCliffordForm 0 2)) :=
  realCliffordSplitIsometry p 0 q 2

/-- The positive coordinates retained by `realCliffordNegativePlaneSplitIsometry`. -/
@[simp]
theorem realCliffordNegativePlaneSplitIsometry_fst_pos (p q : ℕ)
    (v : Fin (p + (q + 1 + 1)) → ℝ) (i : Fin p) :
    (realCliffordNegativePlaneSplitIsometry p q v).1 (i.castAdd q) =
      v (i.castAdd (q + 1 + 1)) := by
  -- The bundled-isometry coercion does not expose the shared splitter with `dsimp`.
  change (realCliffordSplitIsometry p 0 q 2 v).1 _ = _
  rw [realCliffordSplitIsometry_fst_pos]
  congr 1

/-- The negative coordinates retained by `realCliffordNegativePlaneSplitIsometry`. -/
@[simp]
theorem realCliffordNegativePlaneSplitIsometry_fst_neg (p q : ℕ)
    (v : Fin (p + (q + 1 + 1)) → ℝ) (i : Fin q) :
    (realCliffordNegativePlaneSplitIsometry p q v).1 (i.natAdd p) =
      v (i.castSucc.castSucc.natAdd p) := by
  -- The bundled-isometry coercion does not expose the shared splitter with `dsimp`.
  change (realCliffordSplitIsometry p 0 q 2 v).1 _ = _
  rw [realCliffordSplitIsometry_fst_neg]
  congr 1

/-- The first of the two negative coordinates extracted by
`realCliffordNegativePlaneSplitIsometry`. -/
@[simp]
theorem realCliffordNegativePlaneSplitIsometry_snd_zero (p q : ℕ)
    (v : Fin (p + (q + 1 + 1)) → ℝ) :
    (realCliffordNegativePlaneSplitIsometry p q v).2 0 =
      v ((Fin.last q).castSucc.natAdd p) := by
  convert realCliffordSplitIsometry_snd_neg p 0 q 2 v (0 : Fin 2) using 1 <;>
    congr

/-- The second of the two negative coordinates extracted by
`realCliffordNegativePlaneSplitIsometry`. -/
@[simp]
theorem realCliffordNegativePlaneSplitIsometry_snd_one (p q : ℕ)
    (v : Fin (p + (q + 1 + 1)) → ℝ) :
    (realCliffordNegativePlaneSplitIsometry p q v).2 1 =
      v ((Fin.last (q + 1)).natAdd p) := by
  convert realCliffordSplitIsometry_snd_neg p 0 q 2 v (1 : Fin 2) using 1 <;>
    congr

end TauCeti

namespace CliffordAlgebra

section NegativePlane

open TauCeti

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
variable (Q : QuadraticForm ℝ M)

/-! ### The negative plane as the quaternion plane `⟨-1, -1⟩` -/

/-- The coordinate isometry which moves the negative definite plane in front of `Q`, read in the
coordinates of Mathlib's quaternion form `CliffordAlgebraQuaternion.Q (-1) (-1)`. The
coefficients are spelled as the units `quaternionPlaneEquivTensor` is stated with. -/
private def negativePlaneSwapIsometry :
    (Q.prod (realCliffordForm 0 2)).IsometryEquiv
      ((CliffordAlgebraQuaternion.Q (↑(-1 : ℝˣ) : ℝ) ↑(-1 : ℝˣ)).prod Q) :=
  (IsometryEquiv.prodComm Q _).trans (realCliffordZeroTwoIsometry.prod (IsometryEquiv.refl Q))

/-- At `a = b = -1` the rescaled form `-a⁻¹b⁻¹ • Q` of `quaternionPlaneEquivTensor` is `-Q`. -/
private def negOneScaleIsometry :
    ((-(↑(-1 : ℝˣ)⁻¹ * ↑(-1 : ℝˣ)⁻¹) : ℝ) • Q).IsometryEquiv (-Q) :=
  ⟨LinearEquiv.refl ℝ M, fun m => by simp⟩

/-- **The negative-plane recurrence, quaternionic form**: adjoining a negative definite plane
tensors the Clifford algebra with the quaternions and negates the form. This is the splitting
`CliffordAlgebra.quaternionPlaneEquivTensor` of the quaternion plane `⟨-1, -1⟩`, with the plane
moved to the right on both sides. -/
noncomputable def negativePlaneEquivQuaternion :
    CliffordAlgebra (Q.prod (realCliffordForm 0 2)) ≃ₐ[ℝ]
      (CliffordAlgebra (-Q) ⊗[ℝ] ℍ[ℝ]) :=
  -- `ℍ[ℝ, ↑(-1 : ℝˣ), ↑(-1 : ℝˣ)]` is `ℍ[ℝ]` by `Units.val_neg` and `Units.val_one`, both `rfl`.
  (equivOfIsometry (negativePlaneSwapIsometry Q)).trans <|
    (quaternionPlaneEquivTensor Q (-1) (-1)).trans <|
      (Algebra.TensorProduct.comm ℝ _ _).trans <|
        Algebra.TensorProduct.congr (equivOfIsometry (negOneScaleIsometry Q)) AlgEquiv.refl

/-- `negativePlaneEquivQuaternion` sends an old generator to `ι m ⊗ ω` and a new one to the
imaginary quaternion `v 0 · i + v 1 · j`, both read through `Cliff(0,2) ≅ ℍ`. -/
@[simp]
theorem negativePlaneEquivQuaternion_ι (x : M × (Fin (0 + 2) → ℝ)) :
    negativePlaneEquivQuaternion Q (ι _ x) =
      ι (-Q) x.1 ⊗ₜ[ℝ]
          realCliffordZeroTwoEquivQuaternion realCliffordZeroTwoVolume +
        (1 : CliffordAlgebra (-Q)) ⊗ₜ[ℝ]
          realCliffordZeroTwoEquivQuaternion
            (ι (realCliffordForm 0 2) x.2) := by
  -- Apply the quaternion-plane splitting before `simp` rewrites the unit coefficients `↑(-1)`.
  simp only [negativePlaneEquivQuaternion, AlgEquiv.trans_apply, equivOfIsometry_apply,
    map_apply_ι, quaternionPlaneEquivTensor_ι]
  simp [negativePlaneSwapIsometry, negOneScaleIsometry, ← IsometryEquiv.coe_toLinearEquiv,
    add_comm]

/-- The inverse of `negativePlaneEquivQuaternion` on the tensor representing an old generator:
the quaternion factor is the unit `k`, the image of the plane's volume element. -/
@[simp]
theorem negativePlaneEquivQuaternion_symm_apply_ι_base (m : M) :
    (negativePlaneEquivQuaternion Q).symm
        (ι (-Q) m ⊗ₜ[ℝ] (⟨0, 0, 0, 1⟩ : ℍ[ℝ])) =
      ι _ (m, 0) := by
  rw [AlgEquiv.symm_apply_eq, negativePlaneEquivQuaternion_ι]
  simp

/-- The inverse of `negativePlaneEquivQuaternion` on the tensor representing a new generator:
the quaternion factor is the imaginary quaternion `v 0 * i + v 1 * j`. -/
@[simp]
theorem negativePlaneEquivQuaternion_symm_apply_ι_plane (v : Fin (0 + 2) → ℝ) :
    (negativePlaneEquivQuaternion Q).symm
        ((1 : CliffordAlgebra (-Q)) ⊗ₜ[ℝ] (⟨0, v 0, v 1, 0⟩ : ℍ[ℝ])) =
      ι _ (0, v) := by
  rw [AlgEquiv.symm_apply_eq, negativePlaneEquivQuaternion_ι]
  simp

/-- **The negative-plane recurrence.** Adjoining two generators which square to `-1` to a real
quadratic module tensors its Clifford algebra with `Cliff(0,2)` and negates the form. -/
noncomputable def negativePlaneEquivTensor :
    CliffordAlgebra (Q.prod (realCliffordForm 0 2)) ≃ₐ[ℝ]
      (CliffordAlgebra (-Q) ⊗[ℝ]
        CliffordAlgebra (realCliffordForm 0 2)) :=
  (negativePlaneEquivQuaternion Q).trans
    (Algebra.TensorProduct.congr AlgEquiv.refl realCliffordZeroTwoEquivQuaternion.symm)

/-- `negativePlaneEquivTensor` sends an old generator to `ι m ⊗ ω` and a new one to `1 ⊗ ι v`. -/
@[simp]
theorem negativePlaneEquivTensor_ι (x : M × (Fin (0 + 2) → ℝ)) :
    negativePlaneEquivTensor Q (ι _ x) =
      ι (-Q) x.1 ⊗ₜ[ℝ] realCliffordZeroTwoVolume +
        (1 : CliffordAlgebra (-Q)) ⊗ₜ[ℝ]
          ι (realCliffordForm 0 2) x.2 := by
  simp only [negativePlaneEquivTensor, AlgEquiv.trans_apply, negativePlaneEquivQuaternion_ι,
    map_add, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.refl_toAlgHom, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply]

/-- The inverse of `negativePlaneEquivTensor` on the tensor representing an old generator. -/
@[simp]
theorem negativePlaneEquivTensor_symm_apply_ι_base (m : M) :
    (negativePlaneEquivTensor Q).symm
        (ι (-Q) m ⊗ₜ[ℝ] realCliffordZeroTwoVolume) =
      ι _ (m, 0) := by
  rw [AlgEquiv.symm_apply_eq, negativePlaneEquivTensor_ι]
  simp

/-- The inverse of `negativePlaneEquivTensor` on the tensor representing a new generator. -/
@[simp]
theorem negativePlaneEquivTensor_symm_apply_ι_plane (v : Fin (0 + 2) → ℝ) :
    (negativePlaneEquivTensor Q).symm
        ((1 : CliffordAlgebra (-Q)) ⊗ₜ[ℝ]
          ι (realCliffordForm 0 2) v) =
      ι _ (0, v) := by
  rw [AlgEquiv.symm_apply_eq, negativePlaneEquivTensor_ι]
  simp

end NegativePlane

end CliffordAlgebra

namespace TauCeti

/-! ### Negative-plane recurrences on standard signatures -/

/-- **The negative-plane signature recurrence** `Cliff(p, q + 2) ≅ Cliff(q, p) ⊗ ℍ`: two extra
negative generators switch the signature and tensor with the quaternions. This is the companion
of `TauCeti.realCliffordSignatureSwitchRecurrenceEquiv`, which does the same with two extra
positive generators and a factor of `M₂(ℝ)`. -/
noncomputable def realCliffordQuaternionRecurrenceEquiv (p q : ℕ) :
    CliffordAlgebra (realCliffordForm p (q + 1 + 1)) ≃ₐ[ℝ]
      CliffordAlgebra (realCliffordForm q p) ⊗[ℝ] ℍ[ℝ] :=
  (equivOfIsometry (realCliffordNegativePlaneSplitIsometry p q)).trans
    ((negativePlaneEquivQuaternion (realCliffordForm p q)).trans
      (Algebra.TensorProduct.congr
        (equivOfIsometry (realCliffordFormNegIsometry p q))
        (AlgEquiv.refl : ℍ[ℝ] ≃ₐ[ℝ] _)))

/-- The negative-plane signature recurrence on a Clifford generator: the coordinate isometry
splits off the last two negative coordinates, the generic recurrence multiplies the remaining
generator by the plane's volume element, and the negation isometry restores standard signature
coordinates. -/
@[simp]
theorem realCliffordQuaternionRecurrenceEquiv_ι (p q : ℕ)
    (v : Fin (p + (q + 1 + 1)) → ℝ) :
    realCliffordQuaternionRecurrenceEquiv p q (ι _ v) =
      ι (realCliffordForm q p)
            (realCliffordFormNegIsometry p q
              (realCliffordNegativePlaneSplitIsometry p q v).1) ⊗ₜ[ℝ]
          realCliffordZeroTwoEquivQuaternion realCliffordZeroTwoVolume +
        (1 : CliffordAlgebra (realCliffordForm q p)) ⊗ₜ[ℝ]
          realCliffordZeroTwoEquivQuaternion
            (ι (realCliffordForm 0 2)
              (realCliffordNegativePlaneSplitIsometry p q v).2) := by
  simp only [realCliffordQuaternionRecurrenceEquiv, AlgEquiv.trans_apply,
    equivOfIsometry_apply, map_apply_ι,
    negativePlaneEquivQuaternion_ι, map_add,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.refl_toAlgHom, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom, map_one,
    IsometryEquiv.toIsometry_apply]

/-- **The four-negative-generator recurrence** `Cliff(p, q + 4) ≅ Cliff(p, q) ⊗ M₂(ℝ) ⊗ ℍ`,
obtained by composing the negative-plane recurrence with the positive-plane one: four extra
negative generators restore the original signature. -/
noncomputable def realCliffordFourNegativeRecurrenceEquiv (p q : ℕ) :
    CliffordAlgebra (realCliffordForm p (q + 1 + 1 + 1 + 1)) ≃ₐ[ℝ]
      (CliffordAlgebra (realCliffordForm p q) ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ) ⊗[ℝ] ℍ[ℝ] :=
  (realCliffordQuaternionRecurrenceEquiv p (q + 1 + 1)).trans
    (Algebra.TensorProduct.congr (realCliffordSignatureSwitchRecurrenceEquiv q p)
      (AlgEquiv.refl : ℍ[ℝ] ≃ₐ[ℝ] _))

/-- The four-negative-generator recurrence on a Clifford generator: the negative-plane recurrence
splits off two of the four new coordinates, and the signature-switch recurrence transports the
remaining generator back to the original signature. -/
@[simp]
theorem realCliffordFourNegativeRecurrenceEquiv_ι (p q : ℕ)
    (v : Fin (p + (q + 1 + 1 + 1 + 1)) → ℝ) :
    realCliffordFourNegativeRecurrenceEquiv p q (ι _ v) =
      realCliffordSignatureSwitchRecurrenceEquiv q p
            (ι (realCliffordForm (q + 1 + 1) p)
              (realCliffordFormNegIsometry p (q + 1 + 1)
                (realCliffordNegativePlaneSplitIsometry p (q + 1 + 1) v).1)) ⊗ₜ[ℝ]
          realCliffordZeroTwoEquivQuaternion realCliffordZeroTwoVolume +
        (1 : CliffordAlgebra (realCliffordForm p q) ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ]
          realCliffordZeroTwoEquivQuaternion
            (ι (realCliffordForm 0 2)
              (realCliffordNegativePlaneSplitIsometry p (q + 1 + 1) v).2) := by
  simp only [realCliffordFourNegativeRecurrenceEquiv, AlgEquiv.trans_apply,
    realCliffordQuaternionRecurrenceEquiv_ι, map_add, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.refl_toAlgHom, AlgHom.coe_id, id_eq,
    AlgEquiv.coe_toAlgHom, map_one]

end TauCeti
