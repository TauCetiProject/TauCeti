/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.StableHamiltonian
public import TauCeti.Geometry.Contact.Volume
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.TwoForm

/-!
# The orientation of a stable Hamiltonian structure

Let `(α, ω)` be a stable Hamiltonian structure on a manifold `M` of dimension `2 n + 1`. Then
`α ∧ ωⁿ` is a volume form (`TauCeti.SmoothForm.IsStableHamiltonian.wedge_wedgePow_apply_ne_zero`),
and `TauCeti.SmoothForm.IsStableHamiltonian.volumeOrientation` is the orientation on which it is
positive. On a manifold which is already oriented, a stable Hamiltonian structure is usually
required to be *positive*, `α ∧ ωⁿ > 0`; this says that the given orientation is the one defined
here. For a contact form `α` and `ω = dα` it is the contact orientation
(`TauCeti.SmoothForm.IsContactForm.volumeOrientation_isStableHamiltonian`).

The characteristic vector field `R` satisfies `α(R) = 1` and `ι_R ω = 0`, so `ι_R (α ∧ ωⁿ) = ωⁿ`
(`TauCeti.SmoothForm.wedge_wedgePow_apply_vecCons_characteristicVectorField`). Hence a tangent basis
`(R, v₁, …, v₂ₙ)` is positive exactly when `ωⁿ(v₁, …, v₂ₙ) > 0`
(`TauCeti.SmoothForm.IsStableHamiltonian.orientation_eq_iff_of_apply_zero_eq`).
In dimension three this reads `(α ∧ ω)(R, u, v) = ω(u, v)`
(`TauCeti.SmoothForm.wedge_apply_characteristicVectorField`): the orientation is `R` followed by the
orientation of the plane `ker α` by `ω`.

The characteristic vector field does not determine the orientation. The pairs `(α, ω)` and
`(α, c ω)` have the same one for every `c ≠ 0`, but their volume forms differ by the factor `cⁿ`. So
`(α, -ω)` defines the opposite orientation when `n` is odd, in particular in dimension three
(`TauCeti.SmoothForm.IsStableHamiltonian.volumeOrientation_neg_right_eq_neg_of_odd`).

## Main declarations

* `TauCeti.SmoothForm.IsStableHamiltonian.volumeOrientation`: the orientation on which `α ∧ ωⁿ` is
  positive.
* `TauCeti.SmoothForm.IsStableHamiltonian.orientation_eq_orientationAt_volumeOrientation_iff`: a
  tangent basis is positive exactly when `α ∧ ωⁿ` is positive on it.
* `TauCeti.SmoothForm.IsStableHamiltonian.orientation_eq_iff_of_apply_zero_eq`:
  a tangent basis starting with `R` is positive exactly when `ωⁿ` is positive on the other vectors.
* `TauCeti.SmoothForm.IsStableHamiltonian.volumeOrientation_smul_right_eq`,
  `TauCeti.SmoothForm.IsStableHamiltonian.volumeOrientation_smul_right_eq_neg`: rescaling `ω` by
  `c` keeps or reverses the orientation according to the sign of `cⁿ`.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §2.1
  (stable Hamiltonian structures).
* D. Cristofaro-Gardiner, V. Humilière, S. Seyfaddini, *Proof of the simplicity conjecture*, Ann.
  of Math. 199 (2024), arXiv:2001.01792, §3 (positive stable Hamiltonian structures on oriented
  three-manifolds).
-/

public section

noncomputable section

open Module
open scoped Manifold

namespace TauCeti

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2} {n : ℕ} {x : M}

/-! ### Inserting the characteristic vector field -/

/-- **Inserting `R` into `α ∧ ωⁿ` gives `ωⁿ`.** If `α_x` is contact for `ω_x`, then
`(α ∧ ωⁿ)(R, w) = ωⁿ(w)` for the characteristic vector `R` at `x` and every tuple `w` of tangent
vectors. -/
theorem wedge_wedgePow_apply_vecCons_characteristicVectorField
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) (w : Fin (2 * n) → TangentSpace I x) :
    (wedge α (ω.wedgePow n)).val x
        (Matrix.vecCons (α.characteristicVectorField ω x) w ∘ Fin.cast (Nat.add_comm 1 (2 * n))) =
      (ω.wedgePow n).val x w := by
  rw [wedge_val_apply, wedgePow_apply,
    ContinuousAlternatingMap.pairedWedge_wedgePow_apply_vecCons_of_forall _ _ _
      (apply_characteristicVectorField_left hc), apply_characteristicVectorField hc, one_mul]

/-- **Inserting `R` into `α ∧ ω`.** If `α_x` is contact for `ω_x`, then
`(α ∧ ω)(R, u, v) = ω(u, v)` for the characteristic vector `R` at `x` and all tangent vectors `u`
and `v`. -/
theorem wedge_apply_characteristicVectorField
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) (u v : TangentSpace I x) :
    (wedge α ω).val x ![α.characteristicVectorField ω x, u, v] = ω.val x ![u, v] := by
  rw [wedge_def, wedgeWith_apply_one_two]
  simp [apply_characteristicVectorField hc, apply_characteristicVectorField_left hc]

/-! ### The orientation -/

omit [FiniteDimensional ℝ E] in
/-- The volume form `α ∧ ωⁿ` of a stable Hamiltonian structure on a manifold of dimension `2 n + 1`
vanishes nowhere. -/
theorem IsStableHamiltonian.wedge_wedgePow_apply_ne_zero (h : α.IsStableHamiltonian ω)
    (hn : finrank ℝ E = 2 * n + 1) (x : M) : (wedge α (ω.wedgePow n)).val x ≠ 0 :=
  (isContact_iff_wedge_wedgePow_apply_ne_zero hn α ω x).1 (h.isContact x)

/-- The **orientation of a stable Hamiltonian structure** `(α, ω)` on a manifold of dimension
`2 n + 1`: the orientation on which the volume form `α ∧ ωⁿ` is positive. -/
def IsStableHamiltonian.volumeOrientation (h : α.IsStableHamiltonian ω)
    (hn : finrank ℝ E = 2 * n + 1) : Manifold.Orientation I M (Fin (1 + 2 * n)) :=
  Manifold.Orientation.ofTopForm (hn.trans (Nat.add_comm _ _)) (wedge α (ω.wedgePow n)).val
    ((wedge α (ω.wedgePow n)).isSmoothForm.of_le bot_le) (h.wedge_wedgePow_apply_ne_zero hn)

/-- The orientation of a stable Hamiltonian structure is the orientation defined by its volume form
`α ∧ ωⁿ`. -/
theorem IsStableHamiltonian.volumeOrientation_def (h : α.IsStableHamiltonian ω)
    (hn : finrank ℝ E = 2 * n + 1) :
    h.volumeOrientation hn = Manifold.Orientation.ofTopForm (hn.trans (Nat.add_comm _ _))
      (wedge α (ω.wedgePow n)).val ((wedge α (ω.wedgePow n)).isSmoothForm.of_le bot_le)
      (h.wedge_wedgePow_apply_ne_zero hn) :=
  (rfl)

/-- The tangent orientations of a stable Hamiltonian structure are those selected by its volume form
`α ∧ ωⁿ`. -/
@[simp]
theorem IsStableHamiltonian.orientationAt_volumeOrientation (h : α.IsStableHamiltonian ω)
    (hn : finrank ℝ E = 2 * n + 1) (x : M) :
    Manifold.Orientation.orientationAt (h.volumeOrientation hn) x =
      topFormOrientationAt (I := I) (hn.trans (Nat.add_comm _ _)) (wedge α (ω.wedgePow n)).val x :=
  Manifold.Orientation.orientationAt_ofTopForm _ _ _ _ x

/-- A tangent basis is positive for the orientation of a stable Hamiltonian structure `(α, ω)`
exactly when the volume form `α ∧ ωⁿ` is positive on it. -/
theorem IsStableHamiltonian.orientation_eq_orientationAt_volumeOrientation_iff
    (h : α.IsStableHamiltonian ω) (hn : finrank ℝ E = 2 * n + 1)
    (b : Basis (Fin (1 + 2 * n)) ℝ (TangentSpace I x)) :
    b.orientation = Manifold.Orientation.orientationAt (h.volumeOrientation hn) x ↔
      0 < (wedge α (ω.wedgePow n)).val x b :=
  Manifold.Orientation.orientation_eq_orientationAt_ofTopForm_iff _ _ _ b

/-- **The orientation is `R` followed by the orientation of `ker α` by `ωⁿ`.** A tangent basis whose
first vector is the characteristic vector `R` is positive for the orientation of `(α, ω)` exactly
when `ωⁿ` is positive on the remaining `2 n` vectors. -/
theorem IsStableHamiltonian.orientation_eq_iff_of_apply_zero_eq
    (h : α.IsStableHamiltonian ω) (hn : finrank ℝ E = 2 * n + 1)
    (b : Basis (Fin (1 + 2 * n)) ℝ (TangentSpace I x))
    (hb : b (Fin.castAdd (2 * n) 0) = α.characteristicVectorField ω x) :
    b.orientation = Manifold.Orientation.orientationAt (h.volumeOrientation hn) x ↔
      0 < (ω.wedgePow n).val x fun i ↦ b (Fin.natAdd 1 i) := by
  rw [h.orientation_eq_orientationAt_volumeOrientation_iff hn,
    ← wedge_wedgePow_apply_vecCons_characteristicVectorField (h.isContact x)]
  refine iff_of_eq (congrArg (fun v ↦ 0 < (wedge α (ω.wedgePow n)).val x v) (funext fun i ↦ ?_))
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · obtain rfl := Subsingleton.elim j 0
    exact hb
  · have hj : Fin.cast (Nat.add_comm 1 (2 * n)) (Fin.natAdd 1 j) = j.succ :=
      Fin.ext (Nat.add_comm _ _)
    rw [Function.comp_apply, hj, Matrix.cons_val_succ]

/-- The orientation of a contact form `α`, on which `α ∧ (dα)ⁿ` is positive, is the orientation of
the stable Hamiltonian structure `(α, dα)`. -/
@[simp]
theorem IsContactForm.volumeOrientation_isStableHamiltonian (hα : α.IsContactForm)
    (hn : finrank ℝ E = 2 * n + 1) :
    hα.isStableHamiltonian.volumeOrientation hn = hα.volumeOrientation hn := by
  rw [IsStableHamiltonian.volumeOrientation_def, IsContactForm.volumeOrientation_def]

/-! ### Rescaling the two-form -/

omit [FiniteDimensional ℝ E] in
/-- Rescaling `ω` by a constant `c` multiplies `α ∧ ωⁿ` by `cⁿ`. -/
theorem wedge_wedgePow_smul_apply (c : ℝ) (α : SmoothForm I M ℝ 1) (ω : SmoothForm I M ℝ 2)
    (x : M) :
    (wedge α ((c • ω).wedgePow n)).val x = c ^ n • (wedge α (ω.wedgePow n)).val x := by
  rw [wedge_val_apply, wedge_val_apply, wedgePow_apply, wedgePow_apply, Submodule.coe_smul,
    Pi.smul_apply, ContinuousAlternatingMap.wedgePow_smul,
    ContinuousAlternatingMap.pairedWedge_smul_right]

/-- Rescaling the two-form of a stable Hamiltonian structure by a constant `c` with `cⁿ > 0` keeps
its orientation. This applies when `c > 0`, and for even `n` whenever `c ≠ 0`. -/
theorem IsStableHamiltonian.volumeOrientation_smul_right_eq {c : ℝ} (h : α.IsStableHamiltonian ω)
    (h' : α.IsStableHamiltonian (c • ω)) (hn : finrank ℝ E = 2 * n + 1) (hpos : 0 < c ^ n) :
    h'.volumeOrientation hn = h.volumeOrientation hn :=
  Manifold.Orientation.ofTopForm_eq_of_eq_smul _ _ _ _ _ (fun _ ↦ hpos)
    (wedge_wedgePow_smul_apply c α ω)

/-- Rescaling the two-form of a stable Hamiltonian structure by a constant `c` with `cⁿ < 0`
reverses its orientation. This applies for odd `n` when `c < 0`. -/
theorem IsStableHamiltonian.volumeOrientation_smul_right_eq_neg {c : ℝ}
    (h : α.IsStableHamiltonian ω) (h' : α.IsStableHamiltonian (c • ω))
    (hn : finrank ℝ E = 2 * n + 1) (hneg : c ^ n < 0) :
    h'.volumeOrientation hn = -h.volumeOrientation hn :=
  Manifold.Orientation.ofTopForm_eq_neg_of_eq_smul _ _ _ _ _ (fun _ ↦ hneg)
    (wedge_wedgePow_smul_apply c α ω)

/-- **The sign of `ω` is seen by the orientation, not by `R`.** On a manifold of dimension
`2 n + 1` with `n` odd, `(α, -ω)` and `(α, ω)` have the same characteristic vector field
(`TauCeti.SmoothForm.characteristicVectorField_neg_right`) but opposite orientations. -/
theorem IsStableHamiltonian.volumeOrientation_neg_right_eq_neg_of_odd
    (h : α.IsStableHamiltonian ω) (hn : finrank ℝ E = 2 * n + 1) (hodd : Odd n) :
    (isStableHamiltonian_neg_right_iff.2 h).volumeOrientation hn = -h.volumeOrientation hn :=
  Manifold.Orientation.ofTopForm_eq_neg_of_eq_smul _ _ _ _ _
    (fun _ ↦ hodd.neg_one_pow.trans_lt neg_one_lt_zero) fun x ↦ by
      rw [← wedge_wedgePow_smul_apply, neg_one_smul]

end SmoothForm

end TauCeti
