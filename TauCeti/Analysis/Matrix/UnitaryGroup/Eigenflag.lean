/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Unitary matrices from eigenvalues and an eigenflag

The unitary matrix `V diag(z) V⁻¹` has the eigenvalues `z` and the columns of `V` as eigenvectors.
It does not change when the columns of `V` are multiplied by complex numbers of modulus one, so it
depends only on `z` and on the class of `V` in the flag manifold `U(n) ⧸ T`, for the diagonal
torus `T = TauCeti.unitaryTorus n`. This class is the **eigenflag**: the orthogonal eigenlines, in
the order of the eigenvalues. `TauCeti.unitaryOfEigenflag z q` is the unitary matrix with the
eigenvalues `z` and the eigenflag `q`. It is jointly continuous in `z` and `q`
(`TauCeti.continuous_unitaryOfEigenflag`) and equivariant for `U(n)`
(`TauCeti.unitaryOfEigenflag_smul`).
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The unitary matrix `V diag(z) V⁻¹` with the eigenvalues `z` and the eigenflag `V T`, as a
function of the class of `V` modulo the diagonal torus `T`. -/
def unitaryOfEigenflag (z : n → Circle) (q : unitaryGroup n ℂ ⧸ unitaryTorus n) :
    unitaryGroup n ℂ :=
  Quotient.liftOn' q (fun V ↦ V * unitaryTorusHom n z * V⁻¹) fun V W h ↦ by
    rw [QuotientGroup.leftRel_apply] at h
    obtain ⟨w, hw⟩ := mem_unitaryTorus_iff_exists_unitaryTorusHom.1 h
    have hcomm : unitaryTorusHom n w * unitaryTorusHom n z =
        unitaryTorusHom n z * unitaryTorusHom n w := by rw [← map_mul, mul_comm, map_mul]
    rw [← mul_inv_cancel_left V W, ← hw, _root_.mul_inv_rev, mul_assoc V (unitaryTorusHom n w),
      hcomm]
    group

/-- The unitary matrix with the eigenvalues `z` and the eigenflag of `V` is `V diag(z) V⁻¹`. -/
@[simp]
theorem unitaryOfEigenflag_mk (z : n → Circle) (V : unitaryGroup n ℂ) :
    unitaryOfEigenflag z (V : unitaryGroup n ℂ ⧸ unitaryTorus n) = V * unitaryTorusHom n z * V⁻¹ :=
  (rfl)

/-- Moving the eigenflag by a unitary matrix `W` conjugates the unitary matrix by `W`. -/
theorem unitaryOfEigenflag_smul (z : n → Circle) (W : unitaryGroup n ℂ)
    (q : unitaryGroup n ℂ ⧸ unitaryTorus n) :
    unitaryOfEigenflag z (W • q) = W * unitaryOfEigenflag z q * W⁻¹ := by
  induction q using QuotientGroup.induction_on with
  | H V =>
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, unitaryOfEigenflag_mk, unitaryOfEigenflag_mk]
    group

/-- The unitary matrix `V diag(z) V⁻¹` is jointly continuous in its eigenvalues `z` and its
eigenflag `V T`. -/
theorem continuous_unitaryOfEigenflag :
    Continuous fun p : (n → Circle) × (unitaryGroup n ℂ ⧸ unitaryTorus n) ↦
      unitaryOfEigenflag p.1 p.2 := by
  rw [(IsOpenQuotientMap.id.prodMap
    QuotientGroup.isOpenQuotientMap_mk).isQuotientMap.continuous_iff]
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, unitaryOfEigenflag_mk]
  fun_prop

end TauCeti
