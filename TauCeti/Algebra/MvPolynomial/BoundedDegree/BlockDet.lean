/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.BoundedDegree.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Determinants of projected maps

Restrict a linear map to a subspace and project the result back to the
subspace. Right composition by a map preserving the subspace multiplies
the determinant by the determinant of the restriction.
-/

@[expose] public section

open Module

namespace MvPolynomial

variable {E G I 𝕜 : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {D : Submodule 𝕜 E} (π : E →ₗ[𝕜] D) (hπ : π.comp D.subtype = LinearMap.id)

/-- Determinant of a map from the subspace back to itself. -/
noncomputable def blockDet (A : Module.End 𝕜 E) : 𝕜 :=
  LinearMap.det (π.comp (A.comp D.subtype))

include hπ in
theorem blockDet_restrict {A : Module.End 𝕜 E} (ha : ∀ v ∈ D, A v ∈ D) :
    blockDet π A = LinearMap.det (A.restrict ha) := by
  have he : π.comp (A.comp D.subtype) = A.restrict ha := by
    rw [show A.comp D.subtype = D.subtype.comp (A.restrict ha) from rfl, ← LinearMap.comp_assoc,
      hπ, LinearMap.id_comp]
  rw [blockDet, he]

include hπ in
theorem blockDet_one : blockDet π 1 = 1 := by
  rw [blockDet, show (1 : Module.End 𝕜 E).comp D.subtype = D.subtype from rfl, hπ,
    LinearMap.det_id]

theorem blockDet_comp (A : Module.End 𝕜 E) {B : Module.End 𝕜 E} (hb : ∀ v ∈ D, B v ∈ D) :
    blockDet π (A.comp B) = LinearMap.det (B.restrict hb) * blockDet π A := by
  rw [mul_comm, blockDet, blockDet, ← LinearMap.det_comp]
  rfl

theorem blockDet_comp_left {A : Module.End 𝕜 E} (ha : ∀ v ∈ D, A v ∈ D)
    (h : ∀ v, π (A v) = A.restrict ha (π v)) (B : Module.End 𝕜 E) :
    blockDet π (A.comp B) = LinearMap.det (A.restrict ha) * blockDet π B := by
  rw [blockDet, blockDet, ← LinearMap.det_comp]
  congr 1
  exact LinearMap.ext fun v ↦ h _

theorem BoundedPolynomial.blockDet
    {c : G → I → 𝕜} {d : ℕ} {A : G → Module.End 𝕜 E}
    (h : ∀ (v : E) (l : E →ₗ[𝕜] 𝕜), BoundedPolynomial c d (fun g ↦ l (A g v))) :
    BoundedPolynomial c (finrank 𝕜 D * d) (fun g ↦ MvPolynomial.blockDet π (A g)) := by
  by_cases hf : Module.Finite 𝕜 D
  swap
  · simp only [MvPolynomial.blockDet, LinearMap.det_eq_one_of_not_module_finite hf]
    exact (BoundedPolynomial.const 1).mono (Nat.zero_le _)
  let b := finBasis 𝕜 D
  simp only [MvPolynomial.blockDet, ← LinearMap.det_toMatrix b]
  have hh := BoundedPolynomial.det (c := c) (d := d)
    (A := fun g ↦ LinearMap.toMatrix b b (π.comp ((A g).comp D.subtype))) (by
      intro i j
      simp only [LinearMap.toMatrix_apply]
      exact h (b j).val ((b.coord i).comp π))
  rwa [Fintype.card_fin] at hh

end MvPolynomial
