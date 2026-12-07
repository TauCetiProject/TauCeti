/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Coadjoint.Height.TangentModel
public import TauCeti.Geometry.Symplectic.Coadjoint
public import TauCeti.Geometry.Symplectic.Orientation
public import TauCeti.Geometry.Symplectic.Transport

/-!
# The Kirillov–Kostant–Souriau orientation at a torus point

Let `L` be a finite-dimensional real Lie algebra with a separating invariant bilinear form `B`
and a root-plane decomposition `L = t + ∑ E_i` (`TauCeti.IsRootPlaneDecomposition B t α E J`): on
the plane `E_i` every `H ∈ t` acts by `α_i(H) J_i`, for a `B`-skew rotation `J_i` with
`J_i² = -1`, and `B` is positive definite on each plane. For `p ∈ t` let `ν = B p`. This file
computes the symplectic orientation of the Kirillov–Kostant–Souriau form
`ω_ν([A], [C]) = ν ⁅A, C⁆` on the algebraic tangent model `L ⧸ L_ν` of the coadjoint orbit through
`ν` (`Module.Dual.kksSymplecticForm`), rather than assuming that it is a complex orientation.

* **The tangent model is the sum of the planes moved by `p`.** The map `u ↦ [∑ u_i]` from the
  product of the planes `E_i` with `α_i(p) ≠ 0` to `L ⧸ L_ν` is a linear isomorphism
  (`TauCeti.IsRootPlaneDecomposition.tangentModelEquiv`), in which the KKS form is
  `ω_ν(u, v) = ∑ α_i(p) B(J_i u_i, v_i)`
  (`TauCeti.IsRootPlaneDecomposition.kksForm_tangentModelEquiv`).
* **The chamber complex structure.** Rotating the plane `E_i` by `sign(α_i(p)) J_i` defines an
  almost complex structure `J_p` on `L ⧸ L_ν`
  (`TauCeti.IsRootPlaneDecomposition.chamberComplexStructure`,
  `TauCeti.IsRootPlaneDecomposition.chamberComplexStructure_mk`). On each plane it reads `p` only
  through the sign of `α_i(p)`, that is, through the Weyl chamber of `p`.
* **The KKS form is compatible with it.** For `u` in the product of the planes,
  `ω_ν(u, J_p u) = ∑ |α_i(p)| B(u_i, u_i)`, which is positive for `u ≠ 0`
  (`TauCeti.IsRootPlaneDecomposition.tames_chamberComplexStructure`), and `ω_ν` is
  `J_p`-invariant (`TauCeti.IsRootPlaneDecomposition.compatible_chamberComplexStructure`). Hence
  the KKS orientation of the tangent model is the complex orientation of `J_p`
  (`TauCeti.IsRootPlaneDecomposition.orientation_kksSymplecticForm`).

So the KKS orientation is a complex orientation, but for the structure that turns each plane in
the direction of the sign of its root at `p`. The fixed rotations `J_i` of the decomposition give
it exactly on the planes with `α_i(p) > 0`, and in particular everywhere when `p` lies in the
positive chamber of the decomposition, `α_i(p) > 0` for every plane that `p` moves
(`TauCeti.IsRootPlaneDecomposition.chamberComplexStructure_mk_of_pos`); on a plane with
`α_i(p) < 0` the KKS form tames `-J_i` instead
(`TauCeti.IsRootPlaneDecomposition.chamberComplexStructure_mk_of_neg`). This is the general form,
for every root-plane decomposition, of the computation for `U(n)` in
`TauCeti.Geometry.Symplectic.Coadjoint.Unitary`, where at `⟨diag(s), ·⟩` the KKS form is compatible
with the structure turning the root plane of each pair `(j, k)` with `s_k < s_j` by `z ↦ i z`
(`TauCeti.compatible_unitaryRootComplexStructure`). For the projective space `ℂPⁿ`, an orbit of
`U(n + 1)` on a wall of the Weyl chamber, the comparison with the complex orientation of the
manifold is made in `TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace.Orientation`.

## Main definitions

* `TauCeti.IsRootPlaneDecomposition.tangentModelEquiv`: the identification of the product of the
  planes `E_i` with `α_i(p) ≠ 0` with the tangent model `L ⧸ L_ν`.
* `TauCeti.IsRootPlaneDecomposition.chamberComplexStructure`: the almost complex structure
  `J_p = ⊕ sign(α_i(p)) J_i` on the tangent model.

## Main results

* `TauCeti.IsRootPlaneDecomposition.kksForm_tangentModelEquiv`: the KKS form in the planes.
* `TauCeti.IsRootPlaneDecomposition.tames_chamberComplexStructure`,
  `TauCeti.IsRootPlaneDecomposition.compatible_chamberComplexStructure`: the KKS form tames `J_p`
  and is compatible with it.
* `TauCeti.IsRootPlaneDecomposition.orientation_kksSymplecticForm`: the KKS orientation is the
  complex orientation of `J_p`.

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2 (the symplectic form of a coadjoint orbit).
* M. Audin, *Torus Actions on Symplectic Manifolds*, 2nd ed., Progress in Mathematics 93,
  Birkhäuser, 2004, Chapter II (coadjoint orbits of compact groups and their complex structures).
-/

public section

open Module

namespace TauCeti

namespace IsRootPlaneDecomposition

variable {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] [Fintype ι]
  {B : LinearMap.BilinForm ℝ L} {t : Submodule ℝ L} {α : ι → Dual ℝ t} {E : ι → Submodule ℝ L}
  {J : (i : ι) → Module.End ℝ (E i)}

/-! ### The tangent model as a sum of root planes -/

/-- The map `u ↦ [∑ u_i]` from the product of the planes `E_i` with `α_i(p) ≠ 0` to the tangent
model `L ⧸ L_ν`, `ν = B p`. -/
private noncomputable def toTangentModel (B : LinearMap.BilinForm ℝ L) (α : ι → Dual ℝ t)
    (E : ι → Submodule ℝ L) (p : t) :
    ((i : {i // α i p ≠ 0}) → E i) →ₗ[ℝ] L ⧸ (lieAnnihilator ℝ L (B p)).toSubmodule :=
  (lieAnnihilator ℝ L (B p)).toSubmodule.mkQ ∘ₗ
    ∑ i : {i // α i p ≠ 0}, (E i).subtype ∘ₗ LinearMap.proj (φ := fun i : {i // α i p ≠ 0} ↦ E i) i

private theorem toTangentModel_apply (p : t) (u : (i : {i // α i p ≠ 0}) → E i) :
    toTangentModel B α E p u = Submodule.Quotient.mk (∑ i, (u i : L)) := by
  simp [toTangentModel, ← Submodule.mkQ_apply, map_sum]

/-- The KKS form in the planes: `ω_ν([∑ u_i], [∑ v_i]) = ∑ α_i(p) B(J_i u_i, v_i)`. Distinct planes
are orthogonal, and on one plane the Kirillov form is `α_i(p) B(J_i ·, ·)`
(`TauCeti.IsRootPlane.apply_lie`). -/
private theorem kksForm_toTangentModel (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (p : t) (u v : (i : {i // α i p ≠ 0}) → E i) :
    Dual.kksForm (B p) (toTangentModel B α E p u) (toTangentModel B α E p v) =
      ∑ i : {i // α i p ≠ 0}, α i p * B (J i (u i)) (v i) := by
  classical
  rw [toTangentModel_apply, toTangentModel_apply, Dual.kksForm_mk, sum_lie, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hD.isRootPlane i).apply_lie hB, map_sum,
    Finset.sum_eq_single i (fun j _ hji ↦ hD.apply_eq_zero (Subtype.coe_ne_coe.mpr hji.symm)
      (J i (u i)).property (v j).property) (by simp)]

/-- The rotation `u ↦ (sign(α_i(p)) J_i u_i)_i` of the product of the planes with `α_i(p) ≠ 0`. -/
private noncomputable def chamberRotation (hD : IsRootPlaneDecomposition B t α E J) (p : t) :
    AlmostComplexStructure ((i : {i // α i p ≠ 0}) → E i) where
  toLinearMap := LinearMap.pi fun i ↦ (SignType.sign (α i p) : ℝ) • (J i ∘ₗ LinearMap.proj i)
  square_neg := by
    ext u i : 2
    have hs : (SignType.sign (α i p) : ℝ) * SignType.sign (α i p) = 1 := by
      rcases i.property.lt_or_gt with h | h <;> simp [h]
    simp [← mul_smul, hs, (hD.isRootPlane i).apply_apply]

omit [Fintype ι] in
private theorem chamberRotation_apply (hD : IsRootPlaneDecomposition B t α E J) (p : t)
    (u : (i : {i // α i p ≠ 0}) → E i) (i : {i // α i p ≠ 0}) :
    hD.chamberRotation p u i = (SignType.sign (α i p) : ℝ) • J i (u i) :=
  (rfl)

/-- The taming quantity in the planes: `ω_ν(u, J_p u) = ∑ |α_i(p)| B(u_i, u_i)`. -/
private theorem kksForm_toTangentModel_chamberRotation (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (p : t) (u : (i : {i // α i p ≠ 0}) → E i) :
    Dual.kksForm (B p) (toTangentModel B α E p u)
        (toTangentModel B α E p (hD.chamberRotation p u)) =
      ∑ i : {i // α i p ≠ 0}, |α i p| * B (u i) (u i) := by
  rw [hD.kksForm_toTangentModel hB]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [chamberRotation_apply, Submodule.coe_smul, map_smul, smul_eq_mul,
    (hD.isRootPlane i).apply_map_map, ← mul_assoc, self_mul_sign]

/-- The taming quantity `∑ |α_i(p)| B(u_i, u_i)` is positive for `u ≠ 0`. -/
private theorem sum_abs_mul_apply_pos (hD : IsRootPlaneDecomposition B t α E J) (p : t)
    {u : (i : {i // α i p ≠ 0}) → E i} (hu : u ≠ 0) :
    0 < ∑ i : {i // α i p ≠ 0}, |α i p| * B (u i) (u i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (abs_nonneg _) (hD.apply_self_nonneg (u j).property))
    ⟨i, Finset.mem_univ _, mul_pos (abs_pos.mpr i.property) (hD.pos _ (u i).property ?_)⟩
  exact fun h ↦ hi (Subtype.ext h)

private theorem injective_toTangentModel (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (p : t) : Function.Injective (toTangentModel B α E p) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu ↦ by_contra fun hu0 ↦ ?_
  have h := hD.kksForm_toTangentModel_chamberRotation hB p u
  rw [hu, map_zero, LinearMap.zero_apply] at h
  exact (hD.sum_abs_mul_apply_pos p hu0).ne h

variable [FiniteDimensional ℝ L]

omit [Fintype ι] in
private theorem finrank_pi_eq_finrank_quotient [Finite ι] (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) :
    finrank ℝ ((i : {i // α i p ≠ 0}) → E i) =
      finrank ℝ (L ⧸ (lieAnnihilator ℝ L (B p)).toSubmodule) := by
  classical
  have := Fintype.ofFinite ι
  rw [Module.finrank_pi_fintype, hD.finrank_quotient_lieAnnihilator hB hsep p]
  exact (Finset.sum_subtype _ (fun i ↦ by simp) (fun i ↦ finrank ℝ (E i))).symm

/-- **The tangent model of the orbit through a torus point.** For a separating invariant form and
`p ∈ t`, the map `u ↦ [∑ u_i]` is a linear isomorphism from the product of the planes `E_i` with
`α_i(p) ≠ 0` onto the algebraic tangent model `L ⧸ L_ν` of the coadjoint orbit through `ν = B p`
(`TauCeti.IsRootPlaneDecomposition.tangentModelEquiv_apply`). -/
noncomputable def tangentModelEquiv (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) :
    ((i : {i // α i p ≠ 0}) → E i) ≃ₗ[ℝ] L ⧸ (lieAnnihilator ℝ L (B p)).toSubmodule :=
  (toTangentModel B α E p).linearEquivOfInjective (hD.injective_toTangentModel hB p)
    (hD.finrank_pi_eq_finrank_quotient hB hsep p)

@[simp]
theorem tangentModelEquiv_apply (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t)
    (u : (i : {i // α i p ≠ 0}) → E i) :
    hD.tangentModelEquiv hB hsep p u = Submodule.Quotient.mk (∑ i, (u i : L)) :=
  toTangentModel_apply p u

private theorem coe_tangentModelEquiv (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) :
    ⇑(hD.tangentModelEquiv hB hsep p) = toTangentModel B α E p :=
  funext fun u ↦ (hD.tangentModelEquiv_apply hB hsep p u).trans (toTangentModel_apply p u).symm

/-- A vector `v` of a plane `E_i` with `α_i(p) ≠ 0` is the image of the family that is `v` at `i`
and zero elsewhere. -/
theorem tangentModelEquiv_single [DecidableEq ι] (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) (i : {i // α i p ≠ 0})
    (v : E i) :
    hD.tangentModelEquiv hB hsep p (Pi.single i v) = Submodule.Quotient.mk (v : L) := by
  rw [tangentModelEquiv_apply, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp),
    Pi.single_eq_same]

/-- **The KKS form in the root planes.** For a separating invariant form and `p ∈ t`, the KKS form
of `ν = B p`, read through the identification of the tangent model with the planes moved by `p`,
is `ω_ν(u, v) = ∑ α_i(p) B(J_i u_i, v_i)`. -/
theorem kksForm_tangentModelEquiv (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t)
    (u v : (i : {i // α i p ≠ 0}) → E i) :
    Dual.kksForm (B p) (hD.tangentModelEquiv hB hsep p u) (hD.tangentModelEquiv hB hsep p v) =
      ∑ i : {i // α i p ≠ 0}, α i p * B (J i (u i)) (v i) :=
  hD.kksForm_toTangentModel hB p u v

/-! ### The chamber complex structure -/

/-- **The chamber complex structure** `J_p` on the algebraic tangent model `L ⧸ L_ν` of the
coadjoint orbit through `ν = B p`, for `p ∈ t` and a separating invariant form: it rotates the class
of a vector `v` of a plane `E_i` with `α_i(p) ≠ 0` by `sign(α_i(p)) J_i`
(`TauCeti.IsRootPlaneDecomposition.chamberComplexStructure_mk`). The KKS form tames it
(`TauCeti.IsRootPlaneDecomposition.tames_chamberComplexStructure`). -/
noncomputable def chamberComplexStructure (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) :
    AlmostComplexStructure (L ⧸ (lieAnnihilator ℝ L (B p)).toSubmodule) :=
  (hD.chamberRotation p).transport (hD.tangentModelEquiv hB hsep p)

/-- The chamber complex structure read in the planes: it rotates `u` to
`(sign(α_i(p)) J_i u_i)_i`. -/
theorem chamberComplexStructure_tangentModelEquiv (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t)
    (u : (i : {i // α i p ≠ 0}) → E i) :
    hD.chamberComplexStructure hB hsep p (hD.tangentModelEquiv hB hsep p u) =
      hD.tangentModelEquiv hB hsep p fun i ↦ (SignType.sign (α i p) : ℝ) • J i (u i) := by
  rw [chamberComplexStructure, AlmostComplexStructure.transport_apply,
    LinearEquiv.symm_apply_apply]
  exact congrArg _ (funext (chamberRotation_apply hD p u))

/-- **The chamber complex structure on a root plane.** For a vector `v` of a plane `E_i` with
`α_i(p) ≠ 0`, `J_p [v] = [sign(α_i(p)) J_i v]`. -/
theorem chamberComplexStructure_mk (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) {i : ι} (hi : α i p ≠ 0)
    (v : E i) :
    hD.chamberComplexStructure hB hsep p (Submodule.Quotient.mk (v : L)) =
      Submodule.Quotient.mk ((SignType.sign (α i p) : ℝ) • (J i v : L)) := by
  classical
  rw [← hD.tangentModelEquiv_single hB hsep p ⟨i, hi⟩ v,
    chamberComplexStructure_tangentModelEquiv, tangentModelEquiv_apply,
    Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hji ↦ by simp [hji]) (by simp)]
  simp

/-- On a plane `E_i` with `α_i(p) > 0`, the chamber complex structure is the rotation `J_i`:
`J_p [v] = [J_i v]`. -/
theorem chamberComplexStructure_mk_of_pos (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) {i : ι} (hi : 0 < α i p)
    (v : E i) :
    hD.chamberComplexStructure hB hsep p (Submodule.Quotient.mk (v : L)) =
      Submodule.Quotient.mk (J i v : L) := by
  rw [hD.chamberComplexStructure_mk hB hsep p hi.ne' v, sign_pos hi, SignType.coe_one, one_smul]

/-- On a plane `E_i` with `α_i(p) < 0`, the chamber complex structure is the reversed rotation
`-J_i`: `J_p [v] = [-J_i v]`. -/
theorem chamberComplexStructure_mk_of_neg (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) {i : ι} (hi : α i p < 0)
    (v : E i) :
    hD.chamberComplexStructure hB hsep p (Submodule.Quotient.mk (v : L)) =
      Submodule.Quotient.mk (-(J i v : L)) := by
  rw [hD.chamberComplexStructure_mk hB hsep p hi.ne v, sign_neg hi, SignType.coe_neg_one,
    neg_one_smul]

/-- **The KKS form tames the chamber complex structure.** For `p ∈ t` and a separating invariant
form, `ω_ν(x, J_p x) > 0` for every nonzero `x` of the tangent model `L ⧸ L_ν`, `ν = B p`: in the
planes, `ω_ν(u, J_p u) = ∑ |α_i(p)| B(u_i, u_i)`. -/
theorem tames_chamberComplexStructure (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) :
    (Dual.kksSymplecticForm (B p)).Tames (hD.chamberComplexStructure hB hsep p) := by
  intro x hx
  obtain ⟨u, rfl⟩ := (hD.tangentModelEquiv hB hsep p).surjective x
  have hu : u ≠ 0 := by rintro rfl; exact hx (map_zero _)
  have hJu : (fun i : {i // α i p ≠ 0} ↦ (SignType.sign (α i p) : ℝ) • J i (u i)) =
      hD.chamberRotation p u :=
    funext fun i ↦ (chamberRotation_apply hD p u i).symm
  rw [chamberComplexStructure_tangentModelEquiv, hJu]
  simp only [Dual.kksSymplecticForm_toBilinForm, coe_tangentModelEquiv]
  rw [hD.kksForm_toTangentModel_chamberRotation hB]
  exact hD.sum_abs_mul_apply_pos p hu

/-- **The KKS form is compatible with the chamber complex structure.** For `p ∈ t` and a separating
invariant form, the KKS form of `ν = B p` is invariant under `J_p`, `ω_ν(J_p x, J_p y) = ω_ν(x, y)`,
and tames it (`TauCeti.IsRootPlaneDecomposition.tames_chamberComplexStructure`). -/
theorem compatible_chamberComplexStructure (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) :
    (Dual.kksSymplecticForm (B p)).Compatible (hD.chamberComplexStructure hB hsep p) := by
  rw [SymplecticForm.compatible_iff, SymplecticForm.invariant_iff]
  refine ⟨fun x y ↦ ?_, hD.tames_chamberComplexStructure hB hsep p⟩
  obtain ⟨u, rfl⟩ := (hD.tangentModelEquiv hB hsep p).surjective x
  obtain ⟨v, rfl⟩ := (hD.tangentModelEquiv hB hsep p).surjective y
  simp only [chamberComplexStructure_tangentModelEquiv, Dual.kksSymplecticForm_toBilinForm,
    kksForm_tangentModelEquiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : (SignType.sign (α i p) : ℝ) * SignType.sign (α i p) = 1 := by
    rcases i.property.lt_or_gt with h | h <;> simp [h]
  -- The rotation `J_i` preserves `B` up to the skew identity `B(J J u, J v) = B(J u, v)`.
  have hJ : B (J i (J i (u i))) (J i (v i)) = B (J i (u i)) (v i) := by
    rw [(hD.isRootPlane i).apply_left, (hD.isRootPlane i).apply_apply, Submodule.coe_neg, map_neg,
      neg_neg]
  simp only [map_smul, Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul, hJ]
  linear_combination α i p * B (J i (u i)) (v i) * hs

/-- **The KKS orientation at a torus point.** For `p ∈ t` and a separating invariant form, the
symplectic orientation of the KKS form on the tangent model `L ⧸ L_ν`, `ν = B p`, is the complex
orientation of the chamber complex structure `J_p = ⊕ sign(α_i(p)) J_i`. -/
theorem orientation_kksSymplecticForm (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hsep : B.SeparatingLeft) (p : t) {k : ℕ}
    (hk : finrank ℝ (L ⧸ (lieAnnihilator ℝ L (B p)).toSubmodule) = k) :
    (Dual.kksSymplecticForm (B p)).orientation hk =
      (hD.chamberComplexStructure hB hsep p).orientation hk :=
  (AlmostComplexStructure.orientation_eq_of_tames
    (hD.tames_chamberComplexStructure hB hsep p) hk).symm

end IsRootPlaneDecomposition

end TauCeti
