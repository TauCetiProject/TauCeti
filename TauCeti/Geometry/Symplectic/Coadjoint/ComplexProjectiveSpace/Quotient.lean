/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace
public import TauCeti.Geometry.Symplectic.Coadjoint.Orbit
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.Orbit

import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ShiftingForm

/-!
# Complex projective space as the homogeneous coadjoint orbit of `U(n + 1)`

Let `U(n + 1)` be the unitary group with its native Lie group structure, and identify its Lie
algebra with the skew-Hermitian matrices `𝔲(n + 1)` by the differential `e` of the inclusion into
the matrices (`TauCeti.unitaryLieAlgebraEquiv`). Fix the covector `ν = ⟨diag(1, 0, …, 0), e ·⟩`
for the trace pairing `⟨H, X⟩ = -i tr(H X)`. Its coadjoint orbit carries two symplectic
structures:

* the intrinsic one, the homogeneous manifold `U(n + 1) ⧸ U(n + 1)_ν` with the
  Kirillov–Kostant–Souriau form `ω_ν` (`Module.Dual.coadjointOrbitForm`, in
  `TauCeti.Geometry.Symplectic.Coadjoint.Orbit`);
* complex projective space `CPⁿ` with `σ = -2π ω_FS`, for the Fubini–Study form `ω_FS` of area one
  on a line. The moment map `L ↦ ⟨Π_L, ·⟩` maps it bijectively onto the coadjoint orbit of
  `⟨diag(1, 0, …, 0), ·⟩` in `𝔲(n + 1)*` (`TauCeti.ComplexProjectiveSpace.range_unitaryMomentMap`),
  and read through `e` it is the moment map of the action `A • [y] = [A y]` of the Lie group
  `U(n + 1)` (`TauCeti.ComplexProjectiveSpace.unitaryGroupMomentMap`).

This file identifies them. The map `[A] ↦ A • [e₀]` is a diffeomorphism
`U(n + 1) ⧸ U(n + 1)_ν ≃ CPⁿ` (`TauCeti.ComplexProjectiveSpace.coadjointOrbitDiffeomorph`): the
stabilizer of `ν` is the stabilizer of the line `[e₀]`, since the moment map is injective and
equivariant, and `U(n + 1)` acts transitively on `CPⁿ`. It pulls `σ` back to `ω_ν`
(`TauCeti.ComplexProjectiveSpace.mpullback_coadjointOrbitDiffeomorph`), so it is a
symplectomorphism `(U(n + 1) ⧸ U(n + 1)_ν, ω_ν) ≃ (CPⁿ, -2π ω_FS)`; it is equivariant, and it
carries the orbit map `[A] ↦ Ad*_A ν` to the moment map. In particular the orbit through
`diag(1, 0, 0)` of `U(3)` is `CP²`, of dimension `4`.

The proof works on `U(n + 1)`. The moment map is a group-level moment map of the action of the Lie
group `U(n + 1)` on `(CPⁿ, σ)`
(`TauCeti.ComplexProjectiveSpace.isEquivariantMomentMap_unitaryGroupMomentMap`), so the orbit map
`A ↦ A • [e₀]` pulls `σ` back to the left-invariant Kirillov form of `ν`
(`TauCeti.SmoothTwoForm.IsMomentMap.mpullback_smul_const_eq_leftInvariantKirillovForm`), which is
the pullback of `ω_ν` along `U(n + 1) → U(n + 1) ⧸ U(n + 1)_ν`. Pullback along this surjective
submersion is injective, so the map on the quotient pulls `σ` back to `ω_ν`. Since `ω_ν` is
nondegenerate, the differential of that map is injective; both manifolds have dimension `2n`
(`TauCeti.finrank_quotientModelSpace_stabilizer_unitaryTorusDualInclusion_single_comp`), so it is
a local diffeomorphism, and a bijective one is a diffeomorphism.

As in `TauCeti.Geometry.Lie.Subgroup.Unitary.UnitaryGroup`, the matrices carry the `ℓ²` operator
norm, through `open scoped Matrix.Norms.L2Operator` and the local instance
`Matrix.l2OpNormedAlgebraReal`.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.coadjointOrbitDiffeomorph`: the diffeomorphism `[A] ↦ A • [e₀]`
  from the coadjoint orbit of `⟨diag(1, 0, …, 0), e ·⟩` onto `CPⁿ`.

## Main results

* `TauCeti.ComplexProjectiveSpace.coadjointOrbitDiffeomorph_mk`,
  `TauCeti.ComplexProjectiveSpace.coadjointOrbitDiffeomorph_symm_smul`,
  `TauCeti.ComplexProjectiveSpace.coadjointOrbitDiffeomorph_smul`: its values `[A] ↦ A • [e₀]`,
  its inverse and its equivariance.
* `TauCeti.ComplexProjectiveSpace.unitaryGroupMomentMap_coadjointOrbitDiffeomorph`: it intertwines
  the orbit map `[A] ↦ Ad*_A ν` with the moment map.
* `TauCeti.ComplexProjectiveSpace.mpullback_coadjointOrbitDiffeomorph`: it pulls `-2π ω_FS` back to
  the Kirillov–Kostant–Souriau form.

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2 (coadjoint orbits and the Kirillov–Kostant–Souriau form).
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67
  (1982), 491–513 (the projector as the moment map on coadjoint orbits of `U(n)`).
-/

public section

noncomputable section

open Function Module TauCeti.Lie
open scoped Manifold ContDiff Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- The model of the Lie group `U(n + 1)`. -/
local notation "Iᵤ" n:max => Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)

/-- The coadjoint stabilizer in `U(n + 1)` of `⟨diag(1, 0, …, 0), e ·⟩`, the value of the moment
map at the base point `[e₀]`. -/
local notation "Stab" n:max => Representation.stabilizer
  (coadjointRepresentation ℝ (Iᵤ n) (Matrix.unitaryGroup (Fin (n + 1)) ℂ))
  (unitaryGroupMomentMap n (basePoint n))

/-! ### The orbit map of the base point -/

/-- The coadjoint stabilizer of `μ([e₀])` is the stabilizer of the base point `[e₀]`, since the
moment map is injective and equivariant. -/
private theorem mem_stabilizer_iff {A : Matrix.unitaryGroup (Fin (n + 1)) ℂ} :
    A ∈ Stab n ↔ A • basePoint n = basePoint n := by
  rw [Representation.mem_stabilizer, ← isEquivariantMomentMap_unitaryGroupMomentMap.apply_smul]
  exact unitaryGroupMomentMap_injective.eq_iff

/-- The map `[A] ↦ A • [e₀]` on the coadjoint orbit, well defined because the stabilizer of
`μ([e₀])` fixes `[e₀]`. -/
private def orbitMap : Matrix.unitaryGroup (Fin (n + 1)) ℂ ⧸ Stab n → ComplexProjectiveSpace n :=
  Quotient.lift (s := QuotientGroup.leftRel _) (fun A ↦ A • basePoint n) fun A B hAB ↦ by
    rw [← mul_inv_cancel_left A B, mul_smul,
      mem_stabilizer_iff.1 (QuotientGroup.leftRel_apply.1 hAB)]

private theorem orbitMap_mk (A : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    orbitMap (A : Matrix.unitaryGroup (Fin (n + 1)) ℂ ⧸ Stab n) = A • basePoint n :=
  (rfl)

private theorem orbitMap_comp_mk :
    orbitMap ∘ QuotientGroup.mk = fun A : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦ A • basePoint n :=
  (rfl)

private theorem contMDiff_orbitMap :
    ContMDiff 𝓘(ℝ, Subgroup.QuotientModelSpace (Iᵤ n) (Stab n)) 𝓘(ℝ, Fin n → ℂ) ∞
      (orbitMap (n := n)) :=
  ((Dual.isSubmersion_quotientMk_stabilizer_coadjointRepresentation _).contMDiff_comp_iff
    QuotientGroup.mk_surjective le_rfl).1 (ContMDiffSMul.contMDiff_smul_const (basePoint n))

/-- `U(n + 1)` acts on `CPⁿ` by symplectomorphisms of `-2π ω_FS`. -/
private theorem mpullback_smul_neg_two_pi_smul_fubiniStudyForm
    (A : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    SmoothForm.mpullback (fun x : ComplexProjectiveSpace n ↦ A • x)
        (ContMDiffSMul.contMDiff_const_smul (I := Iᵤ n) A) ((-(2 * Real.pi)) • fubiniStudyForm n) =
      (-(2 * Real.pi)) • fubiniStudyForm n := by
  rw [SmoothForm.mpullback_smul, mpullback_smul_fubiniStudyForm]

/-- On `U(n + 1)`, the orbit map `A ↦ A • [e₀]` pulls `-2π ω_FS` back to the left-invariant Kirillov
form of `μ([e₀])`, since `μ` is a group-level moment map. -/
private theorem mpullback_smul_basePoint :
    SmoothForm.mpullback (fun A : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦ A • basePoint n)
        (ContMDiffSMul.contMDiff_smul_const (I := Iᵤ n) (basePoint n))
        ((-(2 * Real.pi)) • fubiniStudyForm n) =
      (unitaryGroupMomentMap n (basePoint n)).leftInvariantKirillovForm :=
  SmoothTwoForm.IsMomentMap.mpullback_smul_const_eq_leftInvariantKirillovForm
    isEquivariantMomentMap_unitaryGroupMomentMap.toIsMomentMap
    mpullback_smul_neg_two_pi_smul_fubiniStudyForm
    (isEquivariantMomentMap_unitaryGroupMomentMap.momentCocycle_eq_zero _)

/-- The map `[A] ↦ A • [e₀]` pulls `-2π ω_FS` back to the Kirillov–Kostant–Souriau form, which is
characterized by its pullback to `U(n + 1)`, the left-invariant Kirillov form of `μ([e₀])`. -/
private theorem mpullback_orbitMap :
    SmoothForm.mpullback (orbitMap (n := n)) contMDiff_orbitMap
        ((-(2 * Real.pi)) • fubiniStudyForm n) =
      (unitaryGroupMomentMap n (basePoint n)).coadjointOrbitForm := by
  have hπ := (Dual.isSubmersion_quotientMk_stabilizer_coadjointRepresentation
    (unitaryGroupMomentMap n (basePoint n))).contMDiff
  rw [Dual.eq_coadjointOrbitForm_iff _ hπ, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ (ContMDiffSMul.contMDiff_smul_const (I := Iᵤ n) (basePoint n))
      orbitMap_comp_mk]
  exact mpullback_smul_basePoint

private theorem bijective_orbitMap : Bijective (orbitMap (n := n)) := by
  refine ⟨fun y z hyz ↦ ?_, fun x ↦ ?_⟩
  · -- If `A • [e₀] = B • [e₀]`, then `A⁻¹ B` fixes `[e₀]`, hence `μ([e₀])`.
    induction y using QuotientGroup.induction_on with | H A =>
    induction z using QuotientGroup.induction_on with | H B =>
    rw [orbitMap_mk, orbitMap_mk] at hyz
    refine QuotientGroup.eq.2 (mem_stabilizer_iff.2 ?_)
    rw [mul_smul, ← hyz, ← mul_smul, inv_mul_cancel, one_smul]
  · -- `U(n + 1)` acts transitively on `CPⁿ`.
    obtain ⟨A, rfl⟩ :=
      MulAction.exists_smul_eq (Matrix.unitaryGroup (Fin (n + 1)) ℂ) (basePoint n) x
    exact ⟨A, orbitMap_mk A⟩

/-- The coadjoint orbit of `μ([e₀])` has the dimension `2n` of `CPⁿ`. -/
private theorem finrank_quotientModelSpace :
    finrank ℝ (Subgroup.QuotientModelSpace (Iᵤ n) (Stab n)) = finrank ℝ (Fin n → ℂ) := by
  have h := finrank_quotientModelSpace_stabilizer_unitaryTorusDualInclusion_single_comp
    (ι := Fin (n + 1)) 0 one_ne_zero
  rw [← unitaryGroupMomentMap_basePoint] at h
  rw [h, Module.finrank_pi_fintype]
  simp [mul_comm]

/-- The differential of `[A] ↦ A • [e₀]` is injective, because the map pulls `-2π ω_FS` back to
the nondegenerate KKS form. -/
private theorem injective_mfderiv_orbitMap
    (y : Matrix.unitaryGroup (Fin (n + 1)) ℂ ⧸ Stab n) :
    Injective (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace (Iᵤ n) (Stab n)) 𝓘(ℝ, Fin n → ℂ)
      (orbitMap (n := n)) y) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦
    SmoothTwoForm.isNondegenerate_iff_separatingLeft.1
      (Dual.isSymplectic_coadjointOrbitForm (unitaryGroupMomentMap n (basePoint n))).isNondegenerate
      y v fun w ↦ ?_
  rw [← mpullback_orbitMap, SmoothForm.eval₂_mpullback, hv, SmoothBundleForm.eval₂_zero_left]

private theorem isLocalDiffeomorph_orbitMap :
    IsLocalDiffeomorph 𝓘(ℝ, Subgroup.QuotientModelSpace (Iᵤ n) (Stab n)) 𝓘(ℝ, Fin n → ℂ) ∞
      (orbitMap (n := n)) := by
  intro y
  have hc := (contMDiff_orbitMap (n := n)).contMDiffOn (s := Set.univ)
  exact isLocalDiffeomorphAt_of_injective_mfderiv hc isOpen_univ (Set.mem_univ y)
    BoundarylessManifold.isInteriorPoint (by simp) (injective_mfderiv_orbitMap y)
    finrank_quotientModelSpace

/-! ### The diffeomorphism -/

variable (n) in
/-- **The coadjoint orbit of `U(n + 1)` through `⟨diag(1, 0, …, 0), e ·⟩` is `CPⁿ`.** The map
`[A] ↦ A • [e₀]` is a diffeomorphism from the homogeneous coadjoint orbit
`U(n + 1) ⧸ U(n + 1)_ν` of `ν = μ([e₀])` onto `CPⁿ`. It pulls `-2π ω_FS` back to the
Kirillov–Kostant–Souriau form of `ν`
(`TauCeti.ComplexProjectiveSpace.mpullback_coadjointOrbitDiffeomorph`), and the orbit map
`[A] ↦ Ad*_A ν` becomes the moment map
(`TauCeti.ComplexProjectiveSpace.unitaryGroupMomentMap_coadjointOrbitDiffeomorph`). -/
def coadjointOrbitDiffeomorph :
    Diffeomorph 𝓘(ℝ, Subgroup.QuotientModelSpace (Iᵤ n) (Stab n)) 𝓘(ℝ, Fin n → ℂ)
      (Matrix.unitaryGroup (Fin (n + 1)) ℂ ⧸ Stab n) (ComplexProjectiveSpace n) ∞ :=
  (isLocalDiffeomorph_orbitMap (n := n)).diffeomorphOfBijective bijective_orbitMap

private theorem coe_coadjointOrbitDiffeomorph :
    ⇑(coadjointOrbitDiffeomorph n) = orbitMap :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

/-- The diffeomorphism sends the coset of `A` to `A • [e₀]`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_mk (A : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    coadjointOrbitDiffeomorph n A = A • basePoint n := by
  rw [coe_coadjointOrbitDiffeomorph, orbitMap_mk]

/-- The inverse of the diffeomorphism sends `A • [e₀]` to the coset of `A`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_symm_smul (A : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    (coadjointOrbitDiffeomorph n).symm (A • basePoint n) = A := by
  rw [← coadjointOrbitDiffeomorph_mk A, Diffeomorph.symm_apply_apply]

/-- The diffeomorphism is equivariant: it sends `B • y` to `B • Φ y`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_smul (B : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (y : Matrix.unitaryGroup (Fin (n + 1)) ℂ ⧸ Stab n) :
    coadjointOrbitDiffeomorph n (B • y) = B • coadjointOrbitDiffeomorph n y := by
  induction y using QuotientGroup.induction_on with | H A =>
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, coadjointOrbitDiffeomorph_mk,
    coadjointOrbitDiffeomorph_mk, mul_smul]

/-- **The diffeomorphism intertwines the orbit map with the moment map.** The point `y` of the
coadjoint orbit is the covector `μ(Φ y)` of its image `Φ y` in `CPⁿ`: the orbit map
`[A] ↦ Ad*_A ν` becomes the moment map `L ↦ ⟨Π_L, e ·⟩`. -/
theorem unitaryGroupMomentMap_coadjointOrbitDiffeomorph
    (y : Matrix.unitaryGroup (Fin (n + 1)) ℂ ⧸ Stab n) :
    unitaryGroupMomentMap n (coadjointOrbitDiffeomorph n y) =
      (coadjointRepresentation ℝ (Iᵤ n) (Matrix.unitaryGroup (Fin (n + 1)) ℂ)).orbitMap
        (unitaryGroupMomentMap n (basePoint n)) y := by
  induction y using QuotientGroup.induction_on with | H A =>
  rw [Representation.orbitMap_mk, coadjointOrbitDiffeomorph_mk,
    isEquivariantMomentMap_unitaryGroupMomentMap.apply_smul]

/-- **`CPⁿ` is the coadjoint orbit of `U(n + 1)` through `⟨diag(1, 0, …, 0), e ·⟩` as a
symplectic manifold.** The diffeomorphism `[A] ↦ A • [e₀]` pulls `-2π ω_FS` back to the
Kirillov–Kostant–Souriau form of `ν = μ([e₀])`: it is a symplectomorphism
`(U(n + 1) ⧸ U(n + 1)_ν, ω_ν) ≃ (CPⁿ, -2π ω_FS)`. -/
theorem mpullback_coadjointOrbitDiffeomorph :
    SmoothForm.mpullback (I := 𝓘(ℝ, Subgroup.QuotientModelSpace (Iᵤ n) (Stab n)))
        (coadjointOrbitDiffeomorph n) (coadjointOrbitDiffeomorph n).contMDiff
        ((-(2 * Real.pi)) • fubiniStudyForm n) =
      (unitaryGroupMomentMap n (basePoint n)).coadjointOrbitForm := by
  rw [SmoothForm.mpullback_congr _ (contMDiff_orbitMap (n := n))
    (coe_coadjointOrbitDiffeomorph (n := n)), mpullback_orbitMap]

end TauCeti.ComplexProjectiveSpace
