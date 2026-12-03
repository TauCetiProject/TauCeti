/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Determinant
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.LieGroup
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.ReducedSpace
public import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Examples: reducing `T*U(n)` by `SU(n)` and then by `U(1)`

The unitary group `U(n) = Matrix.unitaryGroup n ℂ` acts on itself by left multiplication, and
the cotangent lift of this action to `T*U(n)` has the moment map
`⟨μ(q, p), ξ⟩ = p(ξ_{U(n)}(q))` (`TauCeti.CotangentBundle.momentMap`). This file checks reduction
in stages at zero on this example, for the normal subgroup `SU(n)`, the kernel of the determinant
`det : U(n) → U(1)`, and the residual group `U(n) ⧸ SU(n) ≅ U(1)`. For `n = 2` the cotangent bundle
has dimension `8`, and `SU(2)` has dimension `3`.

* **First stage, by `SU(n)` at zero.** The special unitary group acts on `U(n)` by left
  multiplication through its inclusion (`TauCeti.Examples.UnitaryStages.smul_def`), freely and
  properly. The determinant is a surjective submersion
  (`TauCeti.Examples.UnitaryStages.isSubmersion_detCircle`) whose fibres are the `SU(n)`-orbits
  (`TauCeti.Examples.UnitaryStages.detCircle_eq_detCircle_iff`), so it identifies the orbit space
  `SU(n) \ U(n)` with the circle. By cotangent reduction at zero along this orbit submersion
  (`TauCeti.CotangentBundle.orbitSubmersionReducedSpaceDiffeomorph`), the reduced space
  `T*U(n) //₀ SU(n)` is symplectomorphic to `T*U(1)`
  (`TauCeti.Examples.UnitaryStages.firstStageDiffeomorph`). The symplectomorphism sends the orbit
  of a covector `p` at `q` in the zero level to the covector `p'` at `det q` with
  `p'(d det_q v) = p(v)` (`TauCeti.Examples.UnitaryStages.firstStageDiffeomorph_mk_snd_apply`),
  it pulls the canonical symplectic form of `T*U(1)` back to the reduced symplectic form
  (`TauCeti.Examples.UnitaryStages.mpullback_firstStageDiffeomorph_symplecticForm`), and the
  tautological forms descend compatibly: along the orbit projection it pulls the Liouville form of
  `T*U(1)` back to the restriction of the Liouville form of `T*U(n)`
  (`mpullback_quotientMk_mpullback_firstStageDiffeomorph_liouvilleForm`, in the namespace
  `TauCeti.Examples.UnitaryStages`). For `n = 2` the reduced space has dimension `2`, which is
  `8 - 2 · 3`.
* **Second stage, by `U(1)` at zero.** The residual group `U(1)` acts on `T*U(1)` by the cotangent
  lift of left multiplication, and its reduced space `T*U(1) //₀ U(1)` is a single point, as is
  every reduced space `T*G //₀ G` of the cotangent lift of left multiplication of a Lie group on
  itself (`TauCeti.CotangentBundle.subsingleton_orbitRel_quotient_levelSubMulAction_iff`, with
  the coadjoint stabilizer of `0` the whole group).
* **Direct reduction, by `U(n)` at zero.** By the same instance, `T*U(n) //₀ U(n)` is a single
  point. So reducing first by `SU(n)` and then by `U(1)` gives the same space as reducing directly
  by `U(n)`.

## Main results

* `TauCeti.Examples.UnitaryStages.isSubmersion_detCircle`,
  `TauCeti.Examples.UnitaryStages.detCircle_eq_detCircle_iff`: the determinant is a submersion
  whose fibres are the orbits of `SU(n)`.
* `TauCeti.Examples.UnitaryStages.firstStageDiffeomorph`,
  `TauCeti.Examples.UnitaryStages.mpullback_firstStageDiffeomorph_symplecticForm`:
  `T*U(n) //₀ SU(n) ≅ T*U(1)` as symplectic manifolds.

## References

* J. Marsden, G. Misiołek, J.-P. Ortega, M. Perlmutter and T. Ratiu, *Hamiltonian Reduction by
  Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, Chapters 2 and 5 (cotangent bundle
  reduction and reduction by stages).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lectures 23 and 24.
-/

public section

noncomputable section

open Function Manifold Module Matrix
open scoped Matrix.Norms.L2Operator ContDiff Manifold

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold

-- The special unitary group is a submonoid of the matrices, so without this priority the search
-- for the action on a level of the moment map first explores actions of submonoids.
attribute [local instance 2000] SubMulAction.mulAction SetLike.instIsCancelSMulSubtypeMem

namespace TauCeti.Examples.UnitaryStages

open CotangentBundle UnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The action of `SU(n)` on `U(n)` -/

/-- The inclusion `SU(n) → U(n)` of the special unitary group into the unitary group. -/
abbrev inclusion : specialUnitaryGroup n ℂ →* unitaryGroup n ℂ :=
  Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup

/-- The special unitary group acts on the unitary group by left multiplication. -/
local instance instMulActionUnitaryGroup :
    MulAction (specialUnitaryGroup n ℂ) (unitaryGroup n ℂ) :=
  MulAction.compHom _ inclusion

/-- An element `k` of `SU(n)` acts on `U(n)` by `U ↦ k U`. -/
theorem smul_def (k : specialUnitaryGroup n ℂ) (U : unitaryGroup n ℂ) : k • U = inclusion k * U :=
  (rfl)

/-- The action of `SU(n)` on `U(n)` is smooth. -/
local instance instContMDiffSMulUnitaryGroup :
    ContMDiffSMul (specialUnitaryGroup.model n ℂ) (Unitary.model (Matrix n n ℂ)) ∞
      (specialUnitaryGroup n ℂ) (unitaryGroup n ℂ) :=
  MulAction.contMDiffSMul_compHom
    specialUnitaryGroup.isSmoothEmbedding_inclusion_unitaryGroup.contMDiff

/-- Each element of `SU(n)` acts on `U(n)` by a smooth map. -/
local instance instContMDiffConstSMulUnitaryGroup :
    ContMDiffConstSMul (Unitary.model (Matrix n n ℂ)) ∞ (specialUnitaryGroup n ℂ)
      (unitaryGroup n ℂ) :=
  ContMDiffSMul.contMDiffConstSMul (specialUnitaryGroup.model n ℂ)

/-- The action of the compact group `SU(n)` on `U(n)` is proper. -/
local instance instProperSMulUnitaryGroup :
    ProperSMul (specialUnitaryGroup n ℂ) (unitaryGroup n ℂ) :=
  have := ContMDiffSMul.continuousSMul (I := specialUnitaryGroup.model n ℂ)
    (I' := Unitary.model (Matrix n n ℂ)) (G := specialUnitaryGroup n ℂ) (M := unitaryGroup n ℂ) ∞
  properSMul_of_compactSpace _ _

/-- The action of `SU(n)` on `U(n)` is free. -/
local instance instIsCancelSMulUnitaryGroup :
    IsCancelSMul (specialUnitaryGroup n ℂ) (unitaryGroup n ℂ) where
  left_cancel' _ _ _ h := mul_left_cancel h
  right_cancel' _ _ _ h := Submonoid.inclusion_injective _ (mul_right_cancel h)

/-- The cotangent lift of the action of `SU(n)` to `T*U(n)`, recorded to shorten instance
searches. -/
local instance instMulActionCotangentBundle : MulAction (specialUnitaryGroup n ℂ)
    (CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)) :=
  CotangentBundle.instMulAction

/-- The cotangent lift of the action of `SU(n)` is free, recorded to shorten instance searches. -/
local instance instIsCancelSMulCotangentBundle : IsCancelSMul (specialUnitaryGroup n ℂ)
    (CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)) :=
  CotangentBundle.instIsCancelSMul

/-! ### The determinant as an orbit submersion -/

/-- **The fibres of the determinant are the `SU(n)`-orbits.** Two unitary matrices have the same
determinant exactly when they differ by left multiplication by a special unitary matrix. -/
theorem detCircle_eq_detCircle_iff (U U' : unitaryGroup n ℂ) :
    detCircle U = detCircle U' ↔ ∃ k : specialUnitaryGroup n ℂ, k • U' = U := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · -- `U U'⁻¹` has determinant one.
    have hk : U * U'⁻¹ ∈ (detCircle : unitaryGroup n ℂ →* Circle).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    refine ⟨⟨_, mem_ker_detCircle_iff_mem_specialUnitaryGroup.1 hk⟩, ?_⟩
    rw [smul_def]
    exact (congrArg (· * U') (Subtype.ext rfl : inclusion _ = U * U'⁻¹)).trans
      (inv_mul_cancel_right _ _)
  · have h1 : inclusion k ∈ (detCircle : unitaryGroup n ℂ →* Circle).ker :=
      mem_ker_detCircle_iff_mem_specialUnitaryGroup.2 k.property
    rw [← hk, smul_def, map_mul, MonoidHom.mem_ker.1 h1, one_mul]

variable [Nonempty n]

/-- **The determinant `U(n) → U(1)` is a submersion.** It is the projection onto `U(n) ⧸ SU(n)`,
a submersion, followed by the diffeomorphism `U(n) ⧸ SU(n) ≅ U(1)`. -/
theorem isSubmersion_detCircle :
    IsSubmersion (Unitary.model (Matrix n n ℂ)) (𝓡 1) ∞
      (detCircle : unitaryGroup n ℂ → Circle) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix n n ℂ))
    (isClosed_ker_detCircle (n := n))
  have := Subgroup.isManifold_quotientOfIsClosed (I := Unitary.model (Matrix n n ℂ))
    (isClosed_ker_detCircle (n := n))
  set Φ := quotientKerDetCircleDiffeomorph (n := n)
  -- The diffeomorphism `Φ` is a submersion, since `Φ ∘ Φ⁻¹` is the identity.
  have hΦ : IsSubmersion _ (𝓡 1) ∞ Φ :=
    IsSubmersion.of_comp (π := Φ.symm)
      (by rw [show ⇑Φ ∘ ⇑Φ.symm = id from funext Φ.apply_symm_apply]; exact IsSubmersion.id)
      Φ.symm.contMDiff Φ.symm.surjective Φ.contMDiff (by simp)
  have hmk : (detCircle : unitaryGroup n ℂ → Circle) = Φ ∘ QuotientGroup.mk :=
    funext fun U ↦ (quotientKerDetCircleDiffeomorph_mk U).symm
  rw [hmk]
  exact hΦ.comp (Subgroup.isSubmersion_quotientMk isClosed_ker_detCircle) (by simp)

/-! ### The first stage: `T*U(n) //₀ SU(n) ≅ T*U(1)` -/

variable {h : (symplecticForm (Unitary.model (Matrix n n ℂ))
    (unitaryGroup n ℂ)).IsEquivariantMomentMap
      (momentMap (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ))}
  (hreg : ∀ z, momentMap (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ) z = 0 →
    Surjective (h.differential z))
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ}
  (hm : finrank ℝ (TangentSpace (Unitary.model (Matrix n n ℂ)) (1 : unitaryGroup n ℂ) ×
      (TangentSpace (Unitary.model (Matrix n n ℂ)) (1 : unitaryGroup n ℂ) →L[ℝ] ℝ)) -
    finrank ℝ (GroupLieAlgebra (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)) = m)
  (d : Lie.EmbeddedLieSubgroupData (specialUnitaryGroup.model n ℂ)
    ((Lie.coadjointRepresentation ℝ (specialUnitaryGroup.model n ℂ)
      (specialUnitaryGroup n ℂ)).stabilizer 0) F)

variable (h) in
/-- **`T*U(n) //₀ SU(n) ≅ T*U(1)`.** The reduced space at zero of the cotangent lift of left
multiplication of `SU(n)` on `U(n)`, with the atlas of the Marsden–Weinstein–Meyer theorem, is
diffeomorphic to the cotangent bundle of the circle `U(1)`, through the determinant.

The hypotheses `h` and `hreg` are those of the atlas: they hold by
`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap` and
`TauCeti.CotangentBundle.differential_momentMap_surjective`. -/
def firstStageDiffeomorph :
    haveI := properSMul (IG := specialUnitaryGroup.model n ℂ) (G := specialUnitaryGroup n ℂ)
      (I := Unitary.model (Matrix n n ℂ)) (M := unitaryGroup n ℂ)
    letI := h.orbitRelQuotientChartedSpace 0 hreg hm d
    MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ (specialUnitaryGroup.model n ℂ)
        (specialUnitaryGroup n ℂ)).stabilizer 0) (h.levelSubMulAction 0) ≃ₘ⟮
        𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin m → ℝ)),
        (𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)⟯ CotangentBundle (𝓡 1) Circle :=
  orbitSubmersionReducedSpaceDiffeomorph h hreg hm d isSubmersion_detCircle detCircle_surjective
    detCircle_eq_detCircle_iff

/-- The symplectomorphism `T*U(n) //₀ SU(n) ≅ T*U(1)` sends the orbit of a covector at `q` to a
covector at `det q`. -/
theorem proj_firstStageDiffeomorph_mk (z : h.levelSubMulAction 0) :
    haveI := properSMul (IG := specialUnitaryGroup.model n ℂ) (G := specialUnitaryGroup n ℂ)
      (I := Unitary.model (Matrix n n ℂ)) (M := unitaryGroup n ℂ)
    letI := h.orbitRelQuotientChartedSpace 0 hreg hm d
    (firstStageDiffeomorph h hreg hm d (Quotient.mk _ z)).proj =
      detCircle (z : CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).proj :=
  (congrArg Bundle.TotalSpace.proj (orbitSubmersionReducedSpaceDiffeomorph_mk hreg hm d
    isSubmersion_detCircle detCircle_surjective detCircle_eq_detCircle_iff z)).trans
      (proj_reductionMap _)

/-- **The reduced covector.** The symplectomorphism `T*U(n) //₀ SU(n) ≅ T*U(1)` sends the orbit of
a covector `p` at `q` in the zero level to the covector `p'` at `det q` with `p'(d det_q v) = p(v)`.
-/
theorem firstStageDiffeomorph_mk_snd_apply (z : h.levelSubMulAction 0)
    (v : TangentSpace (Unitary.model (Matrix n n ℂ))
      (z : CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).proj) :
    haveI := properSMul (IG := specialUnitaryGroup.model n ℂ) (G := specialUnitaryGroup n ℂ)
      (I := Unitary.model (Matrix n n ℂ)) (M := unitaryGroup n ℂ)
    letI := h.orbitRelQuotientChartedSpace 0 hreg hm d
    (firstStageDiffeomorph h hreg hm d (Quotient.mk _ z)).snd
        (mfderiv (Unitary.model (Matrix n n ℂ)) (𝓡 1) detCircle
          (z : CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).proj v) =
      (z : CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).snd v :=
  orbitSubmersionReducedSpaceDiffeomorph_mk_snd_apply_mfderiv hreg hm d _ _ _ z v

/-- **`T*U(n) //₀ SU(n) ≅ T*U(1)` is a symplectomorphism.** It pulls the canonical symplectic form
of `T*U(1)` back to the reduced symplectic form `η` of the Marsden–Weinstein–Meyer theorem. -/
theorem mpullback_firstStageDiffeomorph_symplecticForm :
    haveI := properSMul (IG := specialUnitaryGroup.model n ℂ) (G := specialUnitaryGroup n ℂ)
      (I := Unitary.model (Matrix n n ℂ)) (M := unitaryGroup n ℂ)
    letI := h.levelSubMulActionChartedSpace 0 hreg hm
    letI := h.orbitRelQuotientChartedSpace 0 hreg hm d
    haveI := h.isManifold_levelSubMulAction hreg hm
    haveI := h.isManifold_orbitRelQuotient hreg hm d
    haveI : IsManifold 𝓘(ℝ, Fin m → ℝ) 1 (h.levelSubMulAction 0) := .of_le (n := ∞) (by simp)
    haveI : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin m → ℝ)) 1
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
          (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)).stabilizer 0)
          (h.levelSubMulAction 0)) := .of_le (n := ∞) (by simp)
    ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin m → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
          (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)).stabilizer 0)
          (h.levelSubMulAction 0)),
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ
            (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)).stabilizer 0)
            (h.levelSubMulAction 0)))
          (h.isSubmersion_quotientMk_levelSubMulAction hreg hm d).contMDiff η =
          SmoothForm.mpullback Subtype.val
            (h.isSmoothEmbedding_coe_levelSubMulAction hreg hm).contMDiff
            (symplecticForm (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)) →
        SmoothForm.mpullback (firstStageDiffeomorph h hreg hm d)
            (firstStageDiffeomorph h hreg hm d).contMDiff (symplecticForm (𝓡 1) Circle) = η :=
  mpullback_orbitSubmersionReducedSpaceDiffeomorph_symplecticForm hreg hm d _ _ _

/-- **The tautological forms descend compatibly.** Along the orbit projection of the zero level onto
`T*U(n) //₀ SU(n)`, the symplectomorphism with `T*U(1)` pulls the Liouville form of `T*U(1)` back to
the restriction of the Liouville form of `T*U(n)`. -/
theorem mpullback_quotientMk_mpullback_firstStageDiffeomorph_liouvilleForm :
    haveI := properSMul (IG := specialUnitaryGroup.model n ℂ) (G := specialUnitaryGroup n ℂ)
      (I := Unitary.model (Matrix n n ℂ)) (M := unitaryGroup n ℂ)
    letI := h.levelSubMulActionChartedSpace 0 hreg hm
    letI := h.orbitRelQuotientChartedSpace 0 hreg hm d
    haveI := h.isManifold_levelSubMulAction hreg hm
    haveI := h.isManifold_orbitRelQuotient hreg hm d
    haveI : IsManifold 𝓘(ℝ, Fin m → ℝ) 1 (h.levelSubMulAction 0) := .of_le (n := ∞) (by simp)
    haveI : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin m → ℝ)) 1
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
          (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)).stabilizer 0)
          (h.levelSubMulAction 0)) := .of_le (n := ∞) (by simp)
    SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ
          (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)).stabilizer 0)
          (h.levelSubMulAction 0)))
        (h.isSubmersion_quotientMk_levelSubMulAction hreg hm d).contMDiff
        (SmoothForm.mpullback (firstStageDiffeomorph h hreg hm d)
          (firstStageDiffeomorph h hreg hm d).contMDiff (liouvilleForm (𝓡 1) Circle)) =
      SmoothForm.mpullback Subtype.val (h.isSmoothEmbedding_coe_levelSubMulAction hreg hm).contMDiff
        (liouvilleForm (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)) :=
  mpullback_quotientMk_mpullback_orbitSubmersionReducedSpaceDiffeomorph_liouvilleForm hreg hm d
    _ _ _

/-! ### The second stage and the direct reduction are points -/

/-- **The second stage `T*U(1) //₀ U(1)` is a point**: the reduced space at zero of the cotangent
lift of left multiplication of the residual circle on itself. -/
example {h₁ : (symplecticForm (𝓡 1) Circle).IsEquivariantMomentMap (momentMap (𝓡 1) Circle)} :
    Subsingleton (MulAction.orbitRel.Quotient
      ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer 0) (h₁.levelSubMulAction 0)) :=
  inferInstance

/-- **The direct reduction `T*U(n) //₀ U(n)` is a point**: the reduced space at zero of the
cotangent lift of left multiplication of `U(n)` on itself. -/
example {h₀ : (symplecticForm (Unitary.model (Matrix n n ℂ))
      (unitaryGroup n ℂ)).IsEquivariantMomentMap
        (momentMap (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ))} :
    Subsingleton (MulAction.orbitRel.Quotient
      ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix n n ℂ))
        (unitaryGroup n ℂ)).stabilizer 0) (h₀.levelSubMulAction 0)) :=
  inferInstance

end TauCeti.Examples.UnitaryStages
