/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.Determinant
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.LieGroup
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.ReducedSpace

/-!
# Examples: reducing `T*U(n)` by `U(n)` in stages through `SU(n)`

The unitary group `U(n)` acts on its cotangent bundle `T*U(n)` by the cotangent lift of left
multiplication, and so does its normal subgroup `SU(n)`, the kernel of the determinant
`det : U(n) → U(1)`. This file computes the reduced spaces at zero that appear when this example
is reduced in stages. Each stage is computed separately: the file does not prove that the residual
action of `U(n) ⧸ SU(n)` on `T*U(n) //₀ SU(n)`, transported along the first-stage
symplectomorphism, is the cotangent lift of left multiplication of `U(1)` on `T*U(1)`, so it does
not verify the reduction by stages theorem itself.

* **First stage, by `SU(n)` at zero.** The cotangent moment map of `SU(n)` is coadjoint
  equivariant and every value is regular, since `SU(n)` acts freely on `U(n)`
  (`TauCeti.Examples.UnitaryCotangentStages.isEquivariantMomentMap_specialUnitaryGroup`,
  `TauCeti.Examples.UnitaryCotangentStages.differential_momentMap_specialUnitaryGroup_surjective`).
  The determinant is a surjective submersion whose fibres are the `SU(n)`-orbits
  (`Matrix.UnitaryGroup.isSubmersion_detCircle`, `Matrix.UnitaryGroup.detCircle_eq_detCircle_iff`),
  so cotangent reduction at zero along an orbit submersion
  (`TauCeti.CotangentBundle.orbitSubmersionReducedSpaceDiffeomorph`) gives the symplectomorphism
  `T*U(n) //₀ SU(n) ≅ T*U(1)` (`TauCeti.Examples.UnitaryCotangentStages.firstStageDiffeomorph`,
  `TauCeti.Examples.UnitaryCotangentStages.mpullback_firstStageDiffeomorph_symplecticForm`). It
  sends the orbit of a covector `p` at `g` in the zero level to the covector `p'` at `det g` with
  `p'(d det_g v) = p(v)`
  (`TauCeti.Examples.UnitaryCotangentStages.firstStageDiffeomorph_mk_snd_apply`), and the
  tautological forms descend compatibly
  (`mpullback_quotientMk_mpullback_firstStageDiffeomorph_liouvilleForm`, in the namespace
  `TauCeti.Examples.UnitaryCotangentStages`). For `n = 2` the reduced space has dimension
  `8 - 2 · 3 = 2`.
* **Second stage, by `U(1)` at zero, computed on `T*U(1)`.** The circle `U(1)` acts on `T*U(1)` by
  the cotangent lift of left multiplication, and its reduced space `T*U(1) //₀ U(1)` is a single
  point. It has at most one point, as has every reduced space `T*G //₀ G` of the cotangent lift of
  left multiplication of a Lie group on itself
  (`TauCeti.CotangentBundle.subsingleton_orbitRel_quotient_levelSubMulAction_iff`, with the
  coadjoint stabilizer of `0` the whole group), and it contains the orbit of the zero covector at
  the identity.
* **Direct reduction, by `U(n)` at zero.** In the same way, `T*U(n) //₀ U(n)` is a single point,
  as is `T*U(1) //₀ U(1)` above, in line with what reduction by stages predicts.

## References

* Jerrold Marsden, Gerard Misiołek, Juan-Pablo Ortega, Matthew Perlmutter and Tudor Ratiu,
  *Hamiltonian Reduction by Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, Chapter 2
  (cotangent bundle reduction at zero) and Chapter 5 (reduction by a normal subgroup).
-/

public section

noncomputable section

open Function Manifold Module Matrix
open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold

-- The special unitary group is a submonoid of the matrices, so without this priority the search
-- for the action on a level of the moment map first explores actions of submonoids.
attribute [local instance 2000] SubMulAction.mulAction SetLike.instIsCancelSMulSubtypeMem

namespace TauCeti.Examples.UnitaryCotangentStages

open CotangentBundle UnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- The cotangent lift of the action of `SU(n)` on `U(n)` by left multiplication is Hamiltonian,
with the cotangent moment map `⟨μ(g, p), ξ⟩ = p(ξ_U(n)(g))`. -/
theorem isEquivariantMomentMap_specialUnitaryGroup :
    (symplecticForm (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).IsEquivariantMomentMap
      (momentMap (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)) :=
  isEquivariantMomentMap_momentMap

/-- Every value of the moment map of `SU(n)` on `T*U(n)` is regular, since `SU(n)` acts freely on
`U(n)`. -/
theorem differential_momentMap_specialUnitaryGroup_surjective
    (z : CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)) :
    Surjective ((isEquivariantMomentMap_specialUnitaryGroup n).differential z) :=
  differential_momentMap_surjective (isEquivariantMomentMap_specialUnitaryGroup n) z

/-- The cotangent lift of the action of `SU(n)` to `T*U(n)`, recorded to shorten instance
searches. -/
local instance instMulActionCotangentBundle : MulAction (specialUnitaryGroup n ℂ)
    (CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)) :=
  CotangentBundle.instMulAction

/-- The cotangent lift of the action of `SU(n)` is free, recorded to shorten instance searches. -/
local instance instIsCancelSMulCotangentBundle : IsCancelSMul (specialUnitaryGroup n ℂ)
    (CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)) :=
  CotangentBundle.instIsCancelSMul

/-! ### The first stage: `T*U(n) //₀ SU(n) ≅ T*U(1)` -/

variable [Nonempty n]
  {h : (symplecticForm (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).IsEquivariantMomentMap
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
/-- **The first stage of reducing `T*U(n)` by `U(n)` in stages: `T*U(n) //₀ SU(n) ≅ T*U(1)`.**
For a nonempty index type, the reduced space at zero of the cotangent lift of left multiplication
of `SU(n)` on `U(n)`, with the atlas of the Marsden–Weinstein–Meyer theorem, is diffeomorphic to
the cotangent bundle of the circle `U(1)`, through the determinant.

The hypotheses `h` and `hreg` are those of the atlas: they hold by
`TauCeti.Examples.UnitaryCotangentStages.isEquivariantMomentMap_specialUnitaryGroup` and
`TauCeti.Examples.UnitaryCotangentStages.differential_momentMap_specialUnitaryGroup_surjective`. -/
def firstStageDiffeomorph :
    haveI := properSMul (IG := specialUnitaryGroup.model n ℂ) (G := specialUnitaryGroup n ℂ)
      (I := Unitary.model (Matrix n n ℂ)) (M := unitaryGroup n ℂ)
    letI := h.orbitRelQuotientChartedSpace 0 hreg hm d
    MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ (specialUnitaryGroup.model n ℂ)
        (specialUnitaryGroup n ℂ)).stabilizer 0) (h.levelSubMulAction 0) ≃ₘ⟮
        𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin m → ℝ)),
        (𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)⟯ CotangentBundle (𝓡 1) Circle :=
  orbitSubmersionReducedSpaceDiffeomorph h hreg hm d isSubmersion_detCircle detCircle_surjective
    fun _ _ ↦ eq_comm.trans detCircle_eq_detCircle_iff

/-- The symplectomorphism `T*U(n) //₀ SU(n) ≅ T*U(1)` sends the orbit of a covector at `q` to a
covector at `det q`. -/
theorem proj_firstStageDiffeomorph_mk (z : h.levelSubMulAction 0) :
    haveI := properSMul (IG := specialUnitaryGroup.model n ℂ) (G := specialUnitaryGroup n ℂ)
      (I := Unitary.model (Matrix n n ℂ)) (M := unitaryGroup n ℂ)
    letI := h.orbitRelQuotientChartedSpace 0 hreg hm d
    (firstStageDiffeomorph h hreg hm d (Quotient.mk _ z)).proj =
      detCircle (z : CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).proj :=
  (congrArg Bundle.TotalSpace.proj (orbitSubmersionReducedSpaceDiffeomorph_mk hreg hm d
    isSubmersion_detCircle detCircle_surjective _ z)).trans (proj_reductionMap _)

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
lift of left multiplication of the circle `U(1)` on itself is nonempty, containing the orbit of
the zero covector at the identity, and has at most one point. Its identification with the residual
action of `U(n) ⧸ SU(n)` on `T*U(n) //₀ SU(n)` is not proved here. -/
example {h₁ : (symplecticForm (𝓡 1) Circle).IsEquivariantMomentMap (momentMap (𝓡 1) Circle)} :
    Nonempty (MulAction.orbitRel.Quotient
      ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer 0) (h₁.levelSubMulAction 0)) ∧
    Subsingleton (MulAction.orbitRel.Quotient
      ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer 0) (h₁.levelSubMulAction 0)) :=
  ⟨⟨Quotient.mk _ ⟨⟨1, 0⟩, h₁.mem_levelSubMulAction.2
    (LinearMap.ext fun _ ↦ by simp [momentMap_apply])⟩⟩, inferInstance⟩

/-- **The direct reduction `T*U(n) //₀ U(n)` is a point**: the reduced space at zero of the
cotangent lift of left multiplication of `U(n)` on itself is nonempty, containing the orbit of the
zero covector at the identity, and has at most one point. -/
example {h₀ : (symplecticForm (Unitary.model (Matrix n n ℂ))
      (unitaryGroup n ℂ)).IsEquivariantMomentMap
        (momentMap (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ))} :
    Nonempty (MulAction.orbitRel.Quotient
      ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix n n ℂ))
        (unitaryGroup n ℂ)).stabilizer 0) (h₀.levelSubMulAction 0)) ∧
    Subsingleton (MulAction.orbitRel.Quotient
      ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix n n ℂ))
        (unitaryGroup n ℂ)).stabilizer 0) (h₀.levelSubMulAction 0)) :=
  ⟨⟨Quotient.mk _ ⟨⟨1, 0⟩, h₀.mem_levelSubMulAction.2
    (LinearMap.ext fun _ ↦ by simp [momentMap_apply])⟩⟩, inferInstance⟩

end TauCeti.Examples.UnitaryCotangentStages
