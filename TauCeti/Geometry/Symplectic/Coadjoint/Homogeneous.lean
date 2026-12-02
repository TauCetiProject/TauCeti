/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Orbit

import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent

/-!
# Coadjoint orbits as homogeneous manifolds of a group action

Let `G` be a real Lie group with Lie algebra `𝔤`, fix `ν ∈ 𝔤*`, and let `G` act on a manifold `M`
with a two-form `σ`. Suppose a point `x₀ ∈ M` satisfies the following:

* the orbit map `g ↦ g • x₀` is smooth and onto `M`;
* the coadjoint stabilizer `G_ν` is the stabilizer of `x₀`;
* the orbit map pulls `σ` back to the left-invariant Kirillov form `κ_ν` of `ν`
  (`Module.Dual.leftInvariantKirillovForm`);
* the coadjoint orbit `G ⧸ G_ν` and `M` have the same dimension.

Then `[g] ↦ g • x₀` is a diffeomorphism `G ⧸ G_ν ≃ M` (`Module.Dual.coadjointOrbitDiffeomorph`).
It pulls `σ` back to the Kirillov–Kostant–Souriau form `ω_ν` (`Module.Dual.coadjointOrbitForm`),
and it is equivariant. So `M` with `σ` is the coadjoint orbit of `ν` with its KKS form.

The map is well defined and injective because `G_ν` is the stabilizer of `x₀`, and onto by
transitivity. It pulls `σ` back to `ω_ν` because `ω_ν` is the unique form pulling back to `κ_ν`
along `G → G ⧸ G_ν` (`Module.Dual.eq_coadjointOrbitForm_iff`). Its differentials are injective
because it pulls `σ` back to the nondegenerate form `ω_ν`, so in equal dimensions it is a local
diffeomorphism by the inverse function theorem. Instead of computing the dimension of `G ⧸ G_ν`, it
suffices that the differential of the orbit map is onto at a single point
(`Module.Dual.finrank_quotientModelSpace_eq_of_surjective_mfderiv`), for instance when the
generators of the action span a tangent space of `M`.

The coadjoint orbits of `SO(3)` as spheres (`TauCeti.coadjointOrbitSphereDiffeomorph`) and those of
`U(n + 1)` as complex projective spaces (`TauCeti.ComplexProjectiveSpace.coadjointOrbitDiffeomorph`)
are instances.

## Main definitions

* `Module.Dual.coadjointOrbitDiffeomorph`: the diffeomorphism `[g] ↦ g • x₀` from the coadjoint
  orbit `G ⧸ G_ν` onto `M`.

## Main results

* `Module.Dual.finrank_quotientModelSpace_eq_of_surjective_mfderiv`: a surjective differential of
  the orbit map at one point gives the dimension count.
* `Module.Dual.coadjointOrbitDiffeomorph_mk`, `Module.Dual.coadjointOrbitDiffeomorph_symm_smul`,
  `Module.Dual.coadjointOrbitDiffeomorph_smul`: its values `[g] ↦ g • x₀`, its inverse and its
  equivariance.
* `Module.Dual.mpullback_coadjointOrbitDiffeomorph`: it pulls `σ` back to the KKS form.

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
-/

public section

noncomputable section

open Function Module TauCeti TauCeti.Lie
open scoped Manifold ContDiff

namespace Module.Dual

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ν : Module.Dual ℝ (GroupLieAlgebra I G)}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  {σ : SmoothTwoForm I' M} {x₀ : M}

variable (ν)

/-- The coadjoint stabilizer `G_ν`. -/
local notation "Gν" => Representation.stabilizer (coadjointRepresentation ℝ I G) ν

/-- The model of the coadjoint orbit `G ⧸ G_ν`. -/
local notation "𝓘O" => 𝓘(ℝ, Subgroup.QuotientModelSpace I Gν)

variable (hsmul : ContMDiff I I' ∞ fun g : G ↦ g • x₀)
  (hstab : (coadjointRepresentation ℝ I G).stabilizer ν = MulAction.stabilizer G x₀)
  (hform : SmoothForm.mpullback (fun g : G ↦ g • x₀) hsmul σ = ν.leftInvariantKirillovForm)

/-- The map `[g] ↦ g • x₀` from the coadjoint orbit `G ⧸ G_ν` to `M`: the orbit map
`MulAction.ofQuotientStabilizer` of `x₀`, read on `G ⧸ G_ν` through `G_ν = G_x₀`. -/
private def orbitQuotientMap : G ⧸ Gν → M :=
  MulAction.ofQuotientStabilizer G x₀ ∘ Subgroup.quotientEquivOfEq hstab

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace M] in
/-- The map `[g] ↦ g • x₀` composed with the projection `G → G ⧸ G_ν` is the orbit map
`g ↦ g • x₀`. -/
private theorem orbitQuotientMap_comp_mk :
    orbitQuotientMap ν hstab ∘ (QuotientGroup.mk : G → G ⧸ Gν) = fun g : G ↦ g • x₀ := by
  funext g
  simp [orbitQuotientMap, Subgroup.quotientEquivOfEq_mk, MulAction.ofQuotientStabilizer_mk]

omit [IsManifold I' ∞ M] in
include hsmul in
private theorem contMDiff_orbitQuotientMap : ContMDiff 𝓘O I' ∞ (orbitQuotientMap ν hstab) :=
  (ν.isSubmersion_quotientMk_stabilizer_coadjointRepresentation.contMDiff_comp_iff
    QuotientGroup.mk_surjective le_rfl).1 hsmul

include hform in
private theorem mpullback_orbitQuotientMap :
    SmoothForm.mpullback (orbitQuotientMap ν hstab) (contMDiff_orbitQuotientMap ν hsmul hstab)
      σ = ν.coadjointOrbitForm := by
  rw [eq_coadjointOrbitForm_iff ν
      ν.isSubmersion_quotientMk_stabilizer_coadjointRepresentation.contMDiff,
    SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ hsmul (orbitQuotientMap_comp_mk ν hstab), hform]

include hform in
/-- The differentials of `[g] ↦ g • x₀` are injective: it pulls `σ` back to the nondegenerate KKS
form. -/
private theorem injective_mfderiv_orbitQuotientMap (y : G ⧸ Gν) :
    Function.Injective (mfderiv 𝓘O I' (orbitQuotientMap ν hstab) y) :=
  SmoothTwoForm.injective_mfderiv_of_isNondegenerate_mpullback
    (contMDiff_orbitQuotientMap ν hsmul hstab)
    (mpullback_orbitQuotientMap ν hsmul hstab hform ▸
      ν.isSymplectic_coadjointOrbitForm.isNondegenerate) y

include hsmul hstab hform in
/-- **The dimension count from a surjective differential.** If the orbit map `h ↦ h • x₀` has a
surjective differential at some `g`, then the coadjoint orbit `G ⧸ G_ν` has the dimension of `M`:
the differential of `[h] ↦ h • x₀` at `[g]` is injective because it pulls `σ` back to the
nondegenerate KKS form, and onto because the orbit map factors through it. -/
theorem finrank_quotientModelSpace_eq_of_surjective_mfderiv {g : G}
    (hsurj : Function.Surjective (mfderiv I I' (fun h : G ↦ h • x₀) g)) :
    finrank ℝ (Subgroup.QuotientModelSpace I Gν) = finrank ℝ E' := by
  have hπ := ν.isSubmersion_quotientMk_stabilizer_coadjointRepresentation.contMDiff
  refine (LinearEquiv.ofBijective (mfderiv 𝓘O I' (orbitQuotientMap ν hstab) g).toLinearMap
    ⟨injective_mfderiv_orbitQuotientMap ν hsmul hstab hform g, fun v ↦ ?_⟩).finrank_eq
  obtain ⟨w, rfl⟩ := hsurj v
  refine ⟨mfderiv I 𝓘O QuotientGroup.mk g w, ?_⟩
  rw [ContinuousLinearMap.coe_coe, ← mfderiv_comp_apply_of_eq g
    ((contMDiff_orbitQuotientMap ν hsmul hstab _).mdifferentiableAt (by simp))
    ((hπ g).mdifferentiableAt (by simp)) rfl, orbitQuotientMap_comp_mk ν hstab]

variable [FiniteDimensional ℝ E'] (htrans : Function.Surjective fun g : G ↦ g • x₀)
  (hdim : finrank ℝ (Subgroup.QuotientModelSpace I
    ((coadjointRepresentation ℝ I G).stabilizer ν)) = finrank ℝ E')

include hsmul hform hdim in
private theorem isLocalDiffeomorph_orbitQuotientMap :
    IsLocalDiffeomorph 𝓘O I' ∞ (orbitQuotientMap ν hstab) := fun y ↦
  isLocalDiffeomorphAt_of_injective_mfderiv (s := Set.univ)
    (contMDiff_orbitQuotientMap ν hsmul hstab).contMDiffOn isOpen_univ (Set.mem_univ y)
    BoundarylessManifold.isInteriorPoint (by simp)
    (injective_mfderiv_orbitQuotientMap ν hsmul hstab hform y) hdim

/-- **The coadjoint orbit of `ν` as a homogeneous manifold of a group action.** Let `G` act on `M`
with a two-form `σ`, and let `x₀ ∈ M` have smooth surjective orbit map `g ↦ g • x₀`, stabilizer
the coadjoint stabilizer `G_ν`, and orbit map pulling `σ` back to the left-invariant Kirillov form
of `ν`. If `G ⧸ G_ν` and `M` have the same dimension, then `[g] ↦ g • x₀` is a
diffeomorphism `G ⧸ G_ν ≃ M`. It pulls `σ` back to the Kirillov–Kostant–Souriau form of `ν`
(`Module.Dual.mpullback_coadjointOrbitDiffeomorph`). -/
def coadjointOrbitDiffeomorph : Diffeomorph 𝓘O I' (G ⧸ Gν) M ∞ :=
  (isLocalDiffeomorph_orbitQuotientMap ν hsmul hstab hform hdim).diffeomorphOfBijective
    -- It is injective because `G_ν` is the stabilizer of `x₀`, and onto by transitivity.
    ⟨(MulAction.injective_ofQuotientStabilizer G x₀).comp (Equiv.injective _), fun x ↦
      (htrans x).elim fun g hg ↦ ⟨g, hg⟩⟩

include hsmul hform htrans hdim

private theorem coe_coadjointOrbitDiffeomorph :
    ⇑(ν.coadjointOrbitDiffeomorph hsmul hstab hform htrans hdim) = orbitQuotientMap ν hstab :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

/-- The diffeomorphism sends the coset of `g` to `g • x₀`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_mk (g : G) :
    ν.coadjointOrbitDiffeomorph hsmul hstab hform htrans hdim g = g • x₀ := by
  rw [coe_coadjointOrbitDiffeomorph]
  exact congr_fun (orbitQuotientMap_comp_mk ν hstab) g

/-- The inverse of the diffeomorphism sends `g • x₀` to the coset of `g`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_symm_smul (g : G) :
    (ν.coadjointOrbitDiffeomorph hsmul hstab hform htrans hdim).symm (g • x₀) = g := by
  rw [← ν.coadjointOrbitDiffeomorph_mk hsmul hstab hform htrans hdim g,
    Diffeomorph.symm_apply_apply]

/-- The diffeomorphism is equivariant: it sends `h • y` to
`h • ν.coadjointOrbitDiffeomorph hsmul hstab hform htrans hdim y`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_smul (h : G) (y : G ⧸ Gν) :
    ν.coadjointOrbitDiffeomorph hsmul hstab hform htrans hdim (h • y) =
      h • ν.coadjointOrbitDiffeomorph hsmul hstab hform htrans hdim y := by
  induction y using QuotientGroup.induction_on with | H g =>
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, coadjointOrbitDiffeomorph_mk,
    coadjointOrbitDiffeomorph_mk, mul_smul]

/-- **The diffeomorphism is a symplectomorphism**: it pulls `σ` back to the
Kirillov–Kostant–Souriau form of `ν`. -/
@[simp]
theorem mpullback_coadjointOrbitDiffeomorph :
    SmoothForm.mpullback (ν.coadjointOrbitDiffeomorph hsmul hstab hform htrans hdim)
        (ν.coadjointOrbitDiffeomorph hsmul hstab hform htrans hdim).contMDiff σ =
      ν.coadjointOrbitForm := by
  rw [SmoothForm.mpullback_congr _ (contMDiff_orbitQuotientMap ν hsmul hstab)
    (coe_coadjointOrbitDiffeomorph ν hsmul hstab hform htrans hdim),
    mpullback_orbitQuotientMap ν hsmul hstab hform]

end Module.Dual
