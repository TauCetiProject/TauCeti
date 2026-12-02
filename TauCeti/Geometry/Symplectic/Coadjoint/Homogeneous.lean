/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Orbit
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic

import TauCeti.Geometry.Lie.RightInvariantVectorField
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction
import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent

/-!
# Homogeneous Hamiltonian spaces with injective moment map are coadjoint orbits

**The general construction.** Let `G` be a real Lie group with Lie algebra `𝔤`, fix `ν ∈ 𝔤*`,
and let `G` act on a manifold `M` with a two-form `σ`. Suppose a point `x₀ ∈ M` has a smooth
orbit map `g ↦ g • x₀` onto `M`, with stabilizer the coadjoint stabilizer `G_ν`, which pulls `σ`
back to the left-invariant Kirillov form `κ_ν` of `ν` (`Module.Dual.leftInvariantKirillovForm`),
and that the coadjoint orbit `G ⧸ G_ν` and `M` have the same dimension. Then `[g] ↦ g • x₀` is a
diffeomorphism `G ⧸ G_ν ≃ M` (`Module.Dual.coadjointOrbitDiffeomorph`), equivariant and pulling
`σ` back to the Kirillov–Kostant–Souriau form `ω_ν` (`Module.Dual.coadjointOrbitForm`). It pulls
`σ` back to `ω_ν` because `ω_ν` is the unique form pulling back to `κ_ν` along `G → G ⧸ G_ν`
(`Module.Dual.eq_coadjointOrbitForm_iff`); its differentials are injective because `ω_ν` is
nondegenerate (`TauCeti.SmoothTwoForm.injective_mfderiv_of_isNondegenerate_mpullback`), so in
equal dimensions it is a local diffeomorphism by the inverse function theorem. Instead of computing
the dimension of `G ⧸ G_ν`, it suffices that the differential of the orbit map is onto at a single
point (`Module.Dual.finrank_quotientModelSpace_eq_of_surjective_mfderiv`). The coadjoint orbits of
`SO(3)` as spheres (`TauCeti.coadjointOrbitSphereDiffeomorph`) are an instance.

**Hamiltonian spaces.** Let a real Lie group `G` act smoothly on a manifold `M` carrying a
two-form `σ`, with a coadjoint-equivariant moment map `μ : M → 𝔤*`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`).
Fix `x ∈ M` and put `ν = μ x`.

**The orbit map pulls `σ` back to the Kirillov form.** The orbit map `g ↦ g • x` pulls `σ` back to
the left-invariant Kirillov form of `ν` on `G`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_smul_const_eq_leftInvariantKirillovForm`).
On the right-invariant vector fields `ξ^R, η^R` at `g`, which the orbit map carries to the
fundamental vector fields `ξ_M, η_M` at `g • x`, both forms take the value
`μ(g • x) ⁅ξ, η⁆ = (Ad*_g ν) ⁅ξ, η⁆`: the pullback of `σ` because the moment cocycle of an
equivariant moment map vanishes, and the Kirillov form because `g ↦ Ad*_g ν` is an equivariant
moment map of it.

**The orbit is the coadjoint orbit.** Suppose now that `μ` is injective. Then the coadjoint
stabilizer `G_ν` of `ν` is the stabilizer of `x`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.stabilizer_coadjointRepresentation_eq`), so the
orbit map descends to an injective map `[g] ↦ g • x` from the homogeneous coadjoint orbit
`G ⧸ G_ν` of `TauCeti.Geometry.Symplectic.Coadjoint.Orbit` to `M`. It pulls `σ` back to the
Kirillov–Kostant–Souriau form `ω_ν`, the unique form pulling back to the Kirillov form on `G`. As
`ω_ν` is nondegenerate, the differentials of the descended map are injective; no nondegeneracy of
`σ` is assumed. If moreover the fundamental vector fields span the tangent space at `x`, the
differential at the base coset is also surjective, so `G ⧸ G_ν` and `M` have the same dimension,
and the descended map is a local diffeomorphism. If finally `G` acts transitively on `M`, it is a
diffeomorphism

`G ⧸ G_ν ≃ M`,  `[g] ↦ g • x`

(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.coadjointOrbitDiffeomorph`), which is a
symplectomorphism from `(G ⧸ G_ν, ω_ν)` to `(M, σ)`
(`SmoothTwoForm.IsEquivariantMomentMap.mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm`),
is equivariant, and carries the orbit map `[g] ↦ Ad*_g ν` of the coadjoint orbit to `μ`. This is
the sense in which a homogeneous Hamiltonian `G`-space whose moment map is injective is a coadjoint
orbit with its KKS form. It is an instance of the general construction above. The model example is
complex projective space under `U(n + 1)`
(`TauCeti.ComplexProjectiveSpace.coadjointOrbitDiffeomorph`).

## Main definitions

* `Module.Dual.coadjointOrbitDiffeomorph`: the diffeomorphism `[g] ↦ g • x₀` from the coadjoint
  orbit `G ⧸ G_ν` onto `M`, under the stabilizer, form, transitivity and dimension hypotheses.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.coadjointOrbitDiffeomorph`: the diffeomorphism
  `[g] ↦ g • x` from the coadjoint orbit of `μ x` onto `M`.

## Main results

* `Module.Dual.finrank_quotientModelSpace_eq_of_surjective_mfderiv`: a surjective differential of
  the orbit map at one point gives the dimension count.
* `Module.Dual.coadjointOrbitDiffeomorph_mk`, `Module.Dual.coadjointOrbitDiffeomorph_symm_smul`,
  `Module.Dual.coadjointOrbitDiffeomorph_smul`: the values `[g] ↦ g • x₀` of the general
  diffeomorphism, its inverse and its equivariance.
* `Module.Dual.mpullback_coadjointOrbitDiffeomorph`: it pulls `σ` back to the KKS form.

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_smul_const_eq_leftInvariantKirillovForm`:
  the orbit map of `x` pulls `σ` back to the left-invariant Kirillov form of `μ x`.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.stabilizer_coadjointRepresentation_eq`: for an
  injective moment map, the coadjoint stabilizer of `μ x` is the stabilizer of `x`.
* `SmoothTwoForm.IsEquivariantMomentMap.mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm`:
  the diffeomorphism pulls `σ` back to the Kirillov–Kostant–Souriau form.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.apply_coadjointOrbitDiffeomorph`: it intertwines
  the orbit map of the coadjoint orbit with `μ`.

## References

* B. Kostant, *Quantization and unitary representations*, Lecture Notes in Mathematics 170,
  Springer, 1970 (homogeneous Hamiltonian spaces cover coadjoint orbits).
* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Chapter 1, Section 1.2 (coadjoint orbits and the Kirillov–Kostant–Souriau form).
-/

public section

noncomputable section

open Function Module Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The general construction -/

namespace Module.Dual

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

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### The orbit map and the Kirillov form -/

/-- **The orbit map pulls `σ` back to the Kirillov form.** For a coadjoint-equivariant moment map
`μ`, the orbit map `g ↦ g • x` pulls `σ` back to the left-invariant Kirillov form of `μ x`. On the
right-invariant vector fields generated by `ξ, η` at `g`, both forms take the value
`μ(g • x) ⁅ξ, η⁆`. -/
theorem mpullback_smul_const_eq_leftInvariantKirillovForm [I.Boundaryless]
    (h : σ.IsEquivariantMomentMap μ) (x : M) :
    SmoothForm.mpullback (fun g : G ↦ g • x) (ContMDiffSMul.contMDiff_smul_const x) σ =
      (μ x).leftInvariantKirillovForm := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine SmoothBundleForm.ext_eval₂ fun g v w ↦ ?_
  -- Write `v` and `w` as the right-invariant vector fields of `ξ` and `η` at `g`.
  obtain ⟨ξ, rfl⟩ := (bijective_mulRightInvariantVectorField (I := I) g).2 v
  obtain ⟨η, rfl⟩ := (bijective_mulRightInvariantVectorField (I := I) g).2 w
  dsimp only
  -- The Kirillov form side: `g ↦ Ad*_g (μ x)` is an equivariant moment map of it.
  have hK := SmoothTwoForm.momentCocycle_eq_zero_iff.1
    ((μ x).isEquivariantMomentMap_leftInvariantKirillovForm.momentCocycle_eq_zero g) ξ η
  simp only [InfinitesimalAction.fundamental_apply,
    fundamentalVectorField_eq_mulRightInvariantVectorField] at hK
  -- The `σ` side: the orbit map carries the generators to fundamental vector fields at `g • x`.
  rw [SmoothForm.eval₂_mpullback, mfderiv_smul_mulRightInvariantVectorField,
    mfderiv_smul_mulRightInvariantVectorField, hK, ← h.apply_smul]
  simpa only [InfinitesimalAction.fundamental_apply] using
    SmoothTwoForm.momentCocycle_eq_zero_iff.1 (h.momentCocycle_eq_zero (g • x)) ξ η

/-! ### Stabilizers -/

/-- **For an injective moment map, the coadjoint stabilizer of `μ x` is the stabilizer of `x`.**
An element fixing `x` fixes `μ x` by equivariance, and conversely an element fixing `μ x` sends
`x` to a point with the same value of `μ`. -/
theorem stabilizer_coadjointRepresentation_eq (h : σ.IsEquivariantMomentMap μ)
    (hμ : Injective μ) (x : M) :
    (coadjointRepresentation ℝ I G).stabilizer (μ x) = MulAction.stabilizer G x := by
  refine le_antisymm (fun g hg ↦ ?_) (h.stabilizer_le_stabilizer_coadjointRepresentation x)
  rw [Representation.mem_stabilizer, ← h.apply_smul] at hg
  exact MulAction.mem_stabilizer_iff.2 (hμ hg)

/-! ### The diffeomorphism -/

variable (h : σ.IsEquivariantMomentMap μ) (hμ : Injective μ) (x : M) [I.Boundaryless]
  (hx : (InfinitesimalAction.fundamental I G I' M).orbitTangent x = ⊤)

include h hμ hx in
/-- The coadjoint orbit has the dimension of `M` when the fundamental vector fields span the
tangent space at `x`: they are the images of the differential of the orbit map at `1`. -/
private theorem finrank_quotientModelSpace_eq :
    finrank ℝ (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer (μ x))) =
      finrank ℝ E' :=
  (μ x).finrank_quotientModelSpace_eq_of_surjective_mfderiv (ContMDiffSMul.contMDiff_smul_const x)
    (h.stabilizer_coadjointRepresentation_eq hμ x)
    (h.mpullback_smul_const_eq_leftInvariantKirillovForm x) (g := 1) fun v ↦ by
      obtain ⟨ξ, hξ⟩ := ((InfinitesimalAction.fundamental I G I' M).mem_orbitTangent_iff x
        (v := v)).1 (hx ▸ Submodule.mem_top)
      exact ⟨ξ, by rw [← hξ, InfinitesimalAction.fundamental_apply, fundamentalVectorField_apply]⟩

variable [FiniteDimensional ℝ E'] [MulAction.IsPretransitive G M]

/-- **A homogeneous Hamiltonian space with injective moment map is a coadjoint orbit.** Let `G` act
transitively on `M` with a coadjoint-equivariant moment map `μ` of `σ` which is injective, and let
the fundamental vector fields span the tangent space at `x`. Then `[g] ↦ g • x` is a
diffeomorphism from the homogeneous coadjoint orbit `G ⧸ G_ν` of `ν = μ x` onto `M`. It pulls `σ`
back to the Kirillov–Kostant–Souriau form
(`SmoothTwoForm.IsEquivariantMomentMap.mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm`),
and the orbit map `[g] ↦ Ad*_g ν` becomes `μ`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.apply_coadjointOrbitDiffeomorph`). It is the
instance `Module.Dual.coadjointOrbitDiffeomorph` of the general construction. -/
def coadjointOrbitDiffeomorph :
    Diffeomorph
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer (μ x))) I'
      (G ⧸ (coadjointRepresentation ℝ I G).stabilizer (μ x)) M ∞ :=
  (μ x).coadjointOrbitDiffeomorph (ContMDiffSMul.contMDiff_smul_const x)
    (h.stabilizer_coadjointRepresentation_eq hμ x)
    (h.mpullback_smul_const_eq_leftInvariantKirillovForm x) (MulAction.surjective_smul G x)
    (finrank_quotientModelSpace_eq h hμ x hx)

/-- The diffeomorphism sends the coset of `g` to `g • x`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_mk (g : G) : h.coadjointOrbitDiffeomorph hμ x hx g = g • x :=
  Dual.coadjointOrbitDiffeomorph_mk _ _ _ _ _ _ g

/-- The inverse of the diffeomorphism sends `g • x` to the coset of `g`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_symm_smul (g : G) :
    (h.coadjointOrbitDiffeomorph hμ x hx).symm (g • x) = g :=
  Dual.coadjointOrbitDiffeomorph_symm_smul _ _ _ _ _ _ g

/-- The diffeomorphism is equivariant: it sends `k • y` to `k • Φ y`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_smul (k : G)
    (y : G ⧸ (coadjointRepresentation ℝ I G).stabilizer (μ x)) :
    h.coadjointOrbitDiffeomorph hμ x hx (k • y) = k • h.coadjointOrbitDiffeomorph hμ x hx y :=
  Dual.coadjointOrbitDiffeomorph_smul _ _ _ _ _ _ k y

/-- **The diffeomorphism intertwines the orbit map with the moment map.** The point `y` of the
coadjoint orbit of `ν = μ x`, which is the covector `Ad*_g ν` for `y = [g]`, is the value of `μ`
at its image in `M`. -/
theorem apply_coadjointOrbitDiffeomorph
    (y : G ⧸ (coadjointRepresentation ℝ I G).stabilizer (μ x)) :
    μ (h.coadjointOrbitDiffeomorph hμ x hx y) =
      (coadjointRepresentation ℝ I G).orbitMap (μ x) y := by
  induction y using QuotientGroup.induction_on with | H g =>
  rw [coadjointOrbitDiffeomorph_mk, Representation.orbitMap_mk, h.apply_smul]

/-- **The diffeomorphism is a symplectomorphism.** It pulls `σ` back to the
Kirillov–Kostant–Souriau form of `μ x`. -/
theorem mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm :
    SmoothForm.mpullback (h.coadjointOrbitDiffeomorph hμ x hx)
        (h.coadjointOrbitDiffeomorph hμ x hx).contMDiff σ =
      (μ x).coadjointOrbitForm :=
  Dual.mpullback_coadjointOrbitDiffeomorph _ _ _ _ _ _

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
