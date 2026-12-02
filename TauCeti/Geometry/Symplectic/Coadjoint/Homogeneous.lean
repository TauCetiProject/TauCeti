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

/-!
# Homogeneous Hamiltonian spaces with injective moment map are coadjoint orbits

Let a real Lie group `G` act smoothly on a manifold `M` carrying a two-form `σ`, with a
coadjoint-equivariant moment map `μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`).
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
orbit with its KKS form. The model examples are the spheres of `SO(3)` and the complex projective
spaces of `U(n + 1)`.

## Main definitions

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.coadjointOrbitDiffeomorph`: the diffeomorphism
  `[g] ↦ g • x` from the coadjoint orbit of `μ x` onto `M`.

## Main results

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
  Chapter 1 (coadjoint orbits and the Kirillov–Kostant–Souriau form).
-/

public section

noncomputable section

open Function Module Manifold TauCeti.Lie
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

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

/-! ### The descended orbit map -/

variable (h : σ.IsEquivariantMomentMap μ) (hμ : Injective μ) (x : M)

/-- The orbit map `[g] ↦ g • x` on the coadjoint orbit `G ⧸ G_ν` of `ν = μ x`. It is well
defined because `G_ν` fixes `x`. -/
private def orbitMap : G ⧸ (coadjointRepresentation ℝ I G).stabilizer (μ x) → M :=
  Quotient.lift (s := QuotientGroup.leftRel _) (fun g : G ↦ g • x) fun g k hgk ↦ by
    have hx : (g⁻¹ * k) • x = x := MulAction.mem_stabilizer_iff.1
      ((h.stabilizer_coadjointRepresentation_eq hμ x).le (QuotientGroup.leftRel_apply.1 hgk))
    calc g • x = g • (g⁻¹ * k) • x := by rw [hx]
      _ = k • x := by rw [← mul_smul, mul_inv_cancel_left]

private theorem orbitMap_mk (g : G) : orbitMap h hμ x g = g • x :=
  (rfl)

private theorem orbitMap_comp_mk : orbitMap h hμ x ∘ QuotientGroup.mk = fun g : G ↦ g • x :=
  (rfl)

private theorem injective_orbitMap : Injective (orbitMap h hμ x) := fun y z hyz ↦ by
  induction y using QuotientGroup.induction_on with | H g =>
  induction z using QuotientGroup.induction_on with | H k =>
  rw [orbitMap_mk, orbitMap_mk] at hyz
  refine QuotientGroup.eq.2 ((h.stabilizer_coadjointRepresentation_eq hμ x).ge ?_)
  rw [MulAction.mem_stabilizer_iff, mul_smul, ← hyz, inv_smul_smul]

variable [I.Boundaryless]

private theorem contMDiff_orbitMap :
    ContMDiff 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer (μ x)))
      I' ∞ (orbitMap h hμ x) :=
  ((Dual.isSubmersion_quotientMk_stabilizer_coadjointRepresentation (μ x)).contMDiff_comp_iff
    QuotientGroup.mk_surjective le_rfl).1 (ContMDiffSMul.contMDiff_smul_const x)

private theorem mpullback_orbitMap :
    SmoothForm.mpullback (orbitMap h hμ x) (contMDiff_orbitMap h hμ x) σ =
      (μ x).coadjointOrbitForm := by
  have hπ := (Dual.isSubmersion_quotientMk_stabilizer_coadjointRepresentation (μ x)).contMDiff
  rw [Dual.eq_coadjointOrbitForm_iff _ hπ, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ (ContMDiffSMul.contMDiff_smul_const x) (orbitMap_comp_mk h hμ x),
    h.mpullback_smul_const_eq_leftInvariantKirillovForm]

/-- The differentials of the descended orbit map are injective: it pulls `σ` back to the
nondegenerate KKS form, so a vector in the kernel of a differential pairs to zero with every
vector. -/
private theorem injective_mfderiv_orbitMap
    (y : G ⧸ (coadjointRepresentation ℝ I G).stabilizer (μ x)) :
    Injective (mfderiv
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer (μ x))) I'
      (orbitMap h hμ x) y) := by
  have hnd := (Dual.isSymplectic_coadjointOrbitForm (μ x)).isNondegenerate
  rw [← mpullback_orbitMap h hμ x] at hnd
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦
    SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 hnd y v fun w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, hv, ← SmoothForm.bilinFormAt_apply, map_zero,
    LinearMap.zero_apply]

variable (hx : (InfinitesimalAction.fundamental I G I' M).orbitTangent x = ⊤)

include h hμ hx in
/-- The coadjoint orbit has the dimension of `M` when the fundamental vector fields span the
tangent space at `x`: the differential of the descended orbit map at the base coset is then
injective and surjective. -/
private theorem finrank_quotientModelSpace_eq :
    finrank ℝ (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer (μ x))) =
      finrank ℝ E' := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hπ := (Dual.isSubmersion_quotientMk_stabilizer_coadjointRepresentation (μ x)).contMDiff
  have hd : MDifferentiableAt
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer (μ x))) I'
      (orbitMap h hμ x) ((1 : G) : G ⧸ (coadjointRepresentation ℝ I G).stabilizer (μ x)) :=
    (contMDiff_orbitMap h hμ x).mdifferentiableAt (by simp)
  -- The differential at `[1]` hits every generator `ξ_M(x)`, the image of `ξ` under the orbit map.
  have hsurj : Surjective (mfderiv
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer (μ x))) I'
      (orbitMap h hμ x) ((1 : G) : G ⧸ (coadjointRepresentation ℝ I G).stabilizer (μ x))) := by
    intro v
    obtain ⟨ξ, hξ⟩ := ((InfinitesimalAction.fundamental I G I' M).mem_orbitTangent_iff x (v := v)).1
      (hx ▸ Submodule.mem_top)
    refine ⟨mfderiv I _ QuotientGroup.mk 1 ξ, ?_⟩
    rw [← mfderiv_comp_apply_of_eq (1 : G) hd (hπ.mdifferentiableAt (x := 1) (by simp)) rfl,
      orbitMap_comp_mk, ← hξ, InfinitesimalAction.fundamental_apply, fundamentalVectorField_apply]
  exact (LinearEquiv.ofBijective _ ⟨injective_mfderiv_orbitMap h hμ x _, hsurj⟩).finrank_eq

variable [FiniteDimensional ℝ E']

include h hμ hx in
private theorem isLocalDiffeomorph_orbitMap :
    IsLocalDiffeomorph
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer (μ x))) I' ∞
      (orbitMap h hμ x) := fun y ↦
  isLocalDiffeomorphAt_of_injective_mfderiv (s := Set.univ)
    (contMDiff_orbitMap h hμ x).contMDiffOn isOpen_univ (Set.mem_univ y)
    BoundarylessManifold.isInteriorPoint (by simp) (injective_mfderiv_orbitMap h hμ x y)
    (finrank_quotientModelSpace_eq h hμ x hx)

/-! ### The diffeomorphism -/

variable [MulAction.IsPretransitive G M]

/-- **A homogeneous Hamiltonian space with injective moment map is a coadjoint orbit.** Let `G` act
transitively on `M` with a coadjoint-equivariant moment map `μ` of `σ` which is injective, and let
the fundamental vector fields span the tangent space at `x`. Then `[g] ↦ g • x` is a
diffeomorphism from the homogeneous coadjoint orbit `G ⧸ G_ν` of `ν = μ x` onto `M`. It pulls `σ`
back to the Kirillov–Kostant–Souriau form
(`SmoothTwoForm.IsEquivariantMomentMap.mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm`),
and the orbit map `[g] ↦ Ad*_g ν` becomes `μ`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.apply_coadjointOrbitDiffeomorph`). -/
def coadjointOrbitDiffeomorph :
    Diffeomorph
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer (μ x))) I'
      (G ⧸ (coadjointRepresentation ℝ I G).stabilizer (μ x)) M ∞ :=
  (isLocalDiffeomorph_orbitMap h hμ x hx).diffeomorphOfBijective
    ⟨injective_orbitMap h hμ x, fun y ↦ by
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
      exact ⟨g, orbitMap_mk h hμ x g⟩⟩

private theorem coe_coadjointOrbitDiffeomorph :
    ⇑(h.coadjointOrbitDiffeomorph hμ x hx) = orbitMap h hμ x :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

/-- The diffeomorphism sends the coset of `g` to `g • x`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_mk (g : G) : h.coadjointOrbitDiffeomorph hμ x hx g = g • x := by
  rw [coe_coadjointOrbitDiffeomorph, orbitMap_mk]

/-- The inverse of the diffeomorphism sends `g • x` to the coset of `g`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_symm_smul (g : G) :
    (h.coadjointOrbitDiffeomorph hμ x hx).symm (g • x) = g := by
  rw [← coadjointOrbitDiffeomorph_mk h hμ x hx g, Diffeomorph.symm_apply_apply]

/-- The diffeomorphism is equivariant: it sends `k • y` to `k • Φ y`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_smul (k : G)
    (y : G ⧸ (coadjointRepresentation ℝ I G).stabilizer (μ x)) :
    h.coadjointOrbitDiffeomorph hμ x hx (k • y) = k • h.coadjointOrbitDiffeomorph hμ x hx y := by
  induction y using QuotientGroup.induction_on with | H g =>
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, coadjointOrbitDiffeomorph_mk,
    coadjointOrbitDiffeomorph_mk, mul_smul]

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
      (μ x).coadjointOrbitForm := by
  rw [SmoothForm.mpullback_congr _ (contMDiff_orbitMap h hμ x)
    (coe_coadjointOrbitDiffeomorph h hμ x hx), mpullback_orbitMap]

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
