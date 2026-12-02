/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Orbit
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic

import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ShiftingForm

/-!
# Transitive Hamiltonian actions as coadjoint orbits

Let a Lie group `G`, with finite-dimensional boundaryless model, act smoothly and by
symplectomorphisms on a finite-dimensional manifold `(M, σ)`, with a coadjoint-equivariant moment
map `μ : M → 𝔤*`. Fix `x ∈ M` and let `ν = μ(x)`, with coadjoint stabilizer `G_ν`. Suppose that
`G` acts transitively on `M`, that `G_ν` fixes `x` (for instance because `μ` is injective), and
that the coadjoint orbit `G ⧸ G_ν` has the dimension of `M`. Then the map `[g] ↦ g • x` is a
diffeomorphism `G ⧸ G_ν ≃ M`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.coadjointOrbitDiffeomorph`) which pulls `σ` back to
the Kirillov–Kostant–Souriau form `ω_ν` of `TauCeti.Geometry.Symplectic.Coadjoint.Orbit`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_coadjointOrbitDiffeomorph`): `(M, σ)` is
the coadjoint orbit of `ν` as a symplectic manifold. The diffeomorphism is equivariant, and it
carries the orbit map `[g] ↦ Ad*_g ν` to the moment map.

**The proof.** The map is well defined because `G_ν` fixes `x`, and it is bijective because
`G_x ≤ G_ν` by equivariance and `G` acts transitively. On `G`, the orbit map `g ↦ g • x` pulls `σ`
back to the left-invariant Kirillov form of `ν`
(`TauCeti.SmoothTwoForm.IsMomentMap.mpullback_smul_const_eq_leftInvariantKirillovForm`), which is
the pullback of `ω_ν` along `G → G ⧸ G_ν`. Pullback along this surjective submersion is injective,
so the map on the quotient pulls `σ` back to `ω_ν`. Since `ω_ν` is nondegenerate, the differential
of that map is injective, so by the dimension count it is a local diffeomorphism, and a bijective
one is a diffeomorphism.

## Main definitions

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.coadjointOrbitDiffeomorph`: the diffeomorphism
  `[g] ↦ g • x` from the coadjoint orbit of `μ(x)` onto `M`.

## Main results

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.coadjointOrbitDiffeomorph_mk`,
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.coadjointOrbitDiffeomorph_symm_smul`,
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.coadjointOrbitDiffeomorph_smul`: its values
  `[g] ↦ g • x`, its inverse and its equivariance.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.apply_coadjointOrbitDiffeomorph`: it intertwines
  the orbit map `[g] ↦ Ad*_g ν` with the moment map.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_coadjointOrbitDiffeomorph`: it pulls `σ`
  back to the Kirillov–Kostant–Souriau form.

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2 (coadjoint orbits and the Kirillov–Kostant–Souriau form).
* B. Kostant, *Quantization and unitary representations*, Lectures in Modern Analysis and
  Applications III, Lecture Notes in Mathematics 170, Springer, 1970, 87–208 (homogeneous
  Hamiltonian spaces cover coadjoint orbits).
-/

public section

noncomputable section

open Function Module TauCeti.Lie
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsEquivariantMomentMap μ)
  (hG : ∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
  (x : M) (hstab : (coadjointRepresentation ℝ I G).stabilizer (μ x) ≤ MulAction.stabilizer G x)

/-- The coadjoint stabilizer of `μ(x)`. -/
local notation "Gμ" => Representation.stabilizer (coadjointRepresentation ℝ I G) (μ x)

/-! ### The orbit map of `x` on the coadjoint orbit -/

/-- The map `[g] ↦ g • x` on the coadjoint orbit of `μ(x)`, well defined because the stabilizer of
`μ(x)` fixes `x`. -/
private def orbitMap : G ⧸ Gμ → M :=
  Quotient.lift (s := QuotientGroup.leftRel _) (fun g ↦ g • x) fun g k hgk ↦ by
    rw [← mul_inv_cancel_left g k, mul_smul,
      MulAction.mem_stabilizer_iff.1 (hstab (QuotientGroup.leftRel_apply.1 hgk))]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace M] in
private theorem orbitMap_mk (g : G) : orbitMap x hstab (g : G ⧸ Gμ) = g • x :=
  (rfl)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace M] in
private theorem orbitMap_comp_mk : orbitMap x hstab ∘ QuotientGroup.mk = fun g : G ↦ g • x :=
  (rfl)

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] in
private theorem contMDiff_orbitMap :
    ContMDiff 𝓘(ℝ, Subgroup.QuotientModelSpace I Gμ) I' ∞ (orbitMap x hstab) :=
  ((Dual.isSubmersion_quotientMk_stabilizer_coadjointRepresentation _).contMDiff_comp_iff
    QuotientGroup.mk_surjective le_rfl).1 (ContMDiffSMul.contMDiff_smul_const x)

include h hG in
/-- The map `[g] ↦ g • x` pulls `σ` back to the Kirillov–Kostant–Souriau form, which is
characterized by its pullback to `G`, the left-invariant Kirillov form of `μ(x)`. -/
private theorem mpullback_orbitMap :
    SmoothForm.mpullback (orbitMap x hstab) (contMDiff_orbitMap x hstab) σ =
      (μ x).coadjointOrbitForm := by
  have hπ := (Dual.isSubmersion_quotientMk_stabilizer_coadjointRepresentation (μ x)).contMDiff
  rw [Dual.eq_coadjointOrbitForm_iff _ hπ, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ (ContMDiffSMul.contMDiff_smul_const x) (orbitMap_comp_mk x hstab)]
  exact IsMomentMap.mpullback_smul_const_eq_leftInvariantKirillovForm h.toIsMomentMap hG
    (h.momentCocycle_eq_zero x)

omit [I.Boundaryless] in
include h in
private theorem bijective_orbitMap [MulAction.IsPretransitive G M] :
    Bijective (orbitMap x hstab) := by
  refine ⟨fun y z hyz ↦ ?_, fun y ↦ ?_⟩
  · -- If `g • x = k • x`, then `g⁻¹ k` fixes `x`, hence `μ(x)`.
    induction y using QuotientGroup.induction_on with | H g =>
    induction z using QuotientGroup.induction_on with | H k =>
    rw [orbitMap_mk, orbitMap_mk] at hyz
    refine QuotientGroup.eq.2 (Representation.mem_stabilizer.2 ?_)
    rw [← h.apply_smul, mul_smul, ← hyz, ← mul_smul, inv_mul_cancel, one_smul]
  · -- `G` acts transitively on `M`.
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
    exact ⟨g, orbitMap_mk x hstab g⟩

include h hG in
/-- The differential of `[g] ↦ g • x` is injective, because the map pulls `σ` back to the
nondegenerate KKS form. -/
private theorem injective_mfderiv_orbitMap (y : G ⧸ Gμ) :
    Injective (mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I Gμ) I' (orbitMap x hstab) y) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦
    SmoothTwoForm.isNondegenerate_iff_separatingLeft.1
      (Dual.isSymplectic_coadjointOrbitForm (μ x)).isNondegenerate y v fun w ↦ ?_
  rw [← mpullback_orbitMap h hG x hstab, SmoothForm.eval₂_mpullback, hv,
    SmoothBundleForm.eval₂_zero_left]

include h hG in
private theorem isLocalDiffeomorph_orbitMap
    (hdim : finrank ℝ (Subgroup.QuotientModelSpace I Gμ) = finrank ℝ E') :
    IsLocalDiffeomorph 𝓘(ℝ, Subgroup.QuotientModelSpace I Gμ) I' ∞ (orbitMap x hstab) := fun y ↦
  isLocalDiffeomorphAt_of_injective_mfderiv (s := Set.univ)
    (contMDiff_orbitMap x hstab).contMDiffOn isOpen_univ (Set.mem_univ y)
    BoundarylessManifold.isInteriorPoint (by simp) (injective_mfderiv_orbitMap h hG x hstab y) hdim

/-! ### The diffeomorphism -/

variable [MulAction.IsPretransitive G M]

include h hG in
/-- **A transitive Hamiltonian action is a coadjoint orbit.** Let `G` act transitively and by
symplectomorphisms on `(M, σ)` with coadjoint-equivariant moment map `μ`, and let the coadjoint
stabilizer of `ν = μ(x)` fix `x`. If `G ⧸ G_ν` has the dimension of `M`, then `[g] ↦ g • x` is a
diffeomorphism from the homogeneous coadjoint orbit `G ⧸ G_ν` onto `M`. It pulls `σ` back to the
Kirillov–Kostant–Souriau form of `ν`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_coadjointOrbitDiffeomorph`), and the
orbit map `[g] ↦ Ad*_g ν` becomes the moment map
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.apply_coadjointOrbitDiffeomorph`). -/
def coadjointOrbitDiffeomorph
    (hdim : finrank ℝ (Subgroup.QuotientModelSpace I Gμ) = finrank ℝ E') :
    Diffeomorph 𝓘(ℝ, Subgroup.QuotientModelSpace I Gμ) I' (G ⧸ Gμ) M ∞ :=
  (isLocalDiffeomorph_orbitMap h hG x hstab hdim).diffeomorphOfBijective
    (bijective_orbitMap h x hstab)

private theorem coe_coadjointOrbitDiffeomorph
    (hdim : finrank ℝ (Subgroup.QuotientModelSpace I Gμ) = finrank ℝ E') :
    ⇑(h.coadjointOrbitDiffeomorph hG x hstab hdim) = orbitMap x hstab :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

/-- The diffeomorphism sends the coset of `g` to `g • x`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_mk
    (hdim : finrank ℝ (Subgroup.QuotientModelSpace I Gμ) = finrank ℝ E') (g : G) :
    h.coadjointOrbitDiffeomorph hG x hstab hdim g = g • x := by
  rw [coe_coadjointOrbitDiffeomorph, orbitMap_mk]

/-- The inverse of the diffeomorphism sends `g • x` to the coset of `g`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_symm_smul
    (hdim : finrank ℝ (Subgroup.QuotientModelSpace I Gμ) = finrank ℝ E') (g : G) :
    (h.coadjointOrbitDiffeomorph hG x hstab hdim).symm (g • x) = g := by
  rw [← h.coadjointOrbitDiffeomorph_mk hG x hstab hdim g, Diffeomorph.symm_apply_apply]

/-- The diffeomorphism is equivariant: it sends `k • y` to `k • Φ y`. -/
@[simp]
theorem coadjointOrbitDiffeomorph_smul
    (hdim : finrank ℝ (Subgroup.QuotientModelSpace I Gμ) = finrank ℝ E') (k : G) (y : G ⧸ Gμ) :
    h.coadjointOrbitDiffeomorph hG x hstab hdim (k • y) =
      k • h.coadjointOrbitDiffeomorph hG x hstab hdim y := by
  induction y using QuotientGroup.induction_on with | H g =>
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, coadjointOrbitDiffeomorph_mk,
    coadjointOrbitDiffeomorph_mk, mul_smul]

/-- **The diffeomorphism intertwines the orbit map with the moment map.** The point `y` of the
coadjoint orbit is the covector `μ(Φ y)` of its image `Φ y` in `M`: the orbit map `[g] ↦ Ad*_g ν`
becomes the moment map. -/
theorem apply_coadjointOrbitDiffeomorph
    (hdim : finrank ℝ (Subgroup.QuotientModelSpace I Gμ) = finrank ℝ E') (y : G ⧸ Gμ) :
    μ (h.coadjointOrbitDiffeomorph hG x hstab hdim y) =
      (coadjointRepresentation ℝ I G).orbitMap (μ x) y := by
  induction y using QuotientGroup.induction_on with | H g =>
  rw [Representation.orbitMap_mk, coadjointOrbitDiffeomorph_mk, h.apply_smul]

/-- **A transitive Hamiltonian action is a coadjoint orbit as a symplectic manifold.** The
diffeomorphism `[g] ↦ g • x` pulls `σ` back to the Kirillov–Kostant–Souriau form of `ν = μ(x)`:
it is a symplectomorphism `(G ⧸ G_ν, ω_ν) ≃ (M, σ)`. -/
theorem mpullback_coadjointOrbitDiffeomorph
    (hdim : finrank ℝ (Subgroup.QuotientModelSpace I Gμ) = finrank ℝ E') :
    SmoothForm.mpullback (I := 𝓘(ℝ, Subgroup.QuotientModelSpace I Gμ))
        (h.coadjointOrbitDiffeomorph hG x hstab hdim)
        (h.coadjointOrbitDiffeomorph hG x hstab hdim).contMDiff σ =
      (μ x).coadjointOrbitForm := by
  rw [SmoothForm.mpullback_congr _ (contMDiff_orbitMap x hstab)
    (coe_coadjointOrbitDiffeomorph h hG x hstab hdim), mpullback_orbitMap h hG x hstab]

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
