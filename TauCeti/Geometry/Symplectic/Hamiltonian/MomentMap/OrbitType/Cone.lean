/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.OrbitPreimage
public import TauCeti.Topology.Algebra.GroupAction.OpenCone

/-!
# The reduced space of a linear symplectic representation is a cone

Let a compact Lie group `K` act linearly by symplectomorphisms on a finite-dimensional real
symplectic vector space `(V, ω)`, with quadratic moment map `μ(v)(ξ) = ½ ω(ξ_V v, v)`
(`TauCeti.SymplecticForm.linearActionMomentMap`). This is the local model of singular symplectic
reduction at a point of the zero level: by the Marle–Guillemin–Sternberg normal form, a
neighbourhood of an orbit in a singular reduced space is modelled on the reduced space
`μ⁻¹(0) / K` of the symplectic slice representation.

The zero level `μ⁻¹(0)` is the preimage `orbitPreimageSubMulAction 0` of the coadjoint orbit of `0`
(`TauCeti.SymplecticForm.mem_orbitPreimageSubMulAction_zero_iff_linearActionMomentMap_eq_zero`).
It is closed
(`TauCeti.SymplecticForm.isClosed_orbitPreimageSubMulAction_zero_linearActionMomentMap`) and, as
`μ` is homogeneous of degree two, it is a cone: it is preserved by the real dilations.
The largest norm along an orbit, `‖v‖_K = sup_k ‖k • v‖` (`MulAction.orbitSupNorm`), is a cone
gauge on it (`TauCeti.SymplecticForm.isConeGauge_orbitSupNorm_linearActionZeroLevel`), with
compact link `L = {v ∈ μ⁻¹(0) | ‖v‖_K = 1}`. Hence **the reduced space is the open cone over the
orbit space of the link**:

`μ⁻¹(0) / K ≃ₜ C(L / K)`, `[t • x] ↦ (t, [x])`

(`TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphOpenCone`), the orbit of `0` going to the
apex, and `L / K` is compact
(`TauCeti.SymplecticForm.compactSpace_orbitRelQuotient_linearActionZeroLevelLink`). This is the
conical structure in the definition of a stratified space: in the local model, the reduced space
is the open cone over a compact space. The reduced space here is the orbit space of
`orbitPreimageSubMulAction 0`, the preimage of the coadjoint orbit of `0`.

When `0` is the only point of the zero level, as for the circle acting on `ℂ²` with weights `1`
and `1`, the link is empty and the reduced space is a point, the open cone on the empty space
(`TauCeti.OpenCone.instUniqueOfIsEmpty`).

## Main results

* `TauCeti.SymplecticForm.isConeGauge_orbitSupNorm_linearActionZeroLevel`: the largest norm along
  orbits is a cone gauge on the zero level, for a compact group.
* `TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphOpenCone`: the reduced space is the open
  cone over the orbit space of the link.

## References

* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. 134
  (1991), 375–422, Section 1 (cone-like stratified spaces) and Section 2 (the local model).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Theorem 15.
-/

public section

noncomputable section

open MulAction Set
open scoped Manifold

namespace TauCeti

namespace SymplecticForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I (⊤ : ℕ∞) K]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) (⊤ : ℕ∞) K V]
  {ω : SymplecticForm V}

omit [FiniteDimensional ℝ E] [LieGroup I (⊤ : ℕ∞) K] [FiniteDimensional ℝ V]
  [SMulCommClass K ℝ V] in
include I in
variable (I K V) in
/-- A smooth action is continuous. This is the instance the cone results below need; it cannot be
a local instance, as the model `I` is not determined by `ContinuousSMul K V`. -/
private theorem continuousSMul_of_contMDiffSMul : ContinuousSMul K V :=
  ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (⊤ : ℕ∞)

variable (hω : ∀ (k : K) (u w : V), ω (k • u) (k • w) = ω u w)

include hω in
variable (I) in
/-- A vector lies in the preimage of the coadjoint orbit of `0` exactly when the quadratic moment
map vanishes there. -/
theorem mem_orbitPreimageSubMulAction_zero_iff_linearActionMomentMap_eq_zero {v : V} :
    v ∈ (ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction 0 ↔
      linearActionMomentMap I K ω v = 0 := by
  rw [SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction]
  simp only [map_zero]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨1, h.symm⟩⟩

include hω in
variable (I) in
/-- The preimage of the coadjoint orbit of `0` under the quadratic moment map, the zero level
`μ⁻¹(0)`, is closed in `V`. -/
theorem isClosed_orbitPreimageSubMulAction_zero_linearActionMomentMap :
    IsClosed ((ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction
      0 : Set V) := by
  convert isClosed_setOf_linearActionMomentMap_eq_zero I K ω using 1
  ext v
  exact mem_orbitPreimageSubMulAction_zero_iff_linearActionMomentMap_eq_zero I hω

variable [CompactSpace K]

variable (I) in
/-- **The largest norm along orbits is a cone gauge on the zero level.** For a compact group,
the zero level `μ⁻¹(0)` of the quadratic moment map is a closed cone, since `μ` is homogeneous of
degree two, and `‖v‖_K = sup_k ‖k • v‖` is a cone gauge on it. -/
theorem isConeGauge_orbitSupNorm_linearActionZeroLevel :
    ((ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction
      0).IsConeGauge (orbitSupNorm K) :=
  haveI := continuousSMul_of_contMDiffSMul I K V
  have hmem {v : V} :=
    mem_orbitPreimageSubMulAction_zero_iff_linearActionMomentMap_eq_zero I hω (v := v)
  SubMulAction.isConeGauge_orbitSupNorm (hmem.2 (linearActionMomentMap_zero ω))
    fun t _ v hv ↦ hmem.2 (by rw [linearActionMomentMap_real_smul, hmem.1 hv, smul_zero])

variable (I) in
/-- **The orbit space of the link is compact.** The link
`L = {v ∈ μ⁻¹(0) | sup_k ‖k • v‖ = 1}` of the zero level is compact, hence so is `L / K`. -/
theorem compactSpace_orbitRelQuotient_linearActionZeroLevelLink :
    CompactSpace (orbitRel.Quotient K (isConeGauge_orbitSupNorm_linearActionZeroLevel I hω).link) :=
  (isConeGauge_orbitSupNorm_linearActionZeroLevel I hω).compactSpace_orbitRelQuotient_link
    (isClosed_orbitPreimageSubMulAction_zero_linearActionMomentMap I hω)

variable (I) in
/-- **The reduced space of a linear symplectic representation of a compact group is the open cone
over the orbit space of its link.** With `L = {v ∈ μ⁻¹(0) | sup_k ‖k • v‖ = 1}`, the reduced space
`μ⁻¹(0) / K` is homeomorphic to the open cone `C(L / K)`, by `[t • x] ↦ (t, [x])`; the orbit of
`0` goes to the apex. -/
def linearActionZeroLevelHomeomorphOpenCone :
    orbitRel.Quotient K
        ((ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction
          0) ≃ₜ
      OpenCone (orbitRel.Quotient K (isConeGauge_orbitSupNorm_linearActionZeroLevel I hω).link) :=
  haveI := continuousSMul_of_contMDiffSMul I K V
  (isConeGauge_orbitSupNorm_linearActionZeroLevel I hω).orbitRelQuotientHomeomorphOpenCone
    (isClosed_orbitPreimageSubMulAction_zero_linearActionMomentMap I hω)

variable (I) in
/-- The inverse homeomorphism sends `(t, [x])` to `[t • x]`. -/
@[simp]
theorem linearActionZeroLevelHomeomorphOpenCone_symm_mk
    (x : (isConeGauge_orbitSupNorm_linearActionZeroLevel I hω).link) (t : NNReal) :
    (linearActionZeroLevelHomeomorphOpenCone I hω).symm (OpenCone.mk (Quotient.mk _ x) t) =
      Quotient.mk _ ⟨(t : ℝ) • (x : V),
        (isConeGauge_orbitSupNorm_linearActionZeroLevel I hω).nnreal_smul_mem t
          ((isConeGauge_orbitSupNorm_linearActionZeroLevel I hω).mem_link.1 x.property).1⟩ :=
  haveI := continuousSMul_of_contMDiffSMul I K V
  SubMulAction.IsConeGauge.orbitRelQuotientHomeomorphOpenCone_symm_mk _ _ x t

variable (I) in
/-- The inverse homeomorphism sends the apex to the orbit of `0`. -/
@[simp]
theorem linearActionZeroLevelHomeomorphOpenCone_symm_apex :
    (linearActionZeroLevelHomeomorphOpenCone I hω).symm (OpenCone.apex _) =
      Quotient.mk _ ⟨0, (isConeGauge_orbitSupNorm_linearActionZeroLevel I hω).zero_mem⟩ :=
  haveI := continuousSMul_of_contMDiffSMul I K V
  SubMulAction.IsConeGauge.orbitRelQuotientHomeomorphOpenCone_symm_apex _ _

variable (I) in
/-- The homeomorphism sends `[t • x]` to `(t, [x])`. -/
@[simp]
theorem linearActionZeroLevelHomeomorphOpenCone_mk_smul
    (x : (isConeGauge_orbitSupNorm_linearActionZeroLevel I hω).link) (t : NNReal)
    (hx : (t : ℝ) • (x : V) ∈
      (ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction 0) :
    linearActionZeroLevelHomeomorphOpenCone I hω (Quotient.mk _ ⟨(t : ℝ) • (x : V), hx⟩) =
      OpenCone.mk (Quotient.mk _ x) t := by
  rw [← linearActionZeroLevelHomeomorphOpenCone_symm_mk I hω x t, Homeomorph.apply_symm_apply]

variable (I) in
/-- The homeomorphism sends the orbit of `0` to the apex. -/
@[simp]
theorem linearActionZeroLevelHomeomorphOpenCone_mk_zero :
    linearActionZeroLevelHomeomorphOpenCone I hω
        (Quotient.mk _ ⟨0, (isConeGauge_orbitSupNorm_linearActionZeroLevel I hω).zero_mem⟩) =
      OpenCone.apex _ := by
  rw [← linearActionZeroLevelHomeomorphOpenCone_symm_apex I hω, Homeomorph.apply_symm_apply]

end SymplecticForm

end TauCeti
