/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.OrbitPreimage
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Splitting
public import TauCeti.Topology.Algebra.GroupAction.OpenCone
import TauCeti.GroupTheory.GroupAction.Stabilizer.DistribMulAction
import TauCeti.GroupTheory.GroupAction.Stabilizer.GroupWithZero

/-!
# The reduced space of a linear symplectic representation is a cone

Let a compact Lie group `K` act linearly by symplectomorphisms on a finite-dimensional real
symplectic vector space `(V, ω)`, with quadratic moment map `μ(v)(ξ) = ½ ω(ξ_V v, v)`
(`TauCeti.SymplecticForm.linearActionMomentMap`). This is the local model of singular symplectic
reduction at a point of the zero level: by the Marle–Guillemin–Sternberg normal form, a
neighbourhood of an orbit in a singular reduced space is modelled on the reduced space
`μ⁻¹(0) / K` of the symplectic slice representation.

The zero level `μ⁻¹(0)` is the preimage `orbitPreimageSubMulAction 0` of the coadjoint orbit of `0`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero`). It is closed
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

**Splitting off the fixed vectors.** Suppose instead only that the fixed vectors `V^K` form a
symplectic subspace, as they do for compact `K`. Write `W = (V^K)^ω` and `Z_W = μ⁻¹(0) ∩ W` for the
zero level of the normal representation (`TauCeti.SymplecticForm.normalZeroLevel`). It is a closed
cone in `V` (`TauCeti.SymplecticForm.isClosed_normalZeroLevel`), so for every cone gauge `ρ` on it,
for instance the largest norm along orbits when `K` is compact
(`TauCeti.SymplecticForm.isConeGauge_orbitSupNorm_normalZeroLevel`), the orbit space `Z_W / K` is
the open cone over the orbit space of the link `L = {w ∈ Z_W | ρ w = 1}`, and `L / K` is compact
(`SubMulAction.IsConeGauge.compactSpace_orbitRelQuotient_link`). Together with the splitting
`μ⁻¹(0) / K ≃ₜ V^K × Z_W / K` (`TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphProd`) this
gives

`μ⁻¹(0) / K ≃ₜ V^K × C(L / K)`, `[u + t • x] ↦ (u, (t, [x]))`

(`TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphProdOpenCone`). A fixed vector `u` goes to
`(u, apex)` (`TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphProdOpenCone_mk_of_mem`), and
the orbit of `v` lies over the apex exactly when `v` is fixed by `K`
(`TauCeti.SymplecticForm.snd_linearActionZeroLevelHomeomorphProdOpenCone_mk_eq_apex_iff`). So the
most singular stratum `V^K` of the model is `V^K × {apex}`.

## Main definitions

* `TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphOpenCone`: the homeomorphism
  `μ⁻¹(0) / K ≃ₜ C(L / K)` for a compact group.
* `TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphProdOpenCone`: the homeomorphism
  `μ⁻¹(0) / K ≃ₜ V^K × C(L / K)` for a cone gauge on the zero level of the normal representation.

## Main results

* `TauCeti.SymplecticForm.isConeGauge_orbitSupNorm_linearActionZeroLevel`: the largest norm along
  orbits is a cone gauge on the zero level, for a compact group.
* `TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphOpenCone`: the reduced space is the open
  cone over the orbit space of the link.
* `TauCeti.SymplecticForm.isConeGauge_orbitSupNorm_normalZeroLevel`: the largest norm along orbits
  is a cone gauge on the zero level of the normal representation, for a compact group.
* `TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphProdOpenCone_mk_add_smul`,
  `TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphProdOpenCone_symm_mk`: the product
  homeomorphism on orbits, `[u + t • x] ↔ (u, (t, [x]))`.
* `TauCeti.SymplecticForm.fst_linearActionZeroLevelHomeomorphProdOpenCone_mk`: the `V^K`-component
  of the image of an arbitrary orbit `[v]` is the projection of `v` onto the fixed vectors.
* `TauCeti.SymplecticForm.snd_linearActionZeroLevelHomeomorphProdOpenCone_mk`: its cone component
  is the image under the cone homeomorphism of the orbit of the projection of `v` onto `W`.
* `TauCeti.SymplecticForm.snd_linearActionZeroLevelHomeomorphProdOpenCone_mk_eq_apex_iff`: the orbit
  of `v` lies over the apex exactly when `v` is a fixed vector.
* `exists_stabilizer_eq_map_conj_of_snd_linearActionZeroLevelHomeomorphProdOpenCone_mk_eq`, in the
  namespace `TauCeti.SymplecticForm`: off the apex, the stabilizer of `v` is conjugate to that of
  the point of the link under `[v]`.

## References

* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. 134
  (1991), 375–422, Section 1 (cone-like stratified spaces) and Section 2 (the local model).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Corollary 14 and Theorem 15.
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

variable (hω : ∀ (k : K) (u w : V), ω (k • u) (k • w) = ω u w)

include hω in
variable (I) in
/-- The preimage of the coadjoint orbit of `0` under the quadratic moment map, the zero level
`μ⁻¹(0)`, is closed in `V`. -/
theorem isClosed_orbitPreimageSubMulAction_zero_linearActionMomentMap :
    IsClosed ((ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction
      0 : Set V) := by
  convert isClosed_setOf_linearActionMomentMap_eq_zero I K ω using 1
  ext v
  exact SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero _

section Compact

variable [CompactSpace K]

variable (I) in
/-- **The largest norm along orbits is a cone gauge on the zero level.** For a compact group,
the zero level `μ⁻¹(0)` of the quadratic moment map is a closed cone, since `μ` is homogeneous of
degree two, and `‖v‖_K = sup_k ‖k • v‖` is a cone gauge on it. -/
theorem isConeGauge_orbitSupNorm_linearActionZeroLevel :
    ((ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction
      0).IsConeGauge (orbitSupNorm K) :=
  haveI := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (G := K) (M := V) (⊤ : ℕ∞)
  have hmem {v : V} :=
    (ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).mem_orbitPreimageSubMulAction_zero
      (x := v)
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
  haveI := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (G := K) (M := V) (⊤ : ℕ∞)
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
  haveI := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (G := K) (M := V) (⊤ : ℕ∞)
  SubMulAction.IsConeGauge.orbitRelQuotientHomeomorphOpenCone_symm_mk _ _ x t

variable (I) in
/-- The inverse homeomorphism sends the apex to the orbit of `0`. -/
@[simp]
theorem linearActionZeroLevelHomeomorphOpenCone_symm_apex :
    (linearActionZeroLevelHomeomorphOpenCone I hω).symm (OpenCone.apex _) =
      Quotient.mk _ ⟨0, (isConeGauge_orbitSupNorm_linearActionZeroLevel I hω).zero_mem⟩ :=
  haveI := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (G := K) (M := V) (⊤ : ℕ∞)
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

variable (I) in
/-- **The largest norm along orbits is a cone gauge on the zero level of the normal
representation**, for a compact group: this zero level contains `0` and is preserved by the real
dilations, since the moment map is homogeneous of degree two. -/
theorem isConeGauge_orbitSupNorm_normalZeroLevel :
    (normalZeroLevel I hω).IsConeGauge (orbitSupNorm K) :=
  haveI := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (G := K) (M := V) (⊤ : ℕ∞)
  SubMulAction.isConeGauge_orbitSupNorm (zero_mem_normalZeroLevel hω)
    fun t _ _ hv ↦ smul_mem_normalZeroLevel hω t hv

end Compact

/-! ### Splitting off the fixed vectors: a vector space times an open cone -/

section ProdOpenCone

variable (hfix : ω.IsSymplectic (Representation.ofDistribMulAction ℝ K V).invariants)
  {ρ : V → ℝ} (hρ : (normalZeroLevel I hω).IsConeGauge ρ)

variable (I) in
/-- **The reduced space of a linear symplectic representation is a vector space times an open
cone.** If the fixed vectors `V^K` form a symplectic subspace and `ρ` is a cone gauge on the zero
level `Z_W` of the normal representation, with link `L = {w ∈ Z_W | ρ w = 1}`, then
`μ⁻¹(0) / K ≃ₜ V^K × C(L / K)`, by `[u + t • x] ↦ (u, (t, [x]))` for `u ∈ V^K`, `x ∈ L` and
`t ≥ 0`. -/
def linearActionZeroLevelHomeomorphProdOpenCone :
    orbitRel.Quotient K
        ((ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction
          0) ≃ₜ
      (Representation.ofDistribMulAction ℝ K V).invariants ×
        OpenCone (orbitRel.Quotient K hρ.link) :=
  haveI := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (G := K) (M := V) (⊤ : ℕ∞)
  (linearActionZeroLevelHomeomorphProd I hω hfix).trans
    ((Homeomorph.refl _).prodCongr
      (hρ.orbitRelQuotientHomeomorphOpenCone (isClosed_normalZeroLevel I hω)))

/-- The homeomorphism is the splitting `μ⁻¹(0) / K ≃ₜ V^K × Z_W / K` followed by the cone
homeomorphism of `Z_W / K` on the second factor. -/
private theorem linearActionZeroLevelHomeomorphProdOpenCone_apply
    (q : orbitRel.Quotient K
      ((ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction 0)) :
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (G := K) (M := V) (⊤ : ℕ∞)
    linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ q =
      ((linearActionZeroLevelHomeomorphProd I hω hfix q).1,
        hρ.orbitRelQuotientHomeomorphOpenCone (isClosed_normalZeroLevel I hω)
          (linearActionZeroLevelHomeomorphProd I hω hfix q).2) :=
  rfl

/-- The inverse homeomorphism is the inverse of the splitting `μ⁻¹(0) / K ≃ₜ V^K × Z_W / K` after
the inverse of the cone homeomorphism of `Z_W / K`. -/
private theorem linearActionZeroLevelHomeomorphProdOpenCone_symm_apply
    (u : (Representation.ofDistribMulAction ℝ K V).invariants)
    (c : OpenCone (orbitRel.Quotient K hρ.link)) :
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (G := K) (M := V) (⊤ : ℕ∞)
    (linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ).symm (u, c) =
      (linearActionZeroLevelHomeomorphProd I hω hfix).symm
        (u, (hρ.orbitRelQuotientHomeomorphOpenCone (isClosed_normalZeroLevel I hω)).symm c) :=
  rfl

/-- The inverse homeomorphism sends `(u, (t, [x]))` to `[u + t • x]`. -/
@[simp]
theorem linearActionZeroLevelHomeomorphProdOpenCone_symm_mk
    (u : (Representation.ofDistribMulAction ℝ K V).invariants) (x : hρ.link) (t : NNReal)
    (h : linearActionMomentMap I K ω ((u : V) + (t : ℝ) • (x : V)) = 0) :
    (linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ).symm
        (u, OpenCone.mk (Quotient.mk _ x) t) =
      Quotient.mk _
        ⟨_, (SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero _).2 h⟩ := by
  have := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (G := K) (M := V) (⊤ : ℕ∞)
  rw [linearActionZeroLevelHomeomorphProdOpenCone_symm_apply,
    SubMulAction.IsConeGauge.orbitRelQuotientHomeomorphOpenCone_symm_mk]
  exact linearActionZeroLevelHomeomorphProd_symm_mk hω hfix u _ h

/-- The homeomorphism sends `[u + t • x]` to `(u, (t, [x]))`. -/
@[simp]
theorem linearActionZeroLevelHomeomorphProdOpenCone_mk_add_smul
    (u : (Representation.ofDistribMulAction ℝ K V).invariants) (x : hρ.link) (t : NNReal)
    (h : linearActionMomentMap I K ω ((u : V) + (t : ℝ) • (x : V)) = 0) :
    linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ
        (Quotient.mk _
          ⟨_, (SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero _).2 h⟩) =
      (u, OpenCone.mk (Quotient.mk _ x) t) := by
  rw [← linearActionZeroLevelHomeomorphProdOpenCone_symm_mk hω hfix hρ u x t h,
    Homeomorph.apply_symm_apply]

/-- The inverse homeomorphism sends `(u, apex)` to the orbit of the fixed vector `u`. -/
@[simp]
theorem linearActionZeroLevelHomeomorphProdOpenCone_symm_apex
    (u : (Representation.ofDistribMulAction ℝ K V).invariants) :
    (linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ).symm (u, OpenCone.apex _) =
      Quotient.mk _ ⟨u, mem_orbitPreimageSubMulAction_zero_of_mem_invariants I hω u.property⟩ := by
  have := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (G := K) (M := V) (⊤ : ℕ∞)
  have h : linearActionMomentMap I K ω ((u : V) + 0) = 0 := by
    simpa using (SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero _).1
      (mem_orbitPreimageSubMulAction_zero_of_mem_invariants I hω u.property)
  rw [linearActionZeroLevelHomeomorphProdOpenCone_symm_apply,
    SubMulAction.IsConeGauge.orbitRelQuotientHomeomorphOpenCone_symm_apex,
    linearActionZeroLevelHomeomorphProd_symm_mk hω hfix u _ h]
  exact congrArg (Quotient.mk _) (Subtype.ext (add_zero (u : V)))

/-- The homeomorphism sends the orbit of a fixed vector `v` to `(v, apex)`. -/
@[simp]
theorem linearActionZeroLevelHomeomorphProdOpenCone_mk_of_mem
    (v : (ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction 0)
    (hv : (v : V) ∈ (Representation.ofDistribMulAction ℝ K V).invariants) :
    linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ (Quotient.mk _ v) =
      (⟨v, hv⟩, OpenCone.apex _) := by
  rw [← linearActionZeroLevelHomeomorphProdOpenCone_symm_apex hω hfix hρ ⟨v, hv⟩,
    Homeomorph.apply_symm_apply]

/-- The `V^K`-component of the image of the orbit of `v` is the projection of `v` onto the fixed
vectors along their symplectic complement. -/
@[simp]
theorem fst_linearActionZeroLevelHomeomorphProdOpenCone_mk
    (v : (ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction 0) :
    (linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ (Quotient.mk _ v)).1 =
      (Representation.ofDistribMulAction ℝ K V).invariants.projectionOnto _ hfix.isCompl v := by
  rw [linearActionZeroLevelHomeomorphProdOpenCone_apply, Prod.fst,
    fst_linearActionZeroLevelHomeomorphProd_mk]

/-- The cone component of the image of the orbit of `v` is the image under the cone homeomorphism
of `Z_W / K` of the orbit of the projection of `v` onto `W = (V^K)^ω` along the fixed vectors. -/
@[simp]
theorem snd_linearActionZeroLevelHomeomorphProdOpenCone_mk
    (v : (ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction 0)
    (h : (ω.orthogonal (Representation.ofDistribMulAction ℝ K V).invariants).projection _
      hfix.isCompl.symm v ∈ normalZeroLevel I hω) :
    haveI := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (G := K) (M := V) (⊤ : ℕ∞)
    (linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ (Quotient.mk _ v)).2 =
      hρ.orbitRelQuotientHomeomorphOpenCone (isClosed_normalZeroLevel I hω)
        (Quotient.mk _ ⟨_, h⟩) := by
  rw [linearActionZeroLevelHomeomorphProdOpenCone_apply, Prod.snd,
    snd_linearActionZeroLevelHomeomorphProd_mk hω hfix v h]

/-- The homeomorphism sends the orbit of `0` to `(0, apex)`. -/
theorem linearActionZeroLevelHomeomorphProdOpenCone_mk_zero
    (h0 : (0 : V) ∈
      (ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction 0) :
    linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ (Quotient.mk _ ⟨0, h0⟩) =
      (0, OpenCone.apex _) :=
  linearActionZeroLevelHomeomorphProdOpenCone_mk_of_mem hω hfix hρ ⟨0, h0⟩ (Submodule.zero_mem _)

/-- **The most singular stratum of the model lies over the apex.** The orbit of a point `v` of the
zero level is sent over the apex of the cone exactly when `v` is fixed by `K`, that is, when its
stabilizer is all of `K`. -/
theorem snd_linearActionZeroLevelHomeomorphProdOpenCone_mk_eq_apex_iff
    (v : (ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction 0) :
    (linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ (Quotient.mk _ v)).2 =
        OpenCone.apex _ ↔
      stabilizer K (v : V) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  constructor
  · intro h k
    -- The orbit of `v` is that of the fixed vector `u`, the first component of its image.
    obtain ⟨u, hΨ⟩ : ∃ u, linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ
        (Quotient.mk _ v) = (u, OpenCone.apex _) := ⟨_, Prod.ext rfl h⟩
    have hu (g : K) : g • (u : V) = u := (Representation.mem_invariants _ _).1 u.property g
    have hv : Quotient.mk _ v = Quotient.mk (orbitRel K _)
        ⟨_, mem_orbitPreimageSubMulAction_zero_of_mem_invariants I hω u.property⟩ := by
      rw [← linearActionZeroLevelHomeomorphProdOpenCone_symm_apex hω hfix hρ, ← hΨ,
        Homeomorph.symm_apply_apply]
    obtain ⟨k', hk'⟩ := orbitRel_apply.1 (Quotient.exact hv)
    have hvu : (v : V) = u := by
      rw [← congrArg Subtype.val hk', SubMulAction.val_smul]
      exact hu k'
    rw [mem_stabilizer_iff, hvu, hu]
  · intro h
    rw [linearActionZeroLevelHomeomorphProdOpenCone_mk_of_mem hω hfix hρ v
      ((Representation.mem_invariants _ _).2 fun k ↦ h k)]

/-- **Orbit types are constant along the rays of the model.** If the orbit of a point `v` of the
zero level is sent to a point `(u, (t, [x]))` with `t > 0`, off the apex, then the stabilizer of `v`
is conjugate to that of the point `x` of the link: it depends neither on `u` nor on `t`. -/
theorem exists_stabilizer_eq_map_conj_of_snd_linearActionZeroLevelHomeomorphProdOpenCone_mk_eq
    {v : (ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction 0}
    {x : hρ.link} {t : NNReal} (ht : 0 < t)
    (h : (linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ (Quotient.mk _ v)).2 =
      OpenCone.mk (Quotient.mk _ x) t) :
    ∃ k : K, stabilizer K (v : V) = (stabilizer K (x : V)).map (MulAut.conj k).toMonoidHom := by
  obtain ⟨u, hΨ⟩ : ∃ u, linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ
      (Quotient.mk _ v) = (u, OpenCone.mk (Quotient.mk _ x) t) := ⟨_, Prod.ext rfl h⟩
  have hu (g : K) : g • (u : V) = u := (Representation.mem_invariants _ _).1 u.property g
  -- The orbit of `v` is that of `u + t • x`, whose stabilizer is that of `x`.
  have h0 : linearActionMomentMap I K ω ((u : V) + (t : ℝ) • (x : V)) = 0 := by
    rw [linearActionMomentMap_add_smul_of_mem_fixedPoints ω hω hu,
      ((mem_normalZeroLevel hω).1 (hρ.mem_link.1 x.property).1).1, smul_zero]
  have hstab : stabilizer K ((u : V) + (t : ℝ) • (x : V)) = stabilizer K (x : V) :=
    (stabilizer_add_eq_right_of_mem_fixedPoints hu _).trans
      (stabilizer_smul_eq_right₀ (NNReal.coe_ne_zero.2 ht.ne') _)
  rw [← (linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ).eq_symm_apply,
    linearActionZeroLevelHomeomorphProdOpenCone_symm_mk hω hfix hρ u x t h0] at hΨ
  obtain ⟨k, hk⟩ := orbitRel_apply.1 (Quotient.exact hΨ)
  refine ⟨k, ?_⟩
  rw [← congrArg Subtype.val hk, SubMulAction.val_smul, stabilizer_smul_eq_stabilizer_map_conj,
    hstab]

end ProdOpenCone

end SymplecticForm

end TauCeti
