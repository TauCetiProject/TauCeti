/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Conjugate
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Chart
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Splitting
public import TauCeti.Topology.Algebra.GroupAction.OpenCone
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# Conical charts of a singular reduced space

Let a Lie group `G` act smoothly and properly on a manifold `M`, preserving a closed two-form `σ`
with a coadjoint-equivariant moment map `μ`, and let `p ∈ M` be a point at which `σ` is
nondegenerate, with stabilizer `K = G_p` and moment value `ν = μ(p)` fixed by the coadjoint action,
for instance `ν = 0`. Near `G · p`, the singular reduced space `μ⁻¹(ν) / G` is modelled on the
reduced space `μ_V⁻¹(0) / K` of the symplectic slice `V` at `p`
(`TauCeti.CotangentBundle.exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction`).
This file shows that it is locally a product of a vector space with an open cone over a compact
space, the orbit-type stratum of `p` being the product of the vector space with the apex. This is
the local conical structure of Sjamaar–Lerman's stratified spaces.

**The linear model.** Let a Lie group `K` act linearly on a finite-dimensional symplectic vector
space `(V, ω)` by symplectomorphisms, with quadratic moment map `μ_V`, and suppose that the fixed
vectors `V^K` form a symplectic subspace, as they do for compact `K`. Write `W = (V^K)^ω` and
`Z_W = μ_V⁻¹(0) ∩ W` for the zero level of the normal representation
(`TauCeti.SymplecticForm.normalZeroLevel`). It is a closed cone in `V`
(`TauCeti.SymplecticForm.isClosed_normalZeroLevel`), so for every cone gauge `ρ` on it, for
instance the largest norm along orbits when `K` is compact
(`TauCeti.SymplecticForm.isConeGauge_orbitSupNorm_normalZeroLevel`), the orbit space `Z_W / K` is
the open cone over the orbit space of the link `L = {w ∈ Z_W | ρ w = 1}`, and `L / K` is compact
(`SubMulAction.IsConeGauge.compactSpace_orbitRelQuotient_link`). Together with the splitting
`μ_V⁻¹(0) / K ≃ₜ V^K × Z_W / K` (`TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphProd`) this
gives

`μ_V⁻¹(0) / K ≃ₜ V^K × C(L / K)`, `[u + t • x] ↦ (u, (t, [x]))`

(`TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphProdOpenCone`). A fixed vector `u` goes to
`(u, apex)` (`TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphProdOpenCone_mk_of_mem`), and
the orbit of `v` lies over the apex exactly when `v` is fixed by `K`
(`TauCeti.SymplecticForm.snd_linearActionZeroLevelHomeomorphProdOpenCone_mk_eq_apex_iff`). So the
most singular stratum `V^K` of the model is `V^K × {apex}`.

**The conical chart.** Composing the slice chart with this homeomorphism gives a homeomorphism `χ`
from an open neighbourhood of `G · p` in `μ⁻¹(ν) / G` onto an open subset of `V^K × C(L / K)`, with
`χ (G · p) = (0, apex)`
(`TauCeti.CotangentBundle.exists_openPartialHomeomorph_orbitRelQuotient_prod_openCone`).
It carries the orbit-type stratum of `p` onto the part of its image over the apex: for `G · x` in
its source, `χ (G · x)` lies over the apex exactly when the stabilizer `G_x` is conjugate to `K`.
The slice chart sends `G · x` to an orbit `K · v` with `G_x` conjugate to `K_v`, and `K_v ≤ K`.
A compact subgroup of a Lie group is conjugate to no proper subgroup of itself
(`TauCeti.Lie.eq_of_le_of_map_conj_eq_map_conj`), and `K` is compact because the action is
proper, so `G_x` is conjugate to `K` exactly when `K_v = K`, that is, when `v` is fixed by `K`.

## Main definitions

* `TauCeti.SymplecticForm.linearActionZeroLevelHomeomorphProdOpenCone`: the homeomorphism
  `μ_V⁻¹(0) / K ≃ₜ V^K × C(L / K)` for a cone gauge on the zero level of the normal representation.

## Main results

* `TauCeti.SymplecticForm.isClosed_normalZeroLevel`,
  `TauCeti.SymplecticForm.isConeGauge_orbitSupNorm_normalZeroLevel`: the zero level of the normal
  representation is a closed cone, with a cone gauge when `K` is compact.
* `TauCeti.SymplecticForm.mem_orbitPreimageSubMulAction_zero_of_mem_invariants`: the fixed vectors
  lie on the zero level `μ_V⁻¹(0)`.
* `TauCeti.SymplecticForm.snd_linearActionZeroLevelHomeomorphProdOpenCone_mk_eq_apex_iff`: the orbit
  of `v` in the model lies over the apex exactly when `v` is a fixed vector.
* `TauCeti.CotangentBundle.exists_openPartialHomeomorph_orbitRelQuotient_prod_openCone`:
  the conical chart of the singular reduced space at `G · p`, carrying the orbit-type stratum of
  `p` to the apex.

## References

* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 1 (cone-like stratified spaces) and Section 2 (the local model).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Corollary 14 and Theorem 15.
-/

public section

noncomputable section

open MulAction Set
open scoped Manifold

namespace TauCeti

/-! ### The linear model is a vector space times an open cone -/

namespace SymplecticForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I (⊤ : ℕ∞) K]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul I 𝓘(ℝ, V) (⊤ : ℕ∞) K V]
  {ω : SymplecticForm V} (hω : ∀ (k : K) (u w : V), ω (k • u) (k • w) = ω u w)

variable (I) in
/-- The zero level of the normal representation is closed in `V`: it is the intersection of the
zero level of the quadratic moment map with the subspace `(V^K)^ω`. -/
theorem isClosed_normalZeroLevel : IsClosed (normalZeroLevel I hω : Set V) := by
  have h : (normalZeroLevel I hω : Set V) = {v | linearActionMomentMap I K ω v = 0} ∩
      (ω.orthogonal (Representation.ofDistribMulAction ℝ K V).invariants : Set V) := by
    ext v
    exact mem_normalZeroLevel hω
  rw [h]
  exact (isClosed_setOf_linearActionMomentMap_eq_zero I K ω).inter
    (Submodule.isClosed_of_finiteDimensional _)

variable (I) in
/-- **The largest norm along orbits is a cone gauge on the zero level of the normal
representation**, for a compact group: this zero level contains `0` and is preserved by the real
dilations, since the moment map is homogeneous of degree two. -/
theorem isConeGauge_orbitSupNorm_normalZeroLevel [CompactSpace K] :
    (normalZeroLevel I hω).IsConeGauge (orbitSupNorm K) :=
  haveI := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (G := K) (M := V) (⊤ : ℕ∞)
  SubMulAction.isConeGauge_orbitSupNorm (zero_mem_normalZeroLevel hω)
    fun t _ _ hv ↦ smul_mem_normalZeroLevel hω t hv

variable (hfix : ω.IsSymplectic (Representation.ofDistribMulAction ℝ K V).invariants)
  {ρ : V → ℝ} (hρ : (normalZeroLevel I hω).IsConeGauge ρ)

variable (I) in
/-- A vector fixed by `K` lies on the zero level `μ_V⁻¹(0)` of the quadratic moment map. -/
theorem mem_orbitPreimageSubMulAction_zero_of_mem_invariants {u : V}
    (hu : u ∈ (Representation.ofDistribMulAction ℝ K V).invariants) :
    u ∈ (ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction 0 :=
  (SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero _).2
    (linearActionMomentMap_eq_zero_of_mem_fixedPoints ω
      fun k ↦ (Representation.mem_invariants _ u).1 hu k)

variable (I) in
/-- **The reduced space of a linear symplectic representation is a vector space times an open
cone.** If the fixed vectors `V^K` form a symplectic subspace and `ρ` is a cone gauge on the zero
level `Z_W` of the normal representation, with link `L = {w ∈ Z_W | ρ w = 1}`, then
`μ_V⁻¹(0) / K ≃ₜ V^K × C(L / K)`, by `[u + t • x] ↦ (u, (t, [x]))` for `u ∈ V^K`, `x ∈ L` and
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

/-- The inverse homeomorphism sends `(u, apex)` to the orbit of the fixed vector `u`. -/
@[simp]
theorem linearActionZeroLevelHomeomorphProdOpenCone_symm_apex
    (u : (Representation.ofDistribMulAction ℝ K V).invariants) :
    (linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ).symm (u, OpenCone.apex _) =
      Quotient.mk _ ⟨u, mem_orbitPreimageSubMulAction_zero_of_mem_invariants I hω u.property⟩ := by
  have := ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, V)) (G := K) (M := V) (⊤ : ℕ∞)
  have h : linearActionMomentMap I K ω ((u : V) + ((⟨0, hρ.zero_mem⟩ : normalZeroLevel I hω) : V))
      = 0 := by
    simpa using (SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero _).1
      (mem_orbitPreimageSubMulAction_zero_of_mem_invariants I hω u.property)
  rw [linearActionZeroLevelHomeomorphProdOpenCone, Homeomorph.symm_trans_apply,
    Homeomorph.prodCongr_symm, Homeomorph.coe_prodCongr, Homeomorph.refl_symm,
    Prod.map_apply, Homeomorph.refl_apply,
    SubMulAction.IsConeGauge.orbitRelQuotientHomeomorphOpenCone_symm_apex, id_eq,
    linearActionZeroLevelHomeomorphProd_symm_mk hω hfix u _ h]
  exact congrArg (Quotient.mk _) (Subtype.ext (add_zero _))

/-- The homeomorphism sends the orbit of a fixed vector `v` to `(v, apex)`. -/
@[simp]
theorem linearActionZeroLevelHomeomorphProdOpenCone_mk_of_mem
    (v : (ω.isEquivariantMomentMap_linearActionMomentMap (I := I) hω).orbitPreimageSubMulAction 0)
    (hv : (v : V) ∈ (Representation.ofDistribMulAction ℝ K V).invariants) :
    linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ (Quotient.mk _ v) =
      (⟨v, hv⟩, OpenCone.apex _) := by
  rw [← linearActionZeroLevelHomeomorphProdOpenCone_symm_apex hω hfix hρ ⟨v, hv⟩,
    Homeomorph.apply_symm_apply]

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
  set Ψ := linearActionZeroLevelHomeomorphProdOpenCone I hω hfix hρ
  rw [Subgroup.eq_top_iff']
  constructor
  · intro h k
    -- The orbit of `v` is that of the fixed vector `u = (Ψ [v]).1`.
    set u := (Ψ (Quotient.mk _ v)).1
    have hu (g : K) : g • (u : V) = u := (Representation.mem_invariants _ _).1 u.property g
    have hv : Quotient.mk _ v = Quotient.mk (orbitRel K _)
        ⟨_, mem_orbitPreimageSubMulAction_zero_of_mem_invariants I hω u.property⟩ := by
      rw [← linearActionZeroLevelHomeomorphProdOpenCone_symm_apex hω hfix hρ, ← h,
        Homeomorph.symm_apply_apply]
    obtain ⟨k', hk'⟩ := orbitRel_apply.1 (Quotient.exact hv)
    have hvu : (v : V) = u := by
      rw [← congrArg Subtype.val hk']
      exact hu k'
    rw [mem_stabilizer_iff, hvu, hu]
  · intro h
    rw [linearActionZeroLevelHomeomorphProdOpenCone_mk_of_mem hω hfix hρ v
      ((Representation.mem_invariants _ _).2 fun k ↦ h k)]

end SymplecticForm

/-! ### The conical chart of the reduced space near an orbit -/

namespace CotangentBundle

open scoped ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} [IsClosed (K : Set G)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪] [FiniteDimensional ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  [DistribMulAction K (StrongDual ℝ 𝔪)]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M]
  {𝔮 : Submodule ℝ (GroupLieAlgebra I G)} {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G} {p : M}
  {ωV : SymplecticForm V} {ν : E →L[ℝ] ℝ} {P : E →L[ℝ] 𝔪}
  {R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}

variable
  (hf : ContMDiff 𝓘(ℝ, StrongDual ℝ 𝔪 × V) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (localModelMap ωV ν P R))
  (hfK : ∀ (k : K) (z : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • z) =
    localModelMap ωV ν P R z ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹)
  (hσK : ∀ k : K, SmoothForm.mpullback (fun z : StrongDual ℝ 𝔪 × V ↦ k • z)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) (localModelForm 𝔪 ωV) =
      localModelForm 𝔪 ωV)
  (hμ : (localModelForm 𝔪 ωV).IsMomentMap
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
    fun z ↦ (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) ∘ₗ
      (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)

include hf hfK hσK hμ in
/-- **Conical charts of a singular reduced space** (Sjamaar–Lerman, Bates–Lerman). Under the
hypotheses of the Marle–Guillemin–Sternberg normal form at `p`
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`), let the
moment value `ν = μ(p)` be fixed by the coadjoint action of `G`, and let `ρ` be a cone gauge on the
zero level `Z_W` of the normal representation of `K = G_p` on the symplectic slice `V`, with link
`L = {w ∈ Z_W | ρ w = 1}`. Then there is a homeomorphism `χ` from an open neighbourhood of `G · p`
in the reduced space `μ⁻¹(ν) / G` onto an open subset of `V^K × C(L / K)`, with
`χ (G · p) = (0, apex)`. For `G · x` in its source, `χ (G · x)` lies over the apex exactly when the
stabilizer `G_x` is conjugate to `K`: `χ` carries the orbit-type stratum of `p` onto the part of
its image in `V^K × {apex}`. Since `Z_W` is closed
(`TauCeti.SymplecticForm.isClosed_normalZeroLevel`), the orbit space `L / K` is compact
(`SubMulAction.IsConeGauge.compactSpace_orbitRelQuotient_link`). -/
theorem exists_openPartialHomeomorph_orbitRelQuotient_prod_openCone
    {ρ : V → ℝ} (hρ : (SymplecticForm.normalZeroLevel 𝓘(ℝ, F) fun k ↦
      (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)).IsConeGauge ρ)
    {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (hσc : σ.IsClosed)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμM : σ.IsEquivariantMomentMap μ) (hnd : (σ.bilinFormAt p).Nondegenerate)
    (hνp : μ p = (ν : E →ₗ[ℝ] ℝ))
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    (hK : (K : Set G) = stabilizer G p)
    (hj : ∀ m, P (j m) = m) (hP𝔮 : ∀ q ∈ 𝔮, P q = 0)
    (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range (j.coprod 𝔮.subtype)))
    (hjν : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0)
    (e : ((𝔪 × Module.Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ] TangentSpace IM p)
    (he : ∀ x y, σ.eval₂ p (e x) (e y) = y.1.2 x.1.1 - x.1.2 y.1.1 +
      ν (⁅(x.2.1 : GroupLieAlgebra I G), y.2.1⁆ : GroupLieAlgebra I G) + ωV x.2.2 y.2.2)
    (he𝔪 : ∀ m, e ((m, 0), (0, 0)) = InfinitesimalAction.fundamental I G IM M (j m) p)
    (he𝔮 : ∀ q : 𝔮, e ((0, 0), (q, 0)) = InfinitesimalAction.fundamental I G IM M q p)
    (heK : ∀ (k : K) (a : StrongDual ℝ 𝔪) (v : V),
      e ((0, ((k • a : StrongDual ℝ 𝔪) : 𝔪 →ₗ[ℝ] ℝ)), (0, k • v)) =
        mfderiv IM IM (fun x : M ↦ (k : G) • x) p (e ((0, (a : 𝔪 →ₗ[ℝ] ℝ)), (0, v)))) :
    ∃ χ : OpenPartialHomeomorph
        (orbitRel.Quotient G (hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ)))
        ((Representation.ofDistribMulAction ℝ K V).invariants ×
          OpenCone (orbitRel.Quotient K hρ.link)),
      (∀ hp : p ∈ hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ),
        Quotient.mk _ ⟨p, hp⟩ ∈ χ.source ∧ χ (Quotient.mk _ ⟨p, hp⟩) = (0, OpenCone.apex _)) ∧
      ∀ (x : M) (hx : x ∈ hμM.orbitPreimageSubMulAction (ν : E →ₗ[ℝ] ℝ)),
        Quotient.mk _ ⟨x, hx⟩ ∈ χ.source →
          ((χ (Quotient.mk _ ⟨x, hx⟩)).2 = OpenCone.apex _ ↔
            ∃ g : G, stabilizer G x = K.map (MulAut.conj g).toMonoidHom) := by
  have hω (k : K) : ∀ u w : V, ωV (k • u) (k • w) = ωV u w :=
    (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
  have : ContinuousSMul K V := ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, V)) ∞
  -- The stabilizer `K` of a point of a proper action is compact, so `V^K` is symplectic.
  have hKc : IsCompact (K : Set G) := hK ▸ ProperSMul.isCompact_stabilizer p
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
  have hfix := SymplecticForm.isSymplectic_invariants_ofDistribMulAction hω
  obtain ⟨χ, hχp, hχ⟩ := exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction
    (hf := hf) (hfK := hfK) (hσK := hσK) (hμ := hμ) hσc hσ hμM hnd hνp hν hK hj hP𝔮 hC hjν e he
    he𝔪 he𝔮 heK
  set Ψ := SymplecticForm.linearActionZeroLevelHomeomorphProdOpenCone 𝓘(ℝ, F) hω hfix hρ
  refine ⟨χ.transHomeomorph Ψ, fun hp ↦ ?_, fun x hx hxχ ↦ ?_⟩
  · have h0 := (SmoothTwoForm.IsEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero
      (ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F)) hω)).2
        (SymplecticForm.linearActionMomentMap_zero ωV)
    obtain ⟨hps, hp0⟩ := hχp hp h0
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.transHomeomorph_apply,
      Function.comp_apply, hp0, SymplecticForm.linearActionZeroLevelHomeomorphProdOpenCone_mk_zero]
    exact ⟨hps, rfl⟩
  · -- `χ` sends `G · x` to some `K · v`, with `G_x` conjugate to `K_v`.
    rw [OpenPartialHomeomorph.transHomeomorph_source] at hxχ
    rw [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply]
    obtain ⟨v, hv⟩ := Quotient.exists_rep (χ (Quotient.mk _ ⟨x, hx⟩))
    obtain ⟨g, hg⟩ := hχ x hx v v.property hxχ hv.symm
    rw [← hv, SymplecticForm.snd_linearActionZeroLevelHomeomorphProdOpenCone_mk_eq_apex_iff]
    have hKv : ((stabilizer K (v : V)).map K.subtype = K ↔ stabilizer K (v : V) = ⊤) := by
      rw [← Subgroup.map_injective K.subtype_injective |>.eq_iff, ← MonoidHom.range_eq_map,
        Subgroup.range_subtype]
    refine ⟨fun htop ↦ ⟨g, by rw [hg, hKv.2 htop]⟩, fun ⟨g', hg'⟩ ↦ hKv.1 ?_⟩
    -- `K_v ≤ K` is conjugate to `K`, so it is all of `K`.
    refine Lie.eq_of_le_of_map_conj_eq_map_conj (I := I) hKc ?_ (hg.symm.trans hg')
    exact (Subgroup.map_le_range _ _).trans_eq (Subgroup.range_subtype K)

end Manifold

end CotangentBundle

end TauCeti
