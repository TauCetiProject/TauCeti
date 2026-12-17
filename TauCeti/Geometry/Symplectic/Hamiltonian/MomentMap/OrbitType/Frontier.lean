/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Lie.Subgroup.BalancedProduct.OrbitType
import TauCeti.GroupTheory.GroupAction.Stabilizer.DistribMulAction
import TauCeti.GroupTheory.GroupAction.Stabilizer.GroupWithZero
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# The frontier condition at the most singular piece of a momentum level

Let a Lie group `G` act smoothly and properly on a manifold `M`, preserving a closed two-form `σ`
with a coadjoint-equivariant momentum map `μ : M → 𝔤*`, and let `p ∈ M` be a point at which `σ` is
nondegenerate, with stabilizer `K = G_p` and momentum value `ν = μ(p)`, fixed by the whole
coadjoint action: for instance `ν = 0`, or any value of the momentum map of a torus. The level
`S = μ⁻¹(ν)` is decomposed by orbit type: its piece of type `(L)` is

`S_(L) = {x ∈ S | G_(g • x) = L for some g ∈ G}`,

the points of `S` whose stabilizer is conjugate to `L`; their images in `S / G` are the pieces of
the singular reduced space. Near `p` the most singular piece is the one of type `(K)`.

This file proves the **frontier condition at that piece**: `p` has a `G`-invariant open
neighbourhood `U` such that every point of `S_(K) ∩ U` lies in the closure of every piece `S_(G_x)`
through a point `x ∈ U ∩ S`
(`exists_isOpen_forall_setOf_apply_eq_and_exists_stabilizer_smul_eq_subset_closure`).
It extends the frontier condition at the fixed piece of the symplectic slice
(`SymplecticForm.fixedPoints_subset_closure_setOf_linearActionMomentMap_eq_zero_and_stabilizer_eq`)
from the slice to `M`, through the Marle–Guillemin–Sternberg normal form
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`), which
identifies a `G`-invariant neighbourhood of `p` with an open subset of the local model
`Y = G ×_K (𝔪* × V)`, carrying `μ` to the momentum map `μ_Y` of the model.

The proof works in the model. The stabilizer of a class `[g, z]` is `g K_z g⁻¹`
(`TauCeti.BalancedProduct.stabilizer_mk_toRightTranslation`), and since `K` is compact it is
conjugate to `K` exactly when `z` is fixed by `K`
(`TauCeti.BalancedProduct.exists_stabilizer_smul_eq_iff`). At a class `[g, z]` the momentum map
`μ_Y [g, a, v] = Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)` takes the value `ν` exactly when the fibre map
does (`TauCeti.CotangentBundle.balancedProductInducedMomentMap_mk_eq_iff_apply_eq`).

* The piece of type `(K)` of the level of the model is `G ×_K ({0} × V^K)`
  (`balancedProductInducedMomentMap_eq_and_exists_stabilizer_smul_eq_iff`):
  for `(a, u)` fixed by `K` the slice term `μ_V(u)` vanishes, so the level equation reads
  `a ∘ P = 0`, and `a = 0` because `P` is onto.
* This piece lies in the closure of every piece of the level of the model
  (`setOf_balancedProductInducedMomentMap_eq_and_exists_stabilizer_smul_eq_subset_closure`).
  Let `[g, a, u]` lie in it and `[g₀, a₀, v₀]` on the level. For `t ≠ 0` the classes
  `[g, a + t² a₀, u + t v₀]` lie on the level, because `μ_V(u + t v₀) = t² μ_V(v₀)` for the fixed
  vector `u`, so that the level equation `a₀ ∘ P + μ_V(v₀) ∘ R = 0` of `(a₀, v₀)` scales by `t²`;
  and their stabilizer `g (K_(a₀) ∩ K_(v₀)) g⁻¹` is conjugate to that of `[g₀, a₀, v₀]`, because
  `(a, u)` is fixed and `K` acts linearly. As `t` tends to `0` they tend to `[g, a, u]`.
* The normal form is `G`-equivariant on a `G`-invariant source, on which it is injective, so it
  preserves stabilizers and carries the orbit-type pieces of `S` near `p` into those of the level
  of the model; its inverse is continuous on its open image, so it carries the closures back.

The second statement needs `K` to act on `V` by symplectomorphisms, so that adding a fixed vector
does not change `μ_V`, but not that the restriction of the fibre map to `𝔨` be a momentum map,
nor that `P` be onto.

## Main results

All declarations are in the namespace `TauCeti.CotangentBundle`.

* `balancedProductInducedMomentMap_eq_and_exists_stabilizer_smul_eq_iff`: the piece of type `(K)`
  of the level of the local model is `G ×_K ({0} × V^K)`.
* `setOf_balancedProductInducedMomentMap_eq_and_exists_stabilizer_smul_eq_subset_closure`: the
  frontier condition at that piece, in the local model.
* `setOf_mem_source_and_apply_eq_and_exists_stabilizer_smul_eq_subset_closure`: the same in `M`,
  inside an equivariant chart onto the local model that carries `μ` to `μ_Y`.
* `exists_isOpen_forall_setOf_apply_eq_and_exists_stabilizer_smul_eq_subset_closure`: the frontier
  condition at the piece of type `(G_p)` of `μ⁻¹(ν)`, near `p`, through the normal form.

## References

* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Proposition 13, Corollary 14 and Theorem 15 (the strata of the
  reduced space near a point, from the local model).
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422 (the reduced space as a stratified space, decomposed by orbit type, for compact
  groups).
-/

public section

noncomputable section

open Function Set Filter MulAction
open scoped ContDiff Manifold Topology

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F K]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  [DistribMulAction K (StrongDual ℝ 𝔪)]
  {ωV : SymplecticForm V} {ν : E →L[ℝ] ℝ} {P : E →L[ℝ] 𝔪}
  {R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}
  {hfK : ∀ (k : K) (z : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • z) =
    localModelMap ωV ν P R z ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}

/-! ### The local model -/

omit [FiniteDimensional ℝ V] in
/-- **The most singular piece of the level of the local model.** Let `K` be a compact subgroup of
`G`, let `P` be onto and let `ν` be fixed by the coadjoint action of `G`. Then the points of the
level `ν` of the momentum map `[g, a, v] ↦ Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)` of `G ×_K (𝔪* × V)`
whose stabilizer is conjugate to `K` are the classes `[g, 0, u]` with `u` fixed by `K`. -/
theorem balancedProductInducedMomentMap_eq_and_exists_stabilizer_smul_eq_iff
    (hP : Surjective P)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    (hK : IsCompact (K : Set G)) (y : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) :
    (balancedProductInducedMomentMap G hfK y = (ν : E →ₗ[ℝ] ℝ) ∧
        ∃ h : G, stabilizer G (h • y) = K) ↔
      ∃ (g : G) (u : V), u ∈ fixedPoints K V ∧
        y = BalancedProduct.mk K (K.toRightTranslation g) (0, u) := by
  rw [and_comm, BalancedProduct.exists_stabilizer_smul_eq_iff (I := I) hK]
  constructor
  · rintro ⟨⟨g, z, hz, rfl⟩, hy⟩
    -- `z = (a, u)` is fixed by `K`, so `μ_V(u) = 0`, and the level reads `a ∘ P = 0`: `a = 0`.
    have hu : z.2 ∈ fixedPoints K V := fun k ↦ congrArg Prod.snd (hz k)
    rw [balancedProductInducedMomentMap_mk_eq_iff_apply_eq g (hν g)] at hy
    have ha : z.1 = 0 := by
      ext m
      obtain ⟨ξ, rfl⟩ := hP m
      simpa [ωV.linearActionMomentMap_eq_zero_of_mem_fixedPoints (I := 𝓘(ℝ, F)) hu] using
        DFunLike.congr_fun hy ξ
    exact ⟨g, z.2, hu, by rw [← ha]⟩
  · rintro ⟨g, u, hu, rfl⟩
    refine ⟨⟨g, (0, u), fun k ↦ by rw [Prod.smul_mk, smul_zero, hu k], rfl⟩, ?_⟩
    rw [balancedProductInducedMomentMap_mk_eq_iff_apply_eq g (hν g)]
    ext ξ
    simp [ωV.linearActionMomentMap_eq_zero_of_mem_fixedPoints (I := 𝓘(ℝ, F)) hu]

/-- **The frontier condition at the most singular piece of the level of the local model.** Let `K`
be a compact subgroup of `G`, acting on `V` by linear symplectomorphisms, and let `ν` be fixed by
the coadjoint action of `G`. Then the points of the level `ν` of the momentum map of
`G ×_K (𝔪* × V)` whose stabilizer is conjugate to `K` lie in the closure of every orbit-type piece
of that level: of the points of the level whose stabilizer is conjugate to that of a given point
`y₀` of the level. -/
theorem setOf_balancedProductInducedMomentMap_eq_and_exists_stabilizer_smul_eq_subset_closure
    [SMulCommClass K ℝ (StrongDual ℝ 𝔪)] (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    (hK : IsCompact (K : Set G)) {y₀ : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)}
    (hy₀ : balancedProductInducedMomentMap G hfK y₀ = (ν : E →ₗ[ℝ] ℝ)) :
    {y | balancedProductInducedMomentMap G hfK y = (ν : E →ₗ[ℝ] ℝ) ∧
        ∃ h : G, stabilizer G (h • y) = K} ⊆
      closure {y | balancedProductInducedMomentMap G hfK y = (ν : E →ₗ[ℝ] ℝ) ∧
        ∃ h : G, stabilizer G (h • y) = stabilizer G y₀} := by
  rintro y ⟨hy, hyK⟩
  obtain ⟨g, z, hz, rfl⟩ := (BalancedProduct.exists_stabilizer_smul_eq_iff (I := I) hK y).1 hyK
  induction y₀ using BalancedProduct.induction_on_toRightTranslation with
  | h g₀ z₀ =>
  obtain ⟨a₀, v₀⟩ := z₀
  rw [balancedProductInducedMomentMap_mk_eq_iff_apply_eq g (hν g)] at hy
  rw [balancedProductInducedMomentMap_mk_eq_iff_apply_eq g₀ (hν g₀)] at hy₀
  have hu : z.2 ∈ fixedPoints K V := fun k ↦ congrArg Prod.snd (hz k)
  -- The classes `[g, z + (t² a₀, t v₀)]` tend to `[g, z]` as `t → 0`.
  set c : ℝ → StrongDual ℝ 𝔪 × V := fun t ↦ z + ((t ^ 2) • a₀, t • v₀)
  have hlim : Tendsto (fun t ↦ BalancedProduct.mk K (K.toRightTranslation g) (c t)) (𝓝[≠] 0)
      (𝓝 (BalancedProduct.mk K (K.toRightTranslation g) z)) := by
    have hc : Continuous fun t ↦ BalancedProduct.mk K (K.toRightTranslation g) (c t) :=
      continuous_quotient_mk'.comp (by fun_prop)
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa [c, Prod.mk_zero_zero] using hc.tendsto 0
  refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦
    ⟨(balancedProductInducedMomentMap_mk_eq_iff_apply_eq g (hν g) _).2 ?_, g₀ * g⁻¹, ?_⟩)
  · -- `μ_V(u + t v₀) = t² μ_V(v₀)` for the fixed `u = z.2`, so the level equation of `(a₀, v₀)`
    -- scales by `t²`.
    have hμu := ωV.linearActionMomentMap_eq_zero_of_mem_fixedPoints (I := 𝓘(ℝ, F)) hu
    ext ξ
    have h₀ := DFunLike.congr_fun hy₀ ξ
    have h₁ := DFunLike.congr_fun hy ξ
    simp only [c, localModelMap_apply, Prod.fst_add, Prod.snd_add,
      ωV.linearActionMomentMap_add_smul_of_mem_fixedPoints (I := 𝓘(ℝ, F)) hω hu, hμu,
      SymplecticForm.linearActionMomentMap_apply, LinearMap.zero_apply, LinearMap.smul_apply,
      add_apply, smul_apply, smul_eq_mul, add_zero, add_eq_left] at h₀ h₁ ⊢
    linear_combination h₁ + t ^ 2 * h₀
  · -- `K_(z + (t² a₀, t v₀)) = K_(t² a₀) ∩ K_(t v₀) = K_(a₀) ∩ K_(v₀)`, as `z` is fixed.
    have ht₀ : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
    have hc : stabilizer K (c t) = stabilizer K (a₀, v₀) := by
      simp only [c, stabilizer_add_eq_right_of_mem_fixedPoints hz,
        TauCeti.MulAction.stabilizer_prod, stabilizer_smul_eq_right₀ ht₀,
        stabilizer_smul_eq_right₀ (pow_ne_zero 2 ht₀)]
    simp only [BalancedProduct.smul_mk_toRightTranslation, inv_mul_cancel_right,
      BalancedProduct.stabilizer_mk_toRightTranslation, MulEquiv.toMonoidHom_eq_coe, hc]

/-! ### Through a chart onto the local model -/

section Chart

variable {M : Type*} [TopologicalSpace M] [MulAction G M]

/-- **The frontier condition in a chart onto the local model.** Let `K` be a compact subgroup of
`G`, acting on `V` by linear symplectomorphisms, and let `ν` be fixed by the coadjoint action of
`G`. Let `Φ` be an open partial homeomorphism from a `G`-space `M` to `G ×_K (𝔪* × V)` whose source
is `G`-invariant, which is `G`-equivariant there and carries `μ : M → 𝔤*` to the momentum map
`μ_Y` of the model. Then the points of the source on the level `μ⁻¹(ν)` whose stabilizer is
conjugate to `K` lie in the closure of every orbit-type piece of `μ⁻¹(ν)` through a point `x` of
the source: of the points of the level whose stabilizer is conjugate to `G_x`. -/
theorem setOf_mem_source_and_apply_eq_and_exists_stabilizer_smul_eq_subset_closure
    [SMulCommClass K ℝ (StrongDual ℝ 𝔪)] (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    (hK : IsCompact (K : Set G)) {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    (Φ : OpenPartialHomeomorph M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)))
    (hΦG : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x)
    (hΦμ : ∀ x ∈ Φ.source, balancedProductInducedMomentMap G hfK (Φ x) = μ x)
    {x : M} (hx : x ∈ Φ.source) (hμx : μ x = (ν : E →ₗ[ℝ] ℝ)) :
    {y | y ∈ Φ.source ∧ μ y = (ν : E →ₗ[ℝ] ℝ) ∧ ∃ g : G, stabilizer G (g • y) = K} ⊆
      closure {z | μ z = (ν : E →ₗ[ℝ] ℝ) ∧ ∃ g : G, stabilizer G (g • z) = stabilizer G x} := by
  -- `Φ` is equivariant and injective on its invariant source, so it preserves stabilizers.
  have hstab (y : M) (hy : y ∈ Φ.source) (g : G) :
      stabilizer G (g • Φ y) = stabilizer G (g • y) := by
    obtain ⟨hgy, hΦgy⟩ := hΦG g y hy
    rw [← hΦgy]
    ext h
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← (hΦG h _ hgy).2]
    exact Φ.injOn.eq_iff (hΦG h _ hgy).1 hgy
  rintro y ⟨hyU, hμy, g, hg⟩
  -- `Φ y` lies in the most singular piece of the level of the model, so in the closure of the
  -- piece of `Φ x`.
  have hΦy := setOf_balancedProductInducedMomentMap_eq_and_exists_stabilizer_smul_eq_subset_closure
    hω hν hK (y₀ := Φ x) ((hΦμ x hx).trans hμx)
    ⟨(hΦμ y hyU).trans hμy, g, by rw [hstab y hyU, hg]⟩
  -- The inverse of `Φ` is continuous on the open target and carries that piece, near `Φ y`, into
  -- the piece of `x`.
  rw [← Φ.left_inv hyU]
  refine closure_mono ?_ (mem_closure_image (Φ.continuousAt_symm (Φ.map_source hyU))
    (Φ.open_target.inter_closure ⟨Φ.map_source hyU, hΦy⟩))
  rintro _ ⟨z, ⟨hzt, hμz, h, hh⟩, rfl⟩
  have hzs := Φ.map_target hzt
  refine ⟨(hΦμ _ hzs).symm.trans (by rw [Φ.right_inv hzt]; exact hμz), h, ?_⟩
  rw [← hstab _ hzs, Φ.right_inv hzt, hh]
  simpa using hstab x hx 1

end Chart

/-! ### Near a point of a proper Hamiltonian space -/

variable [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ K] [I.Boundaryless]
  [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G] [FiniteDimensional ℝ 𝔪]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)]
  {hμ : (localModelForm 𝔪 ωV).IsMomentMap
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
    fun z ↦ (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) ∘ₗ
      (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap}
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M]
  {𝔮 : Submodule ℝ (GroupLieAlgebra I G)} {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G} {p : M}
  {hσK : ∀ k : K, SmoothForm.mpullback (fun z : StrongDual ℝ 𝔪 × V ↦ k • z)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) (localModelForm 𝔪 ωV) =
      localModelForm 𝔪 ωV}

variable (hfK hσK hμ) in
include hfK hσK hμ in
/-- **The frontier condition near a point, at its orbit type.** Let `p` be a point as in the local
normal form `TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`,
for a proper action, with momentum value `ν = μ(p)` fixed by the coadjoint action of `G`. Then `p`
has a `G`-invariant open neighbourhood `U` such that the points of `U` on the level `μ⁻¹(ν)` whose
stabilizer is conjugate to `G_p` lie in the closure of every orbit-type piece of `μ⁻¹(ν)` through
a point `x ∈ U`: of the points of the level whose stabilizer is conjugate to `G_x`. -/
theorem exists_isOpen_forall_setOf_apply_eq_and_exists_stabilizer_smul_eq_subset_closure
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
    (e : ((𝔪 × Module.Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ] TangentSpace IM p)
    (he : ∀ x y, σ.eval₂ p (e x) (e y) = y.1.2 x.1.1 - x.1.2 y.1.1 +
      ν (⁅(x.2.1 : GroupLieAlgebra I G), y.2.1⁆ : GroupLieAlgebra I G) + ωV x.2.2 y.2.2)
    (he𝔪 : ∀ m, e ((m, 0), (0, 0)) = InfinitesimalAction.fundamental I G IM M (j m) p)
    (he𝔮 : ∀ q : 𝔮, e ((0, 0), (q, 0)) = InfinitesimalAction.fundamental I G IM M q p)
    (heK : ∀ (k : K) (a : StrongDual ℝ 𝔪) (v : V),
      e ((0, ((k • a : StrongDual ℝ 𝔪) : 𝔪 →ₗ[ℝ] ℝ)), (0, k • v)) =
        mfderiv IM IM (fun x : M ↦ (k : G) • x) p (e ((0, (a : 𝔪 →ₗ[ℝ] ℝ)), (0, v)))) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ (∀ g : G, ∀ x ∈ U, g • x ∈ U) ∧
      ∀ x ∈ U, μ x = (ν : E →ₗ[ℝ] ℝ) →
        {y | y ∈ U ∧ μ y = (ν : E →ₗ[ℝ] ℝ) ∧ ∃ g : G, stabilizer G (g • y) = stabilizer G p} ⊆
          closure {z | μ z = (ν : E →ₗ[ℝ] ℝ) ∧ ∃ g : G, stabilizer G (g • z) = stabilizer G x} := by
  -- `K` is compact as the stabilizer of a proper action, hence closed.
  have hKc : IsCompact (K : Set G) := hK ▸ ProperSMul.isCompact_stabilizer p
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsClosed (K : Set G) := hKc.isClosed
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  -- `ν` is fixed by `Ad*`, so it vanishes on brackets.
  have hjν (m : 𝔪) (ζ : GroupLieAlgebra I G) : ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0 :=
    apply_lie_eq_zero_of_lieAnnihilator_eq_top
      (Module.Dual.lieAnnihilator_eq_top_of_mem_invariants hν) (j m) ζ
  obtain ⟨Φ, hp, -, -, hΦG, -, hΦμ⟩ := exists_partialDiffeomorph_balancedProductInducedMomentMap_eq
    (hf := (contDiff_localModelMap ωV ν P R).contMDiff) (hfK := hfK) (hσK := hσK) (hμ := hμ) hσc
    hσ hμM hnd hνp hK hj hP𝔮 hC hjν e he he𝔪 he𝔮 heK
  -- `K` acts continuously on `𝔪*`, as on the first factor of `𝔪* × V`, hence `ℝ`-linearly.
  have : ContinuousSMul K (StrongDual ℝ 𝔪 × V) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) ∞
  have : ContinuousConstSMul K (StrongDual ℝ 𝔪) := ⟨fun k ↦ continuous_fst.comp
    ((continuous_const_smul k).comp (continuous_id.prodMk continuous_const :
      Continuous fun a : StrongDual ℝ 𝔪 ↦ (a, (0 : V))))⟩
  have := ContinuousConstSMul.smulCommClass_real K (StrongDual ℝ 𝔪)
  -- `K` acts on `V` by symplectomorphisms since it preserves the fibre form.
  refine ⟨Φ.source, Φ.open_source, hp, fun g x hx ↦ (hΦG g x hx).1, fun x hx hμx ↦ ?_⟩
  rw [← SetLike.coe_injective hK]
  exact setOf_mem_source_and_apply_eq_and_exists_stabilizer_smul_eq_subset_closure
    (fun k ↦ (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)) hν hKc
    Φ.toOpenPartialHomeomorph hΦG hΦμ hx hμx

end TauCeti.CotangentBundle
