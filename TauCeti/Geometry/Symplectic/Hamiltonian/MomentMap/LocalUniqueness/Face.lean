/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Face
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Fiber
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalCone
import TauCeti.Analysis.Convex.Star

/-!
# The local data of a symplectic toric manifold over a point of its moment polytope

Let a compact commutative Lie group `G` act smoothly and effectively on a compact connected
symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map `μ : M → 𝔤*` and
`dim M = 2 dim G`: a symplectic toric manifold. Its moment polytope is `Δ = conv μ(M)`, which is
`μ(M)` itself by the convexity theorem. This file shows that near a point `μ(x)` the polytope is
the translated local cone of Hilgert, Neeb and Plank,

`Δ = μ(x) + C_x` near `μ(x)`

(`TauCeti.SmoothTwoForm.HamiltonianTorusData.convexHull_range_eventuallyEq_vadd_localCone`), where
the local cone `C_x` (`TauCeti.localCone`) consists of the covectors whose values on the isotropy
algebra `𝔤_x` are half the Hessians at `x` of the components `μ^ξ`, `ξ ∈ 𝔤_x`, on a single tangent
vector. The moment map sends the neighbourhoods of `x` onto the neighbourhoods of `μ(x)` in
`μ(x) + C_x` (`TauCeti.SmoothTwoForm.IsMomentMap.map_nhds_eq_nhdsWithin_vadd_localCone`); since the
fibre of `μ` through `x` is the orbit of `x`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.preimage_singleton_eq_orbit`) and `μ` is invariant,
compactness of `M` makes every point of `M` with image near `μ(x)` a translate of a point near `x`.
So the image of all of `M` near `μ(x)` is the image of a neighbourhood of `x`.

Consequently the polytope near a value determines the linear data of the action over it. Let
`(M₁, σ₁, μ₁)` and `(M₂, σ₂, μ₂)` be two symplectic toric manifolds for the same group, and let
`x₁ ∈ M₁` and `x₂ ∈ M₂` have the same image `c = μ₁(x₁) = μ₂(x₂)`, near which the two polytopes
agree. Then:

* **the local cones agree**, `C_{x₁} = C_{x₂}`
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.localCone_eq_of_convexHull_range_eventuallyEq`):
  the translated cones `c + C_{x₁}` and `c + C_{x₂}` agree near `c`, and the local cones are cones
  (`TauCeti.smul_mem_localCone`), so they agree everywhere;
* **the isotropy algebras and the stabilizers agree**, `𝔤_{x₁} = 𝔤_{x₂}` and `G_{x₁} = G_{x₂}`, for
  a connected group
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.isotropy_eq_of_convexHull_range_eventuallyEq`,
  `TauCeti.SmoothTwoForm.HamiltonianTorusData.stabilizer_eq_of_convexHull_range_eventuallyEq`):
  the isotropy algebra of a point is the annihilator of the two-sided directions of the polytope
  at its image (`TauCeti.SmoothTwoForm.IsMomentMap.mem_isotropy_iff_forall`), and the two-sided
  directions only depend on the polytope near that image. This comparison only uses
  `dim M ≤ 2 dim G`, and is stated for manifolds modelled on their model vector spaces, as is that
  characterization.

These are the comparisons of the linear data at two points over the same point of a face of the
polytope, the first step of the local models over the faces in the uniqueness half of Delzant's
classification. At a vertex the stabilizer is the whole group and the comparison of the weights is
`TauCeti.SmoothTwoForm.IsMomentMap.exists_partialDiffeomorph_of_convexHull_range_eventuallyEq`;
over the interior of the polytope the stabilizer is trivial
(`exists_partialDiffeomorph_of_mem_interior_convexHull_range`, in the namespace
`TauCeti.SmoothTwoForm.HamiltonianTorusData`).

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`.

* `convexHull_range_eventuallyEq_vadd_localCone`: near `μ(x)` the moment polytope is
  `μ(x) + C_x`.
* `localCone_eq_of_convexHull_range_eventuallyEq`: polytopes agreeing near a common value give
  equal local cones there.
* `isotropy_eq_of_convexHull_range_eventuallyEq`, `stabilizer_eq_of_convexHull_range_eventuallyEq`:
  they give equal isotropy algebras and equal stabilizers.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* J. Hilgert, K.-H. Neeb and W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Math. 94 (1994), 129–180, Theorem 4.1 (the local cones of a moment map).
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (uniqueness by gluing local models
  over the faces of the polytope).
-/

public section

open Filter Function Module Set Topology
open scoped Manifold ContDiff Pointwise

namespace TauCeti.SmoothTwoForm.HamiltonianTorusData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G]

/-! ### The polytope near a point is the translated local cone -/

section Germ

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  [FaithfulSMul G M] {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **The moment polytope near a point is the translated local cone.** Let a compact commutative
Lie group `G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)`
without boundary, preserving `σ`, with invariant moment map `μ` and `dim M = 2 dim G`. Then near
`μ(x)` the moment polytope `conv μ(M)`, read in the continuous dual `𝔤*`, is the translate
`μ(x) + C_x` of the local cone at `x` (`TauCeti.localCone`). -/
theorem convexHull_range_eventuallyEq_vadd_localCone (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) (x : M) :
    convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))
      =ᶠ[𝓝 (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)]
      (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) +ᵥ localCone I' μ x := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  rw [(h.toIsMomentMap.convex_range_toContinuousLinearMap hσ h.mpullback_smul).convexHull_eq]
  have hmap := h.toIsMomentMap.map_nhds_eq_nhdsWithin_vadd_localCone hσ h.mpullback_smul x
  have hcont : Continuous fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) :=
    h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous
  set μ' : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y) with hμ'
  -- Near `x`, `μ` takes its values in the translated local cone.
  have hU : μ' ⁻¹' (μ' x +ᵥ localCone I' μ x) ∈ 𝓝 x := by
    rw [← mem_map, hmap]
    exact self_mem_nhdsWithin
  obtain ⟨U, hUC, hUo, hxU⟩ := mem_nhds_iff.1 hU
  -- So does it on the saturation `O` of `U`, an open set containing the orbit of `x`.
  set O := ⋃ g : G, g • U with hO
  have hOo : IsOpen O := isOpen_iUnion fun g ↦ hUo.smul g
  have hOC (y : M) (hy : y ∈ O) : μ' y ∈ μ' x +ᵥ localCone I' μ x := by
    obtain ⟨g, z, hz, rfl⟩ : ∃ g : G, ∃ z ∈ U, g • z = y := by
      simpa only [hO, mem_iUnion, mem_smul_set] using hy
    simpa only [mem_preimage, hμ', h.apply_smul_eq] using hUC hz
  -- The fibre through `x` is the orbit of `x`, so the compact image of the complement of `O`
  -- misses `μ(x)`.
  have hK : μ' x ∉ μ' '' Oᶜ := by
    rintro ⟨z, hz, hzx⟩
    have hz' : z ∈ μ ⁻¹' {μ x} :=
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective hzx
    rw [h.preimage_singleton_eq_orbit hσ hdim x] at hz'
    obtain ⟨g, rfl⟩ := hz'
    exact hz (mem_iUnion.2 ⟨g, smul_mem_smul_set hxU⟩)
  have hV : (μ' '' Oᶜ)ᶜ ∈ 𝓝 (μ' x) :=
    (hOo.isClosed_compl.isCompact.image hcont).isClosed.isOpen_compl.mem_nhds hK
  have hrange : range μ' ∈ 𝓝[μ' x +ᵥ localCone I' μ x] (μ' x) := by
    rw [← hmap]
    exact mem_map.2 (univ_mem' fun y ↦ mem_range_self y)
  filter_upwards [hV, mem_nhdsWithin_iff_eventually.1 hrange] with ν hνV hν
  refine ⟨?_, hν⟩
  rintro ⟨z, rfl⟩
  exact hOC z (by_contra fun hz ↦ hνV ⟨z, hz, rfl⟩)

end Germ

/-! ### Comparing two symplectic toric manifolds over a common value -/

section Compare

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
  [CompactSpace M₁] [PreconnectedSpace M₁] [MulAction G M₁] [ContMDiffSMul I I₁ ∞ G M₁]
  [FaithfulSMul G M₁] {σ₁ : SmoothTwoForm I₁ M₁} {μ₁ : M₁ → Module.Dual ℝ (GroupLieAlgebra I G)}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
  [CompactSpace M₂] [PreconnectedSpace M₂] [MulAction G M₂] [ContMDiffSMul I I₂ ∞ G M₂]
  [FaithfulSMul G M₂] {σ₂ : SmoothTwoForm I₂ M₂} {μ₂ : M₂ → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Polytopes agreeing near a common value have the same local cones there.** Let `M₁` and `M₂`
be symplectic toric manifolds for the same compact commutative Lie group `G`, and let `x₁ ∈ M₁` and
`x₂ ∈ M₂` have the same moment image `c`, near which the two moment polytopes agree. Then the local
cones at `x₁` and `x₂` are equal. -/
theorem localCone_eq_of_convexHull_range_eventuallyEq (h₁ : σ₁.HamiltonianTorusData μ₁)
    (hσ₁ : σ₁.IsSymplectic) (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E)
    (h₂ : σ₂.HamiltonianTorusData μ₂) (hσ₂ : σ₂.IsSymplectic)
    (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) {x₁ : M₁} {x₂ : M₂} (hμ : μ₁ x₁ = μ₂ x₂)
    (hconv :
      convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E))
        =ᶠ[𝓝 (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ E)]
        convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₂ x) : StrongDual ℝ E))) :
    localCone I₁ μ₁ x₁ = localCone I₂ μ₂ x₂ := by
  have h₂x := h₂.convexHull_range_eventuallyEq_vadd_localCone hσ₂ hdim₂ x₂
  rw [← hμ] at h₂x
  -- Near `μ₁(x₁)`, both translated local cones are the common polytope.
  have hC := (h₁.convexHull_range_eventuallyEq_vadd_localCone hσ₁ hdim₁ x₁).symm.trans
    (hconv.trans h₂x)
  -- Two cones agreeing near their vertex agree: a small positive multiple of a covector of the
  -- first lies in the second, and so does the covector.
  have key {c : StrongDual ℝ E} {C C' : Set (StrongDual ℝ E)}
      (hCs : ∀ ν ∈ C, ∀ t : ℝ, 0 ≤ t → t • ν ∈ C) (hC's : ∀ ν ∈ C', ∀ t : ℝ, 0 ≤ t → t • ν ∈ C')
      (hCC' : c +ᵥ C =ᶠ[𝓝 c] c +ᵥ C') : C ⊆ C' := by
    intro ν hν
    have ht : Tendsto (fun t : ℝ ↦ c + t • ν) (𝓝[>] 0) (𝓝 c) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) c
        (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, htC, ht0⟩ := ((ht.eventually hCC'.mem_iff).and self_mem_nhdsWithin).exists
    have hν' : t • ν ∈ C' :=
      vadd_mem_vadd_set_iff.1 (htC.1 (vadd_mem_vadd_set (hCs ν hν t (le_of_lt ht0))))
    simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt ht0)] using
      hC's _ hν' t⁻¹ (inv_nonneg.2 (le_of_lt ht0))
  exact Subset.antisymm
    (key (fun ν hν t ht ↦ smul_mem_localCone hν ht) (fun ν hν t ht ↦ smul_mem_localCone hν ht) hC)
    (key (fun ν hν t ht ↦ smul_mem_localCone hν ht) (fun ν hν t ht ↦ smul_mem_localCone hν ht)
      hC.symm)

end Compare

/-! ### Equal isotropy algebras and stabilizers -/

section Isotropy

variable [PreconnectedSpace G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℝ, E₁) ∞ M₁] [T2Space M₁]
  [CompactSpace M₁] [PreconnectedSpace M₁] [MulAction G M₁] [ContMDiffSMul I 𝓘(ℝ, E₁) ∞ G M₁]
  [FaithfulSMul G M₁] {σ₁ : SmoothTwoForm 𝓘(ℝ, E₁) M₁}
  {μ₁ : M₁ → Module.Dual ℝ (GroupLieAlgebra I G)}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℝ, E₂) ∞ M₂] [T2Space M₂]
  [CompactSpace M₂] [PreconnectedSpace M₂] [MulAction G M₂] [ContMDiffSMul I 𝓘(ℝ, E₂) ∞ G M₂]
  [FaithfulSMul G M₂] {σ₂ : SmoothTwoForm 𝓘(ℝ, E₂) M₂}
  {μ₂ : M₂ → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Polytopes agreeing near a common value have the same isotropy algebras there.** Let a compact
connected commutative Lie group `G` act smoothly and effectively on compact connected symplectic
manifolds `M₁` and `M₂` without boundary, with moment maps `μ₁` and `μ₂` and
`dim Mⱼ ≤ 2 dim G`, and let `x₁ ∈ M₁` and `x₂ ∈ M₂` have the same moment image `c`, near which
the two moment polytopes agree. Then the isotropy algebras of `x₁` and `x₂` are equal. -/
theorem isotropy_eq_of_convexHull_range_eventuallyEq (h₁ : σ₁.HamiltonianTorusData μ₁)
    (hσ₁ : σ₁.IsSymplectic) (hdim₁ : finrank ℝ E₁ ≤ 2 * finrank ℝ E)
    (h₂ : σ₂.HamiltonianTorusData μ₂) (hσ₂ : σ₂.IsSymplectic)
    (hdim₂ : finrank ℝ E₂ ≤ 2 * finrank ℝ E) {x₁ : M₁} {x₂ : M₂} (hμ : μ₁ x₁ = μ₂ x₂)
    (hconv :
      convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E))
        =ᶠ[𝓝 (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ E)]
        convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₂ x) : StrongDual ℝ E))) :
    (InfinitesimalAction.fundamental I G 𝓘(ℝ, E₁) M₁).isotropy x₁ =
      (InfinitesimalAction.fundamental I G 𝓘(ℝ, E₂) M₂).isotropy x₂ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hr₁ := h₁.toIsMomentMap.convex_range_toContinuousLinearMap hσ₁ h₁.mpullback_smul
  have hr₂ := h₂.toIsMomentMap.convex_range_toContinuousLinearMap hσ₂ h₂.mpullback_smul
  rw [hr₁.convexHull_eq, hr₂.convexHull_eq] at hconv
  -- A covector `a` lies in the image of `μⱼ` exactly when it does in the continuous dual.
  have hmem₁ (a : Module.Dual ℝ (GroupLieAlgebra I G)) :
      a ∈ range μ₁ ↔ (LinearMap.toContinuousLinearMap a : StrongDual ℝ E) ∈
        range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) := by
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy ▸ rfl⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
    exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective hy
  have hmem₂ (a : Module.Dual ℝ (GroupLieAlgebra I G)) :
      a ∈ range μ₂ ↔ (LinearMap.toContinuousLinearMap a : StrongDual ℝ E) ∈
        range fun x ↦ (LinearMap.toContinuousLinearMap (μ₂ x) : StrongDual ℝ E) := by
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy ▸ rfl⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
    exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective hy
  -- The passage to the continuous dual is linear; its values are computed pointwise.
  have hadd (a v : Module.Dual ℝ (GroupLieAlgebra I G)) (ε : ℝ) :
      (LinearMap.toContinuousLinearMap (a + ε • v) : StrongDual ℝ E) =
        LinearMap.toContinuousLinearMap a + ε • LinearMap.toContinuousLinearMap v :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  have hsub (a v : Module.Dual ℝ (GroupLieAlgebra I G)) (ε : ℝ) :
      (LinearMap.toContinuousLinearMap (a - ε • v) : StrongDual ℝ E) =
        LinearMap.toContinuousLinearMap a - ε • LinearMap.toContinuousLinearMap v :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  -- A two-sided direction at `c` of a convex set is one of every set agreeing with it near `c`:
  -- the steps can be shrunk into the neighbourhood where the two sets agree.
  have key {c : StrongDual ℝ E} {S S' : Set (StrongDual ℝ E)} (hS : Convex ℝ S) (hc : c ∈ S)
      (hSS' : S =ᶠ[𝓝 c] S') (w : StrongDual ℝ E)
      (hw : ∃ ε : ℝ, 0 < ε ∧ c + ε • w ∈ S ∧ c - ε • w ∈ S) :
      ∃ ε : ℝ, 0 < ε ∧ c + ε • w ∈ S' ∧ c - ε • w ∈ S' := by
    obtain ⟨ε, hε, hp, hm⟩ := hw
    have hm' : c + ε • -w ∈ S := by rwa [smul_neg, ← sub_eq_add_neg]
    have hlim (u : StrongDual ℝ E) : Tendsto (fun t : ℝ ↦ c + t • u) (𝓝[>] 0) (𝓝 c) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) c
        (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨⟨htp, htm⟩, ht0⟩, htε⟩ :=
      (((((hlim w).eventually hSS'.mem_iff).and ((hlim (-w)).eventually hSS'.mem_iff)).and
        self_mem_nhdsWithin).and (Ioc_mem_nhdsGT hε)).exists
    have hmt := htm.1 ((hS.starConvex hc).add_smul_mem_of_le hm' (le_of_lt ht0) htε.2)
    rw [smul_neg, ← sub_eq_add_neg] at hmt
    exact ⟨t, ht0, htp.1 ((hS.starConvex hc).add_smul_mem_of_le hp (le_of_lt ht0) htε.2), hmt⟩
  -- So the two-sided directions of the two images at the common value agree.
  have hdir (v : Module.Dual ℝ (GroupLieAlgebra I G)) :
      (∃ ε : ℝ, 0 < ε ∧ μ₁ x₁ + ε • v ∈ range μ₁ ∧ μ₁ x₁ - ε • v ∈ range μ₁) ↔
        ∃ ε : ℝ, 0 < ε ∧ μ₂ x₂ + ε • v ∈ range μ₂ ∧ μ₂ x₂ - ε • v ∈ range μ₂ := by
    simp only [hmem₁, hmem₂, hadd, hsub, ← hμ]
    exact ⟨key hr₁ (mem_range_self x₁) hconv _,
      key hr₂ ⟨x₂, by rw [hμ]⟩ hconv.symm _⟩
  ext ξ
  rw [h₁.toIsMomentMap.mem_isotropy_iff_forall hσ₁ h₁.mpullback_smul hdim₁,
    h₂.toIsMomentMap.mem_isotropy_iff_forall hσ₂ h₂.mpullback_smul hdim₂]
  simp only [hdir]

/-- **Polytopes agreeing near a common value have the same stabilizers there.** Under the
hypotheses of `isotropy_eq_of_convexHull_range_eventuallyEq`, the points `x₁` and `x₂` have the
same stabilizer: both are the image under the exponential map of their common isotropy algebra. -/
theorem stabilizer_eq_of_convexHull_range_eventuallyEq (h₁ : σ₁.HamiltonianTorusData μ₁)
    (hσ₁ : σ₁.IsSymplectic) (hdim₁ : finrank ℝ E₁ ≤ 2 * finrank ℝ E)
    (h₂ : σ₂.HamiltonianTorusData μ₂) (hσ₂ : σ₂.IsSymplectic)
    (hdim₂ : finrank ℝ E₂ ≤ 2 * finrank ℝ E) {x₁ : M₁} {x₂ : M₂} (hμ : μ₁ x₁ = μ₂ x₂)
    (hconv :
      convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E))
        =ᶠ[𝓝 (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ E)]
        convexHull ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₂ x) : StrongDual ℝ E))) :
    MulAction.stabilizer G x₁ = MulAction.stabilizer G x₂ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine SetLike.coe_injective ?_
  rw [h₁.toIsMomentMap.coe_stabilizer_eq_image_mulInvariantExp hσ₁ h₁.mpullback_smul hdim₁,
    h₂.toIsMomentMap.coe_stabilizer_eq_image_mulInvariantExp hσ₂ h₂.mpullback_smul hdim₂,
    isotropy_eq_of_convexHull_range_eventuallyEq h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂ hμ hconv]

end Isotropy

end TauCeti.SmoothTwoForm.HamiltonianTorusData
