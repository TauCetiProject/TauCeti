/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
public import TauCeti.LinearAlgebra.LinearPMap.Restrict
public import TauCeti.Topology.Algebra.Module.LinearPMap.Intertwining
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.InnerProductSpace.Projection.Inner
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Intertwining

/-!
# Reducing subspaces of partial linear maps

A subspace `U` of an inner-product space, admitting an orthogonal projection `P`, reduces a
partial linear map `A` when `P` maps `dom A` into itself and both `U` and `Uᗮ` are invariant
under `A`. Then every domain vector splits as `P x + (x - P x)` with both summands in the domain,
and `A` acts diagonally with respect to `E = U ⊕ Uᗮ`. For an everywhere-defined map this is
reduction in the sense of `Submodule.IsReducing`.

The reduced part `A.restrict hR.isInvariant.apply_mem : U →ₗ.[𝕜] U` inherits the properties of
`A` that matter for spectral theory: it is densely defined when `A` is, closed when `A` is
(`LinearPMap.IsClosed.restrict`), symmetric when `A` is, and self-adjoint when `A` is. The last
statement is what lets the spectral theory of a self-adjoint operator be split along an
orthogonal decomposition into reducing subspaces. A compact resolvent also passes to the reduced
part: the projection onto `U` commutes with every resolvent of `A`, so each resolvent maps `U` into
itself and its restriction to `U` is the resolvent of the reduced part, compact when the resolvent
of `A` is.

Reducing subspaces also govern eigenspaces. Let a linear isometry `J : E → F` identify `A` with
the part of `B` over the range of `J`, in the sense that `(J u, J w)` lies on the graph of `B`
exactly when `(u, w)` lies on the graph of `A`. Then `J` maps each eigenspace `ker (A - μ)` onto
the part of `ker (B - μ)` in the range of `J`. If the range of `J` reduces `B`, the projection
onto it maps `ker (B - μ)` into itself, so `ker (B - μ)` splits along the range of `J` and its
orthogonal complement, and `J` intertwines the orthogonal projections onto the two eigenspaces.
This is how spectral projections transplant along an isometric identification of `A` with the
reduced part of `B`, for instance along the normalized pullback of a finite covering.

## Main definitions

* `LinearPMap.IsReducing A U`: the subspace `U` reduces the partial linear map `A`.

## Main results

* `LinearPMap.IsReducing.orthogonal`: if `U` reduces `A`, so does `Uᗮ`.
* `LinearPMap.IsFormalAdjoint.isReducing_of_le_ker`: a subspace of the kernel of a symmetric map
  reduces it.
* `LinearPMap.isReducing_top`: the whole space reduces every partial linear map.
* `LinearPMap.IsReducing.inner_apply_eq_add_starProjection`: the form `⟪A x, y⟫` splits along
  `U ⊕ Uᗮ`.
* `LinearPMap.IsReducing.mul_norm_starProjection_sq_add_le_re_inner`: lower bounds of
  `re ⟪A x, x⟫` on `U` and on `Uᗮ` add up to a bound on the whole domain.
* `LinearPMap.isReducing_iff_starProjection_mem_graph`: `U` reduces `A` exactly when the
  orthogonal projection onto `U` commutes with `A`.
* `LinearPMap.isReducing_iff_intertwines_starProjection`: equivalently, the orthogonal projection
  onto `U` intertwines `A` with itself.
* `LinearPMap.isReducing_toPMap_top_iff`: for everywhere-defined maps, reduction agrees with
  `Submodule.IsReducing`.
* `LinearPMap.IsReducing.apply_orthogonalProjectionOnto_of_toPMap_top_eq_restrict`: if an
  everywhere-defined linear map `T` equals the reduced restriction of `A`, then the orthogonal
  projection onto `U` intertwines `A` with `T`.
* `LinearPMap.IsReducing.dense_restrict_domain`: the reduced part of a densely defined map is
  densely defined.
* `LinearPMap.IsFormalAdjoint.restrict`: the restriction of a symmetric map to an invariant
  subspace is symmetric.
* `LinearPMap.IsReducing.isSelfAdjoint_restrict`: the reduced part of a self-adjoint map is
  self-adjoint.
* `LinearPMap.IsReducing.hasCompactResolvent_restrict`: the reduced part of a map with compact
  resolvent has compact resolvent.
* `LinearPMap.IsReducing.apply_starProjection_ker_subScalar`: if a linear isometry `J` with
  `(J u, J w) ∈ graph B ↔ (u, w) ∈ graph A` has range reducing `B`, then `J` intertwines the
  orthogonal projections onto the eigenspaces `ker (A - μ)` and `ker (B - μ)`.

## References

K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Section 1.4.
-/

public section

namespace LinearPMap

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A subspace `U` admitting an orthogonal projection reduces a partial linear map `A` when the
orthogonal projection onto `U` maps `dom A` into itself and both `U` and `Uᗮ` are invariant
under `A`. -/
structure IsReducing (A : E →ₗ.[𝕜] E) (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] :
    Prop where
  /-- The orthogonal projection onto `U` preserves the domain. -/
  starProjection_mem_domain {x : E} : x ∈ A.domain → U.starProjection x ∈ A.domain
  /-- The subspace is invariant. -/
  isInvariant : A.IsInvariant U
  /-- The orthogonal complement is invariant. -/
  isInvariant_orthogonal : A.IsInvariant Uᗮ

/-- The restriction of a symmetric partial linear map to an invariant subspace is symmetric. -/
theorem IsFormalAdjoint.restrict {A : E →ₗ.[𝕜] E} {U : Submodule 𝕜 E}
    (hA : A.IsFormalAdjoint A) (hU : A.IsInvariant U) :
    (A.restrict hU.apply_mem).IsFormalAdjoint (A.restrict hU.apply_mem) := fun x y ↦ by
  simp only [Submodule.coe_inner, coe_restrict_apply]
  exact hA ⟨x, (mem_restrict_domain _).1 x.property⟩ ⟨y, (mem_restrict_domain _).1 y.property⟩

variable {A : E →ₗ.[𝕜] E} {U : Submodule 𝕜 E} [U.HasOrthogonalProjection]

/-- The orthogonal projection onto the complement of a reducing subspace preserves the domain. -/
theorem IsReducing.sub_starProjection_mem_domain (hR : A.IsReducing U) {x : E}
    (hx : x ∈ A.domain) : x - U.starProjection x ∈ A.domain :=
  A.domain.sub_mem hx (hR.starProjection_mem_domain hx)

/-- The orthogonal complement of a reducing subspace is reducing. -/
theorem IsReducing.orthogonal (hR : A.IsReducing U) : A.IsReducing Uᗮ where
  starProjection_mem_domain hx := by
    rw [Submodule.starProjection_orthogonal_val]
    exact hR.sub_starProjection_mem_domain hx
  isInvariant := hR.isInvariant_orthogonal
  isInvariant_orthogonal := by
    rw [Submodule.orthogonal_orthogonal]
    exact hR.isInvariant

/-- The orthogonal complement reduces a partial linear map exactly when the subspace does. -/
theorem isReducing_orthogonal_iff : A.IsReducing Uᗮ ↔ A.IsReducing U := by
  refine ⟨fun h ↦ ⟨fun {x} hx ↦ ?_, ?_, h.isInvariant⟩, IsReducing.orthogonal⟩
  · rw [← sub_sub_cancel x (U.starProjection x), ← Submodule.starProjection_orthogonal_val]
    exact h.sub_starProjection_mem_domain hx
  · simpa only [Submodule.orthogonal_orthogonal] using h.isInvariant_orthogonal

/-- **Subspaces of the kernel reduce a symmetric map.** A subspace `U` of the kernel of a symmetric
partial linear map `A` that admits an orthogonal projection reduces `A`: the projection onto `U`
takes values in `ker A ⊆ dom A`, the map `A` vanishes on `U`, and the values of `A` are orthogonal
to `ker A`, hence to `U`. -/
theorem IsFormalAdjoint.isReducing_of_le_ker (hA : A.IsFormalAdjoint A) (hU : U ≤ A.ker) :
    A.IsReducing U where
  starProjection_mem_domain _ := ker_le_domain (hU (U.starProjection_apply_mem _))
  isInvariant := isInvariant_iff.2 fun x hx ↦ by
    rw [coe_mem_ker_iff.1 (hU hx)]
    exact U.zero_mem
  isInvariant_orthogonal := isInvariant_iff.2 fun x _ ↦
    Submodule.orthogonal_le hU (hA.apply_mem_orthogonal_ker x)

/-- **Reduction is commutation with the projection.** A subspace reduces a partial linear map
exactly when the orthogonal projection `P` onto it commutes with the map: `P × P` sends the graph
into itself, that is, `P` preserves the domain and `A (P x) = P (A x)` for every `x ∈ dom A`. -/
theorem isReducing_iff_starProjection_mem_graph :
    A.IsReducing U ↔
      ∀ x y, (x, y) ∈ A.graph → (U.starProjection x, U.starProjection y) ∈ A.graph := by
  refine ⟨fun hR x y hxy ↦ ?_, fun h ↦
    ⟨fun {x} hx ↦ ?_, isInvariant_iff.2 fun x hx ↦ ?_, isInvariant_iff.2 fun x hx ↦ ?_⟩⟩
  · obtain ⟨z, rfl, rfl⟩ := A.mem_graph_iff.1 hxy
    let p : A.domain := ⟨_, hR.starProjection_mem_domain z.property⟩
    let q : A.domain := ⟨_, hR.sub_starProjection_mem_domain z.property⟩
    have hsplit : A z = A p + A q := by
      rw [← map_add]
      congr 1
      exact Subtype.ext (add_sub_cancel _ _).symm
    have hp : A p ∈ U := hR.isInvariant.apply_mem p (U.starProjection_apply_mem z)
    have hq : A q ∈ Uᗮ :=
      hR.isInvariant_orthogonal.apply_mem q (U.sub_starProjection_mem_orthogonal z)
    rw [hsplit, ContinuousLinearMap.map_add, Submodule.starProjection_eq_self_iff.2 hp,
      (U.starProjection_apply_eq_zero_iff).2 hq, add_zero]
    exact A.mem_graph p
  · exact mem_domain_of_mem_graph (h x _ (A.mem_graph ⟨x, hx⟩))
  · have hg := h _ _ (A.mem_graph x)
    rw [Submodule.starProjection_eq_self_iff.2 hx] at hg
    rw [A.mem_graph_snd_inj (A.mem_graph x) hg rfl]
    exact U.starProjection_apply_mem _
  · have hg := h _ _ (A.mem_graph x)
    rw [(U.starProjection_apply_eq_zero_iff).2 hx] at hg
    exact (U.starProjection_apply_eq_zero_iff).1 (A.graph_fst_eq_zero_snd hg rfl)

/-- The whole space reduces every partial linear map. -/
@[simp]
theorem isReducing_top (A : E →ₗ.[𝕜] E) : A.IsReducing ⊤ :=
  isReducing_iff_starProjection_mem_graph.2 fun x y hxy ↦ by
    simpa only [Submodule.starProjection_eq_self_iff.2 (Submodule.mem_top : x ∈ ⊤),
      Submodule.starProjection_eq_self_iff.2 (Submodule.mem_top : y ∈ ⊤)] using hxy

/-- **The sesquilinear form splits along a reducing subspace.** If `U` reduces `A` and `P` is the
orthogonal projection onto `U`, then `⟪A x, y⟫` is the sum of `⟪A (P x), P y⟫` and
`⟪A (x - P x), y - P y⟫` for every `x` in the domain of `A` and every `y`. -/
theorem IsReducing.inner_apply_eq_add_starProjection (hR : A.IsReducing U) (x : A.domain) (y : E) :
    ⟪A x, y⟫_𝕜 =
      ⟪A ⟨_, hR.starProjection_mem_domain x.property⟩, U.starProjection y⟫_𝕜 +
        ⟪A ⟨_, hR.sub_starProjection_mem_domain x.property⟩, y - U.starProjection y⟫_𝕜 := by
  set p : A.domain := ⟨_, hR.starProjection_mem_domain x.property⟩
  set q : A.domain := ⟨_, hR.sub_starProjection_mem_domain x.property⟩
  have hx : x = p + q := Subtype.ext (add_sub_cancel _ _).symm
  rw [← Submodule.starProjection_orthogonal_val,
    Submodule.inner_starProjection_right_of_mem
      (hR.isInvariant.apply_mem p (U.starProjection_apply_mem x)),
    Submodule.inner_starProjection_right_of_mem
      (hR.isInvariant_orthogonal.apply_mem q (U.sub_starProjection_mem_orthogonal x)),
    ← inner_add_left, ← map_add, ← hx]

/-- **Lower bounds add up along a reducing subspace.** Let `U` reduce `A`, let `P` be the orthogonal
projection onto `U`, and let `re ⟪A x, x⟫` be at least `t * ‖x‖ ^ 2` on `dom A ∩ U` and at least
`s * ‖x‖ ^ 2` on `dom A ∩ Uᗮ`. Then `t * ‖P x‖ ^ 2 + s * ‖x - P x‖ ^ 2 ≤ re ⟪A x, x⟫` for every `x`
in the domain of `A`. -/
theorem IsReducing.mul_norm_starProjection_sq_add_le_re_inner (hR : A.IsReducing U) {t s : ℝ}
    (ht : ∀ x : A.domain, (x : E) ∈ U → t * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜)
    (hs : ∀ x : A.domain, (x : E) ∈ Uᗮ → s * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜)
    (x : A.domain) :
    t * ‖U.starProjection (x : E)‖ ^ 2 + s * ‖(x : E) - U.starProjection (x : E)‖ ^ 2 ≤
      RCLike.re ⟪A x, (x : E)⟫_𝕜 := by
  rw [hR.inner_apply_eq_add_starProjection x x, _root_.map_add]
  exact add_le_add
    (ht ⟨_, hR.starProjection_mem_domain x.property⟩ (U.starProjection_apply_mem _))
    (hs ⟨_, hR.sub_starProjection_mem_domain x.property⟩ (U.sub_starProjection_mem_orthogonal _))

/-- **Reduction is self-intertwining of the projection.** A subspace reduces a partial linear map
exactly when the orthogonal projection onto it intertwines the map with itself. -/
theorem isReducing_iff_intertwines_starProjection :
    A.IsReducing U ↔ A.Intertwines A U.starProjection := by
  rw [isReducing_iff_starProjection_mem_graph, intertwines_iff_forall_mem_graph]
  exact ⟨fun h p hp ↦ h p.1 p.2 hp, fun h x y hxy ↦ h (x, y) hxy⟩

/-- For an everywhere-defined linear map, reduction in the sense of partial linear maps is
reduction in the sense of `Submodule.IsReducing`. -/
theorem isReducing_toPMap_top_iff (f : Module.End 𝕜 E) :
    (f.toPMap ⊤).IsReducing U ↔ U.IsReducing f := by
  rw [Submodule.isReducing_iff, ← isInvariant_toPMap_top_iff, ← isInvariant_toPMap_top_iff]
  exact ⟨fun h ↦ ⟨h.isInvariant, h.isInvariant_orthogonal⟩,
    fun h ↦ ⟨fun _ ↦ Submodule.mem_top, h.1, h.2⟩⟩

/-- If an everywhere-defined linear map `T` on a reducing subspace `U` agrees with the reduced
restriction of `A`, then the orthogonal projection onto `U` intertwines `A` with `T`. -/
theorem IsReducing.apply_orthogonalProjectionOnto_of_toPMap_top_eq_restrict
    (hR : A.IsReducing U) {T : U →ₗ[𝕜] U}
    (hT : T.toPMap ⊤ = A.restrict hR.isInvariant.apply_mem) (x : A.domain) :
    T (U.orthogonalProjectionOnto x) = U.orthogonalProjectionOnto (A x) := by
  apply Subtype.ext
  rw [coe_apply_of_toPMap_top_eq_restrict hT]
  simpa only [Submodule.coe_orthogonalProjectionOnto_apply] using
    ((isReducing_iff_intertwines_starProjection.1 hR).apply_eq x).symm

/-- The reduced part of a densely defined partial linear map is densely defined. -/
theorem IsReducing.dense_restrict_domain (hR : A.IsReducing U) (hA : Dense (A.domain : Set E)) :
    Dense ((A.restrict hR.isInvariant.apply_mem).domain : Set U) := by
  have hP : DenseRange U.orthogonalProjectionOnto :=
    Function.Surjective.denseRange fun v ↦ ⟨v, U.orthogonalProjectionOnto_mem_subspace_eq_self v⟩
  refine (hP.dense_image U.orthogonalProjectionOnto.continuous hA).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, mem_restrict_domain, Submodule.coe_orthogonalProjectionOnto_apply]
  exact hR.starProjection_mem_domain hx

/-- A vector of a reducing subspace in the domain of the adjoint of the reduced part lies in the
domain of the adjoint: for `x ∈ dom A`, the component `x - P x ∈ Uᗮ` is sent into `Uᗮ`, which is
orthogonal to `y`, so only the component `P x` in the domain of the reduced part contributes. -/
private theorem IsReducing.coe_mem_adjoint_domain [CompleteSpace E] {U : Submodule 𝕜 E}
    [CompleteSpace U] (hR : A.IsReducing U) (hA : Dense (A.domain : Set E)) {y : U}
    (hy : y ∈ (A.restrict hR.isInvariant.apply_mem)†.domain) : (y : E) ∈ A†.domain := by
  set z : U := (A.restrict hR.isInvariant.apply_mem)† ⟨y, hy⟩
  refine mem_adjoint_domain_of_exists _ ⟨z, fun x ↦ ?_⟩
  have hp := hR.starProjection_mem_domain x.property
  have hq := hR.sub_starProjection_mem_domain x.property
  have hsplit : A x = A ⟨_, hp⟩ + A ⟨_, hq⟩ := by
    rw [← map_add]
    congr 1
    exact Subtype.ext (add_sub_cancel _ _).symm
  have hzx : ⟪(z : E), (x : E)⟫_𝕜 = ⟪(z : E), U.starProjection x⟫_𝕜 := by
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr z.property]
  have hy0 : ⟪(y : E), A ⟨_, hq⟩⟫_𝕜 = 0 :=
    Submodule.inner_right_of_mem_orthogonal y.property
      (hR.isInvariant_orthogonal.apply_mem _ (U.sub_starProjection_mem_orthogonal x))
  have hz := adjoint_isFormalAdjoint (hR.dense_restrict_domain hA) ⟨y, hy⟩
    ⟨⟨_, U.starProjection_apply_mem x⟩, (mem_restrict_domain _).2 hp⟩
  rw [hsplit, inner_add_right, hy0, add_zero, hzx]
  simpa only [Submodule.coe_inner, coe_restrict_apply] using hz

/-- **Reduced parts of self-adjoint operators.** The reduced part of a self-adjoint partial linear
map along a reducing closed subspace is self-adjoint. -/
theorem IsReducing.isSelfAdjoint_restrict [CompleteSpace E] {U : Submodule 𝕜 E}
    [CompleteSpace U] (hR : A.IsReducing U) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (A.restrict hR.isInvariant.apply_mem) := by
  have hB := (hA.isFormalAdjoint.restrict hR.isInvariant).le_adjoint
    (hR.dense_restrict_domain hA.dense_domain)
  rw [isSelfAdjoint_def]
  refine (eq_of_le_of_domain_eq hB (le_antisymm hB.1 fun y hy ↦ ?_)).symm
  have hyA := hR.coe_mem_adjoint_domain hA.dense_domain hy
  rw [isSelfAdjoint_def.mp hA] at hyA
  exact (mem_restrict_domain _).2 hyA

/-- A bounded operator on an invariant closed subspace whose full-domain partial map equals the
restriction of a formally self-adjoint (symmetric) partial operator is itself self-adjoint. -/
theorem IsInvariant.isSelfAdjoint_of_toPMap_top_eq_restrict {U : Submodule 𝕜 E}
    [CompleteSpace U] (hU : A.IsInvariant U) (hA : A.IsFormalAdjoint A) {T : U →L[𝕜] U}
    (hTeq : (T : U →ₗ[𝕜] U).toPMap ⊤ = A.restrict hU.apply_mem) :
    IsSelfAdjoint T := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  have hsym := (hTeq ▸ hA.restrict hU) ⟨v, Submodule.mem_top⟩ ⟨w, Submodule.mem_top⟩
  simpa [LinearMap.toPMap_apply] using hsym

/-- A resolvent of a partial linear map maps every reducing subspace into itself. -/
theorem IsReducing.apply_mem_of_isResolventAt (hR : A.IsReducing U) {z : 𝕜} {T : E →L[𝕜] E}
    (hT : A.IsResolventAt z T) {x : E} (hx : x ∈ U) : T x ∈ U := by
  have h := DFunLike.congr_fun
    ((isReducing_iff_intertwines_starProjection.1 hR).comp_eq_of_isResolventAt hT hT) x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.starProjection_eq_self_iff.2 hx] at h
  rw [← h]
  exact U.starProjection_apply_mem _

/-- The restriction of a resolvent of a partial linear map to a reducing subspace is a resolvent
of the reduced part. -/
theorem IsReducing.isResolventAt_restrict (hR : A.IsReducing U) {z : 𝕜} {T : E →L[𝕜] E}
    (hT : A.IsResolventAt z T) :
    (A.restrict hR.isInvariant.apply_mem).IsResolventAt z
      (T.restrict fun _ ↦ hR.apply_mem_of_isResolventAt hT) where
  mem_domain y := (mem_restrict_domain _).2 (hT.mem_domain y)
  smul_sub_apply y := Subtype.ext <| by
    simpa only [Submodule.coe_sub, Submodule.coe_smul, coe_restrict_apply,
      ContinuousLinearMap.coe_restrict_apply] using hT.smul_sub_apply y
  apply_smul_sub x := Subtype.ext <| by
    simpa only [Submodule.coe_sub, Submodule.coe_smul, coe_restrict_apply,
      ContinuousLinearMap.coe_restrict_apply] using
      hT.apply_smul_sub ⟨x, (mem_restrict_domain _).1 x.property⟩

/-- **Reduced parts of operators with compact resolvent.** The reduced part of a partial linear map
with compact resolvent along a reducing subspace has compact resolvent. -/
theorem IsReducing.hasCompactResolvent_restrict (hR : A.IsReducing U)
    (hA : A.HasCompactResolvent) : (A.restrict hR.isInvariant.apply_mem).HasCompactResolvent := by
  obtain ⟨z, hz, hc⟩ := hasCompactResolvent_def.1 hA
  have hT := hR.isResolventAt_restrict (isResolventAt_resolvent hz)
  refine HasCompactResolvent.of_isCompactOperator_resolvent hT.mem_continuousResolventSet ?_
  rw [resolvent_eq_of_isResolventAt hT]
  exact hc.restrict (fun _ ↦ hR.apply_mem_of_isResolventAt (isResolventAt_resolvent hz))
    U.isClosed_of_hasOrthogonalProjection

end LinearPMap

/-! ### Eigenspace projections along a reduced isometric embedding -/

namespace LinearPMap

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Eigenspace projections along a reduced isometric embedding.** Let a linear isometry
`J : E → F` identify `A` with the part of `B` over its range, in the sense that `(J u, J w)` lies on
the graph of `B` exactly when `(u, w)` lies on the graph of `A`, and let the range of `J` reduce
`B`. Then `J` intertwines the orthogonal projections `Π^A_μ` and `Π^B_μ` onto the eigenspaces
`ker (A - μ I)` and `ker (B - μ I)`: `J (Π^A_μ f) = Π^B_μ (J f)`. -/
theorem IsReducing.apply_starProjection_ker_subScalar {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}
    {J : E →ₗᵢ[𝕜] F} [(LinearMap.range J.toLinearMap).HasOrthogonalProjection]
    (hR : B.IsReducing (LinearMap.range J.toLinearMap))
    (hJ : ∀ u w, (J u, J w) ∈ B.graph ↔ (u, w) ∈ A.graph) (μ : 𝕜)
    [(A.subScalar μ).ker.HasOrthogonalProjection] [(B.subScalar μ).ker.HasOrthogonalProjection]
    (f : E) :
    J ((A.subScalar μ).ker.starProjection f) = (B.subScalar μ).ker.starProjection (J f) := by
  set U := LinearMap.range J.toLinearMap
  set K := (A.subScalar μ).ker
  have hmap := map_ker_subScalar_eq_ker_subScalar_inf_range (J := J.toLinearMap) hJ μ
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hmap.le (Submodule.mem_map_of_mem (K.starProjection_apply_mem f))).1 fun e he ↦ ?_).symm
  -- the projection of the eigenvector `e` onto the range of `J` is an eigenvector `J e'`
  have hPe : U.starProjection e ∈ (B.subScalar μ).ker ⊓ U := by
    refine Submodule.mem_inf.2 ⟨?_, U.starProjection_apply_mem e⟩
    rw [mem_ker_subScalar_iff_mem_graph] at he
    rw [mem_ker_subScalar_iff_mem_graph, ← U.starProjection.map_smul]
    exact isReducing_iff_starProjection_mem_graph.1 hR _ _ he
  obtain ⟨e', he', he'e⟩ := hmap.ge hPe
  -- `J (f - Π f)` lies in the range of `J`, so only the component `J e'` of `e` contributes
  have hJU : J (f - K.starProjection f) ∈ U := LinearMap.mem_range_self J.toLinearMap _
  rw [LinearIsometry.coe_toLinearMap, ← J.map_sub, ← Submodule.starProjection_eq_self_iff.2 hJU,
    Submodule.inner_starProjection_left_eq_right, ← he'e, LinearIsometry.coe_toLinearMap,
    LinearIsometry.inner_map_map]
  exact K.starProjection_inner_eq_zero f e' he'

end LinearPMap
