/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.LinearAlgebra.LinearPMap.Shift
public import TauCeti.LinearAlgebra.LinearPMap.SmulSub
public import TauCeti.Analysis.Normed.Operator.LinearPMap.SmulSub
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.RCLike.SesquilinearForm
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Formally self-adjoint partial linear maps and their shifts

For a formally self-adjoint partial linear map `A` on an inner-product space over an `RCLike`
field `𝕜` (Mathlib's `LinearPMap.IsFormalAdjoint A A`, the symmetric operators), the quadratic
form `⟪x, A x⟫` is real, so for a scalar `c` the shift `x ↦ c • x - A x` satisfies

`‖c • x - A x‖² = (im c)² ‖x‖² + ‖re c • x - A x‖²`.

For `im c ≠ 0` the shift is therefore bounded below by `|im c|`; if `A` is closed, its range is
closed (`LinearPMap.isClosed_range_smul_sub_of_norm_le`).  When `A` is self-adjoint, the range of a
shift that is bounded below is also dense, because a vector orthogonal to it is an eigenvector of
`A†` for the eigenvalue `conj c`
(`LinearPMap.forall_inner_smul_sub_eq_zero_iff_exists_adjoint_apply_eq`):
for real `c` the lower bound excludes such an eigenvector, and for nonreal `c` so does symmetry, a
symmetric operator having no nonreal eigenvalue
(`LinearPMap.IsFormalAdjoint.eq_zero_of_apply_eq_smul`).  Hence every shift of a self-adjoint
operator that is bounded below, at a real or nonreal scalar, is surjective
(`IsSelfAdjoint.smul_sub_surjective_of_norm_le`); in particular every nonreal shift is bijective
with bounded inverse (`IsSelfAdjoint.smul_sub_bijective`), so the resolvent set contains every
nonreal point.  The shifts `± i - A` are the classical deficiency operators, and
their surjectivity is the range condition that makes `± i • A` m-dissipative.

The file also provides the formal-adjointness and quadratic-form API of self-adjoint partial
linear maps used by the semigroup development.

## Main results

* `LinearPMap.IsFormalAdjoint.add`: formal adjointness is preserved by sums; in particular a sum
  of symmetric partial linear maps is symmetric.
* `LinearPMap.IsFormalAdjoint.inner_eq_of_mem_graph`: formal adjointness for points of the graphs,
  and `LinearPMap.IsFormalAdjoint.inner_eq_neg_of_mem_graph`: its antisymmetric form.
* `LinearPMap.IsFormalAdjoint.closure`: formal adjointness passes to closures; in particular the
  closure of a symmetric partial linear map is symmetric.
* `IsSelfAdjoint.isFormalAdjoint`: a self-adjoint partial linear map is formally self-adjoint.
* `LinearPMap.mem_graph_adjoint_iff`: for densely defined `A`, `(x, y)` lies on the graph of `A†`
  exactly when `⟪y, z⟫ = ⟪x, A z⟫` for every `z` in the domain of `A`, and
  `IsSelfAdjoint.mem_graph_iff_forall_inner_eq`: its self-adjoint case.
* `LinearPMap.IsFormalAdjoint.im_inner_self_apply`: the quadratic form of a formally self-adjoint
  map is real.
* `LinearPMap.IsFormalAdjoint.re_inner_apply_eq_zero_iff_apply_eq_zero`: for a symmetric operator
  with dense domain and `0 ≤ re ⟪A u, u⟫`, `re ⟪A u, u⟫ = 0` exactly when `A u = 0`.
* `LinearPMap.IsFormalAdjoint.re_inner_apply_eq_zero_iff` and
  `LinearPMap.IsFormalAdjoint.ker_eq_bot_of_mul_re_inner_le`: the quadratic form of a symmetric
  operator with dense domain, `0 ≤ re ⟪A u, u⟫` and `ker A = 0` is definite, so a form dominating
  it has trivial kernel.
* `LinearPMap.IsFormalAdjoint.norm_smul_sub_sq`: the square-sum identity for a shift, and the
  graph-norm lower bounds `abs_im_mul_norm_le_norm_smul_sub` (equivalently the resolvent bound
  `norm_le_inv_abs_im_mul_norm_smul_sub`) and `norm_apply_le_mul_norm_smul_sub`.
* `LinearPMap.IsFormalAdjoint.norm_apply_sq_le`: the interpolation inequality
  `‖A x‖ ^ 2 ≤ ‖x‖ ‖A (A x)‖` of a symmetric map.
* `LinearPMap.IsFormalAdjoint.two_mul_re_inner_sub_le`: the variational inequality of a
  symmetric map bounded below by `t`, with the quadratic form of the real shift `A - t` computed
  by `LinearPMap.re_inner_apply_sub_smul_self`.
* `LinearPMap.re_inner_subScalar_nonneg_of_lowerBound`: if `γ` is a lower bound of `A`, then
  `A - γ` has nonnegative quadratic form.
* `LinearPMap.sub_re_mul_norm_le_norm_smul_sub`: if `γ ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` at a vector `x` of
  the domain, then the shift `z - A` dominates `(γ - re z) ‖x‖` at `x`, for every scalar `z`.
* `LinearPMap.sub_mul_norm_le_norm_smul_sub` and `LinearPMap.norm_apply_le_max_mul_norm_smul_sub`:
  for a map bounded below by `γ` and real `t`, the shift `t - A` dominates `(γ - t) ‖x‖`, and
  for `t < γ` also `‖A x‖ / max 1 (|γ| / (γ - t))`.
* `LinearPMap.IsFormalAdjoint.eq_zero_of_apply_eq_smul`: a formally self-adjoint map has no
  eigenvector for a nonreal eigenvalue,
  `LinearPMap.IsFormalAdjoint.inner_apply_eq_mul_inner`: pairing an eigenvector `v` for `c` with
  `A x` gives `c * ⟪v, x⟫`, `LinearPMap.IsFormalAdjoint.inner_eq_zero_of_apply_eq_smul`: its
  eigenvectors for distinct eigenvalues are orthogonal, and
  `LinearPMap.IsFormalAdjoint.inner_commutator_eq_zero_of_apply_eq_smul`: an eigenvector of `A`
  has zero commutator expectation with any `B : E →ₗ.[𝕜] E` on `D(AB) ∩ D(BA)`.
* `LinearPMap.forall_inner_smul_sub_eq_zero_iff_exists_adjoint_apply_eq`: a vector is orthogonal
  to the range of the shift `c • x - A x` exactly when it is an eigenvector of the adjoint `A†` for
  the eigenvalue `conj c`, and
  `LinearPMap.denseRange_smul_sub_iff`: the shift has dense range exactly when `A†` has no nonzero
  eigenvector for `conj c`.
* `LinearPMap.orthogonal_range_eq_ker_adjoint`: for a densely defined `T`,
  `(range T)ᗮ = ker T†`, and `LinearPMap.topologicalClosure_range_eq_orthogonal_ker_adjoint`:
  `closure (range T) = (ker T†)ᗮ`; for a closed densely defined `T`,
  `LinearPMap.orthogonal_range_adjoint_eq_ker`: `(range T†)ᗮ = ker T` and
  `LinearPMap.topologicalClosure_range_adjoint_eq_orthogonal_ker`: `closure (range T†) = (ker T)ᗮ`.
* `LinearPMap.IsFormalAdjoint.range_le_orthogonal_ker` and `IsSelfAdjoint.orthogonal_range_eq_ker`:
  the range of a formal adjoint `S` of `T` is orthogonal to `ker T` (so the range of a symmetric
  map is orthogonal to its kernel, and `range T† ≤ (ker T)ᗮ`), and for a self-adjoint map
  `(range A)ᗮ = ker A`; `LinearPMap.range_adjoint_le_orthogonal_ker` and
  `LinearPMap.disjoint_range_adjoint_ker`: for every partial map `T`, dense or not,
  `range T† ≤ (ker T)ᗮ`, so `range T†` meets `ker T` only in `0`, and
  `LinearPMap.exists_mem_graph_of_mem_ker_of_mem_map_sup_range_adjoint` uses this to drop the
  `range S†` part of a vector of `ker S` when `range T ≤ ker S`;
  `LinearPMap.exists_coe_eq_sub_starProjection` removes the kernel
  component of a vector of the domain without changing its image.
* `LinearPMap.IsFormalAdjoint.mem_orthogonal_ker_of_apply_eq_smul`: an eigenvector of a
  symmetric map for a nonzero eigenvalue is orthogonal to the kernel.
* `IsSelfAdjoint.range_eq_orthogonal_ker`, `IsSelfAdjoint.exists_apply_eq_iff_mem_orthogonal_ker`
  and `IsSelfAdjoint.isCompl_ker_range`: for a self-adjoint operator with closed range on a
  Hilbert space, the range is `(ker A)ᗮ` (the Fredholm alternative), `A u = f` is solvable exactly
  when `f ⊥ ker A`, and `E = ker A ⊕ range A` is an orthogonal splitting.
* `IsSelfAdjoint.map_mem_orthogonal_ker_of_intertwines` and
  `IsSelfAdjoint.starProjection_ker_map_of_intertwines`: a continuous map `J`, possibly between
  spaces over different fields, with `A (J v) = J (T v)` on the domain of a self-adjoint `T` and
  `A` symmetric, sends `(ker T)ᗮ` into `(ker A)ᗮ`, and, if additive, carries the orthogonal
  projection onto `ker T` to that onto `ker A`. The example is `1 ⊗ ·` from a real operator to a
  complex one restricting to it.
* `IsSelfAdjoint.denseRange_smul_sub_of_norm_le` and
  `IsSelfAdjoint.smul_sub_surjective_of_norm_le`: the range of a shift of a self-adjoint operator
  that is bounded below is dense, and is the whole space.
* `LinearPMap.IsFormalAdjoint.isClosed_range_smul_sub`, `IsSelfAdjoint.denseRange_smul_sub` and
  `IsSelfAdjoint.smul_sub_surjective`: the range of a nonreal shift is closed (closed symmetric
  operator), dense and the whole space (self-adjoint operator).
* `LinearPMap.IsFormalAdjoint.smul_sub_injective` and `IsSelfAdjoint.smul_sub_bijective`: a
  nonreal shift is injective, and bijective for a self-adjoint operator.
* `LinearPMap.deficiencySubspace S z`: the deficiency subspace `N_z(S)`, the orthogonal complement
  of the range of the shift `conj z - S`; `LinearPMap.mem_deficiencySubspace_iff_adjoint`: for
  densely defined `S` on a Hilbert space it is the eigenspace `ker (S† - z)`, and
  `LinearPMap.deficiencySubspace_closure`: it does not change under closure;
  `LinearPMap.deficiencySubspace_eq_bot_iff_denseRange`: on a Hilbert space it vanishes exactly
  when `conj z - S` has dense range, and
  `LinearPMap.IsFormalAdjoint.deficiencySubspace_eq_bot_iff_smul_sub_surjective`: for closed
  symmetric `S` and nonreal `z` it vanishes exactly when `conj z - S` is surjective.
* `LinearPMap.adjoint_smul`: the adjoint of a nonzero scalar multiple is the conjugate multiple of
  the adjoint; `IsSelfAdjoint.ofReal_smul`: a nonzero real multiple of a self-adjoint operator is
  self-adjoint over any `RCLike` field; `dense_domain_of_adjoint_eq_neg` and
  `isSelfAdjoint_smul_of_adjoint_eq_neg`: a skew-adjoint partial linear map has dense domain, and
  its multiple by a nonzero purely imaginary scalar is self-adjoint.
* `LinearPMap.IsFormalAdjoint.adjoint_eq_of_smul_sub_surjective`: a formal adjoint `B` of `A` is
  the adjoint `A†` when the conjugate shifts `c - A` and `conj c - B` are surjective;
  `IsFormalAdjoint.adjoint_eq_neg_of_surjective_sub_add` is the skew-symmetric case `B = -A`,
  `c = 1`.
* `LinearPMap.IsFormalAdjoint.isSelfAdjoint_of_surjective_smul_sub` and
  `LinearPMap.IsFormalAdjoint.dense_domain_of_surjective_smul_sub` (and the `A + c • I` forms
  `isSelfAdjoint_of_surjective_add_smul`, `dense_domain_of_surjective_add_smul`): the symmetric
  real-shift case `B = A`, `im c = 0`, where surjectivity of a single real shift makes `A`
  self-adjoint and densely defined.
* `LinearPMap.IsFormalAdjoint.isSelfAdjoint_of_forall_mem_graph`: a symmetric operator whose graph
  contains the weak solutions, tested against some set of points of the graph, is self-adjoint.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Theorem VIII.3 (the basic criterion for self-adjointness).
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Chapter 5.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace LinearPMap

/-- Formal adjointness is preserved by sums: if `S₁` and `S₂` are formal adjoints of `T₁` and
`T₂`, then `S₁ + S₂` is a formal adjoint of `T₁ + T₂`. In particular a sum of symmetric partial
linear maps is symmetric. -/
theorem IsFormalAdjoint.add {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {T₁ T₂ : E →ₗ.[𝕜] F} {S₁ S₂ : F →ₗ.[𝕜] E} (h₁ : T₁.IsFormalAdjoint S₁)
    (h₂ : T₂.IsFormalAdjoint S₂) : (T₁ + T₂).IsFormalAdjoint (S₁ + S₂) := fun x y ↦ by
  rw [add_apply, add_apply, inner_add_left, inner_add_right, h₁ ⟨x, x.property.1⟩ ⟨y, y.property.1⟩,
    h₂ ⟨x, x.property.2⟩ ⟨y, y.property.2⟩]

/-- Formal adjointness, for points of the graphs: if `S` is a formal adjoint of `T`, then
`⟪y, v⟫ = ⟪x, w⟫` for `(x, y)` on the graph of `T` and `(v, w)` on the graph of `S`. -/
theorem IsFormalAdjoint.inner_eq_of_mem_graph {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {T : E →ₗ.[𝕜] F} {S : F →ₗ.[𝕜] E} (h : T.IsFormalAdjoint S) {x w : E} {y v : F}
    (hx : (x, y) ∈ T.graph) (hv : (v, w) ∈ S.graph) : ⟪y, v⟫_𝕜 = ⟪x, w⟫_𝕜 := by
  obtain ⟨x, rfl, rfl⟩ := T.mem_graph_iff.1 hx
  obtain ⟨v, rfl, rfl⟩ := S.mem_graph_iff.1 hv
  exact h x v

/-- If `-S` is a formal adjoint of `T`, then `⟪y, v⟫ = -⟪x, w⟫` for `(x, y)` on the graph of `T` and
`(v, w)` on the graph of `S`. For `S = T` this is the antisymmetry of `T`. -/
theorem IsFormalAdjoint.inner_eq_neg_of_mem_graph {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {T : E →ₗ.[𝕜] F} {S : F →ₗ.[𝕜] E} (h : T.IsFormalAdjoint (-S)) {x w : E} {y v : F}
    (hx : (x, y) ∈ T.graph) (hv : (v, w) ∈ S.graph) : ⟪y, v⟫_𝕜 = -⟪x, w⟫_𝕜 := by
  have hv' : (v, -w) ∈ (-S).graph := by
    rw [neg_graph]
    exact Submodule.mem_map_of_mem hv
  rw [h.inner_eq_of_mem_graph hx hv', inner_neg_right]

/-- Formal adjointness passes to closures: if `T` is a formal adjoint of `S`, then the closure of
`T` is a formal adjoint of the closure of `S`. In particular the closure of a symmetric partial
linear map is symmetric. -/
theorem IsFormalAdjoint.closure {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {T : E →ₗ.[𝕜] F} {S : F →ₗ.[𝕜] E} (h : T.IsFormalAdjoint S) :
    T.closure.IsFormalAdjoint S.closure := by
  -- The adjointness relation is closed in each of the two graph variables.
  have hT (q : F × E) (hq : q ∈ S.graph) :
      (T.closure.graph : Set (E × F)) ⊆ {p | ⟪p.2, q.1⟫_𝕜 = ⟪p.1, q.2⟫_𝕜} := by
    obtain ⟨y, rfl⟩ := (mem_graph_iff' _).1 hq
    refine T.closureHasCore.graph_subset_of_isClosed
      (isClosed_eq (by fun_prop) (by fun_prop)) fun p hp ↦ ?_
    obtain ⟨x, rfl⟩ := (mem_graph_iff' _).1 hp
    have hx : T.closure.domRestrict T.domain x = T ⟨x, x.property.1⟩ :=
      (domRestrict_apply (x := x) (y := ⟨x, x.property.2⟩) rfl).trans (T.le_closure.2 rfl).symm
    rw [hx]
    exact h ⟨x, x.property.1⟩ y
  intro x y
  have hS : (S.closure.graph : Set (F × E)) ⊆ {q | ⟪T.closure x, q.1⟫_𝕜 = ⟪(x : E), q.2⟫_𝕜} := by
    refine S.closureHasCore.graph_subset_of_isClosed
      (isClosed_eq (by fun_prop) (by fun_prop)) fun q hq ↦ ?_
    obtain ⟨z, rfl⟩ := (mem_graph_iff' _).1 hq
    have hz : S.closure.domRestrict S.domain z = S ⟨z, z.property.1⟩ :=
      (domRestrict_apply (x := z) (y := ⟨z, z.property.2⟩) rfl).trans (S.le_closure.2 rfl).symm
    rw [hz]
    exact hT _ (S.mem_graph ⟨z, z.property.1⟩) (T.closure.mem_graph x)
  exact hS (S.closure.mem_graph y)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A self-adjoint partial linear map is formally self-adjoint on its domain. -/
theorem _root_.IsSelfAdjoint.isFormalAdjoint [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) : A.IsFormalAdjoint A := by
  have h := adjoint_isFormalAdjoint hA.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h

/-- **The graph of the adjoint by duality.** For a densely defined `A`, a pair `(x, y)` lies on
the graph of the adjoint `A†` exactly when `⟪y, z⟫ = ⟪x, A z⟫` for every `z` in the domain of
`A`. -/
theorem mem_graph_adjoint_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace E] {A : E →ₗ.[𝕜] F} (hA : Dense (A.domain : Set E)) {x : F} {y : E} :
    (x, y) ∈ A†.graph ↔ ∀ z : A.domain, inner 𝕜 y (z : E) = inner 𝕜 x (A z) := by
  refine ⟨fun h z ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, rfl, rfl⟩ := (A†.mem_graph_iff (x := (x, y))).1 h
    exact adjoint_isFormalAdjoint hA x z
  have hmem : x ∈ A†.domain := mem_adjoint_domain_of_exists _ ⟨_, h⟩
  exact (A†.mem_graph_iff (x := (x, y))).2 ⟨⟨x, hmem⟩, rfl, adjoint_apply_eq hA ⟨x, hmem⟩ h⟩

/-- **The graph of a self-adjoint operator by duality.** A pair `(x, y)` lies on the graph of a
self-adjoint `A` exactly when `⟪y, z⟫ = ⟪x, A z⟫` for every `z` in the domain of `A`: such an `x`
lies in the domain of the adjoint `A† = A`, with value `y`. -/
theorem _root_.IsSelfAdjoint.mem_graph_iff_forall_inner_eq [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) {x y : E} :
    (x, y) ∈ A.graph ↔ ∀ z : A.domain, inner 𝕜 y (z : E) = inner 𝕜 x (A z) := by
  conv_lhs => rw [← isSelfAdjoint_def.1 hA]
  exact mem_graph_adjoint_iff hA.dense_domain

/-- The quadratic form of a formally self-adjoint partial linear map is real. -/
theorem IsFormalAdjoint.im_inner_self_apply {A : E →ₗ.[𝕜] E} (hA : A.IsFormalAdjoint A)
    (x : A.domain) : RCLike.im (inner 𝕜 (x : E) (A x)) = 0 := by
  apply RCLike.conj_eq_iff_im.mp
  calc
    (starRingEnd 𝕜) (inner 𝕜 (x : E) (A x)) = inner 𝕜 (A x) (x : E) :=
      inner_conj_symm (A x) (x : E)
    _ = inner 𝕜 (x : E) (A x) := hA x x

/-- The quadratic form of a nonnegative symmetric operator vanishes only on its kernel: if `A` is
symmetric with dense domain and `0 ≤ re ⟪A u, u⟫`, then `re ⟪A u, u⟫ = 0` exactly when `A u = 0`. -/
theorem IsFormalAdjoint.re_inner_apply_eq_zero_iff_apply_eq_zero {A : E →ₗ.[𝕜] E}
    (hA : A.IsFormalAdjoint A) (hd : Dense (A.domain : Set E))
    (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : E)⟫_𝕜) {u : A.domain} :
    RCLike.re ⟪A u, (u : E)⟫_𝕜 = 0 ↔ A u = 0 := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ by simp [hu]⟩
  -- The Hermitian form `a x y = ⟪A x, y⟫` on `D(A)`; by this definition, `hpos` and `hu` state
  -- that `re (a v v) ≥ 0` for all `v` and `re (a u u) = 0`.
  let a : A.domain →ₗ⋆[𝕜] A.domain →ₗ[𝕜] 𝕜 :=
    ((innerₛₗ 𝕜).comp A.toFun).compl₂ A.domain.subtype
  have ha (x y : A.domain) : a x y = star (a y x) := by
    simp only [a, LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply,
      Submodule.coe_subtype, RCLike.star_def, inner_conj_symm]
    exact hA x y
  exact hd.eq_zero_of_inner_left 𝕜 fun v hv ↦
    (LinearMap.forall_apply_eq_zero_iff_re_apply_self_eq_zero ha hpos).2 hu ⟨v, hv⟩

/-- The quadratic form of a strictly positive symmetric operator is definite: if `A` is symmetric
with dense domain, `0 ≤ re ⟪A u, u⟫` and `ker A = 0`, then `re ⟪A u, u⟫ = 0` only for `u = 0`. -/
theorem IsFormalAdjoint.re_inner_apply_eq_zero_iff {A : E →ₗ.[𝕜] E} (hA : A.IsFormalAdjoint A)
    (hd : Dense (A.domain : Set E)) (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : E)⟫_𝕜)
    (hker : A.ker = ⊥) {u : A.domain} :
    RCLike.re ⟪A u, (u : E)⟫_𝕜 = 0 ↔ u = 0 := by
  refine ⟨fun hu ↦ ?_, by rintro rfl; simp⟩
  have hmem : (u : E) ∈ A.ker :=
    coe_mem_ker_iff.2 ((hA.re_inner_apply_eq_zero_iff_apply_eq_zero hd hpos).1 hu)
  rw [hker, Submodule.mem_bot] at hmem
  exact Subtype.ext hmem

/-- A quadratic form that dominates that of a strictly positive symmetric operator has trivial
kernel: if `D(B) ⊆ D(A)` and `c re ⟪A u, u⟫ ≤ re ⟪B u, u⟫` on `D(B)` for some `c > 0`, where `A`
is symmetric with dense domain, `0 ≤ re ⟪A u, u⟫` and `ker A = 0`, then `ker B = 0`. -/
theorem IsFormalAdjoint.ker_eq_bot_of_mul_re_inner_le {A : E →ₗ.[𝕜] E} (hA : A.IsFormalAdjoint A)
    (hd : Dense (A.domain : Set E)) (hpos : ∀ u : A.domain, 0 ≤ RCLike.re ⟪A u, (u : E)⟫_𝕜)
    (hker : A.ker = ⊥) {B : E →ₗ.[𝕜] E} (hdom : B.domain ≤ A.domain) {c : ℝ} (hc : 0 < c)
    (hle : ∀ u : B.domain, c * RCLike.re ⟪A (Submodule.inclusion hdom u), (u : E)⟫_𝕜 ≤
      RCLike.re ⟪B u, (u : E)⟫_𝕜) :
    B.ker = ⊥ := by
  refine eq_bot_iff.2 fun f hf ↦ ?_
  obtain ⟨u, rfl, hu⟩ := mem_ker_iff.1 hf
  -- `c re ⟪A u, u⟫ ≤ re ⟪B u, u⟫ = 0` forces `u = 0`, since the form of `A` is definite.
  have h0 := (hle u).trans_eq (by rw [hu, inner_zero_left, _root_.map_zero])
  have hu0 := (hA.re_inner_apply_eq_zero_iff hd hpos hker).1
    (le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (hpos _))
  exact (Submodule.mem_bot 𝕜).2 (congrArg Subtype.val hu0)

/-- **Deficiency vectors are adjoint eigenvectors.** For a densely defined partial linear map, a
vector is orthogonal to the range of the shift `c • x - A x` exactly when it lies in the domain of
the adjoint `A†`, which acts on it as multiplication by `conj c`. -/
theorem forall_inner_smul_sub_eq_zero_iff_exists_adjoint_apply_eq [CompleteSpace E]
    {A : E →ₗ.[𝕜] E} (hdense : Dense (A.domain : Set E)) {c : 𝕜} {y : E} :
    (∀ x : A.domain, inner 𝕜 y (c • (x : E) - A x) = 0) ↔
      ∃ hy : y ∈ A†.domain, A† ⟨y, hy⟩ = (starRingEnd 𝕜) c • y := by
  refine ⟨fun h ↦ ?_, fun ⟨hy, hAy⟩ x ↦ ?_⟩
  · have hpair : ∀ x : A.domain, inner 𝕜 ((starRingEnd 𝕜) c • y) (x : E) = inner 𝕜 y (A x) := by
      intro x
      have hx := h x
      rw [inner_sub_right, sub_eq_zero] at hx
      rw [inner_smul_left, RCLike.conj_conj, ← hx, inner_smul_right]
    have hy : y ∈ A†.domain := mem_adjoint_domain_of_exists y ⟨_, hpair⟩
    exact ⟨hy, adjoint_apply_eq hdense ⟨y, hy⟩ hpair⟩
  · rw [inner_sub_right, inner_smul_right, ← adjoint_isFormalAdjoint hdense ⟨y, hy⟩ x, hAy,
      inner_smul_left, RCLike.conj_conj, sub_self]

/-- **Dense range of a shift.** For a densely defined partial linear map `A`, the shift
`x ↦ c • x - A x` has dense range exactly when the adjoint `A†` has no nonzero eigenvector for the
eigenvalue `conj c`: such eigenvectors are exactly the vectors orthogonal to the range. -/
theorem denseRange_smul_sub_iff [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hdense : Dense (A.domain : Set E)) {c : 𝕜} :
    DenseRange (fun x : A.domain => c • (x : E) - A x) ↔
      ∀ y : A†.domain, A† y = (starRingEnd 𝕜) c • (y : E) → (y : E) = 0 := by
  constructor
  · intro h y hy
    exact h.eq_zero_of_inner_left 𝕜
      ((forall_inner_smul_sub_eq_zero_iff_exists_adjoint_apply_eq hdense).2 ⟨y.property, hy⟩)
  · intro h
    rw [DenseRange, ← A.coe_range_smulSub c]
    refine Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (Submodule.topologicalClosure_eq_top_iff.mpr ((Submodule.eq_bot_iff _).mpr fun y hy => ?_))
    have hortho : ∀ x : A.domain, inner 𝕜 y (c • (x : E) - A x) = 0 := fun x =>
      (Submodule.mem_orthogonal' _ y).mp hy _ (LinearMap.mem_range.mpr ⟨x, A.smulSub_apply c x⟩)
    obtain ⟨hy', hAy⟩ :=
      (forall_inner_smul_sub_eq_zero_iff_exists_adjoint_apply_eq hdense).1 hortho
    exact h ⟨y, hy'⟩ hAy

/-- The values of a formal adjoint `S` of `T` are orthogonal to the kernel of `T`. In particular
the values of a symmetric partial linear map are orthogonal to its kernel. -/
theorem IsFormalAdjoint.apply_mem_orthogonal_ker {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {T : E →ₗ.[𝕜] F} {S : F →ₗ.[𝕜] E} (h : S.IsFormalAdjoint T)
    (y : S.domain) : S y ∈ T.kerᗮ := by
  refine (Submodule.mem_orthogonal _ _).2 fun x hx ↦ ?_
  obtain ⟨z, rfl, hz⟩ := mem_ker_iff.1 hx
  rw [← h.symm z y, hz, inner_zero_left]

/-- An eigenvector of a symmetric partial linear map for a nonzero eigenvalue lies in the range,
so it is orthogonal to the kernel. -/
theorem IsFormalAdjoint.mem_orthogonal_ker_of_apply_eq_smul {A : E →ₗ.[𝕜] E}
    (hA : A.IsFormalAdjoint A) (x : A.domain) {μ : 𝕜} (hμ : μ ≠ 0) (hx : A x = μ • (x : E)) :
    (x : E) ∈ A.kerᗮ := by
  rw [← inv_smul_smul₀ hμ (x : E), ← hx]
  exact Submodule.smul_mem _ _ (hA.apply_mem_orthogonal_ker x)

/-- The range of a formal adjoint `S` of `T` is orthogonal to the kernel of `T`. In particular
the range of a symmetric partial linear map is orthogonal to its kernel, and so is the range of
the adjoint `T†` of a densely defined `T` (`adjoint_isFormalAdjoint`). -/
theorem IsFormalAdjoint.range_le_orthogonal_ker {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {T : E →ₗ.[𝕜] F} {S : F →ₗ.[𝕜] E} (h : S.IsFormalAdjoint T) :
    LinearMap.range S.toFun ≤ T.kerᗮ := by
  rintro _ ⟨y, rfl⟩
  exact h.apply_mem_orthogonal_ker y

/-- **The range of an adjoint is orthogonal to the kernel.** This holds for every partial linear
map `T`: when `T` is densely defined `T†` is a formal adjoint of `T`, and otherwise `T†` vanishes
on its domain. -/
theorem range_adjoint_le_orthogonal_ker [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (T : E →ₗ.[𝕜] F) : LinearMap.range T†.toFun ≤ T.kerᗮ := by
  by_cases hd : Dense (T.domain : Set E)
  · exact (adjoint_isFormalAdjoint hd).range_le_orthogonal_ker
  · rintro _ ⟨y, rfl⟩
    rw [toFun_eq_coe, adjoint_apply_of_not_dense hd]
    exact zero_mem _

/-- The range of the adjoint `T†` meets the kernel of `T` only in `0`, for every partial linear
map `T`, since it is orthogonal to that kernel (`LinearPMap.range_adjoint_le_orthogonal_ker`). -/
theorem disjoint_range_adjoint_ker [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (T : E →ₗ.[𝕜] F) : Disjoint (LinearMap.range T†.toFun) T.ker :=
  T.ker.orthogonal_disjoint.symm.mono_left (range_adjoint_le_orthogonal_ker T)

/-- Let `range T ≤ ker S` and let `P` be a subspace of the source of `T`. A vector `u ∈ ker S` that
is `T v + g` with `v ∈ P` and `g ∈ range S†` is already `T v`: the correction `g = u - T v` lies
in `range S† ⊓ ker S = 0` (`LinearPMap.disjoint_range_adjoint_ker`). -/
theorem exists_mem_graph_of_mem_ker_of_mem_map_sup_range_adjoint [CompleteSpace E]
    {X F : Type*} [AddCommGroup X] [Module 𝕜 X] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {T : X →ₗ.[𝕜] E} {S : E →ₗ.[𝕜] F} (hTS : LinearMap.range T.toFun ≤ S.ker)
    {P : Submodule 𝕜 X} {u : E}
    (hu : u ∈ (T.graph ⊓ P.comap (LinearMap.fst 𝕜 X E)).map (LinearMap.snd 𝕜 X E) ⊔
      LinearMap.range S†.toFun)
    (huS : u ∈ S.ker) : ∃ v ∈ P, (v, u) ∈ T.graph := by
  obtain ⟨y, ⟨⟨v, y'⟩, ⟨hvy, hv⟩, rfl⟩, g, hg, rfl⟩ := Submodule.mem_sup.1 hu
  have hgker : g ∈ S.ker := by
    simpa using S.ker.sub_mem huS (hTS (mem_range_iff.2 ⟨v, hvy⟩))
  have hg0 : g = 0 := Submodule.disjoint_def.1 (disjoint_range_adjoint_ker S) g hg hgker
  exact ⟨v, hv, by simpa [hg0] using hvy⟩

/-- Removing the kernel component of `u ∈ D(A)` gives a vector of `D(A)` with the same image. -/
theorem exists_coe_eq_sub_starProjection {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    {A : E →ₗ.[𝕜] F} [A.ker.HasOrthogonalProjection]
    (u : A.domain) : ∃ v : A.domain, (v : E) = u - A.ker.starProjection u ∧ A v = A u :=
  ⟨u - ⟨_, A.ker_le_domain (A.ker.starProjection_apply_mem u)⟩, rfl, by
    rw [map_sub, (coe_mem_ker_iff (x := ⟨_, _⟩)).1 (A.ker.starProjection_apply_mem u), sub_zero]⟩

/-- **The cokernel of a densely defined operator is the kernel of its adjoint.** For a densely
defined partial linear map `T`, the orthogonal complement of its range is `ker T†`: a vector
orthogonal to the range lies in the domain of `T†` and is killed by it. -/
theorem orthogonal_range_eq_ker_adjoint [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {T : E →ₗ.[𝕜] F} (hd : Dense (T.domain : Set E)) :
    (LinearMap.range T.toFun)ᗮ = T†.ker := by
  ext y
  rw [Submodule.mem_orthogonal', mem_ker_iff]
  constructor
  · intro hy
    have hpair : ∀ x : T.domain, inner 𝕜 (0 : E) (x : E) = inner 𝕜 y (T x) := fun x ↦ by
      rw [inner_zero_left]
      exact (hy _ (LinearMap.mem_range_self T.toFun x)).symm
    have hy' : y ∈ T†.domain := mem_adjoint_domain_of_exists y ⟨0, hpair⟩
    exact ⟨⟨y, hy'⟩, rfl, adjoint_apply_eq hd ⟨y, hy'⟩ hpair⟩
  · rintro ⟨z, rfl, hz⟩ _ ⟨x, rfl⟩
    exact (adjoint_isFormalAdjoint hd z x).symm.trans (by rw [hz, inner_zero_left])

/-- For a self-adjoint `A`, the orthogonal complement of the range is the kernel. -/
theorem _root_.IsSelfAdjoint.orthogonal_range_eq_ker [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) : (LinearMap.range A.toFun)ᗮ = A.ker := by
  conv_rhs => rw [← isSelfAdjoint_def.mp hA]
  exact orthogonal_range_eq_ker_adjoint hA.dense_domain

/-- **Fredholm alternative.** The range of a self-adjoint operator with closed range, for instance
one with compact resolvent (`LinearPMap.HasCompactResolvent.isClosed_range`), is the orthogonal
complement of its kernel. -/
theorem _root_.IsSelfAdjoint.range_eq_orthogonal_ker [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) (hR : _root_.IsClosed (LinearMap.range A.toFun : Set E)) :
    LinearMap.range A.toFun = A.kerᗮ := by
  rw [← hA.orthogonal_range_eq_ker, Submodule.orthogonal_orthogonal_eq_closure,
    hR.submodule_topologicalClosure_eq]

/-- **Solvability.** For a self-adjoint operator with closed range, `A u = f` has a solution
`u ∈ D(A)` exactly when `f` is orthogonal to the kernel of `A`. -/
theorem _root_.IsSelfAdjoint.exists_apply_eq_iff_mem_orthogonal_ker [CompleteSpace E]
    {A : E →ₗ.[𝕜] E} (hA : IsSelfAdjoint A)
    (hR : _root_.IsClosed (LinearMap.range A.toFun : Set E)) {f : E} :
    (∃ u : A.domain, A u = f) ↔ f ∈ A.kerᗮ := by
  rw [← hA.range_eq_orthogonal_ker hR, LinearMap.mem_range]
  rfl

/-- **Hodge splitting.** For a self-adjoint operator with closed range, `E` is the orthogonal
direct sum of the kernel and the range. -/
theorem _root_.IsSelfAdjoint.isCompl_ker_range [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) (hR : _root_.IsClosed (LinearMap.range A.toFun : Set E)) :
    IsCompl A.ker (LinearMap.range A.toFun) := by
  have : A.ker.HasOrthogonalProjection := by
    rw [← hA.orthogonal_range_eq_ker]
    infer_instance
  rw [hA.range_eq_orthogonal_ker hR]
  exact A.ker.isCompl_orthogonal

section Intertwining

/-! ### Maps intertwining two operators

Let `J : E → K` be a map between inner product spaces, possibly over different fields, sending the
domain of `T` into that of `A` with `A (J v) = J (T v)`. If `T` is self-adjoint, `A` is symmetric
and `J` is continuous, it sends `(ker T)ᗮ` into `(ker A)ᗮ`; if `J` is moreover additive, it sends
`ker T` into `ker A` (`LinearPMap.map_mem_ker_of_intertwines`) and so carries the orthogonal
projection onto `ker T` to that onto `ker A`. The main example is `1 ⊗ · : E → ℂ ⊗ E` for a real
self-adjoint operator `T` and a complex self-adjoint operator `A` restricting to it. -/

variable {𝕜' K 𝓕 : Type*} [RCLike 𝕜'] [NormedAddCommGroup K] [InnerProductSpace 𝕜' K]
  {T : E →ₗ.[𝕜] E} {A : K →ₗ.[𝕜'] K}

/-- **Orthogonal complements of the kernels.** Let `T` be self-adjoint and `A` symmetric, and let
`J` be a continuous map sending the domain of `T` into that of `A`, with `A (J v) = J (T v)`. Then
`J` sends `(ker T)ᗮ` into `(ker A)ᗮ`: `(ker T)ᗮ` is the closure of the range of `T`, which `J` sends
into the range of `A`, and `(ker A)ᗮ` is closed. -/
theorem _root_.IsSelfAdjoint.map_mem_orthogonal_ker_of_intertwines [CompleteSpace E]
    (hT : IsSelfAdjoint T) (hA : A.IsFormalAdjoint A) {J : E → K} (hJc : Continuous J)
    (hJ : ∀ v : T.domain, ∃ h : J v ∈ A.domain, A ⟨J v, h⟩ = J (T v)) {u : E}
    (hu : u ∈ T.kerᗮ) : J u ∈ A.kerᗮ := by
  rw [← hT.orthogonal_range_eq_ker, Submodule.orthogonal_orthogonal_eq_closure, ← SetLike.mem_coe,
    Submodule.topologicalClosure_coe] at hu
  refine closure_minimal (t := J ⁻¹' A.kerᗮ) ?_ ((Submodule.isClosed_orthogonal _).preimage hJc) hu
  rintro _ ⟨v, rfl⟩
  obtain ⟨h, hAv⟩ := hJ v
  rw [Set.mem_preimage, toFun_eq_coe, ← hAv]
  exact hA.apply_mem_orthogonal_ker _

variable [FunLike 𝓕 E K] [AddMonoidHomClass 𝓕 E K] [ContinuousMapClass 𝓕 E K] {J : 𝓕}

/-- **Kernel projections along an intertwining map.** Under the hypotheses of
`IsSelfAdjoint.map_mem_orthogonal_ker_of_intertwines`, with `J` additive, if `u` splits as
`u = v + (u - v)` with `v ∈ ker T` and `u - v ⊥ ker T`, then the orthogonal projection onto
`ker A` sends `J u` to `J v`. -/
theorem _root_.IsSelfAdjoint.starProjection_ker_map_eq_of_intertwines [CompleteSpace E]
    (hT : IsSelfAdjoint T) (hA : A.IsFormalAdjoint A)
    (hJ : ∀ v : T.domain, ∃ h : J v ∈ A.domain, A ⟨J v, h⟩ = J (T v))
    [A.ker.HasOrthogonalProjection] {u v : E} (hv : v ∈ T.ker) (huv : u - v ∈ T.kerᗮ) :
    A.ker.starProjection (J u) = J v := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (map_mem_ker_of_intertwines hJ hv) ?_
  rw [← _root_.map_sub]
  exact hT.map_mem_orthogonal_ker_of_intertwines hA (map_continuous J) hJ huv

/-- **An intertwining map commutes with the kernel projections.** Under the hypotheses of
`IsSelfAdjoint.map_mem_orthogonal_ker_of_intertwines`, with `J` additive, `Π_A (J u) = J (Π_T u)`,
where `Π_T` and `Π_A` are the orthogonal projections onto `ker T` and `ker A`. -/
theorem _root_.IsSelfAdjoint.starProjection_ker_map_of_intertwines [CompleteSpace E]
    (hT : IsSelfAdjoint T) (hA : A.IsFormalAdjoint A)
    (hJ : ∀ v : T.domain, ∃ h : J v ∈ A.domain, A ⟨J v, h⟩ = J (T v))
    [T.ker.HasOrthogonalProjection] [A.ker.HasOrthogonalProjection] (u : E) :
    A.ker.starProjection (J u) = J (T.ker.starProjection u) :=
  hT.starProjection_ker_map_eq_of_intertwines hA hJ (T.ker.starProjection_apply_mem u)
    (T.ker.sub_starProjection_mem_orthogonal u)

end Intertwining

section Range

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace E]
  [CompleteSpace F] {T : E →ₗ.[𝕜] F}

/-- The closure of the range of a densely defined partial linear map `T` is the orthogonal
complement of the kernel of its adjoint. -/
theorem topologicalClosure_range_eq_orthogonal_ker_adjoint (hd : Dense (T.domain : Set E)) :
    (LinearMap.range T.toFun).topologicalClosure = T†.kerᗮ := by
  rw [← orthogonal_range_eq_ker_adjoint hd, Submodule.orthogonal_orthogonal_eq_closure]

/-- The orthogonal complement of the range of the adjoint of a closed densely defined partial
linear map `T` is the kernel of `T`. -/
theorem orthogonal_range_adjoint_eq_ker (hT : T.IsClosed) (hd : Dense (T.domain : Set E)) :
    (LinearMap.range T†.toFun)ᗮ = T.ker := by
  rw [orthogonal_range_eq_ker_adjoint (dense_adjoint_domain hT.isClosable), adjoint_adjoint hT hd]

/-- The closure of the range of the adjoint of a closed densely defined partial linear map `T` is
the orthogonal complement of the kernel of `T`. -/
theorem topologicalClosure_range_adjoint_eq_orthogonal_ker (hT : T.IsClosed)
    (hd : Dense (T.domain : Set E)) :
    (LinearMap.range T†.toFun).topologicalClosure = T.kerᗮ := by
  rw [← orthogonal_range_adjoint_eq_ker hT hd, Submodule.orthogonal_orthogonal_eq_closure]

end Range

/-- For a formally self-adjoint partial linear map, the real cross term between `c • x` and `A x`
is `re c` times the (real) quadratic form.  The inner product is conjugate-linear in its first
argument. -/
theorem IsFormalAdjoint.re_inner_smul_self_apply {A : E →ₗ.[𝕜] E} (hA : A.IsFormalAdjoint A)
    (c : 𝕜) (x : A.domain) :
    RCLike.re (inner 𝕜 (c • (x : E)) (A x)) = RCLike.re c * RCLike.re (inner 𝕜 (x : E) (A x)) := by
  have him := hA.im_inner_self_apply x
  rw [inner_smul_left, RCLike.mul_re, RCLike.conj_re, RCLike.conj_im, him]
  ring

/-- The mirror image of `re_inner_smul_self_apply`: the real cross term between `c • A x` and `x`
is `re c` times the quadratic form. -/
theorem IsFormalAdjoint.re_inner_smul_apply_self {A : E →ₗ.[𝕜] E} (hA : A.IsFormalAdjoint A)
    (c : 𝕜) (x : A.domain) :
    RCLike.re (inner 𝕜 (c • A x) (x : E)) = RCLike.re c * RCLike.re (inner 𝕜 (x : E) (A x)) := by
  rw [inner_smul_left, hA x x, ← inner_smul_left]
  exact hA.re_inner_smul_self_apply c x

/-- The real quadratic form of a real shift: `re ⟪A x - t • x, x⟫ = re ⟪A x, x⟫ - t ‖x‖ ^ 2`. -/
theorem re_inner_apply_sub_smul_self (A : E →ₗ.[𝕜] E) (t : ℝ) (x : A.domain) :
    RCLike.re (inner 𝕜 (A x - (t : 𝕜) • (x : E)) (x : E)) =
      RCLike.re (inner 𝕜 (A x) (x : E)) - t * ‖(x : E)‖ ^ 2 := by
  simp [inner_sub_left, inner_smul_left]

/-- If `γ` is a lower bound of the quadratic form of `A`, then `A - γ` has nonnegative quadratic
form. -/
theorem re_inner_subScalar_nonneg_of_lowerBound {A : E →ₗ.[𝕜] E} {γ : ℝ}
    (hγ : ∀ x : A.domain, γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re (inner 𝕜 (A x) (x : E)))
    (x : (A.subScalar (γ : 𝕜)).domain) :
    0 ≤ RCLike.re (inner 𝕜 (A.subScalar (γ : 𝕜) x) (x : E)) := by
  rw [subScalar_apply, re_inner_apply_sub_smul_self A γ ⟨x, _⟩, sub_nonneg]
  exact hγ _

/-- **A lower bound for a scalar shift.** If `γ ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` at a vector `x` of the
domain of `A`, then `(γ - re z) ‖x‖ ≤ ‖z • x - A x‖` for every scalar `z`. -/
theorem sub_re_mul_norm_le_norm_smul_sub {A : E →ₗ.[𝕜] E} {γ : ℝ} {x : A.domain}
    (hx : γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re (inner 𝕜 (A x) (x : E))) (z : 𝕜) :
    (γ - RCLike.re z) * ‖(x : E)‖ ≤ ‖z • (x : E) - A x‖ := by
  rw [norm_sub_rev]
  refine TauCeti.mul_norm_le_norm_of_mul_norm_sq_le_re_inner (𝕜 := 𝕜) ?_
  simp only [inner_sub_left, _root_.map_sub, inner_smul_left, RCLike.mul_re, RCLike.conj_re,
    inner_self_eq_norm_sq, inner_self_im, mul_zero, sub_zero]
  linarith

/-- **A real shift of a semibounded map is bounded below.** If `γ ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` on the
domain of `A`, then `(γ - t) ‖x‖ ≤ ‖t • x - A x‖` for every real `t`. -/
theorem sub_mul_norm_le_norm_smul_sub {A : E →ₗ.[𝕜] E} {γ : ℝ}
    (hγ : ∀ x : A.domain, γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re (inner 𝕜 (A x) (x : E))) (t : ℝ)
    (x : A.domain) : (γ - t) * ‖(x : E)‖ ≤ ‖(t : 𝕜) • (x : E) - A x‖ := by
  simpa only [RCLike.ofReal_re] using sub_re_mul_norm_le_norm_smul_sub (hγ x) (t : 𝕜)

/-- **Graph-norm bound for a real shift of a semibounded map.** If `γ ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` on
the domain of `A` and `t < γ`, then `‖A x‖ ≤ max 1 (|γ| / (γ - t)) * ‖t • x - A x‖`. The constant
is the supremum of `|s| / (s - t)` over `s ≥ γ`, which is attained by `A = γ` on a nonzero space
when `|γ| ≥ γ - t`. -/
theorem norm_apply_le_max_mul_norm_smul_sub {A : E →ₗ.[𝕜] E} {γ t : ℝ}
    (hγ : ∀ x : A.domain, γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re (inner 𝕜 (A x) (x : E))) (ht : t < γ)
    (x : A.domain) :
    ‖A x‖ ≤ max 1 (|γ| / (γ - t)) * ‖(t : 𝕜) • (x : E) - A x‖ := by
  set M := max 1 (|γ| / (γ - t))
  set p := RCLike.re (inner 𝕜 (A x) (x : E))
  set n := ‖(x : E)‖
  have hd : 0 < γ - t := sub_pos.2 ht
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMγ : |γ| ≤ M * (γ - t) := (div_le_iff₀ hd).1 (le_max_right _ _)
  have hp : γ * n ^ 2 ≤ p := hγ x
  have hpq : |p| ≤ ‖A x‖ * n := (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have hsq : ‖(t : 𝕜) • (x : E) - A x‖ ^ 2 = ‖A x‖ ^ 2 - 2 * t * p + t ^ 2 * n ^ 2 := by
    rw [norm_sub_rev, @norm_sub_sq 𝕜]
    simp [inner_smul_right, norm_smul, mul_pow]
    ring
  -- The scalar inequality `|s| ≤ M (s - t)` for `s ≥ γ`, at the Rayleigh quotient `s = p / n²`.
  have key : |p| ≤ M * (p - t * n ^ 2) := by
    have h1 : p - γ * n ^ 2 ≤ M * (p - γ * n ^ 2) := le_mul_of_one_le_left (by linarith) hM1
    have h2 : |γ| * n ^ 2 ≤ M * (γ - t) * n ^ 2 := mul_le_mul_of_nonneg_right hMγ (sq_nonneg _)
    rw [abs_le]
    constructor <;> nlinarith [neg_abs_le γ, le_abs_self γ, sq_nonneg n]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, hsq]
  rcases (show 0 ≤ n from norm_nonneg _).eq_or_lt with h0 | hn
  · have hp0 : p = 0 := abs_nonpos_iff.1 (by simpa [← h0] using hpq)
    rw [← h0, hp0]
    simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hM1 (n := 2)) (sq_nonneg ‖A x‖)
  · -- Multiply by `n²`: Cauchy–Schwarz `p² ≤ (‖A x‖ n)²` and `key` give the bound.
    have ha : (M ^ 2 - 1) * p ^ 2 ≤ (M ^ 2 - 1) * (‖A x‖ * n) ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 hpq).1 (abs_le.1 hpq).2)
        (by nlinarith)
    have hb : p ^ 2 ≤ (M * (p - t * n ^ 2)) ^ 2 :=
      sq_le_sq' (by linarith [neg_abs_le p, le_abs_self p]) (le_trans (le_abs_self p) key)
    refine le_of_mul_le_mul_left ?_ (pow_pos hn 2)
    nlinarith [ha, hb]

/-- **The variational inequality of a semibounded symmetric operator.** If `A` is symmetric with
`t ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` on its domain, then for `y, u` in the domain,
`2 re ⟪(A - t) y, u⟫ - re ⟪(A - t) u, u⟫ ≤ re ⟪(A - t) y, y⟫`: the quadratic form of `A - t` is
nonnegative at `y - u`. -/
theorem IsFormalAdjoint.two_mul_re_inner_sub_le {A : E →ₗ.[𝕜] E} (hA : A.IsFormalAdjoint A)
    {t : ℝ} (ht : ∀ x : A.domain, t * ‖(x : E)‖ ^ 2 ≤ RCLike.re (inner 𝕜 (A x) (x : E)))
    (y u : A.domain) :
    2 * RCLike.re (inner 𝕜 (A y - (t : 𝕜) • (y : E)) (u : E)) -
        RCLike.re (inner 𝕜 (A u - (t : 𝕜) • (u : E)) (u : E)) ≤
      RCLike.re (inner 𝕜 (A y - (t : 𝕜) • (y : E)) (y : E)) := by
  have hz := ht (y - u)
  have hsym : RCLike.re (inner 𝕜 (A u) (y : E)) = RCLike.re (inner 𝕜 (A y) (u : E)) := by
    rw [hA u y, ← inner_conj_symm, RCLike.conj_re]
  have hyu : RCLike.re (inner 𝕜 (u : E) (y : E)) = RCLike.re (inner 𝕜 (y : E) (u : E)) := by
    rw [← inner_conj_symm, RCLike.conj_re]
  rw [re_inner_apply_sub_smul_self, re_inner_apply_sub_smul_self]
  rw [LinearPMap.map_sub, Submodule.coe_sub, @norm_sub_sq 𝕜] at hz
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, RCLike.conj_ofReal, _root_.map_sub,
    RCLike.re_ofReal_mul] at hz ⊢
  linarith

/-- **Square-sum identity for shifts.** For a formally self-adjoint partial linear map and a scalar
`c`, `‖c • x - A x‖² = (im c)² ‖x‖² + ‖re c • x - A x‖²`. -/
theorem IsFormalAdjoint.norm_smul_sub_sq {A : E →ₗ.[𝕜] E} (hA : A.IsFormalAdjoint A) (c : 𝕜)
    (x : A.domain) :
    ‖c • (x : E) - A x‖ ^ 2 =
      RCLike.im c ^ 2 * ‖(x : E)‖ ^ 2 + ‖((RCLike.re c : ℝ) : 𝕜) • (x : E) - A x‖ ^ 2 := by
  have hc : ‖c‖ ^ 2 = RCLike.re c ^ 2 + RCLike.im c ^ 2 := by
    rw [RCLike.norm_sq_eq_def]
    ring
  rw [@norm_sub_sq 𝕜, @norm_sub_sq 𝕜, hA.re_inner_smul_self_apply c x,
    hA.re_inner_smul_self_apply ((RCLike.re c : ℝ) : 𝕜) x]
  simp only [norm_smul, RCLike.ofReal_re, RCLike.norm_ofReal, mul_pow, sq_abs, hc]
  ring

/-- A shift dominates the imaginary part of the scalar times the input. -/
theorem IsFormalAdjoint.abs_im_mul_norm_le_norm_smul_sub {A : E →ₗ.[𝕜] E}
    (hA : A.IsFormalAdjoint A) (c : 𝕜) (x : A.domain) :
    |RCLike.im c| * ‖(x : E)‖ ≤ ‖c • (x : E) - A x‖ := by
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [hA.norm_smul_sub_sq c x, mul_pow, sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The resolvent bound: a nonreal shift of a formally self-adjoint partial linear map dominates
`|im c|` times the input, so its inverse (where defined) has norm at most `|im c|⁻¹`. -/
theorem IsFormalAdjoint.norm_le_inv_abs_im_mul_norm_smul_sub {A : E →ₗ.[𝕜] E}
    (hA : A.IsFormalAdjoint A) {c : 𝕜} (hc : RCLike.im c ≠ 0) (x : A.domain) :
    ‖(x : E)‖ ≤ |RCLike.im c|⁻¹ * ‖c • (x : E) - A x‖ := by
  rw [le_inv_mul_iff₀ (abs_pos.mpr hc)]
  exact hA.abs_im_mul_norm_le_norm_smul_sub c x

/-- A nonreal shift of a formally self-adjoint partial linear map is injective. -/
theorem IsFormalAdjoint.smul_sub_injective {A : E →ₗ.[𝕜] E} (hA : A.IsFormalAdjoint A) {c : 𝕜}
    (hc : RCLike.im c ≠ 0) : Function.Injective (fun x : A.domain => c • (x : E) - A x) :=
  smul_sub_injective_of_norm_le (abs_pos.mpr hc) (hA.abs_im_mul_norm_le_norm_smul_sub c)

/-- A shift dominates the shift by the real part of the scalar. -/
theorem IsFormalAdjoint.norm_re_smul_sub_le_norm_smul_sub {A : E →ₗ.[𝕜] E}
    (hA : A.IsFormalAdjoint A) (c : 𝕜) (x : A.domain) :
    ‖((RCLike.re c : ℝ) : 𝕜) • (x : E) - A x‖ ≤ ‖c • (x : E) - A x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hA.norm_smul_sub_sq c x]
  exact le_add_of_nonneg_left (by positivity)

/-- A nonreal shift dominates the image, up to the constant `1 + |re c| / |im c|`: together with
`abs_im_mul_norm_le_norm_smul_sub` this bounds the graph norm `max ‖x‖ ‖A x‖` by the shift. -/
theorem IsFormalAdjoint.norm_apply_le_mul_norm_smul_sub {A : E →ₗ.[𝕜] E}
    (hA : A.IsFormalAdjoint A) {c : 𝕜} (hc : RCLike.im c ≠ 0) (x : A.domain) :
    ‖A x‖ ≤ (1 + |RCLike.re c| * |RCLike.im c|⁻¹) * ‖c • (x : E) - A x‖ := by
  have hxN := hA.norm_le_inv_abs_im_mul_norm_smul_sub hc x
  calc
    ‖A x‖ = ‖((RCLike.re c : ℝ) : 𝕜) • (x : E) - (((RCLike.re c : ℝ) : 𝕜) • (x : E) - A x)‖ := by
      rw [sub_sub_cancel]
    _ ≤ ‖((RCLike.re c : ℝ) : 𝕜) • (x : E)‖ + ‖((RCLike.re c : ℝ) : 𝕜) • (x : E) - A x‖ :=
      norm_sub_le _ _
    _ ≤ |RCLike.re c| * (|RCLike.im c|⁻¹ * ‖c • (x : E) - A x‖) + ‖c • (x : E) - A x‖ := by
      gcongr
      · rw [norm_smul, RCLike.norm_ofReal]
        exact mul_le_mul_of_nonneg_left hxN (abs_nonneg _)
      · exact hA.norm_re_smul_sub_le_norm_smul_sub c x
    _ = (1 + |RCLike.re c| * |RCLike.im c|⁻¹) * ‖c • (x : E) - A x‖ := by ring

/-- **The interpolation inequality for a symmetric operator.** If `A` is symmetric and both `x`
and `A x` lie in the domain of `A`, then `‖A x‖ ^ 2 = re ⟪x, A (A x)⟫ ≤ ‖x‖ ‖A (A x)‖`. -/
theorem IsFormalAdjoint.norm_apply_sq_le {A : E →ₗ.[𝕜] E} (hA : A.IsFormalAdjoint A)
    (x : A.domain) (hx : A x ∈ A.domain) : ‖A x‖ ^ 2 ≤ ‖(x : E)‖ * ‖A ⟨A x, hx⟩‖ := by
  rw [@norm_sq_eq_re_inner 𝕜, hA x ⟨A x, hx⟩]
  exact re_inner_le_norm _ _

/-- The range of a nonreal shift of a closed, formally self-adjoint partial linear map is closed:
the shift is bounded below by `|im c|` (`LinearPMap.isClosed_range_smul_sub_of_norm_le`). -/
theorem IsFormalAdjoint.isClosed_range_smul_sub [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : A.IsFormalAdjoint A) (hcl : A.IsClosed) {c : 𝕜} (hc : RCLike.im c ≠ 0) :
    _root_.IsClosed (Set.range (fun x : A.domain => c • (x : E) - A x)) :=
  isClosed_range_smul_sub_of_norm_le hcl (abs_pos.mpr hc) (hA.abs_im_mul_norm_le_norm_smul_sub c)

section Deficiency

variable {S : E →ₗ.[𝕜] E} {z : 𝕜}

variable (S z) in
/-- The **deficiency subspace** `N_z(S)` of a partial linear map `S` at a scalar `z`: the
orthogonal complement of the range of the shift `x ↦ conj z • x - S x`. For densely defined `S`
on a Hilbert space it is the eigenspace `ker (S† - z)` of the adjoint
(`LinearPMap.mem_deficiencySubspace_iff_adjoint`). -/
def deficiencySubspace : Submodule 𝕜 E :=
  (LinearMap.range (S.smulSub (starRingEnd 𝕜 z)))ᗮ

variable (S z) in
theorem deficiencySubspace_def :
    S.deficiencySubspace z = (LinearMap.range (S.smulSub (starRingEnd 𝕜 z)))ᗮ :=
  (rfl)

/-- A vector lies in the deficiency subspace `N_z(S)` exactly when it is orthogonal to every
`conj z • x - S x` with `x` in the domain of `S`. -/
theorem mem_deficiencySubspace_iff {y : E} :
    y ∈ S.deficiencySubspace z ↔
      ∀ x : S.domain, inner 𝕜 y (starRingEnd 𝕜 z • (x : E) - S x) = 0 := by
  simp only [deficiencySubspace, Submodule.mem_orthogonal', LinearMap.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, smulSub_apply]

/-- On a Hilbert space every deficiency subspace is complete, being an orthogonal complement. -/
instance [CompleteSpace E] : CompleteSpace (S.deficiencySubspace z) :=
  inferInstanceAs (CompleteSpace (LinearMap.range (S.smulSub (starRingEnd 𝕜 z)))ᗮ)

variable (S z) in
/-- On a Hilbert space, the orthogonal complement of the deficiency subspace `N_z(S)` is the
closure of the range of the shift `x ↦ conj z • x - S x`. -/
@[simp]
theorem orthogonal_deficiencySubspace [CompleteSpace E] :
    (S.deficiencySubspace z)ᗮ =
      (LinearMap.range (S.smulSub (starRingEnd 𝕜 z))).topologicalClosure :=
  Submodule.orthogonal_orthogonal_eq_closure _

/-- For densely defined `S` on a Hilbert space, the deficiency subspace `N_z(S)` is the eigenspace
`ker (S† - z)` of the adjoint. -/
theorem mem_deficiencySubspace_iff_adjoint [CompleteSpace E] (hdense : Dense (S.domain : Set E))
    {y : E} : y ∈ S.deficiencySubspace z ↔ ∃ hy : y ∈ S†.domain, S† ⟨y, hy⟩ = z • y := by
  rw [mem_deficiencySubspace_iff, forall_inner_smul_sub_eq_zero_iff_exists_adjoint_apply_eq hdense,
    RCLike.conj_conj]

/-- An operator `S` and its closure have the same deficiency subspaces: for fixed `y`, the
condition `⟪y, conj z • x - S x⟫ = 0` cuts out a closed set containing the graph of `S`. -/
@[simp]
theorem deficiencySubspace_closure :
    S.closure.deficiencySubspace z = S.deficiencySubspace z := by
  ext y
  simp only [mem_deficiencySubspace_iff]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · rw [apply_comp_inclusion S.le_closure x]
    exact h (Submodule.inclusion S.le_closure.1 x)
  · have hs : _root_.IsClosed {p : E × E | inner 𝕜 y (starRingEnd 𝕜 z • p.1 - p.2) = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    exact closure_apply_mem_of_isClosed hs h x

/-- On a Hilbert space, the deficiency subspace `N_z(S)` vanishes exactly when the shift
`x ↦ conj z • x - S x` has dense range. -/
theorem deficiencySubspace_eq_bot_iff_denseRange [CompleteSpace E] :
    S.deficiencySubspace z = ⊥ ↔
      DenseRange fun x : S.domain ↦ starRingEnd 𝕜 z • (x : E) - S x := by
  rw [deficiencySubspace, ← Submodule.topologicalClosure_eq_top_iff, DenseRange,
    ← coe_range_smulSub, Submodule.dense_iff_topologicalClosure_eq_top]

/-- For closed symmetric `S` on a Hilbert space and nonreal `z`, the deficiency subspace `N_z(S)`
vanishes exactly when the shift `x ↦ conj z • x - S x` is surjective. -/
theorem IsFormalAdjoint.deficiencySubspace_eq_bot_iff_smul_sub_surjective [CompleteSpace E]
    (hS : S.IsFormalAdjoint S) (hcl : S.IsClosed) (hz : RCLike.im z ≠ 0) :
    S.deficiencySubspace z = ⊥ ↔
      Function.Surjective fun x : S.domain ↦ starRingEnd 𝕜 z • (x : E) - S x := by
  rw [deficiencySubspace_eq_bot_iff_denseRange, DenseRange, dense_iff_closure_eq,
    (hS.isClosed_range_smul_sub hcl (by rwa [RCLike.conj_im, neg_ne_zero])).closure_eq,
    Set.range_eq_univ]

end Deficiency

/-- **A symmetric operator has no nonreal eigenvalue**: the quadratic form at an eigenvector for
`c` is `c * ‖x‖²`, whose imaginary part vanishes only if `x = 0`. -/
theorem IsFormalAdjoint.eq_zero_of_apply_eq_smul {A : E →ₗ.[𝕜] E} (hA : A.IsFormalAdjoint A)
    {c : 𝕜} (hc : RCLike.im c ≠ 0) {x : A.domain} (h : A x = c • (x : E)) : (x : E) = 0 := by
  have him := hA.im_inner_self_apply x
  rw [h, inner_smul_right] at him
  simp only [RCLike.mul_im, inner_self_im, inner_self_eq_norm_sq, mul_zero,
    zero_add] at him
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp him).resolve_left hc))

/-- **An eigenvector of a symmetric operator paired with an image.** If `v` is an eigenvector of a
symmetric operator `A` for the eigenvalue `c`, then `⟪v, A x⟫ = c * ⟪v, x⟫`: symmetry moves `A`
onto `v`, and `c` is real unless `v = 0` (`IsFormalAdjoint.eq_zero_of_apply_eq_smul`). -/
theorem IsFormalAdjoint.inner_apply_eq_mul_inner {A : E →ₗ.[𝕜] E} (hA : A.IsFormalAdjoint A)
    {v : A.domain} {c : 𝕜} (hv : A v = c • (v : E)) (x : A.domain) :
    inner 𝕜 (v : E) (A x) = c * inner 𝕜 (v : E) (x : E) := by
  by_cases hv0 : (v : E) = 0
  · rw [hv0, inner_zero_left, inner_zero_left, mul_zero]
  have hc : (starRingEnd 𝕜) c = c :=
    RCLike.conj_eq_iff_im.mpr (by_contra fun h ↦ hv0 (hA.eq_zero_of_apply_eq_smul h hv))
  rw [← hA v x, hv, inner_smul_left, hc]

/-- **Eigenvectors of a symmetric operator for distinct eigenvalues are orthogonal.** By
`IsFormalAdjoint.inner_apply_eq_mul_inner`, `d * ⟪x, y⟫ = ⟪x, A y⟫ = c * ⟪x, y⟫`. -/
theorem IsFormalAdjoint.inner_eq_zero_of_apply_eq_smul {A : E →ₗ.[𝕜] E}
    (hA : A.IsFormalAdjoint A) {x y : A.domain} {c d : 𝕜} (hx : A x = c • (x : E))
    (hy : A y = d • (y : E)) (hcd : c ≠ d) : inner 𝕜 (x : E) (y : E) = 0 := by
  have h := hA.inner_apply_eq_mul_inner hx y
  rw [hy, inner_smul_right, ← sub_eq_zero, ← sub_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hcd.symm)

/-- **Zero commutator expectation at an eigenvector of a symmetric operator.** If `A` is formally
self-adjoint and `ψ` is an eigenvector of `A` in `D(AB) ∩ D(BA)` for any `B : E →ₗ.[𝕜] E`, then
`⟪ψ, A (B ψ) - B (A ψ)⟫ = 0`. -/
theorem IsFormalAdjoint.inner_commutator_eq_zero_of_apply_eq_smul {A B : E →ₗ.[𝕜] E}
    (hA : A.IsFormalAdjoint A) {ψ : E} (hψA : ψ ∈ A.domain) (hψB : ψ ∈ B.domain)
    (hAB : B ⟨ψ, hψB⟩ ∈ A.domain) (hBA : A ⟨ψ, hψA⟩ ∈ B.domain)
    {lam : 𝕜} (hlam : A ⟨ψ, hψA⟩ = lam • ψ) :
    inner 𝕜 ψ (A ⟨B ⟨ψ, hψB⟩, hAB⟩ - B ⟨A ⟨ψ, hψA⟩, hBA⟩) = 0 := by
  have hB_smul : B ⟨A ⟨ψ, hψA⟩, hBA⟩ = lam • B ⟨ψ, hψB⟩ := by
    have hdom : (⟨A ⟨ψ, hψA⟩, hBA⟩ : B.domain) = lam • ⟨ψ, hψB⟩ :=
      Subtype.ext (by simpa using hlam)
    rw [hdom, map_smul]
  rw [inner_sub_right, hA.inner_apply_eq_mul_inner (v := ⟨ψ, hψA⟩) hlam ⟨B ⟨ψ, hψB⟩, hAB⟩,
    hB_smul, inner_smul_right, sub_self]

/-- **The range of a shift bounded below is dense.** If a shift `x ↦ c • x - A x` of a
self-adjoint partial linear map dominates `K * ‖x‖` for some `K > 0`, its range is dense: a vector
orthogonal to the range is an eigenvector of `A` for the eigenvalue `conj c`, which is excluded by
the lower bound when `c` is real and by symmetry when `c` is nonreal. -/
theorem _root_.IsSelfAdjoint.denseRange_smul_sub_of_norm_le [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) {c : 𝕜} {K : ℝ} (hK : 0 < K)
    (hbound : ∀ x : A.domain, K * ‖(x : E)‖ ≤ ‖c • (x : E) - A x‖) :
    DenseRange (fun x : A.domain => c • (x : E) - A x) := by
  refine (denseRange_smul_sub_iff hA.dense_domain).mpr fun y hAy => ?_
  obtain ⟨z, hz, hAz⟩ := LinearPMap.exists_of_le (LinearPMap.isSelfAdjoint_def.mp hA).le y
  have hz' : (y : E) = (z : E) := hz
  have heig : A z = (starRingEnd 𝕜) c • (z : E) := by rw [← hAz, hAy, hz']
  rw [hz']
  by_cases hc : RCLike.im c = 0
  · have h0 : c • (z : E) - A z = 0 := by
      rw [heig, RCLike.conj_eq_iff_im.mpr hc, sub_self]
    have h := hbound z
    rw [h0, norm_zero] at h
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hK)
  · refine hA.isFormalAdjoint.eq_zero_of_apply_eq_smul ?_ heig
    rw [RCLike.conj_im]
    exact neg_ne_zero.mpr hc

/-- **A shift of a self-adjoint partial linear map that is bounded below is surjective**: its
range is closed and dense. -/
theorem _root_.IsSelfAdjoint.smul_sub_surjective_of_norm_le [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) {c : 𝕜} {K : ℝ} (hK : 0 < K)
    (hbound : ∀ x : A.domain, K * ‖(x : E)‖ ≤ ‖c • (x : E) - A x‖) :
    Function.Surjective (fun x : A.domain => c • (x : E) - A x) := by
  intro y
  have hrange : Set.range (fun x : A.domain => c • (x : E) - A x) = Set.univ := by
    rw [← (isClosed_range_smul_sub_of_norm_le hA.isClosed hK hbound).closure_eq,
      (hA.denseRange_smul_sub_of_norm_le hK hbound).closure_range]
  rw [← Set.mem_range, hrange]
  exact Set.mem_univ y

/-- The range of a nonreal shift of a self-adjoint partial linear map is dense. -/
theorem _root_.IsSelfAdjoint.denseRange_smul_sub [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) {c : 𝕜} (hc : RCLike.im c ≠ 0) :
    DenseRange (fun x : A.domain => c • (x : E) - A x) :=
  hA.denseRange_smul_sub_of_norm_le (abs_pos.mpr hc)
    (hA.isFormalAdjoint.abs_im_mul_norm_le_norm_smul_sub c)

/-- **Nonreal shifts of a self-adjoint partial linear map are surjective**: their ranges are
closed and dense. -/
theorem _root_.IsSelfAdjoint.smul_sub_surjective [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) {c : 𝕜} (hc : RCLike.im c ≠ 0) :
    Function.Surjective (fun x : A.domain => c • (x : E) - A x) :=
  hA.smul_sub_surjective_of_norm_le (abs_pos.mpr hc)
    (hA.isFormalAdjoint.abs_im_mul_norm_le_norm_smul_sub c)

/-- **Nonreal shifts of a self-adjoint partial linear map are bijective.** Together with the lower
bound `IsFormalAdjoint.abs_im_mul_norm_le_norm_smul_sub`, which bounds the inverse by
`|im c|⁻¹`, this says that the resolvent set of a self-adjoint operator contains every nonreal
point. -/
theorem _root_.IsSelfAdjoint.smul_sub_bijective [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) {c : 𝕜} (hc : RCLike.im c ≠ 0) :
    Function.Bijective (fun x : A.domain => c • (x : E) - A x) :=
  ⟨hA.isFormalAdjoint.smul_sub_injective hc, hA.smul_sub_surjective hc⟩


/-- **The adjoint of a scalar multiple.** For a partial linear map `T` and a nonzero scalar `c`,
`(c • T)† = conj c • T†`; in particular the two adjoints have the same domain. If `T` is not
densely defined, both adjoints are the junk value `0` on their common domain. -/
theorem adjoint_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace E]
    (T : E →ₗ.[𝕜] F) {c : 𝕜} (hc : c ≠ 0) :
    (c • T)† = (starRingEnd 𝕜) c • T† := by
  have hdom : (c • T)†.domain = T†.domain := by
    ext y
    rw [mem_adjoint_domain_iff, mem_adjoint_domain_iff]
    -- `(c • T).domain` is definitionally `T.domain` (`LinearPMap.smul_domain` is `rfl`), which is
    -- why the two sides can be compared as functions on the same type.
    have h : ⇑((innerₛₗ 𝕜 y).comp (c • T).toFun) =
        fun x => c • ((innerₛₗ 𝕜 y).comp T.toFun) x := by
      funext x
      simp [inner_smul_right]
    rw [h]
    exact continuous_const_smul_iff₀ hc
  refine LinearPMap.ext hdom fun y hy hy' => ?_
  rw [LinearPMap.smul_apply]
  by_cases hT : Dense (T.domain : Set E)
  · have hT' : Dense ((c • T).domain : Set E) := by
      rw [LinearPMap.smul_domain]
      exact hT
    refine adjoint_apply_eq hT' ⟨y, hy⟩ fun x => ?_
    rw [inner_smul_left, RCLike.conj_conj, LinearPMap.smul_apply, inner_smul_right,
      adjoint_isFormalAdjoint hT ⟨y, hy'⟩ x]
  · have hT' : ¬Dense ((c • T).domain : Set E) := by
      rwa [LinearPMap.smul_domain]
    rw [adjoint_apply_of_not_dense hT' ⟨y, hy⟩, adjoint_apply_of_not_dense hT ⟨y, hy'⟩, smul_zero]

/-- A nonzero real multiple of a self-adjoint partial linear map is self-adjoint.
Nonzero scaling is necessary for equality of the full adjoint domains. -/
theorem _root_.IsSelfAdjoint.ofReal_smul [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) {r : ℝ} (hr : r ≠ 0) : IsSelfAdjoint ((r : 𝕜) • A) := by
  rw [isSelfAdjoint_def, adjoint_smul A (RCLike.ofReal_ne_zero.mpr hr),
    isSelfAdjoint_def.mp hA, RCLike.conj_ofReal]

/-- A partial linear map whose adjoint is its negative has dense domain: otherwise the adjoint is
the junk value `0`, so the map vanishes and every vector lies in the adjoint domain. -/
theorem dense_domain_of_adjoint_eq_neg [CompleteSpace E] {G : E →ₗ.[𝕜] E} (hG : G† = -G) :
    Dense (G.domain : Set E) := by
  by_contra h
  have hzero : ∀ x : G.domain, G x = 0 := fun x => by
    have hx : (x : E) ∈ G†.domain := by
      rw [hG, LinearPMap.neg_domain]
      exact x.property
    have h0 := adjoint_apply_of_not_dense h ⟨x, hx⟩
    rwa [LinearPMap.congr_fun hG hx x.property, LinearPMap.neg_apply, neg_eq_zero] at h0
  have htop : G.domain = ⊤ := by
    rw [← LinearPMap.neg_domain G, ← hG, Submodule.eq_top_iff']
    intro y
    rw [mem_adjoint_domain_iff]
    have hfun : ⇑((innerₛₗ 𝕜 y).comp G.toFun) = fun _ => 0 := by
      funext x
      rw [LinearMap.comp_apply, LinearPMap.toFun_eq_coe, hzero, innerₛₗ_apply_apply,
        inner_zero_right]
    rw [hfun]
    exact continuous_const
  exact h (by rw [htop, Submodule.top_coe]; exact dense_univ)

/-- **A skew-adjoint map times a nonzero purely imaginary scalar is self-adjoint**: if `G† = -G`
and `re c = 0`, `c ≠ 0`, then `c • G` is self-adjoint. At `c = ± i` this recovers the self-adjoint
operator behind a skew-adjoint generator. -/
theorem isSelfAdjoint_smul_of_adjoint_eq_neg [CompleteSpace E] {G : E →ₗ.[𝕜] E} {c : 𝕜}
    (hre : RCLike.re c = 0) (hc : c ≠ 0) (hG : G† = -G) : IsSelfAdjoint (c • G) := by
  have hconj : (starRingEnd 𝕜) c = -c := RCLike.ext (by simp [hre]) (by simp)
  rw [LinearPMap.isSelfAdjoint_def, adjoint_smul G hc, hG, hconj,
    LinearPMap.smul_neg, LinearPMap.neg_smul, neg_neg]

/-- **Shifts of formal adjoints are formal adjoints.** If `B` is a formal adjoint of `A`, then
`c • x - A x` and `conj c • y - B y` pair as `x` and `y` do after the shift. -/
theorem IsFormalAdjoint.inner_smul_sub_eq {A B : E →ₗ.[𝕜] E} (hAB : A.IsFormalAdjoint B) (c : 𝕜)
    (x : A.domain) (y : B.domain) :
    inner 𝕜 (c • (x : E) - A x) (y : E) =
      inner 𝕜 (x : E) ((starRingEnd 𝕜) c • (y : E) - B y) := by
  rw [inner_sub_left, inner_smul_left, inner_sub_right, inner_smul_right, hAB x y]

/-- **Conjugate-shift surjectivity makes the domain dense.** If `B` is a formal adjoint of `A` and
both `x ↦ c • x - A x` and `y ↦ conj c • y - B y` are surjective, then `A` is densely defined. -/
theorem IsFormalAdjoint.dense_domain_of_smul_sub_surjective [CompleteSpace E] {A B : E →ₗ.[𝕜] E}
    (hAB : A.IsFormalAdjoint B) {c : 𝕜}
    (hA : Function.Surjective fun x : A.domain => c • (x : E) - A x)
    (hB : Function.Surjective fun y : B.domain => (starRingEnd 𝕜) c • (y : E) - B y) :
    Dense (A.domain : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro z hz
  obtain ⟨y, rfl⟩ := hB z
  obtain ⟨x, hx⟩ := hA y
  have hx' : c • (x : E) - A x = y := hx
  have hxz : inner 𝕜 (x : E) ((starRingEnd 𝕜) c • (y : E) - B y) = 0 :=
    (Submodule.mem_orthogonal _ _).mp hz (x : E) x.property
  have hyy : inner 𝕜 (y : E) y = 0 := by
    calc inner 𝕜 (y : E) y = inner 𝕜 (c • (x : E) - A x) y := by rw [hx']
      _ = inner 𝕜 (x : E) ((starRingEnd 𝕜) c • (y : E) - B y) := hAB.inner_smul_sub_eq c x y
      _ = 0 := hxz
  have hy0 : y = 0 := Subtype.ext (inner_self_eq_zero.mp hyy)
  simp [hy0]

/-- **A formal adjoint with surjective conjugate shifts is the adjoint.** If `B` is a formal
adjoint of `A` and both `x ↦ c • x - A x` and `y ↦ conj c • y - B y` are surjective, then
`A† = B`. No separate density hypothesis on the domain of `A` is needed. -/
theorem IsFormalAdjoint.adjoint_eq_of_smul_sub_surjective [CompleteSpace E] {A B : E →ₗ.[𝕜] E}
    (hAB : A.IsFormalAdjoint B) {c : 𝕜}
    (hA : Function.Surjective fun x : A.domain => c • (x : E) - A x)
    (hB : Function.Surjective fun y : B.domain => (starRingEnd 𝕜) c • (y : E) - B y) :
    A† = B := by
  have hdense := hAB.dense_domain_of_smul_sub_surjective hA hB
  have hle : B ≤ A† := hAB.le_adjoint hdense
  refine (eq_of_le_of_domain_eq hle (le_antisymm hle.1 fun y hy => ?_)).symm
  let ya : A†.domain := ⟨y, hy⟩
  obtain ⟨x, hx⟩ := hB ((starRingEnd 𝕜) c • (y : E) - A† ya)
  have hx' : (starRingEnd 𝕜) c • (x : E) - B x = (starRingEnd 𝕜) c • y - A† ya := hx
  have hyx : y = (x : E) := by
    refine ext_inner_left 𝕜 fun w => ?_
    obtain ⟨v, rfl⟩ := hA w
    calc inner 𝕜 (c • (v : E) - A v) y
        = inner 𝕜 (v : E) ((starRingEnd 𝕜) c • y - A† ya) :=
          (adjoint_isFormalAdjoint hdense).symm.inner_smul_sub_eq c v ya
      _ = inner 𝕜 (v : E) ((starRingEnd 𝕜) c • (x : E) - B x) := by rw [hx']
      _ = inner 𝕜 (c • (v : E) - A v) x := (hAB.inner_smul_sub_eq c v x).symm
  simpa only [hyx] using x.property

/-- **A skew-symmetric map with surjective shifts `1 - G` and `1 + G` is skew-adjoint.** If `-G`
is a formal adjoint of `G` and both `x ↦ x - G x` and `x ↦ x + G x` are surjective, then
`G† = -G`. No separate density hypothesis on the domain of `G` is needed. -/
theorem IsFormalAdjoint.adjoint_eq_neg_of_surjective_sub_add [CompleteSpace E] {G : E →ₗ.[𝕜] E}
    (hG : G.IsFormalAdjoint (-G)) (hsub : Function.Surjective fun x : G.domain => (x : E) - G x)
    (hadd : Function.Surjective fun x : G.domain => (x : E) + G x) : G† = -G :=
  hG.adjoint_eq_of_smul_sub_surjective (c := 1) (by simpa only [one_smul] using hsub)
    fun t => by
      obtain ⟨x, hx⟩ := hadd t
      exact ⟨⟨x, by rw [neg_domain]; exact x.property⟩, by simpa only [map_one, one_smul, neg_apply,
        sub_neg_eq_add, Subtype.coe_eta] using hx⟩

/-! ## Real-shift self-adjointness criterion -/

/-- **Real-shift self-adjointness criterion.** A formally self-adjoint partial linear map on a
Hilbert space whose real shift `x ↦ c • x - A x` (`im c = 0`) is surjective is self-adjoint:
this is `adjoint_eq_of_smul_sub_surjective` at `B = A` using `conj c = c`. -/
theorem IsFormalAdjoint.isSelfAdjoint_of_surjective_smul_sub [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : A.IsFormalAdjoint A) {c : 𝕜} (hc : RCLike.im c = 0)
    (hsurj : Function.Surjective fun x : A.domain => c • (x : E) - A x) :
    IsSelfAdjoint A :=
  isSelfAdjoint_def.mpr <|
    hA.adjoint_eq_of_smul_sub_surjective hsurj (by simpa only [RCLike.conj_eq_iff_im.mpr hc])

/-- **Surjectivity of a real shift implies dense domain.** If `A` is formally self-adjoint and
`x ↦ c • x - A x` is surjective for a scalar `c` with `im c = 0`, then `A` is densely defined. -/
theorem IsFormalAdjoint.dense_domain_of_surjective_smul_sub [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : A.IsFormalAdjoint A) {c : 𝕜} (hc : RCLike.im c = 0)
    (hsurj : Function.Surjective fun x : A.domain => c • (x : E) - A x) :
    Dense (A.domain : Set E) :=
  (hA.isSelfAdjoint_of_surjective_smul_sub hc hsurj).dense_domain

/-- **Real-shift self-adjointness criterion (`A + c • I` form).** A formally self-adjoint partial
linear map on a Hilbert space for which `x ↦ A x + c • x` is surjective for a scalar `c` with
`im c = 0` is self-adjoint. -/
theorem IsFormalAdjoint.isSelfAdjoint_of_surjective_add_smul [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : A.IsFormalAdjoint A) {c : 𝕜} (hc : RCLike.im c = 0)
    (hsurj : Function.Surjective fun x : A.domain => A x + c • (x : E)) :
    IsSelfAdjoint A :=
  hA.isSelfAdjoint_of_surjective_smul_sub (c := -c) (by simpa using hc)
    ((A.surjective_neg_smul_sub_iff_surjective_add_smul c).mpr hsurj)

/-- Surjectivity of `x ↦ A x + c • x` (`im c = 0`) for a formally self-adjoint partial linear map
on a Hilbert space implies that its domain is dense. -/
theorem IsFormalAdjoint.dense_domain_of_surjective_add_smul [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : A.IsFormalAdjoint A) {c : 𝕜} (hc : RCLike.im c = 0)
    (hsurj : Function.Surjective fun x : A.domain => A x + c • (x : E)) :
    Dense (A.domain : Set E) :=
  (hA.isSelfAdjoint_of_surjective_add_smul hc hsurj).dense_domain

/-! ## Self-adjointness from weak solutions -/

/-- **Self-adjointness from weak solutions.** Let `A` be a symmetric operator, and `S` a set of
points of its graph. If every solution `(u, w)` of the weak equations `⟪u, b⟫ = ⟪w, a⟫` for
`(a, b) ∈ S` lies on the graph of `A`, then `A` is self-adjoint. Density of the domain need not be
assumed. -/
theorem IsFormalAdjoint.isSelfAdjoint_of_forall_mem_graph [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : A.IsFormalAdjoint A) {S : Set (E × E)} (hS : S ⊆ A.graph)
    (hw : ∀ u w : E, (∀ p ∈ S, ⟪u, p.2⟫_𝕜 = ⟪w, p.1⟫_𝕜) → (u, w) ∈ A.graph) :
    IsSelfAdjoint A := by
  -- If `w` is orthogonal to the domain then `(0, w)` solves the weak equations, so `w = A 0 = 0`.
  have hdom : Dense (A.domain : Set E) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    refine fun w hw₀ ↦ A.graph_fst_eq_zero_snd (hw 0 w fun p hp ↦ ?_) rfl
    rw [inner_zero_left, (Submodule.mem_orthogonal' _ _).1 hw₀ _
      (mem_domain_of_mem_graph (hS hp))]
  refine isSelfAdjoint_def.2 (le_antisymm (le_of_le_graph ?_) (hA.le_adjoint hdom))
  rintro ⟨u, w⟩ huw
  refine hw u w fun p hp ↦ ?_
  have hp' := mem_domain_of_mem_graph (hS hp)
  rw [(image_iff hp').2 (hS hp)]
  exact ((mem_graph_adjoint_iff hdom).1 huw ⟨p.1, hp'⟩).symm

end LinearPMap

end
