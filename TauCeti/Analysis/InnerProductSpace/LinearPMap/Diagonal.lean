/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import Mathlib.Algebra.FiniteSupport.Basic
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedRange
import TauCeti.Analysis.Normed.Lp.Finsupp
import TauCeti.Topology.Algebra.Module.LinearPMap.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Diagonal operators in a Hilbert basis

Let `b` be a Hilbert basis of a Hilbert space `E` and `c : ι → 𝕜` an arbitrary family of scalars.
The *diagonal operator* `b.diagonalPMap c` multiplies the `i`-th coordinate `⟪b i, x⟫` of a vector
by `c i`. It is a partial linear map, defined on the vectors whose rescaled coordinates are still
square-summable,

`dom (b.diagonalPMap c) = {x | ∑ᵢ ‖c i * ⟪b i, x⟫‖² < ∞}`,

and it is unbounded unless `c` is. For a bounded family `m ∈ ℓ^∞` it is the bounded diagonal
operator `b.diagonal m` (`HilbertBasis.diagonalPMap_eq_toPMap`). Its graph is described
coordinatewise (`HilbertBasis.mem_graph_diagonalPMap_iff`), so it is closed. Its domain contains
every basis vector and is dense, and its adjoint is the diagonal operator of the conjugate family
(`HilbertBasis.adjoint_diagonalPMap`), so it is self-adjoint for a real family.
Composition multiplies the families (`HilbertBasis.diagonalPMap_apply_diagonalPMap_apply`) and
addition adds them on the common domain (`HilbertBasis.diagonalPMap_add_diagonalPMap_le`), which
for nonnegative families is the whole domain of the sum
(`HilbertBasis.diagonalPMap_add_diagonalPMap_of_nonneg`). Its kernel is the closed span of the
basis vectors `b i` with `c i = 0` (`HilbertBasis.ker_diagonalPMap`), and its `finrank` is the
number `Nat.card {i | c i = 0}` of these indices, which is `0` when infinitely many coefficients
vanish (`HilbertBasis.finrank_ker_diagonalPMap`). A bounded operator which only connects basis
vectors `b j` to basis vectors `b i` with `c i = d j` maps the graph of `b.diagonalPMap d` into
that of `b.diagonalPMap c` (`HilbertBasis.map_mem_graph_diagonalPMap`). Two diagonal operators
`A` and `B` with real coefficients satisfy `⟪A u, B v⟫ = ⟪B u, A v⟫` on their common domain
(`HilbertBasis.inner_eq_inner_of_mem_graph_diagonalPMap`).

Diagonal operators are the functional calculus of operators with a Hilbert basis of eigenvectors.
If a closed symmetric operator `A`, for instance a self-adjoint one, has a Hilbert basis `b` of
eigenvectors with eigenvalues `λ i`, then `A` *is* the diagonal operator `b.diagonalPMap λ`
(`LinearPMap.IsFormalAdjoint.eq_diagonalPMap`): symmetry gives `A ≤ b.diagonalPMap λ` and
closedness the reverse inclusion. For real eigenvalues this gives the graph-domain criterion: `x`
lies in the domain of `A` if and only if `∑ᵢ (1 + λ i ²) ‖⟪b i, x⟫‖² < ∞`, and this sum is the
squared graph norm `‖x‖² + ‖A x‖²`. For any function `f : ℝ → 𝕜` the operator
`f(A) = b.diagonalPMap (f ∘ λ)` does not depend on the chosen eigenbasis
(`LinearPMap.IsFormalAdjoint.diagonalPMap_eq_diagonalPMap`): an eigenvector of one
eigenbasis is orthogonal to the vectors of another eigenbasis with different eigenvalues. By
`LinearPMap.IsFormalAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent`, a
self-adjoint operator with compact resolvent, such as the Dirac operator of a spectral triple, has
such an eigenbasis, so `f(A)` makes sense for `f = |·|`, `sign`, `exp (-t ·)` and powers.

No measurability of `f` is needed: `b.diagonalPMap (f ∘ λ)` acts coordinatewise in the eigenbasis,
so `f` only enters through its values `f (λ i)` at the eigenvalues.

## Main definitions

* `HilbertBasis.diagonalPMap b c`: the diagonal partial linear map with coefficients `c` in the
  Hilbert basis `b`.

## Main results

* `HilbertBasis.mem_diagonalPMap_domain_iff`, `HilbertBasis.inner_diagonalPMap_apply`,
  `HilbertBasis.mem_graph_diagonalPMap_iff`: the domain, the coordinates and the graph of a
  diagonal operator.
* `HilbertBasis.subScalar_diagonalPMap`: a scalar shift of a diagonal operator is diagonal.
* `HilbertBasis.default_diagonalPMap_apply`: in the standard Hilbert basis of `ℓ²(ι, 𝕜)` a
  diagonal operator multiplies the entries.
* `HilbertBasis.mem_diagonalPMap_domain_of_hasFiniteSupport`: finitely supported vectors lie in
  the domain.
* `HilbertBasis.hasSum_diagonalPMap_apply`: the expansion
  `b.diagonalPMap c x = ∑ᵢ c i ⟪b i, x⟫ • b i`.
* `HilbertBasis.diagonalPMap_domain_eq_top`: a bounded family gives an everywhere defined operator,
  and `HilbertBasis.diagonalPMap_eq_toPMap` identifies it with the bounded diagonal operator.
* `HilbertBasis.isClosed_diagonalPMap`: diagonal operators are closed.
* `HilbertBasis.hasSum_diagonalPMap_graph` and `HilbertBasis.hasCore_diagonalPMap`: the diagonal
  expansion converges in the graph, and the span of the basis vectors is a core.
* `HilbertBasis.mem_ker_diagonalPMap_iff`, `HilbertBasis.ker_diagonalPMap` and
  `HilbertBasis.finrank_ker_diagonalPMap`: the kernel and its dimension;
  `HilbertBasis.ker_diagonalPMap_eq_span`,
  `HilbertBasis.finiteDimensional_ker_diagonalPMap_of_finite` and
  `HilbertBasis.finite_setOf_eq_zero_of_finiteDimensional_ker`: a kernel is
  finite-dimensional exactly when finitely many coefficients vanish, and is then the span of the
  corresponding basis vectors.
* `HilbertBasis.isClosed_range_diagonalPMap_iff`: a diagonal operator has closed range exactly when
  its nonzero coefficients are bounded away from zero.
* `HilbertBasis.apply_mem_ker_diagonalPMap`, `HilbertBasis.apply_mem_ker_diagonalPMap_of_eq_neg`
  and `HilbertBasis.trace_restrict_ker_diagonalPMap`: bounded operators preserving the kernel, in
  particular those anticommuting with the operator, and their trace on a finite-dimensional
  kernel.
* `HilbertBasis.adjoint_diagonalPMap`, `HilbertBasis.isSelfAdjoint_diagonalPMap`: the adjoint of
  `b.diagonalPMap c` is `b.diagonalPMap (star c)`, so diagonal operators are self-adjoint for
  self-adjoint coefficient families.
* `HilbertBasis.le_diagonalPMap_iff`: the restrictions of a diagonal operator.
* `HilbertBasis.diagonalPMap_apply_mem_diagonalPMap_domain_iff`,
  `HilbertBasis.diagonalPMap_apply_diagonalPMap_apply`,
  `HilbertBasis.diagonalPMap_add_diagonalPMap_le`,
  `HilbertBasis.diagonalPMap_add_diagonalPMap_of_nonneg`: composition and sum of diagonal
  operators.
* `HilbertBasis.map_mem_graph_diagonalPMap`, `HilbertBasis.map_neg_mem_graph_diagonalPMap`: bounded
  operators intertwining two diagonal operators, and anticommuting with one.
* `HilbertBasis.projection_mem_graph_diagonalPMap`: the coordinate projections `b.projection s`
  commute with every diagonal operator in the same basis.
* `HilbertBasis.inner_eq_inner_of_mem_graph_diagonalPMap`: `⟪A u, B v⟫ = ⟪B u, A v⟫` for two
  diagonal operators `A` and `B` with real coefficients.
* `LinearPMap.IsFormalAdjoint.le_diagonalPMap`, `LinearPMap.IsClosed.diagonalPMap_le` and
  `LinearPMap.IsFormalAdjoint.eq_diagonalPMap`: a symmetric operator with a Hilbert basis of
  eigenvectors is contained in, a closed one contains, and a closed symmetric one, in particular a
  self-adjoint one (`IsSelfAdjoint.eq_diagonalPMap`), is equal to the diagonal operator of its
  eigenvalues.
* `LinearPMap.IsFormalAdjoint.hasSum_norm_sq_add_norm_apply_sq` and
  `LinearPMap.IsFormalAdjoint.mem_domain_iff_summable` (`IsSelfAdjoint.mem_domain_iff_summable`):
  the graph norm in an eigenbasis and the graph-domain criterion.
* `LinearPMap.IsFormalAdjoint.diagonalPMap_eq_diagonalPMap`: the eigenbasis functional calculus is
  independent of the eigenbasis.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  §VIII.3 (multiplication operators and the spectral theorem).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  §XIII.14.
* A. Connes, *Noncommutative Geometry*, Chapter IV, §2.
-/

public section

noncomputable section

open LinearPMap
open scoped ENNReal InnerProductSpace lp

namespace HilbertBasis

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (b : HilbertBasis ι 𝕜 E) (c d : ι → 𝕜)

/-- The **diagonal operator** with coefficients `c` in the Hilbert basis `b`: the partial linear map
multiplying the `i`-th coordinate `⟪b i, x⟫` by `c i`. Its domain consists of the vectors `x` for
which `∑ᵢ ‖c i * ⟪b i, x⟫‖²` is finite (`HilbertBasis.mem_diagonalPMap_domain_iff`). -/
def diagonalPMap : E →ₗ.[𝕜] E where
  domain :=
    { carrier := {x | Memℓp (fun i ↦ c i * ⟪b i, x⟫_𝕜) 2}
      add_mem' {x y} hx hy := by
        simp only [Set.mem_ofPred_eq, inner_add_right, mul_add]
        exact hx.add hy
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, inner_zero_right, mul_zero]
        exact zero_memℓp
      smul_mem' a x hx := by
        simpa only [Set.mem_ofPred_eq, inner_smul_right, mul_left_comm] using hx.const_mul a }
  toFun :=
    { toFun x := b.repr.symm ⟨fun i ↦ c i * ⟪b i, (x : E)⟫_𝕜, x.property⟩
      map_add' x y := by
        rw [← _root_.map_add]
        congr 1
        ext i
        simp only [FunLike.coe_add, Pi.add_apply, lp.coe_mk, Submodule.coe_add, inner_add_right,
          mul_add]
      map_smul' a x := by
        rw [RingHom.id_apply, ← _root_.map_smul]
        congr 1
        ext i
        simp [inner_smul_right, mul_left_comm] }

private theorem diagonalPMap_apply_eq_repr_symm (x : (b.diagonalPMap c).domain) :
    b.diagonalPMap c x = b.repr.symm ⟨fun i ↦ c i * ⟪b i, (x : E)⟫_𝕜, x.property⟩ :=
  rfl

/-- A vector lies in the domain of `b.diagonalPMap c` if and only if its rescaled coordinate family
`c i * ⟪b i, x⟫` lies in `ℓ²`. -/
theorem mem_diagonalPMap_domain_iff_memℓp {x : E} :
    x ∈ (b.diagonalPMap c).domain ↔ Memℓp (fun i ↦ c i * ⟪b i, x⟫_𝕜) 2 :=
  Iff.rfl

/-- A vector lies in the domain of the diagonal operator `b.diagonalPMap c` if and only if its
rescaled coordinates `c i * ⟪b i, x⟫` are square-summable. -/
theorem mem_diagonalPMap_domain_iff {x : E} :
    x ∈ (b.diagonalPMap c).domain ↔ Summable fun i ↦ ‖c i * ⟪b i, x⟫_𝕜‖ ^ 2 := by
  rw [mem_diagonalPMap_domain_iff_memℓp, memℓp_gen_iff (by norm_num)]
  norm_num

/-- A vector with finitely many nonzero coordinates `⟪b i, x⟫` lies in the domain of every
diagonal operator `b.diagonalPMap c`. -/
theorem mem_diagonalPMap_domain_of_hasFiniteSupport {x : E}
    (hx : (fun i ↦ ⟪b i, x⟫_𝕜).HasFiniteSupport) : x ∈ (b.diagonalPMap c).domain := by
  rw [mem_diagonalPMap_domain_iff_memℓp]
  exact (Function.HasFiniteSupport.fun_mul_right c hx).memℓp 2

/-- The coordinates of `b.diagonalPMap c x` in the Hilbert basis `b` are `c i * ⟪b i, x⟫`. -/
@[simp]
theorem repr_diagonalPMap_apply (x : (b.diagonalPMap c).domain) (i : ι) :
    b.repr (b.diagonalPMap c x) i = c i * ⟪b i, (x : E)⟫_𝕜 := by
  rw [diagonalPMap_apply_eq_repr_symm, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Pairing `b.diagonalPMap c x` with the basis vector `b i` gives `c i * ⟪b i, x⟫`. -/
@[simp]
theorem inner_diagonalPMap_apply (x : (b.diagonalPMap c).domain) (i : ι) :
    ⟪b i, b.diagonalPMap c x⟫_𝕜 = c i * ⟪b i, (x : E)⟫_𝕜 := by
  rw [← b.repr_apply_apply, repr_diagonalPMap_apply]

open scoped lp in
/-- In the standard Hilbert basis of `ℓ²(ι, 𝕜)` the diagonal operator multiplies the entries:
`(diagonalPMap c x) i = c i * x i`. -/
@[simp]
theorem default_diagonalPMap_apply (c : ι → 𝕜)
    (x : ((default : HilbertBasis ι 𝕜 ℓ²(ι, 𝕜)).diagonalPMap c).domain) (i : ι) :
    ((default : HilbertBasis ι 𝕜 ℓ²(ι, 𝕜)).diagonalPMap c x : ℓ²(ι, 𝕜)) i =
      c i * (x : ℓ²(ι, 𝕜)) i := by
  rw [← inner_default_apply, ← inner_default_apply (x : ℓ²(ι, 𝕜))]
  exact inner_diagonalPMap_apply _ _ x i

/-- A vector `y` is the image of `x` under the diagonal operator if and only if its coordinates are
those of `x` multiplied by `c`. -/
theorem diagonalPMap_apply_eq_iff (x : (b.diagonalPMap c).domain) {y : E} :
    b.diagonalPMap c x = y ↔ ∀ i, ⟪b i, y⟫_𝕜 = c i * ⟪b i, (x : E)⟫_𝕜 := by
  refine ⟨fun h i ↦ h ▸ b.inner_diagonalPMap_apply c x i, fun h ↦ ?_⟩
  refine b.repr.injective (lp.ext (funext fun i ↦ ?_))
  rw [repr_diagonalPMap_apply, b.repr_apply_apply, h]

/-- **The graph of a diagonal operator.** A pair `(x, y)` lies in the graph of `b.diagonalPMap c` if
and only if `⟪b i, y⟫ = c i * ⟪b i, x⟫` for every `i`; in that case `x` automatically lies in the
domain. -/
theorem mem_graph_diagonalPMap_iff {x y : E} :
    (x, y) ∈ (b.diagonalPMap c).graph ↔ ∀ i, ⟪b i, y⟫_𝕜 = c i * ⟪b i, x⟫_𝕜 := by
  constructor
  · intro hp
    obtain ⟨x', hx'⟩ := (mem_graph_iff' _).1 hp
    obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 hx'
    exact (b.diagonalPMap_apply_eq_iff c x').1 rfl
  · intro h
    have hx : x ∈ (b.diagonalPMap c).domain := by
      have hf : (fun i ↦ c i * ⟪b i, x⟫_𝕜) = ⇑(b.repr y) :=
        funext fun i ↦ by rw [b.repr_apply_apply, h]
      rw [mem_diagonalPMap_domain_iff_memℓp, hf]
      exact lp.memℓp _
    exact (mem_graph_iff _).2 ⟨⟨x, hx⟩, rfl, (b.diagonalPMap_apply_eq_iff c ⟨x, hx⟩).2 h⟩

/-- **Scalar shifts of a diagonal operator.** Subtracting `z I` from `b.diagonalPMap c` subtracts
`z` from every coefficient. -/
@[simp]
theorem subScalar_diagonalPMap (z : 𝕜) :
    (b.diagonalPMap c).subScalar z = b.diagonalPMap fun i ↦ c i - z := by
  refine eq_of_eq_graph (Submodule.ext fun ⟨x, y⟩ ↦ ?_)
  rw [mem_graph_subScalar_iff, mem_graph_diagonalPMap_iff, mem_graph_diagonalPMap_iff]
  simp only [inner_add_right, inner_smul_right, sub_mul, eq_sub_iff_add_eq]

/-- **Basis expansion of a diagonal operator.** `b.diagonalPMap c x = ∑ᵢ (c i * ⟪b i, x⟫) • b i`. -/
theorem hasSum_diagonalPMap_apply (x : (b.diagonalPMap c).domain) :
    HasSum (fun i ↦ (c i * ⟪b i, (x : E)⟫_𝕜) • b i) (b.diagonalPMap c x) := by
  simpa only [repr_diagonalPMap_apply] using b.hasSum_repr (b.diagonalPMap c x)

/-- Fourier truncations of a domain vector converge together with their diagonal images. -/
theorem hasSum_diagonalPMap_graph (x : (b.diagonalPMap c).domain) :
    HasSum (fun i ↦ ⟪b i, (x : E)⟫_𝕜 • ((b i, c i • b i) : E × E))
      ((x : E), b.diagonalPMap c x) := by
  refine ((b.hasSum_repr (x : E)).prodMk (b.hasSum_diagonalPMap_apply c x)).congr_fun
    fun i ↦ ?_
  rw [b.repr_apply_apply, Prod.smul_mk, smul_smul, mul_comm]

/-- **Parseval's identity for a diagonal operator.**
`‖b.diagonalPMap c x‖² = ∑ᵢ ‖c i * ⟪b i, x⟫‖²`. -/
theorem hasSum_norm_diagonalPMap_apply_sq (x : (b.diagonalPMap c).domain) :
    HasSum (fun i ↦ ‖c i * ⟪b i, (x : E)⟫_𝕜‖ ^ 2) (‖b.diagonalPMap c x‖ ^ 2) := by
  simpa only [inner_diagonalPMap_apply] using b.hasSum_norm_inner_sq (b.diagonalPMap c x)

/-- The coordinates of `c i • b i` are those of `b i` multiplied by `c`. -/
private theorem inner_smul_self (i j : ι) : ⟪b j, c i • b i⟫_𝕜 = c j * ⟪b j, b i⟫_𝕜 := by
  classical
  rw [inner_smul_right, orthonormal_iff_ite.1 b.orthonormal j i]
  split_ifs with h <;> simp [h]

/-- Every vector of the Hilbert basis lies in the domain of a diagonal operator. -/
@[simp]
theorem self_mem_diagonalPMap_domain (i : ι) : b i ∈ (b.diagonalPMap c).domain :=
  mem_domain_of_mem_graph <| (b.mem_graph_diagonalPMap_iff c).2 (b.inner_smul_self c i)

/-- The basis vectors are eigenvectors of a diagonal operator:
`b.diagonalPMap c (b i) = c i • b i`. -/
@[simp]
theorem diagonalPMap_apply_self (i : ι) :
    b.diagonalPMap c ⟨b i, b.self_mem_diagonalPMap_domain c i⟩ = c i • b i :=
  (b.diagonalPMap_apply_eq_iff c _).2 (b.inner_smul_self c i)

/-- **Restrictions of a diagonal operator.** A partial linear map `T` is a restriction of
`b.diagonalPMap c` if and only if the coordinates of `T x` are those of `x` multiplied by `c`. -/
theorem le_diagonalPMap_iff {T : E →ₗ.[𝕜] E} :
    T ≤ b.diagonalPMap c ↔ ∀ (x : T.domain) (i : ι), ⟪b i, T x⟫_𝕜 = c i * ⟪b i, (x : E)⟫_𝕜 := by
  refine ⟨fun h x i ↦ by rw [apply_comp_inclusion h x, inner_diagonalPMap_apply,
    Submodule.coe_inclusion], fun h ↦ le_of_le_graph ?_⟩
  intro p hp
  obtain ⟨x', rfl⟩ := (mem_graph_iff' T).1 hp
  exact (b.mem_graph_diagonalPMap_iff c).2 (h x')

/-- The domain of a diagonal operator contains the span of the Hilbert basis. -/
theorem span_le_diagonalPMap_domain : Submodule.span 𝕜 (Set.range b) ≤ (b.diagonalPMap c).domain :=
  Submodule.span_le.2 <| Set.range_subset_iff.2 (b.self_mem_diagonalPMap_domain c)

/-- A diagonal operator is densely defined. -/
theorem dense_diagonalPMap_domain : Dense ((b.diagonalPMap c).domain : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff, ← b.dense_span]
  exact Submodule.topologicalClosure_mono (b.span_le_diagonalPMap_domain c)

/-- A diagonal operator with bounded coefficients is defined everywhere. -/
theorem diagonalPMap_domain_eq_top {C : ℝ} (hc : ∀ i, ‖c i‖ ≤ C) :
    (b.diagonalPMap c).domain = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x ↦ (b.mem_diagonalPMap_domain_iff c).2 ?_
  refine ((b.summable_norm_inner_sq x).mul_left (C ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity)
    fun i ↦ ?_
  rw [norm_mul, mul_pow]
  gcongr
  exact hc i

/-- For a bounded family `m ∈ ℓ^∞`, the diagonal partial linear map is the everywhere defined
bounded diagonal operator `b.diagonal m`. -/
theorem diagonalPMap_eq_toPMap (m : ℓ^∞(ι, 𝕜)) :
    b.diagonalPMap m = ((b.diagonal m : E →L[𝕜] E) : E →ₗ[𝕜] E).toPMap ⊤ := by
  refine (eq_of_le_of_domain_eq ((b.le_diagonalPMap_iff _).2 fun x i ↦ ?_) ?_).symm
  · -- `LinearMap.toPMap_apply` holds by `rfl`; `rw` with it fails on the coercions here.
    change ⟪b i, b.diagonal m x⟫_𝕜 = _
    rw [← b.repr_apply_apply, repr_diagonal, b.repr_apply_apply]
  · rw [LinearMap.toPMap_domain,
      b.diagonalPMap_domain_eq_top m (lp.norm_apply_le_norm ENNReal.top_ne_zero m)]

/-- The domain of a composite of diagonal operators: `b.diagonalPMap d x` lies in the domain of
`b.diagonalPMap c` if and only if `x` lies in the domain of `b.diagonalPMap (c * d)`. -/
theorem diagonalPMap_apply_mem_diagonalPMap_domain_iff (x : (b.diagonalPMap d).domain) :
    (b.diagonalPMap d x : E) ∈ (b.diagonalPMap c).domain ↔
      (x : E) ∈ (b.diagonalPMap (c * d)).domain := by
  simp only [mem_diagonalPMap_domain_iff, inner_diagonalPMap_apply, Pi.mul_apply, mul_assoc]

/-- **Composition of diagonal operators.**
`b.diagonalPMap c (b.diagonalPMap d x) = b.diagonalPMap (c * d) x`
whenever the left-hand side is defined. -/
theorem diagonalPMap_apply_diagonalPMap_apply (x : (b.diagonalPMap d).domain)
    (hx : (b.diagonalPMap d x : E) ∈ (b.diagonalPMap c).domain) :
    b.diagonalPMap c ⟨b.diagonalPMap d x, hx⟩ =
      b.diagonalPMap (c * d)
        ⟨x, (b.diagonalPMap_apply_mem_diagonalPMap_domain_iff c d x).1 hx⟩ := by
  rw [diagonalPMap_apply_eq_iff]
  intro i
  simp [mul_assoc]

/-- **Sum of diagonal operators.** `b.diagonalPMap c + b.diagonalPMap d`, defined on the
intersection of the two domains, is a restriction of `b.diagonalPMap (c + d)`. -/
theorem diagonalPMap_add_diagonalPMap_le :
    b.diagonalPMap c + b.diagonalPMap d ≤ b.diagonalPMap (c + d) :=
  (b.le_diagonalPMap_iff _).2 fun x i ↦ by
    rw [LinearPMap.add_apply, inner_add_right, inner_diagonalPMap_apply, inner_diagonalPMap_apply,
      Pi.add_apply, add_mul]

open scoped ComplexOrder in
/-- **Sum of nonnegative diagonal operators.** For nonnegative coefficients `c` and `d`,
`b.diagonalPMap c + b.diagonalPMap d`, defined on the intersection of the two domains, is
`b.diagonalPMap (c + d)`, domains included. Without nonnegativity this fails: for
`c n = n` and `d n = -n` in the standard Hilbert basis of `ℓ²(ℕ)`, `b.diagonalPMap (c + d)` is the
zero operator on all of `ℓ²(ℕ)`, while the domain of the unbounded `b.diagonalPMap c` is proper. -/
theorem diagonalPMap_add_diagonalPMap_of_nonneg (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i) :
    b.diagonalPMap c + b.diagonalPMap d = b.diagonalPMap (c + d) := by
  have hle (e : ι → 𝕜) (he : ∀ i, ‖e i‖ ≤ ‖c i + d i‖) :
      (b.diagonalPMap (c + d)).domain ≤ (b.diagonalPMap e).domain := fun x hx ↦ by
    rw [mem_diagonalPMap_domain_iff] at hx ⊢
    refine hx.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ ?_
    rw [norm_mul, norm_mul, Pi.add_apply]
    gcongr
    exact he i
  -- For nonnegative `z`, `‖z‖` is its real part, and real parts are monotone.
  have hnorm {z w : 𝕜} (hz : 0 ≤ z) (hw : 0 ≤ w) (hzw : z ≤ w) : ‖z‖ ≤ ‖w‖ := by
    rw [← RCLike.ofReal_le_ofReal (K := 𝕜), RCLike.norm_of_nonneg' hz, RCLike.norm_of_nonneg' hw]
    exact hzw
  refine LinearPMap.eq_of_le_of_domain_eq (b.diagonalPMap_add_diagonalPMap_le c d)
    (le_antisymm (b.diagonalPMap_add_diagonalPMap_le c d).1 fun x hx ↦ ⟨?_, ?_⟩)
  · exact hle c (fun i ↦ hnorm (hc i) (add_nonneg (hc i) (hd i)) (le_add_of_nonneg_right (hd i)))
      hx
  · exact hle d (fun i ↦ hnorm (hd i) (add_nonneg (hc i) (hd i)) (le_add_of_nonneg_left (hc i)))
      hx

variable {c d} in
/-- **Bounded operators intertwining diagonal operators.** If a bounded operator `K` only connects a
basis vector `b j` to basis vectors `b i` with `c i = d j`, that is `⟪b i, K (b j)⟫ = 0` unless
`c i = d j`, then `K` maps the graph of `b.diagonalPMap d` into the graph of `b.diagonalPMap c`:
`K` maps the domain of `b.diagonalPMap d` into that of `b.diagonalPMap c`, and
`b.diagonalPMap c (K x) = K (b.diagonalPMap d x)`. -/
theorem map_mem_graph_diagonalPMap (K : E →L[𝕜] E)
    (hK : ∀ i j, ⟪b i, K (b j)⟫_𝕜 ≠ 0 → c i = d j) {x y : E}
    (hxy : (x, y) ∈ (b.diagonalPMap d).graph) : (K x, K y) ∈ (b.diagonalPMap c).graph := by
  rw [mem_graph_diagonalPMap_iff] at hxy ⊢
  intro i
  have hy := b.hasSum_inner_mul_inner_apply K (b i) y
  simp only [hxy] at hy
  refine hy.unique ((b.hasSum_inner_mul_inner_apply K (b i) x).mul_left (c i) |>.congr_fun
    fun j ↦ ?_)
  by_cases h : ⟪b i, K (b j)⟫_𝕜 = 0
  · simp [h]
  · rw [hK i j h]
    ring

variable {c} in
/-- **Coordinate projections commute with diagonal operators.** For every set `s` of indices, the
coordinate projection `b.projection s` maps the graph of `b.diagonalPMap c` into itself: it maps
the domain into the domain, and `b.diagonalPMap c (b.projection s x) = b.projection s
(b.diagonalPMap c x)`. -/
theorem projection_mem_graph_diagonalPMap (s : Set ι) {x y : E}
    (hxy : (x, y) ∈ (b.diagonalPMap c).graph) :
    (b.projection s x, b.projection s y) ∈ (b.diagonalPMap c).graph := by
  classical
  refine b.map_mem_graph_diagonalPMap (b.projection s) (fun i j h ↦ ?_) hxy
  rw [projection_apply_self, Set.indicator_apply] at h
  split_ifs at h
  · obtain rfl : i = j := by_contra fun hij ↦ h (b.orthonormal.inner_eq_zero hij)
    rfl
  · simp at h

variable {c} in
/-- **Bounded operators anticommuting with a diagonal operator.** If a bounded operator `K` only
connects a basis vector `b j` to basis vectors `b i` with `c i = -c j`, then it anticommutes with
`b.diagonalPMap c`: if `(x, y)` lies on its graph, so does `(K x, -K y)`. -/
theorem map_neg_mem_graph_diagonalPMap (K : E →L[𝕜] E)
    (hK : ∀ i j, ⟪b i, K (b j)⟫_𝕜 ≠ 0 → c i = -c j) {x y : E}
    (hxy : (x, y) ∈ (b.diagonalPMap c).graph) : (K x, -K y) ∈ (b.diagonalPMap c).graph := by
  have h' : (x, -y) ∈ (b.diagonalPMap (-c)).graph := by
    rw [mem_graph_diagonalPMap_iff] at hxy ⊢
    intro i
    rw [inner_neg_right, hxy, Pi.neg_apply, neg_mul]
  rw [← _root_.map_neg]
  exact b.map_mem_graph_diagonalPMap K (fun i j hij ↦ by rw [hK i j hij, Pi.neg_apply]) h'

/-- Pairing the images of two vectors under two diagonal operators with real coefficients in
opposite orders gives the same result: `⟪A u, B v⟫ = ⟪B u, A v⟫` for `A = b.diagonalPMap e` and
`B = b.diagonalPMap e'`. -/
theorem inner_eq_inner_of_mem_graph_diagonalPMap (e e' : ι → ℝ) {u v a β a' β' : E}
    (ha : (u, a) ∈ (b.diagonalPMap fun i ↦ (e i : 𝕜)).graph)
    (hβ : (u, β) ∈ (b.diagonalPMap fun i ↦ (e' i : 𝕜)).graph)
    (ha' : (v, a') ∈ (b.diagonalPMap fun i ↦ (e i : 𝕜)).graph)
    (hβ' : (v, β') ∈ (b.diagonalPMap fun i ↦ (e' i : 𝕜)).graph) :
    ⟪a, β'⟫_𝕜 = ⟪β, a'⟫_𝕜 := by
  rw [mem_graph_diagonalPMap_iff] at ha hβ ha' hβ'
  rw [← b.tsum_inner_mul_inner a β', ← b.tsum_inner_mul_inner β a']
  refine tsum_congr fun i ↦ ?_
  rw [← inner_conj_symm, ha, ← inner_conj_symm β, hβ, hβ', ha']
  simp only [map_mul, RCLike.conj_ofReal]
  ring

/-- A diagonal operator is closed: its graph is cut out by the closed conditions
`⟪b i, y⟫ = c i * ⟪b i, x⟫` (`HilbertBasis.mem_graph_diagonalPMap_iff`). -/
theorem isClosed_diagonalPMap : (b.diagonalPMap c).IsClosed := by
  have h : ((b.diagonalPMap c).graph : Set (E × E)) =
      ⋂ i, {p | ⟪b i, p.2⟫_𝕜 = c i * ⟪b i, p.1⟫_𝕜} := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    exact b.mem_graph_diagonalPMap_iff c
  rw [LinearPMap.IsClosed, h]
  exact isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) (by fun_prop)

/-- The finite linear combinations of the vectors of a Hilbert basis form an operator core for
every diagonal partial map in that basis. -/
theorem hasCore_diagonalPMap :
    (b.diagonalPMap c).HasCore (Submodule.span 𝕜 (Set.range b)) := by
  refine ((b.isClosed_diagonalPMap c).hasCore_iff_graph_subset_closure
    (b.span_le_diagonalPMap_domain c)).2 ?_
  intro p hp
  obtain ⟨x, rfl⟩ := ((b.diagonalPMap c).mem_graph_iff').1 hp
  refine mem_closure_of_tendsto (b.hasSum_diagonalPMap_graph c x)
    (Filter.Eventually.of_forall fun s ↦ ?_)
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  refine (LinearPMap.mem_graph_iff _).2
    ⟨⟨b i, Submodule.subset_span (Set.mem_range_self i), b.self_mem_diagonalPMap_domain c i⟩,
      rfl, ?_⟩
  exact (domRestrict_apply rfl).trans (b.diagonalPMap_apply_self c i)

/-- **The kernel of a diagonal operator.** A vector lies in the kernel of `b.diagonalPMap c` if and
only if its coordinates `⟪b i, x⟫` vanish at every index `i` with `c i ≠ 0`. -/
theorem mem_ker_diagonalPMap_iff {x : E} :
    x ∈ (b.diagonalPMap c).ker ↔ ∀ i, c i ≠ 0 → ⟪b i, x⟫_𝕜 = 0 := by
  rw [mem_ker_iff_mem_graph, mem_graph_diagonalPMap_iff]
  refine forall_congr' fun i ↦ ?_
  rw [inner_zero_right, eq_comm, mul_eq_zero]
  exact ⟨fun h hc ↦ h.resolve_left hc, fun h ↦ or_iff_not_imp_left.2 h⟩

/-- The kernel of a diagonal operator is the closed span of the basis vectors `b i` at which the
coefficient `c i` vanishes. -/
theorem ker_diagonalPMap :
    (b.diagonalPMap c).ker = (Submodule.span 𝕜 (b '' {i | c i = 0})).topologicalClosure := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.topologicalClosure_minimal _ ?_ ?_)
  · -- The basis expansion of a vector of the kernel only involves the basis vectors `b i` with
    -- `c i = 0`.
    rw [mem_ker_diagonalPMap_iff] at hx
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (b.hasSum_repr x)
      (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun i _ ↦ ?_)
    by_cases hc : c i = 0
    · exact Submodule.le_topologicalClosure _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hc, rfl⟩))
    · rw [b.repr_apply_apply, hx i hc, zero_smul]
      exact Submodule.zero_mem _
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, mem_ker_diagonalPMap_iff]
    intro j hj
    exact b.orthonormal.inner_eq_zero fun hji ↦ hj (hji ▸ hi)
  · exact (b.isClosed_diagonalPMap c).isClosed_ker

/-- **The range of a diagonal operator** is closed exactly when its nonzero coefficients are bounded
away from zero. -/
theorem isClosed_range_diagonalPMap_iff :
    _root_.IsClosed (LinearMap.range (b.diagonalPMap c).toFun : Set E) ↔
      ∃ δ > 0, ∀ i, c i ≠ 0 → δ ≤ ‖c i‖ := by
  have : CompleteSpace E := b.repr.toIsometryEquiv.completeSpace_iff.2 inferInstance
  rw [isClosed_range_iff_exists_norm_le_mul_norm (b.isClosed_diagonalPMap c)]
  constructor
  · -- The Poincaré inequality for the basis vector `b i`, which is orthogonal to the kernel.
    rintro ⟨C, hC, h⟩
    refine ⟨C⁻¹, inv_pos.2 hC, fun i hi ↦ ?_⟩
    have hb := h ⟨b i, b.self_mem_diagonalPMap_domain c i⟩ fun u hu ↦
      inner_eq_zero_symm.1 ((b.mem_ker_diagonalPMap_iff c).1 hu i hi)
    rw [diagonalPMap_apply_self, norm_smul, b.orthonormal.norm_eq_one, mul_one] at hb
    exact (inv_le_iff_one_le_mul₀' hC).2 hb
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ⁻¹, inv_pos.2 hδ, fun u hu ↦ (le_inv_mul_iff₀ hδ).2 ?_⟩
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow]
    refine hasSum_le (fun i ↦ ?_) ((b.hasSum_norm_inner_sq (u : E)).mul_left (δ ^ 2))
      (b.hasSum_norm_diagonalPMap_apply_sq c u)
    rw [norm_mul, mul_pow]
    by_cases hi : c i = 0
    · have hker : b i ∈ (b.diagonalPMap c).ker := (b.mem_ker_diagonalPMap_iff c).2 fun j hj ↦
        b.orthonormal.inner_eq_zero fun hji ↦ hj (hji ▸ hi)
      simp [hu _ hker]
    · gcongr
      exact h i hi

/-- The kernel of a diagonal operator with finitely many vanishing coefficients is the span of the
basis vectors `b i` with `c i = 0`. -/
theorem ker_diagonalPMap_eq_span (h : {i | c i = 0}.Finite) :
    (b.diagonalPMap c).ker = Submodule.span 𝕜 (b '' {i | c i = 0}) := by
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (b '' {i | c i = 0})) :=
    FiniteDimensional.span_of_finite 𝕜 (h.image _)
  rw [ker_diagonalPMap,
    (Submodule.span 𝕜 _).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq]

/-- A diagonal operator with finitely many vanishing coefficients has a finite-dimensional kernel,
spanned by the basis vectors `b i` with `c i = 0`. -/
theorem finiteDimensional_ker_diagonalPMap_of_finite (h : {i | c i = 0}.Finite) :
    FiniteDimensional 𝕜 (b.diagonalPMap c).ker := by
  rw [ker_diagonalPMap_eq_span b c h]
  exact FiniteDimensional.span_of_finite 𝕜 (h.image _)

/-- A diagonal operator with a finite-dimensional kernel has only finitely many vanishing
coefficients: the basis vectors `b i` with `c i = 0` are linearly independent vectors of the
kernel. -/
theorem finite_setOf_eq_zero_of_finiteDimensional_ker [FiniteDimensional 𝕜 (b.diagonalPMap c).ker] :
    {i | c i = 0}.Finite := by
  have hli : LinearIndependent 𝕜 fun i : {i | c i = 0} ↦
      (⟨b i, (b.mem_ker_diagonalPMap_iff c).2 fun j hj ↦
        b.orthonormal.inner_eq_zero fun hji ↦ hj (hji ▸ i.property)⟩ :
        (b.diagonalPMap c).ker) :=
    LinearIndependent.of_comp (b.diagonalPMap c).ker.subtype
      (b.orthonormal.linearIndependent.comp _ Subtype.val_injective)
  have := hli.finite
  exact Set.toFinite _

/-- **The dimension of the kernel of a diagonal operator** is the number of indices `i` with
`c i = 0`. Both sides are `0` when there are infinitely many such indices. -/
theorem finrank_ker_diagonalPMap :
    Module.finrank 𝕜 (b.diagonalPMap c).ker = Nat.card {i | c i = 0} := by
  rcases finite_or_infinite {i | c i = 0} with hZ | hZ
  · have : Fintype {i | c i = 0} := Fintype.ofFinite _
    rw [ker_diagonalPMap,
      (Submodule.span 𝕜 _).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq,
      Set.image_eq_range, Nat.card_eq_fintype_card]
    exact finrank_span_eq_card (b.orthonormal.linearIndependent.comp _ Subtype.val_injective)
  · -- Infinitely many orthonormal vectors lie in the kernel, so it is infinite-dimensional.
    rw [Nat.card_eq_zero_of_infinite]
    refine Module.finrank_of_not_finite fun hfin ↦ ?_
    have := (b.finite_setOf_eq_zero_of_finiteDimensional_ker c).to_subtype
    exact not_finite {i | c i = 0}

variable {b c} in
/-- **Bounded operators preserving the kernel of a diagonal operator.** If a bounded operator `K`
only connects basis vectors `b j` with `c j = 0` to basis vectors `b i` with `c i = 0`, then it maps
the kernel of `b.diagonalPMap c` into itself. -/
theorem apply_mem_ker_diagonalPMap (K : E →L[𝕜] E)
    (hK : ∀ i j, ⟪b i, K (b j)⟫_𝕜 ≠ 0 → c j = 0 → c i = 0) {x : E}
    (hx : x ∈ (b.diagonalPMap c).ker) : K x ∈ (b.diagonalPMap c).ker := by
  rw [mem_ker_diagonalPMap_iff] at hx ⊢
  intro i hi
  refine (b.hasSum_inner_mul_inner_apply K (b i) x).unique ?_
  convert hasSum_zero with j
  by_cases hj : c j = 0
  · rw [show ⟪b i, K (b j)⟫_𝕜 = 0 from by_contra fun h ↦ hi (hK i j h hj), mul_zero]
  · rw [hx j hj, zero_mul]

variable {b c} in
/-- A bounded operator `K` that only connects a basis vector `b j` to basis vectors `b i` with
`c i = -c j`, so anticommuting with `b.diagonalPMap c`, maps its kernel into itself. -/
theorem apply_mem_ker_diagonalPMap_of_eq_neg (K : E →L[𝕜] E)
    (hK : ∀ i j, ⟪b i, K (b j)⟫_𝕜 ≠ 0 → c i = -c j) {x : E}
    (hx : x ∈ (b.diagonalPMap c).ker) : K x ∈ (b.diagonalPMap c).ker :=
  apply_mem_ker_diagonalPMap K (fun i j h hj ↦ by rw [hK i j h, hj, neg_zero]) hx

variable {b c} in
/-- **The trace on the kernel of a diagonal operator.** If `s` is the finite set of indices `i` with
`c i = 0`, the trace of an operator `K` preserving the kernel of `b.diagonalPMap c`, restricted to
it, is `∑ i ∈ s, ⟪b i, K (b i)⟫`: the `b i` with `i ∈ s` form an orthonormal basis of the kernel. -/
theorem trace_restrict_ker_diagonalPMap {s : Finset ι} (hs : ∀ i, i ∈ s ↔ c i = 0)
    (K : E →ₗ[𝕜] E) (hK : ∀ x ∈ (b.diagonalPMap c).ker, K x ∈ (b.diagonalPMap c).ker) :
    LinearMap.trace 𝕜 (b.diagonalPMap c).ker (K.restrict hK) = ∑ i ∈ s, ⟪b i, K (b i)⟫_𝕜 := by
  classical
  have hset : {i | c i = 0} = s := Set.ext fun i ↦ (hs i).symm
  -- The `b i` with `i ∈ s` form an orthonormal basis of the kernel.
  have hspan : Submodule.span 𝕜 (s.image b : Set E) = (b.diagonalPMap c).ker := by
    rw [Finset.coe_image, ← hset, ker_diagonalPMap_eq_span b c (hset ▸ s.finite_toSet)]
  rw [LinearMap.trace_eq_sum_inner _
    ((OrthonormalBasis.span b.orthonormal s).map (LinearIsometryEquiv.ofEq _ _ hspan))]
  simp only [OrthonormalBasis.map_apply, Submodule.coe_inner, LinearMap.coe_restrict_apply,
    LinearIsometryEquiv.coe_ofEq_apply, OrthonormalBasis.span_apply]
  exact Finset.sum_coe_sort s fun i ↦ ⟪b i, K (b i)⟫_𝕜

variable [CompleteSpace E]

/-- **The adjoint of a diagonal operator** is the diagonal operator of the conjugate coefficients.
-/
@[simp]
theorem adjoint_diagonalPMap : (b.diagonalPMap c)† = b.diagonalPMap (star c) := by
  have hdense := b.dense_diagonalPMap_domain c
  refine eq_of_eq_graph (Submodule.ext fun ⟨y, z⟩ ↦ ?_)
  rw [mem_graph_diagonalPMap_iff, mem_graph_iff]
  constructor
  · -- Pair the adjoint with the basis vectors, which are eigenvectors of `b.diagonalPMap c`.
    rintro ⟨y', hy, hz⟩ i
    have h := adjoint_isFormalAdjoint hdense y' ⟨b i, b.self_mem_diagonalPMap_domain c i⟩
    rw [diagonalPMap_apply_self, inner_smul_right, hz, hy] at h
    simpa [RCLike.star_def] using congrArg (starRingEnd 𝕜) h
  · -- Conversely, Parseval's identity shows that `z` represents `x ↦ ⟪y, b.diagonalPMap c x⟫`.
    intro h
    have key (x : (b.diagonalPMap c).domain) : ⟪z, (x : E)⟫_𝕜 = ⟪y, b.diagonalPMap c x⟫_𝕜 := by
      rw [← b.tsum_inner_mul_inner z, ← b.tsum_inner_mul_inner y]
      refine tsum_congr fun i ↦ ?_
      have hz : ⟪z, b i⟫_𝕜 = c i * ⟪y, b i⟫_𝕜 := by
        simpa [RCLike.star_def] using congrArg (starRingEnd 𝕜) (h i)
      rw [inner_diagonalPMap_apply, hz]
      ring
    have hy : y ∈ (b.diagonalPMap c)†.domain := mem_adjoint_domain_of_exists y ⟨z, key⟩
    exact ⟨⟨y, hy⟩, rfl, adjoint_apply_eq hdense _ key⟩

/-- A diagonal operator with a self-adjoint coefficient family, that is, with real coefficients, is
self-adjoint. -/
theorem isSelfAdjoint_diagonalPMap {c : ι → 𝕜} (hc : IsSelfAdjoint c) :
    IsSelfAdjoint (b.diagonalPMap c) := by
  rw [isSelfAdjoint_def, adjoint_diagonalPMap, hc.star_eq]

end HilbertBasis

namespace LinearPMap

variable {ι ι' 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : E →ₗ.[𝕜] E} {b : HilbertBasis ι 𝕜 E}

/-- A symmetric operator with a Hilbert basis `b` of eigenvectors, with eigenvalues `λ i`, is
contained in the diagonal operator `b.diagonalPMap λ`. -/
theorem IsFormalAdjoint.le_diagonalPMap (hA : A.IsFormalAdjoint A) {lam : ι → 𝕜}
    (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = lam i • b i) :
    A ≤ b.diagonalPMap lam :=
  (b.le_diagonalPMap_iff lam).2 fun x i ↦ hA.inner_apply_eq_mul_inner (hb i).choose_spec x

/-- **Eigenbasis expansion.** If `b` is a Hilbert basis of eigenvectors of a symmetric operator `A`,
with eigenvalues `λ i`, then `A x = ∑ᵢ (λ i * ⟪b i, x⟫) • b i`. -/
theorem IsFormalAdjoint.hasSum_apply (hA : A.IsFormalAdjoint A) {lam : ι → 𝕜}
    (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = lam i • b i) (x : A.domain) :
    HasSum (fun i ↦ (lam i * ⟪b i, (x : E)⟫_𝕜) • b i) (A x) := by
  simpa only [b.repr_apply_apply, (b.le_diagonalPMap_iff lam).1 (hA.le_diagonalPMap hb) x] using
    b.hasSum_repr (A x)

/-- **The graph norm in an eigenbasis.** If `b` is a Hilbert basis of eigenvectors of a symmetric
operator `A`, with real eigenvalues `λ i`, then `‖x‖² + ‖A x‖² = ∑ᵢ (1 + λ i ²) ‖⟪b i, x⟫‖²`. -/
theorem IsFormalAdjoint.hasSum_norm_sq_add_norm_apply_sq (hA : A.IsFormalAdjoint A)
    {lam : ι → ℝ} (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (x : A.domain) :
    HasSum (fun i ↦ (1 + lam i ^ 2) * ‖⟪b i, (x : E)⟫_𝕜‖ ^ 2) (‖(x : E)‖ ^ 2 + ‖A x‖ ^ 2) := by
  have h := (b.hasSum_norm_inner_sq (x : E)).add (b.hasSum_norm_inner_sq (A x))
  refine h.congr_fun fun i ↦ ?_
  rw [(b.le_diagonalPMap_iff _).1 (hA.le_diagonalPMap hb) x, norm_mul, RCLike.norm_ofReal,
    mul_pow, sq_abs]
  ring

/-- A closed operator with a Hilbert basis `b` of eigenvectors, with eigenvalues `c i`, contains the
diagonal operator `b.diagonalPMap c`: the finite partial sums of the basis expansion of `x` lie in
the domain of `A`, and their images converge to `b.diagonalPMap c x`. -/
theorem IsClosed.diagonalPMap_le (hcl : A.IsClosed) {c : ι → 𝕜}
    (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = c i • b i) : b.diagonalPMap c ≤ A := by
  refine le_of_le_graph ?_
  intro p hp
  obtain ⟨x', rfl⟩ := (mem_graph_iff' _).1 hp
  refine IsClosed.mem_of_tendsto hcl (b.hasSum_diagonalPMap_graph c x')
    (Filter.Eventually.of_forall fun s ↦ ?_)
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨hi, hAi⟩ := hb i
  rw [← hAi]
  exact A.mem_graph ⟨b i, hi⟩

/-- **A closed symmetric operator is diagonal in an eigenbasis.** If `b` is a Hilbert basis of
eigenvectors of a closed symmetric operator `A`, with eigenvalues `λ i`, then `A` is the diagonal
operator `b.diagonalPMap λ`. -/
theorem IsFormalAdjoint.eq_diagonalPMap (hA : A.IsFormalAdjoint A) (hcl : A.IsClosed)
    {lam : ι → 𝕜} (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = lam i • b i) :
    A = b.diagonalPMap lam :=
  le_antisymm (hA.le_diagonalPMap hb) (hcl.diagonalPMap_le hb)

/-- **The graph-domain criterion.** If `b` is a Hilbert basis of eigenvectors of a closed symmetric
operator `A`, with real eigenvalues `λ i`, then `x` lies in the domain of `A` if and only if
`∑ᵢ (1 + λ i ²) ‖⟪b i, x⟫‖²` is finite. The sum is then `‖x‖² + ‖A x‖²`
(`LinearPMap.IsFormalAdjoint.hasSum_norm_sq_add_norm_apply_sq`). -/
theorem IsFormalAdjoint.mem_domain_iff_summable (hA : A.IsFormalAdjoint A) (hcl : A.IsClosed)
    {lam : ι → ℝ} (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i) {x : E} :
    x ∈ A.domain ↔ Summable fun i ↦ (1 + lam i ^ 2) * ‖⟪b i, x⟫_𝕜‖ ^ 2 := by
  refine ⟨fun hx ↦ (hA.hasSum_norm_sq_add_norm_apply_sq hb ⟨x, hx⟩).summable, fun h ↦ ?_⟩
  rw [hA.eq_diagonalPMap hcl hb, HilbertBasis.mem_diagonalPMap_domain_iff]
  refine h.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ ?_
  rw [norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
  gcongr
  linarith

/-- In the presence of two Hilbert bases of eigenvectors of a symmetric operator, the diagonal
operator `b.diagonalPMap (f ∘ λ)` is contained in `b'.diagonalPMap (f ∘ λ')`. -/
private theorem IsFormalAdjoint.diagonalPMap_le_diagonalPMap (hA : A.IsFormalAdjoint A)
    {lam : ι → ℝ} (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    {b' : HilbertBasis ι' 𝕜 E} {lam' : ι' → ℝ}
    (hb' : ∀ j, ∃ hj : b' j ∈ A.domain, A ⟨b' j, hj⟩ = (lam' j : 𝕜) • b' j) (f : ℝ → 𝕜) :
    b.diagonalPMap (fun i ↦ f (lam i)) ≤ b'.diagonalPMap fun j ↦ f (lam' j) := by
  refine (b'.le_diagonalPMap_iff _).2 fun x j ↦ ?_
  -- Expand `x` and its image in the basis `b`, and pair the expansions with `b' j`.
  have h₁ := (b.hasSum_diagonalPMap_apply _ x).mapL (innerSL 𝕜 (b' j))
  have h₂ := (b.hasSum_repr (x : E)).mapL (innerSL 𝕜 (b' j))
  simp only [innerSL_apply_apply, inner_smul_right, b.repr_apply_apply] at h₁ h₂
  refine h₁.unique ((h₂.mul_left (f (lam' j))).congr_fun fun i ↦ ?_)
  -- Only the basis vectors `b i` with eigenvalue `λ' j` are not orthogonal to `b' j`.
  by_cases hij : lam' j = lam i
  · rw [hij]
    ring
  · obtain ⟨hj, hAj⟩ := hb' j
    obtain ⟨hi, hAi⟩ := hb i
    rw [hA.inner_eq_zero_of_apply_eq_smul (x := ⟨b' j, hj⟩) (y := ⟨b i, hi⟩) hAj hAi
      (RCLike.ofReal_injective.ne hij)]
    ring

/-- **Independence of the eigenbasis.** If `b` and `b'` are Hilbert bases of eigenvectors of a
symmetric operator `A`, with real eigenvalues `λ` and `λ'`, then for every function `f : ℝ → 𝕜` the
diagonal operators `b.diagonalPMap (f ∘ λ)` and `b'.diagonalPMap (f ∘ λ')` coincide. So the
eigenbasis functional calculus `f(A)` is well defined. -/
theorem IsFormalAdjoint.diagonalPMap_eq_diagonalPMap (hA : A.IsFormalAdjoint A)
    {lam : ι → ℝ} (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    {b' : HilbertBasis ι' 𝕜 E} {lam' : ι' → ℝ}
    (hb' : ∀ j, ∃ hj : b' j ∈ A.domain, A ⟨b' j, hj⟩ = (lam' j : 𝕜) • b' j) (f : ℝ → 𝕜) :
    b.diagonalPMap (fun i ↦ f (lam i)) = b'.diagonalPMap fun j ↦ f (lam' j) :=
  le_antisymm (hA.diagonalPMap_le_diagonalPMap hb hb' f) (hA.diagonalPMap_le_diagonalPMap hb' hb f)

variable [CompleteSpace E]

/-- **A self-adjoint operator is diagonal in an eigenbasis.** If `b` is a Hilbert basis of
eigenvectors of a self-adjoint operator `A`, with eigenvalues `λ i`, then `A` is the diagonal
operator `b.diagonalPMap λ`. -/
theorem _root_.IsSelfAdjoint.eq_diagonalPMap (hA : IsSelfAdjoint A) {lam : ι → 𝕜}
    (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = lam i • b i) :
    A = b.diagonalPMap lam :=
  hA.isFormalAdjoint.eq_diagonalPMap hA.isClosed hb

/-- **The graph-domain criterion** for a self-adjoint operator `A` with a Hilbert basis `b` of
eigenvectors, with real eigenvalues `λ i`: `x` lies in the domain of `A` if and only if
`∑ᵢ (1 + λ i ²) ‖⟪b i, x⟫‖²` is finite (`LinearPMap.IsFormalAdjoint.mem_domain_iff_summable`). -/
theorem _root_.IsSelfAdjoint.mem_domain_iff_summable (hA : IsSelfAdjoint A) {lam : ι → ℝ}
    (hb : ∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i) {x : E} :
    x ∈ A.domain ↔ Summable fun i ↦ (1 + lam i ^ 2) * ‖⟪b i, x⟫_𝕜‖ ^ 2 :=
  hA.isFormalAdjoint.mem_domain_iff_summable hA.isClosed hb

end LinearPMap
