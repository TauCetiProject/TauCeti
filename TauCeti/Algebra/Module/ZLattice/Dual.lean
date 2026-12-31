/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Algebra.Module.ZLattice.Basic
public import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.LinearAlgebra.Basis.RestrictScalars
import TauCeti.Topology.Algebra.Module.DiscreteSubgroup
import TauCeti.Topology.Algebra.Module.Submodule

/-!
# The dual lattice in a real inner product space

For a `ℤ`-submodule `L` of a real inner product space `E`, the *dual lattice*

`L^∨ = {x ∈ E | ⟪x, y⟫ ∈ ℤ for all y ∈ L}`

is Mathlib's `BilinForm.dualSubmodule` of the inner product `innerₗ E`, with `ℤ` as
the ring of coefficients. This file names that submodule `ZLattice.dual` and develops the part of
its theory that holds in a finite-dimensional space: the dual of a full lattice is again a full
lattice (`ZLattice.dual` carries `DiscreteTopology` and `IsZLattice` instances), and taking the
dual twice gives back every discrete lattice, full or not (`ZLattice.dual_dual`).

Both facts come from the dual-basis description of Mathlib: the dual of the `ℤ`-span of an
`ℝ`-basis `b` is the `ℤ`-span of the basis dual to `b` for the inner product
(`ZLattice.dual_span_basis`), and a full lattice is the `ℤ`-span of an `ℝ`-basis. In particular the
`ℤ`-span of an orthonormal basis is its own dual (`ZLattice.dual_span_orthonormalBasis`), the
self-duality of `ℤⁿ ⊆ ℝⁿ`. A discrete lattice that does not span is full in its real span `K`, and
every vector orthogonal to `K` lies in `L^∨` (`ZLattice.mem_dual_of_mem_orthogonal_span`) together
with all its real multiples, so no vector outside `K` lies in the dual of `L^∨`.

For an arbitrary `ℤ`-submodule `L`, discrete or not, `L^∨` is closed (`ZLattice.isClosed_dual`)
and only sees the closure of `L` (`ZLattice.dual_topologicalClosure`), since each condition
`⟪x, y⟫ ∈ ℤ` is closed in `x` and in `y`. The dual of a real subspace is its orthogonal complement
(`ZLattice.dual_restrictScalars`), so a dense `L` has dual `0` (`ZLattice.dual_eq_bot_of_dense`).

The dual is antitone, and it commutes with pulling a lattice back along a linear isometry
equivalence (`ZLattice.dual_comap`), so every notion defined from it is an isometry invariant.
Along a general continuous linear equivalence `e` of complete spaces the dual is pulled back along
the adjoint of `e⁻¹` instead (`ZLattice.dual_comap_continuousLinearEquiv`): the dual of `A L` is
`(A⁻¹)ᵀ L^∨`, the transport of dual lattices under a linear change of variables.

Duals taken inside a subspace `K` are slices of the ambient dual. The dual of the orthogonal
projection `π(L)` of any lattice to `K`, taken inside `K`, is `L^∨ ∩ K`
(`ZLattice.dual_map_orthogonalProjectionOnto`), and so is the dual of `L` inside `K` when `L ⊆ K`
(`ZLattice.dual_comap_subtype_of_le`). In particular a discrete lattice `L` is full in its real span
`W`, and `L^∨ ∩ W` is its dual there, again a full lattice in `W`, although `L^∨` itself contains
`Wᗮ` and need not be discrete.

This is the dual lattice entering Poisson summation over a lattice, and the integrality,
evenness and unimodularity of a lattice in `TauCeti/Algebra/Module/ZLattice/Integral.lean` are
defined from it.

## Main definitions

* `ZLattice.dual L`: the dual of `L : Submodule ℤ E` with respect to the inner product.
* `ZLattice.dualPairing L`: the integer pairing of the dual with the subgroup.
* `OrthonormalBasis.latticeEquiv` converts between integer coordinates and lattice vectors
  using `Module.Basis.restrictScalars`.
* `ZLattice.basisSpanOrthonormalBasis b`: an orthonormal basis `b` as a `ℤ`-basis of its
  `ℤ`-span.
* `ZLattice.dualComapEquiv L e`: the `ℤ`-linear equivalence `(e⁻¹ L)^∨ ≃ₗ[ℤ] L^∨` induced by a
  linear isometry equivalence `e`.

## Notation

* `L^∨`: the dual lattice `ZLattice.dual L`, scoped in `ZLattice`.

## Main statements

* `ZLattice.mem_dual`: `x ∈ dual L` if and only if `⟪x, y⟫` is an integer for every `y ∈ L`.
* `ZLattice.dual_span_basis`: the dual of the `ℤ`-span of an `ℝ`-basis is the `ℤ`-span of its
  dual basis.
* `ZLattice.dual_span_orthonormalBasis`: the `ℤ`-span of an orthonormal basis is self-dual.
* `ZLattice.dual_span_singleton`: the dual of `c ℤ ⊆ ℝ` (`c ≠ 0`) is `c⁻¹ ℤ`.
* `ZLattice.dual_span_one_half`, `ZLattice.span_two_lt_span_one_half`,
  `ZLattice.dual_span_one_half_lt`: the dual of `½ ℤ ⊆ ℝ` is `2 ℤ`, strictly contained in `½ ℤ`.
* `ZLattice.dual_span_singleton_le_self_iff`, `ZLattice.dual_span_singleton_lt_self_iff`:
  criteria on `c : ℝ` for `(c ℤ)^∨ ≤ c ℤ` and `(c ℤ)^∨ < c ℤ`.
* `ZLattice.inf_dual_span_singleton_eq_bot_of_irrational_sq`: when `c²` is irrational, `c ℤ ⊆ ℝ`
  meets its dual `c⁻¹ ℤ` only at `0`.
* `ZLattice.mem_dual_of_mem_orthogonal_span`: a vector orthogonal to `L` lies in `L^∨`.
* `ZLattice.dual_restrictScalars`, `ZLattice.dual_top`: the dual of a real subspace is its
  orthogonal complement; in particular the dual of the whole space is zero.
* `ZLattice.isClosed_dual`, `ZLattice.dual_topologicalClosure`: the dual of any `ℤ`-submodule is
  closed, and it does not change when the submodule is replaced by its closure.
* `ZLattice.dual_eq_bot_of_dense`: the dual of a dense `ℤ`-submodule is zero.
* `ZLattice.dual_dual`: the dual of the dual of a discrete lattice in a finite-dimensional space is
  the lattice itself.
* `ZLattice.exists_mem_dual_inner_ne_zero`: the dual of a discrete lattice in a finite-dimensional
  space separates points: every nonzero vector pairs nontrivially with some vector of `L^∨`.
* `ZLattice.span_eq_top_of_finite_quotient_smul_submoduleOf_dual`: a lattice in a
  finite-dimensional space with finite quotient `L^∨ ⧸ (cL ∩ L^∨)`, for some real `c`, spans the
  space.
* `ZLattice.dual_comap`: the dual commutes with pulling back along a linear isometry equivalence.
* `ZLattice.dual_comap_continuousLinearEquiv`: the dual of the pullback along a continuous linear
  equivalence `e` is the pullback of the dual along the adjoint of `e⁻¹`.
* `ZLattice.dual_map_orthogonalProjectionOnto`: the dual of the orthogonal projection of `L` to a
  subspace `K`, taken inside `K`, is `L^∨ ∩ K`.
* `ZLattice.dual_comap_subtype_of_le`: for `L ⊆ K`, the dual of `L` taken inside `K` is
  `L^∨ ∩ K`.
* `ZLattice.instDiscreteTopologyComapDualSpanSubtype`,
  `ZLattice.instIsZLatticeComapDualSpanSubtype`: for a discrete lattice `L` in a
  finite-dimensional space, `L^∨ ∩ span ℝ L` is a full lattice in `span ℝ L`.

## References

* T. Horesh and Y. Karasik, *Equidistribution of primitive lattices in `ℝⁿ`*, Quart. J. Math. 74
  (2023), 1253–1294, DOI 10.1093/qmath/haad008, Proposition B.5, p.1291, with its pairing proof.
  This is the source of `ZLattice.dual_map_orthogonalProjectionOnto`.
-/

public section

open Module Submodule
open LinearMap (BilinForm)
open scoped RealInnerProductSpace

universe u

namespace ZLattice

variable {E : Type u} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The dual lattice of `L : Submodule ℤ E`: the vectors whose inner product with every vector of
`L` is an integer. It is Mathlib's `BilinForm.dualSubmodule` of the inner product. -/
noncomputable def dual (L : Submodule ℤ E) : Submodule ℤ E :=
  BilinForm.dualSubmodule (innerₗ E) L

@[inherit_doc] scoped notation:max L "^∨" => ZLattice.dual L

theorem dual_def (L : Submodule ℤ E) : dual L = BilinForm.dualSubmodule (innerₗ E) L :=
  (rfl)

/-- A vector lies in the dual lattice exactly when its inner product with every vector of `L` is
an integer. -/
@[simp]
theorem mem_dual {L : Submodule ℤ E} {x : E} : x ∈ dual L ↔ ∀ y ∈ L, ∃ m : ℤ, ⟪x, y⟫ = m := by
  simp only [dual_def, BilinForm.mem_dualSubmodule, Submodule.mem_one, innerₗ_apply_apply,
    algebraMap_int_eq, eq_intCast, eq_comm]

/-- The integer pairing of a dual vector with a subgroup element. -/
noncomputable def dualPairing (L : Submodule ℤ E) : dual L →ₗ[ℤ] L →ₗ[ℤ] ℤ :=
  (BilinForm.dualSubmoduleToDual (innerₗ E) L).comp (inclusion (dual_def L).le)

/-- The dual pairing is Mathlib's dual map restricted along the identification of the dual. -/
theorem dualPairing_def (L : Submodule ℤ E) :
    dualPairing L =
      (BilinForm.dualSubmoduleToDual (innerₗ E) L).comp (inclusion (dual_def L).le) :=
  (rfl)

/-- The integer pairing recovers the ambient inner product. -/
@[simp]
theorem dualPairing_cast {L : Submodule ℤ E} (w : dual L) (x : L) :
    (dualPairing L w x : ℝ) = ⟪(w : E), (x : E)⟫ := by
  rw [dualPairing_def, LinearMap.comp_apply, BilinForm.dualSubmoduleToDual_apply_apply]
  simpa only [eq_intCast, innerₗ_apply_apply, Submodule.coe_inclusion] using
    BilinForm.dualSubmodulePairing_spec (innerₗ E) (inclusion (dual_def L).le w) x

/-- Taking duals reverses inclusions. -/
theorem dual_anti {L M : Submodule ℤ E} (h : L ≤ M) : dual M ≤ dual L :=
  fun _ hx y hy ↦ hx y (h hy)

/-- `L` lies in the dual of `M` if and only if `M` lies in the dual of `L`: both say that `L` and
`M` pair integrally. -/
theorem le_dual_comm {L M : Submodule ℤ E} : L ≤ dual M ↔ M ≤ dual L := by
  have h : BilinForm.flip (innerₗ E) = innerₗ E := flip_innerₗ E
  rw [dual_def, dual_def, ← BilinForm.le_flip_dualSubmodule, h]

/-- Every lattice is contained in the dual of its dual. Equality holds for a discrete lattice in a
finite-dimensional space, `dual_dual`. -/
theorem le_dual_dual (L : Submodule ℤ E) : L ≤ dual (dual L) :=
  le_dual_comm.mpr le_rfl

/-- The dual of the zero lattice is the whole space. -/
@[simp]
theorem dual_bot : dual (⊥ : Submodule ℤ E) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_dual.mpr fun y hy ↦ ⟨0, by simp [(mem_bot ℤ).mp hy]⟩

/-- A vector orthogonal to a lattice lies in its dual lattice, its inner products with the lattice
being `0`. -/
theorem mem_dual_of_mem_orthogonal_span {L : Submodule ℤ E} {x : E}
    (hx : x ∈ (span ℝ (L : Set E))ᗮ) : x ∈ dual L :=
  mem_dual.mpr fun _ hy ↦ ⟨0, by
    rw [Submodule.inner_left_of_mem_orthogonal (subset_span hy) hx, Int.cast_zero]⟩

/-- If the real span admits orthogonal projection and the norms of nonzero dual vectors have a
positive lower bound, then the lattice spans: otherwise the orthogonal complement gives
arbitrarily short nonzero dual vectors. -/
theorem span_eq_top_of_forall_mem_dual_le_norm {L : Submodule ℤ E}
    [(span ℝ (L : Set E)).HasOrthogonalProjection] {r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ dual L, x ≠ 0 → r ≤ ‖x‖) : span ℝ (L : Set E) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff]
  by_contra hne
  have : Nontrivial (span ℝ (L : Set E))ᗮ := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨x, hx⟩ := exists_norm_eq (span ℝ (L : Set E))ᗮ (half_pos hr).le
  have hx₀ : (x : E) ≠ 0 := norm_pos_iff.mp (hx.symm ▸ half_pos hr)
  have hle := h x (mem_dual_of_mem_orthogonal_span x.property) hx₀
  rw [Submodule.norm_coe, hx] at hle
  exact (half_lt_self hr).not_ge hle

/-- The dual of a real subspace `K`, viewed as a `ℤ`-submodule, is its orthogonal complement. -/
@[simp]
theorem dual_restrictScalars (K : Submodule ℝ E) :
    dual (K.restrictScalars ℤ) = Kᗮ.restrictScalars ℤ := by
  ext x
  rw [restrictScalars_mem]
  refine ⟨fun hx ↦ (mem_orthogonal' K x).mpr fun y hy ↦ ?_, fun hx ↦
    mem_dual_of_mem_orthogonal_span (by rwa [coe_restrictScalars, span_eq])⟩
  by_contra h
  -- The multiple of `y` pairing with `x` to `1 / 2` would give an integer equal to `1 / 2`.
  obtain ⟨m, hm⟩ := mem_dual.mp hx ((2 * ⟪x, y⟫)⁻¹ • y) (K.smul_mem _ hy)
  have h2 : ((2 * m : ℤ) : ℝ) = 1 := by
    rw [Int.cast_mul, Int.cast_two, ← hm, inner_smul_right]
    field_simp
  exact absurd (Int.cast_eq_one.mp h2) (by omega)

/-- The dual of the whole space is zero. -/
@[simp]
theorem dual_top : dual (⊤ : Submodule ℤ E) = ⊥ := by
  simpa using dual_restrictScalars (⊤ : Submodule ℝ E)

/-- The dual lattice is closed, being cut out by the conditions `⟪x, y⟫ ∈ ℤ`, one for each `y`
in the lattice. This holds for every `ℤ`-submodule, discrete or not. -/
theorem isClosed_dual (L : Submodule ℤ E) : IsClosed (dual L : Set E) := by
  have h : (dual L : Set E) = ⋂ y ∈ L, (⟪·, y⟫) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext x
    simp [mem_dual, eq_comm]
  rw [h]
  exact isClosed_biInter fun y _ ↦
    Real.isClosed_range_intCast.preimage (continuous_id.inner continuous_const)

/-- A `ℤ`-submodule and its closure have the same dual lattice. -/
@[simp]
theorem dual_topologicalClosure (L : Submodule ℤ E) : dual L.topologicalClosure = dual L :=
  (dual_anti L.le_topologicalClosure).antisymm <| le_dual_comm.mp <|
    L.topologicalClosure_minimal (le_dual_dual L) (isClosed_dual _)

/-- The dual of a dense `ℤ`-submodule is zero. In a finite-dimensional space the converse holds
too, `ZLattice.dense_iff_dual_eq_bot`. -/
theorem dual_eq_bot_of_dense {L : Submodule ℤ E} (hL : Dense (L : Set E)) : dual L = ⊥ := by
  rw [← dual_topologicalClosure, Submodule.dense_iff_topologicalClosure_eq_top.mp hL, dual_top]

/-- The dual of the `ℤ`-span of an `ℝ`-basis is the `ℤ`-span of the dual basis for the inner
product. -/
theorem dual_span_basis {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    dual (span ℤ (Set.range b)) =
      span ℤ (Set.range (BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner b)) :=
  BilinForm.dualSubmodule_span_of_basis (innerₗ E) TauCeti.nondegenerate_inner b

/-- The `ℤ`-span of an orthonormal basis is discrete, as the `ℤ`-span of the underlying basis
`b.toBasis` is. -/
instance instDiscreteTopologySpanOrthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) : DiscreteTopology (span ℤ (Set.range b)) := by
  rw [← b.coe_toBasis]
  infer_instance

/-- The `ℤ`-span of an orthonormal basis is a full lattice, a copy of `ℤⁿ ⊆ ℝⁿ`. -/
instance instIsZLatticeSpanOrthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) : IsZLattice ℝ (span ℤ (Set.range b)) where
  span_top := by
    rw [← b.coe_toBasis]
    exact IsZLattice.span_top

/-- An orthonormal basis `b` is a `ℤ`-basis of its `ℤ`-span `ℤ b`. -/
noncomputable def basisSpanOrthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) : Basis ι ℤ (span ℤ (Set.range b)) :=
  (b.toBasis.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ (by rw [b.coe_toBasis]))

/-- The `i`-th vector of the `ℤ`-basis `basisSpanOrthonormalBasis b` of `ℤ b` is `b i`. -/
@[simp]
theorem coe_basisSpanOrthonormalBasis_apply {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (i : ι) : (basisSpanOrthonormalBasis b i : E) = b i := by
  simp only [basisSpanOrthonormalBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Basis.restrictScalars_apply]
  exact congrFun b.coe_toBasis i

section

variable {ι : Type*} [Fintype ι]

/-- The linear equivalence from integer coordinates to the lattice spanned by `o`. -/
noncomputable def _root_.OrthonormalBasis.latticeEquiv (o : OrthonormalBasis ι ℝ E) :
    (ι → ℤ) ≃ₗ[ℤ] Submodule.span ℤ (Set.range o.toBasis) :=
  (o.toBasis.restrictScalars ℤ).equivFun.symm

/-- The lattice equivalence is the inverse coordinate map of the restricted basis. -/
theorem _root_.OrthonormalBasis.latticeEquiv_def (o : OrthonormalBasis ι ℝ E) :
    o.latticeEquiv = (o.toBasis.restrictScalars ℤ).equivFun.symm := (rfl)

/-- The lattice vector with coordinates `n` in the basis `o` is `∑ i, n i • o i`. -/
theorem _root_.OrthonormalBasis.coe_latticeEquiv (o : OrthonormalBasis ι ℝ E) (n : ι → ℤ) :
    (o.latticeEquiv n : E) = ∑ i, (n i : ℝ) • o i := by
  rw [o.latticeEquiv_def, Basis.coe_restrictScalars_equivFun_symm, Basis.equivFun_symm_apply,
    o.coe_toBasis]
  simp only [eq_intCast]

/-- The real coordinates of an integer lattice vector are its integer coordinates cast to `ℝ`. -/
@[simp↓]
theorem _root_.OrthonormalBasis.repr_latticeEquiv (o : OrthonormalBasis ι ℝ E)
    (n : ι → ℤ) (i : ι) : o.repr (o.latticeEquiv n : E) i = (n i : ℝ) := by
  rw [← o.coe_toBasis_repr_apply, o.latticeEquiv_def, Basis.repr_restrictScalars_equivFun_symm,
    eq_intCast]

/-- The integer coordinates of a lattice vector agree with its real coordinates. -/
@[simp↓]
theorem _root_.OrthonormalBasis.intCast_latticeEquiv_symm (o : OrthonormalBasis ι ℝ E)
    (v : Submodule.span ℤ (Set.range o.toBasis)) (i : ι) :
    (o.latticeEquiv.symm v i : ℝ) = o.repr (v : E) i := by
  rw [← o.repr_latticeEquiv, LinearEquiv.apply_symm_apply]

end

/-- The `ℤ`-span of an orthonormal basis is its own dual. -/
@[simp]
theorem dual_span_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    dual (span ℤ (Set.range b)) = span ℤ (Set.range b) := by
  classical
  have hb :
      BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner b.toBasis = ⇑b := by
    rw [BilinForm.dualBasis_eq_iff]
    intro i j
    rw [innerₗ_apply_apply, OrthonormalBasis.coe_toBasis, b.inner_eq_ite]
    simp only [eq_comm]
  rw [← b.coe_toBasis, dual_span_basis, hb, b.coe_toBasis]

/-- The dual of the rank-one lattice `c ℤ ⊆ ℝ` (`c ≠ 0`) is `c⁻¹ ℤ`. -/
theorem dual_span_singleton {c : ℝ} (hc : c ≠ 0) :
    dual (span ℤ {c} : Submodule ℤ ℝ) = span ℤ {c⁻¹} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ mem_dual.mpr fun y hy ↦ ?_⟩
  · obtain ⟨m, hm⟩ := mem_dual.mp hx c (Submodule.mem_span_singleton_self c)
    rw [RCLike.inner_apply, conj_trivial] at hm
    refine Submodule.mem_span_singleton.mpr ⟨m, ?_⟩
    rw [zsmul_eq_mul, ← hm, mul_comm c x, mul_inv_cancel_right₀ hc]
  · obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨m * n, ?_⟩
    rw [RCLike.inner_apply, conj_trivial, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul]
    calc (n : ℝ) * c * ((m : ℝ) * c⁻¹)
        = (m : ℝ) * (n : ℝ) * (c * c⁻¹) := by ring
      _ = (m : ℝ) * (n : ℝ) := by rw [mul_inv_cancel₀ hc, mul_one]

/-- The dual of `c ℤ ⊆ ℝ` is contained in `c ℤ` if and only if `(m : ℝ) * c ^ 2 = 1` for some
`m : ℤ` (equivalently, `c ≠ 0` and `c⁻² ∈ ℤ`). -/
theorem dual_span_singleton_le_self_iff {c : ℝ} :
    dual (span ℤ {c} : Submodule ℤ ℝ) ≤ span ℤ {c} ↔
      ∃ m : ℤ, (m : ℝ) * c ^ 2 = 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ by norm_num at hm⟩
    have h1 : (1 : ℝ) ∈ span ℤ {(0 : ℝ)} := h (by simp)
    rw [span_singleton_eq_bot.mpr rfl, mem_bot] at h1
    exact (one_ne_zero h1).elim
  · rw [dual_span_singleton hc, span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    refine exists_congr fun m ↦ ?_
    rw [zsmul_eq_mul]
    exact ⟨fun h ↦ by linear_combination c * h + mul_inv_cancel₀ hc,
      fun h ↦ mul_right_cancel₀ hc (by linear_combination h - inv_mul_cancel₀ hc)⟩

/-- The dual of `c ℤ ⊆ ℝ` is strictly contained in `c ℤ` if and only if `(m : ℝ) * c ^ 2 = 1` for
some `m : ℤ` and `|c| ≠ 1`. -/
theorem dual_span_singleton_lt_self_iff {c : ℝ} :
    dual (span ℤ {c} : Submodule ℤ ℝ) < span ℤ {c} ↔
      (∃ m : ℤ, (m : ℝ) * c ^ 2 = 1) ∧ |c| ≠ 1 := by
  rw [lt_iff_le_not_ge, dual_span_singleton_le_self_iff]
  refine and_congr_right fun ⟨m, hm⟩ ↦ ?_
  have hc : c ≠ 0 := fun h0 ↦ by simp [h0] at hm
  refine not_congr ?_
  rw [dual_span_singleton hc, span_singleton_le_iff_mem, Submodule.mem_span_singleton,
    abs_eq zero_le_one, ← sq_eq_one_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hc2 ↦ ⟨1, ?_⟩⟩
  · have hkc : (k : ℝ) = c ^ 2 := by
      rw [zsmul_eq_mul] at hk
      calc (k : ℝ) = (k : ℝ) * c⁻¹ * c := (inv_mul_cancel_right₀ hc k).symm
        _ = c * c := by rw [hk]
        _ = c ^ 2 := (sq c).symm
    have hmk_real : (m : ℝ) * k = 1 := by rw [hkc, hm]
    have hmk : m * k = 1 := by exact_mod_cast hmk_real
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (hkc ▸ sq_pos_of_ne_zero hc : (0 : ℝ) < k)
    have hk1 : k = 1 := Int.eq_one_of_mul_eq_one_left hk0.le hmk
    simpa [hk1] using hkc.symm
  · rw [one_smul]
    exact mul_left_cancel₀ hc (by rw [mul_inv_cancel₀ hc, ← sq, hc2])

/-- The dual of the rank-one lattice `½ ℤ ⊆ ℝ` is `2 ℤ`. -/
theorem dual_span_one_half :
    dual (span ℤ {1 / 2} : Submodule ℤ ℝ) = span ℤ {2} := by
  rw [dual_span_singleton (by norm_num)]
  norm_num

/-- In `ℝ`, `2 ℤ` is a proper sublattice of `½ ℤ`. -/
theorem span_two_lt_span_one_half :
    (span ℤ {2} : Submodule ℤ ℝ) < span ℤ {1 / 2} := by
  refine lt_of_le_not_ge
    (span_le.mpr (Set.singleton_subset_iff.mpr (mem_span_singleton.mpr ⟨4, ?_⟩))) fun h ↦ ?_
  · rw [zsmul_eq_mul]
    norm_num
  · obtain ⟨n, hn⟩ := mem_span_singleton.mp (h (mem_span_singleton_self (1 / 2)))
    rw [zsmul_eq_mul] at hn
    have h4 : (4 : ℝ) * n = 1 := by linarith
    have h4' : 4 * n = 1 := by exact_mod_cast h4
    omega

/-- The dual `2 ℤ` of `½ ℤ ⊆ ℝ` is strictly contained in `½ ℤ`. -/
theorem dual_span_one_half_lt :
    dual (span ℤ {1 / 2} : Submodule ℤ ℝ) < span ℤ {1 / 2} :=
  dual_span_one_half ▸ span_two_lt_span_one_half

/-- When `c²` is irrational, the rank-one lattice `c ℤ ⊆ ℝ` meets its dual `c⁻¹ ℤ` only at `0`. -/
theorem inf_dual_span_singleton_eq_bot_of_irrational_sq {c : ℝ} (hc : Irrational (c ^ 2)) :
    (span ℤ {c} : Submodule ℤ ℝ) ⊓ dual (span ℤ {c}) = ⊥ := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc ⟨0, by norm_num⟩
  rw [dual_span_singleton hc0, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_inf, Submodule.mem_span_singleton, Submodule.mem_span_singleton] at hx
  obtain ⟨⟨m, rfl⟩, ⟨n, hn⟩⟩ := hx
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  exfalso
  refine hc ⟨(n : ℚ) / (m : ℚ), ?_⟩
  have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hmc : (m : ℝ) * c = (n : ℝ) * c⁻¹ := by simpa [zsmul_eq_mul] using hn.symm
  have hmc2 : (n : ℝ) = c ^ 2 * m := by
    calc
      (n : ℝ) = (n : ℝ) * c⁻¹ * c := (inv_mul_cancel_right₀ hc0 (n : ℝ)).symm
      _ = (m : ℝ) * c * c := by rw [← hmc]
      _ = c ^ 2 * m := by ring
  push_cast
  exact (div_eq_iff hm').mpr hmc2

/-- The dual commutes with pulling a lattice back along a linear isometry equivalence. -/
@[simp]
theorem dual_comap (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E) :
    dual (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) =
      ZLattice.comap ℝ (dual L) e.toLinearEquiv.toLinearMap := by
  ext x
  simp only [mem_comap, mem_dual, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv]
  refine ⟨fun h z hz ↦ ?_, fun h y hy ↦ e.inner_map_map x y ▸ h _ hy⟩
  obtain ⟨m, hm⟩ := h (e.symm z) (by rwa [e.apply_symm_apply])
  exact ⟨m, by rwa [← e.inner_map_map, e.apply_symm_apply] at hm⟩

/-- A linear isometry equivalence `e : F ≃ₗᵢ[ℝ] E` identifies the dual of the pullback of `L` with
the dual of `L`. -/
noncomputable def dualComapEquiv (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E) :
    dual (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) ≃ₗ[ℤ] dual L :=
  (LinearEquiv.ofEq _ _ (dual_comap L e)).trans
    ((e.toLinearEquiv.restrictScalars ℤ).ofSubmodule' (dual L))

/-- Applying `dualComapEquiv L e` applies `e` to the underlying vector. -/
@[simp]
theorem coe_dualComapEquiv_apply (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E)
    (x : dual (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap)) :
    (dualComapEquiv L e x : E) = e x :=
  (rfl)

/-- Applying `(dualComapEquiv L e).symm` applies `e.symm` to the underlying vector. -/
@[simp]
theorem coe_dualComapEquiv_symm_apply (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E) (y : dual L) :
    ((dualComapEquiv L e).symm y : F) = e.symm y :=
  (rfl)

/-- The dual of the pullback of a lattice along a continuous linear equivalence `e` is the
pullback of the dual along the adjoint of `e⁻¹`. Read through images, the dual of `A L` is
`(A⁻¹)ᵀ L^∨` for a linear automorphism `A`. -/
@[simp]
theorem dual_comap_continuousLinearEquiv [CompleteSpace E] [CompleteSpace F] (L : Submodule ℤ E)
    (e : F ≃L[ℝ] E) :
    dual (ZLattice.comap ℝ L e.toLinearMap) =
      ZLattice.comap ℝ (dual L) (ContinuousLinearMap.adjoint (e.symm : E →L[ℝ] F)).toLinearMap := by
  ext x
  simp only [mem_comap, mem_dual, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearMap.coe_coe]
  refine ⟨fun h y hy ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨m, hm⟩ := h (e.symm y) (by simpa using hy)
    exact ⟨m, by rwa [ContinuousLinearMap.adjoint_inner_left]⟩
  · obtain ⟨m, hm⟩ := h (e z) hz
    exact ⟨m, by simpa [ContinuousLinearMap.adjoint_inner_left] using hm⟩

section Subspace

variable (K : Submodule ℝ E)

/-- For a lattice `L` contained in a subspace `K`, the dual of `L` taken inside `K` is the
ambient dual `L^∨` intersected with `K`. -/
theorem dual_comap_subtype_of_le {L : Submodule ℤ E} (h : L ≤ K.restrictScalars ℤ) :
    dual (ZLattice.comap ℝ L K.subtype) = ZLattice.comap ℝ (dual L) K.subtype := by
  ext x
  simp only [mem_comap, mem_dual, Submodule.coe_subtype, Submodule.coe_inner]
  exact ⟨fun hx y hy ↦ hx ⟨y, h hy⟩ hy, fun hx y hy ↦ hx y hy⟩

/-- **The dual of a projected lattice.** For any `ℤ`-submodule `L` and the orthogonal projection
`π` onto a subspace `K`, the dual of `π(L)` taken inside `K` is the ambient dual `L^∨`
intersected with `K`: for `x ∈ K` and `y ∈ E`, `⟪x, π y⟫ = ⟪x, y⟫`. No discreteness or fullness
of `L` is needed. -/
@[simp]
theorem dual_map_orthogonalProjectionOnto (L : Submodule ℤ E) [K.HasOrthogonalProjection] :
    dual (L.map ((K.orthogonalProjectionOnto : E →ₗ[ℝ] K).restrictScalars ℤ)) =
      ZLattice.comap ℝ (dual L) K.subtype := by
  ext x
  simp only [mem_comap, mem_dual, Submodule.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe,
    inner_orthogonalProjectionOnto_eq_of_mem_left, Submodule.coe_subtype]

end Subspace

section FiniteDimensional

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

instance : DiscreteTopology (dual L) := by
  obtain ⟨ι, _, _, b, rfl⟩ := exists_basis_span_eq ℝ L
  rw [dual_span_basis]
  infer_instance

instance : IsZLattice ℝ (dual L) where
  span_top := by
    obtain ⟨ι, _, _, b, rfl⟩ := exists_basis_span_eq ℝ L
    rw [dual_span_basis]
    exact ZSpan.span_top _

omit [IsZLattice ℝ L] in
/-- The dual of the dual of a discrete lattice in a finite-dimensional space is the lattice. -/
@[simp]
theorem dual_dual : dual (dual L) = L := by
  -- The lattice is full in its real span `K`, where the dual-basis description applies.
  set K := span ℝ (L : Set E)
  let L' : Submodule ℤ K := ZLattice.comap ℝ L K.subtype
  have key : dual (dual L') = L' := by
    obtain ⟨ι, _, _, b, hb⟩ := exists_basis_span_eq ℝ L'
    rw [← hb]
    exact BilinForm.dualSubmodule_dualSubmodule_of_basis (innerₗ K)
      TauCeti.nondegenerate_inner TauCeti.isSymm_innerₗ b
  refine le_antisymm (fun y hy ↦ ?_) (le_dual_dual L)
  replace hy := mem_dual.mp hy
  -- `y` lies in `K`: a vector `u` orthogonal to `K` lies in `L^∨` with all its real multiples.
  have hyK : y ∈ K := by
    rw [← Submodule.orthogonal_orthogonal K, Submodule.mem_orthogonal]
    intro u hu
    by_contra h0
    obtain ⟨m, hm⟩ := hy ((2 * inner ℝ u y)⁻¹ • u)
      (mem_dual_of_mem_orthogonal_span (Submodule.smul_mem _ _ hu))
    rw [real_inner_smul_right, real_inner_comm u y] at hm
    have : (m : ℝ) * 2 = 1 := by
      rw [← hm]
      field_simp
    have : m * 2 = 1 := by exact_mod_cast this
    omega
  -- Then `y` lies in `dual (dual L') = L'`, since `L'^∨ = L^∨ ∩ K`.
  have hyL : (⟨y, hyK⟩ : K) ∈ L' := by
    rw [← key, mem_dual]
    intro z hz
    rw [dual_comap_subtype_of_le K subset_span] at hz
    obtain ⟨m, hm⟩ := hy z hz
    exact ⟨m, by simpa using hm⟩
  simpa using (ZLattice.mem_comap ℝ L K.subtype).mp hyL

omit [IsZLattice ℝ L] in
/-- **The dual of a discrete lattice separates points.** For a discrete lattice `L` in a
finite-dimensional space, full or not, every nonzero vector has nonzero inner product with some
vector of `L^∨`. -/
theorem exists_mem_dual_inner_ne_zero {x : E} (hx : x ≠ 0) : ∃ y ∈ dual L, ⟪y, x⟫ ≠ 0 := by
  by_contra! h
  have hmem (r : ℝ) : r • x ∈ L := by
    rw [← dual_dual L, mem_dual]
    exact fun y hy ↦ ⟨0, by rw [real_inner_smul_left, real_inner_comm, h y hy]; simp⟩
  exact hx (L.toAddSubgroup.eq_zero_of_forall_smul_mem fun r ↦ L.mem_toAddSubgroup.2 (hmem r))

end FiniteDimensional

section RealSpan

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]

/-- The ambient dual of a discrete subgroup `L`, intersected with the real span of `L`, is
discrete: it is the dual of `L` taken inside its span. The ambient dual itself need not be
discrete, as it contains the orthogonal complement of the span. -/
instance instDiscreteTopologyComapDualSpanSubtype :
    DiscreteTopology (ZLattice.comap ℝ (dual L) (span ℝ (L : Set E)).subtype) := by
  rw [← dual_comap_subtype_of_le _ subset_span]
  infer_instance

/-- The ambient dual of a discrete subgroup `L`, intersected with the real span of `L`, is a full
lattice in that span. -/
instance instIsZLatticeComapDualSpanSubtype :
    IsZLattice ℝ (ZLattice.comap ℝ (dual L) (span ℝ (L : Set E)).subtype) where
  span_top := by
    rw [← dual_comap_subtype_of_le _ subset_span]
    exact IsZLattice.span_top

end RealSpan

section Span

open scoped Pointwise

variable {L : Submodule ℤ E}

/-- A lattice in a finite-dimensional space with finite quotient `L^∨ ⧸ (cL ∩ L^∨)` (the quotient
by `cL` is taken through `submoduleOf`), for some real `c`, spans: the orthogonal complement of its
span lies in `L^∨` and meets `cL` only in `0`, so it would inject into the quotient. For `c = 1` the
quotient is the discriminant group `L^∨ ⧸ (L ∩ L^∨)`. -/
theorem span_eq_top_of_finite_quotient_smul_submoduleOf_dual [FiniteDimensional ℝ E] (c : ℝ)
    [Finite (dual L ⧸ (c • L).submoduleOf (dual L))] : span ℝ (L : Set E) = ⊤ := by
  by_contra h
  set K := span ℝ (L : Set E)
  have : Nontrivial Kᗮ :=
    Submodule.nontrivial_iff_ne_bot.mpr (by rwa [Ne, Submodule.orthogonal_eq_bot_iff])
  have : Infinite Kᗮ := Module.Free.infinite ℝ _
  have : Infinite (dual L ⧸ (c • L).submoduleOf (dual L)) := Infinite.of_injective
    (fun w : Kᗮ ↦ Submodule.Quotient.mk ⟨w, mem_dual_of_mem_orthogonal_span w.property⟩) fun a b hab
        ↦ by
    rw [Submodule.Quotient.eq, submoduleOf, Submodule.mem_comap, subtype_apply,
      mem_smul_pointwise_iff_exists] at hab
    obtain ⟨l, hl, hlab⟩ := hab
    -- `a - b = c • l` lies both in `K` and in `Kᗮ`, so it vanishes.
    have hK : (a : E) - b ∈ K := by
      simpa [hlab] using K.smul_mem c (subset_span hl : l ∈ K)
    have h0 := Submodule.inner_right_of_mem_orthogonal hK (sub_mem a.property b.property)
    rw [inner_self_eq_zero, sub_eq_zero] at h0
    exact Subtype.ext h0
  exact not_finite (dual L ⧸ (c • L).submoduleOf (dual L))

end Span

end ZLattice
