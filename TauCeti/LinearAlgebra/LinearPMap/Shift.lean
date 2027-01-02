/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearPMap

/-!
# Scalar shifts of partial linear maps

For a partial linear map `A`, subtracting the scalar operator `omega I` leaves its domain
unchanged.  This file develops the generic construction and its basic normalization API.
The base ring `R` is any ring, and `omega` ranges over any scalars `S` acting on `X` by
`R`-linear maps (`SMulCommClass R S X`), for instance `R` itself when it is commutative.

## Main results

* `LinearPMap.subScalar`: the operator `A - omega I` on the domain of `A`.
* `LinearPMap.subScalar_domain`: scalar shifts preserve the domain.
* `LinearPMap.subScalar_apply`: pointwise evaluation of a scalar shift.
* `LinearPMap.mem_graph_subScalar_iff`: the graph of a scalar shift.
* `LinearPMap.mem_ker_subScalar_iff`: the kernel of `A - omega I` consists of the vectors of the
  domain of `A` on which `A` acts by `omega`; `LinearPMap.mem_ker_subScalar_iff_mem_graph` states
  this as `(x, omega • x)` lying on the graph of `A`.
* `LinearPMap.map_ker_subScalar_eq_ker_subScalar_inf_range`: a linear map `J` with
  `(J u, J w) ∈ graph B ↔ (u, w) ∈ graph A` maps the eigenspace `ker (A - mu I)` onto the part of
  `ker (B - mu I)` in its range.
* `LinearPMap.vadd_subScalar` and `LinearPMap.subScalar_vadd`: scalar shifts
  commute with adding a globally defined map, and absorb into it.
* `LinearPMap.smul_id_vadd_eq_subScalar`: adding `omega I` is the scalar shift by `-omega`.
-/

public section

namespace LinearPMap

variable {R S X : Type*} [Ring R] [AddCommGroup X] [Module R X]

section DistribSMul

variable [DistribSMul S X] [SMulCommClass R S X]

/-- Subtract the scalar operator `omega I` from an unbounded operator `A`, without changing its
domain. The scalar `omega` may lie in any type acting distributively on `X` compatibly with the
`R`-action. -/
def subScalar (A : X →ₗ.[R] X) (omega : S) : X →ₗ.[R] X :=
  -(omega • (LinearMap.id : X →ₗ[R] X)) +ᵥ A

/-- A scalar shift does not change the domain of an unbounded operator. -/
@[simp]
theorem subScalar_domain (A : X →ₗ.[R] X) (omega : S) :
    (subScalar A omega).domain = A.domain :=
  LinearPMap.vadd_domain _ _

/-- Pointwise evaluation of the shifted operator `A - omega I`. -/
@[simp]
theorem subScalar_apply (A : X →ₗ.[R] X) (omega : S) (x : (subScalar A omega).domain) :
    subScalar A omega x =
      A ⟨x, (subScalar_domain A omega) ▸ x.property⟩ - omega • (x : X) := by
  -- Unfold the domain-preserving `VAdd` so both sides use its definitionally equal subtype.
  change -(omega • (x : X)) + A x = A x - omega • (x : X)
  exact neg_add_eq_sub _ _

/-- A pair `(x, y)` lies on the graph of `A - omega I` exactly when `(x, y + omega • x)` lies on the
graph of `A`. -/
theorem mem_graph_subScalar_iff {A : X →ₗ.[R] X} {omega : S} {x y : X} :
    (x, y) ∈ (subScalar A omega).graph ↔ (x, y + omega • x) ∈ A.graph := by
  simp only [mem_graph_iff, Subtype.exists, subScalar_domain, subScalar_apply, sub_eq_iff_eq_add,
    exists_and_left, exists_eq_left]

/-- The kernel of `A - omega I` consists of the vectors `x` of the domain of `A` with
`A x = omega • x`. -/
theorem mem_ker_subScalar_iff {A : X →ₗ.[R] X} {omega : S} {x : X} :
    x ∈ (subScalar A omega).ker ↔ ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = omega • x := by
  rw [mem_ker_iff]
  constructor
  · rintro ⟨y, rfl, hy⟩
    rw [subScalar_apply, sub_eq_zero] at hy
    exact ⟨_, hy⟩
  · rintro ⟨hx, hAx⟩
    refine ⟨⟨x, (subScalar_domain A omega).symm ▸ hx⟩, rfl, ?_⟩
    rw [subScalar_apply, sub_eq_zero]
    exact hAx

/-- The kernel of `A - omega I` consists of the vectors `x` with `(x, omega • x)` on the graph of
`A`. -/
theorem mem_ker_subScalar_iff_mem_graph {A : X →ₗ.[R] X} {omega : S} {x : X} :
    x ∈ (subScalar A omega).ker ↔ (x, omega • x) ∈ A.graph := by
  rw [mem_ker_subScalar_iff, mem_graph_iff]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨⟨x, hx⟩, rfl, h⟩, fun ⟨⟨y, hy⟩, hyx, h⟩ ↦ ?_⟩
  obtain rfl : y = x := hyx
  exact ⟨hy, h⟩

/-- A globally defined linear summand and a scalar shift commute: adding the map to `A` and then
subtracting `omega I` gives the same operator either way round. -/
@[simp]
theorem vadd_subScalar {A : X →ₗ.[R] X} (f : X →ₗ[R] X) (omega : S) :
    f +ᵥ subScalar A omega = subScalar (f +ᵥ A) omega := by
  refine LinearPMap.ext rfl fun x hf hg => ?_
  rw [vadd_apply, subScalar_apply, subScalar_apply, vadd_apply]
  exact (add_sub_assoc _ _ _).symm

/-- A scalar shift of a globally defined linear perturbation absorbs into the perturbing map.
This is the form in which the domain of a shifted perturbation is visibly the domain of `A`. -/
@[simp]
theorem subScalar_vadd {A : X →ₗ.[R] X} (f : X →ₗ[R] X) (omega : S) :
    subScalar (f +ᵥ A) omega = (f - omega • LinearMap.id) +ᵥ A := by
  refine LinearPMap.ext rfl fun x hf hg => ?_
  rw [subScalar_apply, vadd_apply, vadd_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  exact add_sub_right_comm _ _ _

end DistribSMul

section Semiring

variable [Semiring S] [Module S X] [SMulCommClass R S X]

/-- The zero scalar shift is the original operator. -/
@[simp]
theorem subScalar_zero (A : X →ₗ.[R] X) : subScalar A (0 : S) = A := by
  simp [subScalar]

/-- Successive scalar shifts add their parameters. -/
@[simp]
theorem subScalar_subScalar (A : X →ₗ.[R] X) (omega mu : S) :
    subScalar (subScalar A omega) mu = subScalar A (omega + mu) := by
  apply LinearPMap.ext (by simp)
  intro x hx hy
  simp only [subScalar_apply, add_smul, sub_sub]

end Semiring

/-- Adding the scalar operator `omega I` is the scalar shift by `-omega`. -/
theorem smul_id_vadd_eq_subScalar [Ring S] [Module S X] [SMulCommClass R S X] (A : X →ₗ.[R] X)
    (omega : S) : omega • (LinearMap.id : X →ₗ[R] X) +ᵥ A = subScalar A (-omega) := by
  rw [subScalar, neg_smul, neg_neg]

end LinearPMap

/-! ### Eigenspaces along a graph-preserving map -/

namespace LinearPMap

variable {R X Y : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

/-- **Eigenspaces along a graph-preserving map.** If a linear map `J : X → Y` identifies `A` with
the part of `B` over its range, in the sense that `(J u, J w)` lies on the graph of `B` exactly when
`(u, w)` lies on the graph of `A`, then `J` maps the eigenspace `ker (A - μ I)` onto the part of
`ker (B - μ I)` in the range of `J`. -/
theorem map_ker_subScalar_eq_ker_subScalar_inf_range {A : X →ₗ.[R] X} {B : Y →ₗ.[R] Y}
    {J : X →ₗ[R] Y} (hJ : ∀ u w, (J u, J w) ∈ B.graph ↔ (u, w) ∈ A.graph) (μ : R) :
    (A.subScalar μ).ker.map J = (B.subScalar μ).ker ⊓ LinearMap.range J := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_range,
    mem_ker_subScalar_iff_mem_graph]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨J.map_smul μ x ▸ (hJ x (μ • x)).2 hx, x, rfl⟩
  · rintro ⟨hy, x, rfl⟩
    exact ⟨x, (hJ x (μ • x)).1 ((J.map_smul μ x).symm ▸ hy), rfl⟩

end LinearPMap

end
