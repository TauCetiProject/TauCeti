/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.PowersetCard
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.QuantumGroups.QuantumExteriorAlgebra.Basis
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.DirectSum.Basis

/-!
# The grading of the quantum exterior algebra

The `k`-th quantum exterior power `Λ^k_q(R^ι)` is the `R`-submodule of the quantum exterior
algebra spanned by the products of `k` generators, the `k`-th power of the span of the generators
(`TauCeti.QuantumExteriorAlgebra.exteriorPower`), as Mathlib defines `⋀[R]^k M` inside
`ExteriorAlgebra R M`. This file proves:

* `Λ^k_q(R^ι)` is spanned by the ordered monomials `x_S` with `#S = k`, and these form a basis of
  it (`TauCeti.QuantumExteriorAlgebra.exteriorPower.basis`), so it is a free module whose
  `Module.finrank` over any nontrivial `R` is `(Nat.card ι).choose k`
  (`TauCeti.QuantumExteriorAlgebra.exteriorPower.finrank_eq`); for finite `ι` this is its rank;
* the quantum exterior algebra is the internal direct sum of the `Λ^k_q(R^ι)`, and these form an
  `ℕ`-grading of it as an algebra (`TauCeti.QuantumExteriorAlgebra.gradedAlgebra`).

For `ι = Fin n`, `R = ℤ[v, v⁻¹]` and `q = v` these are the integral quantum exterior powers of the
standard representation of quantum `GL_n`, the free modules of rank `n.choose k` that label the
edges of `SL_n` webs.

## Main definitions

* `TauCeti.QuantumExteriorAlgebra.exteriorPower q ι k`: the `k`-th quantum exterior power.
* `TauCeti.QuantumExteriorAlgebra.exteriorPower.basis q ι k`: its basis of ordered monomials,
  indexed by the `k`-element subsets of `ι`.

## References

* S. Cautis, J. Kamnitzer and S. Morrison, *Webs and quantum skew Howe duality*, Math. Ann. 360
  (2014), §3.1.
-/

public section

noncomputable section

open scoped Finset

namespace TauCeti.QuantumExteriorAlgebra

variable {R : Type*} [CommRing R] (q : R) (ι : Type*) [LinearOrder ι]

/-- The `k`-th **quantum exterior power** `Λ^k_q(R^ι)`: the `k`-th power of the span of the
generators, that is, the span of the products of `k` generators. -/
def exteriorPower (k : ℕ) : Submodule R (QuantumExteriorAlgebra q ι) :=
  Submodule.span R (Set.range (x q)) ^ k

/-- The `k`-th quantum exterior power is the `k`-th power of the span of the generators. -/
theorem exteriorPower_def (k : ℕ) :
    exteriorPower q ι k = Submodule.span R (Set.range (x q)) ^ k := (rfl)

/-- The quantum exterior powers multiply as a graded monoid:
`Λ^k_q(R^ι) * Λ^l_q(R^ι) ⊆ Λ^(k + l)_q(R^ι)`. -/
instance : SetLike.GradedMonoid (exteriorPower q ι) :=
  Submodule.nat_power_gradedMonoid _

variable {ι}

/-- The ordered monomial `x_S` lies in the quantum exterior power of degree `#S`. -/
@[simp]
theorem monomial_mem_exteriorPower (S : Finset ι) : monomial q S ∈ exteriorPower q ι #S := by
  induction S using Finset.induction_on_min with
  | empty =>
    rw [Finset.card_empty, exteriorPower_def, pow_zero]
    exact Submodule.mem_one.2 ⟨1, by simp⟩
  | insert a S ha ih =>
    have haS : a ∉ S := fun h ↦ lt_irrefl a (ha a h)
    rw [exteriorPower_def] at ih
    rw [monomial_insert_of_forall_gt q ha, Finset.card_insert_of_notMem haS, exteriorPower_def,
      pow_succ']
    exact Submodule.mul_mem_mul (Submodule.subset_span ⟨a, rfl⟩) ih

/-- Each generator lies in the first quantum exterior power. -/
@[simp]
theorem x_mem_exteriorPower (i : ι) : x q i ∈ exteriorPower q ι 1 := by
  simpa using monomial_mem_exteriorPower q {i}

variable (ι)

/-- The `k`-th quantum exterior power is spanned by the ordered monomials `x_S` with `#S = k`. -/
theorem exteriorPower_eq_span (k : ℕ) :
    exteriorPower q ι k = Submodule.span R (monomial q '' Set.powersetCard ι k) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · induction k with
    | zero =>
      rw [exteriorPower_def, pow_zero, Submodule.one_eq_span, Submodule.span_le,
        Set.singleton_subset_iff, ← monomial_empty q]
      exact Submodule.subset_span ⟨∅, by simp, rfl⟩
    | succ k ih =>
      rw [exteriorPower_def] at ih
      rw [exteriorPower_def, pow_succ']
      refine (mul_le_mul_right ih _).trans ?_
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨S, hS, rfl⟩, rfl⟩
      dsimp only
      by_cases hi : i ∈ S
      · rw [SetLike.mem_coe, x_mul_monomial_of_mem q hi]
        exact zero_mem _
      · rw [SetLike.mem_coe, x_mul_monomial_of_notMem q hi]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨insert i S, ?_, rfl⟩)
        rw [Set.powersetCard.mem_iff] at hS ⊢
        rw [Finset.card_insert_of_notMem hi, hS]
  · rintro _ ⟨S, hS, rfl⟩
    rw [Set.powersetCard.mem_iff] at hS
    exact hS ▸ monomial_mem_exteriorPower q S

/-- The `k`-th quantum exterior power is the span of the vectors of the monomial basis in the
fiber of `Finset.card` over `k`. -/
private theorem exteriorPower_eq_span_basis (k : ℕ) :
    exteriorPower q ι k = Submodule.span R (basis q ι '' {S | #S = k}) := by
  have h : Set.powersetCard ι k = {S | #S = k} := Set.ext fun _ ↦ Set.powersetCard.mem_iff
  rw [exteriorPower_eq_span, coe_basis, h]

/-- **Membership in a quantum exterior power**: an element lies in `Λ^k_q(R^ι)` if and only if
every monomial `x_S` occurring in it has `#S = k`. -/
theorem mem_exteriorPower_iff {k : ℕ} {a : QuantumExteriorAlgebra q ι} :
    a ∈ exteriorPower q ι k ↔ ∀ S ∈ ((basis q ι).repr a).support, #S = k := by
  rw [exteriorPower_eq_span_basis, Module.Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq]

/-- The quantum exterior algebra is the internal direct sum of its quantum exterior powers. -/
theorem isInternal_exteriorPower : DirectSum.IsInternal (exteriorPower q ι) := by
  rw [funext (exteriorPower_eq_span_basis q ι)]
  exact (basis q ι).isInternal_span_image_fiber Finset.card

/-- The quantum exterior powers grade the quantum exterior algebra. -/
instance gradedAlgebra : GradedAlgebra (exteriorPower q ι) :=
  (isInternal_exteriorPower q ι).gradedAlgebra

variable {ι}

/-- The decomposition of the ordered monomial `x_S` into homogeneous components is concentrated in
degree `#S`. -/
@[simp]
theorem decompose_monomial (S : Finset ι) :
    DirectSum.decompose (exteriorPower q ι) (monomial q S) =
      DirectSum.of (fun k ↦ exteriorPower q ι k) #S
        ⟨monomial q S, monomial_mem_exteriorPower q S⟩ :=
  DirectSum.decompose_of_mem _ _

/-- The decomposition of the generator `x_i` into homogeneous components is concentrated in
degree `1`. -/
@[simp]
theorem decompose_x (i : ι) :
    DirectSum.decompose (exteriorPower q ι) (x q i) =
      DirectSum.of (fun k ↦ exteriorPower q ι k) 1 ⟨x q i, x_mem_exteriorPower q i⟩ :=
  DirectSum.decompose_of_mem _ _

/-- **Coordinates of a homogeneous component**: the coordinate at `x_S` of the degree-`k` component
of `a` is the coordinate of `a` at `x_S` if `#S = k`, and `0` otherwise. -/
theorem basis_repr_decompose (a : QuantumExteriorAlgebra q ι) (k : ℕ) (S : Finset ι) :
    (basis q ι).repr (DirectSum.decompose (exteriorPower q ι) a k : QuantumExteriorAlgebra q ι) S =
      if #S = k then (basis q ι).repr a S else 0 :=
  (basis q ι).repr_decompose_apply (fun S ↦ by simp) a k S

variable (ι)

namespace exteriorPower

/-- The **basis of ordered monomials** of the `k`-th quantum exterior power: the monomials `x_S`
with `#S = k`, indexed by the `k`-element subsets of `ι`. -/
def basis (k : ℕ) : Module.Basis (Set.powersetCard ι k) R (exteriorPower q ι k) :=
  (((QuantumExteriorAlgebra.basis q ι).spanImageFiber Finset.card k).reindex
    (Equiv.subtypeEquivRight fun _ ↦ Set.powersetCard.mem_iff.symm)).map
    (LinearEquiv.ofEq _ _ (exteriorPower_eq_span_basis q ι k).symm)

/-- The basis vector of the `k`-th quantum exterior power indexed by `S` is the ordered monomial
`x_S`. -/
@[simp]
theorem coe_basis_apply (k : ℕ) (S : Set.powersetCard ι k) :
    (basis q ι k S : QuantumExteriorAlgebra q ι) = monomial q S := by
  simp only [exteriorPower.basis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    LinearEquiv.coe_ofEq_apply, Module.Basis.spanImageFiber_apply, coe_basis,
    Equiv.subtypeEquivRight_symm_apply_coe]

/-- The coordinates of an element of the `k`-th quantum exterior power in its monomial basis are
its coordinates in the monomial basis of the quantum exterior algebra. -/
-- Written fully qualified: the source lint for dot-notation namespaces matches this namespace's
-- last component with Mathlib's unrelated `exteriorPower` namespace.
@[simp]
theorem _root_.TauCeti.QuantumExteriorAlgebra.exteriorPower.basis_repr_apply (k : ℕ)
    (a : exteriorPower q ι k) (S : Set.powersetCard ι k) :
    (basis q ι k).repr a S =
      (QuantumExteriorAlgebra.basis q ι).repr (a : QuantumExteriorAlgebra q ι) S := by
  simp only [exteriorPower.basis, Module.Basis.map_repr, Module.Basis.repr_reindex_apply,
    LinearEquiv.trans_apply, LinearEquiv.ofEq_symm, Module.Basis.spanImageFiber_repr_apply,
    LinearEquiv.coe_ofEq_apply, Equiv.subtypeEquivRight_symm_apply_coe]

/-- Each quantum exterior power is a free module. -/
instance (k : ℕ) : Module.Free R (exteriorPower q ι k) :=
  .of_basis (basis q ι k)

/-- On finitely many generators, each quantum exterior power is a finite module. -/
instance [Finite ι] (k : ℕ) : Module.Finite R (exteriorPower q ι k) :=
  have := Fintype.ofFinite ι
  .of_basis (basis q ι k)

/-- **Rank of the quantum exterior powers**: over a nontrivial ring, the `Module.finrank` of the
`k`-th quantum exterior power `Λ^k_q(R^ι)` is `(Nat.card ι).choose k`. For finite `ι` this is the
rank of the free module `Λ^k_q(R^ι)`; for infinite `ι` both sides are `0` when `k ≠ 0`. -/
@[simp]
theorem finrank_eq [Nontrivial R] (k : ℕ) :
    Module.finrank R (exteriorPower q ι k) = (Nat.card ι).choose k := by
  rw [Module.finrank_eq_nat_card_basis (basis q ι k), Set.powersetCard.card]

end exteriorPower

end TauCeti.QuantumExteriorAlgebra
