/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.PowersetCard
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.QuantumGroups.QuantumExteriorAlgebra.Basis

/-!
# The grading of the quantum exterior algebra

The `k`-th quantum exterior power `Λ^k_q(R^ι)` is the `R`-submodule of the quantum exterior
algebra spanned by the products of `k` generators, the `k`-th power of the span of the generators
(`TauCeti.QuantumExteriorAlgebra.exteriorPower`), as Mathlib defines `⋀[R]^k M` inside
`ExteriorAlgebra R M`. This file proves:

* `Λ^k_q(R^ι)` is spanned by the ordered monomials `x_S` with `#S = k`, and these form a basis of
  it (`TauCeti.QuantumExteriorAlgebra.exteriorPower.basis`), so it is free of rank
  `(Nat.card ι).choose k` over any nontrivial `R`
  (`TauCeti.QuantumExteriorAlgebra.exteriorPower.finrank_eq`);
* the quantum exterior algebra is the internal direct sum of the `Λ^k_q(R^ι)`, and these form an
  `ℕ`-grading of it as an algebra (`TauCeti.QuantumExteriorAlgebra.gradedAlgebra`).

For `ι = Fin n` and `R = ℤ[v, v⁻¹]` these are the integral quantum exterior powers of the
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
theorem monomial_mem_exteriorPower (S : Finset ι) : monomial q S ∈ exteriorPower q ι #S := by
  induction S using Finset.induction_on_min with
  | empty => exact Submodule.mem_one.2 ⟨1, by simp⟩
  | insert a S ha ih =>
    have haS : a ∉ S := fun h ↦ lt_irrefl a (ha a h)
    rw [monomial_insert_of_forall_lt q ha, Finset.card_insert_of_notMem haS, exteriorPower,
      pow_succ']
    exact Submodule.mul_mem_mul (Submodule.subset_span ⟨a, rfl⟩) ih

/-- Each generator lies in the first quantum exterior power. -/
theorem x_mem_exteriorPower (i : ι) : x q i ∈ exteriorPower q ι 1 := by
  simpa using monomial_mem_exteriorPower q {i}

variable (ι)

/-- The `k`-th quantum exterior power is spanned by the ordered monomials `x_S` with `#S = k`. -/
theorem exteriorPower_eq_span (k : ℕ) :
    exteriorPower q ι k = Submodule.span R (monomial q '' Set.powersetCard ι k) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · induction k with
    | zero =>
      rw [exteriorPower, pow_zero, Submodule.one_eq_span, Submodule.span_le,
        Set.singleton_subset_iff, ← monomial_empty q]
      exact Submodule.subset_span ⟨∅, by simp, rfl⟩
    | succ k ih =>
      rw [exteriorPower, pow_succ']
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

/-- The `k`-th quantum exterior power is contained in the span of the ordered monomials `x_S` with
`#S ≠ k`. -/
private theorem iSup_exteriorPower_ne_le (k : ℕ) :
    ⨆ (l : ℕ) (_ : l ≠ k), exteriorPower q ι l ≤
      Submodule.span R (monomial q '' {S | #S ≠ k}) :=
  iSup₂_le fun l hl ↦ (exteriorPower_eq_span q ι l).le.trans <| Submodule.span_mono <|
    Set.image_mono fun S hS ↦ by
      rw [Set.powersetCard.mem_iff] at hS
      simpa [hS] using hl

/-- The quantum exterior algebra is the internal direct sum of its quantum exterior powers. -/
theorem isInternal_exteriorPower : DirectSum.IsInternal (exteriorPower q ι) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun k ↦ ?_) ?_
  · refine Disjoint.mono_right (iSup_exteriorPower_ne_le q ι k) ?_
    rw [exteriorPower_eq_span]
    exact (linearIndependent_monomial q).disjoint_span_image
      (Set.disjoint_left.2 fun S hS hS' ↦ hS' (Set.powersetCard.mem_iff.1 hS))
  · refine eq_top_iff.2 ((span_range_monomial q).ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨S, rfl⟩
    exact Submodule.mem_iSup_of_mem #S (monomial_mem_exteriorPower q S)

/-- The quantum exterior powers grade the quantum exterior algebra. -/
instance gradedAlgebra : GradedAlgebra (exteriorPower q ι) :=
  (isInternal_exteriorPower q ι).gradedAlgebra

namespace exteriorPower

/-- The **basis of ordered monomials** of the `k`-th quantum exterior power: the monomials `x_S`
with `#S = k`, indexed by the `k`-element subsets of `ι`. -/
def basis (k : ℕ) : Module.Basis (Set.powersetCard ι k) R (exteriorPower q ι k) :=
  (Module.Basis.span ((linearIndependent_monomial q).comp _ Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (by rw [exteriorPower_eq_span, Set.image_eq_range]; rfl))

/-- The basis vector of the `k`-th quantum exterior power indexed by `S` is the ordered monomial
`x_S`. -/
@[simp]
theorem coe_basis_apply (k : ℕ) (S : Set.powersetCard ι k) :
    (basis q ι k S : QuantumExteriorAlgebra q ι) = monomial q S := by
  simp [basis]

/-- Each quantum exterior power is a free module. -/
instance (k : ℕ) : Module.Free R (exteriorPower q ι k) :=
  .of_basis (basis q ι k)

/-- On finitely many generators, each quantum exterior power is a finite module. -/
instance [Finite ι] (k : ℕ) : Module.Finite R (exteriorPower q ι k) :=
  have := Fintype.ofFinite ι
  .of_basis (basis q ι k)

/-- **Rank of the quantum exterior powers**: over a nontrivial ring, the `k`-th quantum exterior
power `Λ^k_q(R^ι)` is free of rank `(Nat.card ι).choose k`. -/
theorem finrank_eq [Nontrivial R] (k : ℕ) :
    Module.finrank R (exteriorPower q ι k) = (Nat.card ι).choose k := by
  rw [Module.finrank_eq_nat_card_basis (basis q ι k), Set.powersetCard.card]

end exteriorPower

end TauCeti.QuantumExteriorAlgebra
