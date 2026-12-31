/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass.ElementaryDivisors

/-!
# Integral coordinates in an apartment of lattice classes

Let `O` be a discrete valuation ring with fraction field `K`, and let `π` be the image
of a uniformizer in `Kˣ`. In a finite basis `b` of a `K`-vector space, the lattice with
exponents `a` has generators `π ^ a i • b i`. For the norm with coordinates `v = -a`
and valuation normalized by `ω(π) = 1`, these generators describe the ball at level zero.

## Main results

* `Module.Basis.apartmentLattice` takes the integral span of a rescaled finite basis.
  For a commutative ring `O` acting faithfully on `K` and any unit `π` of `K`,
  `Module.Basis.coe_apartmentLattice` and `Module.Basis.coe_apartmentLattice_zero` describe
  the span and its value at zero. `Module.Basis.mem_apartmentLattice` tests membership in
  coordinates. `Module.Basis.zpow_smul_apartmentLattice` adds a constant to all exponents.
* `Module.Basis.latticeElementaryDivisors_apartmentLattice` computes the elementary divisors
  of two such lattices over a discrete valuation ring with fraction field `K` for a
  uniformizer as the differences of their exponents.
* Under the same hypotheses, `Module.Basis.mk_apartmentLattice_eq_mk_iff` and
  `Module.Basis.graph_adj_mk_apartmentLattice_iff` characterize equality and adjacency
  of classes by a constant difference or two consecutive differences, respectively.
* `TauCeti.LatticeClass.exists_common_apartmentLattice` puts any two full lattices
  over the discrete valuation ring in one chart for the chosen uniformizer.

## References

* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local. I. Données radicielles
  valuées*, 1972, §§10.2.1–10.2.5 and note added in proof, pp. 234–239.
* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, 1984, §§1.9 and 2.11, pp. 268 and 283.
-/

public section

open scoped Pointwise
open Module Submodule TauCeti

variable {O K V ι : Type*} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]

namespace Module.Basis

variable [FaithfulSMul O K] (b : Basis ι K V) [Finite ι]

/-- The full lattice spanned by the basis vectors rescaled by the indicated powers of `π`. -/
noncomputable def apartmentLattice (π : Kˣ) (a : ι → ℤ) : fullLattices O K V :=
  ⟨span O (Set.range (b.unitsSMul fun i ↦ π ^ a i)), mem_fullLattices.2 inferInstance⟩

/-- The submodule of an apartment lattice is the span of the rescaled basis. -/
theorem coe_apartmentLattice (π : Kˣ) (a : ι → ℤ) :
    (b.apartmentLattice (O := O) π a : Submodule O V) =
      span O (Set.range (b.unitsSMul fun i ↦ π ^ a i)) :=
  (rfl)

/-- Zero exponents give the integral span of the original basis. -/
@[simp]
theorem coe_apartmentLattice_zero (π : Kˣ) :
    (b.apartmentLattice (O := O) π 0 : Submodule O V) = span O (Set.range b) := by
  rw [coe_apartmentLattice]
  apply congrArg (span O)
  apply congrArg Set.range
  funext i
  simp [unitsSMul_apply]

/-- Membership in the apartment lattice means that each rescaled coordinate is integral. -/
@[simp]
theorem mem_apartmentLattice (π : Kˣ) (a : ι → ℤ) (x : V) :
    x ∈ (b.apartmentLattice (O := O) π a : Submodule O V) ↔
      ∀ i, (π ^ a i)⁻¹ • b.repr x i ∈ Set.range (algebraMap O K) := by
  have := IsDomain.of_faithfulSMul O K
  rw [coe_apartmentLattice, mem_span_iff_repr_mem]
  simp only [repr_unitsSMul]

/-- Scaling by an integral power of `π` translates all exponents by the same integer. -/
@[simp]
theorem zpow_smul_apartmentLattice (π : Kˣ) (a : ι → ℤ) (n : ℤ) :
    π ^ n • b.apartmentLattice (O := O) π a = b.apartmentLattice π (fun i ↦ n + a i) := by
  apply Subtype.ext
  rw [SubMulAction.val_smul, coe_apartmentLattice, coe_apartmentLattice]
  rw [Units.smul_def (π ^ n), Submodule.smul_span, Set.smul_set_range]
  apply congrArg (span O)
  apply congrArg Set.range
  funext i
  rw [unitsSMul_apply, unitsSMul_apply, zpow_add, mul_smul, Units.smul_def (π ^ n)]

end Module.Basis

variable [IsFractionRing O K] [IsDomain O] [IsDiscreteValuationRing O]
  {t : O} (ht : Irreducible t) {π : Kˣ} (hπ : (π : K) = algebraMap O K t)

include ht hπ

namespace Module.Basis

variable (b : Basis ι K V) [Fintype ι] (a c : ι → ℤ)

/-- The elementary divisors from the lattice at `a` to that at `c` are `c i - a i`. -/
theorem latticeElementaryDivisors_apartmentLattice :
    (b.apartmentLattice (O := O) π a : Submodule O V).latticeElementaryDivisors K
      (b.apartmentLattice (O := O) π c) = Finset.univ.val.map (fun i ↦ c i - a i) := by
  refine latticeElementaryDivisors_eq_of_linearIndependent
    (b.unitsSMul fun i ↦ π ^ a i).linearIndependent (b.coe_apartmentLattice π a).symm ht _ ?_
  rw [coe_apartmentLattice]
  apply congrArg (span O)
  apply congrArg Set.range
  funext i
  rw [unitsSMul_apply, unitsSMul_apply, ← hπ, ← Units.val_zpow_eq_zpow_val]
  rw [← Units.smul_def, ← mul_smul, zpow_sub, inv_mul_cancel_right]

end Module.Basis

namespace TauCeti.LatticeClass

/-- For the chosen uniformizer, two full lattices admit a common basis with zero
exponents for the first lattice and integer exponents `a` for the second. -/
theorem exists_common_apartmentLattice (L M : fullLattices O K V) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (a : Fin (finrank K V) → ℤ),
      b.apartmentLattice (O := O) π 0 = L ∧ b.apartmentLattice (O := O) π a = M := by
  obtain ⟨a, b, c, -, -, h⟩ :=
    (L : Submodule O V).exists_basis_latticeElementaryDivisors M ht (K := K)
  refine ⟨b.extendOfIsFullLattice K, a, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [Basis.coe_apartmentLattice_zero, b.span_range_extendOfIsFullLattice]
  · rw [Basis.coe_apartmentLattice, ← c.span_range_extendOfIsFullLattice (K := K)]
    apply congrArg (span O)
    apply congrArg Set.range
    funext i
    rw [Basis.unitsSMul_apply, Basis.extendOfIsFullLattice_apply,
      Basis.extendOfIsFullLattice_apply, h]
    rw [Units.smul_def, Units.val_zpow_eq_zpow_val, hπ]

end TauCeti.LatticeClass

namespace Module.Basis

open TauCeti.LatticeClass

variable (b : Basis ι K V) [Finite ι] (a c : ι → ℤ)

-- The coordinate criterion is an alternative to the quotient criterion for `mk`.
/-- Two points in one apartment have the same class exactly when their exponents
differ by a common integer. -/
theorem mk_apartmentLattice_eq_mk_iff :
    LatticeClass.mk (b.apartmentLattice (O := O) π a) =
      LatticeClass.mk (b.apartmentLattice (O := O) π c) ↔
      ∃ n : ℤ, ∀ i, c i - a i = n := by
  let _ := Fintype.ofFinite ι
  rw [mk_eq_mk_iff_latticeElementaryDivisors, latticeElementaryDivisors_apartmentLattice ht hπ]
  simp only [Multiset.mem_map, Finset.mem_univ_val, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

-- The coordinate criterion expands adjacency and is useful when the basis is fixed.
/-- Two classes in one apartment are adjacent exactly when their differences take
two consecutive values, each attained at least once. -/
theorem graph_adj_mk_apartmentLattice_iff :
    (graph O K V).Adj (LatticeClass.mk (b.apartmentLattice (O := O) π a))
      (LatticeClass.mk (b.apartmentLattice (O := O) π c)) ↔
      ∃ n : ℤ, (∀ i, n ≤ c i - a i ∧ c i - a i ≤ n + 1) ∧
        (∃ i, c i - a i = n) ∧ (∃ i, c i - a i = n + 1) := by
  let _ := Fintype.ofFinite ι
  rw [graph_adj_mk_iff_latticeElementaryDivisors,
    latticeElementaryDivisors_apartmentLattice ht hπ]
  simp only [Multiset.mem_map, Finset.mem_univ_val, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

end Module.Basis
