/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Geometry.Variational.PolynomialJet.NoetherFirst
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.LinearAlgebra.Matrix.Symmetric.SumSwap

/-!
# The Maxwell Lagrangian on polynomial jets

The fields are labelled by `ι ⊕ β`: the components `A_ν` of an electromagnetic potential are the
fields labelled by `Sum.inl ν`, one for each base direction `ν : ι`, and the labels `Sum.inr b`
are further fields (matter fields, or gauge parameters in the joint-jet formulation). The
*field strength* (`PolynomialJet.fieldStrength`) is

`F_μν = D_μ A_ν - D_ν A_μ`.

For a symmetric matrix `g`, the inverse metric, the field strength with raised indices is
`F^μν = ∑_(a,b) g^μa g^νb F_ab` (`PolynomialJet.raisedFieldStrength`), and the *Maxwell
Lagrangian* is

`L = -¼ ∑_(μ,ν) F_μν F^μν`

(`PolynomialJet.maxwellLagrangian`). Its Euler expression in the direction of `A_ν` is

`E^ν = ∑_μ D_μ F^μν`

(`PolynomialJet.euler_inl_maxwellLagrangian`), with an upper index because the Euler expression is
dual to the variation of the potential; for Minkowski space this is the flat Maxwell operator
`E^ν = ∂_μ F^μν`. Its components in the other field directions vanish.

The variation of `L` along any characteristic `Q` is `pr Q (L) = -∑_(μ,ν) F^μν D_μ Q_ν`, which
gives the first variation formula with the explicit boundary term `Θ^μ = -∑_ν F^μν Q_ν`
(`PolynomialJet.maxwellBoundaryTerm`). The gauge transformation `δA_μ = D_μ ε`
(`PolynomialJet.maxwellGauge`), for an arbitrary jet expression `ε`, leaves `F` and hence `L`
invariant. Two consequences follow:

* the **Noether identity** `∑_ν D_ν E^ν = 0`, which holds for every density in
  `PolynomialJet.fieldStrengthAlgebra` by the product rule and commuting total derivatives,
  even when the matrix in the Maxwell Lagrangian is not symmetric;
* the **Maxwell superpotential**: the gauge current is `Θ^μ = ∑_ν D_ν (ε F^νμ) - ε E^μ`, the
  superpotential current of `U^νμ = ε F^νμ` up to a term vanishing on solutions of the field
  equations, and by Noether's first theorem its total divergence is `-∑_μ D_μ ε E^μ`.

## Main definitions

* `TauCeti.PolynomialJet.fieldStrength`: the field strength `F_μν`.
* `TauCeti.PolynomialJet.raisedFieldStrength`: the field strength with raised indices `F^μν`.
* `TauCeti.PolynomialJet.maxwellLagrangian`: the Maxwell Lagrangian `-¼ F_μν F^μν`.
* `TauCeti.PolynomialJet.maxwellBoundaryTerm`: the boundary term `-F^μν Q_ν` of its first
  variation.
* `TauCeti.PolynomialJet.maxwellGauge`: the gauge characteristic `δA_μ = D_μ ε`.

## Main results

* `PolynomialJet.euler_inl_maxwellLagrangian`, `PolynomialJet.euler_inr_maxwellLagrangian`: the
  Maxwell equations `E^ν = ∑_μ D_μ F^μν`.
* `PolynomialJet.evolutionaryDeriv_maxwellLagrangian`: the first variation formula
  `pr Q (L) = ∑ₐ Qᵃ E_a(L) + ∑_μ D_μ Θ^μ`.
* `PolynomialJet.evolutionaryDeriv_maxwellGauge_maxwellLagrangian`: gauge invariance.
* `PolynomialJet.sum_totalDeriv_euler_maxwellLagrangian`: the Noether identity
  `∑_ν D_ν E^ν = 0`.
* `PolynomialJet.maxwellBoundaryTerm_maxwellGauge`: the gauge current is the current of the
  superpotential `ε F^νμ` minus `ε E^μ`.
* `PolynomialJet.totalDivergence_maxwellBoundaryTerm_maxwellGauge`: its total divergence is
  `-∑_μ D_μ ε E^μ`.

These are identities of polynomial jet expressions over a commutative ring in which `2` is
invertible, for any finite set of base directions. The explicit formula for the Euler
expression uses symmetry of `g`. No metric nondegeneracy, smooth bundle or integral is involved.

## References

* G. Barnich, F. Brandt, M. Henneaux, *Local BRST cohomology in gauge theories*, Phys. Rep. 338
  (2000), arXiv:hep-th/0002245, §6.6, for the gauge current of free electrodynamics and its
  superpotential.
* P. J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed. (1993), §5.3, for
  the Noether identity of the Maxwell equations.
-/

public section

namespace TauCeti

namespace PolynomialJet

open MvPolynomial

noncomputable section

variable {R ι β : Type*} [CommRing R]

/-! ### The field strength -/

/-- The field strength `F_μν = D_μ A_ν - D_ν A_μ = A_(ν, e_μ) - A_(μ, e_ν)` of the potential whose
components `A_ν` are the fields labelled by `Sum.inl ν`. -/
def fieldStrength (μ ν : ι) : PolynomialJet R ι (ι ⊕ β) :=
  X (Sum.inr (Sum.inl ν, Finsupp.single μ 1)) - X (Sum.inr (Sum.inl μ, Finsupp.single ν 1))

theorem fieldStrength_def (μ ν : ι) :
    (fieldStrength μ ν : PolynomialJet R ι (ι ⊕ β)) =
      X (Sum.inr (Sum.inl ν, Finsupp.single μ 1)) - X (Sum.inr (Sum.inl μ, Finsupp.single ν 1)) :=
  (rfl)

/-- The field strength is the antisymmetrized total derivative of the potential. -/
theorem fieldStrength_eq_sub_totalDeriv (μ ν : ι) :
    (fieldStrength μ ν : PolynomialJet R ι (ι ⊕ β)) =
      totalDeriv μ (X (Sum.inr (Sum.inl ν, 0))) - totalDeriv ν (X (Sum.inr (Sum.inl μ, 0))) := by
  simp [fieldStrength_def]

theorem fieldStrength_swap (μ ν : ι) :
    (fieldStrength ν μ : PolynomialJet R ι (ι ⊕ β)) = -fieldStrength μ ν :=
  (neg_sub _ _).symm

@[simp]
theorem fieldStrength_self (μ : ι) : (fieldStrength μ μ : PolynomialJet R ι (ι ⊕ β)) = 0 :=
  sub_self _

/-! ### The gauge characteristic -/

/-- The characteristic `δA_μ = D_μ ε` of the gauge transformation with parameter `ε`, which leaves
the fields labelled by `β` unchanged. The parameter is an arbitrary jet expression: a function of
the base coordinates or, in the joint-jet formulation, a field labelled by `β`. -/
def maxwellGauge (ε : PolynomialJet R ι (ι ⊕ β)) : ι ⊕ β → PolynomialJet R ι (ι ⊕ β) :=
  Sum.elim (fun μ ↦ totalDeriv μ ε) 0

@[simp]
theorem maxwellGauge_inl (ε : PolynomialJet R ι (ι ⊕ β)) (μ : ι) :
    maxwellGauge ε (Sum.inl μ) = totalDeriv μ ε :=
  (rfl)

@[simp]
theorem maxwellGauge_inr (ε : PolynomialJet R ι (ι ⊕ β)) (b : β) :
    maxwellGauge ε (Sum.inr b) = 0 :=
  (rfl)

/-- Polynomials in the base variables and the components of the field strength. -/
def fieldStrengthAlgebra (R ι β : Type*) [CommRing R] : Subalgebra R (PolynomialJet R ι (ι ⊕ β)) :=
  Algebra.adjoin R (Set.range (fun i ↦ X (.inl i)) ∪
    Set.range (fun j : ι × ι ↦ fieldStrength j.1 j.2))

theorem fieldStrengthAlgebra_def :
    fieldStrengthAlgebra R ι β = Algebra.adjoin R (Set.range (fun i ↦ X (.inl i)) ∪
      Set.range (fun j : ι × ι ↦ fieldStrength j.1 j.2)) :=
  (rfl)

theorem X_base_mem_fieldStrengthAlgebra (i : ι) :
    X (.inl i) ∈ fieldStrengthAlgebra R ι β :=
  Algebra.subset_adjoin (.inl ⟨i, rfl⟩)

theorem fieldStrength_mem_fieldStrengthAlgebra (μ ν : ι) :
    fieldStrength μ ν ∈ fieldStrengthAlgebra R ι β :=
  Algebra.subset_adjoin (.inr ⟨(μ, ν), rfl⟩)

/-- A subalgebra contains all electromagnetic densities exactly when it contains
the base variables and every field-strength component. -/
theorem fieldStrengthAlgebra_le_iff {S : Subalgebra R (PolynomialJet R ι (ι ⊕ β))} :
    fieldStrengthAlgebra R ι β ≤ S ↔
      (∀ i : ι, X (.inl i) ∈ S) ∧ ∀ μ ν : ι, fieldStrength μ ν ∈ S := by
  refine ⟨fun h ↦ ⟨fun i ↦ h (X_base_mem_fieldStrengthAlgebra i),
    fun μ ν ↦ h (fieldStrength_mem_fieldStrengthAlgebra μ ν)⟩, ?_⟩
  rintro ⟨hX, hF⟩
  rw [fieldStrengthAlgebra, Algebra.adjoin_le_iff]
  rintro _ (⟨i, rfl⟩ | ⟨⟨μ, ν⟩, rfl⟩)
  · exact hX i
  · exact hF μ ν

/-- The electromagnetic algebra uses only first jets. -/
theorem fieldStrengthAlgebra_le_stage_one :
    fieldStrengthAlgebra R ι β ≤ stage R ι (ι ⊕ β) 1 := by
  refine fieldStrengthAlgebra_le_iff.mpr ⟨fun i ↦ X_base_mem_stage _ _, fun μ ν ↦ ?_⟩
  rw [fieldStrength_def]
  exact sub_mem (X_field_mem_stage _ _ _ (by simp)) (X_field_mem_stage _ _ _ (by simp))

/-! ### Variations and transposed linearizations of the field strength -/

variable [Fintype ι]

/-- The variation of the field strength along a characteristic `Q` is
`pr Q (F_μν) = D_μ Q_ν - D_ν Q_μ`, where `Q_ν` is the component of `Q` on the potential `A_ν`. -/
theorem evolutionaryDeriv_fieldStrength (Q : ι ⊕ β → PolynomialJet R ι (ι ⊕ β)) (μ ν : ι) :
    evolutionaryDeriv Q (fieldStrength μ ν) =
      totalDeriv μ (Q (Sum.inl ν)) - totalDeriv ν (Q (Sum.inl μ)) := by
  simp [fieldStrength_def, iteratedTotalDeriv_single]

/-- The transposed linearization of the field strength in the direction of the potential `A_κ`:
`ℓ_(F_μν)ᵗ(h)_κ = δ_κμ D_ν h - δ_κν D_μ h`. -/
theorem linearizationTranspose_fieldStrength_inl [DecidableEq ι] (μ ν κ : ι)
    (h : PolynomialJet R ι (ι ⊕ β)) :
    linearizationTranspose (fieldStrength μ ν) (Sum.inl κ) h =
      (if κ = μ then totalDeriv ν h else 0) - (if κ = ν then totalDeriv μ h else 0) := by
  simp only [fieldStrength_def, linearizationTranspose_sub, LinearMap.sub_apply,
    linearizationTranspose_X_field, Sum.inl.injEq, Finsupp.degree_single, pow_one,
    iteratedTotalDeriv_single, neg_one_smul]
  split_ifs <;> simp [sub_eq_add_neg, add_comm]

/-- The field strength does not involve the fields labelled by `β`. -/
@[simp]
theorem linearizationTranspose_fieldStrength_inr (μ ν : ι) (b : β)
    (h : PolynomialJet R ι (ι ⊕ β)) :
    linearizationTranspose (fieldStrength μ ν) (Sum.inr b) h = 0 := by
  simp [fieldStrength_def, linearizationTranspose_sub, linearizationTranspose_X_field]

/-! ### Raising the indices -/

/-- The field strength with both indices raised by a matrix `g`,
`F^μν = ∑_(a,b) g^μa g^νb F_ab`. For `g` the inverse metric it is the contravariant field
strength. -/
def raisedFieldStrength (g : Matrix ι ι R) (μ ν : ι) : PolynomialJet R ι (ι ⊕ β) :=
  ∑ a, ∑ b, (g μ a * g ν b) • fieldStrength a b

theorem raisedFieldStrength_def (g : Matrix ι ι R) (μ ν : ι) :
    (raisedFieldStrength g μ ν : PolynomialJet R ι (ι ⊕ β)) =
      ∑ a, ∑ b, (g μ a * g ν b) • fieldStrength a b :=
  (rfl)

theorem raisedFieldStrength_swap (g : Matrix ι ι R) (μ ν : ι) :
    (raisedFieldStrength g ν μ : PolynomialJet R ι (ι ⊕ β)) = -raisedFieldStrength g μ ν := by
  rw [raisedFieldStrength_def, raisedFieldStrength_def, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [fieldStrength_swap, smul_neg, mul_comm]

@[simp]
theorem raisedFieldStrength_self (g : Matrix ι ι R) (μ : ι) :
    (raisedFieldStrength g μ μ : PolynomialJet R ι (ι ⊕ β)) = 0 :=
  Finset.sum_sum_eq_zero_of_diag _ (fun a _ ↦ by simp) fun a _ b _ _ ↦ by
    rw [fieldStrength_swap b a, smul_neg, mul_comm (g μ b), neg_add_cancel]

/-- Exchanging the indices of `F^μν` in a sum of total derivatives over one of them changes its
sign. -/
private theorem sum_totalDeriv_raisedFieldStrength_swap (g : Matrix ι ι R) (μ : ι) :
    ∑ ν, totalDeriv ν (raisedFieldStrength g μ ν : PolynomialJet R ι (ι ⊕ β)) =
      -∑ ν, totalDeriv ν (raisedFieldStrength g ν μ) := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [raisedFieldStrength_swap g ν μ, map_neg]

/-- Exchanging the indices of `F^μν` in a weighted sum over one of them changes its sign. -/
private theorem sum_raisedFieldStrength_mul_swap (g : Matrix ι ι R)
    (f : ι → PolynomialJet R ι (ι ⊕ β)) (μ : ι) :
    ∑ ν, raisedFieldStrength g ν μ * f ν = -∑ ν, raisedFieldStrength g μ ν * f ν := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [raisedFieldStrength_swap g μ ν, neg_mul]

/-! ### The Maxwell Lagrangian -/

/-- The Maxwell Lagrangian `L = -¼ ∑_(μ,ν) F_μν F^μν`, for the inverse metric `g`. -/
def maxwellLagrangian [Invertible (2 : R)] (g : Matrix ι ι R) : PolynomialJet R ι (ι ⊕ β) :=
  -(⅟2 * ⅟2 : R) • ∑ μ, ∑ ν, fieldStrength μ ν * raisedFieldStrength g μ ν

theorem maxwellLagrangian_def [Invertible (2 : R)] (g : Matrix ι ι R) :
    (maxwellLagrangian g : PolynomialJet R ι (ι ⊕ β)) =
      -(⅟2 * ⅟2 : R) • ∑ μ, ∑ ν, fieldStrength μ ν * raisedFieldStrength g μ ν :=
  (rfl)

/-- **The Maxwell equations**. For symmetric `g`, the Euler expression of the Maxwell Lagrangian
in the direction of the potential `A_ν` is `E^ν = ∑_μ D_μ F^μν`. -/
theorem euler_inl_maxwellLagrangian [Invertible (2 : R)] {g : Matrix ι ι R} (hg : g.IsSymm)
    (ν : ι) :
    euler (Sum.inl ν) (maxwellLagrangian (β := β) g) =
      ∑ μ, totalDeriv μ (raisedFieldStrength g μ ν) := by
  classical
  -- both factors of `F_μν F^μν` contribute the same term, by the symmetry of `g`
  have h2 : euler (Sum.inl ν)
      (∑ μ, ∑ κ, fieldStrength μ κ * raisedFieldStrength g μ κ : PolynomialJet R ι (ι ⊕ β)) =
      (2 : R) • ∑ μ, ∑ κ,
        linearizationTranspose (fieldStrength μ κ) (Sum.inl ν) (raisedFieldStrength g μ κ) := by
    simp only [raisedFieldStrength_def, Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
      euler_mul, smul_add, Finset.sum_add_distrib, hg.sum_sum_sum_sum_mul_smul_swap
        fun a b μ κ ↦ linearizationTranspose (fieldStrength a b) (Sum.inl ν) (fieldStrength μ κ)]
    rw [two_smul]
  -- the transposed linearizations of the field strength give `-2 ∑_μ D_μ F^μν`
  have hl : ∑ μ, ∑ κ,
      linearizationTranspose (fieldStrength μ κ) (Sum.inl ν) (raisedFieldStrength g μ κ) =
      -((2 : R) • ∑ μ, totalDeriv μ (raisedFieldStrength (β := β) g μ ν)) := by
    simp only [linearizationTranspose_fieldStrength_inl, Finset.sum_sub_distrib,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [sum_totalDeriv_raisedFieldStrength_swap g ν, two_smul]
    abel
  rw [maxwellLagrangian_def, map_smul, h2, hl]
  simp [smul_smul, ← mul_assoc]

/-- The components of the Euler expression of the Maxwell Lagrangian in the directions of the
fields labelled by `β` vanish. -/
@[simp]
theorem euler_inr_maxwellLagrangian [Invertible (2 : R)] (g : Matrix ι ι R) (b : β) :
    euler (Sum.inr b) (maxwellLagrangian (β := β) g) = 0 := by
  simp [maxwellLagrangian_def, raisedFieldStrength_def, Finset.mul_sum, euler_mul]

/-- Only the potential contributes to the pairing of a characteristic with the Euler expression of
the Maxwell Lagrangian. -/
private theorem finsum_mul_euler_maxwellLagrangian [Invertible (2 : R)] (g : Matrix ι ι R)
    (Q : ι ⊕ β → PolynomialJet R ι (ι ⊕ β)) :
    ∑ᶠ a, Q a * euler a (maxwellLagrangian g) =
      ∑ ν, Q (Sum.inl ν) * euler (Sum.inl ν) (maxwellLagrangian (β := β) g) := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.map Function.Embedding.inl),
    Finset.sum_map]
  · simp only [Function.Embedding.inl_apply]
  · rintro (ν | b) h
    · simp
    · simp at h

/-! ### The first variation -/

/-- The boundary term `Θ^μ = -∑_ν F^μν Q_ν` of the first variation of the Maxwell Lagrangian along
a characteristic `Q` (`PolynomialJet.evolutionaryDeriv_maxwellLagrangian`). -/
def maxwellBoundaryTerm (g : Matrix ι ι R) (Q : ι ⊕ β → PolynomialJet R ι (ι ⊕ β)) :
    ι →₀ PolynomialJet R ι (ι ⊕ β) :=
  Finsupp.equivFunOnFinite.symm fun μ ↦ -∑ ν, raisedFieldStrength g μ ν * Q (Sum.inl ν)

@[simp]
theorem maxwellBoundaryTerm_apply (g : Matrix ι ι R) (Q : ι ⊕ β → PolynomialJet R ι (ι ⊕ β))
    (μ : ι) : maxwellBoundaryTerm g Q μ = -∑ ν, raisedFieldStrength g μ ν * Q (Sum.inl ν) :=
  (rfl)

/-- The variation of the Maxwell Lagrangian along a characteristic `Q` is
`pr Q (L) = -∑_(μ,ν) F^μν D_μ Q_ν`. -/
theorem evolutionaryDeriv_maxwellLagrangian_eq_neg_sum [Invertible (2 : R)] {g : Matrix ι ι R}
    (hg : g.IsSymm) (Q : ι ⊕ β → PolynomialJet R ι (ι ⊕ β)) :
    evolutionaryDeriv Q (maxwellLagrangian g) =
      -∑ μ, ∑ ν, raisedFieldStrength g μ ν * totalDeriv μ (Q (Sum.inl ν)) := by
  -- both factors of `F_μν F^μν` contribute the same term, by the symmetry of `g`
  have h2 : evolutionaryDeriv Q
      (∑ μ, ∑ ν, fieldStrength μ ν * raisedFieldStrength g μ ν : PolynomialJet R ι (ι ⊕ β)) =
      (2 : R) • ∑ μ, ∑ ν, raisedFieldStrength g μ ν * evolutionaryDeriv Q (fieldStrength μ ν) := by
    simp only [raisedFieldStrength_def, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc, map_sum, Derivation.map_smul, Derivation.leibniz, smul_eq_mul, smul_add,
      Finset.sum_add_distrib, hg.sum_sum_sum_sum_mul_smul_swap
        fun a b μ ν ↦ fieldStrength μ ν * evolutionaryDeriv Q (fieldStrength a b)]
    rw [two_smul]
  -- the two terms of `pr Q (F_μν)` agree after exchanging `μ` and `ν`
  have hs : ∑ μ, ∑ ν, raisedFieldStrength g μ ν * totalDeriv ν (Q (Sum.inl μ)) =
      -∑ μ, ∑ ν, raisedFieldStrength g μ ν * totalDeriv μ (Q (Sum.inl ν)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ sum_raisedFieldStrength_mul_swap g _ ν
  rw [maxwellLagrangian_def, Derivation.map_smul, h2]
  simp only [evolutionaryDeriv_fieldStrength, mul_sub, Finset.sum_sub_distrib]
  rw [hs, sub_neg_eq_add, ← two_smul R]
  simp [smul_smul, ← mul_assoc]

/-- **The first variation formula** for the Maxwell Lagrangian: for symmetric `g` and every
characteristic `Q`, `pr Q (L) = ∑ₐ Qᵃ E_a(L) + ∑_μ D_μ Θ^μ` with the boundary term
`Θ^μ = -∑_ν F^μν Q_ν`. -/
theorem evolutionaryDeriv_maxwellLagrangian [Invertible (2 : R)] {g : Matrix ι ι R}
    (hg : g.IsSymm) (Q : ι ⊕ β → PolynomialJet R ι (ι ⊕ β)) :
    evolutionaryDeriv Q (maxwellLagrangian g) =
      ∑ᶠ a, Q a * euler a (maxwellLagrangian g) +
        totalDivergence R ι (ι ⊕ β) (maxwellBoundaryTerm g Q) := by
  have hA : ∑ ν, Q (Sum.inl ν) * ∑ μ, totalDeriv μ (raisedFieldStrength g μ ν) =
      ∑ μ, ∑ ν, Q (Sum.inl ν) * totalDeriv μ (raisedFieldStrength (β := β) g μ ν) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rw [finsum_mul_euler_maxwellLagrangian, evolutionaryDeriv_maxwellLagrangian_eq_neg_sum hg,
    totalDivergence_eq_sum]
  simp only [euler_inl_maxwellLagrangian hg, hA, maxwellBoundaryTerm_apply, map_neg, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, neg_add, Finset.sum_neg_distrib]
  abel

/-! ### Gauge invariance -/

/-- The field strength is gauge invariant. -/
@[simp]
theorem evolutionaryDeriv_maxwellGauge_fieldStrength (ε : PolynomialJet R ι (ι ⊕ β))
    (μ ν : ι) : evolutionaryDeriv (maxwellGauge ε) (fieldStrength μ ν) = 0 := by
  rw [evolutionaryDeriv_fieldStrength, maxwellGauge_inl, maxwellGauge_inl, totalDeriv_comm,
    sub_self]

@[simp]
theorem evolutionaryDeriv_maxwellGauge_raisedFieldStrength (g : Matrix ι ι R)
    (ε : PolynomialJet R ι (ι ⊕ β)) (μ ν : ι) :
    evolutionaryDeriv (maxwellGauge ε) (raisedFieldStrength g μ ν) = 0 := by
  simp [raisedFieldStrength_def]

/-- **Gauge invariance** of the Maxwell Lagrangian: `pr Q (L) = 0` for `Q_μ = D_μ ε`. -/
@[simp]
theorem evolutionaryDeriv_maxwellGauge_maxwellLagrangian [Invertible (2 : R)]
    (g : Matrix ι ι R) (ε : PolynomialJet R ι (ι ⊕ β)) :
    evolutionaryDeriv (maxwellGauge ε) (maxwellLagrangian g) = 0 := by
  simp [maxwellLagrangian_def]

open Finset in
/-- The transposed linearization of a polynomial in field strengths and base variables
is divergence-free for every input. -/
theorem sum_totalDeriv_linearizationTranspose {L : PolynomialJet R ι (ι ⊕ β)}
    (hL : L ∈ fieldStrengthAlgebra R ι β) (u : PolynomialJet R ι (ι ⊕ β)) :
    ∑ i, totalDeriv i (linearizationTranspose L (.inl i) u) = 0 := by
  classical
  rw [fieldStrengthAlgebra] at hL
  induction hL using Algebra.adjoin_induction generalizing u with
  | mem l hl =>
    obtain ⟨i, rfl⟩ | ⟨⟨μ, ν⟩, rfl⟩ := hl
    · simp
    · simp only [linearizationTranspose_fieldStrength_inl, map_sub, apply_ite (totalDeriv _),
        map_zero, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
      exact sub_eq_zero.mpr (totalDeriv_comm μ ν u)
  | algebraMap r => simp [algebraMap_eq]
  | add l m _ _ hl hm =>
    simp only [linearizationTranspose_add, LinearMap.add_apply, map_add, sum_add_distrib,
      hl, hm, zero_add]
  | mul l m _ _ hl hm =>
    simp only [linearizationTranspose_mul, map_add, sum_add_distrib, hl, hm, zero_add]

/-- The Maxwell Lagrangian is a polynomial in the field strengths. The matrix `g`
need not be symmetric. -/
theorem maxwellLagrangian_mem_fieldStrengthAlgebra
    [Invertible (2 : R)] (g : Matrix ι ι R) :
    maxwellLagrangian g ∈ fieldStrengthAlgebra R ι β := by
  rw [maxwellLagrangian_def]
  refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun μ _ ↦
    Subalgebra.sum_mem _ fun ν _ ↦ mul_mem (fieldStrength_mem_fieldStrengthAlgebra μ ν) ?_) _
  rw [raisedFieldStrength_def]
  exact Subalgebra.sum_mem _ fun a _ ↦ Subalgebra.sum_mem _ fun b _ ↦
    Subalgebra.smul_mem _ (fieldStrength_mem_fieldStrengthAlgebra a b) _

/-- The Noether identity for the Maxwell Lagrangian holds for an arbitrary matrix.
At input one the transposed linearization is the Euler expression. -/
theorem sum_totalDeriv_euler_maxwellLagrangian [Invertible (2 : R)] (g : Matrix ι ι R) :
    ∑ ν, totalDeriv ν (euler (Sum.inl ν) (maxwellLagrangian (β := β) g)) = 0 := by
  simpa using sum_totalDeriv_linearizationTranspose
    (maxwellLagrangian_mem_fieldStrengthAlgebra (β := β) g) 1

/-! ### The gauge current and its superpotential -/

/-- **The Maxwell superpotential**. Along the gauge characteristic `δA_μ = D_μ ε` the boundary term
of the first variation is the current of the alternating superpotential `U^νμ = ε F^νμ` minus
`ε E^μ`:

`Θ^μ = ∑_ν D_ν (ε F^νμ) - ε E^μ`.

On solutions of the Maxwell equations the gauge current is the current of a superpotential. -/
theorem maxwellBoundaryTerm_maxwellGauge [Invertible (2 : R)] {g : Matrix ι ι R}
    (hg : g.IsSymm) (ε : PolynomialJet R ι (ι ⊕ β)) (μ : ι) :
    maxwellBoundaryTerm g (maxwellGauge ε) μ =
      superpotentialCurrent (fun ν κ ↦ ε * raisedFieldStrength g ν κ) μ -
        ε * euler (Sum.inl μ) (maxwellLagrangian (β := β) g) := by
  simp only [maxwellBoundaryTerm_apply, maxwellGauge_inl, superpotentialCurrent_apply,
    euler_inl_maxwellLagrangian hg, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib,
    Finset.mul_sum, add_sub_cancel_left]
  exact (sum_raisedFieldStrength_mul_swap g _ μ).symm

/-- **Conservation of the gauge current**. By Noether's first theorem the boundary term of the
gauge variation has total divergence `-∑_μ D_μ ε E^μ`, which vanishes on solutions of the Maxwell
equations. -/
theorem totalDivergence_maxwellBoundaryTerm_maxwellGauge [Invertible (2 : R)]
    {g : Matrix ι ι R} (hg : g.IsSymm) (ε : PolynomialJet R ι (ι ⊕ β)) :
    totalDivergence R ι (ι ⊕ β) (maxwellBoundaryTerm g (maxwellGauge ε)) =
      -∑ μ, totalDeriv μ ε * euler (Sum.inl μ) (maxwellLagrangian (β := β) g) := by
  have h := totalDivergence_sub_eq_neg_finsum_mul_euler
    (evolutionaryDeriv_maxwellLagrangian hg (maxwellGauge ε)) (K := 0)
    (by rw [evolutionaryDeriv_maxwellGauge_maxwellLagrangian, map_zero])
  rwa [sub_zero, finsum_mul_euler_maxwellLagrangian] at h

end

end PolynomialJet

end TauCeti
