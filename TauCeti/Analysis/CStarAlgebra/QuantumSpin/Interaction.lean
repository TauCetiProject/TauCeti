/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.GibbsState
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Interactions of quantum spin systems and their finite-volume theory

An *interaction* `Φ` of a quantum spin system assigns to every finite region `X` of the site set
`L` a self-adjoint observable `Φ X` of the local algebra `A_X`, the energy of the sites of `X`
interacting with each other, `QuantumSpin.Interaction`. The empty region carries no energy.

The *local Hamiltonian* of a finite region `Λ` is the total energy of the interactions inside it,
`H_Φ(Λ) = ∑_{X ⊆ Λ} Φ X`, each term included into `A_Λ`,
`QuantumSpin.Interaction.localHamiltonian`. It is self-adjoint. For `Λ ⊆ Λ'` it splits as the
inclusion of `H_Φ(Λ)` plus the interactions of `Λ'` that leave `Λ`,
`QuantumSpin.Interaction.localHamiltonian_eq_inclusion_add`. Only interactions meeting the
support of an observable fail to commute with it, so the commutator `[H_Φ(Λ'), a]` with an
observable `a` of `A_Λ` is the sum of the commutators `[Φ X, a]` over the regions `X ⊆ Λ'` that
meet `Λ`, `QuantumSpin.Interaction.localHamiltonian_mul_inclusion_sub_inclusion_mul`. For
disjoint regions `Λ₁` and `Λ₂`, the local Hamiltonian of `Λ₁ ∪ Λ₂` is the sum of those of `Λ₁` and
`Λ₂` and of the interactions of the subregions contained in neither,
`QuantumSpin.Interaction.localHamiltonian_union`. Interactions also carry pointwise
`AddCommMonoid`, `AddCommGroup`, and `Module k` structures for scalars `k` with trivial star
(`[TrivialStar k]`, e.g., `k = ℝ` when `R = ℂ`, since a non-self-adjoint scalar multiple of a
Hermitian term need not be Hermitian), together with restriction
`QuantumSpin.Interaction.restrict` to a subregion, compatible with `localHamiltonian` and
continuity (`QuantumSpin.Interaction.continuous_restrict_apply`,
`QuantumSpin.Interaction.continuous_localHamiltonian`). Over `ℂ` the operator norm of
`H_Φ(Λ)` is at most `∑_{X ⊆ Λ} ‖Φ X‖`, `QuantumSpin.Interaction.norm_localHamiltonian_le`, and
that of `H_Φ(Λ) - H_Ψ(Λ)` at most `∑_{X ⊆ Λ} ‖Φ X - Ψ X‖`,
`QuantumSpin.Interaction.norm_localHamiltonian_sub_le`.

Over `ℂ` the local Hamiltonian generates the *local dynamics*
`τ^Λ_t a = exp (it H_Φ(Λ)) a exp (-it H_Φ(Λ))` on `A_Λ`,
`QuantumSpin.Interaction.localDynamics`. Its generator is the finite-volume local derivation:
on an observable `a` localized in `Λ ⊆ Λ'`, the generator of `τ^Λ'` is
`i ∑_{X ⊆ Λ', X ∩ Λ ≠ ∅} [Φ X, a]`,
`QuantumSpin.Interaction.generator_localDynamics_inclusion`. At inverse temperature `β` the
*finite-volume Gibbs state* `Tr (exp (-β H_Φ(Λ)) ·) / Tr (exp (-β H_Φ(Λ)))` is the unique β-KMS
state of `τ^Λ`, `QuantumSpin.Interaction.isKMSState_localDynamics_iff`.

The finite-volume Gibbs state of `Λ` extends to every larger region `Λ'` by the normalized trace
on the sites of `Λ'` outside `Λ`: it is the Gibbs state composed with the normalized partial trace
`A_Λ' → A_Λ`, `QuantumSpin.Interaction.gibbsExtension`. These extensions restrict to the Gibbs
state of `Λ` and are compatible with the inclusions between larger regions,
`QuantumSpin.Interaction.gibbsExtension_inclusion_of_subset`: this is the consistency a family
of states of the local algebras needs to define a state of their inductive limit. The extension to
`Λ'` is the Gibbs state of the included Hamiltonian `H_Φ(Λ) ⊗ 1`,
`QuantumSpin.Interaction.gibbsExtension_eq_gibbsState`, and hence the unique β-KMS state of the
dynamics this Hamiltonian generates on `A_Λ'`,
`QuantumSpin.Interaction.isKMSState_iff_eq_gibbsExtension`. This rests on a fact about any
Hermitian matrix `K` of `A_Λ`: the inclusion commutes with the exponential,
`QuantumSpin.exp_inclusion`, so the Gibbs state of `K` evaluated on the normalized partial trace
is the Gibbs state of `K ⊗ 1`, `QuantumSpin.gibbsState_expectation`.

## References

Bratteli–Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, second edition,
Section 6.2.1, for interactions, local Hamiltonians and local dynamics, and Section 6.2.2 for
finite-volume Gibbs states and their extension by the trace state.
-/

public section

noncomputable section

open Matrix Complex NormedSpace
open TauCeti CStarAction
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TauCeti.QuantumSpin

/-- An **interaction** of a quantum spin system with sites `L` and single-site basis states `S`:
a Hermitian observable `Φ X` of the local algebra of every finite region `X`, the energy of the
sites of `X` interacting with each other, with no energy on the empty region. -/
structure Interaction (R L S : Type*) [Zero R] [Star R] where
  /-- The observable `Φ X` of the local algebra of the region `X`. -/
  toFun : (X : Finset L) → Matrix (X → S) (X → S) R
  /-- Each observable `Φ X` is Hermitian. -/
  isHermitian' (X : Finset L) : (toFun X).IsHermitian
  /-- The empty region carries no energy. -/
  apply_empty' : toFun ∅ = 0

namespace Interaction

section

variable {R L S : Type*}

section Basic

variable [Zero R] [Star R]

instance : DFunLike (Interaction R L S) (Finset L) fun X => Matrix (X → S) (X → S) R where
  coe := toFun
  coe_injective Φ Ψ h := by
    cases Φ
    cases Ψ
    congr

@[simp]
theorem toFun_eq_coe (Φ : Interaction R L S) : Φ.toFun = Φ :=
  (rfl)

@[simp]
theorem coe_mk (f : (X : Finset L) → Matrix (X → S) (X → S) R) (hf : ∀ X, (f X).IsHermitian)
    (h₀ : f ∅ = 0) : ⇑(Interaction.mk f hf h₀) = f :=
  (rfl)

@[ext]
theorem ext {Φ Ψ : Interaction R L S} (h : ∀ X, Φ X = Ψ X) : Φ = Ψ :=
  DFunLike.ext Φ Ψ h

/-- The observables of an interaction are Hermitian. -/
theorem isHermitian (Φ : Interaction R L S) (X : Finset L) : (Φ X).IsHermitian :=
  Φ.isHermitian' X

/-- An interaction carries no energy on the empty region. -/
@[simp]
theorem apply_empty (Φ : Interaction R L S) : Φ ∅ = 0 :=
  Φ.apply_empty'

end Basic

section Algebra

variable {k : Type*}

instance [AddCommMonoid R] [StarAddMonoid R] : Zero (Interaction R L S) :=
  ⟨⟨fun _ => 0, fun _ => isHermitian_zero, rfl⟩⟩

instance [AddCommMonoid R] [StarAddMonoid R] : IsZeroApply (Interaction R L S) where

instance [AddCommMonoid R] [StarAddMonoid R] : Add (Interaction R L S) :=
  ⟨fun Φ Ψ => ⟨fun X => Φ X + Ψ X, fun X => (Φ.isHermitian X).add (Ψ.isHermitian X), by simp⟩⟩

instance [AddCommMonoid R] [StarAddMonoid R] : IsAddApply (Interaction R L S) where

instance [AddCommGroup R] [StarAddMonoid R] : Neg (Interaction R L S) :=
  ⟨fun Φ => ⟨fun X => -Φ X, fun X => (Φ.isHermitian X).neg, by simp⟩⟩

instance [AddCommGroup R] [StarAddMonoid R] : IsNegApply (Interaction R L S) where

instance [AddCommGroup R] [StarAddMonoid R] : Sub (Interaction R L S) :=
  ⟨fun Φ Ψ => ⟨fun X => Φ X - Ψ X, fun X => (Φ.isHermitian X).sub (Ψ.isHermitian X), by simp⟩⟩

instance [AddCommGroup R] [StarAddMonoid R] : IsSubApply (Interaction R L S) where

instance [Zero R] [Star R] [Star k] [TrivialStar k] [SMulZeroClass k R] [StarModule k R] :
    SMul k (Interaction R L S) :=
  ⟨fun c Φ => ⟨fun X => c • Φ X, fun X => (Φ.isHermitian X).smul (IsSelfAdjoint.all c), by
    ext σ τ; simp⟩⟩

instance [Zero R] [Star R] [Star k] [TrivialStar k] [SMulZeroClass k R] [StarModule k R] :
    IsSMulApply k (Interaction R L S) where

instance [AddCommMonoid R] [StarAddMonoid R] : AddCommMonoid (Interaction R L S) :=
  fast_instance% FunLike.addCommMonoid

instance [AddCommGroup R] [StarAddMonoid R] : AddCommGroup (Interaction R L S) :=
  fast_instance% FunLike.addCommGroup

/-- Interactions form a module over scalars `k` with trivial star (`[TrivialStar k]`, e.g., `ℝ`
when `R = ℂ`), since a non-self-adjoint scalar multiple of a Hermitian term need not be
Hermitian. -/
instance [Semiring k] [Star k] [TrivialStar k] [AddCommMonoid R] [StarAddMonoid R]
    [Module k R] [StarModule k R] : Module k (Interaction R L S) :=
  fast_instance% FunLike.module

/-- The **restriction** of an interaction `Φ` to a region `Λ₀`: it keeps terms supported in
subregions of `Λ₀` and sets all other terms to `0`. -/
def restrict [DecidableEq L] [AddCommMonoid R] [StarAddMonoid R]
    (Φ : Interaction R L S) (Λ₀ : Finset L) : Interaction R L S where
  toFun Z := if Z ⊆ Λ₀ then Φ Z else 0
  isHermitian' Z := by
    split_ifs
    · exact Φ.isHermitian Z
    · exact isHermitian_zero
  apply_empty' := by simp

@[simp]
theorem restrict_apply [DecidableEq L] [AddCommMonoid R] [StarAddMonoid R]
    (Φ : Interaction R L S) (Λ₀ Z : Finset L) :
    Φ.restrict Λ₀ Z = if Z ⊆ Λ₀ then Φ Z else 0 :=
  (rfl)

@[simp]
theorem restrict_zero [DecidableEq L] [AddCommMonoid R] [StarAddMonoid R] (Λ₀ : Finset L) :
    (0 : Interaction R L S).restrict Λ₀ = 0 := by
  ext Z; simp

@[simp]
theorem restrict_add [DecidableEq L] [AddCommMonoid R] [StarAddMonoid R]
    (Φ Ψ : Interaction R L S) (Λ₀ : Finset L) :
    (Φ + Ψ).restrict Λ₀ = Φ.restrict Λ₀ + Ψ.restrict Λ₀ := by
  ext Z; by_cases hZ : Z ⊆ Λ₀ <;> simp [hZ]

@[simp]
theorem restrict_neg [DecidableEq L] [AddCommGroup R] [StarAddMonoid R]
    (Φ : Interaction R L S) (Λ₀ : Finset L) :
    (-Φ).restrict Λ₀ = -(Φ.restrict Λ₀) := by
  ext Z; by_cases hZ : Z ⊆ Λ₀ <;> simp [hZ]

@[simp]
theorem restrict_sub [DecidableEq L] [AddCommGroup R] [StarAddMonoid R]
    (Φ Ψ : Interaction R L S) (Λ₀ : Finset L) :
    (Φ - Ψ).restrict Λ₀ = Φ.restrict Λ₀ - Ψ.restrict Λ₀ := by
  ext Z; by_cases hZ : Z ⊆ Λ₀ <;> simp [hZ]

@[simp]
theorem restrict_smul [DecidableEq L] [AddCommMonoid R] [StarAddMonoid R]
    [Star k] [TrivialStar k] [SMulZeroClass k R] [StarModule k R]
    (c : k) (Φ : Interaction R L S) (Λ₀ : Finset L) :
    (c • Φ).restrict Λ₀ = c • Φ.restrict Λ₀ := by
  ext Z; by_cases hZ : Z ⊆ Λ₀ <;> simp [hZ]

@[simp]
theorem restrict_restrict [DecidableEq L] [AddCommMonoid R] [StarAddMonoid R]
    (Φ : Interaction R L S) (Λ₁ Λ₂ : Finset L) :
    (Φ.restrict Λ₁).restrict Λ₂ = Φ.restrict (Λ₁ ∩ Λ₂) := by
  ext Z
  simp only [restrict_apply, Finset.subset_inter_iff]
  split_ifs <;> simp_all

/-- If a family of interaction terms `r ↦ Φ r Z` is continuous, then so is the restricted term
`r ↦ (Φ r).restrict Λ₀ Z`. -/
theorem continuous_restrict_apply {T : Type*} [TopologicalSpace T] [DecidableEq L]
    [AddCommMonoid R] [StarAddMonoid R] [TopologicalSpace R]
    {Φ : T → Interaction R L S} (Λ₀ Z : Finset L)
    (hΦ : Continuous fun r => Φ r Z) :
    Continuous fun r => (Φ r).restrict Λ₀ Z := by
  simp_rw [restrict_apply]
  split_ifs
  · exact hΦ
  · exact continuous_const

end Algebra

variable [DecidableEq L] [Fintype S] [DecidableEq S] {Λ Λ' : Finset L}

section LocalHamiltonian

variable [CommSemiring R] [StarRing R]

/-- The **local Hamiltonian** `H_Φ(Λ) = ∑_{X ⊆ Λ} Φ X` of an interaction in a finite region `Λ`,
the sum over all subregions `X` of `Λ` of the observables `Φ X` included into the local algebra
of `Λ`. -/
def localHamiltonian (Φ : Interaction R L S) (Λ : Finset L) : Matrix (Λ → S) (Λ → S) R :=
  ∑ X ∈ Λ.powerset.attach, inclusion (Finset.mem_powerset.1 X.property) (Φ X)

theorem localHamiltonian_def (Φ : Interaction R L S) (Λ : Finset L) :
    Φ.localHamiltonian Λ =
      ∑ X ∈ Λ.powerset.attach, inclusion (Finset.mem_powerset.1 X.property) (Φ X) :=
  (rfl)

/-- The local Hamiltonian is Hermitian. -/
theorem isHermitian_localHamiltonian (Φ : Interaction R L S) (Λ : Finset L) :
    (Φ.localHamiltonian Λ).IsHermitian := by
  rw [localHamiltonian_def, isHermitian_iff_isSelfAdjoint]
  exact isSelfAdjoint_sum _ fun X _ => (Φ.isHermitian X).isSelfAdjoint.map _

/-- The local Hamiltonian of a region `Λ`, included into the local algebra of a larger region,
is Hermitian. -/
theorem isHermitian_inclusion_localHamiltonian (Φ : Interaction R L S) (h : Λ ⊆ Λ') :
    (inclusion h (Φ.localHamiltonian Λ)).IsHermitian :=
  ((Φ.isHermitian_localHamiltonian Λ).isSelfAdjoint.map _).isHermitian

/-- The local Hamiltonian of the empty region vanishes. -/
@[simp]
theorem localHamiltonian_empty (Φ : Interaction R L S) : Φ.localHamiltonian ∅ = 0 := by
  refine Finset.sum_eq_zero fun ⟨X, hX⟩ _ => ?_
  obtain rfl : X = ∅ := by simpa using hX
  simp

/-- For regions `Λ ⊆ Λ'`, the local Hamiltonian of `Λ`, included into the local algebra of `Λ'`,
is the sum of the interactions of the subregions of `Λ'` contained in `Λ`. -/
theorem inclusion_localHamiltonian (Φ : Interaction R L S) (h : Λ ⊆ Λ') :
    inclusion h (Φ.localHamiltonian Λ) =
      ∑ X ∈ Λ'.powerset.attach.filter fun X : Λ'.powerset => (X : Finset L) ⊆ Λ,
        inclusion (Finset.mem_powerset.1 X.property) (Φ X) := by
  rw [localHamiltonian_def, map_sum]
  -- the subregions of `Λ'` contained in `Λ` are the subregions of `Λ`
  refine Finset.sum_bij'
    (fun X _ => ⟨X, Finset.mem_powerset.2 ((Finset.mem_powerset.1 X.property).trans h)⟩)
    (fun X hX => ⟨X, Finset.mem_powerset.2 (Finset.mem_filter.1 hX).2⟩)
    (fun X _ => Finset.mem_filter.2 ⟨Finset.mem_attach _ _, Finset.mem_powerset.1 X.property⟩)
    (fun _ _ => Finset.mem_attach _ _) (fun _ _ => rfl) (fun _ _ => rfl) fun X _ => ?_
  rw [inclusion_inclusion]

/-- For regions `Λ ⊆ Λ'`, the local Hamiltonian of `Λ'` is the local Hamiltonian of `Λ`, included
into the local algebra of `Λ'`, plus the interactions of the subregions of `Λ'` not contained in
`Λ`. -/
theorem localHamiltonian_eq_inclusion_add (Φ : Interaction R L S) (h : Λ ⊆ Λ') :
    Φ.localHamiltonian Λ' = inclusion h (Φ.localHamiltonian Λ) +
      ∑ X ∈ Λ'.powerset.attach.filter fun X : Λ'.powerset => ¬(X : Finset L) ⊆ Λ,
        inclusion (Finset.mem_powerset.1 X.property) (Φ X) := by
  rw [localHamiltonian_def,
    ← Finset.sum_filter_add_sum_filter_not _ fun X : Λ'.powerset => (X : Finset L) ⊆ Λ,
    Φ.inclusion_localHamiltonian h]

/-- **The local Hamiltonian of a union of disjoint regions.** For disjoint regions `Λ₁` and `Λ₂`,
the local Hamiltonian of `Λ₁ ∪ Λ₂` is the sum of the included local Hamiltonians of `Λ₁` and of
`Λ₂` and of the interactions of the subregions of `Λ₁ ∪ Λ₂` contained in neither of them, the
interaction energy between the two regions. -/
theorem localHamiltonian_union (Φ : Interaction R L S) {Λ₁ Λ₂ : Finset L} (hd : Disjoint Λ₁ Λ₂) :
    Φ.localHamiltonian (Λ₁ ∪ Λ₂) =
      inclusion Finset.subset_union_left (Φ.localHamiltonian Λ₁) +
        inclusion Finset.subset_union_right (Φ.localHamiltonian Λ₂) +
        ∑ X ∈ (Λ₁ ∪ Λ₂).powerset.attach.filter
            fun X : (Λ₁ ∪ Λ₂).powerset => ¬(X : Finset L) ⊆ Λ₁ ∧ ¬(X : Finset L) ⊆ Λ₂,
          inclusion (Finset.mem_powerset.1 X.property) (Φ X) := by
  rw [inclusion_localHamiltonian, inclusion_localHamiltonian, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, localHamiltonian_def]
  refine Finset.sum_congr rfl fun ⟨X, hX⟩ _ => ?_
  by_cases h₁ : X ⊆ Λ₁ <;> by_cases h₂ : X ⊆ Λ₂ <;> simp only [h₁, h₂, ↓reduceIte, not_true,
    not_false_eq_true, and_self, and_false, false_and, add_zero, zero_add]
  -- a subregion of both disjoint regions is empty and carries no energy
  obtain rfl : X = ∅ :=
    Finset.subset_empty.1 fun x hx => (Finset.disjoint_left.1 hd (h₁ hx) (h₂ hx)).elim
  simp

/-- The local Hamiltonian of the zero interaction vanishes. -/
@[simp]
theorem localHamiltonian_zero (Λ : Finset L) :
    (0 : Interaction R L S).localHamiltonian Λ = 0 := by
  simp [localHamiltonian_def]

/-- The local Hamiltonian is additive in the interaction. -/
@[simp]
theorem localHamiltonian_add (Φ Ψ : Interaction R L S) (Λ : Finset L) :
    (Φ + Ψ).localHamiltonian Λ = Φ.localHamiltonian Λ + Ψ.localHamiltonian Λ := by
  simp [localHamiltonian_def, Finset.sum_add_distrib]

/-- The local Hamiltonian commutes with finite sums of interactions. -/
@[simp]
theorem localHamiltonian_sum {ι : Type*} (s : Finset ι) (Φ : ι → Interaction R L S)
    (Λ : Finset L) :
    (∑ i ∈ s, Φ i).localHamiltonian Λ = ∑ i ∈ s, (Φ i).localHamiltonian Λ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The local Hamiltonian commutes with scalar multiplication by scalars `k` with trivial star. -/
@[simp]
theorem localHamiltonian_smul {k : Type*} [CommSemiring k] [Star k] [TrivialStar k]
    [Algebra k R] [StarModule k R] (c : k) (Φ : Interaction R L S) (Λ : Finset L) :
    (c • Φ).localHamiltonian Λ = c • Φ.localHamiltonian Λ := by
  rw [localHamiltonian_def, localHamiltonian_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [smul_apply, ← algebraMap_smul R c (Φ Z.val), map_smul, algebraMap_smul]

/-- For `Λ₁ ⊆ Λ₂`, the local Hamiltonian of `Φ.restrict Λ₁` on `Λ₂` is the inclusion of the local
Hamiltonian of `Φ` on `Λ₁`. -/
@[simp]
theorem localHamiltonian_restrict (Φ : Interaction R L S) {Λ₁ Λ₂ : Finset L} (h : Λ₁ ⊆ Λ₂) :
    (Φ.restrict Λ₁).localHamiltonian Λ₂ = inclusion h (Φ.localHamiltonian Λ₁) := by
  rw [inclusion_localHamiltonian, localHamiltonian_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Z _ => ?_
  by_cases hZ : Z.val ⊆ Λ₁ <;> simp [hZ]

/-- For `Λ ⊆ Λ₀`, restricting `Φ` to `Λ₀` does not change the local Hamiltonian on `Λ`. -/
@[simp]
theorem localHamiltonian_restrict_of_subset (Φ : Interaction R L S) {Λ Λ₀ : Finset L}
    (h : Λ ⊆ Λ₀) :
    (Φ.restrict Λ₀).localHamiltonian Λ = Φ.localHamiltonian Λ := by
  rw [localHamiltonian_def, localHamiltonian_def]
  refine Finset.sum_congr rfl fun Z _ => ?_
  simp [(Finset.mem_powerset.1 Z.property).trans h]

/-- If every interaction term `r ↦ Φ r Z` supported in `Λ` is continuous, then the local
Hamiltonian `r ↦ (Φ r).localHamiltonian Λ` is continuous. -/
theorem continuous_localHamiltonian {T : Type*} [TopologicalSpace T] [TopologicalSpace R]
    [ContinuousAdd R] {Φ : T → Interaction R L S} {Λ : Finset L}
    (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z) :
    Continuous fun r => (Φ r).localHamiltonian Λ := by
  simp_rw [localHamiltonian_def]
  exact continuous_finsetSum _ fun Z _ => (continuous_inclusion _).comp (hΦterm Z.val Z.property)

end LocalHamiltonian

section LocalHamiltonianRing

variable [CommRing R] [StarRing R]

/-- The local Hamiltonian commutes with negation. -/
@[simp]
theorem localHamiltonian_neg (Φ : Interaction R L S) (Λ : Finset L) :
    (-Φ).localHamiltonian Λ = -Φ.localHamiltonian Λ := by
  simp [localHamiltonian_def]

/-- The local Hamiltonian commutes with subtraction. -/
@[simp]
theorem localHamiltonian_sub (Φ Ψ : Interaction R L S) (Λ : Finset L) :
    (Φ - Ψ).localHamiltonian Λ = Φ.localHamiltonian Λ - Ψ.localHamiltonian Λ := by
  simp [localHamiltonian_def, Finset.sum_sub_distrib]

end LocalHamiltonianRing

section Commutator

variable [CommRing R] [StarRing R]

/-- **The finite-volume local derivation.** For regions `Λ ⊆ Λ'` and an observable `a` localized
in `Λ`, only the interactions of the subregions of `Λ'` that meet `Λ` fail to commute with `a`:
`[H_Φ(Λ'), a] = ∑_{X ⊆ Λ', X ∩ Λ ≠ ∅} [Φ X, a]`. -/
theorem localHamiltonian_mul_inclusion_sub_inclusion_mul (Φ : Interaction R L S) (h : Λ ⊆ Λ')
    (a : Matrix (Λ → S) (Λ → S) R) :
    Φ.localHamiltonian Λ' * inclusion h a - inclusion h a * Φ.localHamiltonian Λ' =
      ∑ X ∈ Λ'.powerset.attach.filter fun X : Λ'.powerset => ¬Disjoint (X : Finset L) Λ,
        (inclusion (Finset.mem_powerset.1 X.property) (Φ X) * inclusion h a -
          inclusion h a * inclusion (Finset.mem_powerset.1 X.property) (Φ X)) := by
  rw [localHamiltonian_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not _ fun X : Λ'.powerset => Disjoint (X : Finset L) Λ,
    Finset.sum_eq_zero (s := Finset.filter _ _) fun X hX => ?_, zero_add]
  -- interactions in regions disjoint from `Λ` commute with `a`
  exact sub_eq_zero.2 (commute_inclusion_inclusion _ h (Finset.mem_filter.1 hX).2 _ a).eq

end Commutator

end

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {Λ Λ' : Finset L}

section Norm

/-- The local Hamiltonian is bounded in the operator norm by the total norm of the interactions
inside the region: `‖H_Φ(Λ)‖ ≤ ∑_{X ⊆ Λ} ‖Φ X‖`. -/
theorem norm_localHamiltonian_le (Φ : Interaction ℂ L S) (Λ : Finset L) :
    ‖Φ.localHamiltonian Λ‖ ≤ ∑ X ∈ Λ.powerset, ‖Φ X‖ := by
  rw [localHamiltonian_def, ← Finset.sum_attach Λ.powerset fun X => ‖Φ X‖]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun X _ => NonUnitalStarAlgHom.norm_apply_le _ _)

/-- The local Hamiltonians of two interactions differ in the operator norm by at most
`∑_{X ⊆ Λ} ‖Φ X - Ψ X‖`. -/
theorem norm_localHamiltonian_sub_le (Φ Ψ : Interaction ℂ L S) (Λ : Finset L) :
    ‖Φ.localHamiltonian Λ - Ψ.localHamiltonian Λ‖ ≤ ∑ X ∈ Λ.powerset, ‖Φ X - Ψ X‖ := by
  rw [localHamiltonian_def, localHamiltonian_def, ← Finset.sum_sub_distrib,
    ← Finset.sum_attach Λ.powerset fun X => ‖Φ X - Ψ X‖]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun X _ => ?_)
  rw [← map_sub]
  exact NonUnitalStarAlgHom.norm_apply_le _ _

end Norm

section Dynamics

/-- The **local dynamics** `τ^Λ_t a = exp (it H_Φ(Λ)) a exp (-it H_Φ(Λ))` of an interaction on
the local algebra of a finite region `Λ`: the inner dynamics of its local Hamiltonian. -/
def localDynamics (Φ : Interaction ℂ L S) (Λ : Finset L) :
    CStarAction (Multiplicative ℝ) (Matrix (Λ → S) (Λ → S) ℂ) :=
  selfAdjoint.cstarAction ⟨Φ.localHamiltonian Λ, (Φ.isHermitian_localHamiltonian Λ).isSelfAdjoint⟩

theorem localDynamics_def (Φ : Interaction ℂ L S) (Λ : Finset L) :
    Φ.localDynamics Λ = selfAdjoint.cstarAction
      ⟨Φ.localHamiltonian Λ, (Φ.isHermitian_localHamiltonian Λ).isSelfAdjoint⟩ :=
  (rfl)

/-- The local dynamics is `τ^Λ_t a = exp (it H_Φ(Λ)) a exp (-it H_Φ(Λ))`. -/
@[simp]
theorem localDynamics_apply (Φ : Interaction ℂ L S) (Λ : Finset L) (t : Multiplicative ℝ)
    (a : Matrix (Λ → S) (Λ → S) ℂ) :
    Φ.localDynamics Λ t a = exp ((I * t.toAdd) • Φ.localHamiltonian Λ) * a *
      exp (-(I * t.toAdd) • Φ.localHamiltonian Λ) := by
  simp [localDynamics_def]

/-- Every observable lies in the domain of the generator of the local dynamics. -/
@[simp]
theorem generator_localDynamics_domain (Φ : Interaction ℂ L S) (Λ : Finset L) :
    (Φ.localDynamics Λ).generator.domain = ⊤ :=
  selfAdjoint.generator_cstarAction_domain _

/-- The generator of the local dynamics is the inner derivation `a ↦ i [H_Φ(Λ), a]`. -/
theorem generator_localDynamics (Φ : Interaction ℂ L S) (Λ : Finset L)
    (a : (Φ.localDynamics Λ).generator.domain) :
    (Φ.localDynamics Λ).generator a =
      I • (Φ.localHamiltonian Λ * a - a * Φ.localHamiltonian Λ) :=
  selfAdjoint.generator_cstarAction _ a

/-- **The generator of the local dynamics on local observables.** For regions `Λ ⊆ Λ'` and an
observable `a` localized in `Λ`, the generator of the local dynamics of `Λ'` is
`i ∑_{X ⊆ Λ', X ∩ Λ ≠ ∅} [Φ X, a]`. -/
theorem generator_localDynamics_inclusion (Φ : Interaction ℂ L S) (h : Λ ⊆ Λ')
    (a : Matrix (Λ → S) (Λ → S) ℂ) :
    (Φ.localDynamics Λ').generator ⟨inclusion h a, by simp⟩ =
      I • ∑ X ∈ Λ'.powerset.attach.filter fun X : Λ'.powerset => ¬Disjoint (X : Finset L) Λ,
        (inclusion (Finset.mem_powerset.1 X.property) (Φ X) * inclusion h a -
          inclusion h a * inclusion (Finset.mem_powerset.1 X.property) (Φ X)) := by
  rw [generator_localDynamics, localHamiltonian_mul_inclusion_sub_inclusion_mul]

variable [Nonempty S]

/-- **The finite-volume Gibbs state is the unique KMS state.** A state of the local algebra of a
finite region `Λ` is a β-KMS state of the local dynamics exactly when it is the Gibbs state
`Tr (exp (-β H_Φ(Λ)) ·) / Tr (exp (-β H_Φ(Λ)))`, for every real `β`. -/
theorem isKMSState_localDynamics_iff (Φ : Interaction ℂ L S) (Λ : Finset L) (β : ℝ)
    {ω : Matrix (Λ → S) (Λ → S) ℂ →P[ℂ] ℂ} :
    (Φ.localDynamics Λ).IsKMSState β ω ↔
      ω = gibbsState (Φ.localHamiltonian Λ) (Φ.isHermitian_localHamiltonian Λ) β := by
  rw [localDynamics_def]
  exact (Φ.isHermitian_localHamiltonian Λ).isKMSState_iff_eq_gibbsState β

end Dynamics

section GibbsExtension

variable [Nonempty S]

/-- The **extension of the finite-volume Gibbs state** of a region `Λ` to a larger region `Λ'` by
the normalized trace on the sites of `Λ'` outside `Λ`: the Gibbs state
`Tr (exp (-β H_Φ(Λ)) ·) / Tr (exp (-β H_Φ(Λ)))` of `Λ` composed with the normalized partial trace
`A_Λ' → A_Λ`. -/
def gibbsExtension (Φ : Interaction ℂ L S) (β : ℝ) (h : Λ ⊆ Λ') :
    Matrix (Λ' → S) (Λ' → S) ℂ →P[ℂ] ℂ :=
  .mk₀ ((gibbsState (Φ.localHamiltonian Λ) (Φ.isHermitian_localHamiltonian Λ) β :
      Matrix (Λ → S) (Λ → S) ℂ →L[ℂ] ℂ).comp (LinearMap.toContinuousLinearMap (expectation h)))
    fun _ hX => (gibbsState _ _ β).map_nonneg <|
      nonneg_iff_posSemidef.2 ((nonneg_iff_posSemidef.1 hX).quantumSpinExpectation h)

/-- The extended Gibbs state is the Gibbs state of `Λ` evaluated on the normalized partial
trace. -/
theorem gibbsExtension_apply (Φ : Interaction ℂ L S) (β : ℝ) (h : Λ ⊆ Λ')
    (X : Matrix (Λ' → S) (Λ' → S) ℂ) :
    Φ.gibbsExtension β h X =
      gibbsState (Φ.localHamiltonian Λ) (Φ.isHermitian_localHamiltonian Λ) β (expectation h X) :=
  (rfl)

/-- The extended Gibbs state restricts to the Gibbs state of `Λ` on the observables localized in
`Λ`. -/
@[simp]
theorem gibbsExtension_inclusion (Φ : Interaction ℂ L S) (β : ℝ) (h : Λ ⊆ Λ')
    (x : Matrix (Λ → S) (Λ → S) ℂ) :
    Φ.gibbsExtension β h (inclusion h x) =
      gibbsState (Φ.localHamiltonian Λ) (Φ.isHermitian_localHamiltonian Λ) β x := by
  rw [gibbsExtension_apply, expectation_inclusion]

/-- The extension of the Gibbs state of `Λ` to `Λ` itself is the Gibbs state. -/
@[simp]
theorem gibbsExtension_self (Φ : Interaction ℂ L S) (β : ℝ) :
    Φ.gibbsExtension β (subset_refl Λ) =
      gibbsState (Φ.localHamiltonian Λ) (Φ.isHermitian_localHamiltonian Λ) β := by
  ext x
  rw [gibbsExtension_apply, expectation_self]

/-- The extended Gibbs state is normalized: it is a state. -/
@[simp]
theorem gibbsExtension_one (Φ : Interaction ℂ L S) (β : ℝ) (h : Λ ⊆ Λ') :
    Φ.gibbsExtension β h 1 = 1 := by
  have hβ : (-(β • Φ.localHamiltonian Λ)).IsHermitian :=
    ((Φ.isHermitian_localHamiltonian Λ).smul (IsSelfAdjoint.all β)).neg
  rw [gibbsExtension_apply, expectation_one, IsHermitian.gibbsState_apply, Matrix.mul_one,
    div_self hβ.trace_exp_pos.ne']

/-- Extending the Gibbs state of `Λ` to `Λ''` and then evaluating on the normalized partial trace
from `Λ''` to an intermediate region `Λ'` gives its extension to `Λ'`. -/
@[simp]
theorem gibbsExtension_expectation {Λ'' : Finset L} (Φ : Interaction ℂ L S) (β : ℝ) (h₁ : Λ ⊆ Λ')
    (h₂ : Λ' ⊆ Λ'') (X : Matrix (Λ'' → S) (Λ'' → S) ℂ) :
    Φ.gibbsExtension β h₁ (expectation h₂ X) = Φ.gibbsExtension β (h₁.trans h₂) X := by
  rw [gibbsExtension_apply, gibbsExtension_apply, expectation_expectation]

/-- **Consistency of the extended Gibbs states.** For regions `Λ ⊆ Λ' ⊆ Λ''`, the extension of
the Gibbs state of `Λ` to `Λ''` restricts on `A_Λ'` to its extension to `Λ'`. -/
@[simp]
theorem gibbsExtension_inclusion_of_subset {Λ'' : Finset L} (Φ : Interaction ℂ L S) (β : ℝ)
    (h₁ : Λ ⊆ Λ') (h₂ : Λ' ⊆ Λ'') (X : Matrix (Λ' → S) (Λ' → S) ℂ) :
    Φ.gibbsExtension β (h₁.trans h₂) (inclusion h₂ X) = Φ.gibbsExtension β h₁ X := by
  rw [← gibbsExtension_expectation Φ β h₁ h₂, expectation_inclusion]

/-- **The extended Gibbs state is a Gibbs state.** The extension of the Gibbs state of `Λ` to a
larger region `Λ'` by the normalized trace is the Gibbs state of the included Hamiltonian
`H_Φ(Λ) ⊗ 1`. -/
theorem gibbsExtension_eq_gibbsState (Φ : Interaction ℂ L S) (β : ℝ) (h : Λ ⊆ Λ') :
    Φ.gibbsExtension β h =
      gibbsState (inclusion h (Φ.localHamiltonian Λ)) (Φ.isHermitian_inclusion_localHamiltonian h)
        β := by
  ext X
  rw [gibbsExtension_apply, gibbsState_expectation]

/-- **The extended Gibbs state is the unique KMS state of the included dynamics.** A state of the
local algebra of a larger region `Λ'` is a β-KMS state of the dynamics generated by the included
Hamiltonian `H_Φ(Λ) ⊗ 1` exactly when it is the extension of the Gibbs state of `Λ`. -/
theorem isKMSState_iff_eq_gibbsExtension (Φ : Interaction ℂ L S) (β : ℝ) (h : Λ ⊆ Λ')
    {ω : Matrix (Λ' → S) (Λ' → S) ℂ →P[ℂ] ℂ} :
    (selfAdjoint.cstarAction ⟨inclusion h (Φ.localHamiltonian Λ),
      (Φ.isHermitian_inclusion_localHamiltonian h).isSelfAdjoint⟩).IsKMSState β ω ↔
      ω = Φ.gibbsExtension β h := by
  rw [gibbsExtension_eq_gibbsState]
  exact (Φ.isHermitian_inclusion_localHamiltonian h).isKMSState_iff_eq_gibbsState β

end GibbsExtension

end Interaction

end TauCeti.QuantumSpin
