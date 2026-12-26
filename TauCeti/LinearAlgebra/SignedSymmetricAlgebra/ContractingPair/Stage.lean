/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.ContractingPair.Subalgebra

/-!
# Jet budgets for the polynomial Koszul–Tate pairs

The identity with multi-index `I` and component `a` contributes an even and an odd
generator at order `I.degree + 3`. The polynomial stages are nested subalgebras
of a common algebra. Both the differential and its normalized contraction restrict
to each stage. The derivation shifting jet labels fixes the coefficients and raises
the budget by at most one. It need not preserve a stage.
-/

public section

noncomputable section

namespace TauCeti.KoszulTate

open scoped TensorProduct

variable (R ι κ : Type*) [CommRing R]

local notation "V" => (κ × (ι →₀ ℕ) →₀ R)
local notation "T" => SymmetricAlgebra R V ⊗[R] ExteriorAlgebra R V

/-- The polynomial subalgebra using the pairs of jet budget at most `r`. -/
def jetStage (r : ℕ) : Subalgebra R T :=
  pairSubalgebra (Finsupp.supported R R {j : κ × (ι →₀ ℕ) | j.2.degree + 3 ≤ r})

theorem jetStage_mono : Monotone (jetStage R ι κ) :=
  fun _ _ hrs ↦ pairSubalgebra_mono (Finsupp.supported_mono (fun _ h ↦ le_trans h hrs))

theorem jetStage_eq_bot {r : ℕ} (h : r < 3) : jetStage R ι κ r = ⊥ := by
  have hempty : {j : κ × (ι →₀ ℕ) | j.2.degree + 3 ≤ r} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
    omega
  rw [jetStage, hempty, Finsupp.supported_empty, pairSubalgebra_bot]

@[simp] theorem jetStage_of_isEmpty [IsEmpty κ] (r : ℕ) : jetStage R ι κ r = ⊥ := by
  have hempty : {j : κ × (ι →₀ ℕ) | j.2.degree + 3 ≤ r} = ∅ :=
    Set.eq_empty_of_forall_notMem fun j ↦ isEmptyElim j.1
  rw [jetStage, hempty, Finsupp.supported_empty, pairSubalgebra_bot]

variable {ι κ}

/-- The even antifield of the identity labelled by `(a, I)`. -/
def jetC (a : κ) (I : ι →₀ ℕ) : T :=
  SymmetricAlgebra.ι R V (Finsupp.single (a, I) 1) ⊗ₜ[R] 1

/-- The corresponding odd cycle. -/
def jetZ (a : κ) (I : ι →₀ ℕ) : T :=
  1 ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single (a, I) 1 : V)

theorem jetC_mem (a : κ) (I : ι →₀ ℕ) {r : ℕ} (h : I.degree + 3 ≤ r) :
    jetC R a I ∈ jetStage R ι κ r :=
  symmetric_mem_pairSubalgebra (Finsupp.single_mem_supported R 1 h)

theorem jetZ_mem (a : κ) (I : ι →₀ ℕ) {r : ℕ} (h : I.degree + 3 ≤ r) :
    jetZ R a I ∈ jetStage R ι κ r :=
  exterior_mem_pairSubalgebra (Finsupp.single_mem_supported R 1 h)

theorem jetC_mem_iff [Nontrivial R] (a : κ) (I : ι →₀ ℕ) (r : ℕ) :
    jetC R a I ∈ jetStage R ι κ r ↔ I.degree + 3 ≤ r := by
  rw [jetC, jetStage, symmetric_mem_pairSubalgebra_iff, Finsupp.mem_supported]
  simp

theorem jetZ_mem_iff [Nontrivial R] (a : κ) (I : ι →₀ ℕ) (r : ℕ) :
    jetZ R a I ∈ jetStage R ι κ r ↔ I.degree + 3 ≤ r := by
  rw [jetZ, jetStage, exterior_mem_pairSubalgebra_iff, Finsupp.mem_supported]
  simp

variable [Invertible (2 : R)]

@[simp] theorem tensorDifferential_jetC (a : κ) (I : ι →₀ ℕ) :
    tensorDifferential R V (jetC R a I) = jetZ R a I :=
  tensorDifferential_symmetric R V _

@[simp] theorem tensorDifferential_jetZ (a : κ) (I : ι →₀ ℕ) :
    tensorDifferential R V (jetZ R a I) = 0 :=
  tensorDifferential_exterior R V _

theorem tensorDifferential_mem_jetStage {r : ℕ} {x : T} (hx : x ∈ jetStage R ι κ r) :
    tensorDifferential R V x ∈ jetStage R ι κ r :=
  tensorDifferential_mem_pairSubalgebra hx

theorem tensorHomotopy_mem_jetStage [Algebra ℚ R] {r : ℕ} {x : T} (hx : x ∈ jetStage R ι κ r) :
    tensorHomotopy R V x ∈ jetStage R ι κ r :=
  tensorHomotopy_mem_pairSubalgebra hx

/-- A cycle of nonzero antifield number bounds at the very same jet budget. -/
theorem exists_primitive_mem_jetStage [Algebra ℚ R] {r : ℕ} {p : ℤ} (hp : p ≠ 0)
    {x : T} (hx : x ∈ jetStage R ι κ r) (hxp : x ∈ tensorPiece R V p)
    (hc : tensorDifferential R V x = 0) :
    ∃ y ∈ jetStage R ι κ r, y ∈ tensorPiece R V (p + 1) ∧ tensorDifferential R V y = x :=
  ⟨_, tensorHomotopy_mem_jetStage R hx, tensorHomotopy_mem R V hxp,
    tensorHomotopy_of_cycle R V hp hxp hc⟩

variable (κ)

/-- The part of the total derivative acting on the polynomial pairs, holding
coefficients fixed. -/
def jetDeriv (i : ι) : Module.End R T :=
  labelDerivation (Finsupp.lmapDomain R R fun j : κ × (ι →₀ ℕ) ↦
    (j.1, j.2 + Finsupp.single i 1))

theorem jetDeriv_mul (i : ι) (x y : T) :
    jetDeriv R κ i (x * y) = jetDeriv R κ i x * y + x * jetDeriv R κ i y :=
  labelDerivation_mul _ x y

theorem tensorDifferential_jetDeriv (i : ι) (x : T) :
    tensorDifferential R V (jetDeriv R κ i x) = jetDeriv R κ i (tensorDifferential R V x) :=
  tensorDifferential_labelDerivation _ x

theorem jetDeriv_mem_jetStage (i : ι) {r : ℕ} {x : T} (hx : x ∈ jetStage R ι κ r) :
    jetDeriv R κ i x ∈ jetStage R ι κ (r + 1) := by
  rw [jetStage] at hx ⊢
  refine labelDerivation_mem_pairSubalgebra (Finsupp.supported_mono fun _ h ↦
    le_trans h (Nat.le_succ _)) ?_ hx
  intro v hv
  refine Finsupp.supported_comap_lmapDomain R R _ _ (Finsupp.supported_mono ?_ hv)
  intro j hj
  change j.2.degree + 3 ≤ r at hj
  change (j.2 + Finsupp.single i 1).degree + 3 ≤ r + 1
  rw [map_add, Finsupp.degree_single]
  omega

variable {κ}

@[simp] theorem jetDeriv_jetC (i : ι) (a : κ) (I : ι →₀ ℕ) :
    jetDeriv R κ i (jetC R a I) = jetC R a (I + Finsupp.single i 1) := by
  simp [jetDeriv, jetC]

@[simp] theorem jetDeriv_jetZ (i : ι) (a : κ) (I : ι →₀ ℕ) :
    jetDeriv R κ i (jetZ R a I) = jetZ R a (I + Finsupp.single i 1) := by
  simp [jetDeriv, jetZ]

/-- The one-step increase cannot be removed even for a single even generator. -/
theorem jetDeriv_jetC_notMem [Nontrivial R] (i : ι) (a : κ) (I : ι →₀ ℕ) :
    jetDeriv R κ i (jetC R a I) ∉ jetStage R ι κ (I.degree + 3) := by
  rw [jetDeriv_jetC, jetC_mem_iff, map_add, Finsupp.degree_single]
  omega

theorem jetDeriv_jetZ_notMem [Nontrivial R] (i : ι) (a : κ) (I : ι →₀ ℕ) :
    jetDeriv R κ i (jetZ R a I) ∉ jetStage R ι κ (I.degree + 3) := by
  rw [jetDeriv_jetZ, jetZ_mem_iff, map_add, Finsupp.degree_single]
  omega

end TauCeti.KoszulTate
