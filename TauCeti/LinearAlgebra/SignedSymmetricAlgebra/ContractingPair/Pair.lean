/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.ContractingPair.Naturality
public import TauCeti.Algebra.Module.GradedModule.Prod

/-!
# The polynomial Koszul–Tate pair

A module of labels gives a degree-two copy with generators `c` and a degree-one
copy with generators `z`. Extend `δc = z`, `δz = 0` by the signed Leibniz rule.
The reverse map on generators gives the contracting homotopy after dividing by
word length. This construction works without choosing a basis.

The pair is the one for the already separated identities in G. Barnich, F. Brandt
and M. Henneaux, *Local BRST cohomology in gauge theories*, §5.2, arXiv:hep-th/0002245.
-/

public section

noncomputable section

namespace TauCeti.KoszulTate

open SignedSym

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

private def concentrated (k : ℤ) : InternalGrading R V ℤ where
  piece p := if p = k then ⊤ else ⊥
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top, iSupIndep_def]
    constructor
    · intro p
      by_cases hp : p = k
      · subst p
        simp [disjoint_iff, iSup_eq_bot]
      · simp [hp]
    · exact top_unique (le_iSup_of_le k (by simp))

/-- The antifield number of the two copies of the label module is two and one. -/
def grading : InternalGrading R (V × V) ℤ :=
  (concentrated R V 2).prod (concentrated R V 1)

theorem mem_grading_iff (p : ℤ) (x : V × V) :
    x ∈ (grading R V).piece p ↔ (p ≠ 2 → x.1 = 0) ∧ (p ≠ 1 → x.2 = 0) := by
  rw [grading, InternalGrading.prod_piece, Submodule.mem_prod]
  by_cases h : p = 2 <;> by_cases h' : p = 1 <;> simp [concentrated, h, h']

/-- On generators the differential sends the first copy to the second. -/
def lower : Module.End R (V × V) :=
  (0 : V × V →ₗ[R] V).prod (LinearMap.fst R V V)

/-- The reverse map, from the second copy to the first. -/
def raise : Module.End R (V × V) :=
  (LinearMap.snd R V V).prod 0

@[simp] theorem lower_apply (x : V × V) : lower R V x = (0, x.1) := (rfl)
@[simp] theorem raise_apply (x : V × V) : raise R V x = (x.2, 0) := (rfl)

theorem lower_raise_add (x : V × V) :
    lower R V (raise R V x) + raise R V (lower R V x) = x := by
  ext <;> simp

theorem lower_degree :
    LinearMap.IsHomogeneous (lower R V) (grading R V).piece (grading R V).piece (-1) := by
  refine LinearMap.isHomogeneous_def.2 fun p x hx ↦ ?_
  rw [mem_grading_iff] at hx
  rw [mem_grading_iff, lower_apply]
  exact ⟨fun _ ↦ rfl, fun h ↦ hx.1 (by omega)⟩

theorem raise_degree :
    LinearMap.IsHomogeneous (raise R V) (grading R V).piece (grading R V).piece 1 := by
  refine LinearMap.isHomogeneous_def.2 fun p x hx ↦ ?_
  rw [mem_grading_iff] at hx
  rw [mem_grading_iff, raise_apply]
  exact ⟨fun h ↦ hx.2 (by omega), fun _ ↦ rfl⟩

local notation "G" => grading R V
local notation "A" => SignedSym G

/-- Even generator of antifield number two. -/
def c : V →ₗ[R] A := generator G ∘ₗ LinearMap.inl R V V

/-- Odd generator of antifield number one. -/
def z : V →ₗ[R] A := generator G ∘ₗ LinearMap.inr R V V

theorem c_apply (x : V) : c R V x = generator G (x, 0) := (rfl)
theorem z_apply (x : V) : z R V x = generator G (0, x) := (rfl)

theorem c_mem (x : V) : c R V x ∈ signedSymPiece G 2 := by
  rw [c_apply]
  exact generator_mem_signedSymPiece _ (by simp [mem_grading_iff])

theorem z_mem (x : V) : z R V x ∈ signedSymPiece G 1 := by
  rw [z_apply]
  exact generator_mem_signedSymPiece _ (by simp [mem_grading_iff])

/-- The Koszul–Tate differential on the polynomial pair. -/
def differential : Module.End R A :=
  endDerivation (lower R V) (lower_degree R V)

theorem differential_eq_endDerivation :
    differential R V = endDerivation (lower R V) (lower_degree R V) := (rfl)

/-- The degree-raising derivation before normalization. -/
def reverseDerivation : Module.End R A :=
  endDerivation (raise R V) (raise_degree R V)

@[simp] theorem differential_algebraMap (r : R) :
    differential R V (algebraMap R A r) = 0 :=
  endDerivation_algebraMap _ (lower_degree R V) r

@[simp] theorem differential_c (x : V) : differential R V (c R V x) = z R V x := by
  simp [differential, c_apply, z_apply]

@[simp] theorem differential_z (x : V) : differential R V (z R V x) = 0 := by
  rw [differential, z_apply, endDerivation_generator]
  exact map_zero (generator G)

@[simp] theorem reverseDerivation_c (x : V) : reverseDerivation R V (c R V x) = 0 := by
  rw [reverseDerivation, c_apply, endDerivation_generator]
  exact map_zero (generator G)

@[simp] theorem reverseDerivation_z (x : V) : reverseDerivation R V (z R V x) = c R V x := by
  simp [reverseDerivation, c_apply, z_apply]

theorem reverseDerivation_mul {p : ℤ} {a : A} (ha : a ∈ signedSymPiece G p) (b : A) :
    reverseDerivation R V (a * b) =
      reverseDerivation R V a * b + ((-1 : ℤˣ) ^ p) • (a * reverseDerivation R V b) :=
  endDerivation_mul_of_odd _ (raise_degree R V) (by simp) ha b

theorem differential_degree :
    LinearMap.IsHomogeneous (differential R V) (signedSymPiece G) (signedSymPiece G) (-1) :=
  isHomogeneous_endDerivation _ (lower_degree R V)

theorem differential_mul {p : ℤ} {a : A} (ha : a ∈ signedSymPiece G p) (b : A) :
    differential R V (a * b) =
      differential R V a * b + ((-1 : ℤˣ) ^ p) • (a * differential R V b) :=
  endDerivation_mul_of_odd _ (lower_degree R V) (by simp) ha b

@[simp] theorem differential_differential (a : A) :
    differential R V (differential R V a) = 0 :=
  endDerivation_sq_eq_zero _ (lower_degree R V) (by simp) (fun _ ↦ rfl) a

/-- The unnormalized anticommutator on a polynomial of fixed length. -/
theorem anticommutator {n : ℕ} {a : A} (ha : a ∈ lengthPiece G n) :
    differential R V (reverseDerivation R V a) + reverseDerivation R V (differential R V a) =
      n • a :=
  anticommutator_of_mem_lengthPiece _ (lower_degree R V) _ (raise_degree R V)
    (by simp) (by simp) (lower_raise_add R V) ha

variable [Algebra ℚ R]

/-- The normalized contracting homotopy of the pair. -/
def homotopy : Module.End R A :=
  radialHomotopy (raise R V) (raise_degree R V)

theorem homotopy_eq_radialHomotopy :
    homotopy R V = radialHomotopy (raise R V) (raise_degree R V) := (rfl)

@[simp] theorem homotopy_algebraMap (r : R) :
    homotopy R V (algebraMap R A r) = 0 :=
  radialHomotopy_algebraMap _ (raise_degree R V) r

@[simp] theorem homotopy_c (x : V) : homotopy R V (c R V x) = 0 := by
  rw [homotopy, c_apply, radialHomotopy_generator]
  exact map_zero (generator G)

@[simp] theorem homotopy_z (x : V) : homotopy R V (z R V x) = c R V x := by
  simp [homotopy, c_apply, z_apply]

theorem homotopy_degree :
    LinearMap.IsHomogeneous (homotopy R V) (signedSymPiece G) (signedSymPiece G) 1 :=
  isHomogeneous_radialHomotopy _ (raise_degree R V)

theorem homotopy_of_mem {n : ℕ} {a : A} (ha : a ∈ lengthPiece G n) :
    homotopy R V a = algebraMap ℚ R (n : ℚ)⁻¹ • reverseDerivation R V a :=
  radialHomotopy_of_mem _ (raise_degree R V) ha

@[simp] theorem homotopy_homotopy (a : A) :
    homotopy R V (homotopy R V a) = 0 :=
  radialHomotopy_sq_eq_zero _ (raise_degree R V) (by simp) (fun _ ↦ rfl) a

/-- The pair retracts onto the coefficient ring, with all generators set to zero. -/
theorem homotopy_identity (a : A) :
    differential R V (homotopy R V a) + homotopy R V (differential R V a) =
      a - algebraMap R _ (augmentation G a) :=
  radialHomotopy_identity _ (lower_degree R V) _ (raise_degree R V)
    (by simp) (by simp) (lower_raise_add R V) a

/-- A positive antifield number cycle has a primitive with antifield number one higher. -/
theorem homotopy_of_cycle {p : ℤ} (hp : p ≠ 0) {a : A} (ha : a ∈ signedSymPiece G p)
    (h : differential R V a = 0) :
    homotopy R V a ∈ signedSymPiece G (p + 1) ∧ differential R V (homotopy R V a) = a :=
  radialHomotopy_of_cycle _ (lower_degree R V) _ (raise_degree R V)
    (by simp) (by simp) (lower_raise_add R V) hp ha h

end TauCeti.KoszulTate
