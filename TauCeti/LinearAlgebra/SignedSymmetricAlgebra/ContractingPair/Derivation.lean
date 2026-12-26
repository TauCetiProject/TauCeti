/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Derivation
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.WordLength

/-!
# Odd endomorphisms on a free graded-commutative algebra

A homogeneous endomorphism of the generators extends as a derivation that
preserves word length. If two odd endomorphisms anticommute to the identity,
the anticommutator of the extensions counts the generators in a word.
The word length is independent of the degree of the generators.
-/

public section

noncomputable section

namespace TauCeti.SignedSym

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {G : InternalGrading R V ℤ} {k : ℤ}
  (d : Module.End R V) (hd : LinearMap.IsHomogeneous d G.piece G.piece k)

/-- The signed derivation induced by a homogeneous endomorphism of the generators. -/
def endDerivation : Module.End R (SignedSym G) :=
  liftDerivation (generator G ∘ₗ d) (LinearMap.isHomogeneous_def.2
    fun _ _ hx ↦ generator_mem_signedSymPiece G (hd.map_mem hx))

@[simp] theorem endDerivation_generator (x : V) :
    endDerivation d hd (generator G x) = generator G (d x) :=
  liftDerivation_generator _ x

@[simp] theorem endDerivation_algebraMap (r : R) :
    endDerivation d hd (algebraMap R _ r) = 0 :=
  liftDerivation_algebraMap _ r

theorem isHomogeneous_endDerivation :
    LinearMap.IsHomogeneous (endDerivation d hd) (signedSymPiece G) (signedSymPiece G) k :=
  isHomogeneous_liftDerivation _

theorem endDerivation_mul {p : ℤ} {a : SignedSym G} (ha : a ∈ signedSymPiece G p)
    (b : SignedSym G) :
    endDerivation d hd (a * b) =
      endDerivation d hd a * b + ((-1 : ℤˣ) ^ (k * p)) • (a * endDerivation d hd b) :=
  liftDerivation_mul _ ha b

theorem endDerivation_mul_of_odd (hk : (-1 : ℤˣ) ^ k = -1)
    {p : ℤ} {a : SignedSym G} (ha : a ∈ signedSymPiece G p) (b : SignedSym G) :
    endDerivation d hd (a * b) =
      endDerivation d hd a * b + ((-1 : ℤˣ) ^ p) • (a * endDerivation d hd b) :=
  liftDerivation_mul_of_odd _ hk ha b

theorem endDerivation_sq_eq_zero (hk : (-1 : ℤˣ) ^ k = -1)
    (h : ∀ x, d (d x) = 0) (a : SignedSym G) :
    endDerivation d hd (endDerivation d hd a) = 0 := by
  have he := (comp_self_eq_zero_iff (isHomogeneous_endDerivation d hd) hk
    (endDerivation_mul_of_odd d hd hk)).2 (by simp [h])
  exact LinearMap.congr_fun he a

/-- Word length is unchanged even when the endomorphism shifts degree. -/
theorem endDerivation_mem_lengthPiece {n : ℕ} {a : SignedSym G} (ha : a ∈ lengthPiece G n) :
    endDerivation d hd a ∈ lengthPiece G n := by
  refine (length_induction G
    (P := fun n a ↦ a ∈ lengthPiece G n ∧ endDerivation d hd a ∈ lengthPiece G n) ?_ ?_ ?_ ha).2
  · intro r
    exact ⟨SetLike.algebraMap_mem_graded _ _, by simp⟩
  · intro n a b ha hb
    rw [map_add]
    exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
  · intro n x a ih
    obtain ⟨ha, ih⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [add_comm]
      exact SetLike.mul_mem_graded (generator_mem_lengthPiece G _) ha
    rw [add_comm]
    induction x using DirectSum.Decomposition.inductionOn G.piece with
    | zero => simp
    | homogeneous x =>
      rw [endDerivation_mul d hd (generator_mem_signedSymPiece G x.property),
        endDerivation_generator]
      apply Submodule.add_mem
      · exact SetLike.mul_mem_graded (generator_mem_lengthPiece G _) ha
      rw [Units.smul_def]
      exact Submodule.smul_of_tower_mem _ _
        (SetLike.mul_mem_graded (generator_mem_lengthPiece G _) ih)
    | add x y hx hy =>
      rw [map_add, add_mul, map_add]
      exact Submodule.add_mem _ hx hy

variable {j : ℤ} (s : Module.End R V) (hs : LinearMap.IsHomogeneous s G.piece G.piece j)

local notation "D" => endDerivation d hd
local notation "S" => endDerivation s hs

private theorem anticommutator_mul (hk : (-1 : ℤˣ) ^ k = -1) (hj : (-1 : ℤˣ) ^ j = -1)
    (a b : SignedSym G) :
    D (S (a * b)) + S (D (a * b)) =
      (D (S a) + S (D a)) * b + a * (D (S b) + S (D b)) := by
  induction a using DirectSum.Decomposition.inductionOn (signedSymPiece G) with
  | zero => simp
  | @homogeneous p a =>
    have h := comp_sub_smul_comp_mul_of_leibniz (signedSymPiece G) (-1)
      (isHomogeneous_endDerivation d hd).map_mem (isHomogeneous_endDerivation s hs).map_mem
      (endDerivation_mul_of_odd d hd hk) (endDerivation_mul_of_odd s hs hj)
      (fun i ↦ by rw [uzpow_add, hj, mul_comm]) (fun i ↦ by rw [uzpow_add, hk, mul_comm])
      a.property b
    change D (S (a * b)) - (-1 : ℤˣ) • S (D (a * b)) =
      (D (S a) - (-1 : ℤˣ) • S (D a)) * b +
        ((-1 : ℤˣ) ^ p * (-1 : ℤˣ) ^ p) • (a * (D (S b) - (-1 : ℤˣ) • S (D b))) at h
    simpa only [Int.units_mul_self, one_smul, Units.smul_def, Units.val_neg, Units.val_one,
      neg_zsmul, one_zsmul, sub_neg_eq_add] using h
  | add x y hx hy =>
    simp only [add_mul, map_add]
    rw [add_add_add_comm (D (S (x * b))), hx, hy]
    simp only [add_mul]
    abel

/-- The unnormalized homotopy identity. Each generator contributes one, including
a generator of degree two. -/
theorem anticommutator_of_mem_lengthPiece (hk : (-1 : ℤˣ) ^ k = -1)
    (hj : (-1 : ℤˣ) ^ j = -1) (h : ∀ x, d (s x) + s (d x) = x)
    {n : ℕ} {a : SignedSym G} (ha : a ∈ lengthPiece G n) :
    D (S a) + S (D a) = n • a := by
  refine length_induction G (P := fun n a ↦ D (S a) + S (D a) = n • a) ?_ ?_ ?_ ha
  · intro r
    simp
  · intro n a b ha hb
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, ha, hb, smul_add]
  · intro n x a ih
    rw [anticommutator_mul d hd s hs hk hj, ih, endDerivation_generator,
      endDerivation_generator, endDerivation_generator, endDerivation_generator, ← map_add,
      h, mul_smul_comm, add_smul, one_smul, add_comm]

end TauCeti.SignedSym
