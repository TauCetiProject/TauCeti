/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Derivation
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.WordLength
import TauCeti.RingTheory.GradedAlgebra.SignedDerivation.Generators

/-!
# Endomorphisms of the generators of a free graded-commutative algebra

A homogeneous endomorphism of the generators extends to a signed derivation of the same
degree, preserving word length. Extension respects the graded commutator. The identity
endomorphism extends to the Euler derivation, which acts on words of length `n` by `n`.
-/

public section

noncomputable section

namespace TauCeti.SignedSym

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {ι : Type*} [DecidableEq ι] [CommSemiring ι] [Module ι (Additive ℤˣ)]
  {G : InternalGrading R V ι} {k : ι}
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

theorem endDerivation_mul {p : ι} {a : SignedSym G} (ha : a ∈ signedSymPiece G p)
    (b : SignedSym G) :
    endDerivation d hd (a * b) =
      endDerivation d hd a * b + ((-1 : ℤˣ) ^ (k * p)) • (a * endDerivation d hd b) :=
  liftDerivation_mul _ ha b

theorem endDerivation_mul_of_odd (hk : (-1 : ℤˣ) ^ k = -1)
    {p : ι} {a : SignedSym G} (ha : a ∈ signedSymPiece G p) (b : SignedSym G) :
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

section ZeroDegree

variable {f : Module.End R V} (hf : LinearMap.IsHomogeneous f G.piece G.piece 0)

/-- A degree-zero endomorphism extends by the unsigned Leibniz rule. -/
theorem endDerivation_mul_of_degree_zero (a b : SignedSym G) :
    endDerivation f hf (a * b) = endDerivation f hf a * b + a * endDerivation f hf b := by
  induction a using DirectSum.Decomposition.inductionOn (signedSymPiece G) with
  | zero => simp
  | homogeneous a =>
    simpa using endDerivation_mul f hf a.property b
  | add x y hx hy =>
    simp only [add_mul, map_add, hx, hy]
    abel

/-- The derivation that sends each generator to itself acts by word length. -/
theorem endDerivation_id_of_mem_lengthPiece
    {n : ℕ} {a : SignedSym G} (ha : a ∈ lengthPiece G n) :
    endDerivation LinearMap.id (LinearMap.isHomogeneous_id G.piece) a = n • a := by
  refine length_induction G
    (P := fun n a ↦
      endDerivation LinearMap.id (LinearMap.isHomogeneous_id G.piece) a = n • a) ?_ ?_ ?_ ha
  · intro r
    simp
  · intro n a b ha hb
    rw [map_add, ha, hb, smul_add]
  · intro n x a ih
    rw [endDerivation_mul_of_degree_zero (LinearMap.isHomogeneous_id G.piece),
      endDerivation_generator, LinearMap.id_apply,
      ih, mul_smul_comm, add_smul, one_smul, add_comm]

end ZeroDegree

variable {j : ι} (s : Module.End R V) (hs : LinearMap.IsHomogeneous s G.piece G.piece j)

local notation "D" => endDerivation d hd
local notation "S" => endDerivation s hs

local notation "σ" => ((-1 : ℤˣ) ^ (k * j))

-- Evaluate the commutator before specializing to the quotient algebra. On the quotient
-- the pointwise unit action and the one induced by integer scaling have different heads.
private theorem sub_smul_comp_apply {A : Type*} [AddCommGroup A] [Module R A]
    (u v : Module.End R A) (c : ℤˣ) (x : A) :
    (u ∘ₗ v - c • (v ∘ₗ u)) x = u (v x) - c • v (u x) := by
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]

omit [Module ι (Additive ℤˣ)] in
include hd hs in
/-- The graded commutator has degree the sum of the shifts. -/
theorem isHomogeneous_comp_sub_smul_comp (c : ℤˣ) :
    LinearMap.IsHomogeneous (d ∘ₗ s - c • (s ∘ₗ d)) G.piece G.piece (k + j) := by
  refine LinearMap.isHomogeneous_def.2 ?_
  intro p x hx
  rw [sub_smul_comp_apply]
  apply Submodule.sub_mem
  · simpa only [add_assoc, add_comm j k] using hd.map_mem (hs.map_mem hx)
  · rw [Units.smul_def]
    apply Submodule.smul_of_tower_mem
    simpa only [add_assoc] using hs.map_mem (hd.map_mem hx)

/-- The commutator of the extensions is determined by the commutator on generators.
Only the signs of the two target degrees have to agree. -/
theorem comp_sub_smul_comp_eq_endDerivation {l : ι} {f : Module.End R V}
    (hf : LinearMap.IsHomogeneous f G.piece G.piece l)
    (hl : (-1 : ℤˣ) ^ (k + j) = (-1 : ℤˣ) ^ l)
    (h : ∀ x, d (s x) - σ • s (d x) = f x) :
    D ∘ₗ S - σ • (S ∘ₗ D) = endDerivation f hf := by
  refine eq_of_signedLeibniz_of_adjoin_eq_top (𝒜 := signedSymPiece G)
    (s := fun p ↦ (-1 : ℤˣ) ^ (l * p)) ?_ (endDerivation_mul f hf)
    (adjoin_range_generator G) (Set.forall_mem_range.2 ?_)
  · intro p a ha b
    have hsign : (-1 : ℤˣ) ^ (l * p) = (-1 : ℤˣ) ^ (k * p) * (-1 : ℤˣ) ^ (j * p) := by
      rw [uzpow_mul, ← hl, ← uzpow_mul, add_mul, uzpow_add]
    rw [hsign]
    exact comp_sub_smul_comp_mul_of_leibniz (signedSymPiece G) σ
      (isHomogeneous_endDerivation d hd).map_mem (isHomogeneous_endDerivation s hs).map_mem
      (endDerivation_mul d hd) (endDerivation_mul s hs)
      (fun i ↦ by rw [mul_add, uzpow_add, mul_comm])
      (fun i ↦ by rw [mul_add, uzpow_add, mul_comm j k, mul_comm]) ha b
  · intro x
    rw [sub_smul_comp_apply]
    simp only [endDerivation_generator, ← h, map_sub, Units.smul_def, map_zsmul]

/-- Extension to the signed symmetric algebra preserves the graded commutator. -/
theorem endDerivation_comp_sub_smul_comp (a : SignedSym G) :
    D (S a) - σ • S (D a) =
      endDerivation (d ∘ₗ s - σ • (s ∘ₗ d))
        (isHomogeneous_comp_sub_smul_comp d hd s hs σ) a := by
  have h := comp_sub_smul_comp_eq_endDerivation d hd s hs
    (isHomogeneous_comp_sub_smul_comp d hd s hs σ) rfl (fun _ ↦ rfl)
  simpa only [sub_smul_comp_apply] using LinearMap.congr_fun h a

/-- For commuting generators, a degree-zero extension commutes with every extension. -/
theorem endDerivation_commute {f : Module.End R V}
    (hf : LinearMap.IsHomogeneous f G.piece G.piece 0)
    (h : ∀ x, d (f x) = f (d x)) (a : SignedSym G) :
    D (endDerivation f hf a) = endDerivation f hf (D a) := by
  have hz : LinearMap.IsHomogeneous (0 : Module.End R V) G.piece G.piece k :=
    LinearMap.isHomogeneous_def.2 fun _ _ _ ↦ Submodule.zero_mem _
  have he := comp_sub_smul_comp_eq_endDerivation d hd f hf hz (by simp) (by simp [h])
  have hzero : endDerivation 0 hz = 0 :=
    eq_zero_of_signedLeibniz_of_adjoin_eq_top (𝒜 := signedSymPiece G)
      (endDerivation_mul 0 hz) (adjoin_range_generator G) (Set.forall_mem_range.2 (by simp))
  rw [hzero] at he
  simpa [Units.smul_def, sub_eq_zero] using LinearMap.congr_fun he a

-- The two shifts must have the same parity on a nonzero module. We do not assume
-- cancellation of the grading monoid: apply the sign character before cancelling.
include hd hs in
private theorem subsingleton_of_sign_ne
    (hne : (-1 : ℤˣ) ^ k ≠ (-1 : ℤˣ) ^ j)
    (h : ∀ x, d (s x) + s (d x) = x) : Subsingleton V := by
  have hz (x : V) : x = 0 := by
    induction x using DirectSum.Decomposition.inductionOn G.piece with
    | zero => rfl
    | add x y hx hy => rw [hx, hy, add_zero]
    | @homogeneous p x =>
      have hi : p + k + j ≠ p := by
        intro he
        have hsign := congrArg (fun q : ι ↦ (-1 : ℤˣ) ^ q) he
        rw [uzpow_add, uzpow_add, mul_assoc] at hsign
        have hm := mul_left_cancel (hsign.trans (mul_one _).symm)
        apply hne
        exact mul_right_cancel (hm.trans (Int.units_mul_self ((-1 : ℤˣ) ^ j)).symm)
      have hx : x.val ∈ G.piece (p + k + j) := by
        rw [← h x.val]
        refine Submodule.add_mem _ ?_ (hs.map_mem (hd.map_mem x.property))
        simpa only [add_right_comm p j k] using hd.map_mem (hs.map_mem x.property)
      rw [← DirectSum.decompose_of_mem_same G.piece x.property,
        DirectSum.decompose_of_mem_ne _ hx hi]
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

/-- If a pair contracts the identity and the reverse map is odd, the anticommutator
of their extensions acts as multiplication by word length. -/
theorem endDerivation_endDerivation_add_of_mem_lengthPiece
    (hj : (-1 : ℤˣ) ^ j = -1)
    (h : ∀ x, d (s x) + s (d x) = x) {n : ℕ} {a : SignedSym G}
    (ha : a ∈ lengthPiece G n) :
    D (S a) + S (D a) = n • a := by
  by_cases hk : (-1 : ℤˣ) ^ k = -1
  · exact of_odd hk
  have := subsingleton_of_sign_ne d hd s hs (by rwa [hj]) h
  -- With no nonzero generators, every word of positive length vanishes.
  refine length_induction G (P := fun n a ↦ D (S a) + S (D a) = n • a) ?_ ?_ ?_ ha
  · intro r
    simp
  · intro n a b ha hb
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, ha, hb, smul_add]
  · intro n x a _
    rw [Subsingleton.elim x (0 : V)]
    simp
where
  of_odd (hk : (-1 : ℤˣ) ^ k = -1) : D (S a) + S (D a) = n • a := by
    have h₀ : LinearMap.IsHomogeneous (LinearMap.id : Module.End R V) G.piece G.piece 0 :=
      LinearMap.isHomogeneous_id G.piece
    have he := comp_sub_smul_comp_eq_endDerivation d hd s hs h₀
      (by rw [uzpow_add, hk, hj, Int.units_mul_self, uzpow_zero]) (by
        intro x
        rw [uzpow_mul, hk, hj]
        simpa [Units.smul_def] using h x)
    rw [← endDerivation_id_of_mem_lengthPiece ha]
    have he' := LinearMap.congr_fun he a
    rw [sub_smul_comp_apply, uzpow_mul, hk, hj] at he'
    simpa [Units.smul_def] using he'

end TauCeti.SignedSym
