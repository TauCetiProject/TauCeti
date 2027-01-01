/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.Matrix.Diagonal

/-!
# The radicals of `gl n K` and `sl n K`

`TauCeti/Algebra/Lie/GeneralLinear/Basic.lean` identifies the centre of `gl n R` (the scalar
matrices) and its derived ideal (`sl n R`), and shows that the two are complementary submodules as
soon as the size of the matrices is invertible. This file proves the reductivity criterion itself,
Mathlib's `LieAlgebra.HasCentralRadical`: over a field in which `2 ≠ 0`, the solvable radical of
`gl n K` **is** its centre. This makes the reductive vocabulary applicable to `gl n`, whose Killing
form is degenerate.

The same structure shows that `sl n K` has trivial radical when `2` and the nonempty matrix size
are nonzero. In characteristic zero this is registered as an instance, so Cartan's criterion makes
the Killing-form API available by typeclass synthesis.

The proof is the structure of the Lie ideals of `gl n K`. The centre is always an abelian, hence
solvable, ideal, so it is contained in the radical. For the other inclusion, every solvable ideal
must consist of scalar matrices, and that is a consequence of the sharper statement
`LieIdeal.slIdeal_le_of_notMem_center`: **a Lie ideal containing a single non-central matrix already
contains all of `sl n K`**. Since `sl n K` is perfect (`TauCeti.lie_slIdeal_slIdeal`) and nonzero as
soon as there are two indices, it is not solvable, so no solvable ideal reaches outside the centre.

The ideal-generation argument runs through matrix units, and only two brackets are needed.
Bracketing against a diagonal matrix rescales a matrix unit,
`⁅diagonal d, Eₚq c⁆ = Eₚq ((dₚ - d_q) c)` (`Matrix.IsDiag.lie_single`), which extracts
`Eₚq` from any diagonal element separating the indices `p` and `q`.
Bracketing twice against `Eⱼᵢ` annihilates everything except one entry, `(ad Eⱼᵢ)² x = Eⱼᵢ (-2 xᵢⱼ)`
(`Matrix.lie_single_lie_single_of_ne`), which extracts `Eⱼᵢ` from any element with a nonzero
`(i, j)` entry (`LieIdeal.single_mem_of_isUnit_apply`). A non-central matrix is either non-diagonal,
and then the second bracket applies, or diagonal with two distinct entries, and then the first does.
Once one off-diagonal matrix unit lies in the ideal, so does the difference of diagonal units
`E_bb - Eₐₐ = ⁅E_bₐ, Eₐb⁆`, which separates `b` from every other index; that produces every unit in
the row and the column of `b`, then every difference of diagonal units, and finally, by the first
bracket again, all the remaining units.

## Main results

* `LieIdeal.slIdeal_le_of_notMem_center`: **a Lie ideal of `gl n K` containing a non-central matrix
  contains `sl n K`**; equivalently `LieIdeal.slIdeal_le_or_le_center`, every Lie ideal of `gl n K`
  either contains `sl n K` or consists of scalar matrices.
* `TauCeti.lie_slIdeal_slIdeal`: **`sl n R` is perfect**, `⁅sl n R, sl n R⁆ = sl n R`, whenever `2`
  is invertible in `R`, whence `TauCeti.not_isSolvable_slIdeal`: it is not solvable when `R` is
  nontrivial and there are at least two indices.
* `TauCeti.radical_matrix_eq_center` and `TauCeti.hasCentralRadical_matrix`: **`gl n K` is
  reductive**, its radical being its centre.
* `TauCeti.hasTrivialRadical_sl`: **`sl n K` has trivial radical** when `2` and the nonempty
  matrix size are nonzero; the characteristic-zero case is a named instance.

## Implementation notes

The hypothesis `(2 : K) ≠ 0` is genuinely needed, and not an artefact of the bracket computations:
in `gl 2 (ZMod 2)` the span of `E₁₂` and the identity matrix is a Lie ideal containing a non-central
element but not `E₂₁`, and there `sl 2 (ZMod 2)` is nilpotent, so it is a solvable ideal strictly
larger than the centre. No invertibility of the size of the matrices is needed, however: the
statement is proved uniformly in the index type, the case of at most one index being the abelian
one, where the radical and the centre are both everything.

The results about ideals containing a non-central matrix are stated over a field, because extracting
a first matrix unit divides by an arbitrary nonzero matrix entry or difference of diagonal entries.
The steps that divide by units alone, `LieIdeal.single_mem_of_diagonal_mem`,
`LieIdeal.single_mem_of_isUnit_apply` and `LieIdeal.slIdeal_le_of_single_mem`, are stated over a
commutative ring. The matrix-unit bracket identities need only a ring, and perfectness of `sl n R` —
which divides by `2` alone — is stated over a commutative ring in which `2` is a unit,
non-solvability adding only `Nontrivial R`; the radical computation specialises these to a field.

The bracket against a diagonal matrix comes from `Matrix.IsDiag.lie_single`.
The matrix-unit bracket identities are supplied by
`TauCeti/Algebra/Lie/Matrix/Single.lean`.

## References

* J. Dixmier, *Enveloping Algebras*, AMS GSM 11 (1996), Section 1.6 (reductive Lie algebras).
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer GTM 9 (1972),
  Section 1.2 (the ideals of the classical linear Lie algebras).
-/

public section

namespace TauCeti

open Matrix LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} {n : Type*} [DecidableEq n] [Fintype n]

/-! ### Matrix units inside a Lie ideal -/

/-- **A diagonal element of a Lie ideal separating two indices contributes their matrix unit.** Over
a commutative ring the two diagonal entries have to differ by a unit; over a field this only says
that they are different. -/
theorem _root_.LieIdeal.single_mem_of_diagonal_mem [CommRing R] (I : LieIdeal R (Matrix n n R))
    {d : n → R} (hd : diagonal d ∈ I) {p q : n} (hpq : IsUnit (d p - d q)) (c : R) :
    single p q c ∈ I := by
  obtain ⟨t, ht⟩ := hpq.exists_right_inv
  have hmem := lie_mem_left R (Matrix n n R) I _ (single p q (t * c)) hd
  rwa [(isDiag_diagonal d).lie_single, diagonal_apply_eq, diagonal_apply_eq, smul_single,
    smul_eq_mul, ← mul_assoc, ht, one_mul] at hmem

/-- **A Lie ideal containing a difference of diagonal matrix units contains the matrix unit between
any two indices that the difference separates by a unit**, the separation being read off from the
diagonal entries of `Eₐₐ - E_bb`.

This is the shape in which the generation argument below applies
`LieIdeal.single_mem_of_diagonal_mem`, so it stays private. -/
private theorem single_mem_of_single_self_sub_single_self_mem [CommRing R]
    (I : LieIdeal R (Matrix n n R)) {a b : n} (hmem : single a a (1 : R) - single b b (1 : R) ∈ I)
    {p q : n} (hpq : IsUnit ((single a a (1 : R) - single b b (1 : R)) p p
      - (single a a (1 : R) - single b b (1 : R)) q q)) (c : R) :
    single p q c ∈ I := by
  rw [← Matrix.diagonal_single a (1 : R), ← Matrix.diagonal_single b (1 : R),
    Matrix.diagonal_sub] at hmem hpq
  rw [diagonal_apply_eq, diagonal_apply_eq] at hpq
  exact I.single_mem_of_diagonal_mem hmem hpq c

/-- **An element of a Lie ideal with an invertible off-diagonal entry contributes the transposed
matrix unit there**, if `2` is invertible. Over a field the entry only has to be nonzero. -/
theorem _root_.LieIdeal.single_mem_of_isUnit_apply [CommRing R] (I : LieIdeal R (Matrix n n R))
    (htwo : IsUnit (2 : R)) {x : Matrix n n R} (hx : x ∈ I) {i j : n} (hij : i ≠ j)
    (hxij : IsUnit (x i j)) (c : R) : single j i c ∈ I := by
  obtain ⟨t, ht⟩ := (htwo.mul hxij).neg.exists_left_inv
  have h : single j i (-(2 * x i j)) ∈ I := by
    have h := I.lie_mem (x := single j i (1 : R)) (I.lie_mem (x := single j i (1 : R)) hx)
    rwa [Matrix.lie_single_lie_single_of_ne hij] at h
  simpa only [smul_single, smul_eq_mul, mul_assoc, ht, mul_one] using
    SMulMemClass.smul_mem (c * t) h

/-- The off-diagonal case of `LieIdeal.slIdeal_le_of_single_mem`: if `2` is invertible, a Lie ideal
of `gl n R` containing `Eₐb` for some `a ≠ b` contains every trace-zero matrix. -/
private theorem slIdeal_le_of_single_mem_of_ne [CommRing R] (I : LieIdeal R (Matrix n n R))
    (htwo : IsUnit (2 : R)) {a b : n} (hab : a ≠ b) (hmem : single a b (1 : R) ∈ I) :
    slIdeal R n ≤ I := by
  -- The difference of diagonal units `E_bb - Eₐₐ` lies in the ideal.
  have hsub : single b b (1 : R) - single a a (1 : R) ∈ I := by
    have h := I.lie_mem (x := single b a (1 : R)) hmem
    rwa [Matrix.lie_single_single_eq_sub b a 1] at h
  -- Hence every matrix unit in the row and in the column of `b`.
  have hrow : ∀ p : n, p ≠ b → ∀ c : R, single b p c ∈ I ∧ single p b c ∈ I := by
    intro p hpb c
    have hsep : IsUnit ((single b b (1 : R) - single a a (1 : R)) b b
        - (single b b (1 : R) - single a a (1 : R)) p p) := by
      rcases eq_or_ne p a with rfl | hpa
      · simpa [hpb, hpb.symm, one_add_one_eq_two] using htwo
      · simp [hab, hpb.symm, hpa.symm]
    exact ⟨single_mem_of_single_self_sub_single_self_mem I hsub hsep c,
      single_mem_of_single_self_sub_single_self_mem I hsub
        (by simpa only [neg_sub] using hsep.neg) c⟩
  -- Hence every difference of diagonal units.
  have hdiff : ∀ (p q : n) (c : R), single p p c - single q q c ∈ I := by
    have key : ∀ (p : n) (c : R), single p p c - single b b c ∈ I := by
      intro p c
      rcases eq_or_ne p b with hpb | hpb
      · rw [hpb]
        simp
      · have h := I.lie_mem (x := single p b c) (hrow p hpb 1).1
        rwa [Matrix.lie_single_single_eq_sub p b c] at h
    intro p q c
    have h := sub_mem (key p c) (key q c)
    rwa [sub_sub_sub_cancel_right] at h
  -- Hence every off-diagonal unit, and so all of `sl n R`.
  have hoff : ∀ {p q : n}, p ≠ q → ∀ c : R, single p q c ∈ I := by
    intro p q hpq c
    rcases eq_or_ne q b with hqb | hqb
    · rw [hqb] at hpq ⊢
      exact (hrow p hpq c).2
    rcases eq_or_ne p b with hpb | hpb
    · rw [hpb] at hpq ⊢
      exact (hrow q (Ne.symm hpq) c).1
    have hsep : IsUnit ((single p p (1 : R) - single b b (1 : R)) p p
        - (single p p (1 : R) - single b b (1 : R)) q q) := by
      simp [hpb.symm, hqb.symm, hpq]
    exact single_mem_of_single_self_sub_single_self_mem I (hdiff p b 1) hsep c
  intro A hA
  rw [← LieSubmodule.mem_toSubmodule]
  exact mem_of_trace_eq_zero_of_single_mem (fun hpq c => hoff hpq c) (fun p q c => hdiff p q c)
    (mem_slIdeal_iff.mp hA)

/-- **One matrix unit generates `sl n R`** when `2` is invertible: a Lie ideal of `gl n R`
containing any `Eₐb`, on or off the diagonal, contains every trace-zero matrix. -/
theorem _root_.LieIdeal.slIdeal_le_of_single_mem [CommRing R] (I : LieIdeal R (Matrix n n R))
    (htwo : IsUnit (2 : R)) {a b : n} (hmem : single a b (1 : R) ∈ I) : slIdeal R n ≤ I := by
  -- A diagonal unit `Eₐₐ` contributes `Eₚₐ = ⁅Eₚₐ, Eₐₐ⁆` for any other index `p`.
  rcases eq_or_ne a b with rfl | hab
  · rcases subsingleton_or_nontrivial n with hn | hn
    · intro A hA
      have hA0 : A = 0 := by
        ext i j
        obtain rfl := Subsingleton.elim i j
        simpa [Matrix.trace, Fintype.sum_subsingleton _ i] using mem_slIdeal_iff.mp hA
      exact hA0 ▸ zero_mem I
    · obtain ⟨p, hp⟩ := exists_ne a
      have h := I.lie_mem (x := single p a (1 : R)) hmem
      rw [Matrix.lie_single_single] at h
      exact slIdeal_le_of_single_mem_of_ne I htwo hp (by simpa [hp, hp.symm] using h)
  · exact slIdeal_le_of_single_mem_of_ne I htwo hab hmem

section Ideals

variable {K : Type*} [Field K] (I : LieIdeal K (Matrix n n K))

/-- **A Lie ideal of `gl n K` containing a non-central matrix contains `sl n K`.** -/
theorem _root_.LieIdeal.slIdeal_le_of_notMem_center (htwo : (2 : K) ≠ 0) {x : Matrix n n K}
    (hxI : x ∈ I) (hx : x ∉ LieAlgebra.center K (Matrix n n K)) : slIdeal K n ≤ I := by
  by_cases hoff : ∀ i j : n, i ≠ j → x i j = 0
  · -- `x` is diagonal, and not a scalar, so two of its diagonal entries differ.
    have hx' : x = diagonal fun k ↦ x k k :=
      (Matrix.IsDiag.diagonal_diag fun _ _ hij ↦ hoff _ _ hij).symm
    have hxd : (diagonal fun k => x k k) ∈ I := hx' ▸ hxI
    obtain ⟨p, q, hpq⟩ : ∃ p q : n, x p p ≠ x q q := by
      by_contra hcon
      have hall : ∀ p q : n, x p p = x q q := by simpa using hcon
      refine hx (mem_center_matrix_iff.mpr ?_)
      rcases isEmpty_or_nonempty n with hempty | hne
      · have := hempty
        exact ⟨0, by rw [Subsingleton.elim x 0, zero_smul]⟩
      · obtain ⟨k⟩ := hne
        refine ⟨x k k, ?_⟩
        rw [Matrix.smul_one_eq_diagonal]
        exact hx'.trans (congrArg diagonal (funext fun i ↦ hall i k))
    exact I.slIdeal_le_of_single_mem (isUnit_iff_ne_zero.mpr htwo)
      (I.single_mem_of_diagonal_mem hxd (sub_ne_zero.mpr hpq).isUnit 1)
  · obtain ⟨i, j, hij, hxij⟩ : ∃ i j : n, i ≠ j ∧ x i j ≠ 0 := by simpa using hoff
    exact I.slIdeal_le_of_single_mem (isUnit_iff_ne_zero.mpr htwo)
      (I.single_mem_of_isUnit_apply (isUnit_iff_ne_zero.mpr htwo) hxI hij
        (isUnit_iff_ne_zero.mpr hxij) 1)

/-- **The Lie ideals of `gl n K` are the scalar ones and those containing `sl n K`.** -/
theorem _root_.LieIdeal.slIdeal_le_or_le_center (htwo : (2 : K) ≠ 0) :
    slIdeal K n ≤ I ∨ I ≤ LieAlgebra.center K (Matrix n n K) := by
  by_cases hle : I ≤ LieAlgebra.center K (Matrix n n K)
  · exact Or.inr hle
  · obtain ⟨x, hxI, hx⟩ := not_le_iff_exists_mem_notMem.mp hle
    exact Or.inl (I.slIdeal_le_of_notMem_center htwo hxI hx)

end Ideals

/-! ### `sl n K` is perfect, hence not solvable -/

section Perfect

variable [CommRing R]

/-- **`sl n R` is perfect** whenever `2` is invertible in `R`: `⁅sl n R, sl n R⁆ = sl n R`.

Each off-diagonal matrix unit is `Eₚq c = ⁅Eₚₚ - E_qq, Eₚq (t c)⁆` for an inverse `t` of `2`, and
each difference of diagonal units is `Eₚₚ c - E_qq c = ⁅Eₚq c, E_qₚ⁆`; all four factors have trace
zero. -/
theorem lie_slIdeal_slIdeal (htwo : IsUnit (2 : R)) :
    ⁅slIdeal R n, slIdeal R n⁆ = slIdeal R n := by
  obtain ⟨t, ht⟩ := htwo.exists_left_inv
  refine le_antisymm (LieSubmodule.lie_le_right _ _) fun A hA => ?_
  rw [← LieSubmodule.mem_toSubmodule]
  refine mem_of_trace_eq_zero_of_single_mem ?_ ?_ (mem_slIdeal_iff.mp hA)
  · intro p q hpq c
    have hx : single p p (1 : R) - single q q (1 : R) ∈ slIdeal R n := by simp [mem_slIdeal_iff]
    have hy : single p q (t * c) ∈ slIdeal R n := by simp [mem_slIdeal_iff, hpq]
    have h := LieSubmodule.lie_mem_lie hx hy
    rw [Matrix.lie_single_self_sub_single_self_single hpq, ← mul_assoc, mul_comm (2 : R) t, ht,
      one_mul] at h
    exact h
  · intro p q c
    rcases eq_or_ne p q with rfl | hpq
    · simp
    have hx : single p q c ∈ slIdeal R n := by simp [mem_slIdeal_iff, hpq]
    have hy : single q p (1 : R) ∈ slIdeal R n := by simp [mem_slIdeal_iff, hpq.symm]
    have h := LieSubmodule.lie_mem_lie hx hy
    rw [Matrix.lie_single_single_eq_sub p q c] at h
    exact h

/-- `sl n R` is nonzero over a nontrivial ring as soon as there are two indices. -/
theorem slIdeal_ne_bot [Nontrivial n] [Nontrivial R] : slIdeal R n ≠ ⊥ := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne n
  intro hbot
  have hmem : single p q (1 : R) ∈ slIdeal R n := by simp [mem_slIdeal_iff, hpq]
  rw [hbot, LieSubmodule.mem_bot] at hmem
  have happ : single p q (1 : R) p q = (0 : Matrix n n R) p q := by rw [hmem]
  simp at happ

/-- **`sl n R` is not solvable** when `2` is invertible in a nontrivial `R` and there are at least
two indices: it is perfect and nonzero, so its derived series is constant. -/
theorem not_isSolvable_slIdeal [Nontrivial n] [Nontrivial R] (htwo : IsUnit (2 : R)) :
    ¬ LieAlgebra.IsSolvable (slIdeal R n) := by
  intro hsolv
  have hconst : ∀ m : ℕ, derivedSeriesOfIdeal R (Matrix n n R) m (slIdeal R n) = slIdeal R n := by
    intro m
    induction m with
    | zero => rw [derivedSeriesOfIdeal_zero]
    | succ m ih => rw [derivedSeriesOfIdeal_succ, ih, lie_slIdeal_slIdeal htwo]
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable R (slIdeal R n)
  rw [LieIdeal.derivedSeries_eq_bot_iff, hconst k] at hk
  exact slIdeal_ne_bot hk

end Perfect

/-! ### The radical of `gl n K` -/

section Radical

variable {K : Type*} [Field K]

/-- **The radical of `gl n K` is its centre**, for any field in which `2 ≠ 0`: `gl n K` is
reductive.

Every solvable Lie ideal consists of scalar matrices, since an ideal containing a non-central matrix
contains the non-solvable `sl n K` (`LieIdeal.slIdeal_le_of_notMem_center`), and conversely the
centre is itself a solvable ideal. -/
theorem radical_matrix_eq_center (htwo : (2 : K) ≠ 0) :
    radical K (Matrix n n K) = LieAlgebra.center K (Matrix n n K) := by
  refine le_antisymm (sSup_le ?_) (center_le_radical K (Matrix n n K))
  intro I hI
  rw [Set.mem_ofPred_eq] at hI
  by_contra hIc
  obtain ⟨x, hxI, hx⟩ := not_le_iff_exists_mem_notMem.mp hIc
  rcases subsingleton_or_nontrivial n with hn | hn
  · simp only [center_matrix_eq_top, LieSubmodule.mem_top, not_true_eq_false] at hx
  exact not_isSolvable_slIdeal (isUnit_iff_ne_zero.mpr htwo)
    (LieAlgebra.le_solvable_ideal_solvable (I.slIdeal_le_of_notMem_center htwo hxI hx) hI)

/-- **`gl n K` is reductive**, for any field in which `2 ≠ 0`. -/
theorem hasCentralRadical_matrix (htwo : (2 : K) ≠ 0) :
    LieAlgebra.HasCentralRadical K (Matrix n n K) :=
  ⟨radical_matrix_eq_center htwo⟩

/-- Over a field of characteristic zero — the setting of the reductive structure theory — `gl n K`
is reductive with no side hypothesis. -/
instance [CharZero K] : LieAlgebra.HasCentralRadical K (Matrix n n K) :=
  hasCentralRadical_matrix two_ne_zero

end Radical

/-! ### Semisimplicity of the special linear Lie algebra -/

section SpecialLinear

variable (K : Type*) [Field K]
variable (n : Type*) [Fintype n] [DecidableEq n]

/-- If the size of nonempty matrices is invertible, the inclusion of an ideal of `sl n` into `gl n`
has ideal range. Scalar matrices commute with the image, while the `sl n` summand preserves the
ideal. -/
private theorem slIncl_isIdealMorphism [CommRing R]
    (hn : Nonempty n → IsUnit (Fintype.card n : R)) (J : LieIdeal R (SpecialLinear.sl n R)) :
    ((SpecialLinear.sl n R).incl.comp J.incl).IsIdealMorphism := by
  rw [LieHom.isIdealMorphism_iff]
  intro A y
  obtain ⟨X, r, rfl⟩ := exists_sl_add_smul_one_eq hn A
  refine ⟨⟨⁅X, (y : SpecialLinear.sl n R)⁆, J.lie_mem y.property⟩, ?_⟩
  simp [LieRing.of_associative_ring_bracket, add_mul, mul_add]

/-- **The special linear Lie algebra has trivial radical.** If `2` and, for nonempty `n`, the
cardinality of `n` are nonzero, a solvable ideal of `sl n` maps to a solvable ideal of `gl n`,
hence lies in the scalar matrices. Its image also lies in the complementary derived ideal `sl n`,
so the original ideal vanishes. -/
theorem hasTrivialRadical_sl (htwo : (2 : K) ≠ 0)
    (hn : Nonempty n → (Fintype.card n : K) ≠ 0) :
    LieAlgebra.HasTrivialRadical K (SpecialLinear.sl n K) := by
  rw [LieAlgebra.hasTrivialRadical_iff_no_solvable_ideals]
  intro J hJ
  rw [eq_bot_iff]
  intro x hx
  let f : J →ₗ⁅K⁆ Matrix n n K := (SpecialLinear.sl n K).incl.comp J.incl
  have hf : f.IsIdealMorphism := slIncl_isIdealMorphism n (fun h ↦ isUnit_iff_ne_zero.mpr (hn h)) J
  have hsolv : LieAlgebra.IsSolvable f.idealRange := by
    let _ : LieAlgebra.IsSolvable J := hJ
    -- The Lie structure of a Lie ideal is by definition that of its underlying subalgebra
    -- (`LieIdeal.lieAlgebra`), so solvability transfers along `hf.eq : f.idealRange = f.range`.
    change LieAlgebra.IsSolvable (f.idealRange : LieSubalgebra K (Matrix n n K))
    rw [hf.eq]
    infer_instance
  have hcenter : f ⟨x, hx⟩ ∈ LieAlgebra.center K (Matrix n n K) := by
    rw [← radical_matrix_eq_center htwo]
    exact (LieIdeal.solvable_iff_le_radical K _ f.idealRange).mp hsolv
      (f.mem_idealRange ⟨x, hx⟩)
  cases isEmpty_or_nonempty n with
  | inl hn' =>
      let _ := hn'
      exact Subsingleton.elim _ _
  | inr hn' =>
      let _ := hn'
      let _ : Invertible (Fintype.card n : K) := invertibleOfNonzero (hn hn')
      have hderived : f ⟨x, hx⟩ ∈ (derivedSeries K (Matrix n n K) 1).toSubmodule := by
        rw [derivedSeries_one_eq_slIdeal K n, LieSubmodule.mem_toSubmodule, mem_slIdeal_iff]
        exact x.property
      have hzero : f ⟨x, hx⟩ = 0 :=
        (isCompl_center_derivedSeries_one_matrix K n).disjoint.le_bot ⟨hcenter, hderived⟩
      apply Subtype.ext
      simpa only [f, LieHom.coe_comp, Function.comp_apply, LieSubalgebra.coe_incl,
        LieIdeal.incl_apply, ZeroMemClass.coe_zero] using hzero

/-- In characteristic zero, `sl n` has trivial radical. -/
instance instHasTrivialRadicalSl [CharZero K] :
    LieAlgebra.HasTrivialRadical K (SpecialLinear.sl n K) :=
  hasTrivialRadical_sl K n two_ne_zero fun h ↦ by
    let _ := h
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

end SpecialLinear

end TauCeti
