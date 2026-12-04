/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Extension.ResidueField

/-!
# Linear independence at a place and the single-place bound `e · f ≤ [F' : F]`

Let `F' / k'` be a field extension lying over `F / k`, with `F'` algebraic over `F`, and let `P'`
be a place of `F' / k'` lying over `P = P'.restrict k F` of `F / k`.

The main theorem is the bound `e(P' ∣ P) · f(P' ∣ P) ≤ [F' : F]`: residues of elements of `𝒪_{P'}`
that are independent over `F_P`, multiplied by the powers `t^j` of a prime element for `P'` with
`0 ≤ j < e`, are independent over `F`, because the orders of the resulting blocks are pairwise
distinct modulo `e`. In particular, for finite `F' / F` the residue field extension `F'_{P'} / F_P`
is finite-dimensional, so `1 ≤ f(P' ∣ P)` and both `e(P' ∣ P)` and `f(P' ∣ P)` are bounded by
`[F' : F]`.

The file also records finite-order expansions modulo `P'.filtration n` for functions regular at
`P'`, and linear independence over a subfield `F₁` of families of functions with poles at distinct
places over a single place `P₁` of `F₁`.

## Main results

* `TauCeti.Place.linearIndependent_mul_pow_of_linearIndependent_residue`: the independence
  statement carrying the fundamental inequality, together with the three ingredients of its
  proof — `TauCeti.Place.ord_sum_eq_zero_of_isUnit`,
  `TauCeti.Place.sum_ne_zero_of_linearIndependent_residue` and
  `TauCeti.Place.ramificationIdx_dvd_ord_sum_of_linearIndependent_residue` — and the
  ultrametric estimate `TauCeti.Place.sum_ne_zero_of_ord_eq_mul_add_natCast` with
  `TauCeti.Place.ord_sum_le_of_ord_eq_mul_add_natCast` that combines them.
* `TauCeti.Place.exists_sub_sum_mem_filtration`: expansion to finite order. If residues of
  `u i ∈ 𝒪_{P'}` span `F'_{P'}` over `F_P` and `t` is a prime element for `P'`, every function
  regular at `P'` agrees to order `n` with a combination of the `u i t ^ m`, `m < n`, whose
  coefficients are regular at `P`.
* `TauCeti.Place.ord_smul_of_restrict_eq`: `ord_P (c • z) = e(P ∣ P₁) · ord_{P₁} c + ord_P z`
  for `c` in the subfield `F₁` and `P` over the place `P₁` of `F₁`.
* `TauCeti.Place.linearIndependent_of_ord_neg_of_restrict_eq`: arbitrary families of functions
  of `F`, each regular at the other indexed places over `P₁`, are linearly independent over
  `F₁` if each has a pole at its own place, except that one distinguished nonzero function
  may have order at most zero at its place.
* `TauCeti.Place.linearIndependent_pow_fin_ramificationIdx`: the first `e(P' ∣ P)` powers of
  a uniformizer at `P'` are linearly independent over `F`.
* `TauCeti.Place.finiteDimensional_residueField_restrict`: for finite `F' / F`, the relative
  degree is finite, so it is not the junk value of `Module.finrank`;
  `TauCeti.Place.one_le_relativeDegree` is the matching lower bound.
* `TauCeti.Place.ramificationIdx_mul_relativeDegree_le_finrank`: `e(P' ∣ P) · f(P' ∣ P) ≤
  [F' : F]`, with `TauCeti.Place.ramificationIdx_le_finrank` and
  `TauCeti.Place.relativeDegree_le_finrank` its two halves (Stichtenoth, Corollary 3.1.12).

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.1.
-/

public section

namespace TauCeti

namespace Place

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Algebra k F]
variable [Field k'] [Field F']
variable [Algebra k k'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

section Independence

variable (k F) (P' : Place k' F') [Algebra.IsIntegral F F']

/-- The valuation of a sum whose nonzero terms have pairwise distinct orders is the valuation of a
term of least order. -/
private theorem exists_valuation_sum_eq {e : ℕ} (A : Fin e → F')
    (hAord : ∀ j, A j ≠ 0 → ∃ m : ℤ, P'.ord (A j) = (e : ℤ) * m + (j : ℕ))
    {j₁ : Fin e} (hj₁ : A j₁ ≠ 0) :
    ∃ j₀, A j₀ ≠ 0 ∧ P'.ord (A j₀) ≤ P'.ord (A j₁) ∧
      P'.valuation (∑ j, A j) = P'.valuation (A j₀) := by
  classical
  set J : Finset (Fin e) := {j | A j ≠ 0} with hJdef
  have hJ : J.Nonempty := ⟨j₁, by simp [hJdef, hj₁]⟩
  obtain ⟨j₀, hj₀J, hj₀⟩ := J.exists_min_image (fun j ↦ P'.ord (A j)) hJ
  have hj₀A : A j₀ ≠ 0 := by simpa [hJdef] using hj₀J
  have hlt : ∀ j ∈ (Finset.univ : Finset (Fin e)) \ {j₀},
      P'.valuation (A j) < P'.valuation (A j₀) := by
    intro j hj
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
    by_cases hAj : A j = 0
    · rw [hAj, map_zero]
      exact pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hj₀A)
    · obtain ⟨m, hm⟩ := hAord j hAj
      obtain ⟨m₀, hm₀⟩ := hAord j₀ hj₀A
      have hne : P'.ord (A j) ≠ P'.ord (A j₀) := by
        rw [hm, hm₀]
        intro hcontra
        apply hj.2
        apply Fin.ext
        have hmod := congrArg (· % (e : ℤ)) hcontra
        simpa only [Int.mul_add_emod_self_left, ← Int.natCast_emod,
          Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j₀.isLt, Int.natCast_inj] using hmod
      have hge := hj₀ j (by simp [hJdef, hAj])
      apply (Valuation.ord_lt_ord_iff_valuation_gt P'.valuation
        (P'.valuation.ne_zero_iff.mpr hj₀A) (P'.valuation.ne_zero_iff.mpr hAj)).mp
      simpa only [Valuation.ord_def, ord_def] using lt_of_le_of_ne hge hne.symm
  exact ⟨j₀, hj₀A, hj₀ j₁ (by simp [hJdef, hj₁]),
    P'.valuation.map_sum_eq_of_lt (Finset.mem_univ j₀) hlt⟩

/-- **A sum whose nonzero terms have pairwise distinct orders is nonzero.** The hypothesis is the
form in which the distinctness is met in the extension theory: the order of `A j` is congruent to
`j` modulo `e`, so no two nonzero terms can cancel. -/
theorem sum_ne_zero_of_ord_eq_mul_add_natCast {e : ℕ} (A : Fin e → F')
    (hAord : ∀ j, A j ≠ 0 → ∃ m : ℤ, P'.ord (A j) = (e : ℤ) * m + (j : ℕ))
    {j₁ : Fin e} (hj₁ : A j₁ ≠ 0) : ∑ j, A j ≠ 0 := by
  obtain ⟨j₀, hj₀A, -, hval⟩ := exists_valuation_sum_eq P' A hAord hj₁
  intro hsum
  rw [hsum, map_zero] at hval
  exact (Valuation.ne_zero_iff _).mpr hj₀A hval.symm

/-- **The order of a sum whose nonzero terms have pairwise distinct orders is the least of them**;
in particular it is at most the order of any nonzero term. -/
theorem ord_sum_le_of_ord_eq_mul_add_natCast {e : ℕ} (A : Fin e → F')
    (hAord : ∀ j, A j ≠ 0 → ∃ m : ℤ, P'.ord (A j) = (e : ℤ) * m + (j : ℕ))
    {j₁ : Fin e} (hj₁ : A j₁ ≠ 0) : P'.ord (∑ j, A j) ≤ P'.ord (A j₁) := by
  obtain ⟨j₀, -, hle, hval⟩ := exists_valuation_sum_eq P' A hAord hj₁
  calc P'.ord (∑ j, A j) = P'.ord (A j₀) := by simp only [ord_def, hval]
    _ ≤ P'.ord (A j₁) := hle

/-- A combination of elements of `𝒪_{P'}` with coefficients in `𝒪_P`, one of them a unit, is a
unit at `P'` as soon as the residues of the elements are independent over the residue field of
`P`: its residue is the corresponding nontrivial combination of the residues. -/
private theorem ord_sum_eq_zero {ι : Type*} [Fintype ι] (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    (b : ι → (P'.restrict k F).integers) {i₀ : ι} (hb₀ : IsUnit (b i₀)) :
    (∑ i, algebraMap F F' (b i : F) * (s i : F')) ≠ 0 ∧
      P'.ord (∑ i, algebraMap F F' (b i : F) * (s i : F')) = 0 := by
  classical
  set B : P'.integers := ∑ i, algebraMap _ P'.integers (b i) * s i with hB
  have hcoe : (B : F') = ∑ i, algebraMap F F' (b i : F) * (s i : F') := by
    rw [hB]
    push_cast
    simp
  have hres : IsLocalRing.residue P'.integers B =
      ∑ i, IsLocalRing.residue _ (b i) • IsLocalRing.residue P'.integers (s i) := by
    rw [hB, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_residue]
  have hne : IsLocalRing.residue P'.integers B ≠ 0 := by
    rw [hres]
    intro h
    have hz := Fintype.linearIndependent_iff.mp hind _ h i₀
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hz
    exact hz hb₀
  have hB0 : (B : F') ≠ 0 := fun h ↦ hne (by
    have hB_eq_zero : B = 0 := Subtype.ext h
    rw [hB_eq_zero, map_zero])
  have hunit : IsUnit B := by
    by_contra hu
    exact hne (by
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hu)
  refine ⟨hcoe ▸ hB0, ?_⟩
  rw [← hcoe]
  exact (P'.isUnit_iff_ord_eq_zero hB0).mp hunit

/-- The order at `P'` of a nontrivial `F`-combination of elements of `𝒪_{P'}` with independent
residues is a multiple of the ramification index: dividing by the coefficient of least order
leaves a unit. -/
private theorem exists_ord_sum_eq_mul {ι : Type*} [Fintype ι] (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    (c : ι → F) {i₁ : ι} (hi₁ : c i₁ ≠ 0) :
    (∑ i, algebraMap F F' (c i) * (s i : F')) ≠ 0 ∧
      ∃ m : ℤ, P'.ord (∑ i, algebraMap F F' (c i) * (s i : F')) = ramificationIdx F P' * m := by
  set P := P'.restrict k F
  obtain ⟨i₀, hd, hb⟩ := P.exists_ne_zero_forall_div_mem_integers c hi₁
  set b : ι → P.integers := fun i ↦ ⟨c i / c i₀, hb i⟩ with hbdef
  have hb₀ : IsUnit (b i₀) := by
    have hb_eq_one : b i₀ = 1 := Subtype.ext (by simp [hbdef, div_self hd])
    rw [hb_eq_one]
    exact isUnit_one
  have hsum : ∑ i, algebraMap F F' (c i) * (s i : F') =
      algebraMap F F' (c i₀) * ∑ i, algebraMap F F' (b i : F) * (s i : F') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← map_mul]
    congr 2
    have hbi : ((b i : F)) = c i / c i₀ := rfl
    rw [hbi]
    field_simp
  obtain ⟨hne, hord⟩ := ord_sum_eq_zero k F P' s hind b hb₀
  have hd' : algebraMap F F' (c i₀) ≠ 0 := by simpa using hd
  refine ⟨by rw [hsum]; exact mul_ne_zero hd' hne, ⟨P.ord (c i₀), ?_⟩⟩
  rw [hsum, P'.ord_mul hd' hne, hord, add_zero, ord_algebraMap_restrict k F P' (c i₀)]

/-- A combination of elements of `𝒪_{P'}` with independent residues and coefficients in `𝒪_P`,
one of them a unit, has order zero at `P'` — that is, it is again a unit there. -/
theorem ord_sum_eq_zero_of_isUnit {ι : Type*} [Fintype ι] (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    (b : ι → (P'.restrict k F).integers) {i₀ : ι} (hb₀ : IsUnit (b i₀)) :
    P'.ord (∑ i, algebraMap F F' (b i : F) * (s i : F')) = 0 :=
  (ord_sum_eq_zero k F P' s hind b hb₀).2

/-- A nontrivial `F`-combination of elements of `𝒪_{P'}` whose residues are independent over the
residue field of the place below is nonzero. -/
theorem sum_ne_zero_of_linearIndependent_residue {ι : Type*} [Fintype ι] (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    (c : ι → F) {i₁ : ι} (hi₁ : c i₁ ≠ 0) :
    (∑ i, algebraMap F F' (c i) * (s i : F')) ≠ 0 :=
  (exists_ord_sum_eq_mul k F P' s hind c hi₁).1

/-- The order at `P'` of an `F`-combination of elements of `𝒪_{P'}` whose residues are independent
over the residue field of the place below is divisible by the ramification index, because such a
combination is a scalar in `F` times a unit at `P'`. -/
theorem ramificationIdx_dvd_ord_sum_of_linearIndependent_residue {ι : Type*} [Fintype ι]
    (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    (c : ι → F) :
    (ramificationIdx F P' : ℤ) ∣ P'.ord (∑ i, algebraMap F F' (c i) * (s i : F')) := by
  classical
  by_cases hc : ∀ i, c i = 0
  · simp [hc]
  · obtain ⟨i₁, hi₁⟩ := not_forall.mp hc
    exact (exists_ord_sum_eq_mul k F P' s hind c hi₁).2

private theorem linearIndependent_mul_pow_of_linearIndependent_residue_finite {ι : Type*} [Finite ι]
    (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    {t : F'} (ht : P'.ord t = 1) :
    LinearIndependent F fun p : ι × Fin (ramificationIdx F P') ↦ (s p.1 : F') * t ^ (p.2 : ℕ) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  set e := ramificationIdx F P'
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hex
  rw [not_forall] at hex
  obtain ⟨⟨i₁, j₁⟩, hp₁⟩ := hex
  -- Group the relation by powers of the uniformizer; the blocks have distinct orders modulo `e`.
  set A : Fin e → F' := fun j ↦ ∑ i, algebraMap F F' (c (i, j)) * (s i : F') with hA
  have hkey : ∑ j : Fin e, A j * t ^ (j : ℕ) = 0 := by
    rw [Fintype.sum_prod_type] at hc
    have hstep : ∀ j : Fin e, A j * t ^ (j : ℕ) = ∑ i, c (i, j) • ((s i : F') * t ^ (j : ℕ)) := by
      intro j
      rw [hA, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def, mul_assoc]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    simpa using hc
  have hAord : ∀ j : Fin e, A j ≠ 0 → ∃ m : ℤ, P'.ord (A j) = (e : ℤ) * m := by
    intro j hj
    by_cases hall : ∀ i, c (i, j) = 0
    · exact absurd (by simp [hA, hall]) hj
    · obtain ⟨i, hi⟩ := not_forall.mp hall
      exact (exists_ord_sum_eq_mul k F P' s hind (fun i ↦ c (i, j)) hi).2
  have hTord : ∀ j : Fin e, A j * t ^ (j : ℕ) ≠ 0 →
      ∃ m : ℤ, P'.ord (A j * t ^ (j : ℕ)) = (e : ℤ) * m + (j : ℕ) := by
    intro j hj
    have hAj : A j ≠ 0 := fun h ↦ hj (by simp [h])
    obtain ⟨m, hm⟩ := hAord j hAj
    exact ⟨m, by rw [P'.ord_mul hAj (pow_ne_zero _ ht0), P'.ord_pow, ht, hm, mul_one]⟩
  have hA₁ : A j₁ ≠ 0 :=
    (exists_ord_sum_eq_mul k F P' s hind (fun i ↦ c (i, j₁)) (i₁ := i₁) hp₁).1
  exact (sum_ne_zero_of_ord_eq_mul_add_natCast P' (fun j ↦ A j * t ^ (j : ℕ)) hTord
    (mul_ne_zero hA₁ (pow_ne_zero _ ht0))) hkey

/-- **The independence statement behind the fundamental inequality** (Stichtenoth,
Theorem 3.1.11): if the residues at `P'` of a family of elements of `𝒪_{P'}` are independent
over the residue field of the place `P` below, and `t` is a prime element for `P'`, then the
products of those elements with `t ^ j` for `0 ≤ j < e(P' ∣ P)` are independent over `F`. The
reason is that the order at `P'` of an `F`-combination of the given elements is a multiple of
`e(P' ∣ P)`, so the `e(P' ∣ P)` blocks have pairwise distinct orders. -/
theorem linearIndependent_mul_pow_of_linearIndependent_residue {ι : Type*}
    (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    {t : F'} (ht : P'.ord t = 1) :
    LinearIndependent F fun p : ι × Fin (ramificationIdx F P') ↦ (s p.1 : F') * t ^ (p.2 : ℕ) := by
  classical
  -- A finite subfamily of products uses only finitely many elements of the residue family.
  rw [linearIndependent_iff_linearIndepOn_finset]
  intro S
  let I := S.image Prod.fst
  have hI := linearIndependent_mul_pow_of_linearIndependent_residue_finite k F P'
    (fun i : I ↦ s i) (hind.comp Subtype.val Subtype.val_injective) ht
  let f : S → I × Fin (ramificationIdx F P') :=
    fun p ↦ (⟨p.val.1, Finset.mem_image_of_mem Prod.fst p.property⟩, p.val.2)
  exact hI.comp f fun p q h ↦ Subtype.ext <|
    congrArg (fun x : I × Fin (ramificationIdx F P') ↦ (x.1.val, x.2)) h

/-- **Expansion to finite order.** If the residues of `u i ∈ 𝒪_{P'}` span the residue field of
`P'` over that of the place below, and `t` is a uniformizer at `P'`, then every function regular
at `P'` agrees to order `n` with a combination `∑_{m < n} ∑_i c_{m,i} u_i t ^ m` whose coefficients
are regular at the place below. -/
theorem exists_sub_sum_mem_filtration {ι : Type*} [Fintype ι] (u : ι → P'.integers)
    (hu : Submodule.span (P'.restrict k F).ResidueField
      (Set.range fun i ↦ IsLocalRing.residue P'.integers (u i)) = ⊤)
    {t : F'} (ht : P'.ord t = 1) (n : ℕ) {y : F'} (hy : y ∈ P'.integers) :
    ∃ c : ℕ → ι → (P'.restrict k F).integers,
      y - ∑ m ∈ Finset.range n, ∑ i, algebraMap F F' (c m i : F) * (u i : F') * t ^ m ∈
        P'.filtration n := by
  classical
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  induction n with
  | zero => exact ⟨0, by simpa [P'.mem_filtration_zero_iff] using hy⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    set z := y - ∑ m ∈ Finset.range n, ∑ i, algebraMap F F' (c m i : F) * (u i : F') * t ^ m
    have hw : z / t ^ n ∈ P'.integers := by
      rcases eq_or_ne z 0 with h | h
      · simp [h]
      · rw [P'.mem_integers_iff_ord_nonneg, P'.ord_div h (pow_ne_zero _ ht0), P'.ord_pow, ht]
        have := (P'.mem_filtration_iff_le_ord h).mp hc
        linarith
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
      (hu ▸ Submodule.mem_top : IsLocalRing.residue P'.integers ⟨_, hw⟩ ∈ Submodule.span _ _)
    choose d hd using fun i ↦ IsLocalRing.residue_surjective (r i)
    -- The residue of `z / t ^ n` is the residue of `∑ d_i u_i`.
    set W : P'.integers := ∑ i, algebraMap _ P'.integers (d i) * u i with hW
    have hWres : IsLocalRing.residue P'.integers ⟨_, hw⟩ = IsLocalRing.residue P'.integers W := by
      rw [← hr, hW, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, Algebra.smul_def, ← hd, IsLocalRing.ResidueField.algebraMap_residue]
    have hWcoe : (W : F') = ∑ i, algebraMap F F' (d i : F) * (u i : F') := by
      rw [hW]
      push_cast
      simp
    have h1 : (z / t ^ n - (W : F')) * t ^ n ∈ P'.filtration (1 + n) := by
      have := P'.mul_mem_filtration ((P'.residue_eq_iff_sub_mem_filtration_one).mp hWres)
        (P'.mem_filtration_ord (t ^ n))
      rwa [P'.ord_pow, ht, mul_one] at this
    refine ⟨Function.update c n d, ?_⟩
    rw [Finset.sum_range_succ, Function.update_self,
      Finset.sum_congr rfl fun m hm ↦ by rw [Function.update_of_ne (Finset.mem_range.mp hm).ne]]
    convert h1 using 2
    · push_cast
      ring
    · rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ ht0), hWcoe, Finset.sum_mul]
      simp only [z]
      ring

end Independence

section IndependenceOverPlace

variable {k F₁ F : Type*} [Field k] [Field F₁] [Field F]
variable [Algebra k F₁] [Algebra k F] [Algebra F₁ F] [IsScalarTower k F₁ F]
variable [Algebra.IsIntegral F₁ F]

/-- The order of `c • z` at a place `P` of `F` over the place `P₁` of `F₁`, for `c ∈ F₁`:
`ord_P (c • z) = e(P ∣ P₁) · ord_{P₁} c + ord_P z`. -/
theorem ord_smul_of_restrict_eq {P₁ : Place k F₁} {P : Place k F}
    (hP : P.restrict k F₁ = P₁) {c : F₁} (hc : c ≠ 0) {z : F} (hz : z ≠ 0) :
    P.ord (c • z) = ramificationIdx F₁ P * P₁.ord c + P.ord z := by
  rw [Algebra.smul_def, P.ord_mul ((map_ne_zero _).mpr hc) hz, ord_algebraMap_restrict k F₁ P c,
    hP]

private theorem linearIndependent_of_ord_neg_of_restrict_eq_finite {ι : Type*} [Finite ι]
    {P₁ : Place k F₁}
    {P : ι → Place k F} (hP : ∀ i, (P i).restrict k F₁ = P₁) {z : ι → F} {i₀ : ι}
    (hz₀ : z i₀ ≠ 0) (hord₀ : (P i₀).ord (z i₀) ≤ 0) (hpole : ∀ i, i ≠ i₀ → (P i).ord (z i) < 0)
    (hreg : ∀ i j, i ≠ j → 0 ≤ (P i).ord (z j)) :
    LinearIndependent F₁ z := by
  classical
  have := Fintype.ofFinite ι
  have hz : ∀ i, z i ≠ 0 := fun i ↦ by
    rcases eq_or_ne i i₀ with rfl | hi
    · exact hz₀
    · rintro h
      have := hpole i hi
      rw [h, ord_zero] at this
      exact this.false
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! hne
  obtain ⟨i₁, hi₁⟩ := hne
  -- A coefficient of least order at `P₁`.
  obtain ⟨m, hmS, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i ↦ c i ≠ 0)
    (fun i ↦ P₁.ord (c i)) ⟨i₁, by simpa using hi₁⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmS hmin
  -- The index at whose place the sum is tested: a minimizer other than `i₀` if there is one.
  obtain ⟨j, hcj, _, hlt⟩ : ∃ j, c j ≠ 0 ∧ P₁.ord (c j) = P₁.ord (c m) ∧
      ∀ i, i ≠ j → c i ≠ 0 →
        (P j).ord (c j • z j) < (P j).ord (c i • z i) := by
    by_cases hA : ∃ j, j ≠ i₀ ∧ c j ≠ 0 ∧ P₁.ord (c j) = P₁.ord (c m)
    · obtain ⟨j, hji₀, hcj, hjm⟩ := hA
      refine ⟨j, hcj, hjm, fun i hij hci ↦ ?_⟩
      rw [ord_smul_of_restrict_eq (hP j) hcj (hz j), ord_smul_of_restrict_eq (hP j) hci (hz i)]
      have he : (0 : ℤ) ≤ ramificationIdx F₁ (P j) := by positivity
      have := mul_le_mul_of_nonneg_left (hjm ▸ hmin i hci) he
      linarith [hpole j hji₀, hreg j i (Ne.symm hij)]
    · push Not at hA
      have hm : m = i₀ := by
        by_contra h
        exact hA m h hmS rfl
      subst hm
      refine ⟨m, hmS, rfl, fun i hij hci ↦ ?_⟩
      rw [ord_smul_of_restrict_eq (hP m) hmS (hz m), ord_smul_of_restrict_eq (hP m) hci (hz i)]
      have he : (0 : ℤ) < ramificationIdx F₁ (P m) := by exact_mod_cast ramificationIdx_pos F₁ _
      have hlt := lt_of_le_of_ne (hmin i hci) (Ne.symm (hA i hij hci))
      have := mul_lt_mul_of_pos_left hlt he
      linarith [hreg m i (Ne.symm hij)]
  -- The summand of index `j` has strictly least order at `P j`, so the sum is nonzero.
  refine (P j).sum_ne_zero_of_forall_ord_lt (s := Finset.univ.filter fun i ↦ c i ≠ 0)
    (f := fun i ↦ c i • z i) (by simpa using hcj) (smul_ne_zero hcj (hz j))
    (fun i hi hij ↦ hlt i hij (by simpa using hi)) ?_
  rw [Finset.sum_filter_of_ne fun i _ h ↦ left_ne_zero_of_smul h]
  exact hc

/-- **Poles at the places over a place give independence over the subfield.** Let `P i` be places
of `F` over one place `P₁` of `F₁`, and let `z i ∈ F` be regular at `P j` for `j ≠ i`. If `z i`
has a pole at `P i` for every `i ≠ i₀`, and `z i₀` is a nonzero function without zero at `P i₀`,
then the `z i` are linearly independent over `F₁`. The index type may be infinite. -/
theorem linearIndependent_of_ord_neg_of_restrict_eq {ι : Type*} {P₁ : Place k F₁}
    {P : ι → Place k F} (hP : ∀ i, (P i).restrict k F₁ = P₁) {z : ι → F} {i₀ : ι}
    (hz₀ : z i₀ ≠ 0) (hord₀ : (P i₀).ord (z i₀) ≤ 0) (hpole : ∀ i, i ≠ i₀ → (P i).ord (z i) < 0)
    (hreg : ∀ i j, i ≠ j → 0 ≤ (P i).ord (z j)) :
    LinearIndependent F₁ z := by
  classical
  rw [linearIndependent_iff_linearIndepOn_finset]
  intro S
  -- Adjoin the distinguished index before applying the finite-family argument.
  let T := insert i₀ S
  have hT := linearIndependent_of_ord_neg_of_restrict_eq_finite
    (P := fun i : T ↦ P i) (fun i ↦ hP i) (i₀ := ⟨i₀, Finset.mem_insert_self _ _⟩) hz₀ hord₀
    (fun i hi ↦ hpole i fun h ↦ hi (Subtype.ext h))
    (fun i j hij ↦ hreg i j fun h ↦ hij (Subtype.ext h))
  exact hT.comp (fun i : S ↦ (⟨i, Finset.mem_insert_of_mem i.property⟩ : T))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun i : T ↦ (i : ι)) h))

end IndependenceOverPlace

section RamificationIdxBound

variable (F) (P' : Place k' F')

/-- The first `e(P' | P)` powers of a uniformizer at `P'` are linearly independent over the
field below. -/
theorem linearIndependent_pow_fin_ramificationIdx {t : F'} (ht : P'.ord t = 1) :
    LinearIndependent F fun j : Fin (ramificationIdx F P') ↦ t ^ (j : ℕ) := by
  classical
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  set e := ramificationIdx F P' with he
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hex
  rw [not_forall] at hex
  obtain ⟨j₁, hj₁⟩ := hex
  set A : Fin e → F' := fun j ↦ algebraMap F F' (c j) * t ^ (j : ℕ) with hA
  have hsum : ∑ j, A j = 0 := by
    simpa only [hA, Algebra.smul_def] using hc
  have hAord : ∀ j : Fin e, A j ≠ 0 →
      ∃ m : ℤ, P'.ord (A j) = (e : ℤ) * m + (j : ℕ) := by
    intro j hj
    have hjc : c j ≠ 0 := fun h ↦ hj (by simp [hA, h])
    obtain ⟨m, hm⟩ := Valuation.ordIndex_dvd_ord
      (P'.valuation.comap (algebraMap F F')) (c j)
    have hmap : algebraMap F F' (c j) ≠ 0 := by simpa using hjc
    refine ⟨m, ?_⟩
    rw [hA, P'.ord_mul hmap (pow_ne_zero _ ht0), P'.ord_pow, ht, mul_one,
      ← ord_valuation, ← Valuation.ord_comap, hm, ← ramificationIdx_def, ← he]
  have hA₁ : A j₁ ≠ 0 := by simp [hA, hj₁, ht0]
  exact (sum_ne_zero_of_ord_eq_mul_add_natCast P' A hAord hA₁) hsum

variable [FiniteDimensional F F']

/-- The ramification index of a place is at most the degree of the field extension. -/
theorem ramificationIdx_le_finrank : ramificationIdx F P' ≤ Module.finrank F F' := by
  obtain ⟨t, ht⟩ := P'.exists_isUniformizer
  rw [P'.isUniformizer_iff_ord_eq_one] at ht
  simpa using (linearIndependent_pow_fin_ramificationIdx F P' ht).fintype_card_le_finrank

end RamificationIdxBound

section Bound

variable (k F) (P' : Place k' F') [FiniteDimensional F F']

private theorem rank_residueField_le :
    Module.rank (P'.restrict k F).ResidueField P'.ResidueField ≤
      (Module.finrank F F' / ramificationIdx F P' : ℕ) := by
  classical
  obtain ⟨t, ht⟩ := P'.exists_isUniformizer
  rw [P'.isUniformizer_iff_ord_eq_one] at ht
  refine rank_le fun S hS ↦ ?_
  choose y hy using fun x : S ↦
    IsLocalRing.residue_surjective (R := P'.integers) (x : P'.ResidueField)
  have hind : LinearIndependent (P'.restrict k F).ResidueField
      fun x : S ↦ IsLocalRing.residue P'.integers (y x) := by
    simpa only [hy] using hS
  have hcard := (linearIndependent_mul_pow_of_linearIndependent_residue k F P' y hind
    ht).fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hcard
  exact (Nat.le_div_iff_mul_le (ramificationIdx_pos F P')).mpr hcard

/-- The residue field of a place is finite over the residue field of the place below it. -/
instance finiteDimensional_residueField_restrict :
    FiniteDimensional (P'.restrict k F).ResidueField P'.ResidueField :=
  Module.rank_lt_aleph0_iff.mp
    (lt_of_le_of_lt (rank_residueField_le k F P') (Cardinal.natCast_lt_aleph0))

/-- The relative degree is positive because a residue field extension is nontrivial. -/
theorem one_le_relativeDegree : 1 ≤ relativeDegree k F P' := by
  rw [relativeDegree_def]
  exact Module.finrank_pos

/-- **The fundamental inequality at a single place** (Stichtenoth, Theorem 3.1.11 and
Corollary 3.1.12): the ramification index times the relative degree of a place `P'` of `F' / k'`
over the place of `F / k` it lies over is at most the degree of the extension. -/
theorem ramificationIdx_mul_relativeDegree_le_finrank :
    ramificationIdx F P' * relativeDegree k F P' ≤ Module.finrank F F' := by
  calc ramificationIdx F P' * relativeDegree k F P'
      ≤ ramificationIdx F P' * (Module.finrank F F' / ramificationIdx F P') := by
        rw [relativeDegree_def]
        exact Nat.mul_le_mul_left _ (Module.finrank_le_of_rank_le (rank_residueField_le k F P'))
    _ ≤ Module.finrank F F' := by
        rw [mul_comm]
        exact Nat.div_mul_le_self _ _

/-- The relative degree of a place is at most the degree of the field extension. -/
theorem relativeDegree_le_finrank : relativeDegree k F P' ≤ Module.finrank F F' :=
  le_trans (Nat.le_mul_of_pos_left _ (ramificationIdx_pos F P'))
    (ramificationIdx_mul_relativeDegree_le_finrank k F P')

end Bound

end Place

end TauCeti
