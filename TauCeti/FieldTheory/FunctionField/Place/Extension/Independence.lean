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

If the residues of elements `sᵢ ∈ 𝒪_{P'}` are independent over `F_P`, then the products `sᵢ tʲ`
with a prime element `t` for `P'` and `0 ≤ j < e(P' ∣ P)` are independent over `F`, because the
orders of the resulting blocks are pairwise distinct modulo `e(P' ∣ P)`. When `F' / F` is
**finite**, this yields the single-place bound `e(P' ∣ P) · f(P' ∣ P) ≤ [F' : F]` and shows that
the residue field extension `F'_{P'} / F_P` is finite-dimensional — supplying the
residue-finiteness hypothesis for positivity `1 ≤ f(P' ∣ P)` (`TauCeti.Place.one_le_relativeDegree`)
— so both `e(P' ∣ P)` and `f(P' ∣ P)` are bounded by `[F' : F]`.

The file also records linear independence over a subfield `F₁` of families of functions of `F`
with poles at distinct places of `F / k'` whose valuation rings contract to that of a single place
`P₁` of `F₁ / k` (with no integrality assumption on `F / F₁`), together with the restriction case.

## Main results

* `TauCeti.Place.linearIndependent_mul_pow_of_linearIndependent_residue`: the independence
  statement carrying the fundamental inequality, together with the three ingredients of its
  proof — `TauCeti.Place.sum_ne_zero_and_ord_eq_zero_of_isUnit`,
  `TauCeti.Place.sum_ne_zero_of_linearIndependent_residue` and
  `TauCeti.Place.ramificationIdx_dvd_ord_sum_of_linearIndependent_residue`.
* `TauCeti.Place.linearIndependent_of_ord_neg_of_integers_comap_eq` and
  `TauCeti.Place.linearIndependent_of_ord_neg_of_restrict_eq`: arbitrary families of functions
  of `F`, each regular at the other indexed places of `F / k'` contracting to (or lying over) a
  place `P₁` of `F₁ / k`, are linearly independent over `F₁` if each has a pole at its own place,
  except that one distinguished nonzero function may have order at most zero at its place.
* `TauCeti.Place.linearIndependent_pow_fin_ramificationIdx`: the first `e(P' ∣ P)` powers of
  a uniformizer at `P'` are linearly independent over `F`.
* `TauCeti.Place.finiteDimensional_residueField_restrict`: for finite `F' / F`, the residue
  extension `F'_{P'} / F_P` is finite-dimensional, so `TauCeti.Place.relativeDegree` is not the
  junk value of `Module.finrank` and `TauCeti.Place.one_le_relativeDegree` applies.
* `TauCeti.Place.ramificationIdx_mul_relativeDegree_le_finrank`: for finite `F' / F`,
  `e(P' ∣ P) · f(P' ∣ P) ≤ [F' : F]`, with `TauCeti.Place.ramificationIdx_le_finrank` and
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

/-- A combination of elements of `𝒪_{P'}` with independent residues and coefficients in `𝒪_P`,
one of them a unit, is nonzero and has order zero at `P'` — that is, it is a unit of `𝒪_{P'}`. -/
theorem sum_ne_zero_and_ord_eq_zero_of_isUnit {ι : Type*} [Fintype ι] (s : ι → P'.integers)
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
  obtain ⟨hne, hord⟩ := sum_ne_zero_and_ord_eq_zero_of_isUnit k F P' s hind b hb₀
  have hd' : algebraMap F F' (c i₀) ≠ 0 := by simpa using hd
  refine ⟨by rw [hsum]; exact mul_ne_zero hd' hne, ⟨P.ord (c i₀), ?_⟩⟩
  rw [hsum, P'.ord_mul hd' hne, hord, add_zero, ord_algebraMap_restrict k F P' (c i₀)]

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
  exact (P'.valuation.ne_zero_iff.mp <|
    Valuation.map_sum_ne_zero_of_ord_eq_mul_add_natCast P'.valuation
      (fun j ↦ A j * t ^ (j : ℕ))
      (fun j hj ↦ by simpa only [ord_valuation] using hTord j (P'.valuation.ne_zero_iff.mp hj))
      (P'.valuation.ne_zero_iff.mpr (mul_ne_zero hA₁ (pow_ne_zero _ ht0)))) hkey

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

end Independence

section IndependenceOverPlace

variable {k k' F₁ F : Type*} [Field k] [Field k'] [Field F₁] [Field F]
variable [Algebra k F₁] [Algebra k' F] [Algebra F₁ F]

/-- **Poles at places contracting to a place give independence over the subfield.** Let `P i` be
places of `F / k'` whose valuation rings contract to that of one place `P₁` of `F₁ / k` (with no
integrality or constant-field compatibility assumption), and let `z i ∈ F` be regular at `P j` for
`j ≠ i`. If `z i` has a pole at `P i` for every `i ≠ i₀`, and `z i₀` is a nonzero function without
zero at `P i₀`, then the `z i` are linearly independent over `F₁`. The index type may be infinite.
-/
theorem linearIndependent_of_ord_neg_of_integers_comap_eq {ι : Type*} {P₁ : Place k F₁}
    {P : ι → Place k' F} (hP : ∀ i, (P i).integers.comap (algebraMap F₁ F) = P₁.integers)
    {z : ι → F} {i₀ : ι} (hz₀ : z i₀ ≠ 0) (hord₀ : (P i₀).ord (z i₀) ≤ 0)
    (hpole : ∀ i, i ≠ i₀ → (P i).ord (z i) < 0)
    (hreg : ∀ i j, i ≠ j → 0 ≤ (P i).ord (z j)) :
    LinearIndependent F₁ z := by
  classical
  have hz : ∀ i, z i ≠ 0 := fun i ↦ by
    rcases eq_or_ne i i₀ with rfl | hi
    · exact hz₀
    · rintro h
      have := hpole i hi
      rw [h, ord_zero] at this
      exact this.false
  rw [linearIndependent_iff']
  intro s c hc
  by_contra! hne
  obtain ⟨i₁, hi₁s, hi₁⟩ := hne
  set S := s.filter fun i ↦ c i ≠ 0
  obtain ⟨m, hmS, hmin⟩ := S.exists_min_image (fun i ↦ P₁.ord (c i))
    ⟨i₁, by simp [S, hi₁s, hi₁]⟩
  have hmc : c m ≠ 0 := (Finset.mem_filter.mp hmS).2
  -- The index at whose place the sum is tested: a minimizer other than `i₀` if there is one.
  obtain ⟨j, hjS, hlt⟩ : ∃ j ∈ S,
      ∀ i ∈ S, i ≠ j → (P j).ord (c j • z j) < (P j).ord (c i • z i) := by
    by_cases hA : ∃ j ∈ S, j ≠ i₀ ∧ P₁.ord (c j) = P₁.ord (c m)
    · obtain ⟨j, hjS, hji₀, hjm⟩ := hA
      have hcj : c j ≠ 0 := (Finset.mem_filter.mp hjS).2
      refine ⟨j, hjS, fun i hiS hij ↦ ?_⟩
      have hci : c i ≠ 0 := (Finset.mem_filter.mp hiS).2
      rw [ord_smul_of_integers_comap_eq (hP j) hcj (hz j),
        ord_smul_of_integers_comap_eq (hP j) hci (hz i)]
      have he : (0 : ℤ) ≤ ramificationIdx F₁ (P j) := by positivity
      have := mul_le_mul_of_nonneg_left (hjm ▸ hmin i hiS) he
      linarith [hpole j hji₀, hreg j i hij.symm]
    · push Not at hA
      have hm : m = i₀ := by by_contra h; exact hA m hmS h rfl
      subst hm
      refine ⟨m, hmS, fun i hiS hij ↦ ?_⟩
      have hci : c i ≠ 0 := (Finset.mem_filter.mp hiS).2
      rw [ord_smul_of_integers_comap_eq (hP m) hmc (hz m),
        ord_smul_of_integers_comap_eq (hP m) hci (hz i)]
      have he : (0 : ℤ) < ramificationIdx F₁ (P m) := by
        exact_mod_cast (ramificationIdx_pos_and_ord_algebraMap_eq_of_integers_comap_eq (hP m)).1
      have hlt := lt_of_le_of_ne (hmin i hiS) (Ne.symm (hA i hiS hij))
      have := mul_lt_mul_of_pos_left hlt he
      linarith [hreg m i hij.symm]
  have hcj : c j ≠ 0 := (Finset.mem_filter.mp hjS).2
  refine (P j).sum_ne_zero_of_forall_ord_lt (s := S) (f := fun i ↦ c i • z i) hjS
    (smul_ne_zero hcj (hz j)) hlt ?_
  rw [Finset.sum_filter_of_ne fun i _ h ↦ left_ne_zero_of_smul h]
  exact hc

/-- **Poles at the places over a place give independence over the subfield.** Let `P i` be places
of `F / k'` over one place `P₁` of `F₁ / k`, and let `z i ∈ F` be regular at `P j` for `j ≠ i`. If
`z i` has a pole at `P i` for every `i ≠ i₀`, and `z i₀` is a nonzero function without zero at
`P i₀`, then the `z i` are linearly independent over `F₁`. The index type may be infinite. -/
theorem linearIndependent_of_ord_neg_of_restrict_eq [Algebra k k'] [Algebra k F]
    [IsScalarTower k k' F] [IsScalarTower k F₁ F] [Algebra.IsIntegral F₁ F]
    {ι : Type*} {P₁ : Place k F₁} {P : ι → Place k' F} (hP : ∀ i, (P i).restrict k F₁ = P₁)
    {z : ι → F} {i₀ : ι} (hz₀ : z i₀ ≠ 0) (hord₀ : (P i₀).ord (z i₀) ≤ 0)
    (hpole : ∀ i, i ≠ i₀ → (P i).ord (z i) < 0) (hreg : ∀ i j, i ≠ j → 0 ≤ (P i).ord (z j)) :
    LinearIndependent F₁ z :=
  linearIndependent_of_ord_neg_of_integers_comap_eq (P₁ := P₁)
    (fun i ↦ by rw [← hP i]; ext x; exact (mem_integers_restrict_iff k F₁ (P i) x).symm)
    hz₀ hord₀ hpole hreg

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
  exact (P'.valuation.ne_zero_iff.mp <|
    Valuation.map_sum_ne_zero_of_ord_eq_mul_add_natCast P'.valuation A
      (fun j hj ↦ by simpa only [ord_valuation] using hAord j (P'.valuation.ne_zero_iff.mp hj))
      (P'.valuation.ne_zero_iff.mpr hA₁)) hsum

variable [FiniteDimensional F F']

/-- For a finite field extension `F' / F`, the ramification index of a place is at most the degree
of the extension. -/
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

/-- For a finite field extension `F' / F`, the residue field of a place is finite-dimensional over
the residue field of the place below it. -/
instance finiteDimensional_residueField_restrict :
    FiniteDimensional (P'.restrict k F).ResidueField P'.ResidueField :=
  Module.rank_lt_aleph0_iff.mp
    (lt_of_le_of_lt (rank_residueField_le k F P') (Cardinal.natCast_lt_aleph0))

/-- **The fundamental inequality at a single place** (Stichtenoth, Theorem 3.1.11 and
Corollary 3.1.12): for a finite field extension `F' / F`, the ramification index times the relative
degree of a place `P'` of `F' / k'` over the place of `F / k` it lies over is at most the degree of
the extension. -/
theorem ramificationIdx_mul_relativeDegree_le_finrank :
    ramificationIdx F P' * relativeDegree k F P' ≤ Module.finrank F F' := by
  calc ramificationIdx F P' * relativeDegree k F P'
      ≤ ramificationIdx F P' * (Module.finrank F F' / ramificationIdx F P') := by
        rw [relativeDegree_def]
        exact Nat.mul_le_mul_left _ (Module.finrank_le_of_rank_le (rank_residueField_le k F P'))
    _ ≤ Module.finrank F F' := by
        rw [mul_comm]
        exact Nat.div_mul_le_self _ _

/-- For a finite field extension `F' / F`, the relative degree of a place is at most the degree of
the extension. -/
theorem relativeDegree_le_finrank : relativeDegree k F P' ≤ Module.finrank F F' :=
  le_trans (Nat.le_mul_of_pos_left _ (ramificationIdx_pos F P'))
    (ramificationIdx_mul_relativeDegree_le_finrank k F P')

end Bound

end Place

end TauCeti
