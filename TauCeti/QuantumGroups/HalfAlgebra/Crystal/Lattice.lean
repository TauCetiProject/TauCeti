/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Crystal.Grading
public import TauCeti.RepresentationTheory.Crystal.Basis.ResidueClass
import TauCeti.QuantumGroups.HalfAlgebra.DividedPower
import TauCeti.QuantumGroups.HalfAlgebra.RankOne

/-!
# Kashiwara's lattice `L(∞)` of the half algebra and the set `B(∞)`

Let `f` be the half algebra over a field `K` of a symmetric bicharacter `χ`, with generators `θᵢ`,
and suppose that `χ i i = tᵢ²` with all quantum factorials `[n]_(tᵢ)!` nonzero, so that Kashiwara's
lowering operators `𝐟ᵢ` (`halfKashiwaraF`, usually written as `fᵢ` with a tilde) are defined. For a
commutative ring `O` with a map to `K`, the lattice `L(∞)` (`halfCrystalLattice`) is the `O`-span of
the elements `𝐟_(i₁) ⋯ 𝐟_(iₗ) 1`. It is the smallest `O`-submodule of `f` that contains `1` and is
stable under every `𝐟ᵢ`, and it contains the divided powers `θᵢ^(n) = 𝐟ᵢⁿ 1`. It is the sum of its
intersections with the graded pieces `f_ν`, which are finitely generated, and it spans `f` over `K`.
If `O` is a valuation ring contained in `K`, then `L(∞)` is a free `O`-module.

If `O` is a local ring with maximal ideal `𝔪`, then `B(∞)` (`halfCrystalClasses`) is the set of the
nonzero classes of the elements `𝐟_(i₁) ⋯ 𝐟_(iₗ) 1` in `L(∞) / 𝔪 L(∞)`. It spans this quotient, and
each `𝐟ᵢ` maps it to itself, up to zero.

For Kashiwara's algebra `f`, the half algebra of the bicharacter `q^(-(αᵢ, αⱼ))` with
`tᵢ = (q⁻¹)^(dᵢ)`, and the ring `O` of rational functions regular at `q = 0`, Kashiwara proved, by
his grand loop, that `L(∞)` is a crystal lattice of `f`, and that `B(∞)` is a crystal basis: it is a
basis of `L(∞) / q L(∞)`, and it is stable up to zero under the raising operators too. These two
statements are proved in `HalfAlgebra/Crystal/Basis.lean`, for every Cartan datum.

## Main definitions

* `TauCeti.halfCrystalLattice`: the lattice `L(∞)`.
* `TauCeti.halfCrystalClasses`: the set `B(∞)` in `L(∞) / 𝔪 L(∞)`.

## Main results

* `TauCeti.one_mem_halfCrystalLattice`, `TauCeti.halfKashiwaraF_mem_halfCrystalLattice`: `1 ∈ L(∞)`,
  and `L(∞)` is stable under the `𝐟ᵢ`.
* `TauCeti.halfCrystalLattice_le`: `L(∞)` is the smallest such submodule.
* `TauCeti.quantumDividedPower_mem_halfCrystalLattice`: `θᵢ^(n) ∈ L(∞)`.
* `TauCeti.list_prod_map_halfKashiwaraF_one`: if there is only one index, a product of `n` operators
  `𝐟ᵢ` maps `1` to `θᵢ^(n)`.
* `TauCeti.halfCrystalLattice_eq_span_range_quantumDividedPower`: if there is only one index, `L(∞)`
  is the span of the divided powers `θᵢ^(n)`.
* `TauCeti.halfCrystalLattice_le_iSup_inf_halfGradedPiece`: `L(∞)` is the sum of the `L(∞) ∩ f_ν`.
* `TauCeti.span_halfCrystalLattice_eq_top`: `L(∞)` spans `f` over `K`.
* `TauCeti.fg_halfCrystalLattice_inf_halfGradedPiece`,
  `TauCeti.halfCrystalLattice_inf_halfGradedPiece_zero`: the `L(∞) ∩ f_ν` are finitely generated,
  and `L(∞) ∩ f_0 = O 1`.
* `TauCeti.free_halfCrystalLattice`: `L(∞)` is free over a valuation ring that embeds into `K`.
* `TauCeti.span_halfCrystalClasses`, `TauCeti.mk_one_mem_halfCrystalClasses`,
  `TauCeti.mk_halfKashiwaraF_mem_halfCrystalClasses`: `B(∞)` spans `L(∞) / 𝔪 L(∞)`, contains the
  class of `1`, and is stable under the `𝐟ᵢ` up to zero.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §3.
* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), (3.3.2).
-/

public section

namespace TauCeti

variable {K I : Type*} [Field K] [DecidableEq I] (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i)
  {t : I → K} (ht : ∀ i, χ i i = t i ^ 2) (hgen : ∀ i n, quantumFactorial (t i) n ≠ 0)
  (O : Type*) [CommSemiring O] [Algebra O K]

/-- Kashiwara's lowering operators `𝐟ⱼ` on the half algebra. -/
local notation "𝐟" => fun j => halfKashiwaraF χ hχ j (ht j) (hgen j)

/-- **Kashiwara's lattice `L(∞)`**: the `O`-span of the elements `𝐟_(i₁) ⋯ 𝐟_(iₗ) 1` of the half
algebra, where the `𝐟ᵢ` are Kashiwara's lowering operators (`halfKashiwaraF`). -/
noncomputable def halfCrystalLattice : Submodule O (Half χ hχ) :=
  wordLattice O 𝐟 1

theorem halfCrystalLattice_def : halfCrystalLattice χ hχ ht hgen O = wordLattice O 𝐟 1 := (rfl)

variable {χ hχ O}

@[simp]
theorem one_mem_halfCrystalLattice : (1 : Half χ hχ) ∈ halfCrystalLattice χ hχ ht hgen O :=
  mem_wordLattice_self

/-- `L(∞)` is stable under Kashiwara's lowering operators. -/
theorem halfKashiwaraF_mem_halfCrystalLattice (i : I) {P : Half χ hχ}
    (hP : P ∈ halfCrystalLattice χ hχ ht hgen O) :
    halfKashiwaraF χ hχ i (ht i) (hgen i) P ∈ halfCrystalLattice χ hχ ht hgen O :=
  apply_mem_wordLattice (F := 𝐟) i hP

/-- `L(∞)` is contained in every `O`-submodule of the half algebra which contains `1` and is stable
under Kashiwara's lowering operators. -/
theorem halfCrystalLattice_le {N : Submodule O (Half χ hχ)} (h1 : (1 : Half χ hχ) ∈ N)
    (hN : ∀ i, ∀ P ∈ N, halfKashiwaraF χ hχ i (ht i) (hgen i) P ∈ N) :
    halfCrystalLattice χ hχ ht hgen O ≤ N :=
  wordLattice_le h1 hN

/-- The divided powers `θᵢ^(n) = 𝐟ᵢⁿ 1` lie in `L(∞)`. -/
theorem quantumDividedPower_mem_halfCrystalLattice (i : I) (n : ℕ) :
    quantumDividedPower (t i) (halfGenerator χ hχ i) n ∈ halfCrystalLattice χ hχ ht hgen O := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← halfKashiwaraF_quantumDividedPower (ht i) (hgen i)]
    exact halfKashiwaraF_mem_halfCrystalLattice ht hgen i ih

/-- If `i` is the only index, then a product of `n` of Kashiwara's lowering operators maps `1` to
`θᵢ^(n)`. -/
theorem list_prod_map_halfKashiwaraF_one [Subsingleton I] (i : I) (l : List I) :
    (l.map 𝐟).prod 1 = quantumDividedPower (t i) (halfGenerator χ hχ i) l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain rfl := Subsingleton.elim i j
    simp [ih]

/-- If `i` is the only index, then `L(∞)` is the `O`-span of the divided powers `θᵢ^(n)`. -/
theorem halfCrystalLattice_eq_span_range_quantumDividedPower [Subsingleton I] (i : I) :
    halfCrystalLattice χ hχ ht hgen O =
      Submodule.span O (Set.range (quantumDividedPower (t i) (halfGenerator χ hχ i))) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [halfCrystalLattice_def, wordLattice_le_iff]
    intro l
    rw [list_prod_map_halfKashiwaraF_one ht hgen i]
    exact Submodule.subset_span ⟨_, rfl⟩
  · rintro _ ⟨n, rfl⟩
    exact quantumDividedPower_mem_halfCrystalLattice ht hgen i n

/-! ### The graded pieces -/

/-- `L(∞)` is the sum of its intersections with the graded pieces of the half algebra. -/
theorem halfCrystalLattice_le_iSup_inf_halfGradedPiece :
    halfCrystalLattice χ hχ ht hgen O ≤ ⨆ ν, halfCrystalLattice χ hχ ht hgen O ⊓
      (halfGradedPiece χ hχ ν).restrictScalars O :=
  wordLattice_le_iSup_inf (SetLike.one_mem_graded (halfGradedPiece χ hχ)) fun i ν =>
    ⟨ν + Finsupp.single i 1, fun _ hP => halfKashiwaraF_mem_halfGradedPiece (ht i) (hgen i) hP⟩

/-- The homogeneous elements of the half algebra are `K`-combinations of the elements
`𝐟_(i₁) ⋯ 𝐟_(iₗ) 1`. -/
private theorem halfGradedPiece_le_halfCrystalLattice (ν : I →₀ ℕ) :
    halfGradedPiece χ hχ ν ≤ halfCrystalLattice χ hχ ht hgen K := by
  obtain ⟨n, hn⟩ : ∃ n, ν.degree = n := ⟨_, rfl⟩
  induction n generalizing ν with
  | zero =>
    obtain rfl := (Finsupp.degree_eq_zero_iff ν).1 hn
    rw [halfGradedPiece_zero, Submodule.span_singleton_le_iff_mem]
    exact one_mem_halfCrystalLattice ht hgen
  | succ n ih =>
    rw [halfGradedPiece_eq_wordSpan]
    intro x hx
    induction hx using GradedAlgebra.wordSpan_induction with
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx => exact Submodule.smul_mem _ r hx
    | word l hl =>
      obtain _ | ⟨i, l⟩ := l
      · simp
      obtain rfl : (l.map fun j => Finsupp.single j 1).sum + Finsupp.single i 1 = ν := by
        rw [← hl, List.map_cons, List.sum_cons, add_comm]
      have hy : (l.map (halfGenerator χ hχ)).prod ∈
          halfGradedPiece χ hχ (l.map fun j => Finsupp.single j 1).sum := by
        rw [halfGradedPiece_eq_wordSpan]
        exact GradedAlgebra.prod_mem_wordSpan_of_eq rfl
      -- `θᵢ y = 𝐟ᵢ (𝐞ᵢ (θᵢ y))`, and `𝐞ᵢ (θᵢ y)` has the degree of `y`
      rw [List.map_cons, List.prod_cons,
        ← halfKashiwaraF_halfKashiwaraE (ht i) (hgen i) ⟨_, LinearMap.mulLeft_apply K _ _⟩]
      refine halfKashiwaraF_mem_halfCrystalLattice ht hgen i
        (ih _ (by simpa using hn) (halfKashiwaraE_mem_halfGradedPiece _ _ ?_))
      rw [add_comm]
      exact SetLike.mul_mem_graded (halfGenerator_mem_halfGradedPiece χ hχ i) hy

/-- **`L(∞)` spans the half algebra over `K`**: the elements `𝐟_(i₁) ⋯ 𝐟_(iₗ) 1` do. -/
theorem span_halfCrystalLattice_eq_top :
    Submodule.span K (halfCrystalLattice χ hχ ht hgen O : Set (Half χ hχ)) = ⊤ := by
  rw [halfCrystalLattice_def, wordLattice_def, Submodule.span_span_of_tower, ← wordLattice_def,
    ← halfCrystalLattice_def, eq_top_iff,
    ← (DirectSum.Decomposition.isInternal (halfGradedPiece χ hχ)).submodule_iSup_eq_top]
  exact iSup_le (halfGradedPiece_le_halfCrystalLattice ht hgen)

section Ring

variable {O : Type*} [CommRing O] [Algebra O K]

/-- For a commutative ring `O`, the intersection of `L(∞)` with a graded piece of the half algebra
is a finitely generated `O`-module. -/
theorem fg_halfCrystalLattice_inf_halfGradedPiece (ν : I →₀ ℕ) :
    (halfCrystalLattice χ hχ ht hgen O ⊓ (halfGradedPiece χ hχ ν).restrictScalars O).FG := by
  rw [halfCrystalLattice_def]
  exact fg_wordLattice_inf (F := 𝐟)
    (DirectSum.Decomposition.isInternal (halfGradedPiece χ hχ)).submodule_iSupIndep
    (Finsupp.linearIndependent_single_one ℕ I)
    (fun i => isHomogeneous_halfKashiwaraF (ht i) (hgen i))
    (SetLike.one_mem_graded (halfGradedPiece χ hχ)) ν

/-- For a commutative ring `O`, the part of `L(∞)` in degree zero is `O 1`. -/
theorem halfCrystalLattice_inf_halfGradedPiece_zero :
    halfCrystalLattice χ hχ ht hgen O ⊓ (halfGradedPiece χ hχ 0).restrictScalars O =
      Submodule.span O {1} := by
  rw [halfCrystalLattice_def]
  exact wordLattice_inf_eq_span_singleton (F := 𝐟)
    (DirectSum.Decomposition.isInternal (halfGradedPiece χ hχ)).submodule_iSupIndep
    (Finsupp.linearIndependent_single_one ℕ I)
    (fun i => isHomogeneous_halfKashiwaraF (ht i) (hgen i))
    (SetLike.one_mem_graded (halfGradedPiece χ hχ))

/-- If `O` is a valuation ring that embeds into `K`, then `L(∞)` is a free `O`-module. -/
theorem free_halfCrystalLattice [IsDomain O] [ValuationRing O] [FaithfulSMul O K] :
    Module.Free O (halfCrystalLattice χ hχ ht hgen O) := by
  have : Module.IsTorsionFree O (Half χ hχ) := .trans_faithfulSMul O K _
  rw [halfCrystalLattice_def]
  exact free_wordLattice (F := 𝐟)
    (DirectSum.Decomposition.isInternal (halfGradedPiece χ hχ)).submodule_iSupIndep
    (Finsupp.linearIndependent_single_one ℕ I)
    (fun i => isHomogeneous_halfKashiwaraF (ht i) (hgen i))
    (SetLike.one_mem_graded (halfGradedPiece χ hχ))

end Ring

/-! ### The set `B(∞)` -/

section Classes

variable (χ hχ) (O : Type*) [CommRing O] [IsLocalRing O] [Algebra O K]

/-- **Kashiwara's set `B(∞)`**: the nonzero classes in `L(∞) / 𝔪 L(∞)` of the elements
`𝐟_(i₁) ⋯ 𝐟_(iₗ) 1`, where `𝔪` is the maximal ideal of the local ring `O` and the `𝐟ᵢ` are
Kashiwara's lowering operators (`halfKashiwaraF`). -/
noncomputable def halfCrystalClasses : Set (halfCrystalLattice χ hχ ht hgen O ⧸
    (IsLocalRing.maximalIdeal O • ⊤ : Submodule O (halfCrystalLattice χ hχ ht hgen O))) :=
  wordResidueClasses 𝐟 1 (halfCrystalLattice χ hχ ht hgen O)

theorem halfCrystalClasses_def : halfCrystalClasses χ hχ ht hgen O =
    wordResidueClasses 𝐟 1 (halfCrystalLattice χ hχ ht hgen O) := (rfl)

variable {χ hχ O}

theorem mem_halfCrystalClasses {b : halfCrystalLattice χ hχ ht hgen O ⧸
    (IsLocalRing.maximalIdeal O • ⊤ : Submodule O (halfCrystalLattice χ hχ ht hgen O))} :
    b ∈ halfCrystalClasses χ hχ ht hgen O ↔ b ≠ 0 ∧
      ∃ (w : List I) (h : (w.map 𝐟).prod 1 ∈ halfCrystalLattice χ hχ ht hgen O),
        Submodule.Quotient.mk ⟨_, h⟩ = b := by
  rw [halfCrystalClasses_def]
  exact mem_wordResidueClasses

@[simp]
theorem zero_notMem_halfCrystalClasses : 0 ∉ halfCrystalClasses χ hχ ht hgen O := by
  rw [halfCrystalClasses_def]
  exact zero_notMem_wordResidueClasses

/-- `B(∞)` spans `L(∞) / 𝔪 L(∞)`. -/
theorem span_halfCrystalClasses :
    Submodule.span (O ⧸ IsLocalRing.maximalIdeal O) (halfCrystalClasses χ hχ ht hgen O) = ⊤ := by
  rw [halfCrystalClasses_def]
  exact span_wordResidueClasses (halfCrystalLattice_def ..)

/-- The class of `1` lies in `B(∞)`. -/
@[simp]
theorem mk_one_mem_halfCrystalClasses :
    Submodule.Quotient.mk ⟨1, one_mem_halfCrystalLattice ht hgen⟩ ∈
      halfCrystalClasses χ hχ ht hgen O := by
  rw [halfCrystalClasses_def]
  exact iSupIndep.mk_self_mem_wordResidueClasses (F := 𝐟)
    (DirectSum.Decomposition.isInternal (halfGradedPiece χ hχ)).submodule_iSupIndep
    (Finsupp.linearIndependent_single_one ℕ I)
    (fun i => isHomogeneous_halfKashiwaraF (ht i) (hgen i))
    (SetLike.one_mem_graded (halfGradedPiece χ hχ)) one_ne_zero (halfCrystalLattice_def ..)

/-- If the class of `P ∈ L(∞)` lies in `B(∞)`, then so does the class of `𝐟ᵢ P`, unless
`𝐟ᵢ P ∈ 𝔪 L(∞)`. -/
theorem mk_halfKashiwaraF_mem_halfCrystalClasses (i : I) {P : Half χ hχ}
    (hP : P ∈ halfCrystalLattice χ hχ ht hgen O)
    (h : Submodule.Quotient.mk ⟨P, hP⟩ ∈ halfCrystalClasses χ hχ ht hgen O)
    (hi : halfKashiwaraF χ hχ i (ht i) (hgen i) P ∉
      IsLocalRing.maximalIdeal O • halfCrystalLattice χ hχ ht hgen O) :
    Submodule.Quotient.mk ⟨_, halfKashiwaraF_mem_halfCrystalLattice ht hgen i hP⟩ ∈
      halfCrystalClasses χ hχ ht hgen O := by
  rw [halfCrystalClasses_def] at h ⊢
  exact mk_apply_mem_wordResidueClasses (F := 𝐟)
    (fun j _ hy => halfKashiwaraF_mem_halfCrystalLattice ht hgen j hy) i hP h hi

/-- The degree zero part of `B(∞)` consists exactly of the class of `1`. -/
theorem mk_mem_halfCrystalClasses_iff_of_mem_halfGradedPiece_zero {x : Half χ hχ}
    (hx : x ∈ halfCrystalLattice χ hχ ht hgen O) (hx₀ : x ∈ halfGradedPiece χ hχ 0) :
    Submodule.Quotient.mk ⟨x, hx⟩ ∈ halfCrystalClasses χ hχ ht hgen O ↔
      (Submodule.Quotient.mk ⟨x, hx⟩ : halfCrystalLattice χ hχ ht hgen O ⧸
        (IsLocalRing.maximalIdeal O • ⊤ : Submodule O (halfCrystalLattice χ hχ ht hgen O))) =
      Submodule.Quotient.mk ⟨1, one_mem_halfCrystalLattice ht hgen⟩ := by
  rw [halfCrystalClasses_def]
  exact iSupIndep.mk_mem_wordResidueClasses_iff_of_mem_self (F := 𝐟)
    (DirectSum.Decomposition.isInternal (halfGradedPiece χ hχ)).submodule_iSupIndep
    (Finsupp.linearIndependent_single_one ℕ I)
    (fun i => isHomogeneous_halfKashiwaraF (ht i) (hgen i))
    (SetLike.one_mem_graded (halfGradedPiece χ hχ)) one_ne_zero (halfCrystalLattice_def ..) hx hx₀

/-- In degree `n αᵢ` the set `B(∞)` consists exactly of the class of `θᵢ^(n)`. -/
theorem mk_mem_halfCrystalClasses_iff_of_mem_halfGradedPiece_single (i : I) (n : ℕ)
    {x : Half χ hχ} (hx : x ∈ halfCrystalLattice χ hχ ht hgen O)
    (hxν : x ∈ halfGradedPiece χ hχ (Finsupp.single i n)) :
    Submodule.Quotient.mk ⟨x, hx⟩ ∈ halfCrystalClasses χ hχ ht hgen O ↔
      (Submodule.Quotient.mk ⟨x, hx⟩ : halfCrystalLattice χ hχ ht hgen O ⧸
        (IsLocalRing.maximalIdeal O • ⊤ : Submodule O (halfCrystalLattice χ hχ ht hgen O))) =
      Submodule.Quotient.mk ⟨_, quantumDividedPower_mem_halfCrystalLattice ht hgen i n⟩ := by
  have hne := (linearIndependent_quantumDividedPower_halfGenerator (hχ := hχ)
    (ht i) (hgen i)).ne_zero n
  rw [halfCrystalClasses_def, iSupIndep.mk_mem_wordResidueClasses_iff_of_mem_add_nsmul
    (u := quantumDividedPower (t i) (halfGenerator χ hχ i))
    (DirectSum.Decomposition.isInternal (halfGradedPiece χ hχ)).submodule_iSupIndep
    (Finsupp.linearIndependent_single_one ℕ I)
    (fun j => isHomogeneous_halfKashiwaraF (ht j) (hgen j))
    (SetLike.one_mem_graded (halfGradedPiece χ hχ)) (halfCrystalLattice_def ..) i
    (by simp) (halfKashiwaraF_quantumDividedPower (ht i) (hgen i)) n hx (by simpa using hxν),
    eq_comm, Submodule.Quotient.eq, Submodule.mem_smul_top_iff]
  simp [hne]

/-- Every divided power `θᵢ^(n)` has nonzero class in `B(∞)`. -/
@[simp]
theorem mk_quantumDividedPower_mem_halfCrystalClasses (i : I) (n : ℕ) :
    Submodule.Quotient.mk ⟨_, quantumDividedPower_mem_halfCrystalLattice ht hgen i n⟩ ∈
      halfCrystalClasses χ hχ ht hgen O :=
  (mk_mem_halfCrystalClasses_iff_of_mem_halfGradedPiece_single ht hgen i n _
    (quantumDividedPower_halfGenerator_mem_halfGradedPiece χ hχ i (t i) n)).2 rfl

end Classes

end TauCeti
