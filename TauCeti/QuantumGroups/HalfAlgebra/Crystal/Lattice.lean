/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Crystal.Operators
public import TauCeti.RepresentationTheory.Crystal.Basis.WordLattice

/-!
# Kashiwara's lattice `L(∞)` of the half algebra

Let `f` be the half algebra over a field `K` of a symmetric bicharacter `χ`, with generators `θᵢ`,
and suppose that `χ i i = tᵢ²` with all quantum factorials `[n]_(tᵢ)!` nonzero, so that Kashiwara's
lowering operators `𝐟ᵢ` (`halfKashiwaraF`, usually written as `fᵢ` with a tilde) are defined. For
a ring `O` with a map to `K`, the lattice `L(∞)` (`halfCrystalLattice`) is the `O`-span of the
elements `𝐟_(i₁) ⋯ 𝐟_(iₗ) 1`. It is the smallest `O`-submodule of `f` that contains `1` and is
stable under every `𝐟ᵢ`, and it contains the divided powers `θᵢ^(n) = 𝐟ᵢⁿ 1`.

For Kashiwara's algebra `f`, the half algebra of the bicharacter `q^(-(αᵢ, αⱼ))` with
`tᵢ = (q⁻¹)^(dᵢ)`, and the ring `O` of rational functions regular at `q = 0`, Kashiwara proved, by
his grand loop, that `L(∞)` is a crystal lattice of `f`, with the crystal basis `B(∞)` formed by
the nonzero classes of the `𝐟_(i₁) ⋯ 𝐟_(iₗ) 1` modulo `q L(∞)`.

## Main definitions

* `TauCeti.halfCrystalLattice`: the lattice `L(∞)`.

## Main results

* `TauCeti.one_mem_halfCrystalLattice`, `TauCeti.halfKashiwaraF_mem_halfCrystalLattice`: `1 ∈ L(∞)`,
  and `L(∞)` is stable under the `𝐟ᵢ`.
* `TauCeti.halfCrystalLattice_le`: `L(∞)` is the smallest such submodule.
* `TauCeti.quantumDividedPower_mem_halfCrystalLattice`: `θᵢ^(n) ∈ L(∞)`.
* `TauCeti.list_prod_map_halfKashiwaraF_one`: if there is only one index, a product of `n` operators
  `𝐟ᵢ` maps `1` to `θᵢ^(n)`.
* `TauCeti.halfCrystalLattice_eq_span_range_quantumDividedPower`: if there is only one index, `L(∞)`
  is the span of the divided powers `θᵢ^(n)`.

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

end TauCeti
