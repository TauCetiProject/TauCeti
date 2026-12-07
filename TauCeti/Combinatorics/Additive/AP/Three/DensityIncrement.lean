/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.AP.Three.Fourier
public import TauCeti.Combinatorics.Additive.Fourier.Fiber
public import Mathlib.LinearAlgebra.Dual.Defs
import TauCeti.NumberTheory.AddCharacter.Classification

/-!
# Hyperplane density increments for sets without three-term progressions

Let `V` be a finite vector space over `ZMod p`, with `p` prime. A set `A` without
nontrivial three-term progressions and with `2 |V| ≤ |A|²` has increased density on
some hyperplane coset: if `α = |A| / |V|`, that density is at least `α + α²/4`.
This is the density increment used in the proof of Meshulam's theorem.

The functional is obtained by factoring a large nontrivial character through the standard
character of `ZMod p`. The large-fiber estimate then supplies the desired coset.
The statement applies to arbitrary finite vector spaces, so it can be iterated on kernels
without choosing coordinates.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, Lemmas 6.2.6–6.2.8.
-/

public section

namespace Finset

/-- **Hyperplane density increment.** A progression-free set of density `α` in a finite
vector space over `ZMod p` has density at least `α + α²/4` on a hyperplane coset whenever
`2 |V| ≤ |A|²`. The density on `{x | φ x = c}` is `p * #{a ∈ A | φ a = c} / |V|`.
-/
theorem exists_hyperplane_density_increment {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V] (A : Finset V)
    (hA : ThreeAPFree (A : Set V)) (hsize : 2 * (Fintype.card V : ℝ) ≤ (#A : ℝ) ^ 2) :
    ∃ φ : Module.Dual (ZMod p) V, φ ≠ 0 ∧ ∃ c : ZMod p,
      (#A : ℝ) / Fintype.card V + ((#A : ℝ) / Fintype.card V) ^ 2 / 4 ≤
        p * (#{a ∈ A | φ a = c} : ℝ) / Fintype.card V := by
  classical
  have : Nontrivial V := by
    by_contra h
    have : Subsingleton V := not_nontrivial_iff_subsingleton.mp h
    have hcard : Fintype.card V = 1 :=
      Fintype.card_eq_one_of_forall_eq (fun x ↦ Subsingleton.elim x (0 : V))
    have hbound : (#A : ℝ) ≤ 1 := by exact_mod_cast A.card_le_one_of_subsingleton
    rw [hcard] at hsize
    norm_num at hsize
    nlinarith [show (0 : ℝ) ≤ #A by positivity]
  obtain ⟨χ, hχ, hlarge⟩ := A.exists_ne_zero_norm_charSum_ge_of_threeAPFree hA
  have hstd : IsUnit ((ZMod.stdAddChar (N := p)) 1 - 1) := by
    apply isUnit_iff_ne_zero.mpr
    rw [sub_ne_zero, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))]
    exact fun h ↦ one_ne_zero (ZMod.injective_stdAddChar h)
  obtain ⟨l, hl, _⟩ := (ZMod.stdAddChar (N := p)).existsUnique_compAddMonoidHom hstd χ
    (ZModModule.char_nsmul_eq_zero p)
  let φ := l.toZModLinearMap p
  have hφ : φ ≠ 0 := by
    intro h
    apply hχ
    rw [← hl]
    ext x
    have hx := LinearMap.congr_fun h x
    simpa [φ, AddMonoidHom.coe_toZModLinearMap] using congrArg ZMod.stdAddChar hx
  have hstd_ne : (ZMod.stdAddChar (N := p)) ≠ 0 := by
    intro h
    apply hstd.ne_zero
    simp [h]
  obtain ⟨c, hc⟩ := A.exists_card_add_norm_sum_le_card_mul_card_filter φ
    (ZMod.stdAddChar (N := p)) hstd_ne
  have hsum : (∑ a ∈ A, ZMod.stdAddChar (φ a)) = A.charSum χ := by
    rw [charSum_def]
    apply sum_congr rfl
    intro a _
    exact DFunLike.congr_fun hl a
  rw [hsum, ZMod.card] at hc
  refine ⟨φ, hφ, c, ?_⟩
  have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hhalf : (#A : ℝ) ^ 2 / (2 * Fintype.card V) ≤ ‖A.charSum χ‖ := by
    have := (le_div_iff₀ hV).mpr hsize
    rw [mul_comm (2 : ℝ), div_mul_eq_div_div]
    linarith
  apply (le_div_iff₀ hV).mpr
  field_simp at hhalf ⊢
  nlinarith

end Finset
