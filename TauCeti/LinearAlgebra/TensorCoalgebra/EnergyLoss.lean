/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.TensorCoalgebra.CoalgHom
import Mathlib.Tactic.Linarith

/-!
# Energy losses of coalgebra morphisms of reduced tensor coalgebras

Let `F` and `G` be real-indexed filtrations of modules `M` and `N`, read as energy filtrations:
`x ∈ F c` means that `x` has energy at least `c`. A linear map `f : Tᶜ(M) ⟶ N` on the reduced
tensor words, the Taylor components of a coalgebra morphism, has **loss** `C = (C k)ₖ` when it
lowers energy by at most `C k` on words of length `k`:

`ν(f(x₁ ⋯ x_k)) ≥ ν(x₁) + ⋯ + ν(x_k) - C k`

(`TauCeti.ReducedTensorWords.HasLoss`). The losses are arbitrary real numbers: a loss `0` is the
nonnegative energy bound of filtered `A∞` structures, and a positive loss allows a bounded drop
of filtration, as for comparison maps of Floer complexes that move a Hamiltonian.

The coalgebra morphism `coalgHom f` sends a word to the sum, over all ways of cutting it into
consecutive nonempty blocks `B₁ ⋯ B_j`, of the word `f(B₁) ⋯ f(B_j)`. The cuts of a word of length
`n` are the compositions `(i₁, …, i_j)` of `n` (Mathlib's `Composition n`), and the summand of a
cut is a word of length `j` whose energy has dropped by at most `C i₁ + ⋯ + C i_j`
(`TauCeti.ReducedTensorWords.HasLoss.coalgHom_of_tprod_mem`). To record both the length and the
drop, words are measured by the submodules
`TauCeti.ReducedTensorWords.energyFiltration R F k c` spanned by the pure words of length `k` and
energy at least `c`.

Consequently, if `g : Tᶜ(N) ⟶ P` has loss `C'` then the Taylor components `g ∘ coalgHom f` of the
composite coalgebra morphism have loss

`C'' n = max_{(i₁, …, i_j)} (C' j + C i₁ + ⋯ + C i_j)`,

the maximum over the compositions of `n` (`TauCeti.compositeLoss`,
`TauCeti.ReducedTensorWords.HasLoss.comp_coalgHom`). In arity one this is `C'₁ + C₁`, and in arity
two it is `max (C'₁ + C₂) (C'₂ + 2 C₁)` (`TauCeti.compositeLoss_one`,
`TauCeti.compositeLoss_two`).

## Main definitions

* `TauCeti.compositeLoss`: the loss of a composite, the maximum over compositions.
* `TauCeti.ReducedTensorWords.energyFiltration`: the span of the pure words of length `k` and energy
  at least `c`.
* `TauCeti.ReducedTensorWords.HasLoss`: a linear map on reduced tensor words with loss `C`.

## Main results

* `TauCeti.compositeLoss_one` and `TauCeti.compositeLoss_two`: the composite loss in arities one
  and two.
* `TauCeti.ReducedTensorWords.HasLoss.coalgHom_of_tprod_mem`: the energy bound of the coalgebra
  morphism with Taylor components of loss `C`, indexed by the compositions of the word length.
* `TauCeti.ReducedTensorWords.HasLoss.comp_coalgHom`: composing coalgebra morphisms composes their
  losses by `TauCeti.compositeLoss`.
* `TauCeti.ReducedTensorWords.hasLoss_letter`: the Taylor components of the identity have loss
  zero.

## References

* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Lagrangian intersection Floer theory: anomaly and
  obstruction, Part I*, AMS/IP Studies in Advanced Mathematics 46.1, 2009, Chapter 3, for
  filtered `A∞` algebras and their homomorphisms.
* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.4, for the components
  of a composite of `A∞` morphisms as a sum over the cuts of a word.
-/

public section

open Finset

universe uR uM uN uP

namespace TauCeti

/-! ### Composite losses -/

/-- The **loss of a composite**: for losses `C` of the inner and `C'` of the outer coalgebra
morphism, the maximum over the compositions `(i₁, …, i_j)` of `n` of
`C' j + C i₁ + ⋯ + C i_j`. -/
noncomputable def compositeLoss (C' C : ℕ → ℝ) (n : ℕ) : ℝ :=
  univ.sup' univ_nonempty fun c : Composition n ↦ C' c.length + (c.blocks.map C).sum

variable {C' C : ℕ → ℝ}

/-- The contribution of every composition is at most the composite loss. -/
theorem le_compositeLoss {n : ℕ} (c : Composition n) :
    C' c.length + (c.blocks.map C).sum ≤ compositeLoss C' C n :=
  le_sup' (fun c : Composition n ↦ C' c.length + (c.blocks.map C).sum) (mem_univ c)

/-- The composite loss is at most `L` exactly when the contribution of every composition is. -/
theorem compositeLoss_le_iff {n : ℕ} {L : ℝ} :
    compositeLoss C' C n ≤ L ↔ ∀ c : Composition n, C' c.length + (c.blocks.map C).sum ≤ L := by
  simp [compositeLoss, sup'_le_iff]

/-- The composite loss in arity one: `C'₁ + C₁`. -/
@[simp]
theorem compositeLoss_one : compositeLoss C' C 1 = C' 1 + C 1 := by
  refine le_antisymm (compositeLoss_le_iff.2 fun c ↦ ?_) ?_
  · obtain rfl : c = Composition.ones 1 :=
      Composition.eq_ones_iff_length.2 (le_antisymm c.length_le (c.length_pos_iff.2 one_pos))
    simp
  · simpa using le_compositeLoss (C' := C') (C := C) (Composition.ones 1)

/-- The composite loss in arity two: `max (C'₁ + C₂) (C'₂ + 2 C₁)`, from the compositions `(2)` and
`(1, 1)`. -/
@[simp]
theorem compositeLoss_two : compositeLoss C' C 2 = max (C' 1 + C 2) (C' 2 + (C 1 + C 1)) := by
  refine le_antisymm (compositeLoss_le_iff.2 fun c ↦ ?_) (max_le ?_ ?_)
  · have h₁ := c.length_le
    have h₂ := c.length_pos_iff.2 two_pos
    rcases (by omega : c.length = 1 ∨ c.length = 2) with h | h
    · obtain rfl : c = Composition.single 2 two_pos :=
        (Composition.eq_single_iff_length two_pos).2 h
      simp
    · obtain rfl : c = Composition.ones 2 := Composition.eq_ones_iff_length.2 h
      simp
  · simpa using le_compositeLoss (C' := C') (C := C) (Composition.single 2 two_pos)
  · simpa using le_compositeLoss (C' := C') (C := C) (Composition.ones 2)

/-- The composite loss of two zero losses is zero (so, via
`TauCeti.ReducedTensorWords.HasLoss.comp_coalgHom`, composites of loss-zero maps have loss
zero). -/
@[simp]
theorem compositeLoss_zero_zero : compositeLoss 0 0 = 0 := by
  funext n
  simp [compositeLoss, Pi.zero_def, List.map_const', List.sum_replicate]

namespace ReducedTensorWords

variable {R : Type uR} {M : Type uM} {N : Type uN} {P : Type uP} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-! ### Words of a given length and energy -/

variable (R) in
/-- The **words of length `k` and energy at least `c`** for the energy filtration `F`: the span
of the pure words `x₁ ⋯ x_k` with `xᵢ ∈ F eᵢ` and `c ≤ e₁ + ⋯ + e_k`. It is zero for `k = 0`. -/
noncomputable def energyFiltration (F : ℝ → Submodule R M) (k : ℕ) (c : ℝ) :
    Submodule R (ReducedTensorWords R M) :=
  Submodule.span R {w | ∃ (hk : 0 < k) (x : Fin k → M) (e : Fin k → ℝ),
    (∀ i, x i ∈ F (e i)) ∧ c ≤ ∑ i, e i ∧ of R M ⟨k, hk⟩ (PiTensorProduct.tprod R x) = w}

variable {F : ℝ → Submodule R M} {G : ℝ → Submodule R N} {H : ℝ → Submodule R P}

/-- A pure word of length `k` whose letters have energies at least `eᵢ` has energy at least any
`c ≤ ∑ eᵢ`. -/
theorem of_tprod_mem_energyFiltration {k : ℕ} (hk : 0 < k) {x : Fin k → M} {e : Fin k → ℝ}
    (hx : ∀ i, x i ∈ F (e i)) {c : ℝ} (hc : c ≤ ∑ i, e i) :
    of R M ⟨k, hk⟩ (PiTensorProduct.tprod R x) ∈ energyFiltration R F k c :=
  Submodule.subset_span ⟨hk, x, e, hx, hc, rfl⟩

/-- **Induction on the words of length `k` and energy at least `c`.** A linear map sends them into
a submodule `S` as soon as it does so on the generating pure words. -/
theorem apply_mem_of_mem_energyFiltration {f : ReducedTensorWords R M →ₗ[R] N} {S : Submodule R N}
    {k : ℕ} {c : ℝ}
    (h : ∀ (hk : 0 < k) (x : Fin k → M) (e : Fin k → ℝ), (∀ i, x i ∈ F (e i)) → c ≤ ∑ i, e i →
      f (of R M ⟨k, hk⟩ (PiTensorProduct.tprod R x)) ∈ S)
    {w : ReducedTensorWords R M} (hw : w ∈ energyFiltration R F k c) : f w ∈ S := by
  refine (Submodule.span_le (p := S.comap f)).2 ?_ hw
  rintro _ ⟨hk, x, e, hx, hc, rfl⟩
  exact h hk x e hx hc

/-- The words of length `k` and energy at least `c` decrease with `c`. -/
theorem energyFiltration_antitone (k : ℕ) : Antitone (energyFiltration R F k) :=
  fun _ _ hcd ↦ Submodule.span_mono fun _ ⟨hk, x, e, hx, hc, hw⟩ ↦
    ⟨hk, x, e, hx, hcd.trans hc, hw⟩

/-- A single letter of energy at least `c` is a word of length one and energy at least `c`. -/
theorem ofLetter_mem_energyFiltration {a : M} {c : ℝ} (ha : a ∈ F c) :
    ofLetter R M a ∈ energyFiltration R F 1 c := by
  rw [ofLetter_eq_of_tprod]
  exact of_tprod_mem_energyFiltration (e := fun _ ↦ c) one_pos (fun _ ↦ ha) (by simp)

/-- Prepending a letter of energy at least `d` to a word of length `k` and energy at least `c`
gives a word of length `k + 1` and energy at least `d + c`. -/
theorem prepend_mem_energyFiltration {a : M} {d : ℝ} (ha : a ∈ F d) {k : ℕ} {c : ℝ}
    {w : ReducedTensorWords R M} (hw : w ∈ energyFiltration R F k c) :
    prepend R M a w ∈ energyFiltration R F (k + 1) (d + c) := by
  refine apply_mem_of_mem_energyFiltration (fun hk x e hx hc ↦ ?_) hw
  rw [prepend_of_tprod]
  refine of_tprod_mem_energyFiltration _ (e := Fin.cons d e)
    (Fin.cases (by simpa using ha) fun i ↦ by simpa using hx i) ?_
  simpa [Fin.sum_cons] using hc

/-! ### Losses of linear maps on tensor words -/

variable (F G) in
/-- A linear map `f` on the reduced tensor words has **loss** `C` from the energy filtration `F`
to `G` when it lowers energy by at most `C k` on the words of length `k`: for `xᵢ ∈ F eᵢ`,
`f(x₁ ⋯ x_k) ∈ G (e₁ + ⋯ + e_k - C k)`. -/
def HasLoss (C : ℕ → ℝ) (f : ReducedTensorWords R M →ₗ[R] N) : Prop :=
  ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → M) (e : Fin k → ℝ), (∀ i, x i ∈ F (e i)) →
    f (of R M ⟨k, hk⟩ (PiTensorProduct.tprod R x)) ∈ G (∑ i, e i - C k)

/-- Unfolding `TauCeti.ReducedTensorWords.HasLoss`: the energy bound on pure words. -/
theorem hasLoss_iff {f : ReducedTensorWords R M →ₗ[R] N} :
    HasLoss F G C f ↔ ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → M) (e : Fin k → ℝ),
      (∀ i, x i ∈ F (e i)) → f (of R M ⟨k, hk⟩ (PiTensorProduct.tprod R x)) ∈ G (∑ i, e i - C k) :=
  Iff.rfl

/-- A map of loss `C` lowers the energy of the words of length `k` and energy at least `c` by at
most `C k`, for a decreasing filtration of the target. -/
theorem HasLoss.map_mem_energyFiltration {f : ReducedTensorWords R M →ₗ[R] N}
    (hf : HasLoss F G C f) (hG : Antitone G) {k : ℕ} {c : ℝ} {w : ReducedTensorWords R M}
    (hw : w ∈ energyFiltration R F k c) : f w ∈ G (c - C k) :=
  apply_mem_of_mem_energyFiltration
    (fun hk x e hx hc ↦ hG (by linarith) (hf k hk x e hx)) hw

/-- A map of loss `C` has every larger loss, for a decreasing filtration of the target. -/
theorem HasLoss.mono {f : ReducedTensorWords R M →ₗ[R] N} (hf : HasLoss F G C f) (hG : Antitone G)
    {D : ℕ → ℝ} (hCD : C ≤ D) : HasLoss F G D f :=
  fun k hk x e hx ↦ hG (by linarith [hCD k]) (hf k hk x e hx)

/-- The projection onto single letters, the Taylor map of the identity coalgebra morphism, has
loss zero. -/
theorem hasLoss_letter : HasLoss F F 0 (letter R M) := by
  intro k hk x e hx
  have h := letter_of_tprod R M hk fun i ↦ if h : i < k then x ⟨i, h⟩ else 0
  simp only [Fin.is_lt, dite_true, Fin.eta] at h
  rw [h]
  split_ifs with hk1
  · subst hk1
    simpa using hx 0
  · exact zero_mem _

/-- **The energy bound of a coalgebra morphism on a block.** If the Taylor components `f` have
loss `C`, then `coalgHom f` sends the block `x_a ⋯ x_{a+b-1}` of a word with `xᵢ ∈ F (E i)` into
the sum, over the compositions `c` of `b`, of the words of length `c.length` and energy at least
`E a + ⋯ + E (a + b - 1)` minus the losses of the blocks of `c`. -/
theorem HasLoss.coalgHom_subword_mem {f : ReducedTensorWords R M →ₗ[R] N} (hf : HasLoss F G C f)
    {n : ℕ} {x : Fin n → M} {E : ℕ → ℝ} (hx : ∀ i : Fin n, x i ∈ F (E i)) (b a : ℕ) :
    coalgHom R f (subword R x a b) ∈ ⨆ c : Composition b,
      energyFiltration R G c.length (∑ j ∈ range b, E (a + j) - (c.blocks.map C).sum) := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
  -- Outside the intended range the block is zero.
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [subword_length_zero, map_zero]
    exact zero_mem _
  by_cases hab : a + b ≤ n
  swap
  · rw [subword_eq_zero_of_lt_add R x (by omega), map_zero]
    exact zero_mem _
  -- The Taylor components on a block of length `d` lower its energy by at most `C d`.
  have hblock : ∀ d, 0 < d → d ≤ b →
      f (subword R x a d) ∈ G (∑ j ∈ range d, E (a + j) - C d) := fun d hd hdb ↦ by
    rw [subword_eq_of_tprod R x hd (by omega)]
    simpa [Fin.sum_univ_eq_sum_range (fun j ↦ E (a + j))] using
      hf d hd _ (fun j : Fin d ↦ E (a + j)) fun j ↦ hx ⟨a + j, by have := j.isLt; omega⟩
  rw [coalgHom_subword]
  refine add_mem ?_ (sum_mem fun d hd ↦ ?_)
  · -- The block collapsed to a single letter: the composition `(b)`.
    refine Submodule.mem_iSup_of_mem (Composition.single b hb) ?_
    simpa using ofLetter_mem_energyFiltration (hblock b hb le_rfl)
  · -- A first block of length `d`, followed by the expansion of the remaining `b - d` letters.
    rw [mem_range] at hd
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · rw [subword_length_zero, map_zero, map_zero, LinearMap.zero_apply]
      exact zero_mem _
    refine Submodule.mem_comap.1 ((iSup_le fun c ↦ ?_ : _ ≤ Submodule.comap
      (prepend R N (f (subword R x a d))) _) (ih (b - d) (by omega) (a + d)))
    intro w hw
    refine Submodule.mem_iSup_of_mem
      (((Composition.single d hd0).append c).cast (by omega : d + (b - d) = b)) ?_
    have hsum : ∑ j ∈ range b, E (a + j) =
        ∑ j ∈ range d, E (a + j) + ∑ j ∈ range (b - d), E (a + d + j) := by
      rw [← sum_range_add_sum_Ico _ hd.le, sum_Ico_eq_sum_range]
      simp only [add_assoc]
    -- The cut `(d) ++ c` has one more block than `c`, the first block having length `d`.
    have hblocks : (((Composition.single d hd0).append c).cast
        (by omega : d + (b - d) = b)).blocks = d :: c.blocks := by
      rw [Composition.cast_blocks, Composition.append_blocks, Composition.single_blocks,
        List.singleton_append]
    have hlen : (((Composition.single d hd0).append c).cast
        (by omega : d + (b - d) = b)).length = c.length + 1 := by
      rw [Composition.length, hblocks, List.length_cons]
    rw [hlen]
    refine energyFiltration_antitone _ (le_of_eq ?_)
      (prepend_mem_energyFiltration (hblock d hd0 hd.le) hw)
    rw [hblocks, List.map_cons, List.sum_cons, hsum]
    ring

/-- **The energy bound of a coalgebra morphism.** If the Taylor components `f` have loss `C`, then
`coalgHom f` sends a pure word `x₁ ⋯ xₙ` with `xᵢ ∈ F eᵢ` into the sum, over the compositions `c`
of `n`, of the words of length `c.length` and energy at least `∑ eᵢ` minus the losses of the
blocks of `c`. -/
theorem HasLoss.coalgHom_of_tprod_mem {f : ReducedTensorWords R M →ₗ[R] N} (hf : HasLoss F G C f)
    {n : ℕ} (hn : 0 < n) {x : Fin n → M} {e : Fin n → ℝ} (hx : ∀ i, x i ∈ F (e i)) :
    coalgHom R f (of R M ⟨n, hn⟩ (PiTensorProduct.tprod R x)) ∈ ⨆ c : Composition n,
      energyFiltration R G c.length (∑ i, e i - (c.blocks.map C).sum) := by
  let E : ℕ → ℝ := fun j ↦ if h : j < n then e ⟨j, h⟩ else 0
  have hE : ∑ j ∈ range n, E (0 + j) = ∑ i, e i := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ E (0 + j))]
    simp [E]
  have h := hf.coalgHom_subword_mem (x := x) (E := E) (fun i ↦ by simpa [E] using hx i) n 0
  rwa [hE, ← of_tprod_eq_subword R hn] at h

/-- **Composite losses.** If the Taylor components `f` have loss `C` and `g` has loss `C'`, then
the Taylor components `g ∘ coalgHom f` of the composite coalgebra morphism have loss
`TauCeti.compositeLoss C' C`, for a decreasing filtration of the final target. -/
theorem HasLoss.comp_coalgHom {f : ReducedTensorWords R M →ₗ[R] N}
    {g : ReducedTensorWords R N →ₗ[R] P} (hg : HasLoss G H C' g) (hf : HasLoss F G C f)
    (hH : Antitone H) : HasLoss F H (compositeLoss C' C) (g ∘ₗ coalgHom R f) := by
  intro n hn x e hx
  refine (iSup_le fun c ↦ ?_ : _ ≤ Submodule.comap g _) (hf.coalgHom_of_tprod_mem hn hx)
  intro w hw
  exact hH (by linarith [le_compositeLoss (C' := C') (C := C) c])
    (hg.map_mem_energyFiltration hH hw)

end ReducedTensorWords

end TauCeti
