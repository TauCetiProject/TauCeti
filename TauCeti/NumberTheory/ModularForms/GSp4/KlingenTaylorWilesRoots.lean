/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Symplectic labellings of Frobenius roots at a Klingen Taylor–Wiles prime

Let the residual representation `ρ : G_ℚ → GSp₄(k)` have multiplier `ν`, and let `x` be a
Taylor–Wiles prime at which `ρ(Frob_x)` has four distinct eigenvalues. Since `ρ(Frob_x)` scales
the symplectic form by `ν(Frob_x)`, its eigenvalues come in two pairs with product `ν(Frob_x)`.
Calegari and Geraghty label them `(α, β, γ, δ)` so that `α δ = β γ = ν(Frob_x)`, and they
additionally require `α β ≠ γ δ`, so that the two complementary isotropic planes spanned by the
`α, β` and the `γ, δ` eigenvectors have different Frobenius determinants.

We record a labelling as a vector `r : Fin 4 → R`, the symplectic pairing being `i ↔ Fin.rev i`
(so `r 0 * r 3 = r 1 * r 2 = ν`), and define

* `TauCeti.IsSymplecticRootLabeling r ν`: the four labels are distinct and
  `r i * r (Fin.rev i) = ν` for every `i`;
* `TauCeti.IsKlingenTaylorWilesRoots r ν`: in addition `r 0 * r 1 ≠ r 2 * r 3`.

## Main results

* `TauCeti.IsSymplecticRootLabeling.mul_eq_mul_iff`: over a commutative ring without zero
  divisors, the product separation fails exactly when `γ = -α` and `δ = -β`.
* `TauCeti.IsSymplecticRootLabeling.isKlingenTaylorWilesRoots_or_comp_swap`: the product
  separation holds either for `(α, β, γ, δ)` or for `(α, γ, β, δ)`, obtained by exchanging `β`
  and `γ`.
* `TauCeti.exists_isKlingenTaylorWilesRoots_iff`: for `ν ≠ 0`, a finite set of roots admits a
  labelling satisfying both conditions exactly when it has four elements and every root has a
  different partner in the set with product `ν`.
* `TauCeti.isKlingenTaylorWilesRoots_comp_iff_of_injective`: injective multiplicative maps, for
  instance residue field extensions, preserve and reflect the conditions.

Relabellings that commute with `Fin.rev` preserve symplectic labellings
(`TauCeti.IsSymplecticRootLabeling.comp_perm`), and those that also keep the two isotropic
planes apart preserve the product separation (`TauCeti.IsKlingenTaylorWilesRoots.comp_perm`).
Other relabellings need not preserve it:
the examples at the end of the file show that `(2, 4, 11, 9)` in `𝔽₁₃` is a symplectic labelling
with `ν = 5` failing the separation, while `(2, 11, 4, 9)` satisfies it.

## References

* F. Calegari and D. Geraghty,
  *Minimal modularity lifting for nonregular symplectic representations* (2020),
  §4, p. 815, and Proposition 4.10.
-/

public section

namespace TauCeti

variable {R : Type*}

/-- A symplectic labelling `r = (α, β, γ, δ)` of four Frobenius roots with multiplier `ν`:
the roots are distinct and the roots paired by `Fin.rev` multiply to `ν`, that is,
`α δ = β γ = ν`. -/
structure IsSymplecticRootLabeling [Mul R] (r : Fin 4 → R) (ν : R) : Prop where
  /-- The four labelled roots are distinct. -/
  injective : Function.Injective r
  /-- Roots paired by the symplectic form multiply to the multiplier. -/
  mul_rev (i : Fin 4) : r i * r i.rev = ν

/-- The Calegari–Geraghty root labelling at a Klingen Taylor–Wiles prime: a symplectic
labelling `(α, β, γ, δ)` with multiplier `ν` which also satisfies the product separation
`α β ≠ γ δ`. -/
structure IsKlingenTaylorWilesRoots [Mul R] (r : Fin 4 → R) (ν : R) : Prop
    extends IsSymplecticRootLabeling r ν where
  /-- The products `α β` and `γ δ` differ. -/
  mul_ne_mul : r 0 * r 1 ≠ r 2 * r 3

theorem isKlingenTaylorWilesRoots_iff [Mul R] {r : Fin 4 → R} {ν : R} :
    IsKlingenTaylorWilesRoots r ν ↔
      IsSymplecticRootLabeling r ν ∧ r 0 * r 1 ≠ r 2 * r 3 :=
  ⟨fun h ↦ ⟨h.toIsSymplecticRootLabeling, h.mul_ne_mul⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace IsSymplecticRootLabeling

variable {r : Fin 4 → R} {ν : R}

/-- The roots `α` and `δ` of a symplectic labelling `(α, β, γ, δ)` multiply to `ν`. -/
theorem mul_zero_three [Mul R] (h : IsSymplecticRootLabeling r ν) : r 0 * r 3 = ν := by
  simpa using h.mul_rev 0

/-- The roots `β` and `γ` of a symplectic labelling `(α, β, γ, δ)` multiply to `ν`. -/
theorem mul_one_two [Mul R] (h : IsSymplecticRootLabeling r ν) : r 1 * r 2 = ν := by
  simpa using h.mul_rev 1

/-- Four distinct roots `(α, β, γ, δ)` with `α δ = β γ = ν` form a symplectic labelling. -/
theorem of_mul [CommMagma R] (hinj : Function.Injective r) (h03 : r 0 * r 3 = ν)
    (h12 : r 1 * r 2 = ν) : IsSymplecticRootLabeling r ν where
  injective := hinj
  mul_rev i := by
    fin_cases i
    · simpa using h03
    · simpa using h12
    · simpa [mul_comm] using h12
    · simpa [mul_comm] using h03

end IsSymplecticRootLabeling

/-- For an explicit vector `(α, β, γ, δ)`, a symplectic labelling means four distinct roots
with `α δ = ν` and `β γ = ν`. -/
@[simp]
theorem isSymplecticRootLabeling_vecCons_iff [CommMagma R] {α β γ δ ν : R} :
    IsSymplecticRootLabeling ![α, β, γ, δ] ν ↔
      (α ≠ β ∧ α ≠ γ ∧ α ≠ δ ∧ β ≠ γ ∧ β ≠ δ ∧ γ ≠ δ) ∧ α * δ = ν ∧ β * γ = ν := by
  constructor
  · intro h
    have hinj := h.injective
    exact ⟨⟨hinj.ne (by decide : (0 : Fin 4) ≠ 1), hinj.ne (by decide : (0 : Fin 4) ≠ 2),
      hinj.ne (by decide : (0 : Fin 4) ≠ 3), hinj.ne (by decide : (1 : Fin 4) ≠ 2),
      hinj.ne (by decide : (1 : Fin 4) ≠ 3), hinj.ne (by decide : (2 : Fin 4) ≠ 3)⟩,
      by simpa using h.mul_zero_three, by simpa using h.mul_one_two⟩
  · rintro ⟨⟨hαβ, hαγ, hαδ, hβγ, hβδ, hγδ⟩, hαδν, hβγν⟩
    exact .of_mul (by simp [Function.Injective, Fin.forall_fin_succ, eq_comm, *])
      (by simpa using hαδν) (by simpa using hβγν)

/-- For an explicit vector `(α, β, γ, δ)`, the Klingen Taylor–Wiles conditions mean four
distinct roots with `α δ = ν`, `β γ = ν` and `α β ≠ γ δ`. -/
@[simp]
theorem isKlingenTaylorWilesRoots_vecCons_iff [CommMagma R] {α β γ δ ν : R} :
    IsKlingenTaylorWilesRoots ![α, β, γ, δ] ν ↔
      (α ≠ β ∧ α ≠ γ ∧ α ≠ δ ∧ β ≠ γ ∧ β ≠ δ ∧ γ ≠ δ) ∧ α * δ = ν ∧ β * γ = ν ∧
        α * β ≠ γ * δ := by
  rw [isKlingenTaylorWilesRoots_iff, isSymplecticRootLabeling_vecCons_iff]
  exact ⟨fun ⟨⟨h₁, h₂, h₃⟩, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨⟨h₁, h₂, h₃⟩, h₄⟩⟩

namespace IsSymplecticRootLabeling

variable {r : Fin 4 → R} {ν : R}

/-- Relabelling by a permutation of the four indices that respects the symplectic pairing
`i ↔ Fin.rev i` gives another symplectic labelling. -/
theorem comp_perm [Mul R] (h : IsSymplecticRootLabeling r ν) {σ : Equiv.Perm (Fin 4)}
    (hσ : ∀ i, σ i.rev = (σ i).rev) : IsSymplecticRootLabeling (r ∘ σ) ν where
  injective := h.injective.comp σ.injective
  mul_rev i := by simpa only [Function.comp_apply, hσ] using h.mul_rev (σ i)

/-- Exchanging `β` and `γ` gives another symplectic labelling `(α, γ, β, δ)`. -/
theorem comp_swap [Mul R] (h : IsSymplecticRootLabeling r ν) :
    IsSymplecticRootLabeling (r ∘ Equiv.swap 1 2) ν :=
  h.comp_perm (by decide)

/-- Over a ring without zero divisors, the multiplier of a symplectic labelling is nonzero:
otherwise two of the four distinct roots would vanish. -/
theorem multiplier_ne_zero [MulZeroClass R] [NoZeroDivisors R]
    (h : IsSymplecticRootLabeling r ν) : ν ≠ 0 := by
  intro hν
  have h03 := h.mul_zero_three
  have h12 := h.mul_one_two
  rw [hν, mul_eq_zero] at h03 h12
  rcases h03 with h0 | h3 <;> rcases h12 with h1 | h2
  · exact h.injective.ne (by decide : (0 : Fin 4) ≠ 1) (h0.trans h1.symm)
  · exact h.injective.ne (by decide : (0 : Fin 4) ≠ 2) (h0.trans h2.symm)
  · exact h.injective.ne (by decide : (3 : Fin 4) ≠ 1) (h3.trans h1.symm)
  · exact h.injective.ne (by decide : (3 : Fin 4) ≠ 2) (h3.trans h2.symm)

/-- Over a ring without zero divisors, every root of a symplectic labelling is nonzero. -/
theorem apply_ne_zero [MulZeroClass R] [NoZeroDivisors R]
    (h : IsSymplecticRootLabeling r ν) (i : Fin 4) : r i ≠ 0 :=
  left_ne_zero_of_mul ((h.mul_rev i).symm ▸ h.multiplier_ne_zero)

/-- Over a commutative ring without zero divisors, a symplectic labelling `(α, β, γ, δ)` has
`α β = γ δ` exactly when `γ = -α` and `δ = -β`. -/
theorem mul_eq_mul_iff [CommRing R] [NoZeroDivisors R] (h : IsSymplecticRootLabeling r ν) :
    r 0 * r 1 = r 2 * r 3 ↔ r 2 = -r 0 ∧ r 3 = -r 1 := by
  constructor
  · intro hmul
    have h03 : r 0 * r 3 = ν := h.mul_rev 0
    have h12 : r 1 * r 2 = ν := h.mul_rev 1
    have h02 : r 0 - r 2 ≠ 0 := sub_ne_zero.2 fun h' ↦ absurd (h.injective h') (by decide)
    have h13 : r 1 + r 3 = 0 := by
      have : (r 1 + r 3) * (r 0 - r 2) = 0 := by linear_combination hmul + h03 - h12
      exact (mul_eq_zero.1 this).resolve_right h02
    have h3 : r 3 = -r 1 := by linear_combination h13
    refine ⟨?_, h3⟩
    have : r 3 * (r 0 + r 2) = 0 := by linear_combination h03 + r 2 * h3 - h12
    linear_combination (mul_eq_zero.1 this).resolve_left (h.apply_ne_zero 3)
  · rintro ⟨h2, h3⟩
    rw [h2, h3, neg_mul_neg]

/-- Over a commutative ring without zero divisors, a symplectic labelling satisfies the
Klingen Taylor–Wiles product separation exactly when it does not have the form
`(α, β, -α, -β)`. -/
theorem isKlingenTaylorWilesRoots_iff [CommRing R] [NoZeroDivisors R]
    (h : IsSymplecticRootLabeling r ν) :
    IsKlingenTaylorWilesRoots r ν ↔ ¬(r 2 = -r 0 ∧ r 3 = -r 1) := by
  rw [TauCeti.isKlingenTaylorWilesRoots_iff, ← h.mul_eq_mul_iff, and_iff_right h]

/-- Over a commutative ring without zero divisors, a symplectic labelling `(α, β, γ, δ)`
satisfies the product separation, or else `(α, γ, β, δ)`, obtained by exchanging `β` and `γ`,
does. -/
theorem isKlingenTaylorWilesRoots_or_comp_swap [CommRing R] [NoZeroDivisors R]
    (h : IsSymplecticRootLabeling r ν) :
    IsKlingenTaylorWilesRoots r ν ∨ IsKlingenTaylorWilesRoots (r ∘ Equiv.swap 1 2) ν := by
  rw [h.isKlingenTaylorWilesRoots_iff, h.comp_swap.isKlingenTaylorWilesRoots_iff, ← not_and_or]
  rintro ⟨⟨h2, -⟩, h1, -⟩
  simp only [Function.comp_apply, Equiv.swap_apply_right] at h1
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at h1
  exact absurd (h.injective (h1.trans h2.symm)) (by decide)

variable [DecidableEq R]

/-- The four roots of a symplectic labelling form a set of four elements. -/
theorem card_image_univ [Mul R] (h : IsSymplecticRootLabeling r ν) :
    (Finset.univ.image r).card = 4 := by
  rw [Finset.card_image_of_injective _ h.injective, Finset.card_univ, Fintype.card_fin]

/-- Every root of a symplectic labelling has a different partner among the four roots, with
product the multiplier. -/
theorem exists_ne_mul_eq [Mul R] (h : IsSymplecticRootLabeling r ν) {s : R}
    (hs : s ∈ Finset.univ.image r) : ∃ t ∈ Finset.univ.image r, t ≠ s ∧ s * t = ν := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
  exact ⟨r i.rev, Finset.mem_image_of_mem _ (Finset.mem_univ _),
    fun h' ↦ absurd (h.injective h') (by fin_cases i <;> decide), h.mul_rev i⟩

end IsSymplecticRootLabeling

/-- A symplectic relabelling that sends the labels `0, 1` of `α, β` to the labels of one of the
two isotropic planes, `{0, 1}` or `{2, 3}`, preserves the Klingen Taylor–Wiles root conditions.
These relabellings form the Klein four-group generated by `Fin.rev` and `(0 1)(2 3)`. -/
theorem IsKlingenTaylorWilesRoots.comp_perm [CommMagma R] {r : Fin 4 → R} {ν : R}
    (h : IsKlingenTaylorWilesRoots r ν) {σ : Equiv.Perm (Fin 4)}
    (hσ : ∀ i, σ i.rev = (σ i).rev) (hblock : (σ 0 : ℕ) / 2 = (σ 1 : ℕ) / 2) :
    IsKlingenTaylorWilesRoots (r ∘ σ) ν where
  toIsSymplecticRootLabeling := h.toIsSymplecticRootLabeling.comp_perm hσ
  mul_ne_mul := by
    have h2 : σ 2 = (σ 1).rev := by simpa using hσ 1
    have h3 : σ 3 = (σ 0).rev := by simpa using hσ 0
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    simp only [Function.comp_apply, h2, h3]
    obtain ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ : (σ 0 = 0 ∧ σ 1 = 1) ∨
        (σ 0 = 1 ∧ σ 1 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2) := by
      generalize σ 0 = a, σ 1 = b at hne hblock
      revert a b
      decide
    all_goals rw [h0, h1]
    · exact h.mul_ne_mul
    · exact fun e ↦ h.mul_ne_mul ((mul_comm _ _).trans (e.trans (mul_comm _ _)))
    · exact h.mul_ne_mul.symm
    · exact fun e ↦ h.mul_ne_mul.symm ((mul_comm _ _).trans (e.trans (mul_comm _ _)))

/-- In a cancellative commutative monoid with zero, and for `ν ≠ 0`, a four-element set of
roots in which every root has a different partner with product `ν` admits a symplectic
labelling. The partner of a root is unique, so the roots split into two pairs. -/
theorem exists_isSymplecticRootLabeling [CommMonoidWithZero R] [IsCancelMulZero R]
    [DecidableEq R] {ν : R} (hν : ν ≠ 0) {S : Finset R} (hS : S.card = 4)
    (hpair : ∀ s ∈ S, ∃ t ∈ S, t ≠ s ∧ s * t = ν) :
    ∃ r : Fin 4 → R, Finset.univ.image r = S ∧ IsSymplecticRootLabeling r ν := by
  obtain ⟨a, ha⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a', ha', ha'a, haa'⟩ := hpair a ha
  obtain ⟨b, hb⟩ : ((S.erase a).erase a').Nonempty := by
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ha'a, ha'⟩), Finset.card_erase_of_mem ha]
    omega
  obtain ⟨hba', hba, hb⟩ : b ≠ a' ∧ b ≠ a ∧ b ∈ S := by
    simpa only [Finset.mem_erase] using hb
  obtain ⟨b', hb', hb'b, hbb'⟩ := hpair b hb
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (haa'.symm ▸ hν)
  have ha'0 : a' ≠ 0 := right_ne_zero_of_mul (haa'.symm ▸ hν)
  have hb'a : b' ≠ a := by
    rintro rfl
    exact hba' (mul_left_cancel₀ ha0 (by rw [mul_comm, hbb', haa']))
  have hb'a' : b' ≠ a' := by
    rintro rfl
    exact hba (mul_right_cancel₀ ha'0 (by rw [hbb', haa']))
  have hlab : IsSymplecticRootLabeling ![a, b, b', a'] ν :=
    isSymplecticRootLabeling_vecCons_iff.2
      ⟨⟨hba.symm, hb'a.symm, ha'a.symm, hb'b.symm, hba', hb'a'⟩, haa', hbb'⟩
  refine ⟨_, Finset.eq_of_subset_of_card_le ?_ (hS.trans hlab.card_image_univ.symm).le, hlab⟩
  intro s hs
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
  fin_cases i
  exacts [ha, hb, hb', ha']

/-- Over a commutative ring without zero divisors and for `ν ≠ 0`, a finite set of roots
admits a labelling `(α, β, γ, δ)` with `α δ = β γ = ν` and `α β ≠ γ δ` exactly when it has four
elements and every root has a different partner in the set with product `ν`. -/
theorem exists_isKlingenTaylorWilesRoots_iff [CommRing R] [NoZeroDivisors R] [DecidableEq R]
    {ν : R} (hν : ν ≠ 0) {S : Finset R} :
    (∃ r : Fin 4 → R, Finset.univ.image r = S ∧ IsKlingenTaylorWilesRoots r ν) ↔
      S.card = 4 ∧ ∀ s ∈ S, ∃ t ∈ S, t ≠ s ∧ s * t = ν := by
  constructor
  · rintro ⟨r, rfl, h⟩
    exact ⟨h.card_image_univ, fun _ hs ↦ h.exists_ne_mul_eq hs⟩
  · rintro ⟨hS, hpair⟩
    obtain ⟨r, rfl, h⟩ := exists_isSymplecticRootLabeling hν hS hpair
    rcases h.isKlingenTaylorWilesRoots_or_comp_swap with h' | h'
    · exact ⟨r, rfl, h'⟩
    · refine ⟨_, ?_, h'⟩
      rw [← Finset.image_image, Finset.image_univ_equiv]

section Map

variable {S F : Type*} [Mul R] [Mul S] [FunLike F R S] [MulHomClass F R S]
  {f : F} {r : Fin 4 → R} {ν : R}

/-- An injective multiplicative map preserves and reflects symplectic labellings. -/
theorem isSymplecticRootLabeling_comp_iff_of_injective (hf : Function.Injective f) :
    IsSymplecticRootLabeling (f ∘ r) (f ν) ↔ IsSymplecticRootLabeling r ν := by
  refine ⟨fun h ↦ ⟨?_, fun i ↦ hf ?_⟩, fun h ↦ ⟨hf.comp h.injective, fun i ↦ ?_⟩⟩
  · exact (hf.of_comp_iff r).1 h.injective
  · simpa only [Function.comp_apply, map_mul] using h.mul_rev i
  · simp only [Function.comp_apply, ← map_mul, h.mul_rev i]

/-- An injective multiplicative map preserves and reflects the Klingen Taylor–Wiles root
conditions; for instance, they are insensitive to extending the residue field. -/
theorem isKlingenTaylorWilesRoots_comp_iff_of_injective (hf : Function.Injective f) :
    IsKlingenTaylorWilesRoots (f ∘ r) (f ν) ↔ IsKlingenTaylorWilesRoots r ν := by
  simp only [isKlingenTaylorWilesRoots_iff, isSymplecticRootLabeling_comp_iff_of_injective hf,
    Function.comp_apply, ← map_mul, hf.ne_iff]

end Map

/-! ### Checks over `𝔽₁₃` -/

/-- The roots `(2, 4, 11, 9)` are distinct with paired products `2 · 9 = 4 · 11 = 5`, but
`2 · 4 = 11 · 9`, so this ordering fails the product separation. -/
example : IsSymplecticRootLabeling ![2, 4, 11, 9] (5 : ZMod 13) ∧
    ¬IsKlingenTaylorWilesRoots ![2, 4, 11, 9] (5 : ZMod 13) := by
  rw [isSymplecticRootLabeling_vecCons_iff, isKlingenTaylorWilesRoots_vecCons_iff]
  decide

/-- Exchanging `β` and `γ` in `(2, 4, 11, 9)` gives `(2, 11, 4, 9)`, which keeps the paired
products but has `2 · 11 = 9 ≠ 10 = 4 · 9`. -/
example : IsKlingenTaylorWilesRoots ![2, 11, 4, 9] (5 : ZMod 13) := by
  rw [isKlingenTaylorWilesRoots_vecCons_iff]
  decide

end TauCeti
