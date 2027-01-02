/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Powerset
public import TauCeti.Data.Nat.Pow
public import TauCeti.Data.ZMod.MulCastHom
public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.Inertial
import TauCeti.Data.Nat.Digits.ModPowSubOne
import TauCeti.Data.ZMod.OrderOf
import TauCeti.Logic.Equiv.Fin.Rotate
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The Buzzard–Diamond–Jarvis weights of a semisimple representation

Let `K/ℚ_p` be unramified of degree `f` with residue field `k`, let `𝔽` be a large enough finite
field of characteristic `p`, and fix embeddings `κ_j = κ_0 ∘ φ ^ j : k → 𝔽`. A Serre weight of
`GL₂(k)` is an irreducible representation
`σ_{t,s} = ⊗_{j < f} (det ^ {t_j} ⊗ Sym ^ {s_j} k²) ⊗_{k, κ_j} 𝔽` with `0 ≤ s_j ≤ p - 1`. Its
determinant part is the character `det ^ T` with `T = ∑_j t_j p ^ j`, read through `κ_0`, and only
matters modulo `p ^ f - 1`; the weights are the `(p ^ f - 1) p ^ f` pairs of a residue
`T mod p ^ f - 1` and a tuple `s`. `TauCeti.SerreWeightLabel p f` is this set of pairs.

Buzzard, Diamond and Jarvis attach to a continuous `ρ : G_K → GL₂(𝔽)` a set `W(ρ)` of Serre
weights. For semisimple `ρ` it only depends on `ρ|I_K`, which is a sum of powers of fundamental
characters. Write `ω_f : I_K → 𝔽ˣ` for the fundamental character of niveau `f`, of order
`p ^ f - 1`, in the convention of Buzzard–Diamond–Jarvis (`ω_1` is the mod `p` cyclotomic
character), and `ω_{2f}` for that of niveau `2f`, so that `ω_f = ω_{2f} ^ (p ^ f + 1)`. Put
`S_J(s) = ∑_{j ∈ J} (s_j + 1) p ^ j` for `J ⊆ {0, …, f - 1}` (`SerreWeightLabel.exponent`).

* If `ρ` is reducible with `ρ|I_K ≅ ω_f ^ a ⊕ ω_f ^ b`, then `σ_{t,s} ∈ W(ρ)` iff for some `J`,
  `a = T + S_J(s)` and `b = T + S_{Jᶜ}(s)` modulo `p ^ f - 1` (`TauCeti.reducibleBDJWeights`).
* If `ρ` is irreducible with `ρ|I_K ≅ ω_{2f} ^ c ⊕ ω_{2f} ^ (p ^ f c)`, then `σ_{t,s} ∈ W(ρ)` iff
  for some `J`, `c = (p ^ f + 1) T + S_J(s) + p ^ f S_{Jᶜ}(s)` modulo `p ^ (2 f) - 1`
  (`TauCeti.irreducibleBDJWeights`). Buzzard, Diamond and Jarvis phrase this with subsets `J'` of
  `ℤ / 2f` containing exactly one of `i` and `i + f` for each `i`: such a `J'` is
  `J ∪ (Jᶜ + f)` for `J = J' ∩ {0, …, f - 1}`
  (`TauCeti.mem_irreducibleBDJWeights_iff_antisymmetric`). They also ask the second character
  `ω_{2f} ^ (p ^ f c)` to be the one attached to the complement of `J'`, but this follows from the
  condition on `c` and is not stated separately: multiplication by `p ^ f` fixes `(p ^ f + 1) T`
  and swaps the two halves of `{0, …, 2f - 1}` modulo `p ^ (2 f) - 1`, so it carries the sum over
  `J'` to the sum over its complement.

These are finite sets of labels computed from the exponents alone; this file does not construct
the representations `σ_{t,s}`, nor the fundamental characters.

Besides the characterisations of membership, the main results are:

* `TauCeti.reducibleBDJWeights_comm`, `TauCeti.irreducibleBDJWeights_pow_mul`: the sets do not
  depend on the order of the two characters;
* `TauCeti.reducibleBDJWeights_add`, `TauCeti.irreducibleBDJWeights_add_mulCastHom`: twisting
  `ρ` by a character which is `ω_f ^ x` on inertia twists every weight by `det ^ x`;
* for generic `ρ` in the sense of Emerton–Gee–Savitt, `ρ|I_K ≅ ω_f ^ b ⊗ (ω_f ^ e ⊕ 1)` with
  `e = ∑_j (r_j + 1) p ^ j`, `0 ≤ r_j ≤ p - 3`, not all `r_j = 0` and not all `r_j = p - 3`: the
  explicit list of weights (`TauCeti.mem_reducibleBDJWeights_iff_of_egsReducibleBounds`), one for
  each set `J` of embeddings (`TauCeti.existsUnique_mem_reducibleBDJWeights_bdjGenericSym`,
  `TauCeti.existsUnique_bdjGenericSym_of_mem_reducibleBDJWeights`), which has exactly `2 ^ f`
  elements (`TauCeti.card_reducibleBDJWeights_of_egsReducibleBounds`), all of
  them regular
  (`TauCeti.SerreWeightLabel.IsRegular.of_egsReducibleBounds_of_mem_reducibleBDJWeights`) and
  none of the form `σ_{t,0}`
  (`TauCeti.SerreWeightLabel.exists_sym_ne_zero_of_egsReducibleBounds_of_mem_reducibleBDJWeights`).

## Implementation notes

For a fixed `J`, reading the digits `s_j` for `j ∈ J` and `p - 1 - s_j` for `j ∉ J` as a base-`p`
word of value `Y`, the difference `S_J(s) - S_{Jᶜ}(s)` is `Y` plus a constant depending only on
`J`. A base-`p` word is determined by its value modulo `p ^ f - 1`, except for the two words of
values `0` and `p ^ f - 1` (`finFunctionFinEquiv_eq_or_of_modEq`), which is why each `J`
contributes exactly one weight for generic `ρ`, and why a second one can appear on the boundary
of the generic range.

## References

* K. Buzzard, F. Diamond and F. Jarvis, *On Serre's conjecture for mod ℓ Galois representations
  over totally real fields*, Duke Math. J. 155 (2010), §3.1 (irreducible case) and §3.2
  (reducible case).
* M. Emerton, T. Gee and D. Savitt, *Lattices in the cohomology of Shimura curves*, Invent. Math.
  200 (2015), Definition 2.1.1 and Lemma 2.1.6, where `W(ρ) = D(ρ^∨)` in their normalisation.
* C. Breuil, F. Herzig, Y. Hu, S. Morra and B. Schraen, *Gelfand–Kirillov dimension and mod p
  cohomology for GL₂*, §2.2.
-/

public section

namespace TauCeti

open Finset

/-- The label `(T, s)` of the Serre weight `det ^ T ⊗ ⊗_{j < f} (Sym ^ {s_j} k²) ⊗_{k, κ_j} 𝔽` of
`GL₂(k)`, for `k` of degree `f` over `𝔽_p`: the exponent `T` of the determinant, read through the
first embedding `κ_0`, is taken modulo `p ^ f - 1`, and the symmetric-power exponents satisfy
`0 ≤ s_j ≤ p - 1`. -/
@[ext]
structure SerreWeightLabel (p f : ℕ) where
  /-- The exponent of the determinant, modulo `p ^ f - 1`. -/
  det : ZMod (p ^ f - 1)
  /-- The exponent of the symmetric power at the embedding `κ_j`. -/
  sym : Fin f → Fin p

namespace SerreWeightLabel

variable {p f : ℕ}

instance : DecidableEq (SerreWeightLabel p f) := fun σ τ ↦
  decidable_of_iff (σ.det = τ.det ∧ σ.sym = τ.sym) SerreWeightLabel.ext_iff.symm

/-- A label is a pair of a determinant exponent and a tuple of symmetric-power exponents. -/
@[expose] def equivProd : SerreWeightLabel p f ≃ ZMod (p ^ f - 1) × (Fin f → Fin p) where
  toFun σ := (σ.det, σ.sym)
  invFun x := ⟨x.1, x.2⟩

@[simp]
theorem equivProd_apply (σ : SerreWeightLabel p f) : equivProd σ = (σ.det, σ.sym) := (rfl)

@[simp]
theorem equivProd_symm_apply (x : ZMod (p ^ f - 1) × (Fin f → Fin p)) :
    equivProd.symm x = ⟨x.1, x.2⟩ := (rfl)

instance [NeZero (p ^ f - 1)] : Fintype (SerreWeightLabel p f) :=
  Fintype.ofEquiv _ equivProd.symm

/-- There are `(p ^ f - 1) p ^ f` labels, as many as Serre weights of `GL₂(𝔽_{p ^ f})`. -/
@[simp]
theorem card [NeZero (p ^ f - 1)] :
    Fintype.card (SerreWeightLabel p f) = (p ^ f - 1) * p ^ f := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, ZMod.card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- The exponent `S_J(s) = ∑_{j ∈ J} (s_j + 1) p ^ j` of the fundamental character of niveau `f`
contributed by the embeddings in `J`. -/
@[expose] def exponent (σ : SerreWeightLabel p f) (J : Finset (Fin f)) : ℕ :=
  ∑ j ∈ J, ((σ.sym j : ℕ) + 1) * p ^ (j : ℕ)

theorem exponent_def (σ : SerreWeightLabel p f) (J : Finset (Fin f)) :
    σ.exponent J = ∑ j ∈ J, ((σ.sym j : ℕ) + 1) * p ^ (j : ℕ) := (rfl)

/-- The exponent only depends on the symmetric-power exponents. -/
theorem exponent_congr {σ τ : SerreWeightLabel p f} (h : σ.sym = τ.sym) (J : Finset (Fin f)) :
    σ.exponent J = τ.exponent J := by
  simp only [exponent_def, h]

/-- The twist `σ ↦ σ ⊗ det ^ x` of Serre weights, on labels. -/
def twist (x : ZMod (p ^ f - 1)) : SerreWeightLabel p f ≃ SerreWeightLabel p f where
  toFun σ := ⟨σ.det + x, σ.sym⟩
  invFun σ := ⟨σ.det - x, σ.sym⟩
  left_inv σ := by ext <;> simp
  right_inv σ := by ext <;> simp

@[simp]
theorem twist_apply_det (x : ZMod (p ^ f - 1)) (σ : SerreWeightLabel p f) :
    (twist x σ).det = σ.det + x := (rfl)

@[simp]
theorem twist_apply_sym (x : ZMod (p ^ f - 1)) (σ : SerreWeightLabel p f) :
    (twist x σ).sym = σ.sym := (rfl)

@[simp]
theorem twist_symm_apply_det (x : ZMod (p ^ f - 1)) (σ : SerreWeightLabel p f) :
    ((twist x).symm σ).det = σ.det - x := (rfl)

@[simp]
theorem twist_symm_apply_sym (x : ZMod (p ^ f - 1)) (σ : SerreWeightLabel p f) :
    ((twist x).symm σ).sym = σ.sym := (rfl)

@[simp]
theorem twist_zero : twist (0 : ZMod (p ^ f - 1)) = Equiv.refl (SerreWeightLabel p f) :=
  Equiv.ext fun σ ↦ SerreWeightLabel.ext (add_zero σ.det) rfl

/-- Twisting by `det ^ x` and then by `det ^ y` is twisting by `det ^ (x + y)`. -/
theorem twist_add (x y : ZMod (p ^ f - 1)) : twist (x + y) = (twist x).trans (twist y) :=
  Equiv.ext fun σ ↦ SerreWeightLabel.ext (add_assoc σ.det x y).symm rfl

@[simp]
theorem exponent_twist (x : ZMod (p ^ f - 1)) (σ : SerreWeightLabel p f) (J : Finset (Fin f)) :
    (twist x σ).exponent J = σ.exponent J :=
  exponent_congr (twist_apply_sym x σ) J

@[simp]
theorem exponent_twist_symm (x : ZMod (p ^ f - 1)) (σ : SerreWeightLabel p f)
    (J : Finset (Fin f)) : ((twist x).symm σ).exponent J = σ.exponent J :=
  exponent_congr (twist_symm_apply_sym x σ) J

/-- A Serre weight is regular when no symmetric-power exponent equals `p - 1`. -/
def IsRegular (σ : SerreWeightLabel p f) : Prop :=
  ∀ j, (σ.sym j : ℕ) < p - 1

theorem isRegular_iff {σ : SerreWeightLabel p f} : σ.IsRegular ↔ ∀ j, (σ.sym j : ℕ) < p - 1 :=
  Iff.rfl

instance : DecidablePred (IsRegular (p := p) (f := f)) :=
  fun _ ↦ decidable_of_iff _ isRegular_iff.symm

@[simp]
theorem isRegular_twist (x : ZMod (p ^ f - 1)) {σ : SerreWeightLabel p f} :
    (twist x σ).IsRegular ↔ σ.IsRegular := by
  simp only [isRegular_iff, twist_apply_sym]

end SerreWeightLabel

open SerreWeightLabel

/-- With `δ = 0` if `j - 1 ∈ J` and `δ = 1` otherwise, the number `r_j + δ` for `j ∈ J` and
`p - 2 - r_j - δ` for `j ∉ J`. When `r` satisfies `Nat.EGSReducibleBounds p r`, this is the
symmetric-power exponent at `j` of the unique weight attached to `J` for
`ρ|I_K ≅ ω_f ^ b ⊗ (ω_f ^ e ⊕ 1)` with `e = ∑_j (r_j + 1) p ^ j`
(`TauCeti.mem_reducibleBDJWeights_iff_of_egsReducibleBounds`,
`TauCeti.existsUnique_mem_reducibleBDJWeights_bdjGenericSym`). Outside these bounds it has no such
meaning: the subtraction may truncate, and `J` may have two weights attached to it. -/
def bdjGenericSym (p : ℕ) {f : ℕ} [NeZero f] (r : Fin f → ℕ) (J : Finset (Fin f)) (j : Fin f) :
    ℕ :=
  if j ∈ J then r j + (if j - 1 ∈ J then 0 else 1)
  else p - 2 - r j - (if j - 1 ∈ J then 0 else 1)

theorem bdjGenericSym_def (p : ℕ) {f : ℕ} [NeZero f] (r : Fin f → ℕ) (J : Finset (Fin f))
    (j : Fin f) :
    bdjGenericSym p r J j =
      if j ∈ J then r j + (if j - 1 ∈ J then 0 else 1)
      else p - 2 - r j - (if j - 1 ∈ J then 0 else 1) :=
  (rfl)

variable {p f : ℕ} [NeZero (p ^ f - 1)]

/-- The Buzzard–Diamond–Jarvis weights of a reducible semisimple `ρ` with
`ρ|I_K ≅ ω_f ^ a ⊕ ω_f ^ b`: the labels `(T, s)` with `a = T + S_J(s)` and `b = T + S_{Jᶜ}(s)` for
some set `J` of embeddings. -/
@[expose] def reducibleBDJWeights (p f : ℕ) [NeZero (p ^ f - 1)] (a b : ZMod (p ^ f - 1)) :
    Finset (SerreWeightLabel p f) :=
  {σ | ∃ J : Finset (Fin f), a = σ.det + σ.exponent J ∧ b = σ.det + σ.exponent Jᶜ}

@[simp]
theorem mem_reducibleBDJWeights_iff {a b : ZMod (p ^ f - 1)} {σ : SerreWeightLabel p f} :
    σ ∈ reducibleBDJWeights p f a b ↔
      ∃ J : Finset (Fin f), a = σ.det + σ.exponent J ∧ b = σ.det + σ.exponent Jᶜ := by
  simp [reducibleBDJWeights]

/-- The reducible recipe does not depend on the order of the two characters. -/
theorem reducibleBDJWeights_comm (a b : ZMod (p ^ f - 1)) :
    reducibleBDJWeights p f a b = reducibleBDJWeights p f b a := by
  ext σ
  simp only [mem_reducibleBDJWeights_iff]
  constructor <;> rintro ⟨J, ha, hb⟩ <;> exact ⟨Jᶜ, hb, by rwa [compl_compl]⟩

/-- Twisting `ρ` by a character which is `ω_f ^ x` on inertia twists its weights by `det ^ x`. -/
theorem reducibleBDJWeights_add (a b x : ZMod (p ^ f - 1)) :
    reducibleBDJWeights p f (a + x) (b + x) =
      (reducibleBDJWeights p f a b).map (twist x).toEmbedding := by
  ext σ
  rw [mem_map_equiv, mem_reducibleBDJWeights_iff, mem_reducibleBDJWeights_iff]
  refine exists_congr fun J ↦ ?_
  rw [exponent_twist_symm, exponent_twist_symm, twist_symm_apply_det]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor
  · linear_combination ha
  · linear_combination hb
  · linear_combination ha
  · linear_combination hb

/-- The Buzzard–Diamond–Jarvis weights of an irreducible `ρ` with
`ρ|I_K ≅ ω_{2f} ^ c ⊕ ω_{2f} ^ (p ^ f c)`: the labels `(T, s)` with
`c = (p ^ f + 1) T + S_J(s) + p ^ f S_{Jᶜ}(s)` for some set `J` of embeddings. Here `(p ^ f + 1) T`
is `ZMod.mulCastHom`, the multiplication `ZMod (p ^ f - 1) →+ ZMod (p ^ (2 f) - 1)` which on
exponents expresses `ω_f = ω_{2f} ^ (p ^ f + 1)`. -/
def irreducibleBDJWeights (p f : ℕ) [NeZero (p ^ f - 1)] (c : ZMod (p ^ (2 * f) - 1)) :
    Finset (SerreWeightLabel p f) :=
  {σ | ∃ J : Finset (Fin f),
    c = ZMod.mulCastHom (p ^ f + 1) (Nat.pow_sub_one_mul_pow_add_one p f) σ.det + σ.exponent J +
      (p : ZMod (p ^ (2 * f) - 1)) ^ f * σ.exponent Jᶜ}

@[simp]
theorem mem_irreducibleBDJWeights_iff {c : ZMod (p ^ (2 * f) - 1)} {σ : SerreWeightLabel p f} :
    σ ∈ irreducibleBDJWeights p f c ↔ ∃ J : Finset (Fin f),
      c = ZMod.mulCastHom (p ^ f + 1) (Nat.pow_sub_one_mul_pow_add_one p f) σ.det + σ.exponent J +
        (p : ZMod (p ^ (2 * f) - 1)) ^ f * σ.exponent Jᶜ := by
  simp [irreducibleBDJWeights]

omit [NeZero (p ^ f - 1)] in
/-- The sum over an antisymmetric subset `J'` of `{0, …, 2f - 1}` is `S_J(s) + p ^ f S_{Jᶜ}(s)`, for
`J` the part of `J'` in `{0, …, f - 1}`. -/
private theorem sum_antisymmetric_eq_exponent_add (σ : SerreWeightLabel p f)
    {J : Finset (Fin f)} {J' : Finset (Fin (2 * f))}
    (h₀ : ∀ i, finProdFinEquiv (0, i) ∈ J' ↔ i ∈ J)
    (h₁ : ∀ i, finProdFinEquiv (1, i) ∈ J' ↔ i ∉ J) :
    ∑ j ∈ J', ((σ.sym j.modNat : ℕ) + 1) * p ^ (j : ℕ) =
      σ.exponent J + p ^ f * σ.exponent Jᶜ := by
  rw [← Finset.sum_ite_mem_eq J', ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_two, exponent_def, exponent_def, ← Finset.sum_ite_mem_eq J,
    ← Finset.sum_ite_mem_eq Jᶜ, Finset.mul_sum]
  simp only [h₀, h₁, Fin.modNat_finProdFinEquiv, finProdFinEquiv_apply_val, Finset.mem_compl,
    Fin.val_zero, Fin.val_one, mul_zero, mul_one, add_zero, mul_ite, pow_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring

/-- **The irreducible recipe in terms of antisymmetric subsets**, as Buzzard, Diamond and Jarvis
state it: `(T, s)` is a weight of `ρ|I_K ≅ ω_{2f} ^ c ⊕ ω_{2f} ^ (p ^ f c)` if and only if
`c = (p ^ f + 1) T + ∑_{j ∈ J'} (s_j + 1) p ^ j` for some `J' ⊆ {0, …, 2f - 1}` containing exactly
one of `i` and `i + f` for each `i < f`. Here `s` is extended `f`-periodically, by `Fin.modNat`.
Only the condition on `c` is stated: the corresponding condition on `p ^ f c`, with the complement
of `J'`, follows from it. -/
theorem mem_irreducibleBDJWeights_iff_antisymmetric {c : ZMod (p ^ (2 * f) - 1)}
    {σ : SerreWeightLabel p f} :
    σ ∈ irreducibleBDJWeights p f c ↔ ∃ J' : Finset (Fin (2 * f)),
      (∀ i j : Fin (2 * f), (j : ℕ) = i + f → (i ∈ J' ↔ j ∉ J')) ∧
        c = ZMod.mulCastHom (p ^ f + 1) (Nat.pow_sub_one_mul_pow_add_one p f) σ.det +
          (∑ j ∈ J', ((σ.sym j.modNat : ℕ) + 1) * p ^ (j : ℕ) : ℕ) := by
  rw [mem_irreducibleBDJWeights_iff]
  constructor
  · rintro ⟨J, hc⟩
    -- `J' = J ∪ (Jᶜ + f)`
    let J' : Finset (Fin (2 * f)) :=
      univ.filter fun j ↦ (finProdFinEquiv.symm j).1 = 0 ↔ (finProdFinEquiv.symm j).2 ∈ J
    have h₀ (i : Fin f) : finProdFinEquiv (0, i) ∈ J' ↔ i ∈ J := by
      simp [J', -finProdFinEquiv_symm_apply]
    have h₁ (i : Fin f) : finProdFinEquiv (1, i) ∈ J' ↔ i ∉ J := by
      simp [J', -finProdFinEquiv_symm_apply]
    refine ⟨J', fun i j hij ↦ ?_, ?_⟩
    · have hi : (i : ℕ) < f := by omega
      have hi' : i = finProdFinEquiv (0, ⟨i, hi⟩) := Fin.ext (by simp)
      have hj' : j = finProdFinEquiv (1, ⟨i, hi⟩) := Fin.ext (by simp [hij])
      rw [hi', hj', h₀, h₁, not_not]
    · rw [hc, sum_antisymmetric_eq_exponent_add σ h₀ h₁]
      push_cast
      ring
  · rintro ⟨J', hJ', hc⟩
    let J : Finset (Fin f) := univ.filter fun i ↦ finProdFinEquiv (0, i) ∈ J'
    have h₀ (i : Fin f) : finProdFinEquiv (0, i) ∈ J' ↔ i ∈ J := by simp [J]
    have h₁ (i : Fin f) : finProdFinEquiv (1, i) ∈ J' ↔ i ∉ J := by
      rw [← h₀, hJ' (finProdFinEquiv (0, i)) (finProdFinEquiv (1, i)) (by simp), not_not]
    refine ⟨J, ?_⟩
    rw [hc, sum_antisymmetric_eq_exponent_add σ h₀ h₁]
    push_cast
    ring

/-- The irreducible recipe does not depend on the choice of the character `ω_{2f} ^ c` among the
two conjugate characters `ω_{2f} ^ c` and `ω_{2f} ^ (p ^ f c)`. -/
theorem irreducibleBDJWeights_pow_mul (c : ZMod (p ^ (2 * f) - 1)) :
    irreducibleBDJWeights p f ((p : ZMod (p ^ (2 * f) - 1)) ^ f * c) =
      irreducibleBDJWeights p f c := by
  set u : ZMod (p ^ (2 * f) - 1) := (p : ZMod (p ^ (2 * f) - 1)) ^ f
  have hu : u * u = 1 := by
    rw [← pow_add, ← two_mul]
    exact ZMod.natCast_pow_eq_one (Nat.pos_of_neZero_pow_sub_one f) _
  have hM (t : ZMod (p ^ f - 1)) : u * ZMod.mulCastHom (p ^ f + 1)
      (Nat.pow_sub_one_mul_pow_add_one p f) t =
        ZMod.mulCastHom (p ^ f + 1) (Nat.pow_sub_one_mul_pow_add_one p f) t := by
    rw [ZMod.mulCastHom_apply]
    push_cast
    linear_combination (t.cast : ZMod (p ^ (2 * f) - 1)) * hu
  ext σ
  rw [mem_irreducibleBDJWeights_iff, mem_irreducibleBDJWeights_iff]
  constructor <;> rintro ⟨J, hJ⟩ <;> refine ⟨Jᶜ, ?_⟩ <;> rw [compl_compl]
  · linear_combination u * hJ + ((σ.exponent Jᶜ : ZMod (p ^ (2 * f) - 1)) - c) * hu + hM σ.det
  · linear_combination u * hJ + (σ.exponent Jᶜ : ZMod (p ^ (2 * f) - 1)) * hu + hM σ.det

/-- Twisting `ρ` by a character which is `ω_f ^ x` on inertia twists its weights by `det ^ x`. -/
theorem irreducibleBDJWeights_add_mulCastHom (c : ZMod (p ^ (2 * f) - 1))
    (x : ZMod (p ^ f - 1)) :
    irreducibleBDJWeights p f
        (c + ZMod.mulCastHom (p ^ f + 1) (Nat.pow_sub_one_mul_pow_add_one p f) x) =
      (irreducibleBDJWeights p f c).map (twist x).toEmbedding := by
  ext σ
  rw [mem_map_equiv, mem_irreducibleBDJWeights_iff, mem_irreducibleBDJWeights_iff]
  refine exists_congr fun J ↦ ?_
  rw [exponent_twist_symm, exponent_twist_symm, twist_symm_apply_det, map_sub]
  constructor <;> intro h <;> linear_combination h

/-! ### The weights of a generic reducible representation -/

section Generic

/-- The word with digit `s_j` for `j ∈ J` and `p - 1 - s_j` for `j ∉ J`. -/
private def signedWord (J : Finset (Fin f)) (s : Fin f → Fin p) : Fin f → Fin p :=
  fun j ↦ if j ∈ J then s j else (s j).rev

omit [NeZero (p ^ f - 1)] in
private theorem signedWord_injective (J : Finset (Fin f)) :
    Function.Injective (signedWord (p := p) J) := by
  intro s s' h
  funext j
  have := congrFun h j
  simp only [signedWord] at this
  split_ifs at this
  · exact this
  · exact Fin.rev_injective this

omit [NeZero (p ^ f - 1)] in
private theorem val_signedWord (J : Finset (Fin f)) (s : Fin f → Fin p) (j : Fin f) :
    (signedWord J s j : ℕ) = if j ∈ J then (s j : ℕ) else p - 1 - s j := by
  unfold signedWord
  split_ifs
  · rfl
  · rw [Fin.val_rev]
    omega

omit [NeZero (p ^ f - 1)] in
/-- `S_J(s) - S_{Jᶜ}(s)` as a single sum over `Fin f`. -/
private theorem exponent_sub_exponent_compl_eq_sum (σ : SerreWeightLabel p f)
    (J : Finset (Fin f)) :
    (σ.exponent J : ℤ) - σ.exponent Jᶜ =
      ∑ j, ((if j ∈ J then (((σ.sym j : ℕ) : ℤ) + 1) * (p : ℤ) ^ (j : ℕ) else 0) -
        if j ∈ J then 0 else (((σ.sym j : ℕ) : ℤ) + 1) * (p : ℤ) ^ (j : ℕ)) := by
  rw [exponent_def, exponent_def]
  push_cast
  rw [← Finset.sum_ite_mem_eq J, ← Finset.sum_ite_mem_eq Jᶜ, ← Finset.sum_sub_distrib]
  simp only [Finset.mem_compl, ite_not]

omit [NeZero (p ^ f - 1)] in
/-- `S_J(s) - S_{Jᶜ}(s)` is the value of the signed word plus a constant depending only on `J`. -/
private theorem exponent_sub_exponent_compl (σ : SerreWeightLabel p f) (J : Finset (Fin f)) :
    (σ.exponent J : ℤ) - σ.exponent Jᶜ =
      (finFunctionFinEquiv (signedWord J σ.sym) : ℕ) +
        ∑ j : Fin f, if j ∈ J then (p : ℤ) ^ (j : ℕ) else -(p : ℤ) ^ ((j : ℕ) + 1) := by
  rw [exponent_sub_exponent_compl_eq_sum, finFunctionFinEquiv_apply]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hv := val_signedWord J σ.sym j
  have := (σ.sym j).isLt
  by_cases hj : j ∈ J
  · simp only [hj, ite_true] at hv ⊢
    rw [hv]
    ring
  · simp only [hj, ite_false] at hv ⊢
    rw [hv, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

variable [NeZero f] {r : Fin f → ℕ}

omit [NeZero (p ^ f - 1)] in
/-- For `r_j ≤ p - 3`, the symmetric-power exponents `bdjGenericSym p r J j` are at most `p - 2`;
in particular they are valid exponents, less than `p`. -/
theorem bdjGenericSym_add_two_le (hr : ∀ j, r j + 3 ≤ p) (J : Finset (Fin f)) (j : Fin f) :
    bdjGenericSym p r J j + 2 ≤ p := by
  have := hr j
  rw [bdjGenericSym_def]
  split_ifs <;> omega

/-- The symmetric-power exponents of the weight attached to `J`. -/
private def genericSym (hr : ∀ j, r j + 3 ≤ p) (J : Finset (Fin f)) : Fin f → Fin p :=
  fun j ↦ ⟨bdjGenericSym p r J j, by have := bdjGenericSym_add_two_le hr J j; omega⟩

omit [NeZero (p ^ f - 1)] in
private theorem val_genericSym (hr : ∀ j, r j + 3 ≤ p) (J : Finset (Fin f)) (j : Fin f) :
    (genericSym hr J j : ℕ) = bdjGenericSym p r J j :=
  (rfl)

/-- The weight attached to `J`, with determinant exponent `a - S_J(s)`. -/
private def genericLabel (hr : ∀ j, r j + 3 ≤ p) (a : ZMod (p ^ f - 1)) (J : Finset (Fin f)) :
    SerreWeightLabel p f :=
  ⟨a - (⟨0, genericSym hr J⟩ : SerreWeightLabel p f).exponent J, genericSym hr J⟩

omit [NeZero (p ^ f - 1)] in
private theorem genericLabel_sym (hr : ∀ j, r j + 3 ≤ p) (a : ZMod (p ^ f - 1))
    (J : Finset (Fin f)) : (genericLabel hr a J).sym = genericSym hr J :=
  (rfl)

omit [NeZero (p ^ f - 1)] in
private theorem genericLabel_det (hr : ∀ j, r j + 3 ≤ p) (a : ZMod (p ^ f - 1))
    (J : Finset (Fin f)) : (genericLabel hr a J).det = a - (genericLabel hr a J).exponent J := by
  rw [exponent_congr (τ := ⟨0, genericSym hr J⟩) (genericLabel_sym hr a J), genericLabel]

omit [NeZero (p ^ f - 1)] in
/-- A label is the weight attached to `J` if and only if it has its symmetric-power exponents and
its determinant exponent. -/
private theorem eq_genericLabel_iff (hr : ∀ j, r j + 3 ≤ p) {a : ZMod (p ^ f - 1)}
    {J : Finset (Fin f)} {σ : SerreWeightLabel p f} :
    σ = genericLabel hr a J ↔
      (∀ j, (σ.sym j : ℕ) = bdjGenericSym p r J j) ∧ σ.det = a - σ.exponent J := by
  refine ⟨?_, fun ⟨hs, hd⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨fun j ↦ by rw [genericLabel_sym, val_genericSym], genericLabel_det hr a J⟩
  · have hsym : σ.sym = (genericLabel hr a J).sym := by
      ext j
      rw [hs, genericLabel_sym, val_genericSym]
    ext1
    · rw [hd, genericLabel_det, exponent_congr hsym]
    · exact hsym

omit [NeZero (p ^ f - 1)] in
/-- The weight attached to `J` solves `S_J(s) - S_{Jᶜ}(s) = e`. -/
private theorem genericLabel_exponent_sub (hr : ∀ j, r j + 3 ≤ p) (a : ZMod (p ^ f - 1))
    (J : Finset (Fin f)) :
    ((genericLabel hr a J).exponent J : ZMod (p ^ f - 1)) - (genericLabel hr a J).exponent Jᶜ =
      Nat.inertialExponent p r := by
  set σ := genericLabel hr a J
  -- the carry from `j` to `j + 1` is `δ j = [j ∉ J]`
  set δ : Fin f → ℤ := fun j ↦ if j ∈ J then 0 else 1
  have hint : (σ.exponent J : ℤ) - σ.exponent Jᶜ =
      ∑ j : Fin f, (((r j : ℤ) + 1) * (p : ℤ) ^ (j : ℕ) + δ (j - 1) * (p : ℤ) ^ (j : ℕ) -
        δ j * (p : ℤ) ^ ((j : ℕ) + 1)) := by
    rw [exponent_sub_exponent_compl_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hσ : (σ.sym j : ℕ) = bdjGenericSym p r J j := by
      rw [genericLabel_sym, val_genericSym]
    have := hr j
    simp only [δ, pow_succ]
    by_cases hj : j ∈ J <;> by_cases hj' : j - 1 ∈ J <;>
      simp only [bdjGenericSym_def, hj, hj', ite_true, ite_false] at hσ ⊢
    · have hc : ((σ.sym j : ℕ) : ℤ) = r j := by omega
      linear_combination (p : ℤ) ^ (j : ℕ) * hc
    · have hc : ((σ.sym j : ℕ) : ℤ) = r j + 1 := by omega
      linear_combination (p : ℤ) ^ (j : ℕ) * hc
    · have hc : ((σ.sym j : ℕ) : ℤ) = p - 2 - r j := by omega
      linear_combination -(p : ℤ) ^ (j : ℕ) * hc
    · have hc : ((σ.sym j : ℕ) : ℤ) = p - 3 - r j := by omega
      linear_combination -(p : ℤ) ^ (j : ℕ) * hc
  -- modulo `p ^ f - 1` the carries cancel cyclically
  have hp : 0 < p := by have := hr 0; omega
  have hshift : ∑ j : Fin f, (δ (j - 1) : ZMod (p ^ f - 1)) * (p : ZMod (p ^ f - 1)) ^ (j : ℕ) =
      ∑ j : Fin f, (δ j : ZMod (p ^ f - 1)) * (p : ZMod (p ^ f - 1)) ^ ((j : ℕ) + 1) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin f))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right, Fin.val_add, Fin.val_one', Nat.add_mod_mod,
      ← pow_eq_pow_mod _ (ZMod.natCast_pow_eq_one hp f)]
  have := congrArg (Int.cast : ℤ → ZMod (p ^ f - 1)) hint
  push_cast at this
  rw [this, Nat.inertialExponent_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, hshift]
  push_cast
  ring

/-- The weight attached to `J` is a weight of `ρ|I_K ≅ ω_f ^ a ⊕ ω_f ^ b` when `a - b = e`. -/
private theorem genericLabel_mem_reducibleBDJWeights (hr : ∀ j, r j + 3 ≤ p)
    {a b : ZMod (p ^ f - 1)} (hab : a - b = Nat.inertialExponent p r) (J : Finset (Fin f)) :
    genericLabel hr a J ∈ reducibleBDJWeights p f a b := by
  rw [mem_reducibleBDJWeights_iff]
  refine ⟨J, by rw [genericLabel_det]; ring, ?_⟩
  rw [genericLabel_det]
  linear_combination -hab + genericLabel_exponent_sub hr a J

omit [NeZero (p ^ f - 1)] in
/-- A signed word of the weight attached to `J` is never the zero word. -/
private theorem not_forall_signedWord_genericSym_eq_zero (hr : ∀ j, r j + 3 ≤ p)
    (hr₀ : ∃ i, r i ≠ 0) (J : Finset (Fin f)) :
    ¬ ∀ k, (signedWord J (genericSym hr J) k : ℕ) = 0 := by
  intro h
  have hJ (k : Fin f) : k ∈ J := by
    by_contra hk
    have h₁ := h k
    have h₂ := bdjGenericSym_add_two_le hr J k
    simp only [val_signedWord, hk, ite_false, val_genericSym] at h₁
    omega
  obtain ⟨i, hi⟩ := hr₀
  have := h i
  simp only [val_signedWord, hJ i, ite_true] at this
  simp only [val_genericSym, bdjGenericSym_def, hJ, ite_true] at this
  omega

omit [NeZero (p ^ f - 1)] in
/-- A signed word of the weight attached to `J` never has all its digits equal to `p - 1`. -/
private theorem not_forall_signedWord_genericSym_eq_sub_one (hr : ∀ j, r j + 3 ≤ p)
    (hr₁ : ∃ i, r i ≠ p - 3) (J : Finset (Fin f)) :
    ¬ ∀ k, (signedWord J (genericSym hr J) k : ℕ) = p - 1 := by
  intro h
  have hJ (k : Fin f) : k ∉ J := by
    intro hk
    have h₁ := h k
    have h₂ := bdjGenericSym_add_two_le hr J k
    simp only [val_signedWord, hk, ite_true, val_genericSym] at h₁
    omega
  obtain ⟨i, hi⟩ := hr₁
  have := h i
  have hri := hr i
  simp only [val_signedWord, hJ i, ite_false] at this
  simp only [val_genericSym, bdjGenericSym_def, hJ, ite_false] at this
  omega

/-- The weights of a generic reducible `ρ` are the weights attached to the sets `J`. -/
private theorem mem_reducibleBDJWeights_iff_eq_genericLabel (hr : ∀ j, r j + 3 ≤ p)
    (hr₀ : ∃ i, r i ≠ 0) (hr₁ : ∃ i, r i ≠ p - 3) {a b : ZMod (p ^ f - 1)}
    (hab : a - b = Nat.inertialExponent p r) {σ : SerreWeightLabel p f} :
    σ ∈ reducibleBDJWeights p f a b ↔ ∃ J, σ = genericLabel hr a J := by
  rw [mem_reducibleBDJWeights_iff]
  constructor
  · rintro ⟨J, ha, hb⟩
    refine ⟨J, ?_⟩
    set τ := genericLabel hr a J
    have hτ := genericLabel_exponent_sub hr a J
    have hτs : τ.sym = genericSym hr J := genericLabel_sym hr a J
    -- the two signed words have the same value modulo `p ^ f - 1`
    have hY : ((finFunctionFinEquiv (signedWord J σ.sym) : ℕ) : ZMod (p ^ f - 1)) =
        (finFunctionFinEquiv (signedWord J τ.sym) : ℕ) := by
      have hdiff : ((finFunctionFinEquiv (signedWord J σ.sym) : ℕ) : ℤ) -
          (finFunctionFinEquiv (signedWord J τ.sym) : ℕ) =
          ((σ.exponent J : ℤ) - σ.exponent Jᶜ) - ((τ.exponent J : ℤ) - τ.exponent Jᶜ) := by
        rw [exponent_sub_exponent_compl σ J, exponent_sub_exponent_compl τ J]
        ring
      have := congrArg (Int.cast : ℤ → ZMod (p ^ f - 1)) hdiff
      push_cast at this
      linear_combination this - hτ - ha + hb + hab
    rw [ZMod.natCast_eq_natCast_iff, hτs] at hY
    rcases finFunctionFinEquiv_eq_or_of_modEq hY with hw | hw | hw
    · have hsym : σ.sym = τ.sym := (signedWord_injective J hw).trans hτs.symm
      ext1
      · rw [genericLabel_det, ← exponent_congr hsym]
        linear_combination -ha
      · exact hsym
    · exact absurd (fun k ↦ (hw k).2) (not_forall_signedWord_genericSym_eq_sub_one hr hr₁ J)
    · exact absurd (fun k ↦ (hw k).2) (not_forall_signedWord_genericSym_eq_zero hr hr₀ J)
  · rintro ⟨J, rfl⟩
    exact mem_reducibleBDJWeights_iff.1 (genericLabel_mem_reducibleBDJWeights hr hab J)

/-- The word with digit `s_j + 1` for `j ∈ J'` and `0` for `j ∉ J'`, where `s` is attached to `J`;
its value is `S_{J'}(s)`. -/
private def exponentWord (hr : ∀ j, r j + 3 ≤ p) (J J' : Finset (Fin f)) : Fin f → Fin p :=
  fun j ↦ if j ∈ J' then
      ⟨bdjGenericSym p r J j + 1, by have := bdjGenericSym_add_two_le hr J j; omega⟩
    else ⟨0, by have := hr j; omega⟩

omit [NeZero (p ^ f - 1)] in
private theorem val_exponentWord (hr : ∀ j, r j + 3 ≤ p) (J J' : Finset (Fin f)) (j : Fin f) :
    (exponentWord hr J J' j : ℕ) = if j ∈ J' then bdjGenericSym p r J j + 1 else 0 := by
  unfold exponentWord
  split_ifs <;> rfl

omit [NeZero (p ^ f - 1)] in
private theorem finFunctionFinEquiv_exponentWord (hr : ∀ j, r j + 3 ≤ p) (a : ZMod (p ^ f - 1))
    (J J' : Finset (Fin f)) :
    (finFunctionFinEquiv (exponentWord hr J J') : ℕ) = (genericLabel hr a J).exponent J' := by
  rw [finFunctionFinEquiv_apply, exponent_def]
  symm
  calc ∑ j ∈ J', ((((genericLabel hr a J).sym j : ℕ) + 1) * p ^ (j : ℕ))
      = ∑ j ∈ J', (exponentWord hr J J' j : ℕ) * p ^ (j : ℕ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp only [val_exponentWord, hj, ite_true, genericLabel_sym, val_genericSym]
    _ = _ := Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
        simp only [val_exponentWord, hj, ite_false, zero_mul]

omit [NeZero (p ^ f - 1)] in
/-- The word of `S_J(s)`, for `s` attached to `J`, never has all its digits equal to `p - 1`: that
would need `J = univ` and every `s_j = p - 2`, while `r_j ≤ p - 3`. -/
private theorem not_forall_exponentWord_self_eq_sub_one (hr : ∀ j, r j + 3 ≤ p)
    (J : Finset (Fin f)) : ¬ ∀ k, (exponentWord hr J J k : ℕ) = p - 1 := by
  intro h
  have hJ (k : Fin f) : k ∈ J := by
    by_contra hk
    have h₁ := h k
    have := hr k
    simp only [val_exponentWord, hk, ite_false] at h₁
    omega
  have h₀ := h 0
  have := hr 0
  simp only [val_exponentWord, bdjGenericSym_def, hJ, ite_true] at h₀
  omega

omit [NeZero (p ^ f - 1)] in
/-- Distinct sets `J` give distinct weights. -/
private theorem genericLabel_injective (hr : ∀ j, r j + 3 ≤ p) (a : ZMod (p ^ f - 1)) :
    Function.Injective (genericLabel hr a) := by
  intro J J' h
  have hs : genericSym hr J = genericSym hr J' := by
    rw [← genericLabel_sym hr a J, h, genericLabel_sym]
  have hd : ((genericLabel hr a J).exponent J : ZMod (p ^ f - 1)) =
      (genericLabel hr a J).exponent J' := by
    have := congrArg SerreWeightLabel.det h
    rw [genericLabel_det, genericLabel_det,
      exponent_congr (congrArg SerreWeightLabel.sym h).symm] at this
    linear_combination -this
  rw [← finFunctionFinEquiv_exponentWord hr a, ← finFunctionFinEquiv_exponentWord hr a,
    ZMod.natCast_eq_natCast_iff] at hd
  have hsJ (k : Fin f) : bdjGenericSym p r J k = bdjGenericSym p r J' k := by
    rw [← val_genericSym hr J, hs, val_genericSym]
  rcases finFunctionFinEquiv_eq_or_of_modEq hd with hw | hw | hw
  · ext k
    have := congrArg Fin.val (congrFun hw k)
    rw [val_exponentWord, val_exponentWord] at this
    split_ifs at this <;> simp_all
  · refine absurd (fun k ↦ ?_) (not_forall_exponentWord_self_eq_sub_one hr J')
    rw [val_exponentWord, ← hsJ k, ← val_exponentWord]
    exact (hw k).2
  · exact absurd (fun k ↦ (hw k).1) (not_forall_exponentWord_self_eq_sub_one hr J)

/-- **The Buzzard–Diamond–Jarvis weights of a generic reducible representation.** Let
`ρ|I_K ≅ ω_f ^ a ⊕ ω_f ^ b` with `a - b = e = ∑_j (r_j + 1) p ^ j`, where `0 ≤ r_j ≤ p - 3`, not all
`r_j` are `0` and not all are `p - 3`. The weights of `ρ` are the labels `(a - S_J(s), s)` with
`s_j = bdjGenericSym p r J j`, one for each set `J` of embeddings
(`TauCeti.existsUnique_mem_reducibleBDJWeights_bdjGenericSym`,
`TauCeti.existsUnique_bdjGenericSym_of_mem_reducibleBDJWeights`). -/
theorem mem_reducibleBDJWeights_iff_of_egsReducibleBounds {r : Fin f → ℕ}
    (hr : Nat.EGSReducibleBounds p r) {a b : ZMod (p ^ f - 1)}
    (hab : a - b = Nat.inertialExponent p r) {σ : SerreWeightLabel p f} :
    σ ∈ reducibleBDJWeights p f a b ↔ ∃ J : Finset (Fin f),
      (∀ j, (σ.sym j : ℕ) = bdjGenericSym p r J j) ∧ σ.det = a - σ.exponent J := by
  obtain ⟨hr, hr₀, hr₁⟩ := Nat.egsReducibleBounds_iff.1 hr
  rw [mem_reducibleBDJWeights_iff_eq_genericLabel hr hr₀ hr₁ hab]
  exact exists_congr fun J ↦ eq_genericLabel_iff hr

/-- **The weight attached to a set `J`.** For `0 ≤ r_j ≤ p - 3` and `a - b = e`, where
`e = ∑_j (r_j + 1) p ^ j`, each set `J` of embeddings has exactly one label `(a - S_J(s), s)` with
`s_j = bdjGenericSym p r J j`, and it is a weight of `ρ|I_K ≅ ω_f ^ a ⊕ ω_f ^ b`. -/
theorem existsUnique_mem_reducibleBDJWeights_bdjGenericSym {r : Fin f → ℕ}
    (hr : ∀ j, r j + 3 ≤ p) {a b : ZMod (p ^ f - 1)} (hab : a - b = Nat.inertialExponent p r)
    (J : Finset (Fin f)) :
    ∃! σ : SerreWeightLabel p f, σ ∈ reducibleBDJWeights p f a b ∧
      (∀ j, (σ.sym j : ℕ) = bdjGenericSym p r J j) ∧ σ.det = a - σ.exponent J :=
  ⟨genericLabel hr a J,
    ⟨genericLabel_mem_reducibleBDJWeights hr hab J, (eq_genericLabel_iff hr).1 rfl⟩,
    fun _ hσ ↦ (eq_genericLabel_iff hr).2 hσ.2⟩

/-- **The set `J` attached to a weight.** For generic `ρ`, each weight `σ` of `ρ` is attached to
exactly one set `J` of embeddings in the sense of
`TauCeti.mem_reducibleBDJWeights_iff_of_egsReducibleBounds`: distinct sets give distinct weights. -/
theorem existsUnique_bdjGenericSym_of_mem_reducibleBDJWeights {r : Fin f → ℕ}
    (hr : Nat.EGSReducibleBounds p r) {a b : ZMod (p ^ f - 1)}
    (hab : a - b = Nat.inertialExponent p r) {σ : SerreWeightLabel p f}
    (hσ : σ ∈ reducibleBDJWeights p f a b) :
    ∃! J : Finset (Fin f),
      (∀ j, (σ.sym j : ℕ) = bdjGenericSym p r J j) ∧ σ.det = a - σ.exponent J := by
  obtain ⟨J, hJ⟩ := (mem_reducibleBDJWeights_iff_of_egsReducibleBounds hr hab).1 hσ
  have hr' := (Nat.egsReducibleBounds_iff.1 hr).1
  refine ⟨J, hJ, fun J' hJ' ↦ genericLabel_injective hr' a ?_⟩
  rw [← (eq_genericLabel_iff hr').2 hJ, ← (eq_genericLabel_iff hr').2 hJ']

/-- **A generic reducible representation has `2 ^ f` weights.** -/
theorem card_reducibleBDJWeights_of_egsReducibleBounds {r : Fin f → ℕ}
    (hr : Nat.EGSReducibleBounds p r) {a b : ZMod (p ^ f - 1)}
    (hab : a - b = Nat.inertialExponent p r) :
    (reducibleBDJWeights p f a b).card = 2 ^ f := by
  obtain ⟨hr, hr₀, hr₁⟩ := Nat.egsReducibleBounds_iff.1 hr
  have : reducibleBDJWeights p f a b = univ.image (genericLabel hr a) := by
    ext σ
    rw [mem_reducibleBDJWeights_iff_eq_genericLabel hr hr₀ hr₁ hab, mem_image]
    simp [eq_comm]
  rw [this, card_image_of_injective _ (genericLabel_injective hr a), card_univ,
    Fintype.card_finset, Fintype.card_fin]

/-- The weights of a generic reducible representation are regular. -/
theorem SerreWeightLabel.IsRegular.of_egsReducibleBounds_of_mem_reducibleBDJWeights {r : Fin f → ℕ}
    (hr : Nat.EGSReducibleBounds p r) {a b : ZMod (p ^ f - 1)}
    (hab : a - b = Nat.inertialExponent p r) {σ : SerreWeightLabel p f}
    (hσ : σ ∈ reducibleBDJWeights p f a b) : σ.IsRegular := by
  obtain ⟨J, hs, -⟩ := (mem_reducibleBDJWeights_iff_of_egsReducibleBounds hr hab).1 hσ
  intro j
  have := bdjGenericSym_add_two_le (Nat.egsReducibleBounds_iff.1 hr).1 J j
  rw [← hs] at this
  omega

/-- No weight of a generic reducible representation is of the form `det ^ T`, that is, has all
symmetric-power exponents zero. -/
theorem SerreWeightLabel.exists_sym_ne_zero_of_egsReducibleBounds_of_mem_reducibleBDJWeights
    {r : Fin f → ℕ}
    (hr : Nat.EGSReducibleBounds p r) {a b : ZMod (p ^ f - 1)}
    (hab : a - b = Nat.inertialExponent p r) {σ : SerreWeightLabel p f}
    (hσ : σ ∈ reducibleBDJWeights p f a b) : ∃ j, (σ.sym j : ℕ) ≠ 0 := by
  obtain ⟨J, hs, -⟩ := (mem_reducibleBDJWeights_iff_of_egsReducibleBounds hr hab).1 hσ
  obtain ⟨hr, hr₀, hr₁⟩ := Nat.egsReducibleBounds_iff.1 hr
  by_contra! h0
  -- membership in `J` is invariant under `j ↦ j - 1`, hence constant
  have hstep (j : Fin f) : j - 1 ∈ J ↔ j ∈ J := by
    have h := (hs j).symm.trans (h0 j)
    have := hr j
    by_cases hj : j ∈ J <;> by_cases hj' : j - 1 ∈ J <;>
      simp only [bdjGenericSym_def, hj, hj', ite_true, ite_false, iff_true, iff_false,
        not_true_eq_false] at h ⊢ <;> omega
  have hall (j : Fin f) : j ∈ J ↔ (0 : Fin f) ∈ J :=
    iff_of_eq (Fin.apply_eq_apply_of_forall_apply_finRotate_eq (x := (· ∈ J))
      (fun i ↦ propext (by rw [finRotate_apply, ← hstep, add_sub_cancel_right])) j 0)
  by_cases h0J : (0 : Fin f) ∈ J
  · obtain ⟨i, hi⟩ := hr₀
    have h := (hs i).symm.trans (h0 i)
    simp only [bdjGenericSym_def, (hall i).2 h0J, (hall (i - 1)).2 h0J, ite_true] at h
    omega
  · obtain ⟨i, hi⟩ := hr₁
    have h := (hs i).symm.trans (h0 i)
    have := hr i
    simp only [bdjGenericSym_def, (hall i).not.2 h0J, (hall (i - 1)).not.2 h0J, ite_false] at h
    omega

end Generic

end TauCeti
