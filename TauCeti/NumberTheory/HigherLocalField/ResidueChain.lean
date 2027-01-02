/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import TauCeti.NumberTheory.HigherLocalField.Basic
public import TauCeti.RingTheory.Valuation.ValuativeRel.RingEquiv
public import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.Valuation.ValuativeRel.Finite
import TauCeti.RingTheory.Valuation.ValuativeRel.ValueGroup

/-!
# The canonical residue chain of a higher local field

For an `(n + 1)`-dimensional local field `F`, the residue field `𝓀[F]` carries a unique valuative
relation making it an `n`-dimensional local field
(`TauCeti.IsHigherLocalField.existsUnique_residue_valuativeRel`). Iterating this step yields a
canonical chain of higher local fields

```text
F = K_n,  𝓀[F] = K_{n - 1},  …,  K_0,
```

ending in a finite field `K_0` of prime characteristic `p` and cardinality `q = |K_0|`.

This file extracts the valuation-ring structure of a higher local field (discreteness, rank at
most one, completeness, `𝓂[F]`-adic completeness, and Henselianity in every dimension; discrete
valuation ring and unique residue valuative relation in positive dimension) and defines the `k`-th
iterated residue field `TauCeti.IsHigherLocalField.iteratedResidueField h k hk` for `0 ≤ k ≤ n`.
Here `k` counts the number of residue steps taken from `F`: `k = 0` is `F` (`K_n`), `k = 1` is
`𝓀[F]` (`K_{n - 1}`), `k` in general is `K_{n - k}` (an `(n - k)`-dimensional local field,
written `K^{(k)}` in Abrashkin's numbering), and `k = n` is the last residue field `K_0`
(`TauCeti.IsHigherLocalField.lastResidueField h`).

The iterated residue fields come equipped with their canonical `Field` and `ValuativeRel`
instances, the `IsHigherLocalField` theorem at each step, and valuation-preserving ring
isomorphisms between consecutive steps (`iteratedResidueFieldStepEquiv`). A ring isomorphism
between higher local fields functorially induces valuation-preserving ring isomorphisms at every
step of the residue chain (`iteratedResidueFieldEquivOfRingEquiv`).

## Main definitions

* `TauCeti.IsHigherLocalField.residueValuativeRel`: the unique valuative relation on `𝓀[F]` making
  it an `n`-dimensional local field.
* `TauCeti.IsHigherLocalField.iteratedResidueField`: the `k`-th iterated residue field `K_{n - k}`
  for `0 ≤ k ≤ n`, equipped with its canonical `Field` and `ValuativeRel` instances.
* `TauCeti.IsHigherLocalField.iteratedResidueFieldStepEquiv`: canonical valuation-preserving ring
  isomorphism identifying the residue field of step `k` with step `k + 1`.
* `TauCeti.IsHigherLocalField.lastResidueField`, `TauCeti.IsHigherLocalField.lastResidueCard`,
  and `TauCeti.IsHigherLocalField.lastResidueChar`: the finite last residue field `K_0`, its
  cardinality `q`, and its prime characteristic `p`.
* `TauCeti.IsHigherLocalField.iteratedResidueFieldEquivOfRingEquiv`: functorial transport of the
  residue chain along a ring isomorphism of higher local fields.

## Main results

* `TauCeti.IsHigherLocalField.isDiscrete`, `TauCeti.IsHigherLocalField.isRankLeOne`,
  `TauCeti.IsHigherLocalField.completeSpace`,
  `TauCeti.IsHigherLocalField.isAdicComplete_maximalIdeal`, and
  `TauCeti.IsHigherLocalField.henselianRing_integer`: basic valuation and adic-completeness
  properties in every dimension.
* `TauCeti.IsHigherLocalField.isNontrivial`,
  `TauCeti.IsHigherLocalField.isDiscreteValuationRing_integer`,
  `TauCeti.IsHigherLocalField.isHigherLocalField_residue`, and
  `TauCeti.IsHigherLocalField.residueValuativeRel_eq`: positive-dimensional structure and
  characterization of `residueValuativeRel`.
* `TauCeti.IsHigherLocalField.isHigherLocalField_iteratedResidueField`: step `k` is an
  `(n - k)`-dimensional local field.
* `TauCeti.IsHigherLocalField.finite_lastResidueField`,
  `TauCeti.IsHigherLocalField.one_lt_lastResidueCard`, and
  `TauCeti.IsHigherLocalField.prime_lastResidueChar`: finiteness and characteristic of `K_0`.

## References

* I. Zhukov, *Higher dimensional local fields*, in *Invitation to higher local fields*, Geometry &
  Topology Monographs 3 (2000), 5–18, §1.1.
-/

public section

open ValuativeRel IsLocalRing

universe u v w

namespace TauCeti.IsHigherLocalField

section OneStep

variable {F : Type u} [Field F] [ValuativeRel F] {n : ℕ}

/-- Every higher local field has a discrete valuative relation (trivial in dimension `0`). -/
theorem isDiscrete (h : IsHigherLocalField n F) : IsDiscrete F := by
  cases n with
  | zero =>
    have : Finite F := isHigherLocalField_zero_iff.1 h
    refine ⟨0, zero_lt_one, fun δ hδ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := valuation_surjective δ
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exfalso
      apply not_isNontrivial_of_finite F
      exact ⟨⟨valuation F x, (valuation F).ne_zero_iff.2 hx, hδ.ne⟩⟩
  | succ n => exact (isHigherLocalField_succ_iff.1 h).1

/-- A positive-dimensional higher local field has a nontrivial valuative relation. -/
theorem isNontrivial (h : IsHigherLocalField (n + 1) F) : IsNontrivial F :=
  (isHigherLocalField_succ_iff.1 h).2.1

/-- Every higher local field has a valuative relation of rank at most one. -/
theorem isRankLeOne (h : IsHigherLocalField n F) : IsRankLeOne F := by
  cases n with
  | zero =>
    have : Finite F := isHigherLocalField_zero_iff.1 h
    rw [isRankLeOne_iff_mulArchimedean]
    refine ⟨fun _ y hy ↦ ?_⟩
    obtain ⟨x, rfl⟩ := valuation_surjective y
    have hx : x ≠ 0 := by rintro rfl; simp at hy
    exact absurd ⟨⟨valuation F x, (valuation F).ne_zero_iff.2 hx, hy.ne'⟩⟩
      (not_isNontrivial_of_finite F)
  | succ n => exact (isHigherLocalField_succ_iff.1 h).2.2.1

/-- A positive-dimensional higher local field has a discrete valuation ring as its valuation
ring. -/
theorem isDiscreteValuationRing_integer (h : IsHigherLocalField (n + 1) F) :
    IsDiscreteValuationRing 𝒪[F] := by
  have := h.isDiscrete
  have := h.isNontrivial
  have := h.isRankLeOne
  exact ValuativeRel.isDiscreteValuationRing_integer

/-- The valuation ring of every higher local field is `𝓂[F]`-adically complete. -/
theorem isAdicComplete_maximalIdeal (h : IsHigherLocalField n F) :
    IsAdicComplete 𝓂[F] 𝒪[F] := by
  cases n with
  | zero =>
    have : Finite F := isHigherLocalField_zero_iff.1 h
    have hbot : 𝓂[F] = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hlt : valuation F (x : F) < 1 :=
        Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 ((IsLocalRing.mem_maximalIdeal _).1 hx)
      by_contra hx0
      exact not_isNontrivial_of_finite F
        ⟨⟨valuation F (x : F), (valuation F).ne_zero_iff.2 (fun h ↦ hx0 (Subtype.ext h)), hlt.ne⟩⟩
    rw [hbot]
    infer_instance
  | succ n =>
    have := h.isDiscreteValuationRing_integer
    let _ := ValuativeRel.uniformSpace F
    have := ValuativeRel.isUniformAddGroup F
    have : CompleteSpace F := (isHigherLocalField_succ_iff.1 h).2.2.2.1
    exact TauCeti.isAdicComplete_maximalIdeal F

/-- Every higher local field is complete for its valuation uniformity. -/
theorem completeSpace (h : IsHigherLocalField n F) :
    @CompleteSpace F (ValuativeRel.uniformSpace F) := by
  let _ := ValuativeRel.uniformSpace F
  have := ValuativeRel.isUniformAddGroup F
  have := h.isAdicComplete_maximalIdeal
  exact TauCeti.completeSpace_of_isAdicComplete_maximalIdeal F

/-- The valuation ring of every higher local field is Henselian along its maximal ideal. -/
theorem henselianRing_integer (h : IsHigherLocalField n F) :
    HenselianRing 𝒪[F] 𝓂[F] := by
  have := h.isAdicComplete_maximalIdeal
  infer_instance

/-- The unique valuative relation on the residue field `𝓀[F]` of an `(n + 1)`-dimensional local
field `F` making `𝓀[F]` an `n`-dimensional local field. -/
@[implicit_reducible]
noncomputable def residueValuativeRel (h : IsHigherLocalField (n + 1) F) : ValuativeRel 𝓀[F] :=
  h.existsUnique_residue_valuativeRel.choose

/-- Equipped with `residueValuativeRel`, the residue field `𝓀[F]` of an `(n + 1)`-dimensional
local field is an `n`-dimensional local field. -/
theorem isHigherLocalField_residue (h : IsHigherLocalField (n + 1) F) :
    @IsHigherLocalField n 𝓀[F] _ h.residueValuativeRel :=
  h.existsUnique_residue_valuativeRel.choose_spec.1

/-- Any valuative relation making `𝓀[F]` an `n`-dimensional local field equals
`h.residueValuativeRel`. -/
theorem residueValuativeRel_eq (h : IsHigherLocalField (n + 1) F) {v : ValuativeRel 𝓀[F]}
    (hv : @IsHigherLocalField n 𝓀[F] _ v) : v = h.residueValuativeRel :=
  h.existsUnique_residue_valuativeRel.choose_spec.2 v hv

end OneStep

/-! ### The iterated residue chain -/

section Chain

/-- The `k`-th iterated residue field of an `n`-dimensional local field `F`, for `0 ≤ k ≤ n`.
Here `k` counts the number of residue steps taken from `F`: `k = 0` is `F` (`K_n`), `k = 1` is
`𝓀[F]` (`K_{n - 1}`), and `k = n` is the finite last residue field `K_0`. -/
@[expose]
noncomputable def iteratedResidueField {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]
    (h : IsHigherLocalField n F) (k : ℕ) (hk : k ≤ n) : Type u :=
  Nat.rec
    (motive := fun k ↦ ∀ {n : ℕ} {F : Type u} [Field F] [ValuativeRel F],
      IsHigherLocalField n F → k ≤ n → Type u)
    (fun {_ F _ _} _ _ ↦ F)
    (fun _ ih {n _ _ _} h hk ↦
      match n, h, hk with
      | 0, _, hk => absurd hk (Nat.not_succ_le_zero _)
      | _ + 1, h, hk =>
        letI := h.residueValuativeRel
        ih h.isHigherLocalField_residue (Nat.le_of_succ_le_succ hk))
    k h hk

/-- The canonical field structure on the `k`-th iterated residue field. -/
noncomputable instance instFieldIteratedResidueField {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]
    (h : IsHigherLocalField n F) (k : ℕ) (hk : k ≤ n) : Field (h.iteratedResidueField k hk) :=
  Nat.rec
    (motive := fun k ↦ ∀ {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]
      (h : IsHigherLocalField n F) (hk : k ≤ n), Field (h.iteratedResidueField k hk))
    (fun {_ _ inst _} _ _ ↦ inst)
    (fun _ ih {n _ _ _} h hk ↦
      match n, h, hk with
      | 0, _, hk => absurd hk (Nat.not_succ_le_zero _)
      | _ + 1, h, hk =>
        letI := h.residueValuativeRel
        ih h.isHigherLocalField_residue (Nat.le_of_succ_le_succ hk))
    k h hk

/-- The canonical valuative relation on the `k`-th iterated residue field. -/
noncomputable instance instValuativeRelIteratedResidueField {n : ℕ} {F : Type u} [Field F]
    [ValuativeRel F] (h : IsHigherLocalField n F) (k : ℕ) (hk : k ≤ n) :
    ValuativeRel (h.iteratedResidueField k hk) :=
  Nat.rec
    (motive := fun k ↦ ∀ {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]
      (h : IsHigherLocalField n F) (hk : k ≤ n), ValuativeRel (h.iteratedResidueField k hk))
    (fun {_ _ _ inst} _ _ ↦ inst)
    (fun _ ih {n _ _ _} h hk ↦
      match n, h, hk with
      | 0, _, hk => absurd hk (Nat.not_succ_le_zero _)
      | _ + 1, h, hk =>
        letI := h.residueValuativeRel
        ih h.isHigherLocalField_residue (Nat.le_of_succ_le_succ hk))
    k h hk

/-- The `k`-th iterated residue field of an `n`-dimensional local field is an
`(n - k)`-dimensional local field. -/
theorem isHigherLocalField_iteratedResidueField {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]
    (h : IsHigherLocalField n F) (k : ℕ) (hk : k ≤ n) :
    IsHigherLocalField (n - k) (h.iteratedResidueField k hk) := by
  induction k generalizing n F with
  | zero => exact h
  | succ k ih =>
    cases n with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ n =>
      rw [Nat.succ_sub_succ_eq_sub]
      let _ := h.residueValuativeRel
      exact ih h.isHigherLocalField_residue (Nat.le_of_succ_le_succ hk)

/-- For `k + 1 ≤ n`, step `k` of the residue chain has positive dimension `n - (k + 1) + 1`. -/
theorem isHigherLocalField_iteratedResidueField_succ {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]
    (h : IsHigherLocalField n F) (k : ℕ) (hk : k + 1 ≤ n) :
    IsHigherLocalField (n - (k + 1) + 1) (h.iteratedResidueField k (Nat.le_of_succ_le hk)) := by
  have heq : n - k = n - (k + 1) + 1 := by omega
  exact heq ▸ h.isHigherLocalField_iteratedResidueField k (Nat.le_of_succ_le hk)

/-- For `k + 1 ≤ n`, the residue field of step `k` is canonically isomorphic to step `k + 1`. -/
noncomputable def iteratedResidueFieldStepEquiv {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]
    (h : IsHigherLocalField n F) (k : ℕ) (hk : k + 1 ≤ n) :
    𝓀[h.iteratedResidueField k (Nat.le_of_succ_le hk)] ≃+* h.iteratedResidueField (k + 1) hk :=
  Nat.rec
    (motive := fun k ↦ ∀ {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]
      (h : IsHigherLocalField n F) (hk : k + 1 ≤ n),
      𝓀[h.iteratedResidueField k (Nat.le_of_succ_le hk)] ≃+* h.iteratedResidueField (k + 1) hk)
    (fun {n F _ _} h hk ↦
      match n, h, hk with
      | 0, _, hk => absurd hk (Nat.not_succ_le_zero _)
      | _ + 1, _, _ => RingEquiv.refl 𝓀[F])
    (fun _ ih {n _ _ _} h hk ↦
      match n, h, hk with
      | 0, _, hk => absurd hk (Nat.not_succ_le_zero _)
      | _ + 1, h, hk =>
        letI := h.residueValuativeRel
        ih h.isHigherLocalField_residue (Nat.le_of_succ_le_succ hk))
    k h hk

/-- `iteratedResidueFieldStepEquiv` preserves and reflects the valuative relations. -/
@[simp]
theorem iteratedResidueFieldStepEquiv_vle_iff {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]
    (h : IsHigherLocalField n F) (k : ℕ) (hk : k + 1 ≤ n)
    (x y : 𝓀[h.iteratedResidueField k (Nat.le_of_succ_le hk)]) :
    letI := (h.isHigherLocalField_iteratedResidueField_succ k hk).residueValuativeRel
    h.iteratedResidueFieldStepEquiv k hk x ≤ᵥ h.iteratedResidueFieldStepEquiv k hk y ↔ x ≤ᵥ y :=
  letI := (h.isHigherLocalField_iteratedResidueField_succ k hk).residueValuativeRel
  (h.isHigherLocalField_iteratedResidueField_succ k hk).isHigherLocalField_residue.map_vle_map_iff
    (h.isHigherLocalField_iteratedResidueField (k + 1) hk)
    (h.iteratedResidueFieldStepEquiv k hk) x y

end Chain

/-! ### The last residue field `K_0` -/

section LastResidue

variable {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]

/-- The last residue field `K_0` of an `n`-dimensional local field `F`: the `n`-th step of its
canonical residue chain. It is a finite field (`finite_lastResidueField`). -/
abbrev lastResidueField (h : IsHigherLocalField n F) : Type u :=
  h.iteratedResidueField n le_rfl

/-- The last residue field `K_0` of a higher local field is finite. -/
theorem finite_lastResidueField (h : IsHigherLocalField n F) : Finite h.lastResidueField := by
  have h0 : IsHigherLocalField 0 h.lastResidueField :=
    Nat.sub_self n ▸ h.isHigherLocalField_iteratedResidueField n le_rfl
  exact isHigherLocalField_zero_iff.1 h0

/-- The cardinality `q = |K_0|` of the finite last residue field of a higher local field. -/
noncomputable def lastResidueCard (h : IsHigherLocalField n F) : ℕ :=
  Nat.card h.lastResidueField

/-- The defining equation of `lastResidueCard`. -/
theorem lastResidueCard_def (h : IsHigherLocalField n F) :
    h.lastResidueCard = Nat.card h.lastResidueField := (rfl)

/-- The cardinality of the last residue field of a `0`-dimensional local field is `Nat.card F`. -/
theorem lastResidueCard_zero (h : IsHigherLocalField 0 F) :
    h.lastResidueCard = Nat.card F := (rfl)

/-- The cardinality of the last residue field of an `(n + 1)`-dimensional local field equals that
of its residue field `𝓀[F]`. -/
theorem lastResidueCard_succ (h : IsHigherLocalField (n + 1) F) :
    letI := h.residueValuativeRel
    h.lastResidueCard = h.isHigherLocalField_residue.lastResidueCard := (rfl)

/-- The last residue field has strictly more than one element. -/
theorem one_lt_lastResidueCard (h : IsHigherLocalField n F) : 1 < h.lastResidueCard := by
  have := h.finite_lastResidueField
  exact Finite.one_lt_card

/-- The characteristic `p = char K_0` of the finite last residue field of a higher local field. -/
noncomputable def lastResidueChar (h : IsHigherLocalField n F) : ℕ :=
  ringChar h.lastResidueField

/-- The defining equation of `lastResidueChar`. -/
theorem lastResidueChar_def (h : IsHigherLocalField n F) :
    h.lastResidueChar = ringChar h.lastResidueField := (rfl)

/-- The characteristic of the last residue field is prime. -/
theorem prime_lastResidueChar (h : IsHigherLocalField n F) : Nat.Prime h.lastResidueChar := by
  have := h.finite_lastResidueField
  exact CharP.char_is_prime h.lastResidueField h.lastResidueChar

/-- The characteristic of the last residue field of a `0`-dimensional local field is
`ringChar F`. -/
theorem lastResidueChar_zero (h : IsHigherLocalField 0 F) :
    h.lastResidueChar = ringChar F := (rfl)

/-- The characteristic of the last residue field of an `(n + 1)`-dimensional local field equals
that of its residue field `𝓀[F]`. -/
theorem lastResidueChar_succ (h : IsHigherLocalField (n + 1) F) :
    letI := h.residueValuativeRel
    h.lastResidueChar = h.isHigherLocalField_residue.lastResidueChar := (rfl)

end LastResidue

/-! ### Functoriality along ring isomorphisms -/

section RingEquiv

/-- A ring isomorphism `F ≃+* F'` between `n`-dimensional local fields induces a canonical
ring isomorphism between their `k`-th iterated residue fields for every `k ≤ n`. -/
noncomputable def iteratedResidueFieldEquivOfRingEquiv
    {n : ℕ} {F : Type u} [Field F] [ValuativeRel F] {F' : Type v} [Field F'] [ValuativeRel F']
    (hF : IsHigherLocalField n F) (hF' : IsHigherLocalField n F')
    (e : F ≃+* F') (k : ℕ) (hk : k ≤ n) :
    hF.iteratedResidueField k hk ≃+* hF'.iteratedResidueField k hk :=
  Nat.rec
    (motive := fun k ↦ ∀ {n : ℕ} {F : Type u} [Field F] [ValuativeRel F] {F' : Type v}
      [Field F'] [ValuativeRel F'] (hF : IsHigherLocalField n F) (hF' : IsHigherLocalField n F')
      (_e : F ≃+* F') (hk : k ≤ n),
      hF.iteratedResidueField k hk ≃+* hF'.iteratedResidueField k hk)
    (fun {_ _ _ _ _ _ _} _ _ e _ ↦ e)
    (fun _ ih {n _ _ _ _ _ _} hF hF' e hk ↦
      match n, hF, hF', hk with
      | 0, _, _, hk => absurd hk (Nat.not_succ_le_zero _)
      | _ + 1, hF, hF', hk =>
        letI := hF.residueValuativeRel
        letI := hF'.residueValuativeRel
        ih hF.isHigherLocalField_residue hF'.isHigherLocalField_residue
          (e.residueFieldEquivOfVleIff (hF.map_vle_map_iff hF' e)) (Nat.le_of_succ_le_succ hk))
    k hF hF' e hk

/-- The induced isomorphism at step `k` preserves and reflects the valuative relations. -/
theorem iteratedResidueFieldEquivOfRingEquiv_vle_iff
    {n : ℕ} {F : Type u} [Field F] [ValuativeRel F] {F' : Type v} [Field F'] [ValuativeRel F']
    (hF : IsHigherLocalField n F) (hF' : IsHigherLocalField n F') (e : F ≃+* F')
    (k : ℕ) (hk : k ≤ n) (x y : hF.iteratedResidueField k hk) :
    hF.iteratedResidueFieldEquivOfRingEquiv hF' e k hk x ≤ᵥ
        hF.iteratedResidueFieldEquivOfRingEquiv hF' e k hk y ↔ x ≤ᵥ y :=
  (hF.isHigherLocalField_iteratedResidueField k hk).map_vle_map_iff
    (hF'.isHigherLocalField_iteratedResidueField k hk)
    (hF.iteratedResidueFieldEquivOfRingEquiv hF' e k hk) x y

/-- At `k = 0`, `iteratedResidueFieldEquivOfRingEquiv` is `e`. -/
@[simp]
theorem iteratedResidueFieldEquivOfRingEquiv_zero
    {n : ℕ} {F : Type u} [Field F] [ValuativeRel F] {F' : Type v} [Field F'] [ValuativeRel F']
    (hF : IsHigherLocalField n F) (hF' : IsHigherLocalField n F') (e : F ≃+* F') :
    hF.iteratedResidueFieldEquivOfRingEquiv hF' e 0 (Nat.zero_le n) = e :=
  (rfl)

/-- At `k + 1`, `iteratedResidueFieldEquivOfRingEquiv` equals the map induced on the residue
fields at step `k`. -/
theorem iteratedResidueFieldEquivOfRingEquiv_succ
    {n : ℕ} {F : Type u} [Field F] [ValuativeRel F] {F' : Type v} [Field F'] [ValuativeRel F']
    (hF : IsHigherLocalField (n + 1) F) (hF' : IsHigherLocalField (n + 1) F') (e : F ≃+* F')
    (k : ℕ) (hk : k + 1 ≤ n + 1) :
    letI := hF.residueValuativeRel
    letI := hF'.residueValuativeRel
    hF.iteratedResidueFieldEquivOfRingEquiv hF' e (k + 1) hk =
      hF.isHigherLocalField_residue.iteratedResidueFieldEquivOfRingEquiv
        hF'.isHigherLocalField_residue
        (e.residueFieldEquivOfVleIff (hF.map_vle_map_iff hF' e)) k (Nat.le_of_succ_le_succ hk) :=
  (rfl)

/-- `iteratedResidueFieldEquivOfRingEquiv` sends the identity ring isomorphism to the identity. -/
@[simp]
theorem iteratedResidueFieldEquivOfRingEquiv_refl
    {n : ℕ} {F : Type u} [Field F] [ValuativeRel F] (hF : IsHigherLocalField n F)
    (k : ℕ) (hk : k ≤ n) :
    hF.iteratedResidueFieldEquivOfRingEquiv hF (.refl F) k hk = .refl _ := by
  induction k generalizing n F with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ n =>
      let _ := hF.residueValuativeRel
      have hres : (RingEquiv.refl F).residueFieldEquivOfVleIff (hF.map_vle_map_iff hF (.refl F)) =
          .refl 𝓀[F] := by
        ext x
        obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
        simp [RingEquiv.residueFieldEquivOfVleIff_residue]
      rw [hF.iteratedResidueFieldEquivOfRingEquiv_succ hF (.refl F) k hk, hres]
      exact ih hF.isHigherLocalField_residue (Nat.le_of_succ_le_succ hk)

/-- `iteratedResidueFieldEquivOfRingEquiv` respects composition of ring isomorphisms. -/
theorem iteratedResidueFieldEquivOfRingEquiv_trans
    {n : ℕ} {F : Type u} [Field F] [ValuativeRel F] {F' : Type v} [Field F'] [ValuativeRel F']
    {F'' : Type w} [Field F''] [ValuativeRel F'']
    (hF : IsHigherLocalField n F) (hF' : IsHigherLocalField n F') (hF'' : IsHigherLocalField n F'')
    (e : F ≃+* F') (e' : F' ≃+* F'') (k : ℕ) (hk : k ≤ n) :
    (hF.iteratedResidueFieldEquivOfRingEquiv hF' e k hk).trans
        (hF'.iteratedResidueFieldEquivOfRingEquiv hF'' e' k hk) =
      hF.iteratedResidueFieldEquivOfRingEquiv hF'' (e.trans e') k hk := by
  induction k generalizing n F F' F'' with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ n =>
      let _ := hF.residueValuativeRel
      let _ := hF'.residueValuativeRel
      let _ := hF''.residueValuativeRel
      have hres :
          (e.residueFieldEquivOfVleIff (hF.map_vle_map_iff hF' e)).trans
            (e'.residueFieldEquivOfVleIff (hF'.map_vle_map_iff hF'' e')) =
          (e.trans e').residueFieldEquivOfVleIff (hF.map_vle_map_iff hF'' (e.trans e')) := by
        ext x
        obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
        simp [RingEquiv.residueFieldEquivOfVleIff_residue]
      rw [hF.iteratedResidueFieldEquivOfRingEquiv_succ hF' e k hk,
        hF'.iteratedResidueFieldEquivOfRingEquiv_succ hF'' e' k hk,
        hF.iteratedResidueFieldEquivOfRingEquiv_succ hF'' (e.trans e') k hk]
      exact (@ih n 𝓀[F] _ hF.residueValuativeRel 𝓀[F'] _ hF'.residueValuativeRel
        𝓀[F''] _ hF''.residueValuativeRel hF.isHigherLocalField_residue
        hF'.isHigherLocalField_residue hF''.isHigherLocalField_residue _ _
        (Nat.le_of_succ_le_succ hk)).trans (by rw [hres])

/-- `iteratedResidueFieldEquivOfRingEquiv` respects inverses of ring isomorphisms. -/
theorem iteratedResidueFieldEquivOfRingEquiv_symm
    {n : ℕ} {F : Type u} [Field F] [ValuativeRel F] {F' : Type v} [Field F'] [ValuativeRel F']
    (hF : IsHigherLocalField n F) (hF' : IsHigherLocalField n F') (e : F ≃+* F')
    (k : ℕ) (hk : k ≤ n) :
    (hF.iteratedResidueFieldEquivOfRingEquiv hF' e k hk).symm =
      hF'.iteratedResidueFieldEquivOfRingEquiv hF e.symm k hk := by
  ext x
  apply (hF.iteratedResidueFieldEquivOfRingEquiv hF' e k hk).injective
  have hcomp := congrArg (fun f ↦ f x)
    (hF'.iteratedResidueFieldEquivOfRingEquiv_trans hF hF' e.symm e k hk)
  simp only [RingEquiv.trans_apply, RingEquiv.symm_trans_self,
    iteratedResidueFieldEquivOfRingEquiv_refl, RingEquiv.refl_apply] at hcomp
  simpa using hcomp.symm

/-- Isomorphic higher local fields have the same last residue cardinality. -/
theorem lastResidueCard_eq_of_ringEquiv
    {n : ℕ} {F : Type u} [Field F] [ValuativeRel F] {F' : Type v} [Field F'] [ValuativeRel F']
    (hF : IsHigherLocalField n F) (hF' : IsHigherLocalField n F') (e : F ≃+* F') :
    hF.lastResidueCard = hF'.lastResidueCard :=
  Nat.card_congr (hF.iteratedResidueFieldEquivOfRingEquiv hF' e n le_rfl).toEquiv

/-- Isomorphic higher local fields have the same last residue characteristic. -/
theorem lastResidueChar_eq_of_ringEquiv
    {n : ℕ} {F : Type u} [Field F] [ValuativeRel F] {F' : Type v} [Field F'] [ValuativeRel F']
    (hF : IsHigherLocalField n F) (hF' : IsHigherLocalField n F') (e : F ≃+* F') :
    hF.lastResidueChar = hF'.lastResidueChar := by
  let _ : Algebra hF.lastResidueField hF'.lastResidueField :=
    (hF.iteratedResidueFieldEquivOfRingEquiv hF' e n le_rfl : _ →+* _).toAlgebra
  exact Algebra.ringChar_eq hF.lastResidueField hF'.lastResidueField

end RingEquiv

end TauCeti.IsHigherLocalField
