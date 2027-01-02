/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HigherLocalField.Basic
public import TauCeti.RingTheory.Valuation.ValuativeRel.RingEquiv

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic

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

This file defines the canonical residue valuative relation `residueValuativeRel` and the `k`-th
iterated residue field `TauCeti.IsHigherLocalField.iteratedResidueField h k hk` for `0 ≤ k ≤ n`.
Here `k` counts the number of residue steps taken from `F`: `k = 0` is `F` (`K_n`), `k = 1` is
`𝓀[F]` (`K_{n - 1}`), `k` in general is `K_{n - k}` (an `(n - k)`-dimensional local field,
written `K^{(k)}` in Abrashkin's numbering), and `k = n` is the last residue field `K_0`
(`TauCeti.IsHigherLocalField.lastResidueField h`).

The iterated residue fields come equipped with their canonical `Field` and `ValuativeRel`
instances, the `IsHigherLocalField` theorem at each step, and valuation-preserving ring
isomorphisms between consecutive steps (`iteratedResidueFieldStepEquiv`). A ring isomorphism
between higher local fields functorially induces valuation-preserving ring isomorphisms at every
step of the residue chain (`iteratedResidueFieldEquivOfRingEquiv`), natural with respect to the
step equivalences.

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

* `TauCeti.IsHigherLocalField.isHigherLocalField_residue`: `𝓀[F]` with `residueValuativeRel` is an
  `n`-dimensional local field.
* `TauCeti.IsHigherLocalField.isHigherLocalField_iteratedResidueField`: step `k` is an
  `(n - k)`-dimensional local field.
* `TauCeti.IsHigherLocalField.iteratedResidueFieldStepEquiv_zero`,
  `TauCeti.IsHigherLocalField.iteratedResidueFieldStepEquiv_succ`, and
  `TauCeti.IsHigherLocalField.iteratedResidueFieldEquivOfRingEquiv_iteratedResidueFieldStepEquiv`:
  characterization and naturality of `iteratedResidueFieldStepEquiv`.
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
theorem isHigherLocalField_iteratedResidueField_of_succ_le {n : ℕ} {F : Type u} [Field F]
    [ValuativeRel F] (h : IsHigherLocalField n F) (k : ℕ) (hk : k + 1 ≤ n) :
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

/-- At `k = 0`, `iteratedResidueFieldStepEquiv` is the identity on `𝓀[F]`. -/
@[simp]
theorem iteratedResidueFieldStepEquiv_zero {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]
    (h : IsHigherLocalField (n + 1) F) :
    h.iteratedResidueFieldStepEquiv 0 (Nat.succ_le_succ (Nat.zero_le n)) =
      RingEquiv.refl 𝓀[F] := (rfl)

/-- At `k + 1`, `iteratedResidueFieldStepEquiv` equals the step equivalence of `𝓀[F]` at `k`. -/
theorem iteratedResidueFieldStepEquiv_succ {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]
    (h : IsHigherLocalField (n + 1) F) (k : ℕ) (hk : k + 1 + 1 ≤ n + 1) :
    letI := h.residueValuativeRel
    h.iteratedResidueFieldStepEquiv (k + 1) hk =
      h.isHigherLocalField_residue.iteratedResidueFieldStepEquiv k
        (Nat.le_of_succ_le_succ hk) := (rfl)

/-- `iteratedResidueFieldStepEquiv` preserves and reflects the valuative relations. -/
@[simp]
theorem iteratedResidueFieldStepEquiv_vle_iff {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]
    (h : IsHigherLocalField n F) (k : ℕ) (hk : k + 1 ≤ n)
    (x y : 𝓀[h.iteratedResidueField k (Nat.le_of_succ_le hk)]) :
    letI := (h.isHigherLocalField_iteratedResidueField_of_succ_le k hk).residueValuativeRel
    h.iteratedResidueFieldStepEquiv k hk x ≤ᵥ h.iteratedResidueFieldStepEquiv k hk y ↔ x ≤ᵥ y :=
  letI := (h.isHigherLocalField_iteratedResidueField_of_succ_le k hk).residueValuativeRel
  (h.isHigherLocalField_iteratedResidueField_of_succ_le k hk).isHigherLocalField_residue
    |>.map_vle_map_iff (h.isHigherLocalField_iteratedResidueField (k + 1) hk)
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
@[simp]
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
@[simp]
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
@[simp]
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

/-- `iteratedResidueFieldStepEquiv` is natural with respect to
`iteratedResidueFieldEquivOfRingEquiv`. -/
theorem iteratedResidueFieldEquivOfRingEquiv_iteratedResidueFieldStepEquiv
    {n : ℕ} {F : Type u} [Field F] [ValuativeRel F] {F' : Type v} [Field F'] [ValuativeRel F']
    (hF : IsHigherLocalField n F) (hF' : IsHigherLocalField n F') (e : F ≃+* F')
    (k : ℕ) (hk : k + 1 ≤ n)
    (x : 𝓀[hF.iteratedResidueField k (Nat.le_of_succ_le hk)]) :
    hF.iteratedResidueFieldEquivOfRingEquiv hF' e (k + 1) hk
        (hF.iteratedResidueFieldStepEquiv k hk x) =
      hF'.iteratedResidueFieldStepEquiv k hk
        ((hF.iteratedResidueFieldEquivOfRingEquiv hF' e k
            (Nat.le_of_succ_le hk)).residueFieldEquivOfVleIff
          (hF.iteratedResidueFieldEquivOfRingEquiv_vle_iff hF' e k
            (Nat.le_of_succ_le hk)) x) := by
  induction k generalizing n F F' with
  | zero =>
    cases n with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ n => rfl
  | succ k ih =>
    cases n with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ n =>
      let _ := hF.residueValuativeRel
      let _ := hF'.residueValuativeRel
      exact ih hF.isHigherLocalField_residue hF'.isHigherLocalField_residue
        (e.residueFieldEquivOfVleIff (hF.map_vle_map_iff hF' e)) (Nat.le_of_succ_le_succ hk) x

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
