/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.TypeTwo.JoinFin
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Computability.SingleOracle.Evaln
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Staged.Search
import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Computability.SingleOracle.Universal
import TauCeti.Data.PFun.Basic

/-!
# Lightface arithmetical pointsets over Baire space

This file defines the lightface arithmetical pointclasses `IsSigma n`, `IsPi n`, and `IsDelta n`
on product spaces `α × (ℕ → ℕ)` where `α` is any `Primcodable` type (coding finite tuples of
natural numbers via `Nat.pair`) and `ℕ → ℕ` is Baire space (coding finite tuples of reals via
`TauCeti.TypeTwo.joinFin`).

At level `0`, a pointset is decided by a single oracle program computing a total Boolean function
`α × (ℕ → ℕ) → Bool` uniformly in the real oracle (`UniformComputable`). Each successor level
adds an existential number quantifier in front of the complement of a predicate at the preceding
level. `IsPi n` is the complementary class and `IsDelta n` is the intersection.

## Main definitions

* `TauCeti.ArithmeticalPointset.UniformComputable`: maps `α × (ℕ → ℕ) → β` computed by one
  oracle program uniformly in the real oracle.
* `TauCeti.ArithmeticalPointset.IsSigma`, `TauCeti.ArithmeticalPointset.IsPi`,
  `TauCeti.ArithmeticalPointset.IsDelta`: the lightface arithmetical pointclasses.

## Main results

* `TauCeti.ArithmeticalPointset.IsSigma.preimage`, `IsPi.preimage`, `IsDelta.preimage`: closure
  under uniformly computable substitution, with specializations to Type-2 computable maps and
  computable discrete maps.
* `TauCeti.ArithmeticalPointset.isSigma_one_iff_exists_code` and
  `TauCeti.ArithmeticalPointset.isPi_one_iff_exists_code`: level-one pointsets are exactly the
  halting sets and non-halting sets of single oracle programs.
* `TauCeti.ArithmeticalPointset.isPi_one_iff_exists_computable_tree` and
  `TauCeti.ArithmeticalPointset.isPi_one_iff_exists_computablePred`: a pointset is `Π⁰₁` iff it
  holds along every finite initial segment for a computable predicate, iff its sections are the
  bodies of a computable family of descriptive trees on `ℕ`.
* `TauCeti.ArithmeticalPointset.isPi_one_prod_iff_exists_computable_tree`: the pair form coding
  two reals via `Nat.pair`.
* `TauCeti.ArithmeticalPointset.isSigma_one_unjoinFin_iff_exists_code` and
  `TauCeti.ArithmeticalPointset.isPi_one_unjoinFin_iff_exists_code`: multi-real forms via
  `TauCeti.TypeTwo.joinFin` and `TauCeti.TypeTwo.unjoinFin`.
* `TauCeti.ArithmeticalPointset.IsSigma.section_indicator`,
  `TauCeti.ArithmeticalPointset.isSigma_const_real_iff`,
  `TauCeti.ArithmeticalPointset.isPi_const_real_iff`,
  `TauCeti.ArithmeticalPointset.isDelta_const_real_iff`: agreement with
  `TauCeti.ArithmeticalHierarchy` on discrete predicates.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd edition, AMS, 2009, Chapter 3C.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single

namespace TauCeti.ArithmeticalPointset

/-! ### Uniformly computable maps -/

/-- A map `f : α × (ℕ → ℕ) → β` is uniformly computable when a single oracle program computes
`encode (f (a, x))` on input `encode a` against the oracle `(x : ℕ →. ℕ)`, for all `a` and `x`. -/
def UniformComputable {α β : Type*} [Primcodable α] [Primcodable β]
    (f : α × (ℕ → ℕ) → β) : Prop :=
  ∃ c : Code, ∀ (a : α) (x : ℕ → ℕ),
    Code.eval (x : ℕ →. ℕ) c (encode a) = Part.some (encode (f (a, x)))

section UniformComputable

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- Characterization of `UniformComputable`. -/
theorem uniformComputable_iff {f : α × (ℕ → ℕ) → β} :
    UniformComputable f ↔ ∃ c : Code, ∀ (a : α) (x : ℕ → ℕ),
      Code.eval (x : ℕ →. ℕ) c (encode a) = Part.some (encode (f (a, x))) :=
  Iff.rfl

/-- `UniformComputable` depends only on the values of the map. -/
theorem UniformComputable.of_eq {f g : α × (ℕ → ℕ) → β} (hf : UniformComputable f)
    (hfg : ∀ p, f p = g p) : UniformComputable g := by
  have : f = g := funext hfg
  exact this ▸ hf

/-- Every computable function on the discrete coordinate is uniformly computable. -/
theorem UniformComputable.of_computable {f : α → β} (hf : Computable f) :
    UniformComputable (fun p : α × (ℕ → ℕ) => f p.1) := by
  obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec (Partrec.bind_decode₂_iff.1 hf.partrec)
  exact ⟨c, fun a x => by simp [hc (x : ℕ →. ℕ)]⟩

/-- Constant maps are uniformly computable. -/
theorem UniformComputable.const (b : β) : UniformComputable (fun _ : α × (ℕ → ℕ) => b) :=
  UniformComputable.of_computable (Computable.const b)

/-- Projection to the discrete coordinate is uniformly computable. -/
theorem UniformComputable.fst : UniformComputable (fun p : α × (ℕ → ℕ) => p.1) :=
  UniformComputable.of_computable Computable.id

/-- Pairing two uniformly computable maps is uniformly computable. -/
theorem UniformComputable.pair {f : α × (ℕ → ℕ) → β} {g : α × (ℕ → ℕ) → γ}
    (hf : UniformComputable f) (hg : UniformComputable g) :
    UniformComputable (fun p => (f p, g p)) := by
  obtain ⟨cf, hcf⟩ := hf
  obtain ⟨cg, hcg⟩ := hg
  refine ⟨Code.pair cf cg, fun a x => ?_⟩
  rw [Code.eval_pair_of_left_eq_some (hcf a x), hcg a x, Part.map_some, encode_prod_val]

/-- Querying the real oracle at a uniformly computable address is uniformly computable. -/
theorem UniformComputable.apply_real {f : α × (ℕ → ℕ) → ℕ} (hf : UniformComputable f) :
    UniformComputable (fun p => p.2 (f p)) := by
  obtain ⟨cf, hcf⟩ := hf
  refine ⟨Code.comp Code.oracle cf, fun a x => ?_⟩
  rw [Code.eval_comp_oracle (hcf a x), PFun.coe_val]
  rfl

/-- Every Type-2 computable map gives a uniformly computable evaluation map. -/
theorem UniformComputable.of_type2Computable {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : TypeTwo.Type2Computable F) :
    UniformComputable (fun p : (α × ℕ) × (ℕ → ℕ) => F p.2 p.1.2) := by
  obtain ⟨cF, hcF⟩ := TypeTwo.type2Computable_iff.1 hF
  refine ⟨Code.comp cF Code.right, fun p x => ?_⟩
  rw [Code.eval_comp, Code.eval_right, encode_prod_val, Nat.unpair_pair, PFun.some_bind]
  exact hcF x p.2

/-- Postcomposing a uniformly computable map with a computable function is uniformly
computable. -/
theorem UniformComputable.comp_computable {f : α × (ℕ → ℕ) → β} {g : β → γ}
    (hg : Computable g) (hf : UniformComputable f) :
    UniformComputable (fun p => g (f p)) := by
  obtain ⟨cg, hcg⟩ := Code.exists_forall_eval_eq_of_partrec (Partrec.bind_decode₂_iff.1 hg.partrec)
  obtain ⟨cf, hcf⟩ := hf
  refine ⟨Code.comp cg cf, fun a x => ?_⟩
  rw [Code.eval_comp, hcf a x, PFun.some_bind, hcg (x : ℕ →. ℕ)]
  simp

/-- General composition of uniformly computable maps, substituting a uniformly computable family of
reals into the oracle position. -/
theorem UniformComputable.comp {f : β × (ℕ → ℕ) → α} {F : β × (ℕ → ℕ) → ℕ → ℕ}
    {g : α × (ℕ → ℕ) → γ} (hg : UniformComputable g) (hf : UniformComputable f)
    (hF : UniformComputable (fun p : (β × ℕ) × (ℕ → ℕ) => F (p.1.1, p.2) p.1.2)) :
    UniformComputable (fun p => g (f p, F p)) := by
  obtain ⟨cg, hcg⟩ := hg
  obtain ⟨cf, hcf⟩ := hf
  obtain ⟨cF, hcF⟩ := hF
  let h : ℕ → ℕ := fun m => encode (cg.subst (cF.curry m))
  have hh : Computable h :=
    (Primrec.encode.comp
      (Code.primrec₂_subst.comp (Primrec.const cg)
        (Code.primrec₂_curry.comp (Primrec.const cF) Primrec.id))).to_comp
  obtain ⟨ch, hch⟩ := Code.exists_code_of_computable hh
  refine ⟨Code.comp Code.universal (Code.pair ch cf), fun b x => ?_⟩
  have horacle : Code.eval (x : ℕ →. ℕ) (cF.curry (encode b)) = (F (b, x) : ℕ →. ℕ) := by
    funext k
    rw [Code.eval_curry, show Nat.pair (encode b) k = encode (b, k) by rw [encode_prod_val]; rfl,
      hcF (b, k) x, PFun.coe_val]
    rfl
  rw [Code.eval_comp, Code.eval_pair_of_left_eq_some (hch (x : ℕ →. ℕ) (encode b)),
    hcf b x, Part.map_some, PFun.some_bind, Code.eval_universal, ofNat_encode,
    Code.eval_subst, horacle, hcg (f (b, x)) (F (b, x))]

/-- Fixing the real argument of a uniformly computable map to the indicator of a set `Z` yields a
function computable in `Z`. -/
theorem UniformComputable.section_indicator {f : α × (ℕ → ℕ) → β}
    (hf : UniformComputable f) (Z : Set ℕ) :
    ComputableIn {Z.oracle} (fun a => f (a, Z.indicator 1)) := by
  obtain ⟨c, hc⟩ := hf
  have hrec := (Code.recursiveIn_eval Z.oracle c).comp (Primrec.encode (α := α)).computableIn
  exact hrec.of_eq fun n => by
    cases decode (α := α) n with
    | none =>
      ext y
      simp only [Bind.bind, Part.bind, Part.coe_none]
      exact ⟨fun ⟨⟨⟨h, _⟩, _⟩, _⟩ => h.elim, fun ⟨⟨h, _⟩, _⟩ => h.elim⟩
    | some a =>
      ext y
      simp [Part.coe_some, Z.oracle_eq_indicator, hc a (Z.indicator 1)]

end UniformComputable

/-! ### Arithmetical pointclasses -/

/-- Lightface `Σ⁰ₙ` pointsets on `α × (ℕ → ℕ)`: quantifier-free pointsets are decided by a
uniformly computable Boolean program, and each successor adds an existential number quantifier in
front of the complement of a predicate at the preceding level. -/
def IsSigma : (n : ℕ) → {α : Type*} → [Primcodable α] → (α × (ℕ → ℕ) → Prop) → Prop
  | 0, α, _, P => ∃ b : α × (ℕ → ℕ) → Bool, UniformComputable b ∧ ∀ p, b p = true ↔ P p
  | n + 1, α, _, P => ∃ Q : (α × ℕ) × (ℕ → ℕ) → Prop,
      IsSigma n (fun q => ¬ Q q) ∧ ∀ p, P p ↔ ∃ y : ℕ, Q ((p.1, y), p.2)

/-- Lightface `Π⁰ₙ` pointsets: the complement is `Σ⁰ₙ`. -/
def IsPi (n : ℕ) {α : Type*} [Primcodable α] (P : α × (ℕ → ℕ) → Prop) : Prop :=
  IsSigma n (fun p => ¬ P p)

/-- Lightface `Δ⁰ₙ` pointsets: both `Σ⁰ₙ` and `Π⁰ₙ`. -/
def IsDelta (n : ℕ) {α : Type*} [Primcodable α] (P : α × (ℕ → ℕ) → Prop) : Prop :=
  IsSigma n P ∧ IsPi n P

variable {n : ℕ} {α β : Type*} [Primcodable α] [Primcodable β]
  {P Q : α × (ℕ → ℕ) → Prop}

/-- `Δ⁰ₙ` membership means simultaneous `Σ⁰ₙ` and `Π⁰ₙ` membership. -/
theorem isDelta_iff : IsDelta n P ↔ IsSigma n P ∧ IsPi n P := Iff.rfl

/-- Level-zero `Σ⁰₀` pointsets are those decided by a uniformly computable Boolean program. -/
theorem isSigma_zero_iff :
    IsSigma 0 P ↔ ∃ b : α × (ℕ → ℕ) → Bool, UniformComputable b ∧ ∀ p, b p = true ↔ P p := by
  rw [IsSigma]

/-- `Σ⁰ₙ` membership depends only on the extension of the predicate. -/
theorem IsSigma.of_eq (h : IsSigma n P) (hPQ : ∀ p, P p ↔ Q p) : IsSigma n Q := by
  have : P = Q := funext fun p => propext (hPQ p)
  exact this ▸ h

/-- `Π⁰ₙ` membership depends only on the extension of the predicate. -/
theorem IsPi.of_eq (h : IsPi n P) (hPQ : ∀ p, P p ↔ Q p) : IsPi n Q :=
  IsSigma.of_eq h fun p => (hPQ p).not

/-- `Δ⁰ₙ` membership depends only on the extension of the predicate. -/
theorem IsDelta.of_eq (h : IsDelta n P) (hPQ : ∀ p, P p ↔ Q p) : IsDelta n Q :=
  ⟨h.1.of_eq hPQ, h.2.of_eq hPQ⟩

/-- Complementation exchanges `Π⁰ₙ` and `Σ⁰ₙ`. -/
@[simp]
theorem isPi_not_iff : IsPi n (fun p => ¬ P p) ↔ IsSigma n P := by
  simp [IsPi]

/-- Complementation exchanges `Σ⁰ₙ` and `Π⁰ₙ`. -/
@[simp]
theorem isSigma_not_iff : IsSigma n (fun p => ¬ P p) ↔ IsPi n P := Iff.rfl

/-- Complementation preserves `Δ⁰ₙ`. -/
@[simp]
theorem isDelta_not_iff : IsDelta n (fun p => ¬ P p) ↔ IsDelta n P := by
  simp [IsDelta, and_comm]

/-- A `Σ⁰ₙ₊₁` pointset is an existential number projection of a `Π⁰ₙ` pointset. -/
theorem isSigma_succ_iff : IsSigma (n + 1) P ↔
    ∃ R : (α × ℕ) × (ℕ → ℕ) → Prop, IsPi n R ∧ ∀ p, P p ↔ ∃ y : ℕ, R ((p.1, y), p.2) := by
  rw [IsSigma]; rfl

/-- A `Π⁰ₙ₊₁` pointset is a universal number projection of a `Σ⁰ₙ` pointset. -/
theorem isPi_succ_iff : IsPi (n + 1) P ↔
    ∃ R : (α × ℕ) × (ℕ → ℕ) → Prop, IsSigma n R ∧ ∀ p, P p ↔ ∀ y : ℕ, R ((p.1, y), p.2) := by
  classical
  rw [IsPi, isSigma_succ_iff]
  constructor
  · rintro ⟨R, hR, heq⟩
    exact ⟨fun q => ¬ R q, hR, fun p => by simpa using (heq p).not⟩
  · rintro ⟨R, hR, heq⟩
    exact ⟨fun q => ¬ R q, isPi_not_iff.2 hR, fun p => by simp [heq p]⟩

/-- At level zero complementation preserves `Σ⁰₀`. -/
@[simp]
theorem isPi_zero_iff : IsPi 0 P ↔ IsSigma 0 P := by
  classical
  have hnot {R : α × (ℕ → ℕ) → Prop} (h : IsSigma 0 R) : IsSigma 0 (fun p => ¬ R p) := by
    obtain ⟨b, hb, heq⟩ := h
    exact ⟨fun p => !b p, hb.comp_computable Primrec.not.to_comp, fun p => by simp [← heq p]⟩
  exact ⟨fun h => (hnot h).of_eq (by simp), hnot⟩

/-- The level-zero intersection class coincides with `Σ⁰₀`. -/
@[simp]
theorem isDelta_zero_iff : IsDelta 0 P ↔ IsSigma 0 P := by
  simp [IsDelta]

/-- At level one there is a single existential number quantifier over a uniformly computable
Boolean matrix. -/
theorem isSigma_one_iff : IsSigma 1 P ↔
    ∃ b : (α × ℕ) × (ℕ → ℕ) → Bool, UniformComputable b ∧
      ∀ p, P p ↔ ∃ y : ℕ, b ((p.1, y), p.2) = true := by
  rw [isSigma_succ_iff]
  constructor
  · rintro ⟨R, hR, heq⟩
    obtain ⟨b, hb, hdec⟩ := isPi_zero_iff.1 hR
    exact ⟨b, hb, fun p => (heq p).trans (exists_congr fun y => (hdec ((p.1, y), p.2)).symm)⟩
  · rintro ⟨b, hb, heq⟩
    exact ⟨fun q => b q = true, isPi_zero_iff.2 ⟨b, hb, fun _ => Iff.rfl⟩, heq⟩

/-- Quantifier-free pointsets are `Σ⁰₁` by adding a dummy number variable. -/
theorem IsSigma.one_of_zero (h : IsSigma 0 P) : IsSigma 1 P := by
  obtain ⟨b, hb, heq⟩ := h
  refine isSigma_one_iff.2 ⟨fun q => b (q.1.1, q.2), ?_, fun p => by simpa using (heq p).symm⟩
  exact hb.comp (UniformComputable.fst.comp_computable Computable.fst)
    (UniformComputable.apply_real (UniformComputable.fst.comp_computable Computable.snd))

/-! ### Closure under uniformly computable substitution -/

/-- `Σ⁰ₙ` is closed under uniformly computable substitution in both coordinates. -/
theorem IsSigma.preimage (h : IsSigma n P) {f : β × (ℕ → ℕ) → α} {F : β × (ℕ → ℕ) → ℕ → ℕ}
    (hf : UniformComputable f)
    (hF : UniformComputable (fun p : (β × ℕ) × (ℕ → ℕ) => F (p.1.1, p.2) p.1.2)) :
    IsSigma n (fun p => P (f p, F p)) := by
  induction n generalizing α β with
  | zero =>
    obtain ⟨b, hb, heq⟩ := h
    exact ⟨fun p => b (f p, F p), hb.comp hf hF, fun p => heq (f p, F p)⟩
  | succ n ih =>
    obtain ⟨R, hR, heq⟩ := h
    let f' : (β × ℕ) × (ℕ → ℕ) → α × ℕ := fun q => (f (q.1.1, q.2), q.1.2)
    have hf1 : UniformComputable (fun q : (β × ℕ) × (ℕ → ℕ) => f (q.1.1, q.2)) :=
      hf.comp (UniformComputable.fst.comp_computable Computable.fst)
        (UniformComputable.apply_real (UniformComputable.fst.comp_computable Computable.snd))
    have hf' : UniformComputable f' :=
      hf1.pair (UniformComputable.fst.comp_computable Computable.snd)
    have hF' : UniformComputable
        (fun q : ((β × ℕ) × ℕ) × (ℕ → ℕ) => F (q.1.1.1, q.2) q.1.2) :=
      hF.comp ((UniformComputable.fst.comp_computable (Computable.fst.comp Computable.fst)).pair
        (UniformComputable.fst.comp_computable Computable.snd))
        (UniformComputable.apply_real (UniformComputable.fst.comp_computable Computable.snd))
    refine ⟨fun q => R (f' q, F (q.1.1, q.2)), ih hR hf' hF', fun p => heq (f p, F p)⟩

/-- `Π⁰ₙ` is closed under uniformly computable substitution in both coordinates. -/
theorem IsPi.preimage (h : IsPi n P) {f : β × (ℕ → ℕ) → α} {F : β × (ℕ → ℕ) → ℕ → ℕ}
    (hf : UniformComputable f)
    (hF : UniformComputable (fun p : (β × ℕ) × (ℕ → ℕ) => F (p.1.1, p.2) p.1.2)) :
    IsPi n (fun p => P (f p, F p)) :=
  IsSigma.preimage h hf hF

/-- `Δ⁰ₙ` is closed under uniformly computable substitution in both coordinates. -/
theorem IsDelta.preimage (h : IsDelta n P) {f : β × (ℕ → ℕ) → α} {F : β × (ℕ → ℕ) → ℕ → ℕ}
    (hf : UniformComputable f)
    (hF : UniformComputable (fun p : (β × ℕ) × (ℕ → ℕ) => F (p.1.1, p.2) p.1.2)) :
    IsDelta n (fun p => P (f p, F p)) :=
  ⟨h.1.preimage hf hF, h.2.preimage hf hF⟩

/-- `Σ⁰ₙ` is closed under substitution by a computable discrete map and a Type-2 computable map. -/
theorem IsSigma.preimage_computable_type2 (h : IsSigma n P) {f : β → α}
    {F : (ℕ → ℕ) → ℕ → ℕ} (hf : Computable f) (hF : TypeTwo.Type2Computable F) :
    IsSigma n (fun p => P (f p.1, F p.2)) :=
  h.preimage (UniformComputable.of_computable hf) (UniformComputable.of_type2Computable hF)

/-- `Π⁰ₙ` is closed under substitution by a computable discrete map and a Type-2 computable map. -/
theorem IsPi.preimage_computable_type2 (h : IsPi n P) {f : β → α}
    {F : (ℕ → ℕ) → ℕ → ℕ} (hf : Computable f) (hF : TypeTwo.Type2Computable F) :
    IsPi n (fun p => P (f p.1, F p.2)) :=
  IsSigma.preimage_computable_type2 h hf hF

/-- `Δ⁰ₙ` is closed under substitution by a computable discrete map and a Type-2 computable map. -/
theorem IsDelta.preimage_computable_type2 (h : IsDelta n P) {f : β → α}
    {F : (ℕ → ℕ) → ℕ → ℕ} (hf : Computable f) (hF : TypeTwo.Type2Computable F) :
    IsDelta n (fun p => P (f p.1, F p.2)) :=
  ⟨h.1.preimage_computable_type2 hf hF, h.2.preimage_computable_type2 hf hF⟩

/-- `Σ⁰ₙ` is closed under computable changes of the discrete coordinate. -/
theorem IsSigma.preimage_fst (h : IsSigma n P) {f : β → α} (hf : Computable f) :
    IsSigma n (fun p => P (f p.1, p.2)) :=
  h.preimage_computable_type2 hf TypeTwo.type2Computable_id

/-- `Π⁰ₙ` is closed under computable changes of the discrete coordinate. -/
theorem IsPi.preimage_fst (h : IsPi n P) {f : β → α} (hf : Computable f) :
    IsPi n (fun p => P (f p.1, p.2)) :=
  IsSigma.preimage_fst h hf

/-- `Δ⁰ₙ` is closed under computable changes of the discrete coordinate. -/
theorem IsDelta.preimage_fst (h : IsDelta n P) {f : β → α} (hf : Computable f) :
    IsDelta n (fun p => P (f p.1, p.2)) :=
  ⟨h.1.preimage_fst hf, h.2.preimage_fst hf⟩

/-- `Σ⁰ₙ` is closed under Type-2 computable changes of the real coordinate. -/
theorem IsSigma.preimage_snd (h : IsSigma n P) {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : TypeTwo.Type2Computable F) : IsSigma n (fun p => P (p.1, F p.2)) :=
  h.preimage_computable_type2 Computable.id hF

/-- `Π⁰ₙ` is closed under Type-2 computable changes of the real coordinate. -/
theorem IsPi.preimage_snd (h : IsPi n P) {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : TypeTwo.Type2Computable F) : IsPi n (fun p => P (p.1, F p.2)) :=
  IsSigma.preimage_snd h hF

/-- `Δ⁰ₙ` is closed under Type-2 computable changes of the real coordinate. -/
theorem IsDelta.preimage_snd (h : IsDelta n P) {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : TypeTwo.Type2Computable F) : IsDelta n (fun p => P (p.1, F p.2)) :=
  ⟨h.1.preimage_snd hF, h.2.preimage_snd hF⟩

/-! ### Level-one characterizations: halting, bounded evaluation, and trees -/

private theorem initialSegment_eq_range_map (x : ℕ → ℕ) (k : ℕ) :
    Descriptive.Tree.initialSegment x k = (List.range k).map x :=
  List.ext_getElem (by simp) fun i _ _ => by simp

private theorem exists_code_of_isSigma_one (h : IsSigma 1 P) :
    ∃ c : Code, ∀ (a : α) (x : ℕ → ℕ),
      P (a, x) ↔ (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom := by
  obtain ⟨b, ⟨cb, hcb⟩, heq⟩ := isSigma_one_iff.1 h
  refine ⟨Code.comp (Code.rfind' (Code.boolNot cb)) (Code.pair (Code.pair Code.left Code.right)
    Code.zero), fun a x => ?_⟩
  rw [heq (a, x), Code.eval_comp, Code.eval_pair_left_right_zero, PFun.some_bind,
    Code.eval_rfind']
  have hneg : ∀ y : ℕ, Code.eval (x : ℕ →. ℕ) (Code.boolNot cb) (Nat.pair (encode a) y) =
      Part.some (encode (!b ((a, y), x))) := fun y =>
    Code.eval_boolNot (x : ℕ →. ℕ) cb (Nat.pair (encode a) y) (b ((a, y), x))
      (by
        rw [show Nat.pair (encode a) y = encode (a, y) by rw [encode_prod_val]; rfl,
          hcb (a, y) x]
        exact Part.mem_some _)
  simp only [Nat.add_zero, hneg, Part.dom_iff_mem, Part.mem_map_iff]
  constructor
  · rintro ⟨y, hy⟩
    classical
    let p : ℕ → Prop := fun m => b ((a, m), x) = true
    have hp : ∃ m, p m := ⟨y, hy⟩
    refine ⟨Nat.find hp, Nat.find hp, Nat.mem_rfind.2 ⟨?_, fun {i} hi => ?_⟩, rfl⟩
    · simp [show b ((a, Nat.find hp), x) = true from Nat.find_spec hp]
    · have hm : b ((a, i), x) ≠ true := Nat.find_min hp hi
      cases hb : b ((a, i), x) <;> simp_all
  · rintro ⟨_, y, hy, -⟩
    have hspec := (Nat.mem_rfind.1 hy).1
    cases hb : b ((a, y), x) with
    | true => exact ⟨y, hb⟩
    | false => simp [hb] at hspec

private theorem isSigma_one_of_exists_code
    (h : ∃ c : Code, ∀ (a : α) (x : ℕ → ℕ),
      P (a, x) ↔ (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom) : IsSigma 1 P := by
  obtain ⟨c, hc⟩ := h
  have hg : Primrec fun q : ℕ × ℕ × List ℕ =>
      encode (Code.evaln (fun z => q.2.2[z]?) q.2.1 c q.1).isSome :=
    Primrec.encode.comp <| Primrec.option_isSome.comp <|
      Code.primrec_evaln_list.comp <|
        (Primrec.snd.comp Primrec.snd).pair <|
          (Primrec.fst.comp Primrec.snd).pair <| (Primrec.const c).pair Primrec.fst
  obtain ⟨t, ht⟩ := Code.exists_code_answers_apply hg
  let b : (α × ℕ) × (ℕ → ℕ) → Bool := fun q =>
    (Code.evaln (fun z => ((List.range q.1.2).map q.2)[z]?) q.1.2 c (encode q.1.1)).isSome
  refine isSigma_one_iff.2 ⟨b, ⟨t, fun p x => ?_⟩, fun p => ?_⟩
  · rw [encode_prod_val]
    exact ht x (encode p.1) p.2
  · rw [hc p.1 p.2, Part.dom_iff_mem]
    constructor
    · rintro ⟨_, hm⟩
      obtain ⟨k, d, hd, -⟩ := Code.mem_eval_iff_exists_evaln_range_map.1 hm
      refine ⟨k, ?_⟩
      dsimp only [b]
      rw [hd]
      rfl
    · rintro ⟨k, hk⟩
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hk
      exact ⟨d.output, Code.mem_eval_iff_exists_evaln_range_map.2 ⟨k, d, hd, rfl⟩⟩

/-- A pointset is `Σ⁰₁` if and only if it is the halting set of a single oracle program on
encoded discrete inputs against the real oracle. -/
theorem isSigma_one_iff_exists_code : IsSigma 1 P ↔
    ∃ c : Code, ∀ (a : α) (x : ℕ → ℕ),
      P (a, x) ↔ (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom :=
  ⟨exists_code_of_isSigma_one, isSigma_one_of_exists_code⟩

/-- A pointset is `Π⁰₁` if and only if it is the non-halting set of a single oracle program on
encoded discrete inputs against the real oracle. -/
theorem isPi_one_iff_exists_code : IsPi 1 P ↔
    ∃ c : Code, ∀ (a : α) (x : ℕ → ℕ),
      P (a, x) ↔ ¬ (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom := by
  rw [IsPi, isSigma_one_iff_exists_code]
  exact exists_congr fun c => forall₂_congr fun _ _ => not_iff_comm.trans (by tauto)

private theorem prefix_closed_halting_tree (c : Code) (a : α) :
    ∀ ⦃l : List ℕ⦄ ⦃v : ℕ⦄,
      Code.evaln (fun z => (l ++ [v])[z]?) (l ++ [v]).length c (encode a) = none →
      Code.evaln (fun z => l[z]?) l.length c (encode a) = none := by
  intro l v h
  cases hl : Code.evaln (fun z => l[z]?) l.length c (encode a) with
  | none => rfl
  | some d =>
    have huse : d.use ≤ l.length := Code.evaln_use_le hl
    have heq : Set.EqOn (fun z => l[z]?) (fun z => (l ++ [v])[z]?) (Set.Iio d.use) := fun z hz => by
      have hzl : z < l.length := lt_of_lt_of_le (Set.mem_Iio.1 hz) huse
      simp [List.getElem?_append_left hzl]
    have hmono := Code.evaln_mono (k₂ := (l ++ [v]).length) (by simp)
      (Code.evaln_eq_some_of_eqOn hl heq)
    rw [h] at hmono
    cases hmono

private theorem isPi_one_of_exists_computablePred
    (h : ∃ R : α × List ℕ → Prop, ComputablePred R ∧
      ∀ a x, P (a, x) ↔ ∀ k, R (a, Descriptive.Tree.initialSegment x k)) : IsPi 1 P := by
  obtain ⟨R, hR, heq⟩ := h
  obtain ⟨b, hb, hbeq⟩ := ComputablePred.computable_iff.1 hR
  obtain ⟨t, ht⟩ := Code.exists_code_answers_apply (g := fun q : ℕ × ℕ × List ℕ => encode q.2.2)
    (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))
  have hpref : UniformComputable
      (fun q : (α × ℕ) × (ℕ → ℕ) => Descriptive.Tree.initialSegment q.2 q.1.2) :=
    ⟨Code.comp t (Code.pair Code.zero Code.right), fun p x => by
      rw [Code.eval_comp, Code.eval_pair_of_left_eq_some (Code.eval_zero (encode p)),
        Code.eval_right, encode_prod_val, Nat.unpair_pair, Part.map_some, PFun.some_bind,
        show encode p.2 = p.2 from rfl, ht x 0 p.2]
      dsimp only
      rw [initialSegment_eq_range_map]⟩
  have hpair : UniformComputable
      (fun q : (α × ℕ) × (ℕ → ℕ) => (q.1.1, Descriptive.Tree.initialSegment q.2 q.1.2)) :=
    (UniformComputable.of_computable Computable.fst).pair hpref
  refine isPi_succ_iff.2 ⟨fun q => R (q.1.1, Descriptive.Tree.initialSegment q.2 q.1.2),
    ?_, fun p => heq p.1 p.2⟩
  exact ⟨fun q => b (q.1.1, Descriptive.Tree.initialSegment q.2 q.1.2),
    hpair.comp_computable hb, fun q => by dsimp only; rw [congrFun hbeq _]⟩

private theorem exists_computable_tree_of_isPi_one (h : IsPi 1 P) :
    ∃ T : α → Descriptive.tree ℕ,
      ComputablePred (fun p : α × List ℕ => p.2 ∈ T p.1) ∧
      ∀ (a : α) (x : ℕ → ℕ), P (a, x) ↔ x ∈ Descriptive.Tree.body (T a) := by
  obtain ⟨c, hc⟩ := isPi_one_iff_exists_code.1 h
  let T : α → Descriptive.tree ℕ := fun a =>
    ⟨{l | Code.evaln (fun z => l[z]?) l.length c (encode a) = none}, prefix_closed_halting_tree c a⟩
  have hmem : ∀ a l, l ∈ T a ↔ Code.evaln (fun z => l[z]?) l.length c (encode a) = none :=
    fun _ _ => Iff.rfl
  have hcomp : Computable fun p : α × List ℕ =>
      !(Code.evaln (fun z => p.2[z]?) p.2.length c (encode p.1)).isSome :=
    (Primrec.not.comp <| Primrec.option_isSome.comp <| Code.primrec_evaln_list.comp <|
      Primrec.snd.pair <| (Primrec.list_length.comp Primrec.snd).pair <|
        (Primrec.const c).pair (Primrec.encode.comp Primrec.fst)).to_comp
  refine ⟨T, ComputablePred.computable_iff.2 ⟨_, hcomp, funext fun p => propext <| by
    simp only [Bool.not_eq_true', Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, hmem]⟩,
    fun a x => ?_⟩
  rw [hc a x, Part.dom_iff_mem, Descriptive.Tree.mem_body]
  constructor
  · intro hn k
    rw [hmem, initialSegment_eq_range_map, List.length_map, List.length_range]
    cases hd : Code.evaln (fun z => ((List.range k).map x)[z]?) k c (encode a) with
    | none => rfl
    | some d =>
      exact (hn ⟨d.output, Code.mem_eval_iff_exists_evaln_range_map.2 ⟨k, d, hd, rfl⟩⟩).elim
  · rintro hb ⟨_, hm⟩
    obtain ⟨k, d, hd, -⟩ := Code.mem_eval_iff_exists_evaln_range_map.1 hm
    have hk := hb k
    rw [hmem, initialSegment_eq_range_map, List.length_map, List.length_range, hd] at hk
    cases hk

/-- A pointset is `Π⁰₁` if and only if its sections are the bodies of a computable family of
descriptive trees on `ℕ`. -/
theorem isPi_one_iff_exists_computable_tree : IsPi 1 P ↔
    ∃ T : α → Descriptive.tree ℕ,
      ComputablePred (fun p : α × List ℕ => p.2 ∈ T p.1) ∧
      ∀ (a : α) (x : ℕ → ℕ), P (a, x) ↔ x ∈ Descriptive.Tree.body (T a) :=
  ⟨exists_computable_tree_of_isPi_one, fun ⟨T, hT, heq⟩ =>
    isPi_one_of_exists_computablePred ⟨fun p => p.2 ∈ T p.1, hT,
      fun a x => (heq a x).trans Descriptive.Tree.mem_body⟩⟩

/-- A pointset is `Π⁰₁` if and only if it holds along all finite initial segments of the real for
some computable predicate on finite sequences. -/
theorem isPi_one_iff_exists_computablePred : IsPi 1 P ↔
    ∃ R : α × List ℕ → Prop, ComputablePred R ∧
      ∀ (a : α) (x : ℕ → ℕ), P (a, x) ↔ ∀ k, R (a, Descriptive.Tree.initialSegment x k) :=
  ⟨fun h => let ⟨T, hT, heq⟩ := exists_computable_tree_of_isPi_one h
    ⟨fun p => p.2 ∈ T p.1, hT, fun a x => (heq a x).trans Descriptive.Tree.mem_body⟩,
    isPi_one_of_exists_computablePred⟩

/-- A pointset is `Σ⁰₁` if and only if some finite initial segment of the real satisfies a
computable predicate. -/
theorem isSigma_one_iff_exists_computablePred : IsSigma 1 P ↔
    ∃ R : α × List ℕ → Prop, ComputablePred R ∧
      ∀ (a : α) (x : ℕ → ℕ), P (a, x) ↔ ∃ k, R (a, Descriptive.Tree.initialSegment x k) := by
  rw [← isPi_not_iff, isPi_one_iff_exists_computablePred]
  constructor
  · rintro ⟨R, hR, heq⟩
    exact ⟨fun p => ¬ R p, hR.not, fun a x => by simpa using (heq a x).not⟩
  · rintro ⟨R, hR, heq⟩
    exact ⟨fun p => ¬ R p, hR.not, fun a x => by simp [heq a x]⟩

/-- Pair form of the tree characterization: coding two reals `(x, y)` via `Nat.pair`, a `Π⁰₁`
pointset consists of the pairs whose coordinatewise pairing lies in the body of a computable
family of descriptive trees on `ℕ`. -/
theorem isPi_one_prod_iff_exists_computable_tree {R : α × (ℕ → ℕ) × (ℕ → ℕ) → Prop} :
    IsPi 1 (fun q : α × (ℕ → ℕ) => R (q.1, fun i => q.2 (2 * i), fun i => q.2 (2 * i + 1))) ↔
      ∃ T : α → Descriptive.tree ℕ,
        ComputablePred (fun p : α × List ℕ => p.2 ∈ T p.1) ∧
        ∀ (a : α) (x y : ℕ → ℕ),
          R (a, x, y) ↔ (fun i => Nat.pair (x i) (y i)) ∈ Descriptive.Tree.body (T a) := by
  have heq : IsPi 1 (fun q : α × (ℕ → ℕ) =>
        R (q.1, fun i => q.2 (2 * i), fun i => q.2 (2 * i + 1))) ↔
      IsPi 1 (fun q : α × (ℕ → ℕ) => R (q.1, fun i => (q.2 i).unpair.1,
        fun i => (q.2 i).unpair.2)) := by
    constructor
    · intro h
      exact (h.preimage_snd TypeTwo.type2Computable_join_unpair).of_eq fun q => by
        simp [TypeTwo.join_two_mul, TypeTwo.join_two_mul_add_one]
    · intro h
      exact (h.preimage_snd TypeTwo.type2Computable_pair_even_odd).of_eq fun q => by
        simp
  rw [heq, isPi_one_iff_exists_computable_tree]
  refine exists_congr fun T => and_congr_right fun _ => ?_
  constructor
  · intro h a x y
    simpa using h a (fun i => Nat.pair (x i) (y i))
  · intro h a w
    simpa using h a (fun i => (w i).unpair.1) (fun i => (w i).unpair.2)

/-- Multi-real form of `isSigma_one_iff_exists_code`, joining `m` reals via
`TauCeti.TypeTwo.joinFin`. -/
theorem isSigma_one_unjoinFin_iff_exists_code {m : ℕ} {R : α × (Fin m → ℕ → ℕ) → Prop} :
    IsSigma 1 (fun q : α × (ℕ → ℕ) => R (q.1, TypeTwo.unjoinFin m q.2)) ↔
      ∃ c : Code, ∀ (a : α) (xs : Fin m → ℕ → ℕ),
        R (a, xs) ↔ (Code.eval (TypeTwo.joinFin xs : ℕ →. ℕ) c (encode a)).Dom := by
  rw [isSigma_one_iff_exists_code]
  cases m with
  | zero =>
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, fun a xs => ?_⟩
      have hsub : xs = Fin.elim0 := Subsingleton.elim _ _
      simpa [hsub] using hc a (fun _ => 0)
    · rintro ⟨c, hc⟩
      refine ⟨c.subst Code.zero, fun a x => ?_⟩
      have hz : Code.eval (x : ℕ →. ℕ) Code.zero = ((fun _ => 0 : ℕ → ℕ) : ℕ →. ℕ) :=
        funext fun _ => by simp [PFun.coe_val]
      rw [Code.eval_subst, hz, TypeTwo.unjoinFin_zero]
      simpa [TypeTwo.joinFin_zero] using hc a Fin.elim0
  | succ m =>
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, fun a xs => by simpa using hc a (TypeTwo.joinFin xs)⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, fun a x => by
        simpa [TypeTwo.joinFin_unjoinFin (Nat.succ_pos m)] using hc a (TypeTwo.unjoinFin (m + 1) x)⟩

/-- Multi-real form of `isPi_one_iff_exists_code`, joining `m` reals via
`TauCeti.TypeTwo.joinFin`. -/
theorem isPi_one_unjoinFin_iff_exists_code {m : ℕ} {R : α × (Fin m → ℕ → ℕ) → Prop} :
    IsPi 1 (fun q : α × (ℕ → ℕ) => R (q.1, TypeTwo.unjoinFin m q.2)) ↔
      ∃ c : Code, ∀ (a : α) (xs : Fin m → ℕ → ℕ),
        R (a, xs) ↔ ¬ (Code.eval (TypeTwo.joinFin xs : ℕ →. ℕ) c (encode a)).Dom := by
  simpa only [IsPi] using
    (isSigma_one_unjoinFin_iff_exists_code (R := fun p => ¬ R p)).trans
      (exists_congr fun _ => forall₂_congr fun _ _ => not_iff_comm.trans (by tauto))

/-! ### Agreement with `TauCeti.ArithmeticalHierarchy` -/

/-- Fixing the real argument to the indicator of `Z` sends `Σ⁰ₙ` pointsets to
`TauCeti.ArithmeticalHierarchy.IsSigma Z n`. -/
theorem IsSigma.section_indicator (h : IsSigma n P) (Z : Set ℕ) :
    TauCeti.ArithmeticalHierarchy.IsSigma Z n (fun a => P (a, Z.indicator 1)) := by
  induction n generalizing α with
  | zero =>
    obtain ⟨b, hb, heq⟩ := isSigma_zero_iff.1 h
    exact TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.2
      ⟨fun a => b (a, Z.indicator 1), hb.section_indicator Z, fun a => heq (a, Z.indicator 1)⟩
  | succ n ih =>
    obtain ⟨R, hR, heq⟩ := isSigma_succ_iff.1 h
    refine TauCeti.ArithmeticalHierarchy.isSigma_succ_iff.2
      ⟨fun q => R (q, Z.indicator 1), ?_, fun a => heq (a, Z.indicator 1)⟩
    exact TauCeti.ArithmeticalHierarchy.isSigma_not_iff.1 (ih (isSigma_not_iff.2 hR))

/-- Fixing the real argument to the indicator of `Z` sends `Π⁰ₙ` pointsets to
`TauCeti.ArithmeticalHierarchy.IsPi Z n`. -/
theorem IsPi.section_indicator (h : IsPi n P) (Z : Set ℕ) :
    TauCeti.ArithmeticalHierarchy.IsPi Z n (fun a => P (a, Z.indicator 1)) :=
  TauCeti.ArithmeticalHierarchy.isSigma_not_iff.1 (IsSigma.section_indicator h Z)

/-- Fixing the real argument to the indicator of `Z` sends `Δ⁰ₙ` pointsets to
`TauCeti.ArithmeticalHierarchy.IsDelta Z n`. -/
theorem IsDelta.section_indicator (h : IsDelta n P) (Z : Set ℕ) :
    TauCeti.ArithmeticalHierarchy.IsDelta Z n (fun a => P (a, Z.indicator 1)) :=
  TauCeti.ArithmeticalHierarchy.isDelta_iff.2
    ⟨h.1.section_indicator Z, h.2.section_indicator Z⟩

/-- On predicates ignoring the real coordinate, `Σ⁰ₙ` agrees with
`TauCeti.ArithmeticalHierarchy.IsSigma ∅ n`. -/
theorem isSigma_const_real_iff {p : α → Prop} :
    IsSigma n (fun q : α × (ℕ → ℕ) => p q.1) ↔
      TauCeti.ArithmeticalHierarchy.IsSigma ∅ n p := by
  constructor
  · intro h
    exact h.section_indicator ∅
  · induction n generalizing α with
    | zero =>
      intro h
      obtain ⟨b, hb, heq⟩ := ComputablePred.computable_iff.1
        (TauCeti.ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.1 h)
      exact isSigma_zero_iff.2
        ⟨fun q => b q.1, UniformComputable.of_computable hb, fun q => by
          rw [congrFun heq q.1]⟩
    | succ n ih =>
      intro h
      obtain ⟨r, hr, heq⟩ := TauCeti.ArithmeticalHierarchy.isSigma_succ_iff.1 h
      refine isSigma_succ_iff.2 ⟨fun q => r q.1, ?_, fun q => heq q.1⟩
      exact isSigma_not_iff.1 (ih (TauCeti.ArithmeticalHierarchy.isSigma_not_iff.2 hr))

/-- On predicates ignoring the real coordinate, `Π⁰ₙ` agrees with
`TauCeti.ArithmeticalHierarchy.IsPi ∅ n`. -/
theorem isPi_const_real_iff {p : α → Prop} :
    IsPi n (fun q : α × (ℕ → ℕ) => p q.1) ↔
      TauCeti.ArithmeticalHierarchy.IsPi ∅ n p :=
  (isSigma_const_real_iff (p := fun a => ¬ p a)).trans
    TauCeti.ArithmeticalHierarchy.isSigma_not_iff

/-- On predicates ignoring the real coordinate, `Δ⁰ₙ` agrees with
`TauCeti.ArithmeticalHierarchy.IsDelta ∅ n`. -/
theorem isDelta_const_real_iff {p : α → Prop} :
    IsDelta n (fun q : α × (ℕ → ℕ) => p q.1) ↔
      TauCeti.ArithmeticalHierarchy.IsDelta ∅ n p :=
  (isDelta_iff (P := fun q : α × (ℕ → ℕ) => p q.1)).trans <|
    (and_congr isSigma_const_real_iff isPi_const_real_iff).trans
      TauCeti.ArithmeticalHierarchy.isDelta_iff.symm

/-- On zero-real pointsets, `Σ⁰ₙ` agrees with `TauCeti.ArithmeticalHierarchy.IsSigma ∅ n`. -/
theorem isSigma_unjoinFin_zero_iff {R : α × (Fin 0 → ℕ → ℕ) → Prop} :
    IsSigma n (fun q : α × (ℕ → ℕ) => R (q.1, TypeTwo.unjoinFin 0 q.2)) ↔
      TauCeti.ArithmeticalHierarchy.IsSigma ∅ n (fun a => R (a, Fin.elim0)) := by
  simpa only [TypeTwo.unjoinFin_zero] using
    (isSigma_const_real_iff (n := n) (p := fun a => R (a, Fin.elim0)))

/-- On zero-real pointsets, `Π⁰ₙ` agrees with `TauCeti.ArithmeticalHierarchy.IsPi ∅ n`. -/
theorem isPi_unjoinFin_zero_iff {R : α × (Fin 0 → ℕ → ℕ) → Prop} :
    IsPi n (fun q : α × (ℕ → ℕ) => R (q.1, TypeTwo.unjoinFin 0 q.2)) ↔
      TauCeti.ArithmeticalHierarchy.IsPi ∅ n (fun a => R (a, Fin.elim0)) := by
  simpa only [TypeTwo.unjoinFin_zero] using
    (isPi_const_real_iff (n := n) (p := fun a => R (a, Fin.elim0)))

end TauCeti.ArithmeticalPointset
