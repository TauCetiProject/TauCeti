/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.RecursiveIn
import Mathlib.Order.Part
public import TauCeti.Computability.Partrec.Search

/-!
# Closure properties of oracle-relative computability

Mathlib's `Nat.RecursiveIn O` is the inductive closure of the basic functions and the oracles in
`O` under pairing, composition, primitive recursion and unbounded search starting at zero. This file
derives further closure properties from those constructors:

* `Nat.RecursiveIn.comp_primrec`, `Nat.RecursiveIn.map_primrec`: composition with a primitive
  recursive function on either side;
* `Nat.RecursiveIn.rfind'`: unbounded search starting at a given value, the oracle-relative form of
  `Nat.Partrec.rfind'`;
* `Nat.RecursiveIn.cond`: a conditional with a guard computable in `O`, which evaluates only the
  selected branch;
* `Nat.RecursiveIn.exists_recursiveIn_ge`: **oracle extension**: if every oracle in `O` is extended
  pointwise by an oracle in `O'`, in the order of `Part`, every function recursive in `O` is
  extended pointwise by a function recursive in `O'`.

The search `rfind'` is the closure property needed to evaluate the search instruction of a code,
whose search starts at the second component of its input rather than at zero. The conditional is
needed to combine two reductions according to a decidable property of the input, as in the Turing
join of two oracles.

Mathlib's `ComputableIn₂` expresses computability of binary total functions in terms of
encodings; `ComputableIn₂.iff_nat` restates it for functions on `ℕ` as a `Nat.RecursiveIn`
statement on codes `Nat.pair a b` of pairs. Total oracle-computable functions are closed under
composition, pairing, primitive recursion, conditionals (`ComputableIn.cond`, `ComputableIn.ite`),
forming finite initial segments of a sequence, and total unbounded search (`ComputableIn.find`),
derived from partial Boolean search (`RecursiveIn.rfind`); unbounded option search over a binary
oracle-computable sequence (`RecursiveIn.rfindOpt`), unbounded option search over a `Primcodable`
witness type (`RecursiveIn.encodable_rfindOpt`), and partial primitive recursion
(`RecursiveIn.nat_rec`) are recursive in the same oracle, and partial oracle-recursive functions
are closed under precomposition with total oracle-computable functions (`RecursiveIn.comp`),
monadic bind (`RecursiveIn.bind`), and encoding outputs (`RecursiveIn.map_encode_iff`). Empty and
constant oracle sets reduce `RecursiveIn` and `ComputableIn` to `Partrec` and `Computable`.
These closure proofs adapt Mathlib's `Computable.comp`, `Computable.pair`, `Computable.nat_rec`,
`Partrec.comp`, `Partrec.bind`, `Partrec.map_encode_iff`, `Partrec.nat_rec`, `Partrec.rfind`, and
`Partrec.rfindOpt` in `Mathlib.Computability.Partrec`, and `Computable.find` in
`Mathlib.Computability.RE`, to `Nat.RecursiveIn`.
-/

public section

namespace Nat.RecursiveIn

variable {O : Set (ℕ →. ℕ)} {f : ℕ →. ℕ}

/-- Precomposition with a primitive recursive function preserves recursiveness in `O`. -/
theorem comp_primrec {g : ℕ → ℕ} (hf : Nat.RecursiveIn O f) (hg : Nat.Primrec g) :
    Nat.RecursiveIn O fun n => f (g n) :=
  (hf.comp hg.recursiveIn).of_eq fun _ => Part.bind_some _ _

/-- Postcomposition with a primitive recursive function preserves recursiveness in `O`. -/
theorem map_primrec {g : ℕ → ℕ} (hf : Nat.RecursiveIn O f) (hg : Nat.Primrec g) :
    Nat.RecursiveIn O fun n => (f n).map g :=
  (hg.recursiveIn.comp hf).of_eq fun n => by simp [Part.bind_some_eq_map]

/-- **Search from a given start.** If `f` is recursive in `O`, so is the function sending
`Nat.pair a m` to the least `n ≥ m` with `f (Nat.pair a n) = 0`, provided `f (Nat.pair a k)` is
defined for every `k` from `m` to `n`. This is the oracle-relative form of `Nat.Partrec.rfind'`. -/
theorem rfind' (hf : Nat.RecursiveIn O f) :
    Nat.RecursiveIn O
      (Nat.unpaired fun a m =>
        (Nat.rfind fun n => (fun m => m = 0) <$> f (Nat.pair a (n + m))).map (· + m)) := by
  -- shift the search: `Nat.pair (Nat.pair a m) n` is sent to `Nat.pair a (n + m)`
  have hk : Nat.Primrec fun q : ℕ =>
      Nat.pair q.unpair.1.unpair.1 (q.unpair.2 + q.unpair.1.unpair.2) :=
    Primrec.nat_iff.1 <| Primrec₂.natPair.comp
      (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.unpair)
        (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair))
  -- read off `n + m` from `Nat.pair (Nat.pair a m) n`
  have hj : Nat.Primrec fun p : ℕ => p.unpair.2 + p.unpair.1.unpair.2 :=
    Primrec.nat_iff.1 <| Primrec.nat_add.comp (Primrec.snd.comp Primrec.unpair)
      (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
  have hs := ((Nat.Primrec.id.recursiveIn (O := O)).pair (hf.comp_primrec hk).rfind).map_primrec hj
  refine hs.of_eq fun x => ?_
  simp [Seq.seq, Part.map_map, Function.comp_def]

/-- A conditional whose fallback value is part of the input: `Nat.pair n v` is sent to `f n` when
`c n` holds and to `v` otherwise. Primitive recursion on the code of `c n`, with base case `v`, only
evaluates its step function `f` in the first case. -/
private theorem cond_unpair {c : ℕ → Bool}
    (hc : Nat.RecursiveIn O fun n => Part.some (cond (c n) 1 0)) (hf : Nat.RecursiveIn O f) :
    Nat.RecursiveIn O fun p => bif c p.unpair.1 then f p.unpair.1 else Part.some p.unpair.2 := by
  -- the step function reads `n` off `Nat.pair (Nat.pair n v) (Nat.pair y i)`
  have hb : Nat.Primrec fun q : ℕ => q.unpair.1.unpair.1 :=
    Primrec.nat_iff.1 <| Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair
  -- the recursion runs on `Nat.pair p 1` when `c n` holds and on `Nat.pair p 0` otherwise
  have hk : Nat.RecursiveIn O fun p => Part.some (Nat.pair p (cond (c p.unpair.1) 1 0)) :=
    ((Nat.Primrec.id.recursiveIn (O := O)).pair (hc.comp_primrec Nat.Primrec.left)).of_eq
      fun p => by simp [Seq.seq]
  refine ((Nat.RecursiveIn.prec Nat.RecursiveIn.right (hf.comp_primrec hb)).comp hk).of_eq
    fun p => ?_
  cases c p.unpair.1 <;> simp

/-- **Conditionals.** If the guard `c` is computable in `O` and `f` and `g` are recursive in `O`,
then so is the function which agrees with `f` where `c` holds and with `g` elsewhere. Only the
selected branch is evaluated, so the conditional is defined at `n` exactly when the selected branch
is. -/
protected theorem cond {c : ℕ → Bool} (hc : ComputableIn O c) (hf : Nat.RecursiveIn O f)
    {g : ℕ →. ℕ} (hg : Nat.RecursiveIn O g) :
    Nat.RecursiveIn O fun n => bif c n then f n else g n := by
  -- the guard and its negation, as `1`/`0`-valued functions on `ℕ`
  unfold ComputableIn RecursiveIn at hc
  have hc₁ : Nat.RecursiveIn O fun n => Part.some (cond (c n) 1 0) :=
    hc.of_eq fun n => by cases h : c n <;> simp [h]
  have hc₀ : Nat.RecursiveIn O fun n => Part.some (cond (!c n) 1 0) :=
    (hc₁.map_primrec <| Primrec.nat_iff.1 <|
      Primrec.nat_sub.comp (_root_.Primrec.const 1) _root_.Primrec.id).of_eq
      fun n => by cases c n <;> simp
  -- first evaluate `g n`, or `0` where `c n` holds, and pass that value as the fallback for `f`
  have hg₀ := (cond_unpair hc₀ hg).comp_primrec
    (Primrec.nat_iff.1 <| Primrec₂.natPair.comp _root_.Primrec.id (_root_.Primrec.const 0))
  have hs := Nat.RecursiveIn.pair (Nat.Primrec.id.recursiveIn (O := O)) hg₀
  refine ((cond_unpair hc₁ hf).comp hs).of_eq fun n => ?_
  cases h : c n <;> simp [h, Seq.seq]

/-- **Oracle extension.** If every oracle in `O` is extended pointwise by an oracle in `O'`, every
function recursive in `O` is extended pointwise by a function recursive in `O'`: the same program,
run against the oracles of `O'`, agrees with its run against `O` wherever the latter converges. -/
theorem exists_recursiveIn_ge {O O' : Set (ℕ →. ℕ)} (hO : ∀ f ∈ O, ∃ h ∈ O', ∀ n, f n ≤ h n)
    {g : ℕ →. ℕ} (hg : Nat.RecursiveIn O g) : ∃ g', Nat.RecursiveIn O' g' ∧ ∀ n, g n ≤ g' n := by
  induction hg with
  | zero => exact ⟨_, .zero, fun _ => le_rfl⟩
  | succ => exact ⟨_, .succ, fun _ => le_rfl⟩
  | left => exact ⟨_, .left, fun _ => le_rfl⟩
  | right => exact ⟨_, .right, fun _ => le_rfl⟩
  | oracle f hf =>
    obtain ⟨h, hh, hfh⟩ := hO f hf
    exact ⟨h, .oracle h hh, hfh⟩
  | pair _ _ ihf ihh =>
    obtain ⟨f', hf', ef⟩ := ihf
    obtain ⟨h', hh', eh⟩ := ihh
    exact ⟨_, .pair hf' hh', fun n => (monotone_fst.partMap.partSeq monotone_snd :
      Monotone fun p : Part ℕ × Part ℕ => Nat.pair <$> p.1 <*> p.2)
        (Prod.mk_le_mk.2 ⟨ef n, eh n⟩)⟩
  | comp _ _ ihf ihh =>
    obtain ⟨f', hf', ef⟩ := ihf
    obtain ⟨h', hh', eh⟩ := ihh
    exact ⟨_, .comp hf' hh', fun n => (monotone_snd.partBind monotone_fst :
      Monotone fun p : (ℕ → Part ℕ) × Part ℕ => p.2.bind p.1)
        (Prod.mk_le_mk.2 ⟨ef, eh n⟩)⟩
  | prec _ _ ihf ihh =>
    obtain ⟨f', hf', ef⟩ := ihf
    obtain ⟨h', hh', eh⟩ := ihh
    refine ⟨_, .prec hf' hh', fun p => ?_⟩
    dsimp only
    -- the recursion on the second component of `p` preserves extension at every step
    induction (Nat.unpair p).2 with
    | zero => exact ef _
    | succ y ih =>
      exact (monotone_fst.partBind monotone_snd :
        Monotone fun q : Part ℕ × (ℕ → Part ℕ) => q.1.bind q.2)
        (Prod.mk_le_mk.2 ⟨ih, fun _ => eh _⟩ : (_, _) ≤ (_, fun _ => h' _))
  | rfind _ ihf =>
    obtain ⟨f', hf', ef⟩ := ihf
    exact ⟨_, .rfind hf', fun a => Nat.rfind_mono fun _ => monotone_id.partMap (ef _)⟩

end Nat.RecursiveIn

namespace ComputableIn₂

variable {O : Set (ℕ →. ℕ)}

/-- A binary total function on `ℕ` is computable in `O` exactly when it is recursive in `O` as a
function of the code `Nat.pair a b` of its arguments. -/
theorem iff_nat {f : ℕ → ℕ → ℕ} :
    ComputableIn₂ O f ↔ Nat.RecursiveIn O fun n => Part.some (f n.unpair.1 n.unpair.2) := by
  -- `ComputableIn₂` is recursiveness of the function on encodings, which `simp` unpairs
  unfold ComputableIn₂ ComputableIn RecursiveIn
  exact ⟨fun h => h.of_eq fun n => by simp, fun h => h.of_eq fun n => by simp⟩

end ComputableIn₂

namespace ComputableIn

open Encodable

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {O : Set (ℕ →. ℕ)}

/-- Composition of total oracle-computable functions. -/
theorem comp {f : β → γ} {g : α → β} (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => f (g a)) := by
  exact (Nat.RecursiveIn.comp hf hg).of_eq fun n => by
    cases decode (α := α) n <;> simp [Encodable.encodek]

/-- An oracle-computable function whose range is the encoding of `S` can be decoded to an
oracle-computable function with range `S`. Decoding preserves injectivity, and `a` supplies a
default for numbers outside the encoding. -/
theorem exists_decoded_range {f : α → ℕ} {S : Set β} (hf : ComputableIn O f) (a : β)
    (hr : Set.range f = encode '' S) :
    ∃ g : α → β, ComputableIn O g ∧ Set.range g = S ∧
      (Function.Injective f → Function.Injective g) := by
  let d (n : ℕ) := (decode n).getD a
  have hd : Computable d := Computable.decode.option_getD (Computable.const a)
  have hinv : Function.LeftInverse d (encode (α := β)) := fun x => by simp [d]
  refine ⟨d ∘ f, hd.computableIn.comp hf, ?_, ?_⟩
  · rw [Set.range_comp, hr]
    exact hinv.image_image S
  · intro h m n he
    obtain ⟨x, _, hx⟩ := hr ▸ Set.mem_range_self m
    obtain ⟨y, _, hy⟩ := hr ▸ Set.mem_range_self n
    apply h
    rw [← hx, ← hy]
    apply congrArg encode
    simpa only [Function.comp_apply, ← hx, ← hy, hinv x, hinv y] using he

/-- Pairing total oracle-computable functions. -/
theorem pair {f : α → β} {g : α → γ} (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => (f a, g a)) := by
  exact (Nat.RecursiveIn.pair hf hg).of_eq fun n => by
    cases decode (α := α) n <;> simp [Seq.seq]

end ComputableIn

namespace RecursiveIn

open Encodable

/-- Precomposition of an oracle-recursive partial function with an oracle-computable total
function. This is the oracle-relative form of `Partrec.comp`. -/
theorem comp {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {f : β →. σ} {g : α → β} (hf : RecursiveIn O f) (hg : ComputableIn O g) :
    RecursiveIn O fun a => f (g a) :=
  (Nat.RecursiveIn.comp hf hg).of_eq fun n => by
    cases decode (α := α) n <;> simp [Encodable.encodek]

/-- Unbounded search over an oracle-recursive partial Boolean relation. -/
theorem rfind {α : Type*} [Primcodable α] {O : Set (ℕ →. ℕ)} {p : α → ℕ →. Bool}
    (hp : RecursiveIn₂ O p) : RecursiveIn O (fun a => Nat.rfind (p a)) := by
  unfold RecursiveIn₂ at hp
  unfold RecursiveIn at hp ⊢
  have hflip : Nat.Primrec fun m => 1 - m :=
    Primrec.nat_iff.1 <| Primrec.nat_sub.comp (_root_.Primrec.const 1) _root_.Primrec.id
  refine (Nat.RecursiveIn.rfind (hp.map_primrec hflip)).of_eq fun n => ?_
  cases e : decode (α := α) n with
  | none =>
    simpa [e, decode_prod_val] using Nat.rfind_zero_none (fun _ => Part.none) rfl
  | some a =>
    simp only [decode_prod_val, Nat.unpair_pair, decode_nat, Option.map_some, e,
      Option.bind_some, Part.coe_some, Part.bind_some, Part.map_eq_map, Part.map_map]
    congr 1
    funext m
    rcases (p a m).eq_none_or_eq_some with hm | ⟨b, hm⟩
    · simp [hm]
    · cases b <;> simp [hm]

/-- A partial function out of `ℕ` is recursive in `O` iff its encoded composition is
`Nat.RecursiveIn` in `O`. -/
theorem iff_nat_map_encode {β : Type*} [Primcodable β] {O : Set (ℕ →. ℕ)} {f : ℕ →. β} :
    RecursiveIn O f ↔ Nat.RecursiveIn O fun n => (f n).map encode := by
  simp [RecursiveIn]

/-- Monadic bind of oracle-recursive partial functions. This is the oracle-relative form of
`Partrec.bind`. -/
protected theorem bind {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {f : α →. β} {g : α → β →. σ} (hf : RecursiveIn O f)
    (hg : RecursiveIn₂ O g) : RecursiveIn O fun a => (f a).bind (g a) :=
  (Nat.RecursiveIn.comp hg ((Nat.Primrec.id.recursiveIn (O := O)).pair hf)).of_eq fun n => by
    cases e : decode (α := α) n with
    | none => simp [Seq.seq]
    | some a =>
      simp only [Seq.seq, e, id_eq, Part.coe_some, Part.map_eq_map, Part.map_some, Part.bind_some,
        decode_prod_val, Nat.unpair_pair, Part.bind_eq_bind, Part.bind_map, Encodable.encodek,
        Option.bind_some, Option.map_some]
      exact (Part.map_bind (g a) (f a) encode).symm

/-- Mapping the output of a partial function through `encode` does not change recursiveness in
`O`. This is the oracle-relative form of `Partrec.map_encode_iff`. -/
theorem map_encode_iff {α σ : Type*} [Primcodable α] [Primcodable σ] {O : Set (ℕ →. ℕ)}
    {f : α →. σ} : (RecursiveIn O fun a => (f a).map encode) ↔ RecursiveIn O f := by
  simp [RecursiveIn, Part.map_id']

/-- Partial primitive recursion for oracle-recursive functions. This is the oracle-relative form
of `Partrec.nat_rec`. -/
theorem nat_rec {α β : Type*} [Primcodable α] [Primcodable β] {O : Set (ℕ →. ℕ)}
    {f : α → ℕ} {g : α →. β} {h : α → ℕ × β →. β}
    (hf : ComputableIn O f) (hg : RecursiveIn O g) (hh : RecursiveIn₂ O h) :
    RecursiveIn O fun a =>
      Nat.rec (motive := fun _ => Part β) (g a)
        (fun n ih => ih.bind fun b => h a (n, b)) (f a) := by
  have hr := (Nat.RecursiveIn.prec hg hh).comp
    (Nat.RecursiveIn.pair (Nat.Primrec.id.recursiveIn (O := O)) hf)
  refine hr.of_eq fun n => ?_
  cases e : decode (α := α) n with
  | none => simp [Seq.seq]
  | some a =>
    simp only [Seq.seq, id_eq, Part.coe_some, Part.map_eq_map, Part.map_some, encode_nat,
      Part.bind_some, Part.bind_eq_bind, Nat.unpair_pair]
    generalize f a = k
    induction k with
    | zero => simp [e]
    | succ k ih =>
      dsimp only
      rw [ih, Part.bind_map, Part.map_bind]
      congr 1; funext b
      simp [decode_prod_val, Nat.unpair_pair, e, Encodable.encodek]

end RecursiveIn

namespace ComputableIn

/-- Primitive recursion of total oracle-computable functions. The recursion counter is allowed
to depend on the parameter. -/
theorem nat_rec {α β : Type*} [Primcodable α] [Primcodable β] {O : Set (ℕ →. ℕ)}
    {f : α → ℕ} {g : α → β} {h : α → ℕ × β → β}
    (hf : ComputableIn O f) (hg : ComputableIn O g)
    (hh : ComputableIn₂ O h) :
    ComputableIn O (fun a => Nat.rec (motive := fun _ => β) (g a)
      (fun n b => h a (n, b)) (f a)) := by
  refine (RecursiveIn.nat_rec hf hg hh.recursiveIn₂).of_eq fun a => ?_
  dsimp only
  generalize f a = k
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only
    rw [ih, Part.bind_some]
    rfl

/-- If `next : List α → α` is computable in `O`, then the sequence of finite prefixes generated by
recursively appending `next σ` starting from `[]` is computable in `O`. -/
theorem nat_rec_append_singleton {α : Type*} [Primcodable α] {O : Set (ℕ →. ℕ)}
    {next : List α → α} (hnext : ComputableIn O next) :
    ComputableIn O (Nat.rec (motive := fun _ => List α) [] fun _ σ => σ ++ [next σ]) := by
  have hstep : ComputableIn₂ O fun (_ : ℕ) (p : ℕ × List α) => p.2 ++ [next p.2] :=
    Primrec.list_concat.computableIn.comp
      ((ComputableIn.snd.comp ComputableIn.snd).pair
        (hnext.comp (ComputableIn.snd.comp ComputableIn.snd)))
  exact ComputableIn.nat_rec ComputableIn.id (ComputableIn.const ([] : List α)) hstep

/-- Boolean conditional on total oracle-computable functions. -/
theorem cond {α β : Type*} [Primcodable α] [Primcodable β] {O : Set (ℕ →. ℕ)}
    {c : α → Bool} {f g : α → β} (hc : ComputableIn O c) (hf : ComputableIn O f)
    (hg : ComputableIn O g) :
    ComputableIn O fun a => _root_.cond (c a) (f a) (g a) :=
  (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).computableIn.comp (hc.pair (hf.pair hg))

/-- Conditional on a decidable oracle-computable predicate between total oracle-computable
functions. -/
theorem ite {α β : Type*} [Primcodable α] [Primcodable β] {O : Set (ℕ →. ℕ)}
    {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : ComputableIn O fun a => decide (p a)) (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O fun a => if p a then f a else g a :=
  (hp.cond hf hg).of_eq fun a => by by_cases h : p a <;> simp [h]

/-- Binding an optional value to an optional function computable in `O` preserves computability
in `O`. The function may also depend on the input. -/
theorem option_bind {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {O : Set (ℕ →. ℕ)} {f : α → Option β} {g : α → β → Option γ}
    (hf : ComputableIn O f) (hg : ComputableIn₂ O g) :
    ComputableIn O fun a => (f a).bind (g a) := by
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨b⟩⟩
  · refine RecursiveIn.of_eq (ComputableIn.const (none : Option γ)) fun a => ?_
    simp only [Part.some_inj]
    cases f a with
    | none => rfl
    | some b => exact (hβ.false b).elim
  · have hget : ComputableIn O fun a => (f a).getD b :=
      (Primrec.option_getD.comp Primrec.id (Primrec.const b)).computableIn.comp hf
    have htag : Primrec fun p : Bool × Option γ => _root_.cond p.1 p.2 none :=
      Primrec.cond Primrec.fst Primrec.snd (Primrec.const none)
    refine RecursiveIn.of_eq (htag.computableIn.comp
      ((Primrec.option_isSome.computableIn.comp hf).pair (hg.comp (ComputableIn.id.pair hget))))
      fun a => ?_
    simp only [Part.some_inj]
    cases f a <;> rfl

/-- Mapping an optional value by a function computable in `O` preserves computability in `O`.
The map may also depend on the input. -/
theorem option_map {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {O : Set (ℕ →. ℕ)} {f : α → Option β} {g : α → β → γ}
    (hf : ComputableIn O f) (hg : ComputableIn₂ O g) :
    ComputableIn O fun a => (f a).map (g a) := by
  simp only [Option.map_eq_bind, Function.comp_def]
  exact hf.option_bind (Primrec.option_some.computableIn.comp hg)

/-- Total unbounded search: if `P` is decidable and computable in `O` and holds at some number for
every parameter, then the least witness `Nat.find` is computable in `O`. -/
theorem find {α : Type*} [Primcodable α] {O : Set (ℕ →. ℕ)} {P : α → ℕ → Prop} [DecidableRel P]
    (hp : ComputableIn₂ O fun a n => decide (P a n)) (hex : ∀ a, ∃ n, P a n) :
    ComputableIn O (fun a => Nat.find (hex a)) := by
  have hr : RecursiveIn O (fun a => Nat.rfind fun n => (decide (P a n) : Part Bool)) :=
    RecursiveIn.rfind hp.recursiveIn₂
  unfold ComputableIn
  refine hr.of_eq_tot fun a => ?_
  exact Nat.mem_rfind.2 ⟨by simp [Nat.find_spec (hex a)],
    fun hm => by simpa using Nat.find_min (hex a) hm⟩

end ComputableIn

namespace TauCeti

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- Binary partial recursiveness in the empty oracle set is ordinary binary partial
recursiveness. -/
@[simp]
theorem recursiveIn₂_empty_iff {f : α → β →. γ} : RecursiveIn₂ {} f ↔ Partrec₂ f :=
  recursiveIn_empty_iff

-- Specify `α := ℕ →. ℕ` so `Singleton.singleton` stays well-typed at `implicit` transparency and
-- matches `{Z.oracle}` after `Set.oracle_empty` rewrites `(∅ : Set ℕ).oracle`.

/-- Partial recursiveness in a constant partial function is ordinary partial recursiveness. -/
@[simp]
theorem recursiveIn_const_iff {s : Part ℕ} {f : α →. β} :
    RecursiveIn (Singleton.singleton (α := ℕ →. ℕ) (fun _ => s)) f ↔ Partrec f :=
  ⟨fun hf => hf.partrec_of_const, Partrec.recursiveIn⟩

/-- Binary partial recursiveness in a constant partial function is ordinary binary partial
recursiveness. -/
@[simp]
theorem recursiveIn₂_const_iff {s : Part ℕ} {f : α → β →. γ} :
    RecursiveIn₂ (Singleton.singleton (α := ℕ →. ℕ) (fun _ => s)) f ↔ Partrec₂ f :=
  recursiveIn_const_iff

/-- Computability in the empty oracle set is ordinary computability. -/
@[simp]
theorem computableIn_empty_iff {f : α → β} : ComputableIn {} f ↔ Computable f :=
  recursiveIn_empty_iff

/-- Binary computability in the empty oracle set is ordinary binary computability. -/
@[simp]
theorem computableIn₂_empty_iff {f : α → β → γ} : ComputableIn₂ {} f ↔ Computable₂ f :=
  recursiveIn_empty_iff

/-- Computability in a constant partial function is ordinary computability. -/
@[simp]
theorem computableIn_const_iff {s : Part ℕ} {f : α → β} :
    ComputableIn (Singleton.singleton (α := ℕ →. ℕ) (fun _ => s)) f ↔ Computable f :=
  recursiveIn_const_iff

/-- Binary computability in a constant partial function is ordinary binary computability. -/
@[simp]
theorem computableIn₂_const_iff {s : Part ℕ} {f : α → β → γ} :
    ComputableIn₂ (Singleton.singleton (α := ℕ →. ℕ) (fun _ => s)) f ↔ Computable₂ f :=
  recursiveIn_const_iff

end TauCeti

namespace ComputableIn₂

variable {α β : Type*} [Primcodable α] [Primcodable β] {O : Set (ℕ →. ℕ)}

/-- A finite initial segment of an oracle-computable sequence can be computed uniformly in its
length and in the sequence parameter. -/
theorem list_range_map {f : α → ℕ → β} (hf : ComputableIn₂ O f) :
    ComputableIn₂ O (fun a n => (List.range n).map (f a)) := by
  have hstep : ComputableIn₂ O (fun p : α × ℕ => fun q : ℕ × List β =>
      q.2 ++ [f p.1 q.1]) :=
    Primrec.list_concat.computableIn.comp <|
      ComputableIn.snd.comp ComputableIn.snd |>.pair
        (hf.comp ((ComputableIn.fst.comp ComputableIn.fst).pair
          (ComputableIn.fst.comp ComputableIn.snd)))
  refine RecursiveIn.of_eq
    (ComputableIn.nat_rec ComputableIn.snd (ComputableIn.const []) hstep) ?_
  rintro ⟨a, n⟩
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih]

/-- Lifting a primitive-recursive computation on `Option ℕ` prefix lists to any `O`-computable
family `σ`, when at bound `k` the computation depends only on the prefix `(List.range k).map (σ a)`
via list lookup. -/
theorem computableIn_of_primrec_range_map_option {β γ : Type*} [Primcodable β] [Primcodable γ]
    {σ : α → ℕ → Option ℕ} (hσ : ComputableIn₂ O σ)
    {F : (ℕ → Option ℕ) → ℕ → β → γ}
    (hF : Primrec fun p : List (Option ℕ) × ℕ × β =>
      F (fun z => p.1[z]?.bind id) p.2.1 p.2.2)
    (hprefix : ∀ a k b,
      F (fun z => (((List.range k).map (σ a))[z]?).bind id) k b = F (σ a) k b) :
    ComputableIn O fun p : α × ℕ × β => F (σ p.1) p.2.1 p.2.2 := by
  have hp : ComputableIn O fun p : α × ℕ × β => (List.range p.2.1).map (σ p.1) :=
    hσ.list_range_map.comp (ComputableIn.fst.pair (ComputableIn.fst.comp ComputableIn.snd))
  exact RecursiveIn.of_eq (hF.computableIn.comp (hp.pair ComputableIn.snd))
    fun p => congrArg Part.some (hprefix p.1 p.2.1 p.2.2)

end ComputableIn₂

namespace RecursiveIn

open Encodable

variable {α σ : Type*} [Primcodable α] [Primcodable σ] {O : Set (ℕ →. ℕ)}

/-- **Unbounded option search.** If `f : α → ℕ → Option σ` is binary computable in `O`, then
`fun a => Nat.rfindOpt (f a)` is recursive in `O`. This is the oracle-relative form of
`Partrec.rfindOpt`. -/
theorem rfindOpt {f : α → ℕ → Option σ} (hf : ComputableIn₂ O f) :
    RecursiveIn O fun a => Nat.rfindOpt (f a) := by
  have htest : ComputableIn₂ O fun a k => cond (f a k).isSome 0 1 :=
    (Primrec.cond Primrec.option_isSome (Primrec.const 0) (Primrec.const 1)).computableIn.comp hf
  have hr := (Nat.RecursiveIn.map_primrec hf Nat.Primrec.pred).comp
    (Nat.RecursiveIn.pair (Nat.Primrec.id.recursiveIn (O := O)) (Nat.RecursiveIn.rfind htest))
  refine hr.of_eq fun n => ?_
  cases hdec : decode (α := α) n with
  | none =>
    simp [Seq.seq, hdec, Nat.rfind_zero_none (fun _ => Part.none) rfl]
  | some a =>
    have hrfind :
        (Nat.rfind fun k => Part.map (fun m => decide (m = 0))
          ((decode (α := α × ℕ) (Nat.pair n k) : Part (α × ℕ)).bind
            fun q => Part.some (encode (cond (f q.1 q.2).isSome 0 1)))) =
        Nat.rfind fun k => Part.some (f a k).isSome := by
      congr 1; funext k
      cases h : f a k <;> simp [hdec, h]
    simp only [Part.coe_some, Part.bind_some, Nat.rfindOpt, Seq.seq, id_eq,
      Part.map_eq_map, Part.map_some, Part.bind_eq_bind]
    rw [hrfind]
    ext y
    simp only [Part.mem_bind_iff, Part.mem_map_iff, Part.mem_some_iff, Part.mem_coe,
      Option.mem_def]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, hy⟩
      have hisSome : (f a k).isSome = true := by simpa using Nat.rfind_spec hk
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hisSome
      exact ⟨b, ⟨k, hk, hb⟩, by simpa [hdec, hb] using hy⟩
    · rintro ⟨b, ⟨k, hk, hb⟩, rfl⟩
      exact ⟨Nat.pair n k, ⟨k, hk, rfl⟩, by simp [hdec, hb]⟩

/-- **Unbounded option search over a `Primcodable` witness type.** If `f : α → β → Option σ` is
binary computable in `O`, then `fun a => Encodable.rfindOpt (f a)` is recursive in `O`. -/
theorem encodable_rfindOpt {β : Type*} [Primcodable β] {f : α → β → Option σ}
    (hf : ComputableIn₂ O f) :
    RecursiveIn O fun a => Encodable.rfindOpt (f a) := by
  simp only [Encodable.rfindOpt_def]
  refine RecursiveIn.rfindOpt <|
    (Primrec.decode.computableIn.comp ComputableIn.snd).option_bind ?_
  exact hf.comp ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd)

end RecursiveIn
