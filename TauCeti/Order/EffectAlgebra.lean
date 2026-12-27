/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Interval.Set.Instances
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Effect algebras and sequential effect algebras

Foulis–Bennett effect algebras and Gudder–Greechie sequential effect algebras, their derived
algebraic and order-theoretic laws, interval and Boolean models, and concrete examples and
counterexamples.

Effect algebras abstract the unit interval `[0, 1]` of unsharp quantum propositions (effects):
orthogonality `orth a b` encodes summability (the sum stays below `1`), partial addition `oadd`
models the sum of orthogonal effects, and `compl a` represents the negation `1 - a`. A sequential
product `seqProd a b` models performing measurement `a` first and then `b`. Sharp elements
generalize projections—effects disjoint from their orthosupplement—and are characterized in every
sequential effect algebra as the sequential idempotents (`isSharp_iff_seqProd_self`).

## Main definitions

* `TauCeti.EffectAlgebra.Axioms`: order-free Foulis–Bennett axioms `(0, 1, orth, oadd, compl)` as a
  typeclass, together with `Axioms.toPartialOrder` proving that `a ≤ b ↔ ∃ c h, oadd a c h = b` is
  a `PartialOrder`.
* `TauCeti.EffectAlgebra`: Foulis–Bennett effect algebra extending `EffectAlgebra.Axioms` and
  `PartialOrder` with `le_iff_exists_oadd` to avoid order diamonds; `EffectAlgebra.ofAxioms` builds
  one from the axioms alone.
* `TauCeti.EffectAlgebra.osub`, `TauCeti.EffectAlgebra.IsSharp`: computable orthogonal subtraction
  and sharp elements (`Disjoint a (compl a)`).
* `TauCeti.intervalEffectAlgebra`, `TauCeti.EffectAlgebra.ofBooleanAlgebra`: interval `[0, u]` in a
  partially ordered abelian group (`0 ≤ u`) and `BooleanAlgebra` models.
* `TauCeti.SequentialEffectAlgebra`: Gudder–Greechie sequential effect algebra (`seqProd`,
  `SeqComm`).
* `TauCeti.instSequentialEffectAlgebraIccUnit`, `TauCeti.SequentialEffectAlgebra.ofBooleanAlgebra`:
  `Set.Icc (0 : R) 1` in any partially ordered commutative ring under `*`, and `BooleanAlgebra`
  under `⊓`.

## References

* D. J. Foulis and M. K. Bennett, *Effect algebras and unsharp quantum logics*, Foundations of
  Physics 24 (1994), 1331–1352.
* S. Gudder and R. Greechie, *Sequential products on effect algebras*, Reports on Mathematical
  Physics 49 (2002), 87–111.
-/

public section

namespace TauCeti

/-! ### Order-free Foulis–Bennett axioms and the induced partial order -/

/-- The order-free Foulis–Bennett axioms for an effect algebra on `E`. -/
class EffectAlgebra.Axioms (E : Type*) extends Zero E, One E where
  /-- Orthogonality (summability) relation. -/
  orth : E → E → Prop
  /-- Partial orthogonal addition, defined on orthogonal pairs. -/
  oadd (a b : E) (h : orth a b) : E
  /-- Orthosupplement operation. -/
  compl : E → E
  /-- Orthogonality is symmetric. -/
  orth_symm : ∀ {a b : E}, orth a b → orth b a
  /-- Orthogonal addition is commutative. -/
  oadd_comm : ∀ {a b : E} (h : orth a b), oadd a b h = oadd b a (orth_symm h)
  /-- Left orthogonality from a right-associated sum: `a ⊥ (b ⊕ c)` implies `a ⊥ b`. -/
  orth_of_orth_oadd_right : ∀ {a b c : E} (hbc : orth b c), orth a (oadd b c hbc) → orth a b
  /-- Outer orthogonality from a right-associated sum: `a ⊥ (b ⊕ c)` implies `(a ⊕ b) ⊥ c`. -/
  orth_oadd_left_of_orth_oadd_right : ∀ {a b c : E} (hbc : orth b c) (ha : orth a (oadd b c hbc)),
    orth (oadd a b (orth_of_orth_oadd_right hbc ha)) c
  /-- Right-to-left associativity of orthogonal addition: `a ⊕ (b ⊕ c) = (a ⊕ b) ⊕ c`. -/
  oadd_assoc_symm : ∀ {a b c : E} (hbc : orth b c) (ha : orth a (oadd b c hbc)),
    oadd a (oadd b c hbc) ha =
      oadd (oadd a b (orth_of_orth_oadd_right hbc ha)) c
        (orth_oadd_left_of_orth_oadd_right hbc ha)
  /-- Every element is orthogonal to its orthosupplement. -/
  orth_compl : ∀ a : E, orth a (compl a)
  /-- Every element and its orthosupplement sum to `1`. -/
  oadd_compl : ∀ a : E, oadd a (compl a) (orth_compl a) = 1
  /-- Uniqueness of the orthosupplement. -/
  eq_compl_of_oadd_eq_one : ∀ {a b : E} (h : orth a b), oadd a b h = 1 → b = compl a
  /-- Zero–one law: only `0` is orthogonal to `1`. -/
  eq_zero_of_orth_one : ∀ {a : E}, orth a 1 → a = 0

namespace EffectAlgebra.Axioms

section Basic
variable {E : Type*} [EffectAlgebra.Axioms E]

/-- Orthogonality is symmetric as an equivalence. -/
theorem orth_comm {a b : E} : orth a b ↔ orth b a := ⟨orth_symm, orth_symm⟩

/-- Congruence for proof-carrying orthogonal addition. -/
theorem oadd_congr {a a' b b' : E} (ha : a = a') (hb : b = b') {h : orth a b} {h' : orth a' b'} :
    oadd a b h = oadd a' b' h' := by subst ha hb; rfl

/-- Double orthosupplementation is the identity. -/
@[simp] theorem compl_compl (a : E) : compl (compl a) = a :=
  (eq_compl_of_oadd_eq_one (orth_symm (orth_compl a))
    ((oadd_comm (orth_compl a)).symm.trans (oadd_compl a))).symm
/-- Orthosupplementation is injective. -/
theorem compl_injective : Function.Injective (compl : E → E) :=
  Function.Involutive.injective compl_compl
@[simp] theorem compl_one : compl (1 : E) = 0 := eq_zero_of_orth_one (orth_symm (orth_compl 1))
@[simp] theorem compl_zero : compl (0 : E) = 1 := by rw [← compl_one, compl_compl]
@[simp] theorem orth_zero_left (a : E) : orth 0 a :=
  orth_of_orth_oadd_right (orth_compl a)
    ((oadd_compl a).symm ▸ orth_symm (compl_one (E := E) ▸ orth_compl (1 : E)))
@[simp] theorem orth_zero_right (a : E) : orth a 0 := orth_symm (orth_zero_left a)

@[simp]
theorem zero_oadd (a : E) (h : orth 0 a) : oadd 0 a h = a := by
  have h01 : orth (0 : E) 1 := orth_symm (compl_one (E := E) ▸ orth_compl (1 : E))
  have h0aa : orth 0 (oadd a (compl a) (orth_compl a)) := (oadd_compl a).symm ▸ h01
  have hsum1 : oadd 0 (oadd a (compl a) (orth_compl a)) h0aa = 1 := by
    rw [oadd_congr rfl (oadd_compl a) (h' := h01), oadd_comm h01]
    exact (oadd_congr rfl compl_one.symm (h' := orth_compl (1 : E))).trans (oadd_compl (1 : E))
  have h1 : oadd (compl a) (oadd 0 a h)
      (orth_symm (orth_oadd_left_of_orth_oadd_right (orth_compl a) h0aa)) = 1 := by
    rw [← oadd_comm (orth_oadd_left_of_orth_oadd_right (orth_compl a) h0aa),
      ← oadd_assoc_symm (orth_compl a) h0aa, hsum1]
  exact (eq_compl_of_oadd_eq_one _ h1).trans (compl_compl a)

@[simp] theorem oadd_zero (a : E) (h : orth a 0) : oadd a 0 h = a :=
  (oadd_comm h).trans (zero_oadd a (orth_symm h))
theorem orth_compl_left (a : E) : orth (compl a) a := orth_symm (orth_compl a)
@[simp] theorem compl_oadd (a : E) (h : orth (compl a) a) : oadd (compl a) a h = 1 :=
  (oadd_comm h).trans (oadd_compl a)
@[simp] theorem orth_one_right_iff {a : E} : orth a 1 ↔ a = 0 :=
  ⟨eq_zero_of_orth_one, fun h ↦ h ▸ orth_zero_left 1⟩

/-- Left cancellation for orthogonal addition. -/
theorem oadd_left_cancel {a b c : E} {h₁ : orth a b} {h₂ : orth a c}
    (h : oadd a b h₁ = oadd a c h₂) : b = c := by
  set s := oadd a b h₁
  have hs_ab : orth (compl s) (oadd a b h₁) := orth_compl_left s
  have hs_ac : orth (compl s) (oadd a c h₂) := h ▸ hs_ab
  have h1b : oadd (oadd (compl s) a (orth_of_orth_oadd_right h₁ hs_ab)) b
      (orth_oadd_left_of_orth_oadd_right h₁ hs_ab) = 1 := by
    rw [← oadd_assoc_symm h₁ hs_ab, compl_oadd]
  have h1c : oadd (oadd (compl s) a (orth_of_orth_oadd_right h₂ hs_ac)) c
      (orth_oadd_left_of_orth_oadd_right h₂ hs_ac) = 1 := by
    rw [← oadd_assoc_symm h₂ hs_ac]
    exact (oadd_congr rfl h.symm (h' := hs_ab)).trans (compl_oadd s hs_ab)
  exact (eq_compl_of_oadd_eq_one _ h1b).trans (eq_compl_of_oadd_eq_one _ h1c).symm

/-- Right cancellation for orthogonal addition. -/
theorem oadd_right_cancel {a b c : E} {h₁ : orth a c} {h₂ : orth b c}
    (h : oadd a c h₁ = oadd b c h₂) : a = b := by
  rw [oadd_comm h₁, oadd_comm h₂] at h; exact oadd_left_cancel h

/-- Positivity: an orthogonal sum is `0` if and only if both summands are `0`. -/
@[simp]
theorem oadd_eq_zero_iff {a b : E} (h : orth a b) : oadd a b h = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨ha, hb⟩ ↦ by subst ha hb; exact zero_oadd 0 h⟩
  have h1ab : orth (1 : E) (oadd a b h) := h0.symm ▸ (compl_one (E := E) ▸ orth_compl (1 : E))
  have ha : a = 0 := eq_zero_of_orth_one (orth_symm (orth_of_orth_oadd_right h h1ab))
  exact ⟨ha, (oadd_congr ha rfl (h' := orth_zero_left b)).symm.trans h0 |>.symm.trans
    (zero_oadd b (orth_zero_left b)) |>.symm⟩

/-- `a ⊕ b = a` if and only if `b = 0`. -/
theorem oadd_eq_left_iff {a b : E} (h : orth a b) : oadd a b h = a ↔ b = 0 :=
  ⟨fun h1 ↦ oadd_left_cancel (h1.trans (oadd_zero a (orth_zero_right a)).symm),
    fun h0 ↦ by subst h0; exact oadd_zero a h⟩

/-- If `a ⊕ b = 1`, then `a = compl b`. -/
theorem eq_compl_of_oadd_eq_one_left {a b : E} (h : orth a b) (h1 : oadd a b h = 1) :
    a = compl b := eq_compl_of_oadd_eq_one (orth_symm h) ((oadd_comm h).symm.trans h1)

/-- Right orthogonality from a left-associated sum: `(a ⊕ b) ⊥ c` implies `b ⊥ c`. -/
theorem orth_of_orth_oadd_left {a b c : E} (hab : orth a b) (hc : orth (oadd a b hab) c) :
    orth b c :=
  orth_symm (orth_of_orth_oadd_right (orth_symm hab) ((oadd_comm hab) ▸ orth_symm hc))

/-- Outer orthogonality from a left-associated sum: `(a ⊕ b) ⊥ c` implies `a ⊥ (b ⊕ c)`. -/
theorem orth_oadd_right_of_orth_oadd_left {a b c : E} (hab : orth a b)
    (hc : orth (oadd a b hab) c) : orth a (oadd b c (orth_of_orth_oadd_left hab hc)) := by
  have hc' : orth c (oadd b a (orth_symm hab)) := (oadd_comm hab) ▸ orth_symm hc
  exact orth_symm ((oadd_comm (orth_of_orth_oadd_right (orth_symm hab) hc')) ▸
    orth_oadd_left_of_orth_oadd_right (orth_symm hab) hc')

/-- Left-to-right associativity of orthogonal addition: `(a ⊕ b) ⊕ c = a ⊕ (b ⊕ c)`. -/
theorem oadd_assoc {a b c : E} (hab : orth a b) (hc : orth (oadd a b hab) c) :
    oadd (oadd a b hab) c hc =
      oadd a (oadd b c (orth_of_orth_oadd_left hab hc))
        (orth_oadd_right_of_orth_oadd_left hab hc) := by
  have hc' : orth c (oadd b a (orth_symm hab)) := (oadd_comm hab) ▸ orth_symm hc
  rw [oadd_comm hc, oadd_congr rfl (oadd_comm hab) (h' := hc'),
    oadd_assoc_symm (orth_symm hab) hc', oadd_comm]
  exact oadd_congr rfl (oadd_comm _)

end Basic

/-- The relation `a ≤ b ↔ ∃ c h, oadd a c h = b` induced by the Foulis–Bennett axioms is a
`PartialOrder`. -/
@[instance_reducible]
def toPartialOrder {E : Type*} (ax : EffectAlgebra.Axioms E) : PartialOrder E :=
  letI := ax
  { le a b := ∃ (c : E) (h : orth a c), oadd a c h = b
    le_refl a := ⟨0, orth_zero_right a, oadd_zero a (orth_zero_right a)⟩
    le_trans _ _ _ := fun ⟨c, hac, h1⟩ ⟨e, hbe, h2⟩ ↦ by
      subst h1 h2
      exact ⟨oadd c e (orth_of_orth_oadd_left hac hbe),
        orth_oadd_right_of_orth_oadd_left hac hbe, (oadd_assoc hac hbe).symm⟩
    le_antisymm a _ := fun ⟨c, hac, h1⟩ ⟨d, hbd, hda⟩ ↦ by
      subst h1
      have hsum : oadd a (oadd c d (orth_of_orth_oadd_left hac hbd))
          (orth_oadd_right_of_orth_oadd_left hac hbd) = oadd a 0 (orth_zero_right a) := by
        rw [← oadd_assoc hac hbd, hda, oadd_zero]
      have hc : c = 0 := ((oadd_eq_zero_iff _).1 (oadd_left_cancel hsum)).left
      subst hc; exact (oadd_zero a hac).symm }

/-- Characterization of `≤` in `ax.toPartialOrder`. -/
theorem toPartialOrder_le_iff {E : Type*} (ax : EffectAlgebra.Axioms E) (a b : E) :
    @LE.le E ax.toPartialOrder.toLE a b ↔
      ∃ (c : E) (h : ax.orth a c), ax.oadd a c h = b := Iff.rfl

end EffectAlgebra.Axioms

/-! ### Foulis–Bennett effect algebras -/

/-- A Foulis–Bennett effect algebra: an `EffectAlgebra.Axioms` structure bundled with its
compatible `PartialOrder` (`a ≤ b ↔ ∃ c h, oadd a c h = b`). Use `EffectAlgebra.ofAxioms` to
construct an `EffectAlgebra` from the axioms alone without a preexisting `PartialOrder`. -/
class EffectAlgebra (E : Type*) extends EffectAlgebra.Axioms E, PartialOrder E where
  /-- The partial order agrees with the effect-algebra order `∃ c h, oadd a c h = b`. -/
  le_iff_exists_oadd : ∀ a b : E, a ≤ b ↔ ∃ (c : E) (h : orth a c), oadd a c h = b

namespace EffectAlgebra

export EffectAlgebra.Axioms (orth oadd compl orth_symm oadd_comm orth_of_orth_oadd_right
  orth_oadd_left_of_orth_oadd_right oadd_assoc_symm orth_compl oadd_compl
  eq_compl_of_oadd_eq_one eq_zero_of_orth_one orth_comm oadd_congr compl_compl compl_injective
  compl_one compl_zero orth_zero_left orth_zero_right zero_oadd oadd_zero orth_compl_left
  compl_oadd orth_one_right_iff oadd_left_cancel oadd_right_cancel oadd_eq_zero_iff
  oadd_eq_left_iff eq_compl_of_oadd_eq_one_left orth_of_orth_oadd_left
  orth_oadd_right_of_orth_oadd_left oadd_assoc)

/-- Construct an `EffectAlgebra` from the order-free Foulis–Bennett axioms alone, equipping `E`
with the induced partial order `a ≤ b ↔ ∃ c h, oadd a c h = b`. -/
@[instance_reducible]
def ofAxioms {E : Type*} (ax : EffectAlgebra.Axioms E) : EffectAlgebra E where
  toAxioms := ax
  toPartialOrder := ax.toPartialOrder
  le_iff_exists_oadd := ax.toPartialOrder_le_iff

@[simp] theorem ofAxioms_toAxioms {E : Type*} (ax : EffectAlgebra.Axioms E) :
    (ofAxioms ax).toAxioms = ax := (rfl)
theorem ofAxioms_zero {E : Type*} (ax : EffectAlgebra.Axioms E) :
    letI := ofAxioms ax; (0 : E) = @Zero.zero E ax.toZero := (rfl)
theorem ofAxioms_one {E : Type*} (ax : EffectAlgebra.Axioms E) :
    letI := ofAxioms ax; (1 : E) = @One.one E ax.toOne := (rfl)
theorem ofAxioms_orth_iff {E : Type*} (ax : EffectAlgebra.Axioms E) (a b : E) :
    @orth E (ofAxioms ax).toAxioms a b ↔ ax.orth a b := (Iff.rfl)
theorem ofAxioms_oadd {E : Type*} (ax : EffectAlgebra.Axioms E) (a b : E)
    (h : @orth E (ofAxioms ax).toAxioms a b) :
    @oadd E (ofAxioms ax).toAxioms a b h = ax.oadd a b ((ofAxioms_orth_iff ax a b).1 h) := (rfl)
theorem ofAxioms_compl {E : Type*} (ax : EffectAlgebra.Axioms E) (a : E) :
    @compl E (ofAxioms ax).toAxioms a = ax.compl a := (rfl)
@[simp] theorem ofAxioms_le_iff {E : Type*} (ax : EffectAlgebra.Axioms E) (a b : E) :
    @LE.le E (ofAxioms ax).toPartialOrder.toLE a b ↔
      ∃ (c : E) (h : ax.orth a c), ax.oadd a c h = b := (Iff.rfl)

/-! ### Order properties, boundedness, subtraction, and sharpness -/

section Order
variable {E : Type*} [EffectAlgebra E]

instance : IsBotZeroClass E where
  isBot_zero a := (le_iff_exists_oadd 0 a).2 ⟨a, orth_zero_left a, zero_oadd a _⟩

@[simp] theorem le_one (a : E) : a ≤ (1 : E) :=
  (le_iff_exists_oadd a 1).2 ⟨compl a, orth_compl a, oadd_compl a⟩
@[simp] theorem one_le_iff {a : E} : 1 ≤ a ↔ a = 1 :=
  ⟨fun h ↦ le_antisymm (le_one a) h, fun h ↦ h ▸ le_rfl⟩

/-- Every effect algebra carries a `BoundedOrder` with `⊥ = 0` and `⊤ = 1`. Defined as a `def`
rather than a global `instance` to avoid diamonds with `BooleanAlgebra` and `Set.Icc`. -/
@[expose, instance_reducible]
def toBoundedOrder (E : Type*) [EffectAlgebra E] : BoundedOrder E :=
  { toOrderBot := IsBotZeroClass.toOrderBot E, top := 1, le_top := le_one }

/-- Each summand lies below its orthogonal sum (left summand). -/
theorem le_oadd_left {a b : E} (h : orth a b) : a ≤ oadd a b h :=
  (le_iff_exists_oadd a (oadd a b h)).2 ⟨b, h, rfl⟩

/-- Each summand lies below its orthogonal sum (right summand). -/
theorem le_oadd_right {a b : E} (h : orth a b) : b ≤ oadd a b h :=
  (oadd_comm h) ▸ le_oadd_left (orth_symm h)

/-- If `a ⊥ b`, then `compl (a ⊕ b)` is orthogonal to `a`. -/
theorem orth_compl_oadd_left {a b : E} (h : orth a b) : orth (compl (oadd a b h)) a :=
  orth_of_orth_oadd_right h (orth_compl_left (oadd a b h))

/-- If `a ⊥ b`, then `compl (a ⊕ b) ⊕ a = compl b`. -/
theorem compl_oadd_oadd_left {a b : E} (h : orth a b) :
    oadd (compl (oadd a b h)) a (orth_compl_oadd_left h) = compl b := by
  have hs := orth_compl_left (oadd a b h)
  have h1 : oadd (oadd (compl (oadd a b h)) a (orth_compl_oadd_left h)) b
      (orth_oadd_left_of_orth_oadd_right h hs) = 1 :=
    (oadd_assoc_symm h hs).symm.trans (compl_oadd (oadd a b h) hs)
  exact eq_compl_of_oadd_eq_one_left (orth_oadd_left_of_orth_oadd_right h hs) h1

/-- Orthogonality is characterized by `a ⊥ b ↔ a ≤ compl b`. -/
theorem orth_iff_le_compl {a b : E} : orth a b ↔ a ≤ compl b := by
  refine ⟨fun h ↦ (le_iff_exists_oadd a (compl b)).2 ⟨compl (oadd a b h),
    orth_symm (orth_compl_oadd_left h), (oadd_comm _).trans (compl_oadd_oadd_left h)⟩, fun h ↦ ?_⟩
  rcases (le_iff_exists_oadd a (compl b)).1 h with ⟨c, hac, hsum⟩
  exact orth_symm (orth_of_orth_oadd_right hac (hsum.symm ▸ orth_compl b))

/-- Orthosupplementation reverses the partial order. -/
@[simp]
theorem compl_le_compl_iff {a b : E} : compl a ≤ compl b ↔ b ≤ a := by
  rw [← orth_iff_le_compl, orth_comm, orth_iff_le_compl, compl_compl]

/-- Orthosupplementation is antitone. -/
theorem compl_antitone : Antitone (compl : E → E) := fun _ _ h ↦ compl_le_compl_iff.2 h

/-- If `a ≤ b`, then `a` is orthogonal to `compl b`. -/
theorem orth_compl_of_le {a b : E} (h : a ≤ b) : orth a (compl b) :=
  orth_iff_le_compl.2 (by rwa [compl_compl])

/-- Computable orthogonal subtraction `b ⊖ a` defined for `a ≤ b` by `compl (a ⊕ compl b)`. -/
@[expose]
def osub (b a : E) (h : a ≤ b) : E := compl (oadd a (compl b) (orth_compl_of_le h))

/-- `a` is orthogonal to `osub b a h` whenever `a ≤ b`. -/
theorem orth_osub {a b : E} (h : a ≤ b) : orth a (osub b a h) :=
  orth_symm (orth_compl_oadd_left (orth_compl_of_le h))

/-- `a ⊕ (b ⊖ a) = b` whenever `a ≤ b`. -/
@[simp]
theorem oadd_osub {a b : E} (h : a ≤ b) : oadd a (osub b a h) (orth_osub h) = b :=
  (oadd_comm (orth_osub h)).trans
    ((compl_oadd_oadd_left (orth_compl_of_le h)).trans (compl_compl b))

/-- Uniqueness of orthogonal subtraction: if `a ⊕ c = b`, then `c = b ⊖ a`. -/
theorem eq_osub_of_oadd_eq {a b c : E} (hac : orth a c) (h : oadd a c hac = b) :
    c = osub b a ((le_iff_exists_oadd a b).2 ⟨c, hac, h⟩) :=
  oadd_left_cancel (h.trans (oadd_osub _).symm)

/-- `b ⊖ a = c` if and only if `a ⊥ c` and `a ⊕ c = b`. -/
theorem osub_eq_iff {a b c : E} (h : a ≤ b) :
    osub b a h = c ↔ ∃ hac : orth a c, oadd a c hac = b :=
  ⟨fun hEq ↦ hEq ▸ ⟨orth_osub h, oadd_osub h⟩, fun ⟨hac, hs⟩ ↦ (eq_osub_of_oadd_eq hac hs).symm⟩

@[simp] theorem osub_self (a : E) : osub a a le_rfl = 0 :=
  (eq_osub_of_oadd_eq (orth_zero_right a) (oadd_zero a (orth_zero_right a))).symm
@[simp] theorem osub_zero (a : E) : osub a 0 zero_le = a :=
  (eq_osub_of_oadd_eq (orth_zero_left a) (zero_oadd a (orth_zero_left a))).symm
@[simp] theorem one_osub (a : E) : osub 1 a (le_one a) = compl a :=
  (eq_osub_of_oadd_eq (orth_compl a) (oadd_compl a)).symm
@[simp] theorem osub_eq_zero_iff {a b : E} (h : a ≤ b) : osub b a h = 0 ↔ a = b :=
  ⟨fun h0 ↦
      ((oadd_congr rfl h0 (h' := orth_zero_right a)).trans (oadd_zero a _)).symm.trans
        (oadd_osub h),
    fun hEq ↦ by subst hEq; exact osub_self a⟩

/-- Downward closure (monotonicity) of orthogonality in both arguments. -/
theorem orth_mono {a₁ a₂ b₁ b₂ : E} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (h : orth a₂ b₂) :
    orth a₁ b₁ :=
  orth_iff_le_compl.2 (ha.trans ((orth_iff_le_compl.1 h).trans (compl_antitone hb)))

/-- Monotonicity of orthogonal addition in the first argument. -/
theorem oadd_le_oadd_left {a₁ a₂ b : E} (ha : a₁ ≤ a₂) (h₂ : orth a₂ b) :
    oadd a₁ b (orth_mono ha le_rfl h₂) ≤ oadd a₂ b h₂ := by
  rcases (le_iff_exists_oadd a₁ a₂).1 ha with ⟨c, hc, rfl⟩
  have hb : orth b (oadd a₁ c hc) := orth_symm h₂
  have hbc : orth (oadd a₁ b (orth_mono ha le_rfl h₂)) c := by
    rw [oadd_comm]; exact orth_oadd_left_of_orth_oadd_right hc hb
  refine (le_iff_exists_oadd _ _).2 ⟨c, hbc, ?_⟩
  rw [oadd_congr (oadd_comm _) rfl (h' := orth_oadd_left_of_orth_oadd_right hc hb),
    ← oadd_assoc_symm hc hb, oadd_comm h₂]

/-- Monotonicity of orthogonal addition in the second argument. -/
theorem oadd_le_oadd_right {a b₁ b₂ : E} (hb : b₁ ≤ b₂) (h₂ : orth a b₂) :
    oadd a b₁ (orth_mono le_rfl hb h₂) ≤ oadd a b₂ h₂ := by
  rw [oadd_comm (orth_mono le_rfl hb h₂), oadd_comm h₂]
  exact oadd_le_oadd_left hb (orth_symm h₂)

/-- Joint monotonicity of orthogonal addition in both arguments. -/
theorem oadd_le_oadd {a₁ a₂ b₁ b₂ : E} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (h₂ : orth a₂ b₂) :
    oadd a₁ b₁ (orth_mono ha hb h₂) ≤ oadd a₂ b₂ h₂ :=
  (oadd_le_oadd_left ha (orth_mono le_rfl hb h₂)).trans (oadd_le_oadd_right hb h₂)

/-- An element `a` is *sharp* if it is disjoint from its orthosupplement `compl a` (equivalently,
`0` is the only common lower bound of `a` and `compl a`). -/
def IsSharp (a : E) : Prop :=
  letI := IsBotZeroClass.toOrderBot E; Disjoint a (compl a)

/-- Elementwise characterization of sharpness: `a` is sharp if and only if `0` is the only common
lower bound of `a` and `compl a`. -/
theorem isSharp_iff {a : E} : IsSharp a ↔ ∀ b : E, b ≤ a → b ≤ compl a → b = 0 := by
  let := IsBotZeroClass.toOrderBot E
  exact ⟨fun h b hba hba' ↦ h.out b hba hba', fun h b hba hba' ↦ (h b hba hba').le⟩

/-- Sharpness is equivalent to `0` being the greatest lower bound of `{a, compl a}`. -/
theorem isSharp_iff_isGLB {a : E} : IsSharp a ↔ IsGLB ({a, compl a} : Set E) 0 := by
  rw [isSharp_iff]
  refine ⟨fun h ↦ ⟨fun _ _ ↦ zero_le, fun b hb ↦ (h b (hb (by simp)) (hb (by simp))).le⟩,
    fun h b hba hba' ↦ nonpos_iff_eq_zero.1 (h.right fun x hx ↦ ?_)⟩
  rcases Set.mem_insert_iff.1 hx with rfl | hx'
  · exact hba
  · rcases Set.mem_singleton_iff.1 hx' with rfl; exact hba'

@[simp] theorem isSharp_zero : IsSharp (0 : E) := by
  let := IsBotZeroClass.toOrderBot E; exact disjoint_bot_left
@[simp] theorem isSharp_compl_iff {a : E} : IsSharp (compl a) ↔ IsSharp a := by
  let := IsBotZeroClass.toOrderBot E
  simpa only [IsSharp, compl_compl] using (disjoint_comm (a := compl a) (b := a))
@[simp] theorem isSharp_one : IsSharp (1 : E) := by
  rw [← compl_zero, isSharp_compl_iff]; exact isSharp_zero

end Order
end EffectAlgebra

/-! ### Interval and Boolean effect algebras -/

section IntervalEffectAlgebra
variable {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

/-- The interval `[0, u]` (`0 ≤ u`) in a partially ordered abelian group as a Foulis–Bennett effect
algebra, with `orth a b ↔ (a : G) + (b : G) ≤ u`, `oadd a b _ = ⟨a + b, _⟩`, and
`compl a = ⟨u - a, _⟩`. Its partial order is definitionally the subtype order inherited from `G`. -/
@[expose, instance_reducible]
def intervalEffectAlgebra {u : G} (hu : 0 ≤ u) : EffectAlgebra (Set.Icc (0 : G) u) where
  zero := ⟨0, Set.left_mem_Icc.2 hu⟩
  one := ⟨u, Set.right_mem_Icc.2 hu⟩
  toPartialOrder := inferInstance
  orth a b := (a : G) + (b : G) ≤ u
  oadd a b h := ⟨(a : G) + (b : G), ⟨add_nonneg a.property.left b.property.left, h⟩⟩
  compl a := ⟨u - (a : G), ⟨sub_nonneg.2 a.property.right, sub_le_self u a.property.left⟩⟩
  orth_symm h := by simpa [add_comm] using h
  oadd_comm _ := Subtype.ext (add_comm _ _)
  orth_of_orth_oadd_right {a b c} _ ha :=
    (add_le_add le_rfl (le_add_of_nonneg_right c.property.left)).trans ha
  orth_oadd_left_of_orth_oadd_right _ ha := by simpa [add_assoc] using ha
  oadd_assoc_symm _ _ := Subtype.ext (add_assoc _ _ _).symm
  orth_compl _ := by simp
  oadd_compl _ := Subtype.ext (add_sub_cancel _ _)
  eq_compl_of_oadd_eq_one _ h := Subtype.ext (eq_sub_of_add_eq' (congrArg Subtype.val h))
  eq_zero_of_orth_one {a} h :=
    -- Here `orth a 1` unfolds to `(a : G) + u ≤ u`.
    Subtype.ext <| le_antisymm (add_le_iff_nonpos_left.1 h) a.property.left
  le_iff_exists_oadd a b := by
    refine ⟨fun hab ↦ ?_, fun ⟨c, _, hc⟩ ↦ hc ▸ le_add_of_nonneg_right c.property.left⟩
    refine ⟨⟨(b : G) - (a : G), ⟨sub_nonneg.2 hab,
      (sub_le_self _ a.property.left).trans b.property.right⟩⟩,
      ?_, Subtype.ext (add_sub_cancel _ _)⟩
    simpa [add_sub_cancel] using b.property.right

@[simp] theorem coe_intervalEffectAlgebra_zero {u : G} (hu : 0 ≤ u) :
    letI := intervalEffectAlgebra hu; ((0 : Set.Icc (0 : G) u) : G) = 0 := rfl
@[simp] theorem coe_intervalEffectAlgebra_one {u : G} (hu : 0 ≤ u) :
    letI := intervalEffectAlgebra hu; ((1 : Set.Icc (0 : G) u) : G) = u := rfl
@[simp] theorem intervalEffectAlgebra_orth_iff {u : G} (hu : 0 ≤ u) (a b : Set.Icc (0 : G) u) :
    @EffectAlgebra.orth _ (intervalEffectAlgebra hu).toAxioms a b ↔ (a : G) + (b : G) ≤ u := Iff.rfl
@[simp] theorem coe_intervalEffectAlgebra_oadd {u : G} (hu : 0 ≤ u) (a b : Set.Icc (0 : G) u)
    (h : @EffectAlgebra.orth _ (intervalEffectAlgebra hu).toAxioms a b) :
    ((@EffectAlgebra.oadd _ (intervalEffectAlgebra hu).toAxioms a b h : Set.Icc (0 : G) u) : G) =
      (a : G) + (b : G) := rfl
@[simp] theorem coe_intervalEffectAlgebra_compl {u : G} (hu : 0 ≤ u) (a : Set.Icc (0 : G) u) :
    ((@EffectAlgebra.compl _ (intervalEffectAlgebra hu).toAxioms a : Set.Icc (0 : G) u) : G) =
      u - (a : G) := rfl
@[simp] theorem coe_intervalEffectAlgebra_osub {u : G} (hu : 0 ≤ u) {a b : Set.Icc (0 : G) u}
    (h : a ≤ b) :
    ((@EffectAlgebra.osub _ (intervalEffectAlgebra hu) b a h : Set.Icc (0 : G) u) : G) =
      (b : G) - (a : G) := by
  unfold EffectAlgebra.osub
  rw [coe_intervalEffectAlgebra_compl, coe_intervalEffectAlgebra_oadd,
    coe_intervalEffectAlgebra_compl, add_comm (a : G), sub_add_eq_sub_sub, sub_sub_cancel]

end IntervalEffectAlgebra

section BooleanEffectAlgebra

/-- Every `BooleanAlgebra` is a Foulis–Bennett effect algebra with `0 = ⊥`, `1 = ⊤`,
`orth a b ↔ Disjoint a b`, `oadd a b _ = a ⊔ b`, and `compl a = aᶜ`. Defined as a `def` rather than
a global `instance` to avoid `Zero`/`One` diamonds on types such as `Set α`. -/
@[expose, instance_reducible]
def EffectAlgebra.ofBooleanAlgebra (B : Type*) [BooleanAlgebra B] : EffectAlgebra B where
  zero := ⊥
  one := ⊤
  toPartialOrder := inferInstance
  orth a b := Disjoint a b
  oadd a b _ := a ⊔ b
  compl a := aᶜ
  orth_symm h := h.symm
  oadd_comm _ := sup_comm _ _
  orth_of_orth_oadd_right _ ha := (disjoint_sup_right.1 ha).left
  orth_oadd_left_of_orth_oadd_right hbc ha :=
    disjoint_sup_left.2 ⟨(disjoint_sup_right.1 ha).right, hbc⟩
  oadd_assoc_symm _ _ := (sup_assoc _ _ _).symm
  orth_compl _ := disjoint_compl_right
  oadd_compl _ := sup_compl_eq_top
  eq_compl_of_oadd_eq_one {a b} h h1 :=
    (IsCompl.mk h.symm (codisjoint_iff.2 ((sup_comm b a).trans h1))).eq_compl
  eq_zero_of_orth_one h := disjoint_top.1 h
  le_iff_exists_oadd a b :=
    ⟨fun hab ↦ ⟨b \ a, disjoint_sdiff_self_right, by rw [sup_sdiff_self_right, sup_eq_right.2 hab]⟩,
      fun ⟨_, _, hc⟩ ↦ hc ▸ le_sup_left⟩

@[simp] theorem EffectAlgebra.ofBooleanAlgebra_zero (B : Type*) [BooleanAlgebra B] :
    letI := EffectAlgebra.ofBooleanAlgebra B; (0 : B) = ⊥ := rfl
@[simp] theorem EffectAlgebra.ofBooleanAlgebra_one (B : Type*) [BooleanAlgebra B] :
    letI := EffectAlgebra.ofBooleanAlgebra B; (1 : B) = ⊤ := rfl
@[simp] theorem EffectAlgebra.ofBooleanAlgebra_orth_iff {B : Type*} [BooleanAlgebra B] (a b : B) :
    @EffectAlgebra.orth B (EffectAlgebra.ofBooleanAlgebra B).toAxioms a b ↔ Disjoint a b := Iff.rfl
@[simp] theorem EffectAlgebra.ofBooleanAlgebra_oadd {B : Type*} [BooleanAlgebra B] (a b : B)
    (h : @EffectAlgebra.orth B (EffectAlgebra.ofBooleanAlgebra B).toAxioms a b) :
    @EffectAlgebra.oadd B (EffectAlgebra.ofBooleanAlgebra B).toAxioms a b h = a ⊔ b := rfl
@[simp] theorem EffectAlgebra.ofBooleanAlgebra_compl {B : Type*} [BooleanAlgebra B] (a : B) :
    @EffectAlgebra.compl B (EffectAlgebra.ofBooleanAlgebra B).toAxioms a = aᶜ := rfl
@[simp] theorem EffectAlgebra.ofBooleanAlgebra_osub {B : Type*} [BooleanAlgebra B] {a b : B}
    (h : a ≤ b) : @EffectAlgebra.osub B (EffectAlgebra.ofBooleanAlgebra B) b a h = b \ a := by
  unfold EffectAlgebra.osub
  rw [ofBooleanAlgebra_compl, ofBooleanAlgebra_oadd, ofBooleanAlgebra_compl,
    compl_sup, _root_.compl_compl, sdiff_eq, inf_comm]

/-- Every element of a Boolean algebra is sharp in its associated effect algebra. -/
theorem EffectAlgebra.isSharp_ofBooleanAlgebra {B : Type*} [BooleanAlgebra B] (a : B) :
    @EffectAlgebra.IsSharp B (EffectAlgebra.ofBooleanAlgebra B) a := disjoint_compl_right

end BooleanEffectAlgebra

/-! ### Gudder–Greechie sequential effect algebras -/

/-- A Gudder–Greechie sequential effect algebra: an `EffectAlgebra` equipped with a total
sequential product `seqProd` satisfying additivity in the second argument, the left unit law,
symmetry of zero products, and the Gudder–Greechie commutation axioms. -/
class SequentialEffectAlgebra (E : Type*) extends EffectAlgebra E where
  /-- The total sequential product `a & b`. -/
  seqProd : E → E → E
  /-- Orthogonality is preserved in the second argument of `seqProd`. -/
  orth_seqProd : ∀ (a : E) {b c : E}, EffectAlgebra.orth b c →
    EffectAlgebra.orth (seqProd a b) (seqProd a c)
  /-- Additivity of `seqProd` in the second argument. -/
  seqProd_oadd : ∀ (a : E) {b c : E} (h : EffectAlgebra.orth b c),
    seqProd a (EffectAlgebra.oadd b c h) =
      EffectAlgebra.oadd (seqProd a b) (seqProd a c) (orth_seqProd a h)
  /-- Left unit law: `1 & a = a`. -/
  one_seqProd : ∀ a : E, seqProd 1 a = a
  /-- Symmetry of zero products: `a & b = 0` implies `b & a = 0`. -/
  seqProd_eq_zero_symm : ∀ {a b : E}, seqProd a b = 0 → seqProd b a = 0
  /-- Commutation with `b` implies commutation with `compl b`. -/
  seqComm_compl : ∀ {a b : E}, seqProd a b = seqProd b a →
    seqProd a (EffectAlgebra.compl b) = seqProd (EffectAlgebra.compl b) a
  /-- Associativity when the first two factors commute: `(a & b) & c = a & (b & c)`. -/
  seqProd_assoc_of_seqComm : ∀ {a b : E} (c : E), seqProd a b = seqProd b a →
    seqProd (seqProd a b) c = seqProd a (seqProd b c)
  /-- Commutation is closed under sequential products. -/
  seqComm_seqProd : ∀ {a b c : E}, seqProd a b = seqProd b a → seqProd a c = seqProd c a →
    seqProd a (seqProd b c) = seqProd (seqProd b c) a
  /-- Commutation is closed under orthogonal sums. -/
  seqComm_oadd : ∀ {a b c : E} (h : EffectAlgebra.orth b c),
    seqProd a b = seqProd b a → seqProd a c = seqProd c a →
    seqProd a (EffectAlgebra.oadd b c h) = seqProd (EffectAlgebra.oadd b c h) a

namespace SequentialEffectAlgebra
open EffectAlgebra
variable {E : Type*} [SequentialEffectAlgebra E]

/-- Sequential commutation `a | b`: `seqProd a b = seqProd b a`. -/
def SeqComm (a b : E) : Prop := seqProd a b = seqProd b a

/-- Unfolding characterization of sequential commutation. -/
theorem seqComm_iff {a b : E} : SeqComm a b ↔ seqProd a b = seqProd b a := Iff.rfl
@[simp] theorem SeqComm.refl (a : E) : SeqComm a a := Eq.refl (seqProd a a)
theorem SeqComm.symm {a b : E} (h : SeqComm a b) : SeqComm b a := Eq.symm h
/-- Commutation with `b` implies commutation with `compl b`. -/
theorem SeqComm.compl_right {a b : E} (h : SeqComm a b) : SeqComm a (compl b) := seqComm_compl h
/-- Commutation is closed under sequential products in the right argument. -/
theorem SeqComm.seqProd_right {a b c : E} (hab : SeqComm a b) (hac : SeqComm a c) :
    SeqComm a (seqProd b c) := seqComm_seqProd hab hac
/-- Commutation is closed under orthogonal sums in the right argument. -/
theorem SeqComm.oadd_right {a b c : E} (hbc : orth b c) (hab : SeqComm a b) (hac : SeqComm a c) :
    SeqComm a (oadd b c hbc) := seqComm_oadd hbc hab hac
/-- Associativity of `seqProd` when the first two factors commute. -/
theorem SeqComm.seqProd_assoc {a b : E} (h : SeqComm a b) (c : E) :
    seqProd (seqProd a b) c = seqProd a (seqProd b c) := seqProd_assoc_of_seqComm c h

@[simp] theorem seqProd_zero (a : E) : seqProd a 0 = 0 := by
  refine (oadd_eq_left_iff (orth_seqProd a (orth_zero_left 0))).1 ?_
  rw [← seqProd_oadd a (orth_zero_left 0), zero_oadd]
@[simp] theorem zero_seqProd (a : E) : seqProd 0 a = 0 := seqProd_eq_zero_symm (seqProd_zero a)
@[simp] theorem SeqComm.zero_right (a : E) : SeqComm a 0 := by
  rw [seqComm_iff, seqProd_zero, zero_seqProd]
@[simp] theorem SeqComm.zero_left (a : E) : SeqComm 0 a := (SeqComm.zero_right a).symm
@[simp] theorem SeqComm.one_right (a : E) : SeqComm a 1 := by
  simpa only [compl_zero] using (SeqComm.zero_right a).compl_right
@[simp] theorem SeqComm.one_left (a : E) : SeqComm 1 a := (SeqComm.one_right a).symm
@[simp] theorem seqProd_one (a : E) : seqProd a 1 = a := (SeqComm.one_right a).trans (one_seqProd a)

/-- Partition of `a` by `b` and `compl b`: `(a & b) ⊕ (a & compl b) = a`. -/
theorem oadd_seqProd_seqProd_compl (a b : E) :
    oadd (seqProd a b) (seqProd a (compl b)) (orth_seqProd a (orth_compl b)) = a := by
  rw [← seqProd_oadd a (orth_compl b), oadd_compl, seqProd_one]

/-- The sequential product lies below its first factor: `a & b ≤ a`. -/
theorem seqProd_le_left (a b : E) : seqProd a b ≤ a := by
  have h := le_oadd_left (orth_seqProd a (orth_compl b))
  rwa [oadd_seqProd_seqProd_compl] at h

/-- If `a` and `b` commute, then `a & b ≤ b`. -/
theorem seqProd_le_right_of_seqComm {a b : E} (h : SeqComm a b) : seqProd a b ≤ b :=
  h ▸ seqProd_le_left b a

/-- The map `b ↦ a & b` is monotone. -/
theorem seqProd_mono_right (a : E) : Monotone (seqProd a) := by
  intro b c hbc
  rcases (le_iff_exists_oadd b c).1 hbc with ⟨d, hbd, rfl⟩
  rw [seqProd_oadd a hbd]
  exact le_oadd_left (orth_seqProd a hbd)

/-- `seqProd` preserves orthogonal subtraction in its second argument. -/
theorem seqProd_osub (a : E) {b c : E} (h : b ≤ c) :
    seqProd a (osub c b h) = osub (seqProd a c) (seqProd a b) (seqProd_mono_right a h) := by
  refine eq_osub_of_oadd_eq (orth_seqProd a (orth_osub h)) ?_
  rw [← seqProd_oadd a (orth_osub h), oadd_osub h]

/-- A vanishing sequential product forces orthogonality: `a & b = 0` implies `a ⊥ b`. -/
theorem orth_of_seqProd_eq_zero {a b : E} (h : seqProd a b = 0) : orth a b := by
  have hcomm : SeqComm a b := h.trans (seqProd_eq_zero_symm h).symm
  have ha : seqProd a (compl b) = a :=
    ((oadd_congr h rfl (h' := orth_zero_left _)).trans (zero_oadd _ _)).symm.trans
      (oadd_seqProd_seqProd_compl a b)
  exact orth_iff_le_compl.2
    (by rw [← ha, seqComm_iff.1 hcomm.compl_right]; exact seqProd_le_left (compl b) a)

/-- If `b & a = b`, then `b ≤ a`. -/
theorem le_of_seqProd_eq_left {a b : E} (h : seqProd b a = b) : b ≤ a := by
  have h0 : seqProd b (compl a) = 0 :=
    (oadd_eq_left_iff _).1 ((oadd_seqProd_seqProd_compl b a).trans h.symm)
  simpa [EffectAlgebra.compl_compl] using orth_iff_le_compl.1 (orth_of_seqProd_eq_zero h0)

private theorem seqProd_and_comm_of_compl_zero {a b : E} (ha : seqProd a (compl a) = 0)
    (hba : b ≤ a) : seqProd b a = b ∧ SeqComm a b := by
  have ha'b : seqProd (compl a) b = 0 :=
    nonpos_iff_eq_zero.1 ((seqProd_mono_right _ hba).trans (seqProd_eq_zero_symm ha).le)
  have hba' : seqProd b (compl a) = 0 := seqProd_eq_zero_symm ha'b
  have hba_eq : seqProd b a = b :=
    ((oadd_congr rfl hba' (h' := orth_zero_right _)).trans (oadd_zero _ _)).symm.trans
      (oadd_seqProd_seqProd_compl b a)
  have hcomm_ba : SeqComm b a := by
    simpa only [EffectAlgebra.compl_compl] using (seqComm_iff.2 (hba'.trans ha'b.symm)).compl_right
  exact ⟨hba_eq, hcomm_ba.symm⟩

/-- An element `a` is sharp if and only if `a & compl a = 0`. -/
theorem isSharp_iff_seqProd_compl_eq_zero {a : E} : IsSharp a ↔ seqProd a (compl a) = 0 := by
  rw [isSharp_iff]
  refine ⟨fun ha ↦ ha _ (seqProd_le_left a _)
    (seqProd_le_right_of_seqComm (SeqComm.refl a).compl_right), fun ha b hba hba' ↦ ?_⟩
  obtain ⟨hba_eq, hcomm⟩ := seqProd_and_comm_of_compl_zero ha hba
  exact nonpos_iff_eq_zero.1 ((hcomm.trans hba_eq) ▸ (seqProd_mono_right a hba').trans ha.le)

/-- **Gudder–Greechie sharpness characterization:** an element `a` of a sequential effect algebra is
sharp if and only if it is sequentially idempotent (`a & a = a`). -/
theorem isSharp_iff_seqProd_self {a : E} : IsSharp a ↔ seqProd a a = a := by
  rw [isSharp_iff_seqProd_compl_eq_zero]
  exact ⟨fun h0 ↦
      ((oadd_congr rfl h0 (h' := orth_zero_right _)).trans (oadd_zero _ _)).symm.trans
        (oadd_seqProd_seqProd_compl a a),
    fun haa ↦ (oadd_eq_left_iff _).1 ((oadd_seqProd_seqProd_compl a a).trans haa.symm)⟩

/-- A sharp element commutes with every element below it. -/
theorem seqComm_of_isSharp_of_le {a b : E} (ha : IsSharp a) (hba : b ≤ a) : SeqComm a b :=
  (seqProd_and_comm_of_compl_zero (isSharp_iff_seqProd_compl_eq_zero.1 ha) hba).right

/-- For a sharp element `a`, `a & b = b` if and only if `b ≤ a`. -/
theorem seqProd_eq_right_iff_le_of_isSharp {a b : E} (ha : IsSharp a) : seqProd a b = b ↔ b ≤ a :=
  ⟨fun h ↦ h ▸ seqProd_le_left a b, fun hba ↦ by
    obtain ⟨hba_eq, hcomm⟩ :=
      seqProd_and_comm_of_compl_zero (isSharp_iff_seqProd_compl_eq_zero.1 ha) hba
    exact hcomm.trans hba_eq⟩

/-- For a sharp element `a`, `b & a = b` if and only if `b ≤ a`. -/
theorem seqProd_eq_left_iff_le_of_isSharp {a b : E} (ha : IsSharp a) : seqProd b a = b ↔ b ≤ a :=
  ⟨le_of_seqProd_eq_left, fun hba ↦
    (seqProd_and_comm_of_compl_zero (isSharp_iff_seqProd_compl_eq_zero.1 ha) hba).left⟩

end SequentialEffectAlgebra

/-! ### Unit-interval and Boolean sequential effect algebras -/

section UnitIntervalSequentialEffectAlgebra
variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]

/-- The unit interval `Set.Icc (0 : R) 1` in any partially ordered commutative ring is a
Gudder–Greechie sequential effect algebra under multiplication, extending `Set.Icc`'s existing
`Zero`, `One`, and `PartialOrder` instances without diamonds. -/
instance instSequentialEffectAlgebraIccUnit : SequentialEffectAlgebra (Set.Icc (0 : R) 1) where
  toEffectAlgebra := intervalEffectAlgebra (zero_le_one : (0 : R) ≤ 1)
  seqProd a b := a * b
  orth_seqProd a {b c} h := by
    refine (intervalEffectAlgebra_orth_iff (zero_le_one : (0 : R) ≤ 1) _ _).2 ?_
    rw [Set.Icc.coe_mul, Set.Icc.coe_mul, ← mul_add]
    exact (mul_le_mul_of_nonneg_left
      ((intervalEffectAlgebra_orth_iff (zero_le_one : (0 : R) ≤ 1) b c).1 h)
      a.property.left).trans ((mul_one (a : R)).le.trans a.property.right)
  seqProd_oadd a _ _ _ := Subtype.ext (mul_add (a : R) _ _)
  one_seqProd a := Subtype.ext (one_mul (a : R))
  seqProd_eq_zero_symm h := Subtype.ext <| by rw [mul_comm]; exact congrArg Subtype.val h
  seqComm_compl _ := Subtype.ext (mul_comm _ _)
  seqProd_assoc_of_seqComm _ _ := Subtype.ext (mul_assoc _ _ _)
  seqComm_seqProd _ _ := Subtype.ext (mul_comm _ _)
  seqComm_oadd _ _ _ := Subtype.ext (mul_comm _ _)

@[simp] theorem coe_iccUnit_seqProd (a b : Set.Icc (0 : R) 1) :
    ((SequentialEffectAlgebra.seqProd a b : Set.Icc (0 : R) 1) : R) = (a : R) * (b : R) := rfl
@[simp] theorem iccUnit_seqComm (a b : Set.Icc (0 : R) 1) : SequentialEffectAlgebra.SeqComm a b :=
  Subtype.ext (mul_comm (a : R) (b : R))

end UnitIntervalSequentialEffectAlgebra

section BooleanSequentialEffectAlgebra

/-- Every `BooleanAlgebra` is a Gudder–Greechie sequential effect algebra with
`seqProd a b = a ⊓ b`. Defined as a `def` rather than a global `instance` to avoid `Zero`/`One`
diamonds on types such as `Set α`. -/
@[expose, instance_reducible]
def SequentialEffectAlgebra.ofBooleanAlgebra (B : Type*) [BooleanAlgebra B] :
    SequentialEffectAlgebra B where
  toEffectAlgebra := EffectAlgebra.ofBooleanAlgebra B
  seqProd a b := a ⊓ b
  orth_seqProd _ _ _ h := h.mono inf_le_right inf_le_right
  seqProd_oadd a _ _ _ := inf_sup_left a _ _
  one_seqProd a := top_inf_eq a
  seqProd_eq_zero_symm h := (inf_comm _ _).trans h
  seqComm_compl _ := inf_comm _ _
  seqProd_assoc_of_seqComm _ _ := inf_assoc _ _ _
  seqComm_seqProd _ _ := inf_comm _ _
  seqComm_oadd _ _ _ := inf_comm _ _

@[simp] theorem SequentialEffectAlgebra.ofBooleanAlgebra_seqProd {B : Type*} [BooleanAlgebra B]
    (a b : B) :
    @SequentialEffectAlgebra.seqProd B (SequentialEffectAlgebra.ofBooleanAlgebra B) a b = a ⊓ b :=
  rfl

end BooleanSequentialEffectAlgebra

/-! ### Concrete examples and counterexamples -/

section ConcreteExamples
open EffectAlgebra SequentialEffectAlgebra

/-- Diamond check: `Zero`, `One`, and `PartialOrder` from `instSequentialEffectAlgebraIccUnit`
agree definitionally with Mathlib's instances on `Set.Icc (0 : R) 1`. -/
example {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] :
    (inferInstance : SequentialEffectAlgebra (Set.Icc (0 : R) 1)).toZero = Set.Icc.instZero ∧
      (inferInstance : SequentialEffectAlgebra (Set.Icc (0 : R) 1)).toOne = Set.Icc.instOne ∧
      (inferInstance : SequentialEffectAlgebra (Set.Icc (0 : R) 1)).toPartialOrder =
        Subtype.partialOrder (· ∈ Set.Icc (0 : R) 1) := ⟨rfl, rfl, rfl⟩

/-- Concrete check in `[0, 1] ⊂ ℝ`: `3/4` and `1/2` are not orthogonal, and
`(3/4) & (1/2) = 3/8`. -/
example :
    let a : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num⟩
    let b : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    ¬ orth a b ∧ seqProd a b = ⟨3 / 8, by norm_num⟩ :=
  ⟨by rw [intervalEffectAlgebra_orth_iff (zero_le_one : (0 : ℝ) ≤ 1)]; norm_num,
    Subtype.ext (by rw [coe_iccUnit_seqProd]; norm_num)⟩

/-- Non-sharpness example in `[0, 1] ⊂ ℝ`: `1/2` is not sharp (`1/2 ≤ 1/2`, `1/2 ≤ compl (1/2)`,
`(1/2) & (1/2) = 1/4 ≠ 1/2`), and `orth (1/2) (1/2)` does not imply `(1/2) & (1/2) = 0`. -/
example :
    let h : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    h ≤ h ∧ h ≤ EffectAlgebra.compl h ∧ ¬ IsSharp h ∧ seqProd h h = ⟨1 / 4, by norm_num⟩ ∧
      seqProd h h ≠ h ∧ orth h h ∧ seqProd h h ≠ 0 := by
  dsimp only; set h : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hle : h ≤ EffectAlgebra.compl h := Subtype.coe_le_coe.1
    (by rw [coe_intervalEffectAlgebra_compl (zero_le_one : (0 : ℝ) ≤ 1)]; norm_num [h])
  refine ⟨le_rfl, hle, fun hs ↦ ?_, Subtype.ext (by rw [coe_iccUnit_seqProd]; norm_num [h]),
    fun heq ↦ ?_, by rw [intervalEffectAlgebra_orth_iff (zero_le_one : (0 : ℝ) ≤ 1)]; norm_num [h],
    fun h0 ↦ ?_⟩
  · have hval := congrArg Subtype.val (isSharp_iff.1 hs h le_rfl hle)
    rw [Set.Icc.coe_zero] at hval; norm_num [h] at hval
  · have hval := congrArg Subtype.val heq; rw [coe_iccUnit_seqProd] at hval; norm_num [h] at hval
  · have hval := congrArg Subtype.val h0
    rw [coe_iccUnit_seqProd, Set.Icc.coe_zero] at hval; norm_num [h] at hval

/-- Necessity of `0 ≤ u`: `Set.Icc (0 : ℤ) (-1)` is empty and admits no `EffectAlgebra`. -/
example : IsEmpty (EffectAlgebra (Set.Icc (0 : ℤ) (-1))) :=
  ⟨fun ea ↦ by linarith [ea.toZero.zero.property.left, ea.toZero.zero.property.right]⟩

/-- General interval check (`u = 2 : ℤ`): the element `x = ⟨1, _⟩` of `[0, 2]` satisfies `x ⊥ x`,
`x ⊕ x = 1` (the effect-algebra unit, with value `2`), `compl x = x`, and is not sharp. -/
example :
    let _ : EffectAlgebra (Set.Icc (0 : ℤ) 2) := intervalEffectAlgebra (by decide : (0 : ℤ) ≤ 2)
    let x : Set.Icc (0 : ℤ) 2 := ⟨1, by decide⟩
    ∃ h : orth x x, oadd x x h = 1 ∧ EffectAlgebra.compl x = x ∧ ¬ IsSharp x := by
  let _ : EffectAlgebra (Set.Icc (0 : ℤ) 2) := intervalEffectAlgebra (by decide : (0 : ℤ) ≤ 2)
  set x : Set.Icc (0 : ℤ) 2 := ⟨1, by decide⟩
  have hle : x ≤ EffectAlgebra.compl x :=
    Subtype.coe_le_coe.1 (by rw [coe_intervalEffectAlgebra_compl]; decide)
  refine ⟨(intervalEffectAlgebra_orth_iff _ _ _).2 (by decide),
    Subtype.ext (by rw [coe_intervalEffectAlgebra_oadd, coe_intervalEffectAlgebra_one]; decide),
    Subtype.ext (by rw [coe_intervalEffectAlgebra_compl]; decide), fun hs ↦ ?_⟩
  have hval := congrArg Subtype.val (isSharp_iff.1 hs x le_rfl hle)
  rw [coe_intervalEffectAlgebra_zero] at hval; exact absurd hval (by decide)

/-- Concrete Boolean sequential effect algebra check on `Bool`. -/
example :
    let _ : SequentialEffectAlgebra Bool := SequentialEffectAlgebra.ofBooleanAlgebra Bool
    (∃ h : orth false true, oadd false true h = true) ∧ ¬ orth true true ∧
      seqProd true false = false ∧ ∀ a : Bool, IsSharp a := by
  let _ : SequentialEffectAlgebra Bool := SequentialEffectAlgebra.ofBooleanAlgebra Bool
  refine ⟨⟨(ofBooleanAlgebra_orth_iff _ _).2 disjoint_bot_left, ofBooleanAlgebra_oadd _ _ _⟩,
    fun h ↦ Bool.noConfusion (disjoint_self.1 ((ofBooleanAlgebra_orth_iff _ _).1 h)),
    SequentialEffectAlgebra.ofBooleanAlgebra_seqProd _ _, isSharp_ofBooleanAlgebra⟩

private inductive MO2 : Type | zero | one | a | a' | b | b' deriving DecidableEq
private def MO2.orthB : MO2 → MO2 → Bool
  | .zero, _ | _, .zero | .a, .a' | .a', .a | .b, .b' | .b', .b => true
  | _, _ => false
private def MO2.addRaw : MO2 → MO2 → MO2
  | .zero, y => y | x, .zero => x | _, _ => .one
private def MO2.complRaw : MO2 → MO2
  | .zero => .one | .one => .zero | .a => .a' | .a' => .a | .b => .b' | .b' => .b
@[instance_reducible]
private def mo2Axioms : EffectAlgebra.Axioms MO2 where
  zero := .zero; one := .one; orth x y := MO2.orthB x y = true
  oadd x y _ := MO2.addRaw x y; compl := MO2.complRaw
  orth_symm {x y} h := by cases x <;> cases y <;> simp [MO2.orthB] at h ⊢
  oadd_comm {x y} h := by cases x <;> cases y <;> simp [MO2.orthB, MO2.addRaw] at h ⊢
  orth_of_orth_oadd_right {x y z} hbc ha := by
    cases y <;> cases z <;> simp [MO2.orthB, MO2.addRaw] at hbc ha ⊢ <;> cases x <;> simp at ha ⊢
  orth_oadd_left_of_orth_oadd_right {x y z} hbc ha := by
    cases y <;> cases z <;> simp [MO2.orthB, MO2.addRaw] at hbc ha ⊢ <;> cases x <;> simp at ha ⊢
  oadd_assoc_symm {x y z} hbc ha := by
    cases y <;> cases z <;> simp [MO2.orthB, MO2.addRaw] at hbc ha ⊢ <;> cases x <;> simp at ha ⊢
  orth_compl x := by cases x <;> rfl
  oadd_compl x := by cases x <;> rfl
  eq_compl_of_oadd_eq_one {x y} h h1 := by
    cases x <;> cases y <;> simp [MO2.orthB, MO2.addRaw, MO2.complRaw] at h h1 ⊢
  eq_zero_of_orth_one {x} h := by cases x <;> simp [MO2.orthB] at h ⊢; rfl

@[instance_reducible]
private def mo2EffectAlgebra : EffectAlgebra MO2 := ofAxioms mo2Axioms
private theorem mo2EffectAlgebra_orth_iff (x y : MO2) :
    @orth MO2 mo2EffectAlgebra.toAxioms x y ↔ MO2.orthB x y = true :=
  ofAxioms_orth_iff mo2Axioms x y
private theorem mo2EffectAlgebra_oadd (x y : MO2) (h : @orth MO2 mo2EffectAlgebra.toAxioms x y) :
    @oadd MO2 mo2EffectAlgebra.toAxioms x y h = MO2.addRaw x y := ofAxioms_oadd mo2Axioms x y h
private theorem mo2EffectAlgebra_zero :
    letI := mo2EffectAlgebra; (0 : MO2) = MO2.zero := ofAxioms_zero mo2Axioms
private theorem mo2EffectAlgebra_compl (x : MO2) :
    @EffectAlgebra.compl MO2 mo2EffectAlgebra.toAxioms x = MO2.complRaw x :=
  ofAxioms_compl mo2Axioms x

/-- Not every effect algebra is sequential: the six-element Foulis–Bennett effect algebra `MO2`
(built via `EffectAlgebra.ofAxioms`) admits no `SequentialEffectAlgebra` structure extending it. -/
example : ¬ ∃ s : SequentialEffectAlgebra MO2, s.toEffectAlgebra = mo2EffectAlgebra := by
  rintro ⟨s, hs⟩
  cases s with
  | @mk ea sp horth hoadd hone hzero hcc hassoc hcs hca =>
    dsimp only at hs; subst hs
    let _ : SequentialEffectAlgebra MO2 :=
      @SequentialEffectAlgebra.mk MO2 mo2EffectAlgebra sp horth hoadd hone hzero hcc hassoc hcs hca
    have hle : sp MO2.a MO2.b ≤ MO2.a := seqProd_le_left MO2.a MO2.b
    rcases (le_iff_exists_oadd (sp MO2.a MO2.b) MO2.a).1 hle with ⟨c, hc, hsum⟩
    have hcases : sp MO2.a MO2.b = MO2.zero ∨ sp MO2.a MO2.b = MO2.a := by
      generalize sp MO2.a MO2.b = x at hc hsum ⊢
      rw [mo2EffectAlgebra_orth_iff] at hc; rw [mo2EffectAlgebra_oadd] at hsum
      cases x <;> cases c <;> simp [MO2.orthB, MO2.addRaw] at hc hsum ⊢
    rcases hcases with h0 | ha
    · have horth_ab := orth_of_seqProd_eq_zero (h0.trans mo2EffectAlgebra_zero.symm)
      rw [mo2EffectAlgebra_orth_iff] at horth_ab; cases horth_ab
    · have h0' : sp MO2.a (EffectAlgebra.compl MO2.b) = 0 :=
        (oadd_eq_left_iff _).1 ((oadd_seqProd_seqProd_compl MO2.a MO2.b).trans ha.symm)
      have horth_ab' := orth_of_seqProd_eq_zero h0'
      rw [mo2EffectAlgebra_compl, mo2EffectAlgebra_orth_iff] at horth_ab'; cases horth_ab'

end ConcreteExamples
end TauCeti
