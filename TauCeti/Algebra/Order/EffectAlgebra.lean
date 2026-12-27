/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Interval.Set.Instances
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Effect algebras and sequential effect algebras

An effect can be added to another effect only when the result is still an effect.
`TauCeti.EffectAlgebra` records this domain as `Orth a b`. The argument of `oplus` is a
proof of membership in the domain. By contrast, a measurement followed by a second
measurement gives a total operation `seqProd a b`, with `a` first.

* `TauCeti.EffectAlgebra.orthocompl` assigns the unique supplement to the unit.
  The identity `a ⊕ (a ⊕ b)′ = b′` gives cancellation and characterizes orthogonality.
* `TauCeti.EffectAlgebra.le` orders effects by extension. Install `toPartialOrder` and
  `toBoundedOrder` locally to use order notation. This keeps the inherited order on an
  interval available for comparison via `interval_le_iff`.
* `TauCeti.EffectAlgebra.interval` constructs the model on `Set.Icc 0 u` in an ordered
  cancellative commutative additive monoid with differences for comparable pairs.
  This includes ordered abelian groups. With ordered subtraction the supplement is `u - a`.
* `TauCeti.SequentialEffectAlgebra` adds the Gudder–Greechie laws. The product is
  monotone in its second argument and bounded above by its first. The commutative
  model `SequentialEffectAlgebra.unitInterval` uses Mathlib's
  `Set.Icc.instCommMonoidWithZero` on `[0, 1]`.

## References

* D. J. Foulis and M. K. Bennett, *Effect algebras and unsharp quantum logics*, Foundations of
  Physics 24 (1994), 1331–1352.
* S. Gudder and R. Greechie, *Sequential products on effect algebras*, Reports on Mathematical
  Physics 49 (2002), 87–111.
-/

public section

namespace TauCeti

/-- A Foulis–Bennett effect algebra. The sum of orthogonal elements is commutative and
associative where defined. Each element has a unique supplement to the unit, and only
zero can be added to the unit. The unit and zero may coincide. -/
class EffectAlgebra (E : Type*) extends Zero E, One E where
  /-- Orthogonality means that the sum is defined. -/
  Orth : E → E → Prop
  /-- The sum of two orthogonal elements. -/
  oplus : ∀ {a b : E}, Orth a b → E
  /-- Orthogonality is symmetric. -/
  orth_symm : ∀ {a b : E}, Orth a b → Orth b a
  /-- Orthogonal sum is commutative. -/
  oplus_comm : ∀ {a b : E} (h : Orth a b), oplus h = oplus (orth_symm h)
  /-- If `a ⊕ (b ⊕ c)` exists, then `a ⊕ b` exists. -/
  orth_of_orth_oplus : ∀ {a b c : E} (hbc : Orth b c), Orth a (oplus hbc) → Orth a b
  /-- If `a ⊕ (b ⊕ c)` exists, then `(a ⊕ b) ⊕ c` exists. -/
  oplus_orth_of_orth_oplus : ∀ {a b c : E} (hbc : Orth b c) (h : Orth a (oplus hbc)),
    Orth (oplus (orth_of_orth_oplus hbc h)) c
  /-- Reassociation preserves the sum. -/
  oplus_assoc_symm : ∀ {a b c : E} (hbc : Orth b c) (h : Orth a (oplus hbc)),
    oplus h = oplus (oplus_orth_of_orth_oplus hbc h)
  /-- Every element has a unique orthocomplement. -/
  existsUnique_orthocompl : ∀ a : E, ∃! b : E, ∃ h : Orth a b, oplus h = 1
  /-- Only zero is orthogonal to the unit. -/
  eq_zero_of_orth_one : ∀ {a : E}, Orth a 1 → a = 0

namespace EffectAlgebra

section Basic

variable {E : Type*} [EffectAlgebra E]

attribute [symm] orth_symm

instance : Std.Symm (Orth (E := E)) where
  symm _ _ := orth_symm

/-- Transport a sum across equalities of both inputs, independently of their proofs. -/
theorem oplus_congr {a₁ a₂ b₁ b₂ : E} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h₁ : Orth a₁ b₁) (h₂ : Orth a₂ b₂) : oplus h₁ = oplus h₂ := by
  cases ha
  cases hb
  rfl

/-- If `(a ⊕ b) ⊕ c` exists, then `b ⊕ c` exists. -/
theorem orth_of_oplus_orth {a b c : E} (hab : Orth a b) (h : Orth (oplus hab) c) :
    Orth b c :=
  orth_symm (orth_of_orth_oplus (orth_symm hab) (by rw [← oplus_comm hab]; exact orth_symm h))

/-- If `(a ⊕ b) ⊕ c` exists, then `a ⊕ (b ⊕ c)` exists. -/
theorem orth_oplus_of_oplus_orth {a b c : E} (hab : Orth a b) (h : Orth (oplus hab) c) :
    Orth a (oplus (orth_of_oplus_orth hab h)) := by
  have hc := orth_symm h
  rw [oplus_comm hab] at hc
  rw [oplus_comm (orth_of_oplus_orth hab h)]
  exact orth_symm (oplus_orth_of_orth_oplus (orth_symm hab) hc)

/-- Left-associated sums agree with their right-associated forms. -/
theorem oplus_assoc {a b c : E} (hab : Orth a b) (h : Orth (oplus hab) c) :
    oplus h = oplus (orth_oplus_of_oplus_orth hab h) :=
  (oplus_assoc_symm _ (orth_oplus_of_oplus_orth hab h)).symm

/-- The unique orthocomplement `a′` of `a` satisfying `a ⊕ a′ = 1`. -/
noncomputable def orthocompl (a : E) : E :=
  (existsUnique_orthocompl a).choose

/-- An element is orthogonal to its orthocomplement. -/
@[simp] theorem orth_orthocompl (a : E) : Orth a (orthocompl a) :=
  (existsUnique_orthocompl a).choose_spec.1.choose

/-- The orthocomplement is also a left summand. -/
@[simp] theorem orthocompl_orth (a : E) : Orth (orthocompl a) a :=
  orth_symm (orth_orthocompl a)

/-- The sum with the orthocomplement is one. -/
@[simp] theorem oplus_orthocompl (a : E) : oplus (orth_orthocompl a) = 1 :=
  (existsUnique_orthocompl a).choose_spec.1.choose_spec

/-- The sum with the orthocomplement on the left is one. -/
@[simp] theorem orthocompl_oplus (a : E) : oplus (orthocompl_orth a) = 1 :=
  (oplus_comm (orthocompl_orth a)).trans (oplus_orthocompl a)

/-- A summand completes the other to one exactly when it is its orthocomplement. -/
@[simp] theorem oplus_eq_one_iff {a b : E} (h : Orth a b) : oplus h = 1 ↔ b = orthocompl a := by
  constructor
  · exact fun heq ↦ (existsUnique_orthocompl a).choose_spec.2 b ⟨h, heq⟩
  · rintro rfl
    exact oplus_orthocompl a

/-- Orthocomplementation is an involution. -/
@[simp] theorem orthocompl_orthocompl (a : E) : orthocompl (orthocompl a) = a :=
  ((oplus_eq_one_iff (orthocompl_orth a)).mp (orthocompl_oplus a)).symm

/-- Orthocomplementation is injective. -/
theorem orthocompl_injective : Function.Injective (orthocompl (E := E)) :=
  Function.Involutive.injective orthocompl_orthocompl

@[simp] theorem orthocompl_inj {a b : E} : orthocompl a = orthocompl b ↔ a = b :=
  orthocompl_injective.eq_iff

@[simp] theorem orthocompl_one : orthocompl (1 : E) = 0 :=
  eq_zero_of_orth_one (orthocompl_orth 1)

@[simp] theorem orthocompl_zero : orthocompl (0 : E) = 1 :=
  (Function.Involutive.eq_iff orthocompl_orthocompl).mpr orthocompl_one.symm

/-- The first summand is orthogonal to the complement of the sum. -/
@[simp] theorem orth_orthocompl_oplus {a b : E} (h : Orth a b) : Orth a (orthocompl (oplus h)) :=
  orth_symm (orth_of_orth_oplus h (orthocompl_orth _))

/-- Adding the complement of the sum to the first summand gives the complement of the second. -/
@[simp] theorem oplus_orthocompl_oplus {a b : E} (h : Orth a b) :
    oplus (orth_orthocompl_oplus h) = orthocompl b := by
  have hd := orthocompl_orth (oplus h)
  have hs := (oplus_assoc_symm h hd).symm.trans (orthocompl_oplus _)
  rw [oplus_comm (orth_orthocompl_oplus h)]
  have h1 := oplus_orth_of_orth_oplus h hd
  exact (oplus_eq_one_iff (orth_symm h1)).mp ((oplus_comm h1).symm.trans hs)

/-- Zero can be added on the right. -/
@[simp] theorem orth_zero_right (a : E) : Orth a 0 := by
  rw [← orthocompl_one, ← oplus_orthocompl a]
  exact orth_orthocompl_oplus _

/-- Zero can be added on the left. -/
@[simp] theorem orth_zero_left (a : E) : Orth 0 a :=
  orth_symm (orth_zero_right a)

@[simp] theorem orth_one_iff {a : E} : Orth a 1 ↔ a = 0 := by
  refine ⟨eq_zero_of_orth_one, ?_⟩
  rintro rfl
  exact orth_zero_left 1

@[simp] theorem one_orth_iff {a : E} : Orth 1 a ↔ a = 0 :=
  Iff.trans ⟨orth_symm, orth_symm⟩ orth_one_iff

/-- Zero is a right identity. -/
@[simp] theorem oplus_zero (a : E) : oplus (orth_zero_right a) = a := by
  have h := orth_orthocompl a
  have heq : orthocompl (oplus h) = 0 := by rw [oplus_orthocompl, orthocompl_one]
  exact (oplus_congr rfl heq.symm _ (orth_orthocompl_oplus h)).trans
    ((oplus_orthocompl_oplus h).trans (orthocompl_orthocompl a))

/-- Zero is a left identity. -/
@[simp] theorem zero_oplus (a : E) : oplus (orth_zero_left a) = a :=
  (oplus_comm (orth_zero_left a)).trans (oplus_zero a)

/-- Left cancellation for the partial sum. -/
theorem oplus_left_cancel {a b c : E} (hab : Orth a b) (hac : Orth a c)
    (heq : oplus hab = oplus hac) : b = c := by
  apply orthocompl_injective
  rw [← oplus_orthocompl_oplus hab, ← oplus_orthocompl_oplus hac]
  exact oplus_congr rfl (congrArg orthocompl heq) _ _

/-- Right cancellation for the partial sum. -/
theorem oplus_right_cancel {a b c : E} (hac : Orth a c) (hbc : Orth b c)
    (heq : oplus hac = oplus hbc) : a = b :=
  oplus_left_cancel (orth_symm hac) (orth_symm hbc)
    ((oplus_comm hac).symm.trans (heq.trans (oplus_comm hbc)))

/-- A sum equals its first summand precisely when the second vanishes. -/
@[simp] theorem oplus_eq_left {a b : E} (h : Orth a b) : oplus h = a ↔ b = 0 := by
  refine ⟨fun heq ↦ oplus_left_cancel h (orth_zero_right a) (heq.trans (oplus_zero a).symm), ?_⟩
  rintro rfl
  exact oplus_zero a

/-- A sum equals its second summand precisely when the first vanishes. -/
@[simp] theorem oplus_eq_right {a b : E} (h : Orth a b) : oplus h = b ↔ a = 0 := by
  refine ⟨fun heq ↦ oplus_right_cancel h (orth_zero_left b) (heq.trans (zero_oplus b).symm), ?_⟩
  rintro rfl
  exact zero_oplus b

/-- An orthogonal sum vanishes precisely when both summands vanish. -/
@[simp] theorem oplus_eq_zero_iff {a b : E} (h : Orth a b) :
    oplus h = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro heq
    have h1 : Orth 1 (oplus h) := by rw [heq]; exact orth_zero_right _
    have ha := eq_zero_of_orth_one (orth_symm (orth_of_orth_oplus h h1))
    exact ⟨ha, (oplus_eq_left h).mp (heq.trans ha.symm)⟩
  · rintro ⟨rfl, rfl⟩
    exact zero_oplus _

/-- The effect order compares elements by extension through an orthogonal sum. -/
def le (a b : E) : Prop :=
  ∃ c : E, ∃ h : Orth a c, oplus h = b

/-- A witness to an effect inequality is an orthogonal remainder. -/
theorem le_iff_exists_oplus {a b : E} : le a b ↔ ∃ c : E, ∃ h : Orth a c, oplus h = b :=
  (Iff.rfl)

@[simp] protected theorem le_refl (a : E) : le a a :=
  ⟨0, orth_zero_right a, oplus_zero a⟩

protected theorem le_trans {a b c : E} (hab : le a b) (hbc : le b c) : le a c := by
  obtain ⟨x, hax, rfl⟩ := hab
  obtain ⟨y, hby, rfl⟩ := hbc
  exact ⟨_, orth_oplus_of_oplus_orth hax hby, (oplus_assoc hax hby).symm⟩

protected theorem le_antisymm {a b : E} (hab : le a b) (hba : le b a) : a = b := by
  obtain ⟨x, hax, rfl⟩ := hab
  obtain ⟨y, hby, heq⟩ := hba
  have hxy := (oplus_eq_left _).mp ((oplus_assoc hax hby).symm.trans heq)
  exact ((oplus_eq_left hax).mpr ((oplus_eq_zero_iff _).mp hxy).1).symm

@[simp] protected theorem zero_le (a : E) : le 0 a :=
  ⟨a, orth_zero_left a, zero_oplus a⟩

@[simp] protected theorem le_one (a : E) : le a 1 :=
  ⟨orthocompl a, orth_orthocompl a, oplus_orthocompl a⟩

/-- The partial order by extension, available locally without overriding an existing order. -/
@[instance_reducible]
def toPartialOrder : PartialOrder E where
  le := le
  le_refl := EffectAlgebra.le_refl
  le_trans _ _ _ := EffectAlgebra.le_trans
  le_antisymm _ _ := EffectAlgebra.le_antisymm

/-- Order notation for the induced partial order denotes extension. -/
theorem toPartialOrder_le {a b : E} : (letI : PartialOrder E := toPartialOrder; a ≤ b) ↔ le a b :=
  (Iff.rfl)

/-- The effect order is bounded by zero and one. -/
@[instance_reducible]
def toBoundedOrder : @BoundedOrder E toPartialOrder.toLE :=
  letI : LE E := toPartialOrder.toLE
  { bot := 0
    top := 1
    bot_le := EffectAlgebra.zero_le
    le_top := EffectAlgebra.le_one }

section Bounds

attribute [local instance] toPartialOrder toBoundedOrder

@[simp] protected theorem bot_eq_zero : (⊥ : E) = 0 := (rfl)

@[simp] protected theorem top_eq_one : (⊤ : E) = 1 := (rfl)

end Bounds

/-- The first summand lies below the sum. -/
theorem le_oplus_left {a b : E} (h : Orth a b) : le a (oplus h) :=
  ⟨b, h, rfl⟩

/-- The second summand lies below the sum. -/
theorem le_oplus_right {a b : E} (h : Orth a b) : le b (oplus h) :=
  ⟨a, orth_symm h, (oplus_comm h).symm⟩

/-- Decreasing the second argument preserves summability. -/
theorem orth_of_le_right {a b c : E} (hac : Orth a c) (hbc : le b c) : Orth a b := by
  obtain ⟨d, hbd, rfl⟩ := hbc
  exact orth_of_orth_oplus hbd hac

/-- Addition of a fixed left summand preserves the effect order on its domain. -/
theorem oplus_le_oplus_right {a b c : E} (hac : Orth a c) (hbc : le b c) :
    le (oplus (orth_of_le_right hac hbc)) (oplus hac) := by
  obtain ⟨d, hbd, rfl⟩ := hbc
  exact ⟨d, oplus_orth_of_orth_oplus hbd hac, (oplus_assoc_symm hbd hac).symm⟩

/-- Orthogonality is equivalent to lying below the other element's orthocomplement. -/
theorem orth_iff_le_orthocompl {a b : E} : Orth a b ↔ le a (orthocompl b) :=
  ⟨fun h ↦ ⟨_, orth_orthocompl_oplus h, oplus_orthocompl_oplus h⟩,
    fun h ↦ orth_symm (orth_of_le_right (orth_orthocompl b) h)⟩

/-- The effect order can be tested without choosing a remainder. -/
theorem le_iff_orth_orthocompl {a b : E} : le a b ↔ Orth a (orthocompl b) := by
  rw [orth_iff_le_orthocompl, orthocompl_orthocompl]

/-- Orthocomplementation reverses the effect order. -/
theorem orthocompl_le_orthocompl {a b : E} (hab : le a b) :
    le (orthocompl b) (orthocompl a) :=
  orth_iff_le_orthocompl.mp (orth_of_le_right (orthocompl_orth b) hab)

/-- Comparing two orthocomplements reverses the original inequality. -/
@[simp] theorem orthocompl_le_orthocompl_iff {a b : E} :
    le (orthocompl a) (orthocompl b) ↔ le b a :=
  ⟨fun h ↦ by simpa only [orthocompl_orthocompl] using orthocompl_le_orthocompl h,
    orthocompl_le_orthocompl⟩

end Basic

section Interval

variable {G : Type*} [AddCommMonoid G] [PartialOrder G] [IsOrderedCancelAddMonoid G]
  [ExistsAddOfLE G] {u : G}

/-- The interval from zero to `u` with ordinary addition restricted to sums at most `u`.
A partially ordered abelian group supplies both order cancellation and differences. -/
@[instance_reducible]
def interval (hu : 0 ≤ u) : EffectAlgebra (Set.Icc (0 : G) u) where
  zero := ⟨0, Set.left_mem_Icc.mpr hu⟩
  one := ⟨u, Set.right_mem_Icc.mpr hu⟩
  Orth a b := (a : G) + b ≤ u
  oplus {a b} h := ⟨(a : G) + b, add_nonneg a.property.1 b.property.1, h⟩
  orth_symm h := by rwa [add_comm]
  oplus_comm _ := Subtype.ext (add_comm _ _)
  orth_of_orth_oplus {a b c} _ h :=
    (add_le_add_right (le_add_of_nonneg_right c.property.1) (a : G)).trans h
  oplus_orth_of_orth_oplus _ h := by rwa [add_assoc]
  oplus_assoc_symm _ _ := Subtype.ext (add_assoc _ _ _).symm
  existsUnique_orthocompl a := by
    obtain ⟨c, hc, heq⟩ := exists_nonneg_add_of_le a.property.2
    have hcu : c ≤ u := (le_add_of_nonneg_left a.property.1).trans_eq heq
    refine ⟨⟨c, hc, hcu⟩, ⟨heq.le, Subtype.ext heq⟩, ?_⟩
    rintro b ⟨_, hb⟩
    have hsum : (a : G) + b = u := congrArg Subtype.val hb
    exact Subtype.ext (add_left_cancel (hsum.trans heq.symm))
  eq_zero_of_orth_one {a} h :=
    Subtype.ext ((add_le_iff_nonpos_left.mp h).antisymm a.property.1)

/-- Orthogonality on an interval is precisely the upper bound on the ambient sum. -/
@[simp] theorem interval_orth_iff (hu : 0 ≤ u) (a b : Set.Icc (0 : G) u) :
    @Orth _ (interval hu) a b ↔ (a : G) + b ≤ u :=
  (Iff.rfl)

/-- The partial sum on the interval coerces to addition. -/
@[simp] theorem coe_interval_oplus (hu : 0 ≤ u) {a b : Set.Icc (0 : G) u}
    (h : @Orth _ (interval hu) a b) :
    ↑(@oplus _ (interval hu) a b h) = (a : G) + b :=
  (rfl)

@[simp] theorem coe_interval_zero (hu : 0 ≤ u) :
    (letI := interval hu; ((0 : Set.Icc (0 : G) u) : G)) = 0 := (rfl)

@[simp] theorem coe_interval_one (hu : 0 ≤ u) :
    (letI := interval hu; ((1 : Set.Icc (0 : G) u) : G)) = u := (rfl)

/-- The ambient sum with the orthocomplement is the upper endpoint. -/
@[simp] theorem add_coe_interval_orthocompl (hu : 0 ≤ u) (a : Set.Icc (0 : G) u) :
    (a : G) + ↑(@orthocompl _ (interval hu) a) = u := by
  let _ := interval hu
  rw [← coe_interval_oplus hu (orth_orthocompl a), oplus_orthocompl]
  exact coe_interval_one hu

/-- When ordered subtraction is available, the orthocomplement is the difference from `u`. -/
@[simp] theorem coe_interval_orthocompl [Sub G] [OrderedSub G] (hu : 0 ≤ u)
    (a : Set.Icc (0 : G) u) :
    ↑(@orthocompl _ (interval hu) a) = u - a :=
  (tsub_eq_of_eq_add_rev (add_coe_interval_orthocompl hu a).symm).symm

/-- The effect order on the interval agrees with its inherited order. -/
@[simp] theorem interval_le_iff (hu : 0 ≤ u) (a b : Set.Icc (0 : G) u) :
    @le _ (interval hu) a b ↔ a ≤ b := by
  let _ := interval hu
  rw [le_iff_orth_orthocompl, interval_orth_iff]
  conv_lhs =>
    rhs
    rw [← add_coe_interval_orthocompl hu b]
  exact (add_le_add_iff_right _).trans Subtype.coe_le_coe

end Interval

end EffectAlgebra

open EffectAlgebra in
/-- A Gudder–Greechie sequential effect algebra. The total product `seqProd a b` is
additive in `b`. Two effects commute when `seqProd a b = seqProd b a`. -/
class SequentialEffectAlgebra (E : Type*) extends EffectAlgebra E where
  /-- The sequential product with the first argument measured first. -/
  seqProd : E → E → E
  /-- Left multiplication preserves orthogonality. -/
  orth_seqProd : ∀ (a : E) {b c : E}, Orth b c → Orth (seqProd a b) (seqProd a c)
  /-- Left multiplication preserves orthogonal sums. -/
  seqProd_oplus : ∀ (a : E) {b c : E} (h : Orth b c),
    seqProd a (oplus h) = oplus (orth_seqProd a h)
  /-- The unit acts as a left identity. -/
  one_seqProd : ∀ a : E, seqProd 1 a = a
  /-- Vanishing is symmetric. -/
  seqProd_eq_zero_symm : ∀ {a b : E}, seqProd a b = 0 → seqProd b a = 0
  /-- Commutation passes to the orthocomplement. -/
  seqProd_orthocompl_comm : ∀ {a b : E}, seqProd a b = seqProd b a →
    seqProd a (orthocompl b) = seqProd (orthocompl b) a
  /-- When the first two effects commute the product associates. -/
  seqProd_assoc_of_comm : ∀ {a b : E} (c : E), seqProd a b = seqProd b a →
    seqProd a (seqProd b c) = seqProd (seqProd a b) c
  /-- Commutation with two effects passes to their product. -/
  seqProd_comm_seqProd : ∀ {a b c : E}, seqProd a b = seqProd b a → seqProd a c = seqProd c a →
    seqProd a (seqProd b c) = seqProd (seqProd b c) a
  /-- Commutation with two summable effects passes to their sum. -/
  seqProd_comm_oplus : ∀ {a b c : E} (h : Orth b c),
    seqProd a b = seqProd b a → seqProd a c = seqProd c a →
    seqProd a (oplus h) = seqProd (oplus h) a

namespace SequentialEffectAlgebra

open EffectAlgebra

attribute [simp] one_seqProd

section Elementary

variable {E : Type*} [SequentialEffectAlgebra E]

/-- A second measurement of zero always gives zero. -/
@[simp] theorem seqProd_zero (a : E) : seqProd a 0 = 0 := by
  have h := orth_zero_left (0 : E)
  apply (oplus_eq_left (orth_seqProd a h)).mp
  rw [← seqProd_oplus a h, zero_oplus]

/-- A first measurement of zero always gives zero. -/
@[simp] theorem zero_seqProd (a : E) : seqProd 0 a = 0 :=
  seqProd_eq_zero_symm (seqProd_zero a)

/-- The unit is also a right identity. -/
@[simp] theorem seqProd_one (a : E) : seqProd a 1 = a := by
  have h := seqProd_orthocompl_comm ((seqProd_zero a).trans (zero_seqProd a).symm)
  simpa only [orthocompl_zero, one_seqProd] using h

/-- The products with an effect and its orthocomplement sum to the first effect. -/
@[simp] theorem seqProd_oplus_seqProd_orthocompl (a b : E) :
    oplus (orth_seqProd a (orth_orthocompl b)) = a := by
  rw [← seqProd_oplus a (orth_orthocompl b), oplus_orthocompl, seqProd_one]

/-- The sequential product is monotone in its second argument. -/
theorem seqProd_right_mono (a : E) {b c : E} (hbc : le b c) :
    le (seqProd a b) (seqProd a c) := by
  obtain ⟨d, hbd, rfl⟩ := le_iff_exists_oplus.mp hbc
  exact le_iff_exists_oplus.mpr ⟨_, orth_seqProd a hbd, (seqProd_oplus a hbd).symm⟩

/-- The sequential product lies below the first effect. -/
@[simp] theorem seqProd_le_left (a b : E) : le (seqProd a b) a := by
  simpa only [seqProd_one] using seqProd_right_mono a (EffectAlgebra.le_one b)

/-- For commuting effects the product also lies below the second effect. -/
theorem seqProd_le_right_of_comm {a b : E} (h : seqProd a b = seqProd b a) :
    le (seqProd a b) b := by
  rw [h]
  exact seqProd_le_left b a

end Elementary

section UnitInterval

variable (R : Type*) [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
  [IsOrderedCancelAddMonoid R] [ExistsAddOfLE R]

/-- On the unit interval of an ordered commutative semiring with order cancellation
and additive differences for comparable elements, the sequential product is multiplication. -/
@[instance_reducible]
protected def unitInterval : SequentialEffectAlgebra (Set.Icc (0 : R) 1) where
  __ := interval (zero_le_one (α := R))
  seqProd := (· * ·)
  orth_seqProd a {b c} hbc := by
    apply (interval_orth_iff zero_le_one _ _).mpr
    rw [Set.Icc.coe_mul, Set.Icc.coe_mul, ← mul_add]
    exact (mul_le_of_le_one_right (Set.Icc.coe_nonneg a)
      ((interval_orth_iff zero_le_one b c).mp hbc)).trans (Set.Icc.coe_le_one a)
  seqProd_oplus a {b c} h := by
    apply Subtype.ext
    simp only [Set.Icc.coe_mul, coe_interval_oplus, mul_add]
  one_seqProd := one_mul
  seqProd_eq_zero_symm h := (mul_comm _ _).trans h
  seqProd_orthocompl_comm _ := mul_comm _ _
  seqProd_assoc_of_comm _ _ := (mul_assoc _ _ _).symm
  seqProd_comm_seqProd _ _ := mul_comm _ _
  seqProd_comm_oplus _ _ _ := mul_comm _ _

/-- The underlying effect algebra is the interval model with upper endpoint one. -/
@[simp] theorem unitInterval_toEffectAlgebra :
    (SequentialEffectAlgebra.unitInterval R).toEffectAlgebra = interval (zero_le_one (α := R)) :=
  (rfl)

/-- The sequential product in the unit interval is its existing multiplication. -/
@[simp] theorem unitInterval_seqProd (a b : Set.Icc (0 : R) 1) :
    @seqProd _ (SequentialEffectAlgebra.unitInterval R) a b = a * b :=
  (rfl)

end UnitInterval

-- Ordinary addition can fail to give an effect even though the product is defined.
example :
    letI := SequentialEffectAlgebra.unitInterval ℝ
    let a : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩
    let b : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    ¬ Orth a b ∧ (seqProd a b).val = 3 / 8 := by
  norm_num [unitInterval_toEffectAlgebra, interval_orth_iff, unitInterval_seqProd]

end SequentialEffectAlgebra

end TauCeti
