/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.GroupTheory.Perm.Basic
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Perm.Support.Finset.Card
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators
import TauCeti.GroupTheory.Perm.AdjacentSwap.Sort
import TauCeti.GroupTheory.Perm.PermCongr

/-!
# Permutations preserving the fibers of a map

Given `f : α → ι`, the permutations `σ` of `α` with `f (σ a) = f a` for every `a` form a subgroup
of `Equiv.Perm α`, here called `TauCeti.fiberSubgroup f`.  This file records that subgroup, the
transpositions it contains, the behaviour of the construction under transport along an equivalence,
conjugation, composition and pairing two maps, the unions of fibers it preserves, its description
for the two summands of `α ⊕ β` as the image of `Equiv.Perm.sumCongrHom`
(`TauCeti.fiberSubgroup_isLeft`), the criteria
for it to be trivial, at most a transposition, and a point stabilizer, and the isomorphism
restricting a fiber-preserving permutation to each fiber,

`fiberSubgroup f ≃* ∀ i, Equiv.Perm {a // f a = i}`,

together with the two formulas reading that isomorphism, and its inverse, through a family of
equivalences `{a // f a = i} ≃ β i` of the fibers, which is how a concrete description of the
fibers is fed into it. The cycles of a fiber-preserving permutation inside a fiber are those of its
restriction to that fiber (`TauCeti.sameCycle_fiberSubgroupMulEquivPiPerm_iff`).

The subgroup determines which points of `α` lie in a common fiber
(`TauCeti.fiberSubgroup_eq_fiberSubgroup_iff`), so its normalizer in `Equiv.Perm α` consists of the
permutations that permute the fibers, that is, those which `f` intertwines with a permutation of `ι`
(`TauCeti.mem_normalizer_fiberSubgroup_iff_exists_semiconj`).

For finite `α` the cosets of `fiberSubgroup f` are the rearrangements of `f`: the coset of `g`
records the map `f ∘ g⁻¹`, and this identifies `Equiv.Perm α ⧸ fiberSubgroup f`, equivariantly,
with the maps `α → ι` having fibers of the same sizes as those of `f`
(`TauCeti.quotientFiberSubgroupEquiv`).  When the fibers of `f` are the rows of a tabloid this is
the description of the tabloids as the row-colourings of `α`, and the fixed points of a
permutation `π` on the cosets are the rearrangements `c` with `c ∘ π = c`
(`TauCeti.card_fixedPoints_quotient_fiberSubgroup`).

Splitting off the fiber over one value `y`, a fiber-preserving permutation is a permutation of
that fiber together with a fiber-preserving permutation of its complement
(`TauCeti.subtypeCongrEquivFiberSubgroup`), so the order of `fiberSubgroup f` is the factorial of
the size of that fiber times the order of the fiber subgroup of the complement
(`TauCeti.natCard_fiberSubgroup_eq_factorial_mul`).

The order of `fiberSubgroup f` is the product of the factorials of the fiber sizes
(`TauCeti.natCard_fiberSubgroup`).  Summing these orders over all colourings `α → ι`, each
weighted by a function of its fiber sizes, therefore gives `(card α)!` times the sum of the weight
over the fiber-size functions of total `card α` (`TauCeti.sum_natCard_fiberSubgroup_smul`), the
orbit-stabilizer count that averages power sums over the symmetric group.  Since every function
`ι → ℕ` of total `k` is the fiber-size function of a colouring of `Fin k`, there are at most
`card ι ^ k` of them (`Finset.card_piAntidiag_univ_le`).

The colourings with a given fiber-size function `d` number the multinomial coefficient of `d`
(`TauCeti.card_filter_forall_card_filter_eq_multinomial`). If `α` is divided into classes and the
fiber sizes are prescribed on each class, the count is the product of the multinomial coefficients
of the classes (`TauCeti.card_filter_forall_card_filter_and_eq_prod_multinomial`).

Mathlib already studies these permutations, but through the domain action of `Equiv.Perm α` on
`α → ι`: `DomMulAct.stabilizerMulEquiv` is the same isomorphism stated on
`(MulAction.stabilizer (Equiv.Perm α)ᵈᵐᵃ f)ᵐᵒᵖ`.  The `ᵈᵐᵃ`/`ᵐᵒᵖ` wrapping makes it awkward to use
where the object of interest is a subgroup of `Equiv.Perm α` itself, as it is for the row and
column groups of a Young tableau; `fiberSubgroup` is that subgroup.  The two presentations are
identified by `fiberSubgroupMulEquivStabilizer`, and the isomorphism above is Mathlib's
`DomMulAct.stabilizerMulEquiv` transported along it. Through it, the orbit-stabilizer theorem says
that the number of rearrangements `f ∘ σ` of `f` times the order of `fiberSubgroup f` is
`(Nat.card α)!` (`TauCeti.natCard_orbit_mul_natCard_fiberSubgroup`).

A map to a linear order can be sorted on each fiber of `f` by a permutation in `fiberSubgroup f`
(`TauCeti.exists_mem_fiberSubgroup_le`). This is adapted from
`New.Orbital.exists_perm_comp_eq_and_apply_le_apply` in
`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean).

The comparison of cycles `TauCeti.sameCycle_fiberSubgroupMulEquivPiPerm_iff` is adapted from
`EnumerativeCombinatorics/ExponentialFormula/PermutationFormula.lean` of
https://github.com/AxiomMath/EnumerativeCombinatorics at commit
`21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0, Copyright 2026 Colin Defant).
-/

public section

namespace TauCeti

variable {α ι κ : Type*}

/-- The subgroup of permutations of `α` that preserve every fiber of `f : α → ι`, that is, those
moving each point within its own fiber. -/
def fiberSubgroup (f : α → ι) : Subgroup (Equiv.Perm α) where
  carrier := {σ | ∀ a, f (σ a) = f a}
  mul_mem' hσ hτ a := (hσ _).trans (hτ a)
  one_mem' _ := rfl
  inv_mem' {σ} hσ a := by
    have h := hσ (σ⁻¹ a)
    rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply, eq_comm] at h

@[simp]
theorem mem_fiberSubgroup {f : α → ι} {σ : Equiv.Perm α} :
    σ ∈ fiberSubgroup f ↔ ∀ a, f (σ a) = f a :=
  Iff.rfl

/-- A permutation preserves every fiber of `f` if and only if precomposing `f` with it leaves `f`
unchanged. -/
theorem comp_eq_self_iff_mem_fiberSubgroup {f : α → ι} {σ : Equiv.Perm α} :
    f ∘ ⇑σ = f ↔ σ ∈ fiberSubgroup f :=
  ⟨fun h a => congrFun h a, fun h => funext h⟩

/-- A permutation preserves every fiber of `f` if and only if precomposing `f` with its inverse
leaves `f` unchanged. -/
theorem comp_symm_eq_self_iff_mem_fiberSubgroup {f : α → ι} {σ : Equiv.Perm α} :
    f ∘ ⇑σ.symm = f ↔ σ ∈ fiberSubgroup f := by
  rw [← Subgroup.inv_mem_iff, ← comp_eq_self_iff_mem_fiberSubgroup, Equiv.Perm.inv_def]

/-- Every subgroup `G ≤ Equiv.Perm α` preserves its own orbits, so it is contained in the fiber
subgroup of the orbit quotient map. -/
theorem _root_.Subgroup.le_fiberSubgroup_orbitRel (G : Subgroup (Equiv.Perm α)) :
    G ≤ fiberSubgroup (Quotient.mk (MulAction.orbitRel G α)) := fun g hg =>
  mem_fiberSubgroup.mpr fun _ => Quotient.sound ⟨⟨g, hg⟩, rfl⟩

/-- The transposition of two points lying in a common fiber of `f` preserves every fiber of `f`:
it moves each of the two points to the other, inside their shared fiber, and fixes the rest. -/
theorem swap_mem_fiberSubgroup [DecidableEq α] {f : α → ι} {x y : α} (h : f x = f y) :
    Equiv.swap x y ∈ fiberSubgroup f := by
  rw [mem_fiberSubgroup]
  intro a
  rcases eq_or_ne a x with rfl | hax
  · rw [Equiv.swap_apply_left, h]
  · rcases eq_or_ne a y with rfl | hay
    · rw [Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne hax hay]

/-- The transposition of two points preserves every fiber of `f` if and only if the two points lie
in a common fiber. -/
theorem swap_mem_fiberSubgroup_iff [DecidableEq α] {f : α → ι} {x y : α} :
    Equiv.swap x y ∈ fiberSubgroup f ↔ f x = f y :=
  ⟨fun h ↦ by simpa using mem_fiberSubgroup.mp h y, swap_mem_fiberSubgroup⟩

/-- Every permutation preserving the fibers of `f` preserves those of `g` if and only if any two
points with the same image under `f` have the same image under `g`. -/
theorem fiberSubgroup_le_fiberSubgroup_iff {f : α → ι} {g : α → κ} :
    fiberSubgroup f ≤ fiberSubgroup g ↔ ∀ a b, f a = f b → g a = g b := by
  classical
  exact ⟨fun h a b hab ↦ swap_mem_fiberSubgroup_iff.mp (h (swap_mem_fiberSubgroup hab)),
    fun h σ hσ a ↦ h _ _ (hσ a)⟩

/-- Two maps have the same fiber subgroup if and only if they identify the same pairs of points. -/
theorem fiberSubgroup_eq_fiberSubgroup_iff {f : α → ι} {g : α → κ} :
    fiberSubgroup f = fiberSubgroup g ↔ ∀ a b, f a = f b ↔ g a = g b := by
  simp only [le_antisymm_iff, fiberSubgroup_le_fiberSubgroup_iff, iff_def, forall_and]

/-- Transport along `e : α ≃ β` carries the subgroup preserving the fibers of `f` to the subgroup
preserving the fibers of `g` when `e` identifies their fiber equivalence relations. -/
theorem fiberSubgroup_map_permCongrHom {β : Type*} {f : α → ι} {g : β → κ} (e : α ≃ β)
    (h : ∀ a b, f a = f b ↔ g (e a) = g (e b)) :
    (fiberSubgroup f).map e.permCongrHom.toMonoidHom = fiberSubgroup g := by
  ext σ
  rw [Subgroup.mem_map_equiv, mem_fiberSubgroup, mem_fiberSubgroup, e.forall_congr_left]
  simp [h]

/-- Conjugation by `e` transports the subgroup preserving the fibers of `f` to the subgroup
preserving the fibers of `g` when `e` identifies their fiber equivalence relations. -/
theorem fiberSubgroup_map_conj {f : α → ι} {g : α → κ} (e : Equiv.Perm α)
    (h : ∀ a b, f a = f b ↔ g (e a) = g (e b)) :
    (fiberSubgroup f).map (MulAut.conj e).toMonoidHom = fiberSubgroup g := by
  rw [Equiv.conj_eq_permCongrHom, fiberSubgroup_map_permCongrHom e h]

/-- Pulling back the fiber subgroup of `f` along conjugation by `e` gives the subgroup
preserving the fibers of `f ∘ e`. -/
theorem fiberSubgroup_comap_conj (f : α → ι) (e : Equiv.Perm α) :
    (fiberSubgroup f).comap (MulAut.conj e).toMonoidHom = fiberSubgroup (f ∘ e) := by
  rw [Subgroup.comap_equiv_eq_map_symm']
  have he : (MulAut.conj e).symm = MulAut.conj e⁻¹ := by
    ext w
    simp
  rw [he]
  exact fiberSubgroup_map_conj e⁻¹ (fun a b => by simp)

/-- A permutation normalizes the subgroup preserving the fibers of `f` if and only if it preserves
the relation of lying in a common fiber. -/
theorem mem_normalizer_fiberSubgroup_iff {f : α → ι} {σ : Equiv.Perm α} :
    σ ∈ Subgroup.normalizer (fiberSubgroup f : Set (Equiv.Perm α)) ↔
      ∀ a b, f a = f b ↔ f (σ a) = f (σ b) := by
  rw [← inv_mem_iff, Subgroup.mem_normalizer_iff_map_conj_eq, ← MulEquiv.toMonoidHom_eq_coe,
    fiberSubgroup_map_conj (g := fun a ↦ f (σ a)) σ⁻¹ (by simp), eq_comm,
    fiberSubgroup_eq_fiberSubgroup_iff]

/-- A permutation normalizes the subgroup preserving the fibers of `f : α → ι` if and only if it
permutes the fibers, that is, `f` intertwines it with a permutation of `ι`. -/
theorem mem_normalizer_fiberSubgroup_iff_exists_semiconj {f : α → ι} {σ : Equiv.Perm α} :
    σ ∈ Subgroup.normalizer (fiberSubgroup f : Set (Equiv.Perm α)) ↔
      ∃ τ : Equiv.Perm ι, Function.Semiconj f σ τ := by
  rw [mem_normalizer_fiberSubgroup_iff]
  refine ⟨fun h ↦ ?_, fun ⟨τ, hτ⟩ a b ↦ by rw [hτ, hτ, τ.apply_eq_iff_eq]⟩
  -- `σ` permutes the fibers, hence the range of `f`; extend to a permutation of `ι`.
  obtain ⟨τ, hτ⟩ := exists_perm_apply_eq (Setoid.kerLift_injective f) (Quotient.congr σ h)
  exact ⟨τ, fun a ↦ by simpa using (hτ ⟦a⟧).symm⟩

/-- Composing with an injective map does not change the fibers of `f`, hence neither the
permutations preserving them. -/
theorem fiberSubgroup_comp_of_injective {g : ι → κ} (hg : Function.Injective g) (f : α → ι) :
    fiberSubgroup (g ∘ f) = fiberSubgroup f := by
  ext σ
  simp only [mem_fiberSubgroup, Function.comp_apply, hg.eq_iff]

/-- Composing with any map merges fibers of `f`, so it only enlarges the subgroup preserving
them. -/
theorem fiberSubgroup_le_comp (g : ι → κ) (f : α → ι) :
    fiberSubgroup f ≤ fiberSubgroup (g ∘ f) :=
  fun _ hσ a ↦ congrArg g (hσ a)

/-- A map to a subsingleton has a single fiber, preserved by every permutation. -/
theorem fiberSubgroup_eq_top [Subsingleton ι] (f : α → ι) : fiberSubgroup f = ⊤ :=
  eq_top_iff.mpr fun _ _ _ ↦ Subsingleton.elim _ _

/-- A fiber-preserving permutation maps each union `f ⁻¹' T` of fibers onto itself. -/
theorem image_preimage_of_mem_fiberSubgroup {f : α → ι} {σ : Equiv.Perm α}
    (hσ : σ ∈ fiberSubgroup f) (T : Set ι) : σ '' (f ⁻¹' T) = f ⁻¹' T := by
  ext a
  refine ⟨?_, fun ha ↦ ⟨σ.symm a, ?_, σ.apply_symm_apply a⟩⟩
  · rintro ⟨b, hb, rfl⟩
    rwa [Set.mem_preimage, hσ b]
  · rwa [Set.mem_preimage, ← hσ (σ.symm a), Equiv.apply_symm_apply]

/-- **Two fibers.**  The permutations of `α ⊕ β` preserving the summand of each point are those
acting separately on the two summands, the image of `Equiv.Perm.sumCongrHom`. -/
theorem fiberSubgroup_isLeft (α β : Type*) :
    fiberSubgroup (Sum.isLeft : α ⊕ β → Bool) = (Equiv.Perm.sumCongrHom α β).range := by
  ext σ
  constructor
  · intro h
    have hl (x : α ⊕ β) : (σ x).isLeft ↔ x.isLeft := by rw [h x]
    have hr (x : α ⊕ β) : (σ x).isRight ↔ x.isRight := by
      rw [← Sum.not_isLeft, ← Sum.not_isLeft, h x]
    refine ⟨(Equiv.sumIsLeft.permCongr (σ.subtypePerm hl),
      Equiv.sumIsRight.permCongr (σ.subtypePerm hr)), Equiv.ext ?_⟩
    rintro (a | b)
    · obtain ⟨a', ha'⟩ := Sum.isLeft_iff.mp ((hl (.inl a)).mpr rfl)
      simp [ha']
    · obtain ⟨b', hb'⟩ := Sum.isRight_iff.mp ((hr (.inr b)).mpr rfl)
      simp [hb']
  · rintro ⟨⟨σ₁, σ₂⟩, rfl⟩ (a | b) <;> simp

/-- Preserving the fibers of two maps at once is preserving the fibers of the paired map. -/
theorem fiberSubgroup_inf (f : α → ι) (g : α → κ) :
    fiberSubgroup f ⊓ fiberSubgroup g = fiberSubgroup fun a => (f a, g a) := by
  ext σ
  simp [Subgroup.mem_inf, Prod.ext_iff, forall_and]

/-- **A map whose fibers are `{a}` and at most one other makes the fiber subgroup a point
stabilizer.**  If `f` separates `a` from every other point and identifies all the others with one
another, then a permutation preserves the fibers of `f` exactly when it fixes `a`: the fiber `{a}`
can only be mapped to itself, and its complement -- a second fiber when it is nonempty, and empty
when `α = {a}` -- then takes care of itself. -/
theorem fiberSubgroup_eq_stabilizer {f : α → ι} {a : α} (hsep : ∀ x, x ≠ a → f x ≠ f a)
    (hrest : ∀ x y, x ≠ a → y ≠ a → f x = f y) :
    fiberSubgroup f = MulAction.stabilizer (Equiv.Perm α) a := by
  ext σ
  rw [mem_fiberSubgroup, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
  constructor
  · intro hσ
    by_contra hne
    exact hsep (σ a) hne (hσ a)
  · intro hσ x
    rcases eq_or_ne x a with rfl | hx
    · rw [hσ]
    · exact hrest _ _ (fun h => hx (σ.injective (h.trans hσ.symm))) hx

/-- Only the identity preserves the fibers of an injective map, its fibers being singletons. -/
theorem fiberSubgroup_eq_bot_of_injective {f : α → ι} (hf : Function.Injective f) :
    fiberSubgroup f = ⊥ :=
  eq_bot_iff.mpr fun _ hσ => Subgroup.mem_bot.mpr (Equiv.ext fun a => hf (hσ a))

/-- If the identity is the only permutation preserving the fibers of `f`, then `f` is injective:
two points in a common fiber would be exchanged by a nontrivial fiber-preserving transposition. -/
theorem injective_of_fiberSubgroup_eq_bot {f : α → ι}
    (h : fiberSubgroup f = ⊥) : Function.Injective f := by
  classical
  intro a b hab
  by_contra hne
  have hswap : Equiv.swap a b ∈ fiberSubgroup f := swap_mem_fiberSubgroup hab
  rw [h, Subgroup.mem_bot, Equiv.Perm.one_def] at hswap
  exact hne (Equiv.swap_eq_refl_iff.mp hswap)

/-- The fibers of `f` are preserved only by the identity exactly when `f` is injective. -/
theorem fiberSubgroup_eq_bot_iff {f : α → ι} :
    fiberSubgroup f = ⊥ ↔ Function.Injective f :=
  ⟨injective_of_fiberSubgroup_eq_bot, fiberSubgroup_eq_bot_of_injective⟩

/-- On a finite type, if `f` identifies at most one pair of distinct points (up to order), then any
permutation preserving the fibers of `f` is either the identity or a transposition. -/
theorem eq_one_or_isSwap_of_mem_fiberSubgroup [Finite α] [DecidableEq α] {f : α → ι}
    (huniq : ∀ a b c d : α, a ≠ b → c ≠ d → f a = f b → f c = f d → c = a ∨ c = b)
    {σ : Equiv.Perm α} (hσ : σ ∈ fiberSubgroup f) :
    σ = 1 ∨ σ.IsSwap := by
  cases nonempty_fintype α
  rcases eq_or_ne σ 1 with rfl | hne
  · exact Or.inl rfl
  right
  have hgt : 1 < σ.supportFinset.card := Equiv.Perm.one_lt_card_supportFinset_of_ne_one hne
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hgt)
  have ha_ne : σ a ≠ a := Equiv.Perm.mem_supportFinset_iff.mp ha
  have hsub : σ.supportFinset ⊆ {a, σ a} := fun c hc => by
    have hc_ne : σ c ≠ c := Equiv.Perm.mem_supportFinset_iff.mp hc
    rcases huniq a (σ a) c (σ c) ha_ne.symm hc_ne.symm (hσ a).symm (hσ c).symm with rfl | rfl <;>
      simp
  have hle : σ.supportFinset.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
  exact Equiv.Perm.card_supportFinset_eq_two.mp (by omega)

/-- The permutations preserving the fibers of `f` are the stabilizer of `f` for the domain action
of `Equiv.Perm α` on `α → ι`, read as a subgroup of `Equiv.Perm α` itself: the `ᵈᵐᵃ` and `ᵐᵒᵖ`
synonyms reverse multiplication twice, so `σ ↦ DomMulAct.mk σ` is an isomorphism. -/
def fiberSubgroupMulEquivStabilizer (f : α → ι) :
    fiberSubgroup f ≃* (MulAction.stabilizer (Equiv.Perm α)ᵈᵐᵃ f)ᵐᵒᵖ where
  toFun σ := MulOpposite.op ⟨DomMulAct.mk (σ : Equiv.Perm α),
    DomMulAct.mem_stabilizer_iff.mpr (funext (mem_fiberSubgroup.mp σ.property))⟩
  invFun g := ⟨DomMulAct.mk.symm (g.unop : (Equiv.Perm α)ᵈᵐᵃ),
    mem_fiberSubgroup.mpr (congrFun (DomMulAct.mem_stabilizer_iff.mp g.unop.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Read in `(Equiv.Perm α)ᵈᵐᵃ`, the stabilizer element attached to a fiber-preserving permutation
is that permutation. -/
-- This is the defining equation of `fiberSubgroupMulEquivStabilizer`: its `toFun` is literally
-- `fun σ => MulOpposite.op ⟨DomMulAct.mk σ, _⟩`, so after `unop` and the subtype coercion the two
-- sides are the same term and `rfl` proves it.  The definition is deliberately not `@[expose]`d, so
-- the pre-bump `simp [fiberSubgroupMulEquivStabilizer]` has nothing to unfold; the parentheses in
-- `(rfl)` keep the definitional step inside this module, leaving this lemma and
-- `fiberSubgroupMulEquivStabilizer_symm_apply_coe` as the whole interface for importers.
@[simp]
theorem fiberSubgroupMulEquivStabilizer_apply_unop_coe (f : α → ι) (σ : fiberSubgroup f) :
    ((fiberSubgroupMulEquivStabilizer f σ).unop : (Equiv.Perm α)ᵈᵐᵃ) =
      DomMulAct.mk (σ : Equiv.Perm α) := (rfl)

/-- Read in `Equiv.Perm α`, the fiber-preserving permutation attached to an element of the
stabilizer is that element. -/
@[simp]
theorem fiberSubgroupMulEquivStabilizer_symm_apply_coe (f : α → ι)
    (g : (MulAction.stabilizer (Equiv.Perm α)ᵈᵐᵃ f)ᵐᵒᵖ) :
    (((fiberSubgroupMulEquivStabilizer f).symm g : fiberSubgroup f) : Equiv.Perm α) =
      DomMulAct.mk.symm (g.unop : (Equiv.Perm α)ᵈᵐᵃ) := by
  conv_rhs => rw [← (fiberSubgroupMulEquivStabilizer f).apply_symm_apply g]
  rw [fiberSubgroupMulEquivStabilizer_apply_unop_coe, Equiv.symm_apply_apply]

/-- The orbit of `f` under the domain action of `Equiv.Perm α` on `α → ι` consists of the
precompositions `f ∘ σ`. -/
theorem mem_orbit_domMulAct_iff {f g : α → ι} :
    g ∈ MulAction.orbit (Equiv.Perm α)ᵈᵐᵃ f ↔ ∃ σ : Equiv.Perm α, f ∘ ⇑σ = g := by
  simp only [MulAction.mem_orbit_iff, DomMulAct.mk.surjective.exists, funext_iff,
    DomMulAct.smul_apply, Equiv.symm_apply_apply, Equiv.Perm.smul_def, Function.comp_apply]

/-- **Orbit-stabilizer for rearrangements**: the number of rearrangements `f ∘ σ` of `f` times the
order of the fiber subgroup of `f` is `(Nat.card α)!`. -/
theorem natCard_orbit_mul_natCard_fiberSubgroup [Finite α] (f : α → ι) :
    Nat.card (MulAction.orbit (Equiv.Perm α)ᵈᵐᵃ f) * Nat.card (fiberSubgroup f) =
      (Nat.card α).factorial := by
  rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer,
    Nat.card_congr ((fiberSubgroupMulEquivStabilizer f).toEquiv.trans MulOpposite.opEquiv.symm),
    mul_comm, Subgroup.card_mul_index, Nat.card_congr DomMulAct.mk.symm, Nat.card_perm]

/-- Every function `f : α → ι` is a rearrangement `g ∘ σ` of the chosen representative `g` of its
orbit under the domain action of `Equiv.Perm α`. -/
theorem exists_orbitRel_out_comp_eq (f : α → ι) :
    ∃ σ : Equiv.Perm α,
      (⟦f⟧ : MulAction.orbitRel.Quotient (Equiv.Perm α)ᵈᵐᵃ (α → ι)).out ∘ ⇑σ = f := by
  obtain ⟨σ, hσ⟩ := mem_orbit_domMulAct_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.mk_out (s := MulAction.orbitRel _ _) f))
  exact ⟨σ⁻¹, by rw [← hσ]; ext a; simp⟩

/-- **Orbit-stabilizer for rearrangements**, read on an orbit: the size of an orbit of the domain
action of `Equiv.Perm α` on `α → ι` times the order of the fiber subgroup of the representative of
that orbit is `(Nat.card α)!`. -/
theorem natCard_orbit_mul_natCard_fiberSubgroup_out [Finite α]
    (O : MulAction.orbitRel.Quotient (Equiv.Perm α)ᵈᵐᵃ (α → ι)) :
    Nat.card O.orbit * Nat.card (fiberSubgroup O.out) = (Nat.card α).factorial := by
  rw [MulAction.orbitRel.Quotient.orbit_eq_orbit_out O Quotient.out_eq',
    natCard_orbit_mul_natCard_fiberSubgroup]

/-- Restricting a fiber-preserving permutation of `α` to each fiber of `f` is an isomorphism onto
the product of the permutation groups of the fibers.

This is Mathlib's `DomMulAct.stabilizerMulEquiv` transported along
`fiberSubgroupMulEquivStabilizer`. -/
def fiberSubgroupMulEquivPiPerm (f : α → ι) :
    fiberSubgroup f ≃* ∀ i, Equiv.Perm {a // f a = i} :=
  (fiberSubgroupMulEquivStabilizer f).trans (DomMulAct.stabilizerMulEquiv f)

@[simp]
theorem fiberSubgroupMulEquivPiPerm_apply_coe (f : α → ι) (σ : fiberSubgroup f) (i : ι)
    (a : {a // f a = i}) : (fiberSubgroupMulEquivPiPerm f σ i a : α) = (σ : Equiv.Perm α) a := by
  obtain ⟨a, ha⟩ := a
  rw [fiberSubgroupMulEquivPiPerm, MulEquiv.trans_apply,
    DomMulAct.stabilizerMulEquiv_apply _ ha, fiberSubgroupMulEquivStabilizer_apply_unop_coe,
    Equiv.symm_apply_apply]

/-- The fiber-preserving permutation assembled from a family of permutations of the fibers of `f`
moves each point by the permutation of its own fiber. -/
@[simp]
theorem fiberSubgroupMulEquivPiPerm_symm_apply (f : α → ι)
    (σ : ∀ i, Equiv.Perm {a // f a = i}) (a : α) :
    ((fiberSubgroupMulEquivPiPerm f).symm σ : Equiv.Perm α) a = (σ (f a) ⟨a, rfl⟩ : α) := by
  conv_rhs => rw [← (fiberSubgroupMulEquivPiPerm f).apply_symm_apply σ]
  rw [fiberSubgroupMulEquivPiPerm_apply_coe]

/-- Two points of a fiber of `f` lie on a common cycle of the restriction of a fiber-preserving
permutation to that fiber exactly when they lie on a common cycle of the permutation itself. -/
@[simp]
theorem sameCycle_fiberSubgroupMulEquivPiPerm_iff (f : α → ι) (σ : fiberSubgroup f) (i : ι)
    {x y : {a // f a = i}} :
    (fiberSubgroupMulEquivPiPerm f σ i).SameCycle x y ↔ (σ : Equiv.Perm α).SameCycle x y := by
  simp only [Equiv.Perm.SameCycle, Subtype.ext_iff]
  refine exists_congr fun k => ?_
  rw [← Pi.pow_apply, ← map_zpow, fiberSubgroupMulEquivPiPerm_apply_coe, Subgroup.coe_zpow]

section Transport

variable {β : ι → Type*}

/-- Reading `fiberSubgroupMulEquivPiPerm f` through equivalences `e i : {a // f a = i} ≃ β i` of
the fibers of `f`: the `i`-th component takes the point of `β i` matching `a` to the one matching
`σ a`.  Specialising this to a concrete family of fibers gives the component formula for the
transported isomorphism. -/
theorem fiberSubgroupMulEquivPiPerm_trans_piCongrRight_apply (f : α → ι)
    (e : ∀ i, {a // f a = i} ≃ β i) (σ : fiberSubgroup f) (i : ι) (a : {a // f a = i}) :
    (fiberSubgroupMulEquivPiPerm f).trans
        (MulEquiv.piCongrRight fun i => (e i).permCongrHom) σ i (e i a) =
      e i ⟨(σ : Equiv.Perm α) a, (mem_fiberSubgroup.mp σ.property a).trans a.property⟩ := by
  rw [MulEquiv.trans_apply, MulEquiv.piCongrRight_apply, Equiv.permCongrHom_coe,
    Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact congrArg (e i) (Subtype.ext (fiberSubgroupMulEquivPiPerm_apply_coe f σ i a))

/-- Reading the inverse of `fiberSubgroupMulEquivPiPerm f` through equivalences
`e i : {a // f a = i} ≃ β i` of the fibers of `f`: the assembled permutation moves each point by
the permutation of its own fiber, read through `e`. -/
theorem fiberSubgroupMulEquivPiPerm_trans_piCongrRight_symm_apply (f : α → ι)
    (e : ∀ i, {a // f a = i} ≃ β i) (σ : ∀ i, Equiv.Perm (β i)) (a : α) :
    ((((fiberSubgroupMulEquivPiPerm f).trans
        (MulEquiv.piCongrRight fun i => (e i).permCongrHom)).symm σ : Equiv.Perm α) a : α) =
      ((e (f a)).symm (σ (f a) (e (f a) ⟨a, rfl⟩)) : α) := by
  rw [MulEquiv.symm_trans_apply, fiberSubgroupMulEquivPiPerm_symm_apply,
    MulEquiv.piCongrRight_symm, MulEquiv.piCongrRight_apply, Equiv.permCongrHom_symm,
    Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_symm]

end Transport

section ProdCongr

open Equiv

variable {β : Type*}

/-- A permutation of `α × β` that preserves the first coordinate acts on each fibre `{a} × β` by a
permutation of `β`. -/
theorem _root_.Equiv.Perm.exists_prodCongrRight_eq (w : Perm (α × β)) (hw : ∀ v, (w v).1 = v.1) :
    ∃ τ : α → Perm β, Equiv.prodCongrRight τ = w := by
  let e (a : α) : {v : α × β // v.1 = a} ≃ β :=
    { toFun := fun v ↦ v.val.2
      invFun := fun b ↦ ⟨(a, b), rfl⟩
      left_inv := fun v ↦ Subtype.ext (Prod.ext v.property.symm rfl) }
  let g : TauCeti.fiberSubgroup (Prod.fst : α × β → α) := ⟨w, TauCeti.mem_fiberSubgroup.mpr hw⟩
  refine ⟨(TauCeti.fiberSubgroupMulEquivPiPerm Prod.fst).trans
    (MulEquiv.piCongrRight fun a ↦ (e a).permCongrHom) g, Equiv.ext fun v ↦ ?_⟩
  obtain ⟨a, b⟩ := v
  rw [prodCongrRight_apply]
  refine Prod.ext (hw (a, b)).symm ?_
  simp [e, g]

/-- A permutation of `α × β` that preserves the second coordinate acts on each fibre
`α × {b}` by a permutation of `α`. -/
theorem _root_.Equiv.Perm.exists_prodCongrLeft_eq (w : Perm (α × β)) (hw : ∀ v, (w v).2 = v.2) :
    ∃ σ : β → Perm α, Equiv.prodCongrLeft σ = w := by
  let u : Perm (β × α) := ((prodComm β α).trans w).trans (prodComm α β)
  have hu (v : β × α) : (u v).1 = v.1 := by
    simpa only [u, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] using
      hw (prodComm β α v)
  obtain ⟨σ, hσ⟩ := u.exists_prodCongrRight_eq hu
  have h := congrArg (fun e : Perm (β × α) ↦ e.trans (prodComm β α)) hσ
  have h' : (prodComm β α).trans (prodCongrLeft σ) = (prodComm β α).trans w := by
    simpa [u, prodCongrRight_trans_prodComm, Equiv.trans_assoc] using h
  refine ⟨σ, Equiv.ext fun v ↦ ?_⟩
  simpa using Equiv.congr_fun h' (prodComm α β v)

end ProdCongr

section Quotient

open Finset

variable [Fintype α]

/-- Local decidable equality for computing fiber cardinalities without an API constraint. -/
noncomputable local instance instDecidableEqFiberColour : DecidableEq ι := Classical.decEq ι

/-- **The cosets of the fiber subgroup of `f` are the rearrangements of `f`.**  The coset of `g`
in `Equiv.Perm α ⧸ fiberSubgroup f` is sent to the map `f ∘ g⁻¹`
(`TauCeti.quotientFiberSubgroupEquiv_mk`), and every map with fibers of the same sizes as those of
`f` arises in exactly one way.  The equivalence intertwines the left action of `Equiv.Perm α` on
the cosets with its action `c ↦ c ∘ π⁻¹` on maps (`TauCeti.quotientFiberSubgroupEquiv_smul`). -/
noncomputable def quotientFiberSubgroupEquiv (f : α → ι) :
    Equiv.Perm α ⧸ fiberSubgroup f ≃ {c : α → ι // ∀ i, #{a | c a = i} = #{a | f a = i}} :=
  Equiv.ofBijective
    (Quotient.lift (fun g : Equiv.Perm α => ⟨f ∘ ⇑g⁻¹, card_filter_comp_perm f g⁻¹⟩)
      fun g h hgh => Subtype.ext <| funext fun a => by
        have hk := mem_fiberSubgroup.mp (QuotientGroup.leftRel_apply.mp hgh)
        simpa only [Equiv.Perm.coe_inv, Function.comp_apply, Equiv.Perm.mul_apply,
          Equiv.apply_symm_apply] using hk (h⁻¹ a))
    ⟨fun p q => Quotient.inductionOn₂ p q fun g h hgh => by
      refine Quotient.sound (QuotientGroup.leftRel_apply.mpr (mem_fiberSubgroup.mpr fun a => ?_))
      have := congrFun (congrArg Subtype.val hgh) (h a)
      simpa only [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Quotient.lift_mk, Function.comp_apply,
        Equiv.symm_apply_apply] using this,
    fun c => by
      have hcard : ∀ i, Fintype.card {a // c.val a = i} = Fintype.card {a // f a = i} := fun i => by
        rw [Fintype.card_subtype, Fintype.card_subtype, c.property i]
      -- Matching the fibers of `c` with those of `f` produces `e` with `f ∘ e = c`.
      let e : Equiv.Perm α := Equiv.ofFiberEquiv fun i => Fintype.equivOfCardEq (hcard i)
      refine ⟨Quotient.mk _ e⁻¹, Subtype.ext (funext fun a => ?_)⟩
      exact (inv_inv e).symm ▸ Equiv.ofFiberEquiv_map _ a⟩

/-- The coset of `g` is sent to the rearrangement `f ∘ g⁻¹` of `f`. -/
@[simp]
theorem quotientFiberSubgroupEquiv_mk (f : α → ι) (g : Equiv.Perm α) :
    (quotientFiberSubgroupEquiv f (g : Equiv.Perm α ⧸ fiberSubgroup f) : α → ι) = f ∘ ⇑g⁻¹ :=
  (rfl)

/-- **The rearrangement equivalence is equivariant**: moving a coset by `π` precomposes the
corresponding rearrangement with `π⁻¹`. -/
@[simp]
theorem quotientFiberSubgroupEquiv_smul (f : α → ι) (π : Equiv.Perm α)
    (q : Equiv.Perm α ⧸ fiberSubgroup f) :
    (quotientFiberSubgroupEquiv f (π • q) : α → ι) = quotientFiberSubgroupEquiv f q ∘ ⇑π⁻¹ :=
  QuotientGroup.induction_on q fun g => by
    rw [MulAction.Quotient.smul_mk, quotientFiberSubgroupEquiv_mk, quotientFiberSubgroupEquiv_mk,
      smul_eq_mul, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_assoc]

/-- A coset is fixed by `π` exactly when the corresponding rearrangement of `f` is invariant
under `π`. -/
@[simp]
theorem smul_eq_self_iff_quotientFiberSubgroupEquiv (f : α → ι) (π : Equiv.Perm α)
    (q : Equiv.Perm α ⧸ fiberSubgroup f) :
    π • q = q ↔ (quotientFiberSubgroupEquiv f q : α → ι) ∘ ⇑π = quotientFiberSubgroupEquiv f q := by
  rw [← (quotientFiberSubgroupEquiv f).apply_eq_iff_eq, Subtype.ext_iff,
    quotientFiberSubgroupEquiv_smul]
  constructor
  · intro h
    conv_lhs => rw [← h]
    rw [Function.comp_assoc, Equiv.Perm.coe_inv, Equiv.symm_comp_self, Function.comp_id]
  · intro h
    conv_lhs => rw [← h]
    rw [Function.comp_assoc, Equiv.Perm.coe_inv, Equiv.self_comp_symm, Function.comp_id]

/-- **The fixed cosets of `π` count the `π`-invariant rearrangements of `f`**: the number of cosets
of the fiber subgroup of `f` fixed by `π` is the number of maps `c : α → ι` with fibers of the same
sizes as those of `f` and with `c ∘ π = c`.  For the rows of a tabloid this is the value at `π` of
the permutation character on the tabloids. -/
theorem card_fixedPoints_quotient_fiberSubgroup [Fintype ι] (f : α → ι)
    (π : Equiv.Perm α) :
    Nat.card {q : Equiv.Perm α ⧸ fiberSubgroup f // π • q = q} =
      #{c : α → ι | c ∘ π = c ∧ ∀ i, #{a | c a = i} = #{a | f a = i}} := by
  classical
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (((quotientFiberSubgroupEquiv f).subtypeEquiv
    (q := fun c : {c : α → ι // ∀ i, #{a | c a = i} = #{a | f a = i}} => c.val ∘ π = c.val)
    fun q =>
      smul_eq_self_iff_quotientFiberSubgroupEquiv f π q).trans ?_)
  exact (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun c : α → ι => c ∘ π = c)).trans
    (Equiv.subtypeEquivRight fun _ => and_comm)

end Quotient

section Count

open Finset

variable [Fintype α] [Fintype ι] [DecidableEq ι]

/-- **The order of the fiber subgroup** is the product of the factorials of the fiber sizes: a
fiber-preserving permutation is an independent permutation of each fiber. -/
theorem natCard_fiberSubgroup (f : α → ι) :
    Nat.card (fiberSubgroup f) = ∏ i, (#{a | f a = i}).factorial := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun σ => by
      rw [mem_fiberSubgroup, funext_iff]; rfl :
      fiberSubgroup f ≃ {g : Equiv.Perm α // f ∘ g = f}),
    Nat.card_eq_fintype_card, DomMulAct.stabilizer_card]
  simp only [Fintype.card_subtype]

/-- **Every distribution of the points of `α` among the colours is the fiber-size function of some
colouring**: a function `d : ι → ℕ` with total `card α` is `i ↦ #{a | f a = i}` for some
`f : α → ι`. -/
theorem exists_forall_card_filter_eq {d : ι → ℕ} (hd : ∑ i, d i = Fintype.card α) :
    ∃ f : α → ι, ∀ i, #{a | f a = i} = d i := by
  -- label the points of `α` by the points of `Σ i, Fin (d i)` and colour each by its block
  let e := Fintype.equivOfCardEq (show Fintype.card α = Fintype.card (Σ i, Fin (d i)) by
    simp [hd])
  refine ⟨fun a => (e a).1, fun i => ?_⟩
  rw [← Fintype.card_subtype, Fintype.card_congr (e.subtypeEquiv fun a => Iff.rfl :
      {a // (e a).1 = i} ≃ {x : Σ i, Fin (d i) // x.1 = i}),
    Fintype.card_congr (Equiv.sigmaSubtype i), Fintype.card_fin]

/-- There are at most `card ι ^ k` multi-indices `α : ι → ℕ` of total degree `k`: each is the
fiber-size function of a colouring of `Fin k` by `ι` (`exists_forall_card_filter_eq`). -/
theorem _root_.Finset.card_piAntidiag_univ_le (k : ℕ) :
    #(piAntidiag (univ : Finset ι) k) ≤ Fintype.card ι ^ k := by
  have h := card_le_card_of_surjOn (s := (univ : Finset (Fin k → ι)))
    (fun g i ↦ #{j | g j = i}) fun α hα ↦ by
      obtain ⟨g, hg⟩ := exists_forall_card_filter_eq (α := Fin k)
        ((mem_piAntidiag.1 hα).1.trans (Fintype.card_fin k).symm)
      exact ⟨g, mem_coe.2 (mem_univ g), funext hg⟩
  simpa using h

/-- **Summing the orders of the fiber subgroups over all colourings**, each colouring weighted by
a function of its fiber sizes: the colourings with a given fiber-size function `d` form one orbit
of `Equiv.Perm α`, whose stabilizers are their fiber subgroups, so together they contribute
`(card α)!` times the weight of `d`, and every `d` of total `card α` occurs. -/
theorem sum_natCard_fiberSubgroup_smul [DecidableEq α] {M : Type*} [AddCommMonoid M]
    (F : (ι → ℕ) → M) :
    ∑ f : α → ι, Nat.card (fiberSubgroup f) • F (fun i => #{a | f a = i}) =
      (Fintype.card α).factorial • ∑ d ∈ piAntidiag univ (Fintype.card α), F d := by
  set c : (α → ι) → ι → ℕ := fun f i => #{a | f a = i} with hc_def
  have hc : ∀ f ∈ (univ : Finset (α → ι)), c f ∈ piAntidiag univ (Fintype.card α) :=
    fun f _ => by
      rw [mem_piAntidiag]
      refine ⟨?_, fun i _ => mem_univ i⟩
      rw [hc_def]
      exact (card_eq_sum_card_fiberwise fun a _ => mem_univ (f a)).symm
  -- group the colourings by their fiber-size functions
  rw [← sum_fiberwise_of_maps_to hc, smul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_congr rfl fun f hf => by
    rw [show (fun i => #{a | f a = i}) = d from (mem_filter.1 hf).2], ← sum_smul]
  congr 1
  -- the colourings with fiber sizes `d` are the rearrangements of one of them, `f₀`
  obtain ⟨f₀, hf₀⟩ := exists_forall_card_filter_eq (α := α) ((mem_piAntidiag.1 hd).1)
  have hfib : ∀ f ∈ univ.filter fun f => c f = d,
      Nat.card (fiberSubgroup f) = Nat.card (fiberSubgroup f₀) := fun f hf => by
    rw [natCard_fiberSubgroup, natCard_fiberSubgroup]
    exact prod_congr rfl fun i _ => by
      rw [show #{a | f a = i} = d i from congrFun (mem_filter.1 hf).2 i, hf₀]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul]
  have hq : #(univ.filter fun f => c f = d) = Nat.card (Equiv.Perm α ⧸ fiberSubgroup f₀) := by
    rw [Nat.card_congr (quotientFiberSubgroupEquiv f₀), ← Fintype.card_subtype,
      Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun f => ?_)
    rw [hc_def, funext_iff]
    refine forall_congr' fun i => ?_
    rw [← hf₀ i]
    -- the two sides differ only in the instance deciding equality of colours
    convert Iff.rfl
  rw [hq, ← Subgroup.card_eq_card_quotient_mul_card_subgroup, Nat.card_eq_fintype_card,
    Fintype.card_perm]

/-- **Counting the colourings with prescribed fiber sizes**: for `d : ι → ℕ` with total `card α`,
the maps `f : α → ι` whose fiber over each `i` has `d i` points number the multinomial coefficient
of `d`. -/
theorem card_filter_forall_card_filter_eq_multinomial [DecidableEq α] {d : ι → ℕ}
    (hd : ∑ i, d i = Fintype.card α) :
    #{f : α → ι | ∀ i, #{a | f a = i} = d i} = Nat.multinomial univ d := by
  refine Nat.eq_of_mul_eq_mul_right
    (prod_pos fun i (_ : i ∈ univ) => (d i).factorial_pos) ?_
  rw [mul_comm (Nat.multinomial _ _), Nat.multinomial_spec, hd]
  calc #{f : α → ι | ∀ i, #{a | f a = i} = d i} * ∏ i, (d i).factorial
      = ∑ f : α → ι,
          Nat.card (fiberSubgroup f) • if (fun i => #{a | f a = i}) = d then 1 else 0 := by
        rw [card_filter, sum_mul]
        refine sum_congr rfl fun f _ => ?_
        by_cases h : ∀ i, #{a | f a = i} = d i
        · rw [natCard_fiberSubgroup, ite_eq_left h, ite_eq_left (funext h), one_mul, smul_eq_mul,
            mul_one]
          exact prod_congr rfl fun i _ => by rw [h i]
        · simp [funext_iff, h]
    _ = (Fintype.card α).factorial := by
        rw [sum_natCard_fiberSubgroup_smul fun e : ι → ℕ => if e = d then 1 else 0,
          sum_ite_eq', ite_eq_left (by simp [hd]), smul_eq_mul, mul_one]

/-- **Counting the colourings with prescribed fiber sizes on each class**: let `p : α → κ` divide
`α` into classes, and let `d j : ι → ℕ` have the size of the class of `j` as its total. The maps
`f : α → ι` that take each value `i` at exactly `d j i` points of the class of `j`, for every `j`,
number the product over `j` of the multinomial coefficients of `d j`. -/
theorem card_filter_forall_card_filter_and_eq_prod_multinomial [DecidableEq α] [Fintype κ]
    [DecidableEq κ] (p : α → κ) {d : κ → ι → ℕ} (hd : ∀ j, ∑ i, d j i = #{a | p a = j}) :
    #{f : α → ι | ∀ j i, #{a | p a = j ∧ f a = i} = d j i} = ∏ j, Nat.multinomial univ (d j) := by
  -- A map on `α` is a family of maps, one on each class.
  let e : (α → ι) ≃ ∀ j, {a // p a = j} → ι :=
    ((Equiv.sigmaFiberEquiv p).arrowCongr (.refl ι)).symm.trans (Equiv.piCurry fun _ _ => ι)
  calc #{f : α → ι | ∀ j i, #{a | p a = j ∧ f a = i} = d j i}
      = #(Fintype.piFinset fun j => {g : {a // p a = j} → ι | ∀ i, #{a | g a = i} = d j i}) := by
        refine card_equiv e fun f => ?_
        simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
        refine forall₂_congr fun j i => ?_
        have he (a : {a // p a = j}) : e f j a = f a := by simp [e, Sigma.curry]
        simp only [he, ← Fintype.card_subtype,
          Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (p · = j) (f · = i))]
    _ = ∏ j, Nat.multinomial univ (d j) := by
        rw [Fintype.card_piFinset]
        exact prod_congr rfl fun j _ => card_filter_forall_card_filter_eq_multinomial
          ((hd j).trans (Fintype.card_subtype _).symm)

end Count

section SplitFiber

/-! ### Splitting off one fiber -/

variable {f : α → ι} {y : ι} [DecidableEq ι]

/-- A permutation of the fiber of `f` over `y`, combined with a fiber-preserving permutation of
its complement, preserves every fiber of `f`. -/
theorem subtypeCongr_mem_fiberSubgroup (gA : Equiv.Perm {a // f a = y})
    {gB : Equiv.Perm {a // ¬f a = y}} (hgB : gB ∈ fiberSubgroup fun a : {a // ¬f a = y} => f a) :
    gA.subtypeCongr gB ∈ fiberSubgroup f := by
  intro a
  by_cases h : f a = y
  · rw [Equiv.Perm.subtypeCongr.left_apply gA gB h, h]
    exact (gA ⟨a, h⟩).property
  · rw [Equiv.Perm.subtypeCongr.right_apply gA gB h]
    exact hgB ⟨a, h⟩

/-- Every fiber-preserving permutation is a permutation of the fiber over `y` combined with a
fiber-preserving permutation of its complement. -/
theorem exists_subtypeCongr_eq_of_mem_fiberSubgroup {g : Equiv.Perm α}
    (hg : g ∈ fiberSubgroup f) :
    ∃ gA : Equiv.Perm {a // f a = y}, ∃ gB ∈ fiberSubgroup fun a : {a // ¬f a = y} => f a,
      gA.subtypeCongr gB = g := by
  have hp (a : α) : f (g a) = y ↔ f a = y := by rw [hg a]
  refine ⟨g.subtypePerm hp, g.subtypePerm fun a => not_congr (hp a), fun a => hg a, ?_⟩
  ext a
  by_cases h : f a = y <;> simp [h]

variable (f y) in
/-- A fiber-preserving permutation is the same as a permutation of the fiber over `y` together
with a fiber-preserving permutation of its complement. The inverse restricts a fiber-preserving
permutation to the fiber over `y` and to its complement. -/
def subtypeCongrEquivFiberSubgroup :
    Equiv.Perm {a // f a = y} × (fiberSubgroup fun a : {a // ¬f a = y} => f a) ≃
      fiberSubgroup f where
  toFun g := ⟨g.fst.subtypeCongr g.snd, subtypeCongr_mem_fiberSubgroup g.fst g.snd.property⟩
  invFun g := ((g : Equiv.Perm α).subtypePerm fun a => by rw [g.property a],
    ⟨(g : Equiv.Perm α).subtypePerm fun a => not_congr (by rw [g.property a]),
      fun a => g.property a⟩)
  left_inv g := by
    refine Prod.ext ?_ (Subtype.ext ?_) <;> ext a <;> simp
  right_inv g := by
    ext a
    by_cases h : f a = y <;> simp [h]

/-- The permutation underlying `subtypeCongrEquivFiberSubgroup f y g` combines the two
components of `g`. -/
-- This and the two `symm_apply` lemmas below are the defining equations of the `toFun` and
-- `invFun` fields; the definition is not exposed, so `(rfl)` checks them inside this module.
@[simp]
theorem coe_subtypeCongrEquivFiberSubgroup_apply
    (g : Equiv.Perm {a // f a = y} × (fiberSubgroup fun a : {a // ¬f a = y} => f a)) :
    (subtypeCongrEquivFiberSubgroup f y g : Equiv.Perm α) = g.fst.subtypeCongr g.snd :=
  (rfl)

/-- The two components of `(subtypeCongrEquivFiberSubgroup f y).symm g` recombine to `g`. -/
theorem subtypeCongr_subtypeCongrEquivFiberSubgroup_symm (g : fiberSubgroup f) :
    ((subtypeCongrEquivFiberSubgroup f y).symm g).fst.subtypeCongr
      ((subtypeCongrEquivFiberSubgroup f y).symm g).snd = (g : Equiv.Perm α) := by
  rw [← coe_subtypeCongrEquivFiberSubgroup_apply, Equiv.apply_symm_apply]

/-- The first component of `(subtypeCongrEquivFiberSubgroup f y).symm g` is the restriction of
`g` to the fiber over `y`. -/
@[simp]
theorem subtypeCongrEquivFiberSubgroup_symm_apply_fst (g : fiberSubgroup f) :
    ((subtypeCongrEquivFiberSubgroup f y).symm g).fst =
      (g : Equiv.Perm α).subtypePerm fun a => by rw [g.property a] :=
  (rfl)

/-- The second component of `(subtypeCongrEquivFiberSubgroup f y).symm g` is the restriction of
`g` to the complement of the fiber over `y`. -/
@[simp]
theorem subtypeCongrEquivFiberSubgroup_symm_apply_snd_coe (g : fiberSubgroup f) :
    (((subtypeCongrEquivFiberSubgroup f y).symm g).snd : Equiv.Perm {a // ¬f a = y}) =
      (g : Equiv.Perm α).subtypePerm fun a => not_congr (by rw [g.property a]) :=
  (rfl)

omit [DecidableEq ι] in
/-- The order of the fiber subgroup is the factorial of the size of the fiber over `y` times the
order of the fiber subgroup of the complement. -/
theorem natCard_fiberSubgroup_eq_factorial_mul [Finite α] (f : α → ι) (y : ι) :
    Nat.card (fiberSubgroup f) =
      (Nat.card {a // f a = y}).factorial *
        Nat.card (fiberSubgroup fun a : {a // ¬f a = y} => f a) := by
  classical
  rw [← Nat.card_congr (subtypeCongrEquivFiberSubgroup f y), Nat.card_prod, Nat.card_perm]

end SplitFiber

/-- **Sorting on each fiber.** Let `l` be a map to a partial order that is injective on each fiber
of `ε`. For every map `γ` to a linear order, some permutation `w` preserving the fibers of `ε` makes
`γ ∘ w` increasing in `l` on each fiber. -/
theorem exists_mem_fiberSubgroup_le {ι S β A : Type*} [Finite ι]
    [PartialOrder β] [LinearOrder A] {ε : ι → S} {l : ι → β}
    (hl : Function.Injective fun a ↦ (ε a, l a)) (γ : ι → A) :
    ∃ w ∈ fiberSubgroup ε, ∀ a b, ε a = ε b → l a ≤ l b → γ (w a) ≤ γ (w b) := by
  classical
  -- Sort for the partial order in which `a < b` if `a` and `b` have the same label and `l a < l b`.
  let r (a b : ι) : Prop := ε a = ε b ∧ l a < l b
  have : IsStrictOrder ι r :=
    { irrefl := fun _ h ↦ h.2.false
      trans := fun _ _ _ h h' ↦ ⟨h.1.trans h'.1, h.2.trans h'.2⟩ }
  let := partialOrderOfSO r
  obtain ⟨w, hw, hmono⟩ := exists_monotone_of_lt_swap γ (· ∈ fiberSubgroup ε) ⟨1, one_mem _⟩
    fun σ i j hij _ hσ ↦ mul_mem hσ (swap_mem_fiberSubgroup (show r i j from hij).1)
  refine ⟨w, hw, fun a b hε hab ↦ ?_⟩
  rcases hab.eq_or_lt with heq | hlt
  · rw [hl (Prod.ext hε heq)]
  · exact hmono (le_of_lt (show a < b from ⟨hε, hlt⟩))

end TauCeti
