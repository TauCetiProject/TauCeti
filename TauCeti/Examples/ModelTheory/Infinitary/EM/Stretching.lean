/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.EM.Stretching
import Mathlib.Order.Fin.Tuple

/-!
# Regression examples: stretching indiscernibles

* With one binary relation symbol, read in `ℚ` as `<`, the inclusion `ℕ → ℚ` is a source on the
  fragment of the atoms `x₀ = x₁` and `x₀ < x₁`, and the Ehrenfeucht–Mostowski model of its template
  over a linear order `J` is `J`: the skeleton is a bijection that preserves and reflects the order.
* Over a language without function symbols, the model of the template of a constant source indexed
  by `ℕ` over a nonempty linear order has exactly one element.
* Over a language in `Language.{0, 0}` with countably many function symbols, an injective source
  indexed by `ℕ` stretches along an infinite `J : Type w` to a structure in `Type w` of size `#J`.
-/

public section

universe w

namespace TauCeti.Examples.Stretching

open Cardinal FirstOrder FirstOrder.Language EMTemplate EMModel

/-- The relation symbols of the language of a strict order: one binary symbol. -/
inductive StrictOrderRel : ℕ → Type
  /-- The symbol `<`. -/
  | lt : StrictOrderRel 2

/-- The language of one binary relation symbol. -/
abbrev strictOrder : Language.{0, 0} := ⟨fun _ ↦ Empty, StrictOrderRel⟩

/-- The symbol of `strictOrder` is read in `ℚ` as `<`. -/
instance : strictOrder.Structure ℚ where
  RelMap | .lt => fun xs ↦ xs 0 < xs 1

/-- The relation of `ℚ` named by the symbol of `strictOrder` is `<`. -/
theorem relMap_lt (xs : Fin 2 → ℚ) :
    Structure.RelMap (L := strictOrder) StrictOrderRel.lt xs ↔ xs 0 < xs 1 :=
  Iff.rfl

/-- The two atoms `x₀ = x₁` and `x₀ < x₁`. -/
def atoms : Set (Σ n, strictOrder.BoundedFormulaω Empty n) :=
  {⟨2, .equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))⟩,
    ⟨2, .rel StrictOrderRel.lt fun i ↦ Term.var (Sum.inr i)⟩}

/-- The inclusion `ℕ → ℚ` is a source on the fragment of the atoms `x₀ = x₁` and `x₀ < x₁`. -/
theorem isEMSource_natCast :
    IsEMSource (Fragment.generated atoms) (Nat.cast : ℕ → ℚ) := by
  have hatom : ∀ p ∈ atoms, p.2.IsAtomic := by
    rintro _ (rfl | rfl)
    exacts [.equal _ _, .rel _ _]
  -- The fragment consists of the two atoms alone, so it has no universal members.
  have hcoe : ((Fragment.generated atoms : strictOrder.Fragment) : Set _) = atoms :=
    Fragment.coe_generated_of_forall_eq_bot_or_isAtomic fun p hp ↦ .inr (hatom p hp)
  refine ⟨Fragment.subset_generated _ (.inl rfl),
    fun _ R ↦ Fragment.subset_generated _ (by cases R; exact .inr rfl),
    exists_obeysWitnesses_iff.2 fun n ψ hψ ↦ ?_, isIndiscernibleOn_def.2 fun p hp s t ↦ ?_⟩
  · rw [hcoe] at hψ
    cases hatom _ hψ
  · obtain ⟨q, hq, τ, hp⟩ := Fragment.mem_substInstances.1 hp
    rw [← SetLike.mem_coe, hcoe] at hq
    -- Every term is a variable, and both atoms compare the positions of two variables.
    choose g hg using fun i ↦ (τ i).exists_eq_var_inr_of_isRelational
    rw [← hp]
    rcases hq with rfl | rfl <;>
      simp [hg, relMap_lt, s.injective.eq_iff, t.injective.eq_iff]

-- The Ehrenfeucht–Mostowski model over `J` of the template of the inclusion `ℕ → ℚ` is `J`: the
-- skeleton is a bijection, and it preserves and reflects the order.
example (J : Type w) [LinearOrder J] :
    Function.Bijective (skeleton (strictOrder.templateOf (Nat.cast : ℕ → ℚ)) : J → _) ∧
      ∀ i j : J, Structure.RelMap (L := strictOrder) StrictOrderRel.lt
        ![skeleton (strictOrder.templateOf (Nat.cast : ℕ → ℚ)) i, skeleton _ j] ↔ i < j := by
  have hsrc := isEMSource_natCast
  obtain ⟨wit, hΦ⟩ := hsrc.exists_isSkolemTemplate_templateOf
  refine ⟨⟨skeleton_injective hΦ hsrc.equal_mem (equal_notMem_templateOf Nat.cast_injective),
    skeleton_surjective⟩, fun i j ↦ ?_⟩
  -- Read `i` and `j` as entries `u p` and `u q` of an increasing tuple `u`.
  obtain ⟨m, u, ⟨p, rfl⟩, q, rfl⟩ :
      ∃ (m : ℕ) (u : Fin m ↪o J), i ∈ Set.range u ∧ j ∈ Set.range u :=
    ⟨_, ({i, j} : Finset J).orderEmbOfFin rfl, by simp [Finset.range_orderEmbOfFin]⟩
  have hpq := Fragment.substBounds_mem_substInstances (hsrc.rel_mem StrictOrderRel.lt)
    fun k ↦ Term.var (Sum.inr (![p, q] k))
  obtain ⟨t⟩ := nonempty_orderEmbedding_of_finite_infinite (Fin m) ℕ
  -- The atom `x_p < x_q` has the same truth value at `u` in the model and at `t` in `ℚ`.
  have h := ((realizesOn_skeleton hΦ hsrc.equal_mem hsrc.rel_mem).realize_iff hpq u).trans
    (hsrc.isIndiscernibleOn.mem_templateOf_iff hpq t)
  simp only [BoundedFormulaInf.realize_substBounds, BoundedFormulaInf.realize_rel, relMap_lt,
    Term.realize_var, Sum.elim_inr, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_lt, t.lt_iff_lt] at h
  rw [OrderEmbedding.lt_iff_lt, ← h]
  refine iff_of_eq (congrArg _ (funext fun k ↦ ?_))
  fin_cases k <;> simp

-- Over a language without function symbols, the model of the template of a constant source over a
-- nonempty `J` has exactly one element: the template declares `x₀ = x₁` true.
example {L : Language} [L.IsRelational] {Γ : L.Fragment} {N : Type*} [L.Structure N] {x : N}
    (ha : IsEMSource Γ fun _ : ℕ ↦ x) (J : Type w) [LinearOrder J] [Nonempty J] :
    Nat.card ((L.templateOf fun _ : ℕ ↦ x).EMModel J) = 1 := by
  obtain ⟨wit, hΦ⟩ := ha.exists_isSkolemTemplate_templateOf
  have hc := realizesOn_skeleton (J := J) hΦ ha.equal_mem ha.rel_mem
  have key (i j : J) (hij : i < j) :
      skeleton (L.templateOf fun _ : ℕ ↦ x) i = skeleton _ j := by
    let t : Fin 2 ↪o J := .ofStrictMono ![i, j] (by simpa using hij)
    simpa [t] using (hc.realize_iff (Fragment.subset_substInstances ha.equal_mem) t).2
      (mem_templateOf_formulas.2 fun _ ↦ by simp)
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun y z ↦ ?_⟩, .map (skeleton _) ‹_›⟩
  obtain ⟨⟨i, rfl⟩, j, rfl⟩ := And.intro (skeleton_surjective y) (skeleton_surjective z)
  rcases lt_trichotomy i j with h | rfl | h
  exacts [key i j h, rfl, (key j i h).symm]

-- With countably many function symbols every infinite index order is large enough, and the
-- stretched structure lies in the universe of the index order.
example {L : Language.{0, 0}} [Countable (Σ n, L.Functions n)] {Γ : L.Fragment} {N : Type*}
    [L.Structure N] {a : ℕ → N} (ha : IsEMSource Γ a) (hinj : Function.Injective a)
    (J : Type w) [LinearOrder J] [Infinite J] :
    ∃ (E : Type w) (_ : L.Structure E) (c : J → E),
      (∀ φ : L.Sentenceω, ⟨0, φ⟩ ∈ Γ → (SentenceInf.Realize φ E ↔ SentenceInf.Realize φ N)) ∧
      (L.templateOf a).RealizesOn c Γ.substInstances ∧ Function.Injective c ∧ #E = #J := by
  simpa only [lift_uzero] using ha.exists_emModel_card_eq hinj J
    ((lift_le_aleph0.2 mk_le_aleph0).trans (aleph0_le_lift.2 (aleph0_le_mk J)))

end TauCeti.Examples.Stretching
