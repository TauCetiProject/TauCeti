/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.EM.SkolemTower.Stage
import TauCeti.Data.Sum.Basic

/-!
# The union language of the Skolem tower

The languages of the finite stages `s₀.tower k` of the Skolem tower over a stage `s₀` increase
along the inclusions `SkolemStage.toSucc`. Their union, the **union language** `s₀.unionLanguage`,
is the sum of the language of `s₀` and the language `s₀.unionSkolemLanguage` of all the Skolem
symbols: a Skolem symbol of the union is a pair `⟨k, f⟩` of a stage `k` and a Skolem symbol `f` for
a formula of that stage. No quotient is needed, because each step of the tower adjoins its new
symbols as a summand.

The inclusions `s₀.toUnion k` of the finite stages are injective and commute with the inclusions
`toSucc`, on symbols, terms and formulas, and every symbol of the union language comes from a
finite stage. When `s₀` has countably many function symbols and countably many formulas, the union
language has countably many function symbols. Its relation symbols are countable when those of `s₀`
are.

## Main definitions

* `FirstOrder.Language.SkolemStage.unionSkolemLanguage`: the Skolem symbols of all finite stages.
* `FirstOrder.Language.SkolemStage.unionLanguage`: the union language.
* `FirstOrder.Language.SkolemStage.toUnion`: the inclusion of the language of a finite stage into
  the union language.

## Main results

* `FirstOrder.Language.SkolemStage.toUnion_comp_toSucc`: the inclusions are compatible.
* `FirstOrder.Language.SkolemStage.toUnion_injective`: the inclusions are injective.
* `FirstOrder.Language.SkolemStage.exists_toUnion_onFunction_eq`: every function symbol of the union
  language comes from a finite stage.
* `FirstOrder.Language.SkolemStage.countable_functions_unionLanguage`,
  `FirstOrder.Language.SkolemStage.countable_relations_unionLanguage`: countability.

## References

* D. Marker, *Lectures on Infinitary Model Theory*, Lecture Notes in Logic 46, Cambridge
  University Press, 2016, Exercise 1.24 and the proof of Theorem 5.2.
* The union language plays the role of `localColim` in `InfinitaryLogic/Methods/LocalColimit.lean`
  of cameronfreer/infinitary-logic, revision 518a366. There it is a quotient of the disjoint union
  of the stages; here it is a sum of languages.
* The recursion defining `toUnion`, the symbol and compatibility lemmas, and the proof that the
  inclusions are injective are adapted from "the union language and union fragment of the Skolem
  tower", by tauceti-ai-for-science, Tau Ceti Forgejo
  [#22576](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/22576).
-/

public section

universe u v

namespace FirstOrder.Language.SkolemStage

variable (s₀ : SkolemStage.{u, v})

/-! ### The union language -/

/-- The language of the **Skolem symbols of all finite stages** of the tower over `s₀`: an `n`-ary
function symbol is a stage `k` with an `n`-ary Skolem symbol of the formulas of that stage. There
are no relation symbols. -/
@[expose]
def unionSkolemLanguage : Language.{max u v, 0} where
  Functions n := Σ k, (skolemLanguage (s₀.tower k).formulas).Functions n
  Relations _ := Empty

/-- The language of the Skolem symbols of all finite stages has no relation symbols. -/
instance isAlgebraic_unionSkolemLanguage : s₀.unionSkolemLanguage.IsAlgebraic :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- The inclusion of the Skolem symbols of the formulas of stage `k` into those of all finite
stages. -/
def toUnionSkolemLanguage (k : ℕ) :
    skolemLanguage (s₀.tower k).formulas →ᴸ s₀.unionSkolemLanguage where
  onFunction _ f := ⟨k, f⟩
  onRelation _ r := r

/-- The inclusion of the Skolem symbols of stage `k` pairs each symbol with `k`. -/
@[simp]
theorem toUnionSkolemLanguage_onFunction {k n : ℕ}
    (f : (skolemLanguage (s₀.tower k).formulas).Functions n) :
    (s₀.toUnionSkolemLanguage k).onFunction f = ⟨k, f⟩ :=
  (rfl)

/-- The inclusion of the Skolem symbols of stage `k` is injective. -/
theorem toUnionSkolemLanguage_injective (k : ℕ) : (s₀.toUnionSkolemLanguage k).Injective :=
  ⟨fun h => sigma_mk_injective (i := k) h, fun h => h⟩

/-- The **union language** of the Skolem tower over `s₀`: the language of `s₀` together with the
Skolem symbols of all finite stages. -/
@[expose]
def unionLanguage : Language.{max u v, v} :=
  s₀.language.sum s₀.unionSkolemLanguage

/-- The inclusion of the language of the `k`-th finite stage into the union language. It is the left
injection on the symbols of `s₀`, and sends a Skolem symbol `f` adjoined at stage `j + 1` to
`⟨j, f⟩`. -/
def toUnion : (k : ℕ) → (s₀.tower k).language →ᴸ s₀.unionLanguage
  | 0 => LHom.sumInl
  | k + 1 => (toUnion k).sumElim (LHom.sumInr.comp (s₀.toUnionSkolemLanguage k))

/-- The inclusion of stage zero is the left injection into the sum. -/
theorem toUnion_zero : s₀.toUnion 0 = LHom.sumInl :=
  (rfl)

/-- The inclusion of stage `k + 1` extends that of stage `k` by the new Skolem symbols. -/
theorem toUnion_succ (k : ℕ) :
    s₀.toUnion (k + 1) = (s₀.toUnion k).sumElim (LHom.sumInr.comp (s₀.toUnionSkolemLanguage k)) :=
  (rfl)

/-- The inclusion of stage zero sends a function symbol of `s₀` to itself. -/
@[simp]
theorem toUnion_zero_onFunction {n : ℕ} (f : s₀.language.Functions n) :
    (s₀.toUnion 0).onFunction f = Sum.inl f :=
  (rfl)

/-- The inclusion of stage zero sends a relation symbol of `s₀` to itself. -/
@[simp]
theorem toUnion_zero_onRelation {n : ℕ} (r : s₀.language.Relations n) :
    (s₀.toUnion 0).onRelation r = Sum.inl r :=
  (rfl)

/-- The inclusion of stage `k + 1` agrees with that of stage `k` on the function symbols of
stage `k`. -/
@[simp]
theorem toUnion_succ_onFunction_inl {k n : ℕ} (f : (s₀.tower k).language.Functions n) :
    (s₀.toUnion (k + 1)).onFunction
        (Sum.inl f : ((s₀.tower k).language.sum (skolemLanguage (s₀.tower k).formulas)).Functions
          n) = (s₀.toUnion k).onFunction f :=
  (rfl)

/-- The inclusion of stage `k + 1` sends a new Skolem symbol `f` to `⟨k, f⟩`. -/
@[simp]
theorem toUnion_succ_onFunction_inr {k n : ℕ}
    (f : (skolemLanguage (s₀.tower k).formulas).Functions n) :
    (s₀.toUnion (k + 1)).onFunction
        (Sum.inr f : ((s₀.tower k).language.sum (skolemLanguage (s₀.tower k).formulas)).Functions
          n) = Sum.inr ⟨k, f⟩ :=
  (rfl)

/-- The inclusion of stage `k + 1` agrees with that of stage `k` on the relation symbols of
stage `k`. -/
@[simp]
theorem toUnion_succ_onRelation_inl {k n : ℕ} (r : (s₀.tower k).language.Relations n) :
    (s₀.toUnion (k + 1)).onRelation
        (Sum.inl r : ((s₀.tower k).language.sum (skolemLanguage (s₀.tower k).formulas)).Relations
          n) = (s₀.toUnion k).onRelation r :=
  (rfl)

/-! ### Compatibility of the inclusions -/

/-- **Compatibility.** The inclusion of a finite stage factors through that of the next stage. -/
@[simp]
theorem toUnion_comp_toSucc (k : ℕ) :
    (s₀.toUnion (k + 1)).comp (s₀.tower k).toSucc = s₀.toUnion k := by
  rw [toSucc_def]
  exact LHom.sumElim_comp_inl _ _

/-- Compatibility of the inclusions on function symbols. -/
@[simp]
theorem toUnion_succ_onFunction_toSucc {k n : ℕ} (f : (s₀.tower k).language.Functions n) :
    (s₀.toUnion (k + 1)).onFunction ((s₀.tower k).toSucc.onFunction f) =
      (s₀.toUnion k).onFunction f :=
  congrArg (LHom.onFunction · f) (s₀.toUnion_comp_toSucc k)

/-- Compatibility of the inclusions on relation symbols. -/
@[simp]
theorem toUnion_succ_onRelation_toSucc {k n : ℕ} (r : (s₀.tower k).language.Relations n) :
    (s₀.toUnion (k + 1)).onRelation ((s₀.tower k).toSucc.onRelation r) =
      (s₀.toUnion k).onRelation r :=
  congrArg (LHom.onRelation · r) (s₀.toUnion_comp_toSucc k)

/-- Compatibility of the inclusions on terms. -/
@[simp]
theorem toUnion_succ_onTerm_toSucc {k : ℕ} {β : Type*} (t : (s₀.tower k).language.Term β) :
    (s₀.toUnion (k + 1)).onTerm ((s₀.tower k).toSucc.onTerm t) = (s₀.toUnion k).onTerm t :=
  (congrFun (LHom.comp_onTerm _ _) t).symm.trans
    (congrArg (LHom.onTerm · t) (s₀.toUnion_comp_toSucc k))

/-- Compatibility of the inclusions on infinitary formulas. -/
@[simp]
theorem toUnion_succ_onBoundedFormulaInf_toSucc {k : ℕ} {ι α : Type*} {n : ℕ}
    (φ : (s₀.tower k).language.BoundedFormulaInf ι α n) :
    (s₀.toUnion (k + 1)).onBoundedFormulaInf ((s₀.tower k).toSucc.onBoundedFormulaInf φ) =
      (s₀.toUnion k).onBoundedFormulaInf φ :=
  (LHom.comp_onBoundedFormulaInf _ _ φ).symm.trans
    (congrArg (LHom.onBoundedFormulaInf · φ) (s₀.toUnion_comp_toSucc k))

/-! ### Symbols of the union language -/

/-- The inclusion of stage `k` reaches no Skolem symbol adjoined after stage `k`. -/
private theorem toUnion_onFunction_ne_inr {k j n : ℕ} (hkj : k ≤ j)
    (f : (s₀.tower k).language.Functions n)
    (g : (skolemLanguage (s₀.tower j).formulas).Functions n) :
    (s₀.toUnion k).onFunction f ≠ Sum.inr ⟨j, g⟩ := by
  induction k with
  | zero => exact Sum.inl_ne_inr
  | succ k ih =>
    rcases f with f | f
    · exact ih (Nat.le_of_succ_le hkj) f
    · exact fun h => Nat.ne_of_lt hkj (congrArg Sigma.fst (Sum.inr_injective h))

/-- **The inclusion of each finite stage into the union language is injective.** -/
theorem toUnion_injective (k : ℕ) : (s₀.toUnion k).Injective := by
  induction k with
  | zero => exact LHom.sumInl_injective
  | succ k ih =>
    exact ⟨@fun _ => ih.onFunction.sumElim (Sum.inr_injective.comp
      (s₀.toUnionSkolemLanguage_injective k).onFunction)
      (s₀.toUnion_onFunction_ne_inr le_rfl), @fun _ => ih.onRelation.sumElim_of_isEmpty _⟩

/-- Every function symbol of the union language comes from a finite stage. -/
theorem exists_toUnion_onFunction_eq {n : ℕ} (f : s₀.unionLanguage.Functions n) :
    ∃ k, ∃ f' : (s₀.tower k).language.Functions n, (s₀.toUnion k).onFunction f' = f := by
  rcases f with f | ⟨k, f⟩
  · exact ⟨0, f, rfl⟩
  · exact ⟨k + 1, Sum.inr f, rfl⟩

/-- Every relation symbol of the union language comes from stage zero. -/
theorem exists_toUnion_zero_onRelation_eq {n : ℕ} (r : s₀.unionLanguage.Relations n) :
    ∃ r' : s₀.language.Relations n, (s₀.toUnion 0).onRelation r' = r := by
  rcases r with r | r
  · exact ⟨r, rfl⟩
  · exact r.elim

/-! ### Countability -/

/-- When `s₀` has countably many function symbols and countably many formulas, the tower over `s₀`
has countably many Skolem symbols. -/
theorem countable_functions_unionSkolemLanguage [Countable (Σ n, s₀.language.Functions n)]
    (h₀ : s₀.formulas.Countable) : Countable (Σ n, s₀.unionSkolemLanguage.Functions n) := by
  have (k : ℕ) := countable_functions_skolemLanguage
    (s₀.countable_functions_and_formulas_tower h₀ k).2
  exact inferInstanceAs (Countable (Σ n k, (skolemLanguage (s₀.tower k).formulas).Functions n))

/-- **Countability of the function symbols.** When `s₀` has countably many function symbols and
countably many formulas, the union language has countably many function symbols. -/
theorem countable_functions_unionLanguage [Countable (Σ n, s₀.language.Functions n)]
    (h₀ : s₀.formulas.Countable) : Countable (Σ n, s₀.unionLanguage.Functions n) :=
  have := s₀.countable_functions_unionSkolemLanguage h₀
  inferInstanceAs (Countable (Σ n, (s₀.language.sum s₀.unionSkolemLanguage).Functions n))

/-- The union language has countably many relation symbols when `s₀` does. -/
instance countable_relations_unionLanguage [Countable (Σ n, s₀.language.Relations n)] :
    Countable (Σ n, s₀.unionLanguage.Relations n) :=
  inferInstanceAs (Countable (Σ n, (s₀.language.sum s₀.unionSkolemLanguage).Relations n))

end FirstOrder.Language.SkolemStage
