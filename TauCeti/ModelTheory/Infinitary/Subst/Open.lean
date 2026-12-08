/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.ToFormula
public import TauCeti.ModelTheory.Infinitary.Subst.Bounds

/-!
# Opening bound positions and bound substitution

An infinitary formula `φ` with `n` bound positions can be instantiated at a tuple `ts` of terms
in two ways: open the bound positions into free variables with `BoundedFormulaInf.toFormula` and
substitute `ts` for those variables with `TauCeti.BoundedFormulaInf.subst`, or substitute the
terms for the bound positions directly with `BoundedFormulaInf.substBounds`. This file proves that
the two agree (`TauCeti.BoundedFormulaInf.subst_toFormula_eq_substBounds`). The first way is how
the finitary instances of the sequent calculus are defined, through Mathlib's
`BoundedFormula.toFormula`; the second is the instantiation `BoundedFormulaInf.inst` used by
consistency properties. Since `BoundedFormula.toInf` commutes with opening and with substitution,
the agreement transfers finitary instances to infinitary ones.

The comparison rests on identities between the free-variable operations and the operations on
bound positions, each proved by induction on formulas:

* free substitution commutes with bound substitution (`subst_substBounds`), and with relabelling
  (`TauCeti.BoundedFormulaInf.relabel_subst_eq_subst_relabel`, in
  `TauCeti/ModelTheory/Infinitary/Substitution.lean`);
* two relabellings compose to one, up to the reassociation `m' + (m + n) = (m' + m) + n` of the
  bound positions, written as `BoundedFormulaInf.mapBound` along `Fin.cast`
  (`relabel_relabel`), and relabelling along `Sum.inl` only renames the bound positions
  (`relabel_sumInl`);
* closing the opened positions again recovers the formula (`relabel_toFormula`);
* opening after a bound substitution is substituting into the opened formula
  (`BoundedFormulaInf.toFormula_substBounds`).

## Main results

* `TauCeti.BoundedFormulaInf.subst_toFormula_eq_substBounds`: substituting closed terms into the
  opened formula is substituting them for the bound positions.
* `FirstOrder.Language.BoundedFormulaInf.toFormula_substBounds`: opening commutes with bound
  substitution.
* `TauCeti.BoundedFormulaInf.relabel_toFormula`: closing the opened positions is the identity.
* `TauCeti.BoundedFormulaInf.relabel_relabel`: composition of relabellings.
* `TauCeti.BoundedFormulaInf.subst_substBounds`: free substitution commutes with bound
  substitution.

## References

The proof of `toFormula_substBounds` follows that of the finitary identity
`BoundedFormula.toFormula_subst` of `TauCeti/ModelTheory/Substitution.lean`, and
`relabel_sumInl` is the infinitary form of Mathlib's `BoundedFormula.relabel_sumInl`.
-/

public section

universe u v uι uα uβ uγ

open FirstOrder Language

namespace TauCeti.BoundedFormulaInf

open FirstOrder.Language.BoundedFormulaInf

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα} {β : Type uβ} {γ : Type uγ}

/-! ### Free and bound substitution -/

/-- Free substitution commutes with bound substitution: substituting `f` for the free variables
after substituting `σ` for the bound positions substitutes `f` inside the terms of `σ`. -/
theorem subst_substBounds : ∀ {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k))
    (φ : L.BoundedFormulaInf ι α m) (f : α → L.Term β),
    subst (substBounds σ φ) f =
      substBounds
        (fun i => (σ i).subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr)))
        (subst φ f) := by
  have hterm {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k)) (f : α → L.Term β) :
      (fun x => (Sum.elim (Term.var ∘ Sum.inl) σ x).subst
        (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr))) =
      fun x => (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr) x).subst
        (Sum.elim (Term.var ∘ Sum.inl)
          fun i =>
            (σ i).subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr))) := by
    funext x
    rcases x with a | i
    · simp [Term.relabel_eq_subst, Function.comp_def]
    · simp
  have hlift {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k)) (f : α → L.Term β) :
      (fun i =>
          (liftSubst σ i).subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr))) =
        liftSubst fun i =>
          (σ i).subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr)) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      simp only [liftSubst_castSucc, Term.subst_relabel, Term.relabel_subst]
      congr 1
      funext x
      rcases x with a | j <;> simp [Term.relabel_relabel, Function.comp_def]
  intro m k σ φ f
  induction φ generalizing k with
  | falsum => simp
  | equal t₁ t₂ => simp only [substBounds_equal, subst_equal, Term.subst_subst, hterm]
  | rel R ts => simp only [substBounds_rel, subst_rel, Term.subst_subst, hterm]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih => simp only [substBounds_all, subst_all, ih, hlift]
  | iSup φs ih => simp [ih]
  | iInf φs ih => simp [ih]

/-! ### Relabelling -/

/-- Two successive relabellings are one relabelling, along the composite of `g` with
`BoundedFormula.relabelAux g' m`, followed by the cast of bound positions that reassociates
`(m' + m) + n` as `m' + (m + n)`. -/
theorem relabel_relabel {m m' : ℕ} (g : α → β ⊕ Fin m) (g' : β → γ ⊕ Fin m') :
    ∀ {n} (φ : L.BoundedFormulaInf ι α n),
      relabel g' (relabel g φ) =
        BoundedFormulaInf.mapBound (Fin.cast (Nat.add_assoc m' m n))
          (relabel (BoundedFormula.relabelAux g' m ∘ g) φ) := by
  have hterm {n : ℕ} :
      BoundedFormula.relabelAux g' (m + n) ∘ BoundedFormula.relabelAux g n =
        Sum.map id (Fin.cast (Nat.add_assoc m' m n)) ∘
          BoundedFormula.relabelAux (BoundedFormula.relabelAux g' m ∘ g) n := by
    funext x
    rcases x with a | i
    · rcases hg : g a with b | j
      · rcases hg' : g' b with c | l
        · simp [BoundedFormula.relabelAux, hg, hg']
        · simp [BoundedFormula.relabelAux, hg, hg', Fin.ext_iff]
      · simp [BoundedFormula.relabelAux, hg, Fin.ext_iff]
    · simp [BoundedFormula.relabelAux, Fin.ext_iff]; omega
  have hsnoc {n : ℕ} :
      (Fin.snoc (fun i => (Fin.cast (Nat.add_assoc m' m n) i).castSucc)
        (Fin.last (m' + (m + n))) : Fin (m' + m + n + 1) → Fin (m' + (m + n) + 1)) =
        Fin.cast (Nat.add_assoc m' m (n + 1)) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp [Fin.ext_iff]; omega
    | cast i => simp
  intro n φ
  induction φ with
  | falsum => simp
  | equal t₁ t₂ => simp [Term.relabel_relabel, hterm]
  | rel R ts => simp [Term.relabel_relabel, hterm]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih => simp [ih, hsnoc]
  | iSup φs ih => simp [ih]
  | iInf φs ih => simp [ih]


/-- Relabelling along `Sum.inl` adds no bound positions: it only renames the `n` positions as the
`0 + n` positions of the result. -/
theorem relabel_sumInl : ∀ {n} (φ : L.BoundedFormulaInf ι α n),
    relabel (Sum.inl : α → α ⊕ Fin 0) φ =
      BoundedFormulaInf.mapBound (Fin.cast (Nat.zero_add n).symm) φ := by
  have hterm {n : ℕ} : BoundedFormula.relabelAux (Sum.inl : α → α ⊕ Fin 0) n =
      Sum.map id (Fin.cast (Nat.zero_add n).symm) := by
    rw [BoundedFormula.relabelAux_sumInl]
    congr 1
    funext i
    simp
  have hsnoc {n : ℕ} :
      (Fin.snoc (fun i => (Fin.cast (Nat.zero_add n).symm i).castSucc) (Fin.last (0 + n)) :
        Fin (n + 1) → Fin (0 + n + 1)) = Fin.cast (Nat.zero_add (n + 1)).symm := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  intro n φ
  induction φ with
  | falsum => simp
  | equal t₁ t₂ => simp [hterm]
  | rel R ts => simp [hterm]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih => simp [ih, hsnoc]
  | iSup φs ih => simp [ih]
  | iInf φs ih => simp [ih]

/-- Closing the opened bound positions of `toFormula φ` again, by relabelling the right summand of
the free variables to bound positions, recovers `φ`. -/
theorem relabel_toFormula : ∀ {n} (φ : L.BoundedFormulaInf ι α n),
    relabel (id : α ⊕ Fin n → α ⊕ Fin n) (toFormula φ) = φ := by
  have hterm {n : ℕ} :
      BoundedFormula.relabelAux (id : α ⊕ Fin n → α ⊕ Fin n) 0 ∘ Sum.inl = id := by
    funext x
    rcases x with a | i
    · simp [BoundedFormula.relabelAux]
    · simp only [BoundedFormula.relabelAux, Function.comp_apply, Sum.map_inl,
        Equiv.sumAssoc_apply_inl_inr,
        Sum.map_inr, id_eq]
      exact congrArg _ (Fin.ext (by rw [finSumFinEquiv_apply_left]; rfl))
  have hall {n : ℕ} :
      BoundedFormula.relabelAux (id : α ⊕ Fin n → α ⊕ Fin n) 1 ∘
        (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.map Sum.inr id ∘ finSumFinEquiv.symm) :
          α ⊕ Fin (n + 1) → (α ⊕ Fin n) ⊕ Fin 1) = id := by
    funext x
    rcases x with a | i
    · simp [BoundedFormula.relabelAux]
    · induction i using Fin.lastCases with
      | last => simp [BoundedFormula.relabelAux, Fin.ext_iff]
      | cast i => simp [BoundedFormula.relabelAux, Fin.ext_iff]
  intro n φ
  induction φ with
  | falsum => simp
  | equal t₁ t₂ => simp [Term.relabel_relabel, hterm]
  | rel R ts => simp [Term.relabel_relabel, hterm]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    rw [toFormula_all, relabel_all, relabel_relabel, hall, ih]
    simp
  | iSup φs ih => simp [ih]
  | iInf φs ih => simp [ih]


end TauCeti.BoundedFormulaInf

namespace FirstOrder.Language.BoundedFormulaInf

open TauCeti.BoundedFormulaInf

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα}

/-! ### Opening bound positions -/

/-- Opening the bound positions after substituting `σ` for them is substituting `σ` for the
opened positions of the original formula, keeping the other free variables. -/
theorem toFormula_substBounds : ∀ {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k))
    (φ : L.BoundedFormulaInf ι α m),
    toFormula (substBounds σ φ) =
      subst (toFormula φ) (Sum.elim (fun a => Term.var (Sum.inl a)) σ) := by
  intro m k σ φ
  induction φ generalizing k with
  | falsum => simp
  | equal t₁ t₂ => simp [Function.comp_def]
  | rel R ts => simp [Function.comp_def]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    rw [substBounds_all, toFormula_all, ih, toFormula_all, subst_all,
      relabel_subst_eq_subst_relabel]
    rintro (a | i)
    · simp
    · induction i using Fin.lastCases with
      | last => simp
      | cast i =>
        simp only [Sum.elim_inr, liftSubst_castSucc, Term.relabel_relabel, Function.comp_apply,
          finSumFinEquiv_symm_apply_castSucc, Sum.map_inl, Sum.elim_inl]
        congr 1
        funext x
        rcases x with a | l
        · rfl
        · simp [finSumFinEquiv_symm_apply_castSucc]
  | iSup φs ih => simp [ih]
  | iInf φs ih => simp [ih]


end FirstOrder.Language.BoundedFormulaInf

namespace TauCeti.BoundedFormulaInf

open FirstOrder.Language.BoundedFormulaInf

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα}

/-- Substituting the terms `ts` for the opened bound positions of `φ` is substituting them for the
bound positions of `φ` directly. This is the agreement of the two ways of instantiating a formula
at a tuple of terms. -/
theorem subst_toFormula_eq_substBounds {n : ℕ} (φ : L.BoundedFormulaInf ι α n)
    (ts : Fin n → L.Term α) :
    subst (toFormula φ) (Sum.elim Term.var ts) =
      substBounds (fun i => (ts i).relabel Sum.inl) φ := by
  have h := congrArg (relabel (id : α ⊕ Fin 0 → α ⊕ Fin 0))
    (toFormula_substBounds (fun i => (ts i).relabel Sum.inl) φ)
  rw [relabel_toFormula, relabel_subst_eq_subst_relabel (g' := Sum.inl)
    (F' := Sum.elim Term.var ts), relabel_sumInl] at h
  · rw [h]
    congr 1
    have hcast : (Fin.cast (Nat.zero_add 0).symm : Fin 0 → Fin (0 + 0)) = id :=
      funext fun i => i.elim0
    rw [hcast, mapBound_id]
  · rintro (a | i) <;> simp

end TauCeti.BoundedFormulaInf
