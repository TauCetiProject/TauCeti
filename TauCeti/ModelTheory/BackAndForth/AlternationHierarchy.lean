/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.BackAndForth.Asymmetric
public import TauCeti.ModelTheory.Infinitary.AlternationHierarchy
import TauCeti.ModelTheory.Scott.AtomicDiagram
import TauCeti.ModelTheory.BackAndForth.Karp

/-!
# Preservation and separation for the alternation hierarchy

This file connects the infinitary quantifier-alternation hierarchy `Σ^in_α` / `Π^in_α`
(`TauCeti.ModelTheory.Infinitary.AlternationHierarchy`) to Ash and Knight's asymmetric
back-and-forth relation `BFLe` (`TauCeti.ModelTheory.BackAndForth.Asymmetric`).

* Preservation (`BFLe.realize_of_isPiInf`, `BFLe.realize_of_isSigmaInf`): if `a ≤_α b`, then
  `Π^in_α` formulas transfer from `a` to `b` and `Σ^in_α` formulas transfer from `b` to `a`,
  across arbitrary relational structures and branching carriers.
* Separation (`exists_isPiInf_zero_separating`, `exists_isPiInf_one_separating`,
  `exists_isPiInf_one_add_separating`, `exists_isPiInf_separating`): whenever `¬ a ≤_α b`, a `Π^in`
  formula separates `a` from `b`. Level `0` requires no finiteness or countability, level `1`
  requires only a finite relational language, arbitrary levels hold at the shifted level `1 + α`
  for countable structures over any relational language (in `L_{ω₁ω}`), and at the sharp level `α`
  for countable structures over a finite relational language.
* Cone definability (`exists_isPiInf_one_add_iff_bfLe`, `exists_isPiInf_iff_bfLe`): in countable
  structures, the `≤_α`-cone `{b : Fin n → N | a ≤_α b}` of every tuple `a` in `M` is defined by a
  `Π^in_{1 + α}` formula of `L_{ω₁ω}` over any relational language, and by a `Π^in_α` formula over
  a finite relational language.

## References

* C. J. Ash and J. Knight, *Computable Structures and the Hyperarithmetical Hierarchy*,
  Elsevier, 2000, Chapters 7 and 15.
* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  Chapter II.
-/

public section

universe u v uι w w' o u₁ u₂

namespace TauCeti

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormulaInf

section Preservation

variable {L : Language.{u, v}} [L.IsRelational] {ι : Type uι}
variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

private theorem realize_of_isFinitaryQF {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (hab : SameAtomicType (L := L) a b) {φ : L.BoundedFormulaInf ι Empty n}
    (hφ : φ.IsFinitaryQF) :
    φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b := by
  have h0 : BFEquiv (L := L) (0 : Ordinal.{0}) n a b := BFEquiv.zero.mpr hab
  have hr : Ordinal.lift.{0} φ.qrank ≤ Ordinal.lift.{uι} (0 : Ordinal.{0}) := by
    simp [hφ.qrank_eq_zero]
  exact h0.realize_iff_of_qrank_le φ hr Empty.elim Empty.elim

private theorem bfLe_realize_zero {U : Type u₁} {V : Type u₂} [L.Structure U] [L.Structure V]
    {n : ℕ} {u : Fin n → U} {v : Fin n → V} (huv : BFLe (L := L) (0 : Ordinal.{o}) n u v)
    {φ : L.BoundedFormulaInf ι Empty n} :
    (φ.IsPiInf (0 : Ordinal.{o}) → φ.Realize Empty.elim u → φ.Realize Empty.elim v) ∧
    (φ.IsSigmaInf (0 : Ordinal.{o}) → φ.Realize Empty.elim v → φ.Realize Empty.elim u) :=
  ⟨fun hφ => (realize_of_isFinitaryQF huv.sameAtomicType (isPiInf_zero.mp hφ)).mp,
   fun hφ => (realize_of_isFinitaryQF huv.sameAtomicType (isSigmaInf_zero.mp hφ)).mpr⟩

private theorem bfLe_realize_step {α : Ordinal.{o}} (hα : 0 < α)
    {U : Type u₁} {V : Type u₂} [L.Structure U] [L.Structure V]
    (ih : ∀ β < α, ∀ {n : ℕ} {v : Fin n → V} {u : Fin n → U}, BFLe (L := L) β n v u →
      ∀ {φ : L.BoundedFormulaInf ι Empty n},
        (φ.IsPiInf β → φ.Realize Empty.elim v → φ.Realize Empty.elim u) ∧
        (φ.IsSigmaInf β → φ.Realize Empty.elim u → φ.Realize Empty.elim v))
    {n : ℕ} {u : Fin n → U} {v : Fin n → V} (huv : BFLe (L := L) α n u v)
    {φ : L.BoundedFormulaInf ι Empty n} :
    (φ.IsPiInf α → φ.Realize Empty.elim u → φ.Realize Empty.elim v) ∧
    (φ.IsSigmaInf α → φ.Realize Empty.elim v → φ.Realize Empty.elim u) := by
  refine ⟨fun hφ ha => ?_, fun hφ hb => ?_⟩
  · refine hφ.induction_on hα
      (motive := fun {k} (θ : L.BoundedFormulaInf ι Empty k) =>
        ∀ {u : Fin k → U} {v : Fin k → V},
          BFLe (L := L) α k u v → θ.Realize Empty.elim u → θ.Realize Empty.elim v)
      (fun {k l β} hβ {ψ} hψ u v huv ha => ?_)
      (fun {k φs} _ hih u v huv ha => ?_) huv ha
    · rw [realize_allsLast] at ha ⊢
      intro y
      obtain ⟨x, hx⟩ := (BFLe.iff_of_pos hα u v).mp huv β hβ l y
      exact (ih β hβ hx).2 hψ (ha x)
    · rw [realize_iInf] at ha ⊢
      exact fun i => hih i huv (ha i)
  · refine hφ.induction_on hα
      (motive := fun {k} (θ : L.BoundedFormulaInf ι Empty k) =>
        ∀ {u : Fin k → U} {v : Fin k → V},
          BFLe (L := L) α k u v → θ.Realize Empty.elim v → θ.Realize Empty.elim u)
      (fun {k l β} hβ {ψ} hψ u v huv hb => ?_)
      (fun {k φs} _ hih u v huv hb => ?_) huv hb
    · rw [realize_exsLast] at hb ⊢
      obtain ⟨y, hy⟩ := hb
      obtain ⟨x, hx⟩ := (BFLe.iff_of_pos hα u v).mp huv β hβ l y
      exact ⟨x, (ih β hβ hx).1 hψ hy⟩
    · rw [realize_iSup] at hb ⊢
      obtain ⟨i, hi⟩ := hb
      exact ⟨i, hih i huv hi⟩

private theorem bfLe_realize_pair (α : Ordinal.{o}) :
    (∀ {n : ℕ} {a : Fin n → M} {b : Fin n → N}, BFLe (L := L) α n a b →
      ∀ {φ : L.BoundedFormulaInf ι Empty n},
        (φ.IsPiInf α → φ.Realize Empty.elim a → φ.Realize Empty.elim b) ∧
        (φ.IsSigmaInf α → φ.Realize Empty.elim b → φ.Realize Empty.elim a)) ∧
    (∀ {n : ℕ} {b : Fin n → N} {a : Fin n → M}, BFLe (L := L) α n b a →
      ∀ {φ : L.BoundedFormulaInf ι Empty n},
        (φ.IsPiInf α → φ.Realize Empty.elim b → φ.Realize Empty.elim a) ∧
        (φ.IsSigmaInf α → φ.Realize Empty.elim a → φ.Realize Empty.elim b)) := by
  induction α using Ordinal.lt_wf.induction with
  | ind α ih =>
    rcases eq_or_lt_of_le (bot_le : (0 : Ordinal.{o}) ≤ α) with rfl | hα
    · exact ⟨bfLe_realize_zero, bfLe_realize_zero⟩
    · exact ⟨bfLe_realize_step hα (fun β hβ => (ih β hβ).2),
        bfLe_realize_step hα (fun β hβ => (ih β hβ).1)⟩

/-- If `a ≤_α b`, every `Π^in_α` formula realized by `a` is realized by `b`. -/
theorem BFLe.realize_of_isPiInf {α : Ordinal.{o}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (hab : BFLe (L := L) α n a b) {φ : L.BoundedFormulaInf ι Empty n} (hφ : φ.IsPiInf α)
    (ha : φ.Realize Empty.elim a) : φ.Realize Empty.elim b :=
  ((bfLe_realize_pair (M := M) (N := N) α).1 hab).1 hφ ha

/-- If `a ≤_α b`, every `Σ^in_α` formula realized by `b` is realized by `a`. -/
theorem BFLe.realize_of_isSigmaInf {α : Ordinal.{o}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (hab : BFLe (L := L) α n a b) {φ : L.BoundedFormulaInf ι Empty n} (hφ : φ.IsSigmaInf α)
    (hb : φ.Realize Empty.elim b) : φ.Realize Empty.elim a :=
  ((bfLe_realize_pair (M := M) (N := N) α).1 hab).2 hφ hb

end Preservation

section Separation

variable {L : Language.{u, v}} [L.IsRelational]

/-- Whenever two tuples in relational structures have distinct atomic types, a `Π^in_0`
formula (over any carrier `ι`) separates them, without assuming finiteness of the language
or countability of the structures. -/
theorem exists_isPiInf_zero_separating {ι : Type uι} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : ¬ SameAtomicType (L := L) a b) :
    ∃ φ : L.BoundedFormulaInf ι Empty n, φ.IsPiInf (0 : Ordinal.{o}) ∧
      φ.Realize Empty.elim a ∧ ¬ φ.Realize Empty.elim b := by
  classical
  rw [sameAtomicType_def] at h
  push Not at h
  obtain ⟨i, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := h
  · refine ⟨i.toFormula.toInf,
      isPiInf_zero.mpr i.isQF_toFormula.isFinitaryQF_toInf, ?_, ?_⟩
    · simpa [BoundedFormula.realize_toInf] using ha
    · simpa [BoundedFormula.realize_toInf] using hb
  · refine ⟨i.toFormula.not.toInf,
      isPiInf_zero.mpr i.isQF_toFormula.not.isFinitaryQF_toInf, ?_, ?_⟩
    · simpa [BoundedFormula.realize_toInf] using ha
    · simpa [BoundedFormula.realize_toInf] using hb

/-- Over a finite relational language, whenever `¬ a ≤_1 b`, a `Π^in_1` formula (over any
carrier `ι`) separates `a` from `b`, without assuming countability of the structures. -/
theorem exists_isPiInf_one_separating [Finite (Σ k, L.Relations k)] {ι : Type uι}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : ¬ BFLe (L := L) (1 : Ordinal.{o}) n a b) :
    ∃ φ : L.BoundedFormulaInf ι Empty n, φ.IsPiInf (1 : Ordinal.{o}) ∧
      φ.Realize Empty.elim a ∧ ¬ φ.Realize Empty.elim b := by
  rw [BFLe.one] at h
  push Not at h
  obtain ⟨l, y, hy⟩ := h
  let θ : L.BoundedFormula Empty (n + l) :=
    (firstOrderAtomicDiagram (L := L) (Fin.append b y)).not
  refine ⟨BoundedFormulaInf.allsLast θ.toInf,
    IsPiInf.allsLast (zero_lt_one' Ordinal.{o})
      (isSigmaInf_zero.mpr (isQF_firstOrderAtomicDiagram _).not.isFinitaryQF_toInf),
    ?_, ?_⟩
  · rw [BoundedFormulaInf.realize_allsLast]
    intro x
    simpa [θ, BoundedFormula.realize_toInf] using hy x
  · rw [BoundedFormulaInf.realize_allsLast]
    intro hb
    simpa [θ, BoundedFormula.realize_toInf] using hb y

/-- Same-universe case of `exists_isPiInf_separating`, proved by transfinite induction on `α`. -/
private theorem exists_isPiInf_separating_same_univ [Finite (Σ k, L.Relations k)]
    {M N : Type w} [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    {α : Ordinal.{o}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : ¬ BFLe (L := L) α n a b) :
    ∃ φ : L.BoundedFormulaω Empty n, φ.IsPiInf α ∧
      φ.Realize Empty.elim a ∧ ¬ φ.Realize Empty.elim b := by
  induction α using Ordinal.lt_wf.induction generalizing M N n with
  | ind α ih =>
    rcases eq_or_lt_of_le (bot_le : (0 : Ordinal.{o}) ≤ α) with rfl | hα
    · exact exists_isPiInf_zero_separating (mt BFLe.zero.mpr h)
    · rw [BFLe.iff_of_pos hα] at h
      push Not at h
      obtain ⟨β, hβ, l, y, hy⟩ := h
      rcases eq_or_lt_of_le (bot_le : (0 : Ordinal.{o}) ≤ β) with rfl | hβpos
      · have h1 : ¬ BFLe (L := L) (1 : Ordinal.{o}) n a b := fun h1 => by
          obtain ⟨x, hx⟩ := (BFLe.one a b).mp h1 l y
          exact hy x (BFLe.zero.mpr hx)
        obtain ⟨φ, hφ, ha, hb⟩ := exists_isPiInf_one_separating (ι := ℕ) h1
        exact ⟨φ, hφ.mono (Order.one_le_iff_pos.mpr hα), ha, hb⟩
      · have hsep : ∀ x : Fin l → M, ∃ ψ : L.BoundedFormulaω Empty (n + l),
            ψ.IsSigmaInf β ∧ ψ.Realize Empty.elim (Fin.append a x) ∧
              ¬ ψ.Realize Empty.elim (Fin.append b y) := by
          intro x
          obtain ⟨θ, hθ, hby, hax⟩ := ih β hβ (hy x)
          obtain ⟨ψ, hψ, hsem⟩ := hθ.exists_isSigmaInf_not
          exact ⟨ψ, hψ, (hsem M Empty.elim _).mpr hax,
            fun h => (hsem N Empty.elim _).mp h hby⟩
        choose ψ hψ hψa hψb using hsep
        let : Encodable (Fin l → M) := Encodable.ofCountable (Fin l → M)
        let c := IndexCoding.ofEncodable (Fin l → M)
        let χ : L.BoundedFormulaω Empty (n + l) := BoundedFormulaInf.iSupAlong c ψ
        have hχ : χ.IsSigmaInf β := IsSigmaInf.iSupAlong hβpos c hψ
        refine ⟨BoundedFormulaInf.allsLast χ, IsPiInf.allsLast hβ hχ, ?_, ?_⟩
        · rw [BoundedFormulaInf.realize_allsLast]
          intro x
          exact BoundedFormulaInf.realize_iSupAlong.mpr ⟨x, hψa x⟩
        · rw [BoundedFormulaInf.realize_allsLast]
          intro hb
          obtain ⟨x, hx⟩ := BoundedFormulaInf.realize_iSupAlong.mp (hb y)
          exact hψb x hx

/-- Transport a same-universe `Π^in_γ` separating formula across an arbitrary target universe `w'`
via `Shrink.{w} N`. -/
private theorem lift_separating_of_same_univ {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Countable N]
    {α γ : Ordinal.{o}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (hsame : ∀ {N' : Type w} [L.Structure N'] [Countable N'] {b' : Fin n → N'},
      ¬ BFLe (L := L) α n a b' →
      ∃ φ : L.BoundedFormulaω Empty n, φ.IsPiInf γ ∧
        φ.Realize Empty.elim a ∧ ¬ φ.Realize Empty.elim b')
    (h : ¬ BFLe (L := L) α n a b) :
    ∃ φ : L.BoundedFormulaω Empty n, φ.IsPiInf γ ∧
      φ.Realize Empty.elim a ∧ ¬ φ.Realize Empty.elim b := by
  let e : N ≃ Shrink.{w} N := equivShrink.{w, w'} N
  let _ : L.Structure (Shrink.{w} N) := e.inducedStructure
  have : Countable (Shrink.{w} N) := Countable.of_equiv N e
  let f : N ≃[L] Shrink.{w} N := e.inducedStructureEquiv
  have hcomp : f.symm ∘ (f ∘ b) = b := funext fun i => f.symm_apply_apply (b i)
  have hfb_le : BFLe (L := L) α n (f ∘ b) b := by
    have htmp := f.symm.bfLe α (f ∘ b)
    rwa [hcomp] at htmp
  have h' : ¬ BFLe (L := L) α n a (f ∘ b) := fun hab => h (hab.trans hfb_le)
  obtain ⟨φ, hφ, ha, hfb⟩ := hsame h'
  exact ⟨φ, hφ, ha, fun hb => hfb ((f.bfLe γ b).realize_of_isPiInf hφ hb)⟩

/-- Same-universe case of `exists_isPiInf_one_add_separating`, carrying uniform `BFLe α`
preservation at level `1 + α` without assuming finiteness of the language. -/
private theorem exists_isPiInf_one_add_separating_same_univ
    {M N : Type w} [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    {α : Ordinal.{o}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : ¬ BFLe (L := L) α n a b) :
    ∃ φ : L.BoundedFormulaω Empty n, φ.IsPiInf (1 + α) ∧
      φ.Realize Empty.elim a ∧ ¬ φ.Realize Empty.elim b ∧
      ∀ {P Q : Type w} [L.Structure P] [L.Structure Q] {u : Fin n → P} {v : Fin n → Q},
        BFLe (L := L) α n u v → φ.Realize Empty.elim u → φ.Realize Empty.elim v := by
  induction α using Ordinal.lt_wf.induction generalizing M N n with
  | ind α ih =>
    rcases eq_or_lt_of_le (bot_le : (0 : Ordinal.{o}) ≤ α) with rfl | hα
    · obtain ⟨φ, hφ, ha, hb⟩ := exists_isPiInf_zero_separating (ι := ℕ) (mt BFLe.zero.mpr h)
      exact ⟨φ, hφ.mono bot_le, ha, hb, fun huv hu => huv.realize_of_isPiInf hφ hu⟩
    · rw [BFLe.iff_of_pos hα] at h
      push Not at h
      obtain ⟨β, hβ, l, y, hy⟩ := h
      have hsep : ∀ x : Fin l → M, ∃ ψ : L.BoundedFormulaω Empty (n + l),
          ψ.IsSigmaInf (1 + β) ∧ ψ.Realize Empty.elim (Fin.append a x) ∧
            ¬ ψ.Realize Empty.elim (Fin.append b y) ∧
            ∀ {P Q : Type w} [L.Structure P] [L.Structure Q]
              {u : Fin (n + l) → P} {v : Fin (n + l) → Q},
              BFLe (L := L) β (n + l) u v → ψ.Realize Empty.elim v → ψ.Realize Empty.elim u := by
        intro x
        obtain ⟨θ, hθ, hby, hax, hpres⟩ := ih β hβ (hy x)
        obtain ⟨ψ, hψ, hsem⟩ := hθ.exists_isSigmaInf_not.{u, v, 0, 0, w, o}
        exact ⟨ψ, hψ, (hsem M Empty.elim _).mpr hax, fun h => (hsem N Empty.elim _).mp h hby,
          fun {P Q _ _ u v} huv hv => (hsem P Empty.elim u).mpr fun hu =>
            (hsem Q Empty.elim v).mp hv (hpres huv hu)⟩
      choose ψ hψ hψa hψb hψpres using hsep
      let : Encodable (Fin l → M) := Encodable.ofCountable (Fin l → M)
      let c := IndexCoding.ofEncodable (Fin l → M)
      let χ : L.BoundedFormulaω Empty (n + l) := BoundedFormulaInf.iSupAlong c ψ
      have hχ : χ.IsSigmaInf (1 + β) :=
        IsSigmaInf.iSupAlong (lt_of_lt_of_le zero_lt_one le_self_add) c hψ
      refine ⟨BoundedFormulaInf.allsLast χ,
        IsPiInf.allsLast ((add_lt_add_iff_left 1).mpr hβ) hχ, ?_, ?_, ?_⟩
      · rw [BoundedFormulaInf.realize_allsLast]
        intro x
        exact BoundedFormulaInf.realize_iSupAlong.mpr ⟨x, hψa x⟩
      · rw [BoundedFormulaInf.realize_allsLast]
        intro hb
        obtain ⟨x, hx⟩ := BoundedFormulaInf.realize_iSupAlong.mp (hb y)
        exact hψb x hx
      · intro P Q _ _ u v huv hu
        rw [BoundedFormulaInf.realize_allsLast] at hu ⊢
        intro y'
        obtain ⟨x', hx'⟩ := (BFLe.iff_of_pos hα u v).mp huv β hβ l y'
        obtain ⟨x, hx⟩ := BoundedFormulaInf.realize_iSupAlong.mp (hu x')
        exact BoundedFormulaInf.realize_iSupAlong.mpr ⟨x, hψpres x hx' hx⟩

/-- In countable structures over any relational language, whenever `¬ a ≤_α b`, there is a
`Π^in_{1 + α}` formula realized by `a` and not by `b`. -/
theorem exists_isPiInf_one_add_separating
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    {α : Ordinal.{o}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : ¬ BFLe (L := L) α n a b) :
    ∃ φ : L.BoundedFormulaω Empty n, φ.IsPiInf (1 + α) ∧
      φ.Realize Empty.elim a ∧ ¬ φ.Realize Empty.elim b :=
  lift_separating_of_same_univ
    (fun h' =>
      let ⟨φ, hφ, ha, hb, _⟩ := exists_isPiInf_one_add_separating_same_univ h'
      ⟨φ, hφ, ha, hb⟩) h

/-- Same-universe case of `exists_isPiInf_one_add_iff_bfLe`, without assuming finiteness of the
language. -/
private theorem exists_isPiInf_one_add_iff_bfLe_same_univ
    {M N : Type w} [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    (α : Ordinal.{o}) {n : ℕ} (a : Fin n → M) :
    ∃ φ : L.BoundedFormulaω Empty n, φ.IsPiInf (1 + α) ∧
      ∀ b : Fin n → N, φ.Realize Empty.elim b ↔ BFLe (L := L) α n a b := by
  let T := {b : Fin n → N // ¬ BFLe (L := L) α n a b}
  have hsep (t : T) := exists_isPiInf_one_add_separating_same_univ t.property
  choose φ hφ hφa hφt hpres using hsep
  let : Encodable T := Encodable.ofCountable T
  let c := IndexCoding.ofEncodable T
  refine ⟨BoundedFormulaInf.iInfAlong c φ,
    IsPiInf.iInfAlong (lt_of_lt_of_le zero_lt_one le_self_add) c hφ, fun b => ?_⟩
  rw [BoundedFormulaInf.realize_iInfAlong]
  exact ⟨fun hb => by_contra fun hnot => hφt ⟨b, hnot⟩ (hb ⟨b, hnot⟩),
    fun hab t => hpres t hab (hφa t)⟩

/-- In countable structures over any relational language, the `≤_α`-cone
`{b : Fin n → N | a ≤_α b}` of every finite tuple `a` in `M` is defined by a `Π^in_{1 + α}`
formula. -/
theorem exists_isPiInf_one_add_iff_bfLe
    {M : Type w} (N : Type w') [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    (α : Ordinal.{o}) {n : ℕ} (a : Fin n → M) :
    ∃ φ : L.BoundedFormulaω Empty n, φ.IsPiInf (1 + α) ∧
      ∀ b : Fin n → N, φ.Realize Empty.elim b ↔ BFLe (L := L) α n a b := by
  let e : N ≃ Shrink.{w} N := equivShrink.{w, w'} N
  let _ : L.Structure (Shrink.{w} N) := e.inducedStructure
  have : Countable (Shrink.{w} N) := Countable.of_equiv N e
  let f : N ≃[L] Shrink.{w} N := e.inducedStructureEquiv
  obtain ⟨φ, hφ, hdef⟩ :=
    exists_isPiInf_one_add_iff_bfLe_same_univ (L := L) (N := Shrink.{w} N) α a
  refine ⟨φ, hφ, fun b => ?_⟩
  have hcomp : f.symm ∘ (f ∘ b) = b := funext fun i => f.symm_apply_apply (b i)
  have hfb_le (γ : Ordinal.{o}) : BFLe (L := L) γ n (f ∘ b) b := by
    have htmp := f.symm.bfLe γ (f ∘ b)
    rwa [hcomp] at htmp
  have hreal : φ.Realize Empty.elim b ↔ φ.Realize Empty.elim (f ∘ b) :=
    ⟨(f.bfLe (1 + α) b).realize_of_isPiInf hφ, (hfb_le (1 + α)).realize_of_isPiInf hφ⟩
  rw [hreal, hdef (f ∘ b)]
  exact ⟨fun hab => hab.trans (hfb_le α), fun hab => hab.trans (f.bfLe α b)⟩

/-- In countable structures over a finite relational language, whenever `¬ a ≤_α b`, there is a
`Π^in_α` formula realized by `a` and not by `b`. -/
theorem exists_isPiInf_separating [Finite (Σ k, L.Relations k)]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    {α : Ordinal.{o}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : ¬ BFLe (L := L) α n a b) :
    ∃ φ : L.BoundedFormulaω Empty n, φ.IsPiInf α ∧
      φ.Realize Empty.elim a ∧ ¬ φ.Realize Empty.elim b :=
  lift_separating_of_same_univ exists_isPiInf_separating_same_univ h

/-- In countable structures over a finite relational language, the `≤_α`-cone
`{b : Fin n → N | a ≤_α b}` of every finite tuple `a` in `M` is defined by a `Π^in_α` formula. -/
theorem exists_isPiInf_iff_bfLe [Finite (Σ k, L.Relations k)]
    {M : Type w} (N : Type w') [L.Structure M] [L.Structure N] [Countable M] [Countable N]
    (α : Ordinal.{o}) {n : ℕ} (a : Fin n → M) :
    ∃ φ : L.BoundedFormulaω Empty n, φ.IsPiInf α ∧
      ∀ b : Fin n → N, φ.Realize Empty.elim b ↔ BFLe (L := L) α n a b := by
  rcases eq_or_lt_of_le (bot_le : (0 : Ordinal.{o}) ≤ α) with rfl | hα
  · refine ⟨(firstOrderAtomicDiagram (L := L) a).toOmega,
      isPiInf_zero.mpr (isQF_firstOrderAtomicDiagram a).isFinitaryQF_toInf, fun b => ?_⟩
    simp [BoundedFormula.realize_toInf]
  · let T := {b : Fin n → N // ¬ BFLe (L := L) α n a b}
    have hsep (t : T) : ∃ φ : L.BoundedFormulaω Empty n, φ.IsPiInf α ∧
        φ.Realize Empty.elim a ∧ ¬ φ.Realize Empty.elim t.val :=
      exists_isPiInf_separating t.property
    choose φ hφ hφa hφt using hsep
    let : Encodable T := Encodable.ofCountable T
    let c := IndexCoding.ofEncodable T
    refine ⟨BoundedFormulaInf.iInfAlong c φ, IsPiInf.iInfAlong hα c hφ, fun b => ?_⟩
    rw [BoundedFormulaInf.realize_iInfAlong]
    constructor
    · intro hb
      by_contra hnot
      exact hφt ⟨b, hnot⟩ (hb ⟨b, hnot⟩)
    · intro hab t
      exact hab.realize_of_isPiInf (hφ t) (hφa t)

end Separation

end TauCeti
