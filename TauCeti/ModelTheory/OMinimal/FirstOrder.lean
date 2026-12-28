/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Definability.Basic
public import TauCeti.ModelTheory.OMinimal.Basic

/-!
# O-minimal structures and first-order definability

O-minimal structures can be given by a first-order language `L` with an `L`-structure on a linearly
ordered type `R`. Suppose the strict order of `R` is definable with parameters, and every subset of
`R¹` definable with parameters is a finite union of points and open intervals. Then the sets
definable with parameters are the definable sets of an o-minimal structure
`TauCeti.OMinimalStructure.ofFirstOrder L`. Expansions of the real field, such as the one by the
exponential function, are defined in this way.

Conversely, let `S` be an o-minimal structure on `R`. If the function symbols of `L` have
`S`-definable graphs and its relation symbols define `S`-definable sets, then every set definable in
`L` with parameters is `S`-definable. So a set described by a first-order formula in `S`-definable
sets and functions is `S`-definable. In particular `S` is `ofFirstOrder` of the language
`TauCeti.OMinimalStructure.language S`, which has one relation symbol for each `S`-definable set.

## Main definitions

* `TauCeti.OMinimalStructure.ofFirstOrder`: the o-minimal structure of the sets definable with
  parameters in a first-order structure.
* `TauCeti.OMinimalStructure.language`: the relational language of the definable sets of an
  o-minimal structure, interpreted on `R` by `TauCeti.OMinimalStructure.languageStructure`; the
  symbol of a definable set is `TauCeti.OMinimalStructure.relationSymbol`.

## Main results

* `TauCeti.OMinimalStructure.definable_setOf_realize`: first-order formulas in definable sets and
  functions define definable sets.
* `TauCeti.OMinimalStructure.definable_of_setDefinable`: if the symbols of `L` are interpreted by
  definable sets and functions, every set definable in `L` with parameters is definable. The same
  holds for functions and maps (`TauCeti.OMinimalStructure.definableFunOn_univ_of_definableFun`,
  `TauCeti.OMinimalStructure.definableMapOn_univ_of_definableMap`).
* `TauCeti.exists_oMinimalStructure_definable_iff`: the sets definable with
  parameters in a suitable first-order structure are the definable sets of an o-minimal structure.
* `TauCeti.OMinimalStructure.definable_ofFirstOrder_iff`,
  `TauCeti.OMinimalStructure.definableFunOn_univ_ofFirstOrder_iff`,
  `TauCeti.OMinimalStructure.definableMapOn_univ_ofFirstOrder_iff`: the definable sets, functions
  and maps of `ofFirstOrder L` are those definable in `L` with parameters.
* `TauCeti.OMinimalStructure.definable_iff_setDefinable_language`: the definable sets of `S` are
  those definable in `S.language`, with or without parameters.
* `TauCeti.OMinimalStructure.ofFirstOrder_language`: every o-minimal structure arises from a
  first-order structure.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 1, §§2–3.
-/

public section

open FirstOrder FirstOrder.Language Set

namespace TauCeti

namespace OMinimalStructure

variable {R : Type*} [LinearOrder R] {L : Language} [L.Structure R]

/-! ### Formulas in definable sets and functions -/

section Realize

variable {S : OMinimalStructure R} {m : ℕ} {α : Type*}

/-- If the function symbols of `L` are interpreted by definable functions, then substituting
definable functions for the variables of a term gives a definable function. -/
theorem definableFunOn_term_realize
    (hfun : ∀ {k} (f : L.Functions k), S.DefinableFunOn (Structure.funMap f) univ) (t : L.Term α)
    {v : α → (Fin m → R) → R} (hv : ∀ i, S.DefinableFunOn (v i) univ) :
    S.DefinableFunOn (fun x => t.realize fun i => v i x) univ := by
  induction t with
  | var i => exact hv i
  | func f ts ih =>
    exact (hfun f).comp ((definableMapOn_iff_forall_definableFunOn (S.definable_univ m)).2 ih)
      (mapsTo_univ _ _)

variable (hfun : ∀ {k} (f : L.Functions k), S.DefinableFunOn (Structure.funMap f) univ)
  (hrel : ∀ {k} (r : L.Relations k), S.Definable k {x | Structure.RelMap r x})
include hfun hrel

/-- **First-order formulas define definable sets.** If the symbols of `L` are interpreted by
definable sets and functions, then substituting definable functions for the variables of a formula
gives a definable condition. -/
theorem definable_setOf_realize {k : ℕ} (φ : L.BoundedFormula α k) {v : α → (Fin m → R) → R}
    (hv : ∀ i, S.DefinableFunOn (v i) univ) {w : Fin k → (Fin m → R) → R}
    (hw : ∀ j, S.DefinableFunOn (w j) univ) :
    S.Definable m {x | φ.Realize (fun i => v i x) fun j => w j x} := by
  have hterm {k m : ℕ} {v : α → (Fin m → R) → R} (hv : ∀ i, S.DefinableFunOn (v i) univ)
      {w : Fin k → (Fin m → R) → R} (hw : ∀ j, S.DefinableFunOn (w j) univ)
      (t : L.Term (α ⊕ Fin k)) :
      S.DefinableFunOn (fun x => t.realize (Sum.elim (fun i => v i x) fun j => w j x)) univ := by
    convert definableFunOn_term_realize hfun t (v := Sum.elim v w) (Sum.forall.2 ⟨hv, hw⟩) using 3
    ext (i | j) <;> simp
  induction φ generalizing m with
  | falsum => simp [BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simpa [BoundedFormula.Realize] using
      (hterm hv hw t₁).definable_inter_setOf_eq (hterm hv hw t₂)
  | rel r ts =>
    simpa [BoundedFormula.Realize] using ((definableMapOn_iff_forall_definableFunOn
      (S.definable_univ m)).2 fun i => hterm hv hw (ts i)).definable_inter_preimage (hrel r)
  | imp φ ψ ihφ ihψ =>
    simpa only [BoundedFormula.realize_imp] using (ihφ hv hw).setOf_imp (ihψ hv hw)
  | @all k φ ih =>
    -- The quantified variable is placed in coordinate `0`.
    have hw' (j : Fin (k + 1)) : S.DefinableFunOn (fun z : Fin (m + 1) → R =>
        (Fin.snoc (fun j => w j (Fin.tail z)) (z 0) : Fin (k + 1) → R) j) univ := by
      induction j using Fin.lastCases with
      | last => simpa using definableFunOn_apply (S.definable_univ (m + 1)) 0
      | cast j => simpa using (hw j).comp_tail
    convert (ih (fun i => by simpa using (hv i).comp_tail) hw').forall_cons using 2
    ext x
    simp only [BoundedFormula.realize_all, Fin.tail_cons, Fin.cons_zero]

/-- If the symbols of `L` are interpreted by definable sets and functions of the o-minimal structure
`S`, then every subset of `Rⁿ` definable in `L` with parameters is definable in `S`. -/
theorem definable_of_setDefinable {A : Set R} {n : ℕ} {s : Set (Fin n → R)}
    (hs : A.Definable L s) : S.Definable n s := by
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 hs
  -- The parameters are constant functions and the free variables are the coordinates.
  have h := definable_setOf_realize hfun hrel φ (m := n)
    (v := Sum.elim (fun a _ => (a : R)) fun i x => x i) (w := finZeroElim)
    (Sum.forall.2 ⟨fun a => definableFunOn_const (S.definable_univ n) _,
      definableFunOn_apply (S.definable_univ n)⟩) finZeroElim
  convert h using 2
  ext x
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (funext ?_) (Subsingleton.elim _ _))
  rintro (a | i) <;> simp

/-- If the symbols of `L` are interpreted by definable sets and functions of the o-minimal structure
`S`, then every function `Rᵐ → R` definable in `L` with parameters is definable in `S`. -/
theorem definableFunOn_univ_of_definableFun {A : Set R} {f : (Fin m → R) → R}
    (hf : A.DefinableFun L f) : S.DefinableFunOn f univ := by
  simpa [definableFunOn_iff_tail] using
    definable_of_setDefinable hfun hrel (definableFun_iff_definable_setOf_eq_tail.1 hf)

/-- If the symbols of `L` are interpreted by definable sets and functions of the o-minimal structure
`S`, then every map `Rᵐ → Rᵏ` definable in `L` with parameters is definable in `S`. -/
theorem definableMapOn_univ_of_definableMap {A : Set R} {k : ℕ} {f : (Fin m → R) → Fin k → R}
    (hf : A.DefinableMap L f) : S.DefinableMapOn f univ :=
  (definableMapOn_iff_forall_definableFunOn (S.definable_univ m)).2 fun i =>
    definableFunOn_univ_of_definableFun hfun hrel (hf i)

end Realize

/-! ### The o-minimal structure of a first-order structure -/

section OfFirstOrder

variable (L)
  (hlt : (univ : Set R).Definable L {x : Fin 2 → R | x 0 < x 1})
  (hone : ∀ s : Set (Fin 1 → R), (univ : Set R).Definable L s →
    ∃ (F : Finset R) (J : Finset (WithBot R × WithTop R)),
      s = {x | x 0 ∈ F ∨ ∃ p ∈ J, p.1 < (x 0 : WithBot R) ∧ (x 0 : WithTop R) < p.2})

/-- **The o-minimal structure of a first-order structure.** If the strict order of `R` is definable
with parameters in the `L`-structure `R`, and every subset of `R¹` definable with parameters is a
finite union of points and open intervals, then the sets definable with parameters form an o-minimal
structure. -/
def ofFirstOrder : OMinimalStructure R where
  Definable' _ s := (univ : Set R).Definable L s
  isSetAlgebra' n := isSetAlgebra_setOf_definable L univ (Fin n)
  definable_setOf_tail_mem' hs := hs.preimage_comp Fin.succ
  definable_setOf_init_mem' hs := hs.preimage_comp Fin.castSucc
  definable_setOf_eq' _ _ _ := (DefinableFun.proj L).ofPred_eq (DefinableFun.proj L)
  definable_setOf_lt' := hlt
  definable_image_tail' hs := hs.image_comp Fin.succ
  definable_one_iff' {s} :=
    ⟨hone s, fun ⟨F, J, hs⟩ => hs ▸
      (DefinableFun.proj L (i := 0)).definable_setOf_mem_or_exists_lt_lt hlt F J⟩

variable {L} {hlt hone} {m n k : ℕ}

/-- The definable sets of `ofFirstOrder L` are the sets definable in `L` with parameters. -/
@[simp]
theorem definable_ofFirstOrder_iff {s : Set (Fin n → R)} :
    (ofFirstOrder L hlt hone).Definable n s ↔ (univ : Set R).Definable L s :=
  definable_def _

/-- The functions `Rᵐ → R` definable in `ofFirstOrder L` are those definable in `L` with
parameters. -/
@[simp]
theorem definableFunOn_univ_ofFirstOrder_iff {f : (Fin m → R) → R} :
    (ofFirstOrder L hlt hone).DefinableFunOn f univ ↔ (univ : Set R).DefinableFun L f := by
  simp [definableFunOn_iff_tail, definableFun_iff_definable_setOf_eq_tail]

/-- The maps `Rᵐ → Rᵏ` definable in `ofFirstOrder L` are those definable in `L` with parameters. -/
@[simp]
theorem definableMapOn_univ_ofFirstOrder_iff {f : (Fin m → R) → Fin k → R} :
    (ofFirstOrder L hlt hone).DefinableMapOn f univ ↔ (univ : Set R).DefinableMap L f := by
  simp [definableMapOn_iff_forall_definableFunOn, DefinableMap]

end OfFirstOrder

/-! ### The language of an o-minimal structure -/

section Language

variable (S : OMinimalStructure R)

/-- The relational language of an o-minimal structure `S`: its relation symbols of arity `n` are the
definable subsets of `Rⁿ`. The symbol of a definable set is `S.relationSymbol`. -/
def language : Language where
  Functions _ := Empty
  Relations n := {s : Set (Fin n → R) // S.Definable n s}

/-- The language of an o-minimal structure has no function symbols. -/
instance isRelational_language : S.language.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

/-- Each relation symbol of `S.language` is interpreted on `R` by the definable set it names. -/
@[no_expose]
noncomputable instance languageStructure : S.language.Structure R where
  funMap f := isEmptyElim f
  RelMap r x := x ∈ r.val

variable {S} {n : ℕ} {s : Set (Fin n → R)}

/-- The relation symbol of `S.language` that names the definable set `s`. -/
noncomputable def relationSymbol (hs : S.Definable n s) : S.language.Relations n :=
  ⟨s, hs⟩

/-- Every relation symbol of `S.language` names a definable set. -/
theorem exists_relationSymbol_eq (r : S.language.Relations n) :
    ∃ (s : Set (Fin n → R)) (hs : S.Definable n s), relationSymbol hs = r :=
  ⟨r.val, r.property, (rfl)⟩

/-- The relation symbol of a definable set `s` holds at `x` exactly when `x ∈ s`. -/
@[simp]
theorem relMap_relationSymbol (hs : S.Definable n s) (x : Fin n → R) :
    Structure.RelMap (relationSymbol hs) x ↔ x ∈ s :=
  Iff.rfl

/-- **Sets defined by first-order formulas in definable sets are definable.** The definable sets of
an o-minimal structure `S` are the sets definable in the language of the definable sets of `S`, with
parameters from any `A ⊆ R`. -/
theorem definable_iff_setDefinable_language (A : Set R) :
    S.Definable n s ↔ A.Definable S.language s := by
  refine ⟨fun hs => ?_, definable_of_setDefinable (fun f => isEmptyElim f) fun r => ?_⟩
  · refine (empty_definable_iff.2 ⟨(relationSymbol hs).formula Term.var, ?_⟩).mono (empty_subset A)
    simp [Set.ext_iff]
  · obtain ⟨s, hs, rfl⟩ := exists_relationSymbol_eq r
    simpa using hs

/-- The functions `Rᵐ → R` definable in `S` are those definable in the language of the definable
sets of `S`, with parameters from any `A ⊆ R`. -/
theorem definableFunOn_univ_iff_definableFun_language (A : Set R) {f : (Fin n → R) → R} :
    S.DefinableFunOn f univ ↔ A.DefinableFun S.language f := by
  simp [definableFunOn_iff_tail, definableFun_iff_definable_setOf_eq_tail,
    definable_iff_setDefinable_language A]

/-- The maps `Rᵐ → Rᵏ` definable in `S` are those definable in the language of the definable sets of
`S`, with parameters from any `A ⊆ R`. -/
theorem definableMapOn_univ_iff_definableMap_language (A : Set R) {k : ℕ}
    {f : (Fin n → R) → Fin k → R} :
    S.DefinableMapOn f univ ↔ A.DefinableMap S.language f := by
  simp [definableMapOn_iff_forall_definableFunOn, DefinableMap,
    definableFunOn_univ_iff_definableFun_language A]

/-- Every o-minimal structure arises from a first-order structure, namely from the language of its
definable sets. -/
@[simp]
theorem ofFirstOrder_language :
    ofFirstOrder S.language
      ((definable_iff_setDefinable_language univ).1 (S.definable_setOf_lt 0 1))
      (fun _ hs => S.definable_one_iff.1 ((definable_iff_setDefinable_language univ).2 hs)) =
      S := by
  ext n s
  rw [definable_ofFirstOrder_iff, ← definable_iff_setDefinable_language]

end Language

end OMinimalStructure

/-- If the strict order of `R` is definable with parameters in the `L`-structure `R`, and every
subset of `R¹` definable with parameters is a finite union of points and open intervals, then there
is an o-minimal structure on `R` whose definable sets are those definable with parameters. -/
theorem exists_oMinimalStructure_definable_iff {R : Type*} [LinearOrder R] (L : Language)
    [L.Structure R] (hlt : (univ : Set R).Definable L {x : Fin 2 → R | x 0 < x 1})
    (hone : ∀ s : Set (Fin 1 → R), (univ : Set R).Definable L s →
      ∃ (F : Finset R) (J : Finset (WithBot R × WithTop R)),
        s = {x | x 0 ∈ F ∨ ∃ p ∈ J, p.1 < (x 0 : WithBot R) ∧ (x 0 : WithTop R) < p.2}) :
    ∃ S : OMinimalStructure R, ∀ (n : ℕ) (s : Set (Fin n → R)),
      S.Definable n s ↔ (univ : Set R).Definable L s :=
  ⟨.ofFirstOrder L hlt hone, fun _ _ => OMinimalStructure.definable_ofFirstOrder_iff⟩

end TauCeti
