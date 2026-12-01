/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.NormalForm.Basic
import TauCeti.Data.PFun.Basic

/-!
# Effective substitution into arithmetical normal-form codes

This file implements substitution for the free variables of a displayed normal-form code
(`NormalFormCode`) as a primitive recursive map on codes, uniform in the oracle:
`nf.preimage k g` has `k` free variables and holds of `xs` exactly when `nf` holds of the list
computed from `xs` by the single-oracle program `g`. Its quantifier prefix is that of `nf`, and its
matrix runs `g` on the free variables and then `nf.matrix` on the bound variables followed by the
output of `g`, so the bound variables are untouched.

This is the effective form of the closure of every arithmetical pointclass under preimages by
`Z`-computable maps (`QuantifierPrefix.IsClass.preimage`): adding dummy variables, permuting,
duplicating or identifying variables, and substituting `Z`-computable terms are all instances. The
program `g` is arbitrary code; its totality on lists of length `k`, with outputs of length
`nf.arity`, is a semantic hypothesis of the validity statement, as validity itself is.

## Main results

* `NormalFormCode.primrec_preimage`: substitution is primitive recursive in the code, the new
  arity and the substituted program.
* `NormalFormCode.evalList_preimage`, `NormalFormCode.holds_preimage`: the semantic equations,
  which need no validity hypothesis.
* `NormalFormCode.IsValid.preimage`: validity is preserved when `g` sends every list of length `k`
  to a list of length `nf.arity`.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter IV.1.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single

namespace TauCeti.ArithmeticalHierarchy

namespace NormalFormCode

/-! ### The substitution program -/

private theorem exists_dropBase :
    ∃ c : Code, ∀ (O : ℕ →. ℕ) (d : ℕ) (l : List ℕ),
      Code.eval O c (Nat.pair d (encode l)) = Part.some (encode (l.drop d)) := by
  have hprim : Primrec fun n : ℕ => encode ((ofNat (List ℕ) n.unpair.2).drop n.unpair.1) :=
    Primrec.encode.comp (Primrec.list_drop.comp (Primrec.fst.comp Primrec.unpair)
      ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)))
  obtain ⟨c, hc⟩ := Code.exists_code_of_computable hprim.to_comp
  exact ⟨c, fun O d l => by simpa using hc O (Nat.pair d (encode l))⟩

private theorem exists_spliceBase :
    ∃ c : Code, ∀ (O : ℕ →. ℕ) (d : ℕ) (l ys : List ℕ),
      Code.eval O c (Nat.pair d (Nat.pair (encode l) (encode ys))) =
        Part.some (encode (l.take d ++ ys)) := by
  have hprim : Primrec fun n : ℕ => encode
      ((ofNat (List ℕ) n.unpair.2.unpair.1).take n.unpair.1 ++
        ofNat (List ℕ) n.unpair.2.unpair.2) :=
    Primrec.encode.comp (Primrec.list_append.comp
      (Primrec.list_take.comp (Primrec.fst.comp Primrec.unpair)
        ((Primrec.ofNat (List ℕ)).comp
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))))
      ((Primrec.ofNat (List ℕ)).comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))))
  obtain ⟨c, hc⟩ := Code.exists_code_of_computable hprim.to_comp
  exact ⟨c, fun O d l ys => by
    simpa using hc O (Nat.pair d (Nat.pair (encode l) (encode ys)))⟩

-- `Nat.pair d (encode l) ↦ encode (l.drop d)`.
private noncomputable def dropBase : Code :=
  exists_dropBase.choose

-- `Nat.pair d (Nat.pair (encode l) (encode ys)) ↦ encode (l.take d ++ ys)`.
private noncomputable def spliceBase : Code :=
  exists_spliceBase.choose

private theorem eval_dropBase (O : ℕ →. ℕ) (d : ℕ) (l : List ℕ) :
    Code.eval O dropBase (Nat.pair d (encode l)) = Part.some (encode (l.drop d)) :=
  exists_dropBase.choose_spec O d l

private theorem eval_spliceBase (O : ℕ →. ℕ) (d : ℕ) (l ys : List ℕ) :
    Code.eval O spliceBase (Nat.pair d (Nat.pair (encode l) (encode ys))) =
      Part.some (encode (l.take d ++ ys)) :=
  exists_spliceBase.choose_spec O d l ys

-- The program running `g` on the free variables `l.drop d` and splicing its output back after the
-- `d` bound variables `l.take d`.
private noncomputable def substCode (d : ℕ) (g : Code) : Code :=
  Code.comp (Code.curry spliceBase d)
    (Code.pair (Code.pair .left .right) (Code.comp g (Code.curry dropBase d)))

private theorem primrec₂_substCode : Primrec₂ substCode :=
  (Code.primrec₂_comp.comp (Code.primrec₂_curry.comp (Primrec.const spliceBase) Primrec.fst)
    (Code.primrec₂_pair.comp (Primrec.const (Code.pair .left .right))
      (Code.primrec₂_comp.comp Primrec.snd
        (Code.primrec₂_curry.comp (Primrec.const dropBase) Primrec.fst)))).to₂

private theorem eval_substCode (O : ℕ →. ℕ) (d : ℕ) (g : Code) (l : List ℕ) {ys : List ℕ}
    (hg : encode ys ∈ Code.eval O g (encode (l.drop d))) :
    Code.eval O (substCode d g) (encode l) = Part.some (encode (l.take d ++ ys)) := by
  have hgd : Code.eval O (Code.comp g (Code.curry dropBase d)) (encode l) =
      Part.some (encode ys) := by
    rw [Code.eval_comp, Code.eval_curry, eval_dropBase, PFun.some_bind]
    exact Part.eq_some_iff.2 hg
  rw [substCode, Code.eval_comp, Code.eval_pair_of_left_eq_some (Code.eval_pair_left_right _),
    hgd, Part.map_some, PFun.some_bind, Code.eval_curry, eval_spliceBase]

/-! ### Substitution -/

/-- Effective substitution into a normal-form code: `nf.preimage k g` has `k` free variables, and
its matrix runs the single-oracle program `g` on the free variables and then `nf.matrix` on the
bound variables followed by the output of `g`. The quantifier prefix is unchanged. -/
noncomputable def preimage (nf : NormalFormCode) (k : ℕ) (g : Code) : NormalFormCode :=
  ⟨nf.quantifiers, k, Code.comp nf.matrix (substCode nf.quantifiers.depth g)⟩

/-- Substitution keeps the quantifier prefix. -/
@[simp]
theorem quantifiers_preimage (nf : NormalFormCode) (k : ℕ) (g : Code) :
    (nf.preimage k g).quantifiers = nf.quantifiers := (rfl)

/-- Substitution sets the number of free variables to `k`. -/
@[simp]
theorem arity_preimage (nf : NormalFormCode) (k : ℕ) (g : Code) :
    (nf.preimage k g).arity = k := (rfl)

private theorem matrix_preimage (nf : NormalFormCode) (k : ℕ) (g : Code) :
    (nf.preimage k g).matrix = Code.comp nf.matrix (substCode nf.quantifiers.depth g) := (rfl)

/-- Substitution builds its matrix program from `nf.matrix` precomposed with an oracle-independent
compiler output, which runs `g` on the free variables and splices its output after the bound
variables. -/
theorem exists_matrix_preimage (nf : NormalFormCode) (k : ℕ) (g : Code) :
    ∃ c : Code, (nf.preimage k g).matrix = Code.comp nf.matrix c ∧
      ∀ (O : ℕ →. ℕ) (l ys : List ℕ),
        encode ys ∈ Code.eval O g (encode (l.drop nf.quantifiers.depth)) →
          Code.eval O c (encode l) =
            Part.some (encode (l.take nf.quantifiers.depth ++ ys)) :=
  ⟨substCode nf.quantifiers.depth g, matrix_preimage nf k g,
    fun O l _ hg => eval_substCode O _ g l hg⟩

/-- Substitution is primitive recursive in the code, the new arity and the substituted
program. -/
theorem primrec_preimage :
    Primrec fun p : NormalFormCode × ℕ × Code => p.1.preimage p.2.1 p.2.2 :=
  primrec_mk.comp
    ((primrec_quantifiers.comp Primrec.fst).pair
      ((Primrec.fst.comp Primrec.snd).pair
        (Code.primrec₂_comp.comp (primrec_matrix.comp Primrec.fst)
          (primrec₂_substCode.comp
            (QuantifierPrefix.primrec_depth.comp (primrec_quantifiers.comp Primrec.fst))
            (Primrec.snd.comp Primrec.snd)))))

-- The matrix program of `nf.preimage k g` on a list whose free part `g` maps to `ys`.
private theorem eval_matrix_preimage {O : ℕ →. ℕ} {nf : NormalFormCode} {k : ℕ} {g : Code}
    {l ys : List ℕ} (hg : encode ys ∈ Code.eval O g (encode (l.drop nf.quantifiers.depth))) :
    Code.eval O (nf.preimage k g).matrix (encode l) =
      Code.eval O nf.matrix (encode (l.take nf.quantifiers.depth ++ ys)) := by
  rw [matrix_preimage, Code.eval_comp, eval_substCode O _ g l hg, PFun.some_bind]

/-- The matrix of `nf.preimage k g` on a list whose free variables `g` maps to `ys` is the matrix
of `nf` on the bound variables followed by `ys`. -/
theorem matrixHolds_preimage {Z : Set ℕ} {nf : NormalFormCode} {k : ℕ} {g : Code}
    {l ys : List ℕ}
    (hg : encode ys ∈ Code.eval Z.oracle g (encode (l.drop nf.quantifiers.depth))) :
    (nf.preimage k g).MatrixHolds Z l ↔
      nf.MatrixHolds Z (l.take nf.quantifiers.depth ++ ys) := by
  rw [matrixHolds_iff, matrixHolds_iff, eval_matrix_preimage hg]

/-- Semantic equation for substitution: if `g` maps the free variables `xs` to `ys`, then
`nf.preimage k g` holds of `xs` exactly when `nf` holds of `ys`. This holds for every code and
every oracle. -/
theorem evalList_preimage {Z : Set ℕ} {nf : NormalFormCode} {k : ℕ} {g : Code}
    {xs ys : List ℕ} (hg : encode ys ∈ Code.eval Z.oracle g (encode xs)) :
    (nf.preimage k g).EvalList Z xs ↔ nf.EvalList Z ys := by
  rw [evalList_iff, evalList_iff, quantifiers_preimage]
  refine QuantifierPrefix.eval_congr_append fun bs hbs => ?_
  rw [matrixHolds_preimage (by rwa [List.drop_left' hbs]), List.take_left' hbs]

/-- Substitution preserves validity when `g` sends every list of `k` free variables to a list of
`nf.arity` free variables. -/
theorem IsValid.preimage {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z) {k : ℕ}
    {g : Code}
    (hg : ∀ xs : List ℕ, xs.length = k →
      ∃ ys : List ℕ, ys.length = nf.arity ∧ encode ys ∈ Code.eval Z.oracle g (encode xs)) :
    (nf.preimage k g).IsValid Z := by
  refine isValid_iff.2 fun l hl => ?_
  rw [quantifiers_preimage, arity_preimage] at hl
  obtain ⟨ys, hys, hgys⟩ := hg (l.drop nf.quantifiers.depth) (by simp [hl])
  obtain ⟨b, hb⟩ := isValid_iff.1 h (l.take nf.quantifiers.depth ++ ys) (by simp [hl, hys])
  exact ⟨b, by rwa [eval_matrix_preimage hgys]⟩

/-- Semantic equation for substitution on tuples: if `g` computes `f` on tuples, encoded as lists,
then `nf.preimage k g` holds of `x` exactly when `nf` holds of `f x`. -/
theorem holds_preimage {Z : Set ℕ} {nf : NormalFormCode} {k : ℕ} {g : Code}
    {f : (Fin k → ℕ) → Fin nf.arity → ℕ}
    (hg : ∀ x, encode (List.ofFn (f x)) ∈ Code.eval Z.oracle g (encode (List.ofFn x)))
    (x : Fin (nf.preimage k g).arity → ℕ) :
    (nf.preimage k g).Holds Z x ↔ nf.Holds Z (f (x ∘ Fin.cast (arity_preimage nf k g).symm)) := by
  rw [holds_iff, holds_iff, ← evalList_preimage (k := k) (hg _), Function.comp_def,
    ← List.ofFn_congr (arity_preimage nf k g)]

end NormalFormCode

end TauCeti.ArithmeticalHierarchy
