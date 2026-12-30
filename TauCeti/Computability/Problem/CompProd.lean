/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Reducibility
import Mathlib.Data.List.GetD
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.Staged.Search
import TauCeti.Computability.SingleOracle.Universal
import TauCeti.Data.List.Range

/-!
# The compositional product of instance–solution problems

The **compositional product** `Q * P` (`Problem.compProd Q P`) captures solving an instance of
`P` and then using both the original input and the `P`-solution to compute an instance of `Q`
whose solution is returned alongside the `P`-solution.

An instance of `Q * P` is encoded via `encodeCompProdInst Z U e = (Z ⊕ U) ⊕ {e.encodeCode}`,
where `Z` is an auxiliary oracle retaining any extra input data, `U` is a `P`-instance, and `e`
is a single-oracle program that, for every `P`-solution `Y` to `U`, computes from `(Z ⊕ U) ⊕ Y`
a `Q`-instance `W`. A solution to `encodeCompProdInst Z U e` is a parity join `Y ⊕ V`, where `Y`
solves `U` in `P` and `V` solves the `Q`-instance computed by `e` from `(Z ⊕ U) ⊕ Y`. Carrying
`Z` and returning both answers follows Brattka–Pauly and fixes the omission of the original input
in Dzhafarov–Mummert Definition 4.5.11, giving an exact characterization of `P ≤_W Q * R` as
two-call adaptive Weihrauch reducibility (`weihrauchReducible_compProd_iff`).

## Main definitions

* `TauCeti.ReverseMathematics.encodeCompProdInst`: encoding of a compositional-product instance
  `(Z, U, e)` as `(Z ⊕ U) ⊕ {e.encodeCode}`.
* `TauCeti.ReverseMathematics.compProdInstInnerPrefix`: extracts the indicator prefix of `U` from
  an indicator prefix of `encodeCompProdInst Z U e`.
* `TauCeti.ReverseMathematics.findCompProdInstCode`: searches an indicator prefix of
  `encodeCompProdInst Z U e` for the encoded second-stage program `e.encodeCode`.
* `TauCeti.ReverseMathematics.Problem.compProd`: the compositional product `Q * P` of two
  problems, with `Mul Problem` instance.

## Main results

* `TauCeti.ReverseMathematics.encodeCompProdInst_inj`: injectivity of `encodeCompProdInst`.
* `TauCeti.ReverseMathematics.exists_code_computesCharFun_encodeCompProdInst`: uniform
  characteristic-oracle program computing `encodeCompProdInst Z U e` from programs for `Z` and
  `U` and a fixed second-stage program `e`.
* `TauCeti.ReverseMathematics.exists_code_eval_compProd`: uniform characteristic-oracle program
  evaluating the encoded second-stage program `e` on `(Z ⊕ U) ⊕ Y` from
  `encodeCompProdInst Z U e ⊕ Y`.
* `TauCeti.ReverseMathematics.mem_encodeCompProdInst`,
  `TauCeti.ReverseMathematics.two_mul_mem_encodeCompProdInst`,
  `TauCeti.ReverseMathematics.two_mul_add_one_mem_encodeCompProdInst`: membership characterization
  for `encodeCompProdInst`.
* `TauCeti.ReverseMathematics.compProdInstInnerPrefix_def`,
  `TauCeti.ReverseMathematics.primrec_compProdInstInnerPrefix`,
  `TauCeti.ReverseMathematics.compProdInstInnerPrefix_range_map_indicator`,
  `TauCeti.ReverseMathematics.findCompProdInstCode_def`,
  `TauCeti.ReverseMathematics.primrec_findCompProdInstCode`,
  `TauCeti.ReverseMathematics.findCompProdInstCode_range_map_indicator_eq_some_iff`:
  unfolding lemmas, primitive-recursiveness, and correctness of finite-prefix decoders for
  `encodeCompProdInst`.
* `TauCeti.ReverseMathematics.Problem.compProd_isTotal`: the compositional product of total
  problems is total.
* `TauCeti.ReverseMathematics.modelsProblem_compProd`: every Turing ideal satisfying `Q` and `P`
  satisfies `Q * P`.
* `TauCeti.ReverseMathematics.weihrauchReducible_compProd_iff`: characterization of `P ≤_W Q * R`
  as two-call adaptive Weihrauch reducibility.
* `TauCeti.ReverseMathematics.WeihrauchReducible.compProd`,
  `TauCeti.ReverseMathematics.WeihrauchEquivalent.compProd`: monotonicity of `compProd` under
  `≤_W` and `≡_W`.
* `TauCeti.ReverseMathematics.strongWeihrauchReducible_compProd_left`,
  `TauCeti.ReverseMathematics.strongWeihrauchReducible_compProd_right`: strong Weihrauch
  embeddings of the left and right factors into `Q * P` when the other factor lies above
  `Problem.id` under `≤_W`.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Section 4.5 (Definitions 4.5.7,
  4.5.11).
* V. Brattka and A. Pauly, *On the algebraic structure of Weihrauch degrees*, Log. Methods
  Comput. Sci. 14 (2018), no. 4, 4:1–4:36.
-/

public section

open TauCeti.Oracle.Single TauCeti.SecondOrderArithmetic

namespace TauCeti.ReverseMathematics

/-! ### Encoding and definition of `Problem.compProd` -/

/-- Encode a compositional-product instance `(Z, U, e)` as `(Z ⊕ U) ⊕ {e.encodeCode}`. -/
def encodeCompProdInst (Z U : Set ℕ) (e : Code) : Set ℕ :=
  (Z.join U).join {e.encodeCode}

/-- Unfolding lemma for `encodeCompProdInst`. -/
theorem encodeCompProdInst_def (Z U : Set ℕ) (e : Code) :
    encodeCompProdInst Z U e = (Z.join U).join {e.encodeCode} :=
  (rfl)

/-- Membership characterization for `encodeCompProdInst`: even addresses carry `Z ⊕ U` and odd
addresses carry the singleton `{e.encodeCode}`. -/
theorem mem_encodeCompProdInst {Z U : Set ℕ} {e : Code} {n : ℕ} :
    n ∈ encodeCompProdInst Z U e ↔
      n % 2 = 0 ∧ n / 2 ∈ Z.join U ∨ n % 2 = 1 ∧ n / 2 = e.encodeCode := by
  simp only [encodeCompProdInst_def, Set.mem_join, Set.mem_singleton_iff]

/-- Even addresses in `encodeCompProdInst Z U e` carry `Z ⊕ U`. -/
@[simp]
theorem two_mul_mem_encodeCompProdInst {Z U : Set ℕ} {e : Code} {x : ℕ} :
    2 * x ∈ encodeCompProdInst Z U e ↔ x ∈ Z.join U := by
  rw [encodeCompProdInst_def, Set.two_mul_mem_join]

/-- Odd addresses in `encodeCompProdInst Z U e` carry the singleton `{e.encodeCode}`. -/
@[simp]
theorem two_mul_add_one_mem_encodeCompProdInst {Z U : Set ℕ} {e : Code} {x : ℕ} :
    2 * x + 1 ∈ encodeCompProdInst Z U e ↔ x = e.encodeCode := by
  rw [encodeCompProdInst_def, Set.two_mul_add_one_mem_join, Set.mem_singleton_iff]

/-- `encodeCompProdInst` is injective in all three arguments. -/
@[simp]
theorem encodeCompProdInst_inj {Z₁ U₁ Z₂ U₂ : Set ℕ} {e₁ e₂ : Code} :
    encodeCompProdInst Z₁ U₁ e₁ = encodeCompProdInst Z₂ U₂ e₂ ↔
      Z₁ = Z₂ ∧ U₁ = U₂ ∧ e₁ = e₂ := by
  simp only [encodeCompProdInst_def, Set.join_inj, Set.singleton_eq_singleton_iff,
    ← Code.encodeCode_eq, Encodable.encode_inj, and_assoc]

/-- Given programs `cZ` and `cU` computing `Z` and `U` relative to an oracle `O`, and a fixed
second-stage program `e`, there is a single program uniformly computing
`encodeCompProdInst Z U e` relative to `O`. -/
theorem exists_code_computesCharFun_encodeCompProdInst (cZ cU e : Code) :
    ∃ c : Code, ∀ {O : ℕ →. ℕ} {Z U : Set ℕ},
      ComputesCharFun O cZ Z → ComputesCharFun O cU U →
        ComputesCharFun O c (encodeCompProdInst Z U e) := by
  obtain ⟨j, hj⟩ := exists_code_computesCharFun_join
  obtain ⟨cs, hcs⟩ := exists_code_computesCharFun_const (A := {e.encodeCode})
    (Primrec.eq.comp Primrec.id (Primrec.const e.encodeCode)).computablePred
  exact ⟨j (j cZ cU) cs, fun hZ hU => by
    rw [encodeCompProdInst_def]
    exact hj _ _ _ _ _ (hj _ _ _ _ _ hZ hU) (hcs _)⟩

/-- Extract the inner indicator prefix `(List.range (l.length / 4)).map (U.indicator 1)` from a
finite indicator prefix `l` of `encodeCompProdInst Z U e`. -/
def compProdInstInnerPrefix (l : List ℕ) : List ℕ :=
  (List.range (l.length / 4)).map fun z => l.getD (4 * z + 2) 0

/-- Unfolding lemma for `compProdInstInnerPrefix`. -/
theorem compProdInstInnerPrefix_def (l : List ℕ) :
    compProdInstInnerPrefix l = (List.range (l.length / 4)).map fun z => l.getD (4 * z + 2) 0 :=
  (rfl)

/-- `compProdInstInnerPrefix` is primitive recursive. -/
theorem primrec_compProdInstInnerPrefix : Primrec compProdInstInnerPrefix :=
  Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 4)))
    ((Primrec.list_getD 0).comp Primrec.fst
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd)
        (Primrec.const 2))).to₂

/-- On a length-`k` indicator prefix of `encodeCompProdInst Z U e`, `compProdInstInnerPrefix`
recovers the length-`k / 4` indicator prefix of `U`. -/
@[simp]
theorem compProdInstInnerPrefix_range_map_indicator {Z U : Set ℕ} {e : Code} {k : ℕ} :
    compProdInstInnerPrefix ((List.range k).map ((encodeCompProdInst Z U e).indicator 1)) =
      (List.range (k / 4)).map (U.indicator 1) := by
  simp only [compProdInstInnerPrefix, List.length_map, List.length_range]
  refine List.map_congr_left fun z hz => ?_
  have hz' : 4 * z + 2 < k := by rw [List.mem_range] at hz; omega
  rw [List.getD_eq_getElem _ _ (by simpa using hz'), List.getElem_map, List.getElem_range]
  have hmem : 4 * z + 2 ∈ encodeCompProdInst Z U e ↔ z ∈ U := by
    rw [show 4 * z + 2 = 2 * (2 * z + 1) by omega, two_mul_mem_encodeCompProdInst,
      Set.two_mul_add_one_mem_join]
  exact Set.indicator_eq_indicator hmem rfl

/-- Search a finite indicator prefix `l` of `encodeCompProdInst Z U e` for the unique encoded
second-stage program `e.encodeCode`. -/
def findCompProdInstCode (l : List ℕ) : Option ℕ :=
  (List.range (l.length / 2)).find? fun c => decide (l[2 * c + 1]? = some 1)

/-- Unfolding lemma for `findCompProdInstCode`. -/
theorem findCompProdInstCode_def (l : List ℕ) :
    findCompProdInstCode l =
      (List.range (l.length / 2)).find? fun c => decide (l[2 * c + 1]? = some 1) :=
  (rfl)

/-- `findCompProdInstCode` is primitive recursive. -/
theorem primrec_findCompProdInstCode : Primrec findCompProdInstCode :=
  Primrec.list_find?
    (Primrec.list_range.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)))
    ((Primrec.eq.comp
      (Primrec.list_getElem?.comp Primrec.fst
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)))
      (Primrec.const (some 1))).decide).to₂

/-- Searching a length-`k` indicator prefix of `encodeCompProdInst Z U e` returns `some c`
exactly when `c = e.encodeCode` and `2 * e.encodeCode + 1 < k`. -/
@[simp]
theorem findCompProdInstCode_range_map_indicator_eq_some_iff {Z U : Set ℕ} {e : Code} {k c : ℕ} :
    findCompProdInstCode ((List.range k).map ((encodeCompProdInst Z U e).indicator 1)) = some c ↔
      c = e.encodeCode ∧ 2 * e.encodeCode + 1 < k := by
  simp only [findCompProdInstCode, List.length_map, List.length_range]
  exact (List.find?_range_map_indicator_eq_some_iff
    (a := fun j => 2 * j + 1) (t := e.encodeCode) (m := k / 2) (k := k)
    fun _ => two_mul_add_one_mem_encodeCompProdInst).trans
    (and_congr_right fun _ => ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩)

/-- A single uniform program evaluates the encoded second-stage code `e` on `(Z ⊕ U) ⊕ Y` when
given `((Z ⊕ U) ⊕ {e.encodeCode}) ⊕ Y`. -/
theorem exists_code_eval_compProd :
    ∃ c : Code, ∀ (Z U Y W : Set ℕ) (e : Code),
      ComputesCharFun ((Z.join U).join Y).oracle e W →
      ComputesCharFun ((encodeCompProdInst Z U e).join Y).oracle c W := by
  classical
  obtain ⟨cL, hcL⟩ := exists_code_computesCharFun_join_left
  obtain ⟨m, hm⟩ := exists_code_computesCharFun_join_map
  obtain ⟨cs, hcs⟩ := Code.exists_code_rfindOpt_answers
    (g := fun q : ℕ × ℕ × List ℕ => findCompProdInstCode q.2.2)
    (primrec_findCompProdInstCode.comp (Primrec.snd.comp Primrec.snd)).to_comp
  let cSim : Code := m cL .oracle
  let cCode : Code := cs.subst cL
  refine ⟨.comp (Code.universal.subst cSim) (.pair cCode (.pair .left .right)),
    fun Z U Y W e he => computesCharFun_iff.2 (funext fun n => ?_)⟩
  have hcode : e.encodeCode ∈ Code.eval ((encodeCompProdInst Z U e).join Y).oracle cCode n := by
    rw [Code.eval_subst, computesCharFun_iff.1 (hcL (encodeCompProdInst Z U e) Y),
      Set.oracle_eq_indicator, hcs]
    refine (Nat.rfindOpt_mono fun {a m k} hmk hm => ?_).2
      ⟨2 * e.encodeCode + 2, findCompProdInstCode_range_map_indicator_eq_some_iff.2 ⟨rfl, by omega⟩⟩
    obtain ⟨rfl, hlt⟩ := findCompProdInstCode_range_map_indicator_eq_some_iff.1 hm
    exact findCompProdInstCode_range_map_indicator_eq_some_iff.2 ⟨rfl, by omega⟩
  have hsim : Code.eval ((encodeCompProdInst Z U e).join Y).oracle cSim =
      (((Z.join U).join Y).indicator 1 : ℕ → ℕ) := by
    rw [← Set.oracle_eq_indicator]
    exact computesCharFun_iff.1
      (hm _ _ _ _ _ _ (by rw [encodeCompProdInst_def]; exact hcL (Z.join U) {e.encodeCode})
        (computesCharFun_oracle Y))
  rw [Code.eval_comp_pair hcode (Code.eval_pair_left_right n ▸ Part.mem_some n),
    Code.eval_subst, hsim, Code.eval_universal, Code.ofNatCode_eq,
    Code.ofNatCode_encodeCode, ← Set.oracle_eq_indicator, computesCharFun_iff.1 he]

namespace Problem

/-- The **compositional product** `Q * P` of two instance–solution problems: an instance encodes
`(Z, U, e)` with `U ∈ P.instances` and `e` uniformly mapping `(Z ⊕ U) ⊕ Y` to a `Q`-instance for
every `P`-solution `Y` to `U`; solutions are joins `Y ⊕ V` where `Y` solves `U` and `V` solves the
computed `Q`-instance. -/
def compProd (Q P : Problem) : Problem :=
  of
    {X | ∃ (Z U : Set ℕ) (e : Code), encodeCompProdInst Z U e = X ∧ U ∈ P.instances ∧
      ∀ Y ∈ P.solutions U, ∃ W ∈ Q.instances, ComputesCharFun ((Z.join U).join Y).oracle e W}
    fun X =>
      {S | ∃ (Z U : Set ℕ) (e : Code), encodeCompProdInst Z U e = X ∧
        ∃ Y ∈ P.solutions U, ∃ W ∈ Q.instances,
          ComputesCharFun ((Z.join U).join Y).oracle e W ∧
          ∃ V ∈ Q.solutions W, Y.join V = S}

/-- Multiplicative notation `Q * P` for `Problem.compProd Q P`. -/
instance : Mul Problem := ⟨compProd⟩

/-- Multiplication on `Problem` is `Problem.compProd`. -/
theorem mul_def (Q P : Problem) : Q * P = Q.compProd P := (rfl)

/-- Membership characterization for instances of `Q * P`. -/
theorem mem_instances_compProd {Q P : Problem} {X : Set ℕ} :
    X ∈ (Q * P).instances ↔
      ∃ (Z U : Set ℕ) (e : Code), encodeCompProdInst Z U e = X ∧ U ∈ P.instances ∧
        ∀ Y ∈ P.solutions U, ∃ W ∈ Q.instances, ComputesCharFun ((Z.join U).join Y).oracle e W := by
  simp [mul_def, compProd]

/-- An encoded triple `(Z, U, e)` is a `(Q * P)`-instance exactly when `U` is a `P`-instance and
`e` maps `(Z ⊕ U) ⊕ Y` to a `Q`-instance for every `P`-solution `Y` to `U`. -/
@[simp]
theorem encodeCompProdInst_mem_instances_compProd {Q P : Problem} {Z U : Set ℕ} {e : Code} :
    encodeCompProdInst Z U e ∈ (Q * P).instances ↔
      U ∈ P.instances ∧
        ∀ Y ∈ P.solutions U, ∃ W ∈ Q.instances, ComputesCharFun ((Z.join U).join Y).oracle e W := by
  simp [mem_instances_compProd]

/-- Membership characterization for solutions of `Q * P`. -/
theorem mem_solutions_compProd {Q P : Problem} {X S : Set ℕ} :
    S ∈ (Q * P).solutions X ↔
      ∃ (Z U : Set ℕ) (e : Code), encodeCompProdInst Z U e = X ∧
        (∀ Y' ∈ P.solutions U, ∃ W' ∈ Q.instances,
          ComputesCharFun ((Z.join U).join Y').oracle e W') ∧
        ∃ Y ∈ P.solutions U, ∃ W ∈ Q.instances,
          ComputesCharFun ((Z.join U).join Y).oracle e W ∧
          ∃ V ∈ Q.solutions W, Y.join V = S := by
  simp only [mul_def, compProd, mem_solutions_of, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨Z, U, e, rfl, -, hall⟩, Z', U', e', heq, hrest⟩
    obtain ⟨rfl, rfl, rfl⟩ := encodeCompProdInst_inj.1 heq
    exact ⟨Z', U', e', rfl, hall, hrest⟩
  · rintro ⟨Z, U, e, rfl, hall, Y, hY, hrest⟩
    exact ⟨⟨Z, U, e, rfl, mem_instances_of_mem_solutions hY, hall⟩, Z, U, e, rfl, Y, hY, hrest⟩

/-- A join `Y ⊕ V` solves `encodeCompProdInst Z U e` in `Q * P` exactly when `e` maps every
`P`-solution to a `Q`-instance, `Y` solves `U`, and `V` solves the `Q`-instance computed by `e`
from `(Z ⊕ U) ⊕ Y`. -/
@[simp]
theorem join_mem_solutions_compProd {Q P : Problem} {Z U Y V : Set ℕ} {e : Code} :
    Y.join V ∈ (Q * P).solutions (encodeCompProdInst Z U e) ↔
      (∀ Y' ∈ P.solutions U, ∃ W' ∈ Q.instances,
        ComputesCharFun ((Z.join U).join Y').oracle e W') ∧
      Y ∈ P.solutions U ∧ ∃ W ∈ Q.instances,
        ComputesCharFun ((Z.join U).join Y).oracle e W ∧ V ∈ Q.solutions W := by
  simp [mem_solutions_compProd]

end Problem

/-- Every Turing ideal satisfying both `Q` and `P` also satisfies `Q * P`. -/
theorem modelsProblem_compProd {S : Set (Set ℕ)} {Q P : Problem} (hS : IsTuringIdeal S)
    (hQ : ModelsProblem S Q) (hP : ModelsProblem S P) : ModelsProblem S (Q * P) := by
  rw [modelsProblem_iff] at hQ hP ⊢
  intro X hX hXS
  obtain ⟨Z, U, e, rfl, hU, hall⟩ := Problem.mem_instances_compProd.1 hX
  rw [encodeCompProdInst_def] at hXS
  have hZU : Z.join U ∈ S := (hS.join_mem_iff.1 hXS).1
  have hUS : U ∈ S := (hS.join_mem_iff.1 hZU).2
  obtain ⟨Y, hY, hYS⟩ := hP U hU hUS
  obtain ⟨W, hW, he⟩ := hall Y hY
  have hWS : W ∈ S := hS.mem_of_turingReducible_join hZU hYS he.turingReducible
  obtain ⟨V, hV, hVS⟩ := hQ W hW hWS
  exact ⟨Y.join V, Problem.join_mem_solutions_compProd.2 ⟨hall, hY, W, hW, he, hV⟩,
    hS.join_mem hYS hVS⟩

/-- The compositional product of two total problems is total. -/
theorem Problem.compProd_isTotal {Q P : Problem} (hQ : Q.IsTotal) (hP : P.IsTotal) :
    (Q * P).IsTotal :=
  modelsProblem_univ_iff.1
    (modelsProblem_compProd isTuringIdeal_univ
      (modelsProblem_univ_iff.2 hQ) (modelsProblem_univ_iff.2 hP))

/-! ### Adaptive two-call characterization and monotonicity -/

/-- **Adaptive two-call characterization of `P ≤_W Q * R`** (Dzhafarov–Mummert Definition 4.5.7;
Brattka–Pauly): `P` Weihrauch-reduces to `Q * R` exactly when there are uniform programs computing
an `R`-instance from `X`, a `Q`-instance from `X ⊕ Y` for any `R`-solution `Y`, and a `P`-solution
from `(X ⊕ Y) ⊕ V` for any `Q`-solution `V`. -/
theorem weihrauchReducible_compProd_iff {P Q R : Problem} :
    P ≤_W Q * R ↔
      ∃ Φ₁ Φ₂ Ψ : Code, ∀ X ∈ P.instances, ∃ U ∈ R.instances,
        ComputesCharFun X.oracle Φ₁ U ∧
        ∀ Y ∈ R.solutions U, ∃ W ∈ Q.instances,
          ComputesCharFun (X.join Y).oracle Φ₂ W ∧
          ∀ V ∈ Q.solutions W, ∃ S ∈ P.solutions X,
            ComputesCharFun ((X.join Y).join V).oracle Ψ S := by
  obtain ⟨cL, hcL⟩ := exists_code_computesCharFun_join_left
  obtain ⟨cR, hcR⟩ := exists_code_computesCharFun_join_right
  obtain ⟨m, hm⟩ := exists_code_computesCharFun_join_map
  obtain ⟨cA, hcA⟩ := exists_code_computesCharFun_join_assoc
  obtain ⟨cAs, hcAs⟩ := exists_code_computesCharFun_join_assoc_symm
  constructor
  · intro h
    obtain ⟨Φ, Ψ, h⟩ := weihrauchReducible_iff.1 h
    obtain ⟨ce, hce⟩ := exists_code_eval_compProd
    refine ⟨cR.subst (cL.subst Φ), ce.subst (m Φ .oracle), Ψ.subst cA, fun X hX => ?_⟩
    obtain ⟨X', hX', hΦ, hback⟩ := h X hX
    obtain ⟨Z, U, e, rfl, hU, hall⟩ := Problem.mem_instances_compProd.1 hX'
    have hL : ComputesCharFun (encodeCompProdInst Z U e).oracle cL (Z.join U) :=
      by rw [encodeCompProdInst_def]; exact hcL (Z.join U) {e.encodeCode}
    refine ⟨U, hU, (hΦ.subst hL).subst (hcR Z U), fun Y hY => ?_⟩
    obtain ⟨W, hW, he⟩ := hall Y hY
    refine ⟨W, hW, ?_, fun V hV => ?_⟩
    · exact (hm _ _ _ _ _ _ hΦ (computesCharFun_oracle Y)).subst (hce Z U Y W e he)
    · obtain ⟨S, hS, hΨ⟩ := hback (Y.join V)
        (Problem.join_mem_solutions_compProd.2 ⟨hall, hY, W, hW, he, hV⟩)
      exact ⟨S, hS, (hcA X Y V).subst hΨ⟩
  · rintro ⟨Φ₁, Φ₂, Ψ, h⟩
    let cext : Code := m cL .oracle
    let e₂ : Code := Φ₂.subst cext
    obtain ⟨cenc, hcenc⟩ := exists_code_computesCharFun_encodeCompProdInst .oracle Φ₁ e₂
    refine weihrauchReducible_iff.2 ⟨cenc, Ψ.subst cAs, fun X hX => ?_⟩
    obtain ⟨U, hU, hΦ₁, hback⟩ := h X hX
    have hext : ∀ Y : Set ℕ, ComputesCharFun ((X.join U).join Y).oracle cext (X.join Y) :=
      fun Y => hm _ _ _ _ _ _ (hcL X U) (computesCharFun_oracle Y)
    have hall : ∀ Y ∈ R.solutions U, ∃ W ∈ Q.instances,
        ComputesCharFun ((X.join U).join Y).oracle e₂ W := fun Y hY =>
      let ⟨W, hW, hΦ₂, _⟩ := hback Y hY; ⟨W, hW, (hext Y).subst hΦ₂⟩
    refine ⟨encodeCompProdInst X U e₂,
      Problem.encodeCompProdInst_mem_instances_compProd.2 ⟨hU, hall⟩,
      hcenc (computesCharFun_oracle X) hΦ₁, fun YV hYV => ?_⟩
    obtain ⟨Z', U', e', heq, -, Y, hY, W, -, he₂, V, hV, rfl⟩ :=
      Problem.mem_solutions_compProd.1 hYV
    obtain ⟨rfl, rfl, rfl⟩ := encodeCompProdInst_inj.1 heq
    obtain ⟨W', hW', hΦ₂, hback₂⟩ := hback Y hY
    obtain rfl : W = W' := he₂.unique ((hext Y).subst hΦ₂)
    obtain ⟨S, hS, hΨ⟩ := hback₂ V hV
    exact ⟨S, hS, (hcAs Z' Y V).subst hΨ⟩

/-- The compositional product is monotone with respect to Weihrauch reducibility. -/
theorem WeihrauchReducible.compProd {Q₁ Q₂ P₁ P₂ : Problem} (hQ : Q₁ ≤_W Q₂) (hP : P₁ ≤_W P₂) :
    Q₁ * P₁ ≤_W Q₂ * P₂ := by
  obtain ⟨ΦQ, ΨQ, hQ⟩ := weihrauchReducible_iff.1 hQ
  obtain ⟨ΦP, ΨP, hP⟩ := weihrauchReducible_iff.1 hP
  obtain ⟨cL, hcL⟩ := exists_code_computesCharFun_join_left
  obtain ⟨cR, hcR⟩ := exists_code_computesCharFun_join_right
  obtain ⟨j, hj⟩ := exists_code_computesCharFun_join
  obtain ⟨m, hm⟩ := exists_code_computesCharFun_join_map
  obtain ⟨ce, hce⟩ := exists_code_eval_compProd
  let cU : Code := cR.subst cL
  let cUY₂ : Code := m cU .oracle
  let cY₁ : Code := ΨP.subst cUY₂
  let cW₁ : Code := ce.subst (j cL cY₁)
  refine weihrauchReducible_compProd_iff.2
    ⟨ΦP.subst cU, ΦQ.subst cW₁,
      j (cY₁.subst cL) (ΨQ.subst (m cW₁ .oracle)), fun X hX => ?_⟩
  obtain ⟨Z, U, e, rfl, hU, hall⟩ := Problem.mem_instances_compProd.1 hX
  obtain ⟨U₂, hU₂, hΦP, hbackP⟩ := hP U hU
  have hXU : ComputesCharFun (encodeCompProdInst Z U e).oracle cU U := by
    rw [encodeCompProdInst_def]
    exact (hcL (Z.join U) _).subst (hcR Z U)
  refine ⟨U₂, hU₂, hXU.subst hΦP, fun Y₂ hY₂ => ?_⟩
  obtain ⟨Y₁, hY₁, hΨP⟩ := hbackP Y₂ hY₂
  obtain ⟨W₁, hW₁, he⟩ := hall Y₁ hY₁
  obtain ⟨W₂, hW₂, hΦQ, hbackQ⟩ := hQ W₁ hW₁
  have hUY₂ : ComputesCharFun ((encodeCompProdInst Z U e).join Y₂).oracle cUY₂ (U.join Y₂) :=
    hm _ _ _ _ _ _ hXU (computesCharFun_oracle Y₂)
  have hY₁_code : ComputesCharFun ((encodeCompProdInst Z U e).join Y₂).oracle cY₁ Y₁ :=
    hUY₂.subst hΨP
  have hW₁_code : ComputesCharFun ((encodeCompProdInst Z U e).join Y₂).oracle cW₁ W₁ :=
    (hj _ _ _ _ _ (hcL _ Y₂) hY₁_code).subst (hce Z U Y₁ W₁ e he)
  refine ⟨W₂, hW₂, hW₁_code.subst hΦQ, fun V₂ hV₂ => ?_⟩
  obtain ⟨V₁, hV₁, hΨQ⟩ := hbackQ V₂ hV₂
  exact ⟨Y₁.join V₁,
    Problem.join_mem_solutions_compProd.2 ⟨hall, hY₁, W₁, hW₁, he, hV₁⟩,
    hj _ _ _ _ _ ((hcL _ V₂).subst hY₁_code)
      ((hm _ _ _ _ _ _ hW₁_code (computesCharFun_oracle V₂)).subst hΨQ)⟩

/-- The compositional product respects Weihrauch equivalence. -/
theorem WeihrauchEquivalent.compProd {Q₁ Q₂ P₁ P₂ : Problem} (hQ : Q₁ ≡_W Q₂) (hP : P₁ ≡_W P₂) :
    Q₁ * P₁ ≡_W Q₂ * P₂ :=
  ⟨hQ.1.compProd hP.1, hQ.2.compProd hP.2⟩

/-! ### Factor embeddings -/

/-- If `Problem.id ≤_W P`, then `Q` strongly Weihrauch-reduces to `Q * P` (left-factor
embedding). -/
theorem strongWeihrauchReducible_compProd_left {Q P : Problem} (hP : Problem.id ≤_W P) :
    Q ≤_sW Q * P := by
  obtain ⟨ΦP, _, hΦP⟩ := weihrauchReducible_iff.1 hP
  obtain ⟨cL, hcL⟩ := exists_code_computesCharFun_join_left
  obtain ⟨cR, hcR⟩ := exists_code_computesCharFun_join_right
  let e : Code := cL.subst cL
  obtain ⟨cenc, hcenc⟩ := exists_code_computesCharFun_encodeCompProdInst .oracle ΦP e
  refine strongWeihrauchReducible_iff.2 ⟨cenc, cR, fun X hX => ?_⟩
  obtain ⟨U, hU, hΦPX, -⟩ := hΦP X (by simp)
  have he : ∀ Y : Set ℕ, ComputesCharFun ((X.join U).join Y).oracle e X :=
    fun Y => (hcL (X.join U) Y).subst (hcL X U)
  refine ⟨encodeCompProdInst X U e,
    Problem.encodeCompProdInst_mem_instances_compProd.2 ⟨hU, fun Y _ => ⟨X, hX, he Y⟩⟩,
    hcenc (computesCharFun_oracle X) hΦPX, fun S hS => ?_⟩
  obtain ⟨Z', U', e', heq, -, Y, -, W, -, he', V, hV, rfl⟩ := Problem.mem_solutions_compProd.1 hS
  obtain ⟨rfl, rfl, rfl⟩ := encodeCompProdInst_inj.1 heq
  rw [he'.unique (he Y)] at hV
  exact ⟨V, hV, hcR Y V⟩

/-- If `Problem.id ≤_W Q`, then `P` strongly Weihrauch-reduces to `Q * P` (right-factor
embedding). -/
theorem strongWeihrauchReducible_compProd_right {Q P : Problem} (hQ : Problem.id ≤_W Q) :
    P ≤_sW Q * P := by
  obtain ⟨ΦQ, _, hΦQ⟩ := weihrauchReducible_iff.1 hQ
  obtain ⟨cL, hcL⟩ := exists_code_computesCharFun_join_left
  let e : Code := ΦQ.subst (cL.subst cL)
  obtain ⟨cenc, hcenc⟩ := exists_code_computesCharFun_encodeCompProdInst .oracle .oracle e
  refine strongWeihrauchReducible_iff.2 ⟨cenc, cL, fun X hX => ?_⟩
  obtain ⟨W, hW, hΦQX, -⟩ := hΦQ X (by simp)
  have he : ∀ Y : Set ℕ, ComputesCharFun ((X.join X).join Y).oracle e W :=
    fun Y => ((hcL (X.join X) Y).subst (hcL X X)).subst hΦQX
  refine ⟨encodeCompProdInst X X e,
    Problem.encodeCompProdInst_mem_instances_compProd.2 ⟨hX, fun Y _ => ⟨W, hW, he Y⟩⟩,
    hcenc (computesCharFun_oracle X) (computesCharFun_oracle X), fun S hS => ?_⟩
  obtain ⟨Z', U', e', heq, -, Y, hY, -, -, -, V, -, rfl⟩ := Problem.mem_solutions_compProd.1 hS
  obtain ⟨rfl, rfl, rfl⟩ := encodeCompProdInst_inj.1 heq
  exact ⟨Y, hY, hcL Y V⟩

end TauCeti.ReverseMathematics
