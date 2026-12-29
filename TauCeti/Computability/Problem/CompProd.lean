/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Reducibility
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.Evaln
import TauCeti.Computability.SingleOracle.Primrec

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
* `TauCeti.ReverseMathematics.Problem.compProd`: the compositional product `Q * P` of two
  problems, with `Mul Problem` instance.

## Main results

* `TauCeti.ReverseMathematics.encodeCompProdInst_inj`: injectivity of `encodeCompProdInst`.
* `TauCeti.ReverseMathematics.Problem.compProd_isTotal`: the compositional product of total
  problems is total.
* `TauCeti.ReverseMathematics.modelsProblem_compProd`: every Turing ideal satisfying `Q` and `P`
  satisfies `Q * P`.
* `TauCeti.ReverseMathematics.weihrauchReducible_compProd_iff`: characterization of `P ≤_W Q * R`
  as two-call adaptive Weihrauch reducibility.
* `TauCeti.ReverseMathematics.WeihrauchReducible.compProd`,
  `TauCeti.ReverseMathematics.WeihrauchEquivalent.compProd`: monotonicity of `compProd` under
  `≤_W` and `≡_W`.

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

/-- `encodeCompProdInst` is injective in all three arguments. -/
@[simp]
theorem encodeCompProdInst_inj {Z₁ U₁ Z₂ U₂ : Set ℕ} {e₁ e₂ : Code} :
    encodeCompProdInst Z₁ U₁ e₁ = encodeCompProdInst Z₂ U₂ e₂ ↔
      Z₁ = Z₂ ∧ U₁ = U₂ ∧ e₁ = e₂ := by
  simp only [encodeCompProdInst_def, Set.join_inj, Set.singleton_eq_singleton_iff]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, he⟩
    refine ⟨rfl, rfl, ?_⟩
    have := congrArg Code.ofNatCode he
    simpa only [Code.ofNatCode_encodeCode] using this
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, rfl⟩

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

/-- The compositional product of two total problems is total. -/
theorem compProd_isTotal {Q P : Problem} (hQ : Q.IsTotal) (hP : P.IsTotal) : (Q * P).IsTotal := by
  rw [isTotal_iff]
  intro X hX
  obtain ⟨Z, U, e, rfl, hU, hall⟩ := mem_instances_compProd.1 hX
  obtain ⟨Y, hY⟩ := isTotal_iff.1 hP U hU
  obtain ⟨W, hW, he⟩ := hall Y hY
  obtain ⟨V, hV⟩ := isTotal_iff.1 hQ W hW
  exact ⟨Y.join V, join_mem_solutions_compProd.2 ⟨hall, hY, W, hW, he, hV⟩⟩

end Problem

/-- Every Turing ideal satisfying both `Q` and `P` also satisfies `Q * P`. -/
theorem modelsProblem_compProd {S : Set (Set ℕ)} {Q P : Problem} (hS : IsTuringIdeal S)
    (hQ : ModelsProblem S Q) (hP : ModelsProblem S P) : ModelsProblem S (Q * P) := by
  rw [modelsProblem_iff] at hQ hP ⊢
  intro X hX hXS
  obtain ⟨Z, U, e, rfl, hU, hall⟩ := Problem.mem_instances_compProd.1 hX
  have hZU : Z.join U ∈ S := hS.mem_of_turingReducible hXS Set.turingReducible_join_left
  have hUS : U ∈ S := hS.mem_of_turingReducible hZU Set.turingReducible_join_right
  obtain ⟨Y, hY, hYS⟩ := hP U hU hUS
  obtain ⟨W, hW, he⟩ := hall Y hY
  have hZUY : (Z.join U).join Y ∈ S := hS.join_mem hZU hYS
  have hWS : W ∈ S := hS.mem_of_turingReducible hZUY he.turingReducible
  obtain ⟨V, hV, hVS⟩ := hQ W hW hWS
  exact ⟨Y.join V, Problem.join_mem_solutions_compProd.2 ⟨hall, hY, W, hW, he, hV⟩,
    hS.join_mem hYS hVS⟩

/-! ### Adaptive two-call characterization and monotonicity -/

section Helpers

/-- Reconstruct optional answers for `(Z ⊕ U) ⊕ Y` from a finite prefix of
`((Z ⊕ U) ⊕ {e.encodeCode}) ⊕ Y`. -/
private def adaptCompProdOracle (l : List ℕ) (z : ℕ) : Option ℕ :=
  if z % 2 = 0 then l[2 * z]? else l[z]?

private theorem primrec₂_adaptCompProdOracle : Primrec₂ adaptCompProdOracle := by
  have heven : PrimrecPred fun p : List ℕ × ℕ => p.2 % 2 = 0 :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)
  have hleft : Primrec fun p : List ℕ × ℕ => p.1[2 * p.2]? :=
    Primrec.list_getElem?.comp Primrec.fst
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
  have hright : Primrec fun p : List ℕ × ℕ => p.1[p.2]? :=
    Primrec.list_getElem?.comp Primrec.fst Primrec.snd
  exact (Primrec.ite heven hleft hright).to₂

private theorem adaptCompProdOracle_eq_setAnswers {Z U Y : Set ℕ} {e : Code} {k z : ℕ}
    (hz : 2 * z < k) :
    adaptCompProdOracle ((List.range k).map (((encodeCompProdInst Z U e).join Y).indicator 1)) z =
      Code.setAnswers ((Z.join U).join Y) z := by
  classical
  have hmem_iff : ∀ j : ℕ, 4 * j ∈ (encodeCompProdInst Z U e).join Y ↔ 2 * j ∈ (Z.join U).join Y :=
    fun j => by
      rw [show 4 * j = 2 * (2 * j) by omega, Set.two_mul_mem_join, encodeCompProdInst_def,
        Set.two_mul_mem_join, Set.two_mul_mem_join]
  unfold adaptCompProdOracle
  rw [Code.setAnswers_apply]
  rcases Nat.mod_two_eq_zero_or_one z with hpar | hpar
  · simp only [hpar, ↓reduceIte, List.getElem?_map, List.getElem?_range hz, Option.map_some,
      Option.some.injEq]
    have hz' : 2 * z = 4 * (z / 2) := by omega
    have hz'' : z = 2 * (z / 2) := by omega
    by_cases h : z ∈ (Z.join U).join Y
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (by rw [hz', hmem_iff, ← hz'']; exact h)]
      rfl
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (by rw [hz', hmem_iff, ← hz'']; exact h)]
  · simp only [hpar, one_ne_zero, ↓reduceIte, List.getElem?_map,
      List.getElem?_range (by omega : z < k), Option.map_some, Option.some.injEq]
    have hz' : z = 2 * (z / 2) + 1 := by omega
    by_cases h : z / 2 ∈ Y
    · rw [Set.indicator_of_mem (by rw [hz', Set.two_mul_add_one_mem_join]; exact h),
          Set.indicator_of_mem (by rw [hz', Set.two_mul_add_one_mem_join]; exact h)]
    · rw [Set.indicator_of_notMem (by rw [hz', Set.two_mul_add_one_mem_join]; exact h),
          Set.indicator_of_notMem (by rw [hz', Set.two_mul_add_one_mem_join]; exact h)]

private def findCompProdCode (l : List ℕ) (k : ℕ) : Option ℕ :=
  (List.range k).find? fun c => decide (l[4 * c + 2]? = some 1)

private theorem primrec₂_findCompProdCode : Primrec₂ findCompProdCode := by
  have htest : Primrec₂ fun (q : List ℕ × ℕ) (c : ℕ) => decide (q.1[4 * c + 2]? = some 1) :=
    ((Primrec.eq.comp
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd)
          (Primrec.const 2)))
      (Primrec.const (some 1))).decide).to₂
  exact (Primrec.list_find? (Primrec.list_range.comp Primrec.snd) htest).to₂

private theorem findCompProdCode_eq_some_iff {Z U Y : Set ℕ} {e : Code} {k c : ℕ} :
    findCompProdCode ((List.range k).map (((encodeCompProdInst Z U e).join Y).indicator 1)) k =
        some c ↔ c = e.encodeCode ∧ 4 * e.encodeCode + 2 < k := by
  classical
  have hmem_iff : ∀ j : ℕ, 4 * j + 2 ∈ (encodeCompProdInst Z U e).join Y ↔ j = e.encodeCode :=
    fun j => by
      rw [show 4 * j + 2 = 2 * (2 * j + 1) by omega, Set.two_mul_mem_join,
        encodeCompProdInst_def, Set.two_mul_add_one_mem_join, Set.mem_singleton_iff]
  unfold findCompProdCode
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hsat, i, hi, -, -⟩
    simp only [decide_eq_true_eq, List.getElem?_map] at hsat
    have hlt : 4 * c + 2 < k := by
      by_contra hge
      rw [List.getElem?_eq_none (by simp; omega)] at hsat
      simp at hsat
    have hval : ((encodeCompProdInst Z U e).join Y).indicator 1 (4 * c + 2) = 1 := by
      simpa [List.getElem?_range hlt] using hsat
    have hc : c = e.encodeCode := by
      by_contra hne
      have : ((encodeCompProdInst Z U e).join Y).indicator 1 (4 * c + 2) = 0 :=
        Set.indicator_of_notMem (by rwa [hmem_iff]) _
      omega
    exact ⟨hc, hc ▸ hlt⟩
  · rintro ⟨rfl, hlt⟩
    refine ⟨?_, e.encodeCode, by simp; omega, by simp, fun j hj => ?_⟩
    · simp [List.getElem?_map, List.getElem?_range hlt, hmem_iff]
    · simp only [List.getElem_range]
      have hblt : 4 * j + 2 < k := by omega
      simp [List.getElem?_map, List.getElem?_range hblt, hmem_iff, Nat.ne_of_lt hj]

private def evalCompProdStep (q : ℕ × ℕ × List ℕ) : Option Bool :=
  (findCompProdCode q.2.2 q.2.1).bind fun c =>
    (Code.evaln (adaptCompProdOracle q.2.2) (q.2.1 / 4) (Code.ofNatCode c) q.1).map fun d =>
      decide (d.output ≠ 0)

private theorem primrec_evalCompProdStep : Primrec evalCompProdStep := by
  have hcode : Primrec fun q : ℕ × ℕ × List ℕ => findCompProdCode q.2.2 q.2.1 :=
    primrec₂_findCompProdCode.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  have heval : Primrec₂ fun (q : ℕ × ℕ × List ℕ) (c : ℕ) =>
      Code.evaln (adaptCompProdOracle q.2.2) (q.2.1 / 4) (Code.ofNatCode c) q.1 :=
    ((Code.primrec_evaln primrec₂_adaptCompProdOracle).comp
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.nat_div.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.const 4)).pair
          (((Primrec.ofNat Code).comp Primrec.snd).pair
            (Primrec.fst.comp Primrec.fst))))).to₂
  have hmap : Primrec₂ fun (q : ℕ × ℕ × List ℕ) (c : ℕ) =>
      (Code.evaln (adaptCompProdOracle q.2.2) (q.2.1 / 4) (Code.ofNatCode c) q.1).map fun d =>
        decide (d.output ≠ 0) :=
    Primrec.option_map heval (Primrec.of_eq (Primrec.not.comp
      (Primrec.eq.comp (Code.Halt.primrec_output.comp Primrec.snd) (Primrec.const 0)).decide)
      fun _ => by simp)
  exact Primrec.option_bind hcode hmap

/-- A single uniform program evaluates the encoded second-stage code `e` on `(Z ⊕ U) ⊕ Y` when
given `((Z ⊕ U) ⊕ {e.encodeCode}) ⊕ Y`. -/
private theorem exists_code_eval_compProd :
    ∃ c : Code, ∀ (Z U Y W : Set ℕ) (e : Code),
      ComputesCharFun ((Z.join U).join Y).oracle e W →
      ComputesCharFun ((encodeCompProdInst Z U e).join Y).oracle c W := by
  classical
  obtain ⟨c, hc⟩ := exists_code_computesCharFun_rfindOpt_answers primrec_evalCompProdStep
  refine ⟨c, fun Z U Y W e he => hc _ W fun n => ?_⟩
  have hset : ∀ z y, Code.setAnswers ((Z.join U).join Y) z = some y ↔
      y ∈ ((Z.join U).join Y).oracle z := fun z y => by
    rw [Code.setAnswers_apply, Set.oracle_apply, Option.some.injEq, Part.mem_some_iff, eq_comm]
  constructor
  · have hmem : W.indicator 1 n ∈ Code.eval ((Z.join U).join Y).oracle e n := by
      rw [computesCharFun_iff.1 he, Set.oracle_apply]; exact Part.mem_some _
    obtain ⟨fuel, d, hd, -⟩ := (Code.mem_eval_iff_exists_evaln hset).1 hmem
    let k := max (4 * e.encodeCode + 3) (4 * fuel)
    have hfind : findCompProdCode
        ((List.range k).map (((encodeCompProdInst Z U e).join Y).indicator 1)) k =
        some e.encodeCode :=
      findCompProdCode_eq_some_iff.2 ⟨rfl, by omega⟩
    have hd' : Code.evaln
        (adaptCompProdOracle
          ((List.range k).map (((encodeCompProdInst Z U e).join Y).indicator 1)))
        (k / 4) e n = some d :=
      Code.evaln_mono (by omega : fuel ≤ k / 4)
        (Code.evaln_eq_some_of_eqOn hd fun z hz => by
          have := (Set.mem_Iio.1 hz).trans_le (Code.evaln_use_le hd)
          exact (adaptCompProdOracle_eq_setAnswers (by omega)).symm)
    refine ⟨k, decide (d.output ≠ 0), ?_⟩
    simp [evalCompProdStep, hfind, Code.ofNatCode_encodeCode, hd']
  · intro k b hb
    simp only [evalCompProdStep, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
    obtain ⟨c₀, hfind, d, hd, rfl⟩ := hb
    obtain ⟨rfl, -⟩ := findCompProdCode_eq_some_iff.1 hfind
    rw [Code.ofNatCode_encodeCode] at hd
    have hd' : Code.evaln (Code.setAnswers ((Z.join U).join Y)) (k / 4) e n = some d :=
      Code.evaln_eq_some_of_eqOn hd fun z hz => by
        have := (Set.mem_Iio.1 hz).trans_le (Code.evaln_use_le hd)
        exact adaptCompProdOracle_eq_setAnswers (by omega)
    have hout : d.output = W.indicator 1 n := by
      have hmem := Code.evaln_sound hd' fun z _ y hzy => (hset z y).1 hzy
      rw [computesCharFun_iff.1 he, Set.oracle_apply, Part.mem_some_iff] at hmem
      exact hmem
    rw [hout]
    by_cases hn : n ∈ W <;> simp [hn]

private theorem exists_code_join_assoc :
    ∃ c : Code, ∀ X Y V : Set ℕ,
      ComputesCharFun (X.join (Y.join V)).oracle c ((X.join Y).join V) := by
  obtain ⟨cL, hcL⟩ := exists_code_computesCharFun_join_left
  obtain ⟨cR, hcR⟩ := exists_code_computesCharFun_join_right
  obtain ⟨j, hj⟩ := exists_code_computesCharFun_join
  refine ⟨j (j cL (cL.subst cR)) (cR.subst cR), fun X Y V => ?_⟩
  exact hj _ _ _ _ _ (hj _ _ _ _ _ (hcL X _) ((hcR X _).subst (hcL Y V)))
    ((hcR X _).subst (hcR Y V))

private theorem exists_code_join_assoc_symm :
    ∃ c : Code, ∀ X Y V : Set ℕ,
      ComputesCharFun ((X.join Y).join V).oracle c (X.join (Y.join V)) := by
  obtain ⟨cL, hcL⟩ := exists_code_computesCharFun_join_left
  obtain ⟨cR, hcR⟩ := exists_code_computesCharFun_join_right
  obtain ⟨j, hj⟩ := exists_code_computesCharFun_join
  refine ⟨j (cL.subst cL) (j (cR.subst cL) cR), fun X Y V => ?_⟩
  exact hj _ _ _ _ _ ((hcL _ V).subst (hcL X Y))
    (hj _ _ _ _ _ ((hcL _ V).subst (hcR X Y)) (hcR _ V))

private theorem exists_code_compProd_extract_input_sol :
    ∃ c : Code, ∀ X U Y : Set ℕ,
      ComputesCharFun ((X.join U).join Y).oracle c (X.join Y) := by
  obtain ⟨cL, hcL⟩ := exists_code_computesCharFun_join_left
  obtain ⟨cR, hcR⟩ := exists_code_computesCharFun_join_right
  obtain ⟨j, hj⟩ := exists_code_computesCharFun_join
  exact ⟨j (cL.subst cL) cR, fun X U Y =>
    hj _ _ _ _ _ ((hcL _ Y).subst (hcL X U)) (hcR _ Y)⟩

end Helpers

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
  obtain ⟨j, hj⟩ := exists_code_computesCharFun_join
  obtain ⟨cA, hcA⟩ := exists_code_join_assoc
  obtain ⟨cAs, hcAs⟩ := exists_code_join_assoc_symm
  constructor
  · intro h
    obtain ⟨Φ, Ψ, h⟩ := weihrauchReducible_iff.1 h
    obtain ⟨ce, hce⟩ := exists_code_eval_compProd
    refine ⟨cR.subst (cL.subst Φ), ce.subst (j (Φ.subst cL) cR), Ψ.subst cAs, fun X hX => ?_⟩
    obtain ⟨X', hX', hΦ, hback⟩ := h X hX
    obtain ⟨Z, U, e, rfl, hU, hall⟩ := Problem.mem_instances_compProd.1 hX'
    refine ⟨U, hU, (hΦ.subst (hcL _ _)).subst (hcR Z U), fun Y hY => ?_⟩
    obtain ⟨W, hW, he⟩ := hall Y hY
    refine ⟨W, hW, ?_, fun V hV => ?_⟩
    · have hjXY : ComputesCharFun (X.join Y).oracle (j (Φ.subst cL) cR)
          ((encodeCompProdInst Z U e).join Y) :=
        hj _ _ _ _ _ ((hcL X Y).subst hΦ) (hcR X Y)
      exact hjXY.subst (hce Z U Y W e he)
    · obtain ⟨S, hS, hΨ⟩ := hback (Y.join V)
        (Problem.join_mem_solutions_compProd.2 ⟨hall, hY, W, hW, he, hV⟩)
      exact ⟨S, hS, (hcAs X Y V).subst hΨ⟩
  · rintro ⟨Φ₁, Φ₂, Ψ, h⟩
    obtain ⟨cext, hcext⟩ := exists_code_compProd_extract_input_sol
    let e₂ : Code := Φ₂.subst cext
    obtain ⟨csing, hcsing⟩ :=
      exists_code_computesCharFun_const (A := {e₂.encodeCode}) (by
        exact (Primrec.eq.comp Primrec.id (Primrec.const e₂.encodeCode)).computablePred)
    refine weihrauchReducible_iff.2 ⟨j (j .oracle Φ₁) csing, Ψ.subst cA, fun X hX => ?_⟩
    obtain ⟨U, hU, hΦ₁, hback⟩ := h X hX
    have hall : ∀ Y ∈ R.solutions U, ∃ W ∈ Q.instances,
        ComputesCharFun ((X.join U).join Y).oracle e₂ W := fun Y hY =>
      let ⟨W, hW, hΦ₂, _⟩ := hback Y hY
      ⟨W, hW, (hcext X U Y).subst hΦ₂⟩
    refine ⟨encodeCompProdInst X U e₂,
      Problem.encodeCompProdInst_mem_instances_compProd.2 ⟨hU, hall⟩,
      hj _ _ _ _ _ (hj _ _ _ _ _ (computesCharFun_oracle X) hΦ₁) (hcsing _),
      fun YV hYV => ?_⟩
    have hmem := Problem.mem_solutions_compProd.1 hYV
    obtain ⟨Z', U', e', heq, -, Y, hY, W, -, he₂, V, hV, rfl⟩ := hmem
    obtain ⟨rfl, rfl, rfl⟩ := encodeCompProdInst_inj.1 heq
    obtain ⟨W', hW', hΦ₂, hback₂⟩ := hback Y hY
    have hWW' : W = W' := he₂.unique ((hcext Z' U' Y).subst hΦ₂)
    subst hWW'
    obtain ⟨S, hS, hΨ⟩ := hback₂ V hV
    exact ⟨S, hS, (hcA Z' Y V).subst hΨ⟩

/-- The compositional product is monotone with respect to Weihrauch reducibility. -/
theorem WeihrauchReducible.compProd {Q₁ Q₂ P₁ P₂ : Problem} (hQ : Q₁ ≤_W Q₂) (hP : P₁ ≤_W P₂) :
    Q₁ * P₁ ≤_W Q₂ * P₂ := by
  obtain ⟨ΦQ, ΨQ, hQ⟩ := weihrauchReducible_iff.1 hQ
  obtain ⟨ΦP, ΨP, hP⟩ := weihrauchReducible_iff.1 hP
  obtain ⟨cL, hcL⟩ := exists_code_computesCharFun_join_left
  obtain ⟨cR, hcR⟩ := exists_code_computesCharFun_join_right
  obtain ⟨j, hj⟩ := exists_code_computesCharFun_join
  obtain ⟨ce, hce⟩ := exists_code_eval_compProd
  let cU : Code := cR.subst cL
  let cUY₂ : Code := j (cU.subst cL) cR
  let cY₁ : Code := ΨP.subst cUY₂
  let cW₁ : Code := ce.subst (j cL cY₁)
  refine weihrauchReducible_compProd_iff.2
    ⟨ΦP.subst cU, ΦQ.subst cW₁,
      j (cY₁.subst cL) (ΨQ.subst (j (cW₁.subst cL) cR)), fun X hX => ?_⟩
  obtain ⟨Z, U, e, rfl, hU, hall⟩ := Problem.mem_instances_compProd.1 hX
  obtain ⟨U₂, hU₂, hΦP, hbackP⟩ := hP U hU
  have hXU : ComputesCharFun (encodeCompProdInst Z U e).oracle cU U :=
    (hcL (Z.join U) _).subst (hcR Z U)
  refine ⟨U₂, hU₂, hXU.subst hΦP, fun Y₂ hY₂ => ?_⟩
  obtain ⟨Y₁, hY₁, hΨP⟩ := hbackP Y₂ hY₂
  obtain ⟨W₁, hW₁, he⟩ := hall Y₁ hY₁
  obtain ⟨W₂, hW₂, hΦQ, hbackQ⟩ := hQ W₁ hW₁
  have hUY₂ : ComputesCharFun ((encodeCompProdInst Z U e).join Y₂).oracle cUY₂ (U.join Y₂) :=
    hj _ _ _ _ _ ((hcL _ Y₂).subst hXU) (hcR _ Y₂)
  have hY₁_code : ComputesCharFun ((encodeCompProdInst Z U e).join Y₂).oracle cY₁ Y₁ :=
    hUY₂.subst hΨP
  have hW₁_code : ComputesCharFun ((encodeCompProdInst Z U e).join Y₂).oracle cW₁ W₁ :=
    (hj _ _ _ _ _ (hcL _ Y₂) hY₁_code).subst (hce Z U Y₁ W₁ e he)
  refine ⟨W₂, hW₂, hW₁_code.subst hΦQ, fun V₂ hV₂ => ?_⟩
  obtain ⟨V₁, hV₁, hΨQ⟩ := hbackQ V₂ hV₂
  have hXY₂ := hcL ((encodeCompProdInst Z U e).join Y₂) V₂
  exact ⟨Y₁.join V₁,
    Problem.join_mem_solutions_compProd.2 ⟨hall, hY₁, W₁, hW₁, he, hV₁⟩,
    hj _ _ _ _ _ (hXY₂.subst hY₁_code) ((hj _ _ _ _ _ (hXY₂.subst hW₁_code) (hcR _ V₂)).subst hΨQ)⟩

/-- The compositional product respects Weihrauch equivalence. -/
theorem WeihrauchEquivalent.compProd {Q₁ Q₂ P₁ P₂ : Problem} (hQ : Q₁ ≡_W Q₂) (hP : P₁ ≡_W P₂) :
    Q₁ * P₁ ≡_W Q₂ * P₂ :=
  ⟨hQ.1.compProd hP.1, hQ.2.compProd hP.2⟩

end TauCeti.ReverseMathematics
