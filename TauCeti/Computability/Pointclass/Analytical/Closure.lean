/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Pointclass.Analytical.Basic
public import TauCeti.Computability.TypeTwo.Computable
import TauCeti.Computability.SingleOracle.Domain
import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Computability.SingleOracle.Universal
import TauCeti.Computability.TypeTwo.Join
import TauCeti.Data.PFun.Basic

/-!
# Closure properties of analytical pointsets

This file proves the basic closure properties of the lightface and relativized analytical
pointclasses `Σ¹₁`, `Π¹₁`, and `Δ¹₁` on `α × (ℕ → ℕ)` defined in
`TauCeti.Computability.Pointclass.Analytical.Basic`:

* closure under computable substitution (discrete, including `z`-computable for relativized
  classes, and Type-2);
* closure under finite conjunction and disjunction;
* closure under existential and universal quantification over `ℕ` and any `Primcodable` type;
* closure of `Σ¹₁` under existential quantification over Baire space `ℕ → ℕ`, and dually of
  `Π¹₁` under universal quantification over Baire space, together with the projections to
  discrete predicates.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd ed., AMS, 2009, Chapters 3E and 4A.
* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  Chapter IV.
-/

public section

open Encodable TauCeti.Oracle.Single TauCeti.TypeTwo

namespace TauCeti

/-! ### Private code-construction helpers -/

/-- A program halting on `join y x` iff for some `k`, `c` halts on `Nat.pair n k` against
`join y (fun i => x (Nat.pair k i))`. -/
private theorem exists_code_unstack (c : Code) :
    ∃ d : Code, ∀ (y x : ℕ → ℕ) (n : ℕ),
      (Code.eval (join y x : ℕ →. ℕ) d n).Dom ↔
        ∃ k, (Code.eval (join y (fun i => x (Nat.pair k i)) : ℕ →. ℕ) c (Nat.pair n k)).Dom := by
  obtain ⟨cu, hcu⟩ := Code.exists_code_of_computable₂ Primrec₂.natPair.rightAddr.to_comp
  let prog : ℕ → Code := fun k => c.subst (.comp .oracle (cu.curry k))
  have hprog : Primrec prog :=
    Code.primrec₂_subst.comp (Primrec.const c)
      (Code.primrec₂_comp.comp (Primrec.const Code.oracle)
        (Code.primrec₂_curry.comp (Primrec.const cu) Primrec.id))
  let g : ℕ → ℕ := fun p => Nat.pair (encode (prog p.unpair.2)) p
  have hg : Primrec g :=
    Primrec₂.natPair.comp (Primrec.encode.comp (hprog.comp (Primrec.snd.comp Primrec.unpair))) .id
  obtain ⟨cg, hcg⟩ := Code.exists_code_of_computable hg.to_comp
  refine ⟨Code.projDom (Code.comp Code.universal cg), fun y x n => ?_⟩
  have hdom : (Code.eval (join y x : ℕ →. ℕ) (Code.projDom (Code.comp Code.universal cg)) n).Dom ↔
      ∃ k, (Code.eval (join y x : ℕ →. ℕ) (Code.comp Code.universal cg) (Nat.pair n k)).Dom := by
    simpa [PFun.Dom] using
      Set.ext_iff.1 (Code.dom_eval_projDom (join y x) (Code.comp Code.universal cg)) n
  rw [hdom]
  refine exists_congr fun k => ?_
  have hquery : Code.eval (join y x : ℕ →. ℕ) (.comp .oracle (cu.curry k)) =
      (join y (fun i => x (Nat.pair k i)) : ℕ →. ℕ) := by
    funext z
    have hcur : Code.eval (join y x : ℕ →. ℕ) (cu.curry k) z =
        Part.some (rightAddr (Nat.pair k) z) := by
      rw [Code.eval_curry]
      simpa using hcu (join y x : ℕ →. ℕ) k z
    rw [Code.eval_comp_oracle hcur, PFun.coe_val, PFun.coe_val]
    exact congrArg Part.some (congrFun (join_comp_rightAddr y x (Nat.pair k)) z)
  have heval : Code.eval (join y x : ℕ →. ℕ) (Code.comp Code.universal cg) (Nat.pair n k) =
      Code.eval (join y (fun i => x (Nat.pair k i)) : ℕ →. ℕ) c (Nat.pair n k) := by
    rw [Code.eval_comp, hcg, PFun.some_bind]
    simp only [g, Nat.unpair_pair]
    rw [Code.eval_universal, Denumerable.ofNat_encode]
    dsimp only [prog]
    rw [Code.eval_subst, hquery]
  rw [heval]

namespace AnalyticalPointset

/-! ### Closure of analytical pointsets under substitution -/

section Substitution

variable {α β : Type*} [Primcodable α] [Primcodable β] {z : ℕ → ℕ}
  {P Q : α × (ℕ → ℕ) → Prop}

/-- `Σ¹₁(z)` pointsets are closed under `z`-computable substitution in the discrete coordinate. -/
theorem IsSigma11In.preimage_fst (hP : IsSigma11In z P) {f : β → α}
    (hf : ComputableIn {(z : ℕ →. ℕ)} f) :
    IsSigma11In z fun q : β × (ℕ → ℕ) => P (f q.1, q.2) := by
  rw [isSigma11In_iff_join_right] at hP ⊢
  obtain ⟨c, hc⟩ := hP
  obtain ⟨cf, hcf⟩ := hf.exists_code
  obtain ⟨evenQ, heven⟩ := exists_code_eval_join_left
  refine ⟨Code.comp c (cf.subst evenQ), fun b y => (hc (f b) y).trans (exists_congr fun x => ?_)⟩
  rw [Code.eval_comp, Code.eval_subst, heven, hcf b, PFun.some_bind]

/-- `Π¹₁(z)` pointsets are closed under `z`-computable substitution in the discrete coordinate. -/
theorem IsPi11In.preimage_fst (hP : IsPi11In z P) {f : β → α}
    (hf : ComputableIn {(z : ℕ →. ℕ)} f) :
    IsPi11In z fun q : β × (ℕ → ℕ) => P (f q.1, q.2) :=
  isSigma11In_not_iff.1 (IsSigma11In.preimage_fst (isSigma11In_not_iff.2 hP) hf)

/-- `Δ¹₁(z)` pointsets are closed under `z`-computable substitution in the discrete coordinate. -/
theorem IsDelta11In.preimage_fst (hP : IsDelta11In z P) {f : β → α}
    (hf : ComputableIn {(z : ℕ →. ℕ)} f) :
    IsDelta11In z fun q : β × (ℕ → ℕ) => P (f q.1, q.2) :=
  isDelta11In_iff.2
    ⟨(isDelta11In_iff.1 hP).1.preimage_fst hf, (isDelta11In_iff.1 hP).2.preimage_fst hf⟩

/-- `Σ¹₁(z)` pointsets are closed under `z`-computable Type-2 substitution in the Baire
coordinate. -/
theorem IsSigma11In.preimage_snd (hP : IsSigma11In z P) {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2ComputableIn z F) :
    IsSigma11In z fun q : α × (ℕ → ℕ) => P (q.1, F q.2) := by
  obtain ⟨c, hc⟩ := isSigma11In_iff.1 hP
  obtain ⟨eF, heF⟩ := type2ComputableIn_iff.1 hF
  obtain ⟨evenQ, heven⟩ := exists_code_eval_join_left
  obtain ⟨oddQ, hodd⟩ := exists_code_eval_join_right
  obtain ⟨J, -, hJ⟩ := exists_parityJoin_join
  refine isSigma11In_iff.2
    ⟨c.subst (J (J (evenQ.subst evenQ) (eF.subst evenQ)) oddQ),
      fun a y => (hc a (F y)).trans (exists_congr fun x => ?_)⟩
  have hz : Code.eval (join (join z y) x : ℕ →. ℕ) (evenQ.subst evenQ) = (z : ℕ →. ℕ) := by
    rw [Code.eval_subst, heven, heven]
  have hFy : Code.eval (join (join z y) x : ℕ →. ℕ) (eF.subst evenQ) = (F y : ℕ →. ℕ) := by
    rw [Code.eval_subst, heven]
    funext k
    rw [computesIn_iff.1 heF y k, PFun.coe_val]
  rw [Code.eval_subst, hJ (hJ hz hFy) (hodd (join z y) x)]

/-- `Π¹₁(z)` pointsets are closed under `z`-computable Type-2 substitution in the Baire
coordinate. -/
theorem IsPi11In.preimage_snd (hP : IsPi11In z P) {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2ComputableIn z F) :
    IsPi11In z fun q : α × (ℕ → ℕ) => P (q.1, F q.2) :=
  isSigma11In_not_iff.1 (IsSigma11In.preimage_snd (isSigma11In_not_iff.2 hP) hF)

/-- `Δ¹₁(z)` pointsets are closed under `z`-computable Type-2 substitution in the Baire
coordinate. -/
theorem IsDelta11In.preimage_snd (hP : IsDelta11In z P) {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2ComputableIn z F) :
    IsDelta11In z fun q : α × (ℕ → ℕ) => P (q.1, F q.2) :=
  isDelta11In_iff.2
    ⟨(isDelta11In_iff.1 hP).1.preimage_snd hF, (isDelta11In_iff.1 hP).2.preimage_snd hF⟩

/-- `Σ¹₁(z)` pointsets are closed under combined `z`-computable and Type-2 `z`-computable
substitution. -/
theorem IsSigma11In.preimage (hP : IsSigma11In z P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : ComputableIn {(z : ℕ →. ℕ)} f) (hF : Type2ComputableIn z F) :
    IsSigma11In z fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  (hP.preimage_fst hf).preimage_snd hF

/-- `Π¹₁(z)` pointsets are closed under combined `z`-computable and Type-2 `z`-computable
substitution. -/
theorem IsPi11In.preimage (hP : IsPi11In z P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : ComputableIn {(z : ℕ →. ℕ)} f) (hF : Type2ComputableIn z F) :
    IsPi11In z fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  (hP.preimage_fst hf).preimage_snd hF

/-- `Δ¹₁(z)` pointsets are closed under combined `z`-computable and Type-2 `z`-computable
substitution. -/
theorem IsDelta11In.preimage (hP : IsDelta11In z P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : ComputableIn {(z : ℕ →. ℕ)} f) (hF : Type2ComputableIn z F) :
    IsDelta11In z fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  isDelta11In_iff.2
    ⟨(isDelta11In_iff.1 hP).1.preimage hf hF, (isDelta11In_iff.1 hP).2.preimage hf hF⟩

/-- `Σ¹₁` pointsets are closed under computable substitution in the discrete coordinate. -/
theorem IsSigma11.preimage_fst (hP : IsSigma11 P) {f : β → α} (hf : Computable f) :
    IsSigma11 fun q : β × (ℕ → ℕ) => P (f q.1, q.2) :=
  (Computable.const 0).analyticalPointset_isSigma11In_iff.1
    (((Computable.const 0).analyticalPointset_isSigma11In_iff.2 hP).preimage_fst hf.computableIn)

/-- `Π¹₁` pointsets are closed under computable substitution in the discrete coordinate. -/
theorem IsPi11.preimage_fst (hP : IsPi11 P) {f : β → α} (hf : Computable f) :
    IsPi11 fun q : β × (ℕ → ℕ) => P (f q.1, q.2) :=
  isSigma11_not_iff.1 (IsSigma11.preimage_fst (isSigma11_not_iff.2 hP) hf)

/-- `Δ¹₁` pointsets are closed under computable substitution in the discrete coordinate. -/
theorem IsDelta11.preimage_fst (hP : IsDelta11 P) {f : β → α} (hf : Computable f) :
    IsDelta11 fun q : β × (ℕ → ℕ) => P (f q.1, q.2) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.preimage_fst hf, (isDelta11_iff.1 hP).2.preimage_fst hf⟩

/-- `Σ¹₁` pointsets are closed under Type-2 computable substitution in the Baire coordinate. -/
theorem IsSigma11.preimage_snd (hP : IsSigma11 P) {F : (ℕ → ℕ) → ℕ → ℕ} (hF : Type2Computable F) :
    IsSigma11 fun q : α × (ℕ → ℕ) => P (q.1, F q.2) :=
  (Computable.const 0).analyticalPointset_isSigma11In_iff.1
    (((Computable.const 0).analyticalPointset_isSigma11In_iff.2 hP).preimage_snd
      (hF.type2ComputableIn _))

/-- `Π¹₁` pointsets are closed under Type-2 computable substitution in the Baire coordinate. -/
theorem IsPi11.preimage_snd (hP : IsPi11 P) {F : (ℕ → ℕ) → ℕ → ℕ} (hF : Type2Computable F) :
    IsPi11 fun q : α × (ℕ → ℕ) => P (q.1, F q.2) :=
  isSigma11_not_iff.1 (IsSigma11.preimage_snd (isSigma11_not_iff.2 hP) hF)

/-- `Δ¹₁` pointsets are closed under Type-2 computable substitution in the Baire coordinate. -/
theorem IsDelta11.preimage_snd (hP : IsDelta11 P) {F : (ℕ → ℕ) → ℕ → ℕ} (hF : Type2Computable F) :
    IsDelta11 fun q : α × (ℕ → ℕ) => P (q.1, F q.2) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.preimage_snd hF, (isDelta11_iff.1 hP).2.preimage_snd hF⟩

/-- `Σ¹₁` pointsets are closed under combined computable and Type-2 computable substitution. -/
theorem IsSigma11.preimage (hP : IsSigma11 P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : Computable f) (hF : Type2Computable F) :
    IsSigma11 fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  (hP.preimage_fst hf).preimage_snd hF

/-- `Π¹₁` pointsets are closed under combined computable and Type-2 computable substitution. -/
theorem IsPi11.preimage (hP : IsPi11 P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : Computable f) (hF : Type2Computable F) :
    IsPi11 fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  (hP.preimage_fst hf).preimage_snd hF

/-- `Δ¹₁` pointsets are closed under combined computable and Type-2 computable substitution. -/
theorem IsDelta11.preimage (hP : IsDelta11 P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : Computable f) (hF : Type2Computable F) :
    IsDelta11 fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.preimage hf hF, (isDelta11_iff.1 hP).2.preimage hf hF⟩

end Substitution

/-! ### Boolean closure of analytical pointsets -/

section BooleanClosure

variable {α : Type*} [Primcodable α] {z : ℕ → ℕ} {P Q : α × (ℕ → ℕ) → Prop}

/-- The constant-false pointset is `Σ¹₁`. -/
@[simp]
theorem isSigma11_false : IsSigma11 fun _ : α × (ℕ → ℕ) => False :=
  isSigma11_iff.2 ⟨.zero, fun _ _ => by simp⟩

/-- The constant-true pointset is `Σ¹₁`. -/
@[simp]
theorem isSigma11_true : IsSigma11 fun _ : α × (ℕ → ℕ) => True := by
  obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec Nat.Partrec.none
  exact isSigma11_iff.2 ⟨c, fun _ _ => by simp [hc]⟩

/-- `Σ¹₁` pointsets are closed under finite conjunction. -/
theorem IsSigma11.and (hP : IsSigma11 P) (hQ : IsSigma11 Q) :
    IsSigma11 fun q => P q ∧ Q q := by
  obtain ⟨c₁, hc₁⟩ := isSigma11_iff.1 hP
  obtain ⟨c₂, hc₂⟩ := isSigma11_iff.1 hQ
  obtain ⟨c₁', hc₁'⟩ := c₁.exists_subst_pullback Primrec.nat_double.rightAddr.to_comp
  obtain ⟨c₂', hc₂'⟩ := c₂.exists_subst_pullback Primrec.nat_double_succ.rightAddr.to_comp
  refine isSigma11_iff.2 ⟨Code.union c₁' c₂', fun a y => ?_⟩
  have hdom : ∀ x : ℕ → ℕ,
      (Code.eval (join y x : ℕ →. ℕ) (Code.union c₁' c₂') (encode a)).Dom ↔
        (Code.eval (join y x : ℕ →. ℕ) c₁' (encode a)).Dom ∨
          (Code.eval (join y x : ℕ →. ℕ) c₂' (encode a)).Dom := fun x => by
    simpa [PFun.Dom] using Set.ext_iff.1 (Code.dom_eval_union (join y x) c₁' c₂') (encode a)
  rw [hc₁ a y, hc₂ a y]
  constructor
  · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    refine ⟨join x₁ x₂, ?_⟩
    rw [hdom, not_or, hc₁', hc₂', join_comp_rightAddr, join_comp_rightAddr]
    have he : join x₁ x₂ ∘ (fun k => 2 * k) = x₁ := funext fun k => join_two_mul x₁ x₂ k
    have ho : join x₁ x₂ ∘ (fun k => 2 * k + 1) = x₂ := funext fun k => join_two_mul_add_one x₁ x₂ k
    rw [he, ho]
    exact ⟨hx₁, hx₂⟩
  · rintro ⟨x, hx⟩
    rw [hdom, not_or, hc₁', hc₂', join_comp_rightAddr, join_comp_rightAddr] at hx
    exact ⟨⟨fun k => x (2 * k), hx.1⟩, ⟨fun k => x (2 * k + 1), hx.2⟩⟩

/-- `Σ¹₁` pointsets are closed under finite disjunction. -/
theorem IsSigma11.or (hP : IsSigma11 P) (hQ : IsSigma11 Q) :
    IsSigma11 fun q => P q ∨ Q q := by
  obtain ⟨c₁, hc₁⟩ := isSigma11_iff.1 hP
  obtain ⟨c₂, hc₂⟩ := isSigma11_iff.1 hQ
  refine isSigma11_iff.2 ⟨Code.pair c₁ c₂, fun a y => ?_⟩
  rw [hc₁ a y, hc₂ a y, ← exists_or]
  refine exists_congr fun x => ?_
  have hdom : (Code.eval (join y x : ℕ →. ℕ) (Code.pair c₁ c₂) (encode a)).Dom ↔
      (Code.eval (join y x : ℕ →. ℕ) c₁ (encode a)).Dom ∧
        (Code.eval (join y x : ℕ →. ℕ) c₂ (encode a)).Dom := by
    simpa [PFun.Dom] using
      Set.ext_iff.1 (Code.dom_eval_pair (join y x : ℕ →. ℕ) c₁ c₂) (encode a)
  rw [hdom, not_and_or]

/-- `Π¹₁` pointsets are closed under finite conjunction. -/
theorem IsPi11.and (hP : IsPi11 P) (hQ : IsPi11 Q) : IsPi11 fun q => P q ∧ Q q :=
  isSigma11_not_iff.1
    ((IsSigma11.or (isSigma11_not_iff.2 hP) (isSigma11_not_iff.2 hQ)).of_eq
      fun _ => not_and_or.symm)

/-- `Π¹₁` pointsets are closed under finite disjunction. -/
theorem IsPi11.or (hP : IsPi11 P) (hQ : IsPi11 Q) : IsPi11 fun q => P q ∨ Q q :=
  isSigma11_not_iff.1
    ((IsSigma11.and (isSigma11_not_iff.2 hP) (isSigma11_not_iff.2 hQ)).of_eq
      fun _ => not_or.symm)

/-- `Δ¹₁` pointsets are closed under finite conjunction. -/
theorem IsDelta11.and (hP : IsDelta11 P) (hQ : IsDelta11 Q) : IsDelta11 fun q => P q ∧ Q q :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.and (isDelta11_iff.1 hQ).1,
    (isDelta11_iff.1 hP).2.and (isDelta11_iff.1 hQ).2⟩

/-- `Δ¹₁` pointsets are closed under finite disjunction. -/
theorem IsDelta11.or (hP : IsDelta11 P) (hQ : IsDelta11 Q) : IsDelta11 fun q => P q ∨ Q q :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.or (isDelta11_iff.1 hQ).1,
    (isDelta11_iff.1 hP).2.or (isDelta11_iff.1 hQ).2⟩

/-- `Σ¹₁(z)` pointsets are closed under finite conjunction. -/
theorem IsSigma11In.and (hP : IsSigma11In z P) (hQ : IsSigma11In z Q) :
    IsSigma11In z fun q => P q ∧ Q q := by
  obtain ⟨P', hP', hPP'⟩ := isSigma11In_iff_exists_isSigma11.1 hP
  obtain ⟨Q', hQ', hQQ'⟩ := isSigma11In_iff_exists_isSigma11.1 hQ
  exact isSigma11In_iff_exists_isSigma11.2
    ⟨fun q => P' q ∧ Q' q, hP'.and hQ', fun a y => and_congr (hPP' a y) (hQQ' a y)⟩

/-- `Σ¹₁(z)` pointsets are closed under finite disjunction. -/
theorem IsSigma11In.or (hP : IsSigma11In z P) (hQ : IsSigma11In z Q) :
    IsSigma11In z fun q => P q ∨ Q q := by
  obtain ⟨P', hP', hPP'⟩ := isSigma11In_iff_exists_isSigma11.1 hP
  obtain ⟨Q', hQ', hQQ'⟩ := isSigma11In_iff_exists_isSigma11.1 hQ
  exact isSigma11In_iff_exists_isSigma11.2
    ⟨fun q => P' q ∨ Q' q, hP'.or hQ', fun a y => or_congr (hPP' a y) (hQQ' a y)⟩

/-- `Π¹₁(z)` pointsets are closed under finite conjunction. -/
theorem IsPi11In.and (hP : IsPi11In z P) (hQ : IsPi11In z Q) :
    IsPi11In z fun q => P q ∧ Q q :=
  isSigma11In_not_iff.1
    ((IsSigma11In.or (isSigma11In_not_iff.2 hP) (isSigma11In_not_iff.2 hQ)).of_eq
      fun _ => not_and_or.symm)

/-- `Π¹₁(z)` pointsets are closed under finite disjunction. -/
theorem IsPi11In.or (hP : IsPi11In z P) (hQ : IsPi11In z Q) :
    IsPi11In z fun q => P q ∨ Q q :=
  isSigma11In_not_iff.1
    ((IsSigma11In.and (isSigma11In_not_iff.2 hP) (isSigma11In_not_iff.2 hQ)).of_eq
      fun _ => not_or.symm)

/-- `Δ¹₁(z)` pointsets are closed under finite conjunction. -/
theorem IsDelta11In.and (hP : IsDelta11In z P) (hQ : IsDelta11In z Q) :
    IsDelta11In z fun q => P q ∧ Q q :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hP).1.and (isDelta11In_iff.1 hQ).1,
    (isDelta11In_iff.1 hP).2.and (isDelta11In_iff.1 hQ).2⟩

/-- `Δ¹₁(z)` pointsets are closed under finite disjunction. -/
theorem IsDelta11In.or (hP : IsDelta11In z P) (hQ : IsDelta11In z Q) :
    IsDelta11In z fun q => P q ∨ Q q :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hP).1.or (isDelta11In_iff.1 hQ).1,
    (isDelta11In_iff.1 hP).2.or (isDelta11In_iff.1 hQ).2⟩

end BooleanClosure

/-! ### Closure under number and Baire-space quantifiers -/

section Quantifiers

variable {α β : Type*} [Primcodable α] [Primcodable β] {z : ℕ → ℕ}

/-- `Σ¹₁` pointsets are closed under existential quantification over `ℕ`. -/
theorem IsSigma11.exists_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    IsSigma11 fun q : α × (ℕ → ℕ) => ∃ k : ℕ, P ((q.1, k), q.2) := by
  obtain ⟨c, hc⟩ := isSigma11_iff.1 hP
  obtain ⟨c', hc'⟩ := c.exists_subst_pullback Computable.succ.rightAddr
  let c'' : Code := Code.comp c' (Code.pair (Code.pair .left .right) (Code.oracle.fixInput 1))
  refine isSigma11_iff.2 ⟨c'', fun a y => ?_⟩
  have heval : ∀ x : ℕ → ℕ,
      Code.eval (join y x : ℕ →. ℕ) c'' (encode a) =
        Code.eval (join y (fun i => x (i + 1)) : ℕ →. ℕ) c (encode (a, x 0)) := fun x => by
    have hq : x 0 ∈ Code.eval (join y x : ℕ →. ℕ) (Code.oracle.fixInput 1) (encode a) := by
      rw [Code.eval_fixInput, Code.eval_oracle, PFun.coe_val]
      exact Part.mem_some_iff.2 (join_two_mul_add_one y x 0).symm
    dsimp only [c'']
    rw [Code.eval_comp_pair (a := encode a) (b := x 0) (by simp) hq, hc',
      join_comp_rightAddr, Encodable.encode_prod_val]
    rfl
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨x, hx⟩ := (hc (a, k) y).1 hk
    let w : ℕ → ℕ := Stream'.cons k x
    refine ⟨w, ?_⟩
    rw [heval w]
    have h0 : w 0 = k := Stream'.get_zero_cons k x
    have ht : (fun i => w (i + 1)) = x := funext fun i => Stream'.get_succ_cons i x k
    rwa [h0, ht]
  · rintro ⟨x, hx⟩
    exact ⟨x 0, (hc (a, x 0) y).2 ⟨fun i => x (i + 1), by rwa [heval] at hx⟩⟩

/-- `Σ¹₁` pointsets are closed under universal quantification over `ℕ`. -/
theorem IsSigma11.forall_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    IsSigma11 fun q : α × (ℕ → ℕ) => ∀ k : ℕ, P ((q.1, k), q.2) := by
  obtain ⟨c, hc⟩ := isSigma11_iff.1 hP
  obtain ⟨d, hd⟩ := exists_code_unstack c
  refine isSigma11_iff.2 ⟨d, fun a y => ?_⟩
  constructor
  · intro hall
    have hchoose : ∀ k,
        ∃ x : ℕ → ℕ, ¬ (Code.eval (join y x : ℕ →. ℕ) c (Nat.pair (encode a) k)).Dom :=
      fun k => by simpa [Encodable.encode_prod_val] using (hc (a, k) y).1 (hall k)
    choose X hX using hchoose
    refine ⟨fun m => X m.unpair.1 m.unpair.2, ?_⟩
    rw [hd y _ (encode a), not_exists]
    intro k
    simpa using hX k
  · rintro ⟨x, hx⟩ k
    rw [hd y x (encode a), not_exists] at hx
    exact (hc (a, k) y).2 ⟨fun i => x (Nat.pair k i), by
      simpa [Encodable.encode_prod_val] using hx k⟩

/-- `Π¹₁` pointsets are closed under existential quantification over `ℕ`. -/
theorem IsPi11.exists_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsPi11 P) :
    IsPi11 fun q : α × (ℕ → ℕ) => ∃ k : ℕ, P ((q.1, k), q.2) :=
  isSigma11_not_iff.1 ((IsSigma11.forall_nat (isSigma11_not_iff.2 hP)).of_eq fun _ => by simp)

/-- `Π¹₁` pointsets are closed under universal quantification over `ℕ`. -/
theorem IsPi11.forall_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsPi11 P) :
    IsPi11 fun q : α × (ℕ → ℕ) => ∀ k : ℕ, P ((q.1, k), q.2) :=
  isSigma11_not_iff.1 ((IsSigma11.exists_nat (isSigma11_not_iff.2 hP)).of_eq fun _ => by simp)

/-- `Δ¹₁` pointsets are closed under existential quantification over `ℕ`. -/
theorem IsDelta11.exists_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsDelta11 P) :
    IsDelta11 fun q : α × (ℕ → ℕ) => ∃ k : ℕ, P ((q.1, k), q.2) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.exists_nat, (isDelta11_iff.1 hP).2.exists_nat⟩

/-- `Δ¹₁` pointsets are closed under universal quantification over `ℕ`. -/
theorem IsDelta11.forall_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsDelta11 P) :
    IsDelta11 fun q : α × (ℕ → ℕ) => ∀ k : ℕ, P ((q.1, k), q.2) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.forall_nat, (isDelta11_iff.1 hP).2.forall_nat⟩

/-- `Σ¹₁` pointsets are closed under existential quantification over any `Primcodable` type. -/
theorem IsSigma11.exists_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    IsSigma11 fun q : α × (ℕ → ℕ) => ∃ b : β, P ((q.1, b), q.2) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact isSigma11_false.of_eq fun _ => by simp [IsEmpty.exists_iff]
  · obtain ⟨b₀⟩ := hβ
    have hf : Computable fun p : α × ℕ => (p.1, (decode (α := β) p.2).getD b₀) :=
      Computable.fst.pair
        ((Computable.decode.comp Computable.snd).option_getD (Computable.const b₀))
    exact (IsSigma11.exists_nat (hP.preimage_fst hf)).of_eq fun q =>
      ((Encodable.surjective_decode_getD β b₀).exists (p := fun b => P ((q.1, b), q.2))).symm

/-- `Σ¹₁` pointsets are closed under universal quantification over any `Primcodable` type. -/
theorem IsSigma11.forall_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    IsSigma11 fun q : α × (ℕ → ℕ) => ∀ b : β, P ((q.1, b), q.2) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact isSigma11_true.of_eq fun _ => by simp [IsEmpty.forall_iff]
  · obtain ⟨b₀⟩ := hβ
    have hf : Computable fun p : α × ℕ => (p.1, (decode (α := β) p.2).getD b₀) :=
      Computable.fst.pair
        ((Computable.decode.comp Computable.snd).option_getD (Computable.const b₀))
    exact (IsSigma11.forall_nat (hP.preimage_fst hf)).of_eq fun q =>
      ((Encodable.surjective_decode_getD β b₀).forall (p := fun b => P ((q.1, b), q.2))).symm

/-- `Π¹₁` pointsets are closed under existential quantification over any `Primcodable` type. -/
theorem IsPi11.exists_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsPi11 P) :
    IsPi11 fun q : α × (ℕ → ℕ) => ∃ b : β, P ((q.1, b), q.2) :=
  isSigma11_not_iff.1
    ((IsSigma11.forall_primcodable (isSigma11_not_iff.2 hP)).of_eq fun _ => by simp)

/-- `Π¹₁` pointsets are closed under universal quantification over any `Primcodable` type. -/
theorem IsPi11.forall_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsPi11 P) :
    IsPi11 fun q : α × (ℕ → ℕ) => ∀ b : β, P ((q.1, b), q.2) :=
  isSigma11_not_iff.1
    ((IsSigma11.exists_primcodable (isSigma11_not_iff.2 hP)).of_eq fun _ => by simp)

/-- `Δ¹₁` pointsets are closed under existential quantification over any `Primcodable` type. -/
theorem IsDelta11.exists_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsDelta11 P) :
    IsDelta11 fun q : α × (ℕ → ℕ) => ∃ b : β, P ((q.1, b), q.2) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.exists_primcodable,
    (isDelta11_iff.1 hP).2.exists_primcodable⟩

/-- `Δ¹₁` pointsets are closed under universal quantification over any `Primcodable` type. -/
theorem IsDelta11.forall_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsDelta11 P) :
    IsDelta11 fun q : α × (ℕ → ℕ) => ∀ b : β, P ((q.1, b), q.2) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.forall_primcodable,
    (isDelta11_iff.1 hP).2.forall_primcodable⟩

/-- `Σ¹₁(z)` pointsets are closed under existential quantification over any `Primcodable` type. -/
theorem IsSigma11In.exists_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsSigma11In z P) :
    IsSigma11In z fun q : α × (ℕ → ℕ) => ∃ b : β, P ((q.1, b), q.2) := by
  obtain ⟨Q, hQ, hPQ⟩ := isSigma11In_iff_exists_isSigma11.1 hP
  exact isSigma11In_iff_exists_isSigma11.2
    ⟨_, hQ.exists_primcodable, fun a y => exists_congr fun b => hPQ (a, b) y⟩

/-- `Σ¹₁(z)` pointsets are closed under universal quantification over any `Primcodable` type. -/
theorem IsSigma11In.forall_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsSigma11In z P) :
    IsSigma11In z fun q : α × (ℕ → ℕ) => ∀ b : β, P ((q.1, b), q.2) := by
  obtain ⟨Q, hQ, hPQ⟩ := isSigma11In_iff_exists_isSigma11.1 hP
  exact isSigma11In_iff_exists_isSigma11.2
    ⟨_, hQ.forall_primcodable, fun a y => forall_congr' fun b => hPQ (a, b) y⟩

/-- `Π¹₁(z)` pointsets are closed under existential quantification over any `Primcodable` type. -/
theorem IsPi11In.exists_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsPi11In z P) :
    IsPi11In z fun q : α × (ℕ → ℕ) => ∃ b : β, P ((q.1, b), q.2) :=
  isSigma11In_not_iff.1
    ((IsSigma11In.forall_primcodable (isSigma11In_not_iff.2 hP)).of_eq fun _ => by simp)

/-- `Π¹₁(z)` pointsets are closed under universal quantification over any `Primcodable` type. -/
theorem IsPi11In.forall_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsPi11In z P) :
    IsPi11In z fun q : α × (ℕ → ℕ) => ∀ b : β, P ((q.1, b), q.2) :=
  isSigma11In_not_iff.1
    ((IsSigma11In.exists_primcodable (isSigma11In_not_iff.2 hP)).of_eq fun _ => by simp)

/-- `Δ¹₁(z)` pointsets are closed under existential quantification over any `Primcodable` type. -/
theorem IsDelta11In.exists_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsDelta11In z P) :
    IsDelta11In z fun q : α × (ℕ → ℕ) => ∃ b : β, P ((q.1, b), q.2) :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hP).1.exists_primcodable,
    (isDelta11In_iff.1 hP).2.exists_primcodable⟩

/-- `Δ¹₁(z)` pointsets are closed under universal quantification over any `Primcodable` type. -/
theorem IsDelta11In.forall_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsDelta11In z P) :
    IsDelta11In z fun q : α × (ℕ → ℕ) => ∀ b : β, P ((q.1, b), q.2) :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hP).1.forall_primcodable,
    (isDelta11In_iff.1 hP).2.forall_primcodable⟩

/-- `Σ¹₁(z)` pointsets are closed under existential quantification over `ℕ`. -/
theorem IsSigma11In.exists_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsSigma11In z P) :
    IsSigma11In z fun q : α × (ℕ → ℕ) => ∃ k : ℕ, P ((q.1, k), q.2) :=
  hP.exists_primcodable

/-- `Σ¹₁(z)` pointsets are closed under universal quantification over `ℕ`. -/
theorem IsSigma11In.forall_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsSigma11In z P) :
    IsSigma11In z fun q : α × (ℕ → ℕ) => ∀ k : ℕ, P ((q.1, k), q.2) :=
  hP.forall_primcodable

/-- `Π¹₁(z)` pointsets are closed under existential quantification over `ℕ`. -/
theorem IsPi11In.exists_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsPi11In z P) :
    IsPi11In z fun q : α × (ℕ → ℕ) => ∃ k : ℕ, P ((q.1, k), q.2) :=
  hP.exists_primcodable

/-- `Π¹₁(z)` pointsets are closed under universal quantification over `ℕ`. -/
theorem IsPi11In.forall_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsPi11In z P) :
    IsPi11In z fun q : α × (ℕ → ℕ) => ∀ k : ℕ, P ((q.1, k), q.2) :=
  hP.forall_primcodable

/-- `Δ¹₁(z)` pointsets are closed under existential quantification over `ℕ`. -/
theorem IsDelta11In.exists_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsDelta11In z P) :
    IsDelta11In z fun q : α × (ℕ → ℕ) => ∃ k : ℕ, P ((q.1, k), q.2) :=
  hP.exists_primcodable

/-- `Δ¹₁(z)` pointsets are closed under universal quantification over `ℕ`. -/
theorem IsDelta11In.forall_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsDelta11In z P) :
    IsDelta11In z fun q : α × (ℕ → ℕ) => ∀ k : ℕ, P ((q.1, k), q.2) :=
  hP.forall_primcodable

/-- `Σ¹₁(z)` pointsets are closed under existential quantification over Baire space. -/
theorem IsSigma11In.exists_baire {P : α × (ℕ → ℕ) → Prop} (hP : IsSigma11In z P) :
    IsSigma11In z fun q : α × (ℕ → ℕ) => ∃ w : ℕ → ℕ, P (q.1, join q.2 w) := by
  rw [isSigma11In_iff_join_right] at hP ⊢
  obtain ⟨c, hc⟩ := hP
  obtain ⟨c', hc'⟩ := c.exists_subst_pullback primrec_reassocRightAddr.rightAddr.to_comp
  refine ⟨c', fun a y => ?_⟩
  have hcomp : ∀ w x, join z (join y (join w x)) ∘ rightAddr reassocRightAddr =
      join z (join (join y w) x) := fun w x => by
    rw [join_comp_rightAddr, join_comp_reassocRightAddr]
  have heq :
      (∃ w x : ℕ → ℕ, ¬ (Code.eval (join z (join (join y w) x) : ℕ →. ℕ) c (encode a)).Dom) ↔
        ∃ v : ℕ → ℕ, ¬ (Code.eval (join z (join y v) : ℕ →. ℕ) c' (encode a)).Dom := by
    have hstep : ∀ w x : ℕ → ℕ,
        Code.eval (join z (join (join y w) x) : ℕ →. ℕ) c (encode a) =
          Code.eval (join z (join y (join w x)) : ℕ →. ℕ) c' (encode a) := fun w x => by
      rw [hc', hcomp]
    simp only [hstep]
    exact exists_join_iff
      (P := fun v => ¬ (Code.eval (join z (join y v) : ℕ →. ℕ) c' (encode a)).Dom)
  exact (exists_congr fun w => hc a (join y w)).trans heq

/-- `Π¹₁(z)` pointsets are closed under universal quantification over Baire space. -/
theorem IsPi11In.forall_baire {P : α × (ℕ → ℕ) → Prop} (hP : IsPi11In z P) :
    IsPi11In z fun q : α × (ℕ → ℕ) => ∀ w : ℕ → ℕ, P (q.1, join q.2 w) :=
  isSigma11In_not_iff.1
    ((IsSigma11In.exists_baire (isSigma11In_not_iff.2 hP)).of_eq fun _ => by simp)

/-- Projecting a `Σ¹₁(z)` pointset along Baire space yields a discrete `Σ¹₁(z)` predicate. -/
theorem IsSigma11In.exists_baire_fst {P : α × (ℕ → ℕ) → Prop} (hP : IsSigma11In z P) :
    TauCeti.IsSigma11In z fun a : α => ∃ y : ℕ → ℕ, P (a, y) := by
  obtain ⟨c, hc⟩ := isSigma11In_iff_join_right.1 hP
  refine TauCeti.isSigma11In_iff.2 ⟨c, fun a => ?_⟩
  exact (exists_congr fun y => hc a y).trans
    (exists_join_iff (P := fun v => ¬ (Code.eval (join z v : ℕ →. ℕ) c (encode a)).Dom))

/-- Universal quantification of a `Π¹₁(z)` pointset along Baire space yields a discrete `Π¹₁(z)`
predicate. -/
theorem IsPi11In.forall_baire_fst {P : α × (ℕ → ℕ) → Prop} (hP : IsPi11In z P) :
    TauCeti.IsPi11In z fun a : α => ∀ y : ℕ → ℕ, P (a, y) :=
  TauCeti.isSigma11In_not_iff.1
    ((IsSigma11In.exists_baire_fst (isSigma11In_not_iff.2 hP)).of_eq fun _ => by simp)

/-- `Σ¹₁` pointsets are closed under existential quantification over Baire space. -/
theorem IsSigma11.exists_baire {P : α × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    IsSigma11 fun q : α × (ℕ → ℕ) => ∃ w : ℕ → ℕ, P (q.1, join q.2 w) :=
  (Computable.const 0).analyticalPointset_isSigma11In_iff.1
    ((Computable.const 0).analyticalPointset_isSigma11In_iff.2 hP).exists_baire

/-- `Π¹₁` pointsets are closed under universal quantification over Baire space. -/
theorem IsPi11.forall_baire {P : α × (ℕ → ℕ) → Prop} (hP : IsPi11 P) :
    IsPi11 fun q : α × (ℕ → ℕ) => ∀ w : ℕ → ℕ, P (q.1, join q.2 w) :=
  isSigma11_not_iff.1 ((IsSigma11.exists_baire (isSigma11_not_iff.2 hP)).of_eq fun _ => by simp)

/-- Projecting a `Σ¹₁` pointset along Baire space yields a discrete `Σ¹₁` predicate. -/
theorem IsSigma11.exists_baire_fst {P : α × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    TauCeti.IsSigma11 fun a : α => ∃ y : ℕ → ℕ, P (a, y) :=
  (Computable.const 0).isSigma11In_iff.1
    ((Computable.const 0).analyticalPointset_isSigma11In_iff.2 hP).exists_baire_fst

/-- Universal quantification of a `Π¹₁` pointset along Baire space yields a discrete `Π¹₁`
predicate. -/
theorem IsPi11.forall_baire_fst {P : α × (ℕ → ℕ) → Prop} (hP : IsPi11 P) :
    TauCeti.IsPi11 fun a : α => ∀ y : ℕ → ℕ, P (a, y) :=
  TauCeti.isSigma11_not_iff.1
    ((IsSigma11.exists_baire_fst (isSigma11_not_iff.2 hP)).of_eq fun _ => by simp)

end Quantifiers

end AnalyticalPointset

end TauCeti
