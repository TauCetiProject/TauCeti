/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Pointclass.Analytical.Basic
public import TauCeti.Computability.TypeTwo.Computable
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Computability.SingleOracle.Domain
import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Computability.SingleOracle.Universal
import TauCeti.Data.PFun.Basic

/-!
# Closure properties of analytical pointsets

This file proves the basic closure properties of the lightface and relativized analytical
pointclasses `Σ¹₁`, `Π¹₁`, and `Δ¹₁` on `α × (ℕ → ℕ)` defined in
`TauCeti.Computability.Pointclass.Analytical.Basic`:

* closure under computable substitution (discrete and Type-2);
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

/-- Address map reading `join y (fun k => x (2 * k))` inside `join y x`. -/
private def evenRightAddr (n : ℕ) : ℕ :=
  if n % 2 = 0 then n else 4 * (n / 2) + 1

/-- Address map reading `join y (fun k => x (2 * k + 1))` inside `join y x`. -/
private def oddRightAddr (n : ℕ) : ℕ :=
  if n % 2 = 0 then n else 4 * (n / 2) + 3

/-- Address map reading `join y (fun k => x (k + 1))` inside `join y x`. -/
private def tailRightAddr (n : ℕ) : ℕ :=
  if n % 2 = 0 then n else 2 * (n / 2 + 1) + 1

/-- Address map reading `join y (fun i => x (Nat.pair k i))` inside `join y x`. -/
private def unstackRightAddr (k z : ℕ) : ℕ :=
  if z % 2 = 0 then z else 2 * Nat.pair k (z / 2) + 1

private theorem join_comp_evenRightAddr (y x : ℕ → ℕ) :
    join y x ∘ evenRightAddr = join y (fun k => x (2 * k)) := by
  funext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp [evenRightAddr]
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    have h4 : 4 * k + 1 = 2 * (2 * k) + 1 := by omega
    simp [evenRightAddr, hdiv, h4]

private theorem join_comp_oddRightAddr (y x : ℕ → ℕ) :
    join y x ∘ oddRightAddr = join y (fun k => x (2 * k + 1)) := by
  funext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp [oddRightAddr]
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    have h4 : 4 * k + 3 = 2 * (2 * k + 1) + 1 := by omega
    simp [oddRightAddr, hdiv, h4]

private theorem join_comp_tailRightAddr (y x : ℕ → ℕ) :
    join y x ∘ tailRightAddr = join y (fun k => x (k + 1)) := by
  funext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp [tailRightAddr]
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    simp [tailRightAddr, hdiv]

private theorem join_comp_unstackRightAddr (y x : ℕ → ℕ) (k : ℕ) :
    join y x ∘ unstackRightAddr k = join y (fun i => x (Nat.pair k i)) := by
  funext z
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' z
  · simp [unstackRightAddr]
  · have hdiv : (2 * j + 1) / 2 = j := by omega
    simp [unstackRightAddr, hdiv]

private theorem computable_evenRightAddr : Computable evenRightAddr := by
  open Primrec in
  exact (ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0)) .id
    (nat_add.comp (nat_mul.comp (const 4) (nat_div.comp .id (const 2))) (const 1))).to_comp

private theorem computable_oddRightAddr : Computable oddRightAddr := by
  open Primrec in
  exact (ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0)) .id
    (nat_add.comp (nat_mul.comp (const 4) (nat_div.comp .id (const 2))) (const 3))).to_comp

private theorem computable_tailRightAddr : Computable tailRightAddr := by
  open Primrec in
  exact (ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0)) .id
    (nat_add.comp (nat_mul.comp (const 2) (nat_add.comp (nat_div.comp .id (const 2)) (const 1)))
      (const 1))).to_comp

private theorem primrec₂_unstackRightAddr : Primrec₂ unstackRightAddr := by
  open Primrec in
  exact (ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0)) snd
    (nat_add.comp (nat_mul.comp (const 2)
      (Primrec₂.natPair.comp fst (nat_div.comp snd (const 2)))) (const 1))).to₂

/-- A program computing `encode ∘ f` on encoded inputs `encode b`. -/
private theorem exists_code_encode_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {f : β → α} (hf : Computable f) :
    ∃ cf : Code, ∀ (O : ℕ →. ℕ) (b : β),
      Code.eval O cf (encode b) = Part.some (encode (f b)) :=
  (Code.exists_forall_eval_eq_of_partrec (Partrec.bind_decode₂_iff.1 hf.partrec)).imp
    fun _ h O b => by simp [h O]

/-- Computable decoder pairing a parameter with `(decode k).getD b₀`. -/
private theorem computable_prod_decode_getD {α β : Type*} [Primcodable α] [Primcodable β]
    (b₀ : β) :
    Computable fun p : α × ℕ => (p.1, (decode (α := β) p.2).getD b₀) :=
  Computable.fst.pair
    (Primrec.option_getD.to_comp.comp (Computable.decode.comp Computable.snd) (Computable.const b₀))

/-- A program halting on `join y x` iff for some `k`, `c` halts on `Nat.pair n k` against
`join y (fun i => x (Nat.pair k i))`. -/
private theorem exists_code_unstack (c : Code) :
    ∃ d : Code, ∀ (y x : ℕ → ℕ) (n : ℕ),
      (Code.eval (join y x : ℕ →. ℕ) d n).Dom ↔
        ∃ k, (Code.eval (join y (fun i => x (Nat.pair k i)) : ℕ →. ℕ) c (Nat.pair n k)).Dom := by
  obtain ⟨cu, hcu⟩ := Code.exists_code_of_computable₂ primrec₂_unstackRightAddr.to_comp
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
        Part.some (unstackRightAddr k z) := by
      rw [Code.eval_curry]
      simpa using hcu (join y x : ℕ →. ℕ) k z
    rw [Code.eval_comp_oracle hcur, PFun.coe_val, PFun.coe_val]
    exact congrArg Part.some (congrFun (join_comp_unstackRightAddr y x k) z)
  have heval : Code.eval (join y x : ℕ →. ℕ) (Code.comp Code.universal cg) (Nat.pair n k) =
      Code.eval (join y (fun i => x (Nat.pair k i)) : ℕ →. ℕ) c (Nat.pair n k) := by
    rw [Code.eval_comp, hcg, PFun.some_bind]
    simp only [g, Nat.unpair_pair]
    rw [Code.eval_universal, Denumerable.ofNat_encode]
    change Code.eval (join y x : ℕ →. ℕ) (c.subst (.comp .oracle (cu.curry k))) (Nat.pair n k) = _
    rw [Code.eval_subst, hquery]
  rw [heval]

namespace AnalyticalPointset

/-! ### Closure of analytical pointsets under substitution -/

section Substitution

variable {α β : Type*} [Primcodable α] [Primcodable β] {z : ℕ → ℕ}
  {P Q : α × (ℕ → ℕ) → Prop}

/-- `Σ¹₁` pointsets are closed under computable substitution in the discrete coordinate. -/
theorem IsSigma11.preimage_fst (hP : IsSigma11 P) {f : β → α} (hf : Computable f) :
    IsSigma11 fun q : β × (ℕ → ℕ) => P (f q.1, q.2) := by
  obtain ⟨c, hc⟩ := isSigma11_iff.1 hP
  obtain ⟨cf, hcf⟩ := exists_code_encode_comp hf
  refine isSigma11_iff.2 ⟨Code.comp c cf, fun b y => (hc (f b) y).trans (exists_congr fun x => ?_)⟩
  rw [Code.eval_comp, hcf _ b, PFun.some_bind]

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
    IsSigma11 fun q : α × (ℕ → ℕ) => P (q.1, F q.2) := by
  obtain ⟨c, hc⟩ := isSigma11_iff.1 hP
  obtain ⟨eF, heF⟩ := type2Computable_iff.1 hF
  obtain ⟨evenQ, heven⟩ := AnalyticalInternal.exists_code_eval_join_left
  obtain ⟨oddQ, hodd⟩ := AnalyticalInternal.exists_code_eval_join_right
  obtain ⟨J, -, hJ⟩ := Code.exists_parityJoin
  refine isSigma11_iff.2
    ⟨c.subst (J (eF.subst evenQ) oddQ), fun a y => (hc a (F y)).trans (exists_congr fun x => ?_)⟩
  have hq : Code.eval (join y x : ℕ →. ℕ) (J (eF.subst evenQ) oddQ) =
      (join (F y) x : ℕ →. ℕ) := funext fun n => by
    have h1 : Code.eval (join y x : ℕ →. ℕ) (eF.subst evenQ) (n / 2) = Part.some (F y (n / 2)) := by
      rw [Code.eval_subst, heven, heF y (n / 2)]
    rw [hJ n h1 (congrFun (hodd y x) (n / 2)), PFun.coe_val, join_apply]
  rw [Code.eval_subst, hq]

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

/-- `Σ¹₁(z)` pointsets are closed under computable substitution in the discrete coordinate. -/
theorem IsSigma11In.preimage_fst (hP : IsSigma11In z P) {f : β → α} (hf : Computable f) :
    IsSigma11In z fun q : β × (ℕ → ℕ) => P (f q.1, q.2) := by
  obtain ⟨R, hR, hPR⟩ := isSigma11In_iff_exists_isSigma11.1 hP
  exact isSigma11In_iff_exists_isSigma11.2
    ⟨_, hR.preimage_fst hf, fun b y => hPR (f b) y⟩

/-- `Π¹₁(z)` pointsets are closed under computable substitution in the discrete coordinate. -/
theorem IsPi11In.preimage_fst (hP : IsPi11In z P) {f : β → α} (hf : Computable f) :
    IsPi11In z fun q : β × (ℕ → ℕ) => P (f q.1, q.2) :=
  isSigma11In_not_iff.1 (IsSigma11In.preimage_fst (isSigma11In_not_iff.2 hP) hf)

/-- `Δ¹₁(z)` pointsets are closed under computable substitution in the discrete coordinate. -/
theorem IsDelta11In.preimage_fst (hP : IsDelta11In z P) {f : β → α} (hf : Computable f) :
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
  obtain ⟨evenQ, heven⟩ := AnalyticalInternal.exists_code_eval_join_left
  obtain ⟨oddQ, hodd⟩ := AnalyticalInternal.exists_code_eval_join_right
  obtain ⟨J, -, hJ⟩ := Code.exists_parityJoin
  let G : Code := J (J (evenQ.subst evenQ) (eF.subst evenQ)) oddQ
  refine isSigma11In_iff.2 ⟨c.subst G, fun a y => (hc a (F y)).trans (exists_congr fun x => ?_)⟩
  have hinner : ∀ k, Code.eval (join (join z y) x : ℕ →. ℕ)
      (J (evenQ.subst evenQ) (eF.subst evenQ)) k = Part.some (join z (F y) k) := fun k => by
    have h1 : Code.eval (join (join z y) x : ℕ →. ℕ) (evenQ.subst evenQ) (k / 2) =
        Part.some (z (k / 2)) := by
      rw [Code.eval_subst, heven, heven]
      rfl
    have h2 : Code.eval (join (join z y) x : ℕ →. ℕ) (eF.subst evenQ) (k / 2) =
        Part.some (F y (k / 2)) := by
      rw [Code.eval_subst, heven, computesIn_iff.1 heF y (k / 2)]
    rw [hJ k h1 h2, join_apply]
  have houter : Code.eval (join (join z y) x : ℕ →. ℕ) G =
      (join (join z (F y)) x : ℕ →. ℕ) := funext fun n => by
    rw [hJ n (hinner (n / 2)) (congrFun (hodd (join z y) x) (n / 2)), PFun.coe_val, ← join_apply]
  rw [Code.eval_subst, houter]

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

/-- `Σ¹₁(z)` pointsets are closed under combined computable and `z`-computable substitution. -/
theorem IsSigma11In.preimage (hP : IsSigma11In z P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : Computable f) (hF : Type2ComputableIn z F) :
    IsSigma11In z fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  (hP.preimage_fst hf).preimage_snd hF

/-- `Π¹₁(z)` pointsets are closed under combined computable and `z`-computable substitution. -/
theorem IsPi11In.preimage (hP : IsPi11In z P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : Computable f) (hF : Type2ComputableIn z F) :
    IsPi11In z fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  (hP.preimage_fst hf).preimage_snd hF

/-- `Δ¹₁(z)` pointsets are closed under combined computable and `z`-computable substitution. -/
theorem IsDelta11In.preimage (hP : IsDelta11In z P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : Computable f) (hF : Type2ComputableIn z F) :
    IsDelta11In z fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  isDelta11In_iff.2
    ⟨(isDelta11In_iff.1 hP).1.preimage hf hF, (isDelta11In_iff.1 hP).2.preimage hf hF⟩

end Substitution

/-! ### Boolean closure of analytical pointsets -/

section BooleanClosure

variable {α : Type*} [Primcodable α] {z : ℕ → ℕ} {P Q : α × (ℕ → ℕ) → Prop}

/-- The constant-false pointset is `Σ¹₁`. -/
theorem isSigma11_false : IsSigma11 fun _ : α × (ℕ → ℕ) => False :=
  isSigma11_iff.2 ⟨.zero, fun _ _ => by simp⟩

/-- The constant-true pointset is `Σ¹₁`. -/
theorem isSigma11_true : IsSigma11 fun _ : α × (ℕ → ℕ) => True := by
  obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec Nat.Partrec.none
  exact isSigma11_iff.2 ⟨c, fun _ _ => by simp [hc]⟩

/-- `Σ¹₁` pointsets are closed under finite conjunction. -/
theorem IsSigma11.and (hP : IsSigma11 P) (hQ : IsSigma11 Q) :
    IsSigma11 fun q => P q ∧ Q q := by
  obtain ⟨c₁, hc₁⟩ := isSigma11_iff.1 hP
  obtain ⟨c₂, hc₂⟩ := isSigma11_iff.1 hQ
  obtain ⟨c₁', hc₁'⟩ := AnalyticalInternal.exists_code_subst_pullback computable_evenRightAddr c₁
  obtain ⟨c₂', hc₂'⟩ := AnalyticalInternal.exists_code_subst_pullback computable_oddRightAddr c₂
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
    rw [hdom, not_or, hc₁', hc₂', join_comp_evenRightAddr, join_comp_oddRightAddr]
    have he : (fun k => join x₁ x₂ (2 * k)) = x₁ := funext fun k => join_two_mul x₁ x₂ k
    have ho : (fun k => join x₁ x₂ (2 * k + 1)) = x₂ := funext fun k => join_two_mul_add_one x₁ x₂ k
    rw [he, ho]
    exact ⟨hx₁, hx₂⟩
  · rintro ⟨x, hx⟩
    rw [hdom, not_or, hc₁', hc₂', join_comp_evenRightAddr, join_comp_oddRightAddr] at hx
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
  obtain ⟨c', hc'⟩ := AnalyticalInternal.exists_code_subst_pullback computable_tailRightAddr c
  let c'' : Code := Code.comp c' (Code.pair (Code.pair .left .right)
    (.comp .oracle (.comp .succ .zero)))
  refine isSigma11_iff.2 ⟨c'', fun a y => ?_⟩
  have h1 : 0 + 1 = 2 * 0 + 1 := rfl
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨x, hx⟩ := (hc (a, k) y).1 hk
    refine ⟨fun i => match i with | 0 => k | i + 1 => x i, ?_⟩
    dsimp only [c'']
    rw [Code.eval_comp_pair (a := encode a) (b := k)
      (by simp) (by
        rw [Code.eval_comp, Code.eval_comp, Code.eval_zero, PFun.some_bind, Code.eval_succ,
          PFun.some_bind, Code.eval_oracle, PFun.coe_val, h1, join_two_mul_add_one]
        exact Part.mem_some k)]
    rw [hc', join_comp_tailRightAddr]
    simpa [Encodable.encode_prod_val] using hx
  · rintro ⟨x, hx⟩
    refine ⟨x 0, (hc (a, x 0) y).2 ⟨fun i => x (i + 1), ?_⟩⟩
    dsimp only [c''] at hx
    rw [Code.eval_comp_pair (a := encode a) (b := x 0)
      (by simp) (by
        rw [Code.eval_comp, Code.eval_comp, Code.eval_zero, PFun.some_bind, Code.eval_succ,
          PFun.some_bind, Code.eval_oracle, PFun.coe_val, h1, join_two_mul_add_one]
        exact Part.mem_some (x 0))] at hx
    rw [hc', join_comp_tailRightAddr] at hx
    simpa [Encodable.encode_prod_val] using hx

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
    exact (IsSigma11.exists_nat (hP.preimage_fst (computable_prod_decode_getD b₀))).of_eq
      fun q =>
        ((Encodable.surjective_decode_getD β b₀).exists (p := fun b => P ((q.1, b), q.2))).symm

/-- `Σ¹₁` pointsets are closed under universal quantification over any `Primcodable` type. -/
theorem IsSigma11.forall_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    IsSigma11 fun q : α × (ℕ → ℕ) => ∀ b : β, P ((q.1, b), q.2) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact isSigma11_true.of_eq fun _ => by simp [IsEmpty.forall_iff]
  · obtain ⟨b₀⟩ := hβ
    exact (IsSigma11.forall_nat (hP.preimage_fst (computable_prod_decode_getD b₀))).of_eq
      fun q =>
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

/-- `Σ¹₁(z)` pointsets are closed under existential quantification over `ℕ`. -/
theorem IsSigma11In.exists_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsSigma11In z P) :
    IsSigma11In z fun q : α × (ℕ → ℕ) => ∃ k : ℕ, P ((q.1, k), q.2) := by
  obtain ⟨Q, hQ, hPQ⟩ := isSigma11In_iff_exists_isSigma11.1 hP
  exact isSigma11In_iff_exists_isSigma11.2
    ⟨_, hQ.exists_nat, fun a y => exists_congr fun k => hPQ (a, k) y⟩

/-- `Σ¹₁(z)` pointsets are closed under universal quantification over `ℕ`. -/
theorem IsSigma11In.forall_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsSigma11In z P) :
    IsSigma11In z fun q : α × (ℕ → ℕ) => ∀ k : ℕ, P ((q.1, k), q.2) := by
  obtain ⟨Q, hQ, hPQ⟩ := isSigma11In_iff_exists_isSigma11.1 hP
  exact isSigma11In_iff_exists_isSigma11.2
    ⟨_, hQ.forall_nat, fun a y => forall_congr' fun k => hPQ (a, k) y⟩

/-- `Π¹₁(z)` pointsets are closed under existential quantification over `ℕ`. -/
theorem IsPi11In.exists_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsPi11In z P) :
    IsPi11In z fun q : α × (ℕ → ℕ) => ∃ k : ℕ, P ((q.1, k), q.2) :=
  isSigma11In_not_iff.1 ((IsSigma11In.forall_nat (isSigma11In_not_iff.2 hP)).of_eq fun _ => by simp)

/-- `Π¹₁(z)` pointsets are closed under universal quantification over `ℕ`. -/
theorem IsPi11In.forall_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsPi11In z P) :
    IsPi11In z fun q : α × (ℕ → ℕ) => ∀ k : ℕ, P ((q.1, k), q.2) :=
  isSigma11In_not_iff.1 ((IsSigma11In.exists_nat (isSigma11In_not_iff.2 hP)).of_eq fun _ => by simp)

/-- `Δ¹₁(z)` pointsets are closed under existential quantification over `ℕ`. -/
theorem IsDelta11In.exists_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsDelta11In z P) :
    IsDelta11In z fun q : α × (ℕ → ℕ) => ∃ k : ℕ, P ((q.1, k), q.2) :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hP).1.exists_nat, (isDelta11In_iff.1 hP).2.exists_nat⟩

/-- `Δ¹₁(z)` pointsets are closed under universal quantification over `ℕ`. -/
theorem IsDelta11In.forall_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsDelta11In z P) :
    IsDelta11In z fun q : α × (ℕ → ℕ) => ∀ k : ℕ, P ((q.1, k), q.2) :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hP).1.forall_nat, (isDelta11In_iff.1 hP).2.forall_nat⟩

/-- `Σ¹₁` pointsets are closed under existential quantification over Baire space. -/
theorem IsSigma11.exists_baire {P : α × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    IsSigma11 fun q : α × (ℕ → ℕ) => ∃ w : ℕ → ℕ, P (q.1, join q.2 w) := by
  obtain ⟨c, hc⟩ := isSigma11_iff.1 hP
  obtain ⟨c', hc'⟩ := AnalyticalInternal.exists_code_subst_pullback
    AnalyticalInternal.computable_reassocRightAddr c
  refine isSigma11_iff.2 ⟨c', fun a y => ?_⟩
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨x, hx⟩ := (hc a (join y w)).1 hw
    exact ⟨join w x, by rw [hc', AnalyticalInternal.join_comp_reassocRightAddr]; exact hx⟩
  · rintro ⟨v, hv⟩
    refine ⟨fun k => v (2 * k), (hc a _).2 ⟨fun k => v (2 * k + 1), ?_⟩⟩
    rw [← AnalyticalInternal.join_comp_reassocRightAddr y
      (fun k => v (2 * k)) (fun k => v (2 * k + 1)), join_even_odd]
    rwa [hc'] at hv

/-- `Π¹₁` pointsets are closed under universal quantification over Baire space. -/
theorem IsPi11.forall_baire {P : α × (ℕ → ℕ) → Prop} (hP : IsPi11 P) :
    IsPi11 fun q : α × (ℕ → ℕ) => ∀ w : ℕ → ℕ, P (q.1, join q.2 w) :=
  isSigma11_not_iff.1 ((IsSigma11.exists_baire (isSigma11_not_iff.2 hP)).of_eq fun _ => by simp)

/-- Projecting a `Σ¹₁` pointset along Baire space yields a discrete `Σ¹₁` predicate. -/
theorem IsSigma11.exists_baire_fst {P : α × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    TauCeti.IsSigma11 fun a : α => ∃ y : ℕ → ℕ, P (a, y) := by
  obtain ⟨c, hc⟩ := isSigma11_iff.1 hP
  refine TauCeti.isSigma11_iff.2 ⟨c, fun a => ?_⟩
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := (hc a y).1 hy
    exact ⟨join y x, hx⟩
  · rintro ⟨v, hv⟩
    refine ⟨fun k => v (2 * k), (hc a _).2 ⟨fun k => v (2 * k + 1), ?_⟩⟩
    rwa [join_even_odd]

/-- Universal quantification of a `Π¹₁` pointset along Baire space yields a discrete `Π¹₁`
predicate. -/
theorem IsPi11.forall_baire_fst {P : α × (ℕ → ℕ) → Prop} (hP : IsPi11 P) :
    TauCeti.IsPi11 fun a : α => ∀ y : ℕ → ℕ, P (a, y) :=
  TauCeti.isSigma11_not_iff.1
    ((IsSigma11.exists_baire_fst (isSigma11_not_iff.2 hP)).of_eq fun _ => by simp)

/-- `Σ¹₁(z)` pointsets are closed under existential quantification over Baire space. -/
theorem IsSigma11In.exists_baire {P : α × (ℕ → ℕ) → Prop} (hP : IsSigma11In z P) :
    IsSigma11In z fun q : α × (ℕ → ℕ) => ∃ w : ℕ → ℕ, P (q.1, join q.2 w) := by
  rw [isSigma11In_iff_join_right] at hP ⊢
  obtain ⟨c, hc⟩ := hP
  let f : ℕ → ℕ := fun n =>
    if n % 2 = 0 then n else 2 * AnalyticalInternal.reassocRightAddr (n / 2) + 1
  have hf : Computable f := by
    have hpred : Computable fun n : ℕ => decide (n % 2 = 0) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 0)).decide.to_comp
    have hodd : Computable fun n : ℕ => 2 * AnalyticalInternal.reassocRightAddr (n / 2) + 1 :=
      Computable.succ.comp (Primrec.nat_mul.to_comp.comp (.const 2)
        (AnalyticalInternal.computable_reassocRightAddr.comp
          (Primrec.nat_div.to_comp.comp .id (.const 2))))
    exact (Computable.cond hpred .id hodd).of_eq fun n => by
      by_cases h : n % 2 = 0 <;> simp [f, h]
  obtain ⟨c', hc'⟩ := AnalyticalInternal.exists_code_subst_pullback hf c
  refine ⟨c', fun a y => ?_⟩
  have hcomp : ∀ w x, join z (join y (join w x)) ∘ f = join z (join (join y w) x) :=
    fun w x => funext fun n => by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · simp [f]
      · have hdiv : (2 * k + 1) / 2 = k := by omega
        have hfval : f (2 * k + 1) = 2 * AnalyticalInternal.reassocRightAddr k + 1 := by
          simp [f, hdiv]
        have ha := congrFun (AnalyticalInternal.join_comp_reassocRightAddr y w x) k
        rw [Function.comp_apply, hfval, join_two_mul_add_one, join_two_mul_add_one]
        exact ha
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨x, hx⟩ := (hc a (join y w)).1 hw
    exact ⟨join w x, by rw [hc', hcomp]; exact hx⟩
  · rintro ⟨v, hv⟩
    refine ⟨fun k => v (2 * k), (hc a _).2 ⟨fun k => v (2 * k + 1), ?_⟩⟩
    rw [← hcomp, join_even_odd]
    rwa [hc'] at hv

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
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := (hc a y).1 hy
    exact ⟨join y x, hx⟩
  · rintro ⟨v, hv⟩
    refine ⟨fun k => v (2 * k), (hc a _).2 ⟨fun k => v (2 * k + 1), ?_⟩⟩
    rwa [join_even_odd]

/-- Universal quantification of a `Π¹₁(z)` pointset along Baire space yields a discrete `Π¹₁(z)`
predicate. -/
theorem IsPi11In.forall_baire_fst {P : α × (ℕ → ℕ) → Prop} (hP : IsPi11In z P) :
    TauCeti.IsPi11In z fun a : α => ∀ y : ℕ → ℕ, P (a, y) :=
  TauCeti.isSigma11In_not_iff.1
    ((IsSigma11In.exists_baire_fst (isSigma11In_not_iff.2 hP)).of_eq fun _ => by simp)

end Quantifiers

end AnalyticalPointset

end TauCeti
