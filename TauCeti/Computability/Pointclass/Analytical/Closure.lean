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

* closure under joint computable substitution (with coordinatewise `preimage_fst`, `preimage_snd`,
  and `preimage_prod` corollaries, including `z`-computable maps for relativized classes);
* constant truth/falsity and closure under finite conjunction and disjunction;
* closure under existential and universal quantification over any `Primcodable` type;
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
  obtain ⟨evenQ, heven⟩ := exists_code_eval_join_left
  obtain ⟨oddQ, hodd⟩ := exists_code_eval_join_right
  obtain ⟨J, hJpr, hJ⟩ := exists_parityJoin_join
  obtain ⟨cp, hcp⟩ := Code.exists_code_of_computable₂ Primrec₂.natPair.to_comp
  let prog : ℕ → Code := fun k => c.subst (J evenQ (.comp oddQ (cp.curry k)))
  have hprog : Primrec prog :=
    Code.primrec₂_subst.comp (Primrec.const c)
      (hJpr.comp (Primrec.const evenQ)
        (Code.primrec₂_comp.comp (Primrec.const oddQ)
          (Code.primrec₂_curry.comp (Primrec.const cp) Primrec.id)))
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
  have hcur : Code.eval (join y x : ℕ →. ℕ) (.comp oddQ (cp.curry k)) =
      ((fun i => x (Nat.pair k i) : ℕ → ℕ) : ℕ →. ℕ) := by
    funext i
    have hp : Code.eval (join y x : ℕ →. ℕ) (cp.curry k) i = Part.some (Nat.pair k i) := by
      rw [Code.eval_curry]
      simpa using hcp (join y x : ℕ →. ℕ) k i
    rw [Code.eval_comp, hp, PFun.some_bind, hodd, PFun.coe_val, PFun.coe_val]
  have heval : Code.eval (join y x : ℕ →. ℕ) (Code.comp Code.universal cg) (Nat.pair n k) =
      Code.eval (join y (fun i => x (Nat.pair k i)) : ℕ →. ℕ) c (Nat.pair n k) := by
    rw [Code.eval_comp, hcg, PFun.some_bind]
    simp only [g, Nat.unpair_pair]
    rw [Code.eval_universal, Denumerable.ofNat_encode]
    dsimp only [prog]
    rw [Code.eval_subst, hJ (heven y x) hcur]
  rw [heval]

namespace AnalyticalPointset

/-! ### Closure of analytical pointsets under substitution -/

section Substitution

variable {α β : Type*} [Primcodable α] [Primcodable β] {z : ℕ → ℕ}
  {P Q : α × (ℕ → ℕ) → Prop}

/-- `Σ¹₁(z)` pointsets are closed under joint `z`-computable substitution. -/
theorem IsSigma11In.preimage (hP : IsSigma11In z P) {f : β × (ℕ → ℕ) → α}
    {F : β × (ℕ → ℕ) → ℕ → ℕ}
    (hf : ∃ c : Code, ∀ b y,
      Code.eval (join z y : ℕ →. ℕ) c (encode b) = Part.some (encode (f (b, y))))
    (hF : ∃ c : Code, ∀ b y n,
      Code.eval (join z y : ℕ →. ℕ) c (Nat.pair (encode b) n) = Part.some (F (b, y) n)) :
    IsSigma11In z fun q : β × (ℕ → ℕ) => P (f q, F q) := by
  obtain ⟨cP, hcP⟩ := isSigma11In_iff.1 hP
  obtain ⟨cf, hcf⟩ := hf
  obtain ⟨cF, hcF⟩ := hF
  obtain ⟨evenQ, heven⟩ := exists_code_eval_join_left
  obtain ⟨oddQ, hodd⟩ := exists_code_eval_join_right
  obtain ⟨J, hJpr, hJ⟩ := exists_parityJoin_join
  let prog : ℕ → Code :=
    fun m => cP.subst (J (J (evenQ.subst evenQ) ((cF.curry m).subst evenQ)) oddQ)
  have hprog : Primrec prog :=
    Code.primrec₂_subst.comp (Primrec.const cP)
      (hJpr.comp
        (hJpr.comp (Primrec.const (evenQ.subst evenQ))
          (Code.primrec₂_subst.comp
            (Code.primrec₂_curry.comp (Primrec.const cF) Primrec.id)
            (Primrec.const evenQ)))
        (Primrec.const oddQ))
  obtain ⟨cp, hcp⟩ := Code.exists_code_of_computable (Primrec.encode.comp hprog).to_comp
  refine isSigma11In_iff.2 ⟨Code.comp Code.universal (Code.pair cp (cf.subst evenQ)),
    fun b y => (hcP (f (b, y)) (F (b, y))).trans (exists_congr fun x => ?_)⟩
  have hz : Code.eval (join (join z y) x : ℕ →. ℕ) (evenQ.subst evenQ) = (z : ℕ →. ℕ) := by
    rw [Code.eval_subst, heven, heven]
  have hFy : Code.eval (join (join z y) x : ℕ →. ℕ) ((cF.curry (encode b)).subst evenQ) =
      (F (b, y) : ℕ →. ℕ) := funext fun n => by
    rw [Code.eval_subst, heven, Code.eval_curry, hcF b y n, PFun.coe_val]
  have hfb : encode (f (b, y)) ∈
      Code.eval (join (join z y) x : ℕ →. ℕ) (cf.subst evenQ) (encode b) := by
    rw [Code.eval_subst, heven, hcf b y, Part.mem_some_iff]
  have hpc : encode (prog (encode b)) ∈
      Code.eval (join (join z y) x : ℕ →. ℕ) cp (encode b) := by
    rw [hcp, Part.mem_some_iff]
  rw [Code.eval_comp_pair hpc hfb, Code.eval_universal, Denumerable.ofNat_encode]
  dsimp only [prog]
  rw [Code.eval_subst, hJ (hJ hz hFy) (hodd (join z y) x)]

/-- `Π¹₁(z)` pointsets are closed under joint `z`-computable substitution. -/
theorem IsPi11In.preimage (hP : IsPi11In z P) {f : β × (ℕ → ℕ) → α}
    {F : β × (ℕ → ℕ) → ℕ → ℕ}
    (hf : ∃ c : Code, ∀ b y,
      Code.eval (join z y : ℕ →. ℕ) c (encode b) = Part.some (encode (f (b, y))))
    (hF : ∃ c : Code, ∀ b y n,
      Code.eval (join z y : ℕ →. ℕ) c (Nat.pair (encode b) n) = Part.some (F (b, y) n)) :
    IsPi11In z fun q : β × (ℕ → ℕ) => P (f q, F q) :=
  isSigma11In_not_iff.1 (IsSigma11In.preimage (isSigma11In_not_iff.2 hP) hf hF)

/-- `Δ¹₁(z)` pointsets are closed under joint `z`-computable substitution. -/
theorem IsDelta11In.preimage (hP : IsDelta11In z P) {f : β × (ℕ → ℕ) → α}
    {F : β × (ℕ → ℕ) → ℕ → ℕ}
    (hf : ∃ c : Code, ∀ b y,
      Code.eval (join z y : ℕ →. ℕ) c (encode b) = Part.some (encode (f (b, y))))
    (hF : ∃ c : Code, ∀ b y n,
      Code.eval (join z y : ℕ →. ℕ) c (Nat.pair (encode b) n) = Part.some (F (b, y) n)) :
    IsDelta11In z fun q : β × (ℕ → ℕ) => P (f q, F q) :=
  isDelta11In_iff.2
    ⟨(isDelta11In_iff.1 hP).1.preimage hf hF, (isDelta11In_iff.1 hP).2.preimage hf hF⟩

/-- `Σ¹₁` pointsets are closed under joint computable substitution. -/
theorem IsSigma11.preimage (hP : IsSigma11 P) {f : β × (ℕ → ℕ) → α}
    {F : β × (ℕ → ℕ) → ℕ → ℕ}
    (hf : ∃ c : Code, ∀ b (y : ℕ → ℕ),
      Code.eval (y : ℕ →. ℕ) c (encode b) = Part.some (encode (f (b, y))))
    (hF : ∃ c : Code, ∀ b (y : ℕ → ℕ) n,
      Code.eval (y : ℕ →. ℕ) c (Nat.pair (encode b) n) = Part.some (F (b, y) n)) :
    IsSigma11 fun q : β × (ℕ → ℕ) => P (f q, F q) := by
  obtain ⟨cf, hcf⟩ := hf
  obtain ⟨cF, hcF⟩ := hF
  obtain ⟨oddQ, hodd⟩ := exists_code_eval_join_right
  exact (Computable.const 0).analyticalPointset_isSigma11In_iff.1
    (((Computable.const 0).analyticalPointset_isSigma11In_iff.2 hP).preimage
      ⟨cf.subst oddQ, fun b y => by rw [Code.eval_subst, hodd, hcf b y]⟩
      ⟨cF.subst oddQ, fun b y n => by rw [Code.eval_subst, hodd, hcF b y n]⟩)

/-- `Π¹₁` pointsets are closed under joint computable substitution. -/
theorem IsPi11.preimage (hP : IsPi11 P) {f : β × (ℕ → ℕ) → α}
    {F : β × (ℕ → ℕ) → ℕ → ℕ}
    (hf : ∃ c : Code, ∀ b (y : ℕ → ℕ),
      Code.eval (y : ℕ →. ℕ) c (encode b) = Part.some (encode (f (b, y))))
    (hF : ∃ c : Code, ∀ b (y : ℕ → ℕ) n,
      Code.eval (y : ℕ →. ℕ) c (Nat.pair (encode b) n) = Part.some (F (b, y) n)) :
    IsPi11 fun q : β × (ℕ → ℕ) => P (f q, F q) :=
  isSigma11_not_iff.1 (IsSigma11.preimage (isSigma11_not_iff.2 hP) hf hF)

/-- `Δ¹₁` pointsets are closed under joint computable substitution. -/
theorem IsDelta11.preimage (hP : IsDelta11 P) {f : β × (ℕ → ℕ) → α}
    {F : β × (ℕ → ℕ) → ℕ → ℕ}
    (hf : ∃ c : Code, ∀ b (y : ℕ → ℕ),
      Code.eval (y : ℕ →. ℕ) c (encode b) = Part.some (encode (f (b, y))))
    (hF : ∃ c : Code, ∀ b (y : ℕ → ℕ) n,
      Code.eval (y : ℕ →. ℕ) c (Nat.pair (encode b) n) = Part.some (F (b, y) n)) :
    IsDelta11 fun q : β × (ℕ → ℕ) => P (f q, F q) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hP).1.preimage hf hF, (isDelta11_iff.1 hP).2.preimage hf hF⟩

/-- `Σ¹₁(z)` pointsets are closed under `z`-computable substitution in the discrete coordinate. -/
theorem IsSigma11In.preimage_fst (hP : IsSigma11In z P) {f : β → α}
    (hf : ComputableIn {(z : ℕ →. ℕ)} f) :
    IsSigma11In z fun q : β × (ℕ → ℕ) => P (f q.1, q.2) := by
  obtain ⟨cf, hcf⟩ := hf.exists_code
  obtain ⟨evenQ, heven⟩ := exists_code_eval_join_left
  obtain ⟨oddQ, hodd⟩ := exists_code_eval_join_right
  exact hP.preimage
    ⟨cf.subst evenQ, fun b y => by rw [Code.eval_subst, heven, hcf b]⟩
    ⟨Code.comp oddQ .right, fun b y n => by
      rw [Code.eval_comp, Code.eval_right, PFun.some_bind, Nat.unpair_pair, hodd, PFun.coe_val]⟩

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
  obtain ⟨eF, heF⟩ := type2ComputableIn_iff.1 hF
  exact hP.preimage
    ⟨Code.pair .left .right, fun b y => Code.eval_pair_left_right (encode b)⟩
    ⟨Code.comp eF .right, fun b y n => by
      rw [Code.eval_comp, Code.eval_right, PFun.some_bind, Nat.unpair_pair,
        computesIn_iff.1 heF y n]⟩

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

/-- `Σ¹₁(z)` pointsets are closed under product `z`-computable and Type-2 `z`-computable
substitution. -/
theorem IsSigma11In.preimage_prod (hP : IsSigma11In z P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : ComputableIn {(z : ℕ →. ℕ)} f) (hF : Type2ComputableIn z F) :
    IsSigma11In z fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  (hP.preimage_fst hf).preimage_snd hF

/-- `Π¹₁(z)` pointsets are closed under product `z`-computable and Type-2 `z`-computable
substitution. -/
theorem IsPi11In.preimage_prod (hP : IsPi11In z P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : ComputableIn {(z : ℕ →. ℕ)} f) (hF : Type2ComputableIn z F) :
    IsPi11In z fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  (hP.preimage_fst hf).preimage_snd hF

/-- `Δ¹₁(z)` pointsets are closed under product `z`-computable and Type-2 `z`-computable
substitution. -/
theorem IsDelta11In.preimage_prod (hP : IsDelta11In z P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : ComputableIn {(z : ℕ →. ℕ)} f) (hF : Type2ComputableIn z F) :
    IsDelta11In z fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  isDelta11In_iff.2
    ⟨(isDelta11In_iff.1 hP).1.preimage_prod hf hF, (isDelta11In_iff.1 hP).2.preimage_prod hf hF⟩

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

/-- `Σ¹₁` pointsets are closed under product computable and Type-2 computable substitution. -/
theorem IsSigma11.preimage_prod (hP : IsSigma11 P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : Computable f) (hF : Type2Computable F) :
    IsSigma11 fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  (hP.preimage_fst hf).preimage_snd hF

/-- `Π¹₁` pointsets are closed under product computable and Type-2 computable substitution. -/
theorem IsPi11.preimage_prod (hP : IsPi11 P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : Computable f) (hF : Type2Computable F) :
    IsPi11 fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  (hP.preimage_fst hf).preimage_snd hF

/-- `Δ¹₁` pointsets are closed under product computable and Type-2 computable substitution. -/
theorem IsDelta11.preimage_prod (hP : IsDelta11 P) {f : β → α} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hf : Computable f) (hF : Type2Computable F) :
    IsDelta11 fun q : β × (ℕ → ℕ) => P (f q.1, F q.2) :=
  isDelta11_iff.2
    ⟨(isDelta11_iff.1 hP).1.preimage_prod hf hF, (isDelta11_iff.1 hP).2.preimage_prod hf hF⟩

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

/-- The constant-false pointset is `Π¹₁`. -/
@[simp]
theorem isPi11_false : IsPi11 fun _ : α × (ℕ → ℕ) => False :=
  isSigma11_not_iff.1 (isSigma11_true.of_eq fun _ => by simp)

/-- The constant-true pointset is `Π¹₁`. -/
@[simp]
theorem isPi11_true : IsPi11 fun _ : α × (ℕ → ℕ) => True :=
  isSigma11_not_iff.1 (isSigma11_false.of_eq fun _ => by simp)

/-- The constant-false pointset is `Δ¹₁`. -/
@[simp]
theorem isDelta11_false : IsDelta11 fun _ : α × (ℕ → ℕ) => False :=
  isDelta11_iff.2 ⟨isSigma11_false, isPi11_false⟩

/-- The constant-true pointset is `Δ¹₁`. -/
@[simp]
theorem isDelta11_true : IsDelta11 fun _ : α × (ℕ → ℕ) => True :=
  isDelta11_iff.2 ⟨isSigma11_true, isPi11_true⟩

/-- The constant-false pointset is `Σ¹₁(z)`. -/
@[simp]
theorem isSigma11In_false : IsSigma11In z fun _ : α × (ℕ → ℕ) => False :=
  isSigma11_false.isSigma11In z

/-- The constant-true pointset is `Σ¹₁(z)`. -/
@[simp]
theorem isSigma11In_true : IsSigma11In z fun _ : α × (ℕ → ℕ) => True :=
  isSigma11_true.isSigma11In z

/-- The constant-false pointset is `Π¹₁(z)`. -/
@[simp]
theorem isPi11In_false : IsPi11In z fun _ : α × (ℕ → ℕ) => False :=
  isPi11_false.isPi11In z

/-- The constant-true pointset is `Π¹₁(z)`. -/
@[simp]
theorem isPi11In_true : IsPi11In z fun _ : α × (ℕ → ℕ) => True :=
  isPi11_true.isPi11In z

/-- The constant-false pointset is `Δ¹₁(z)`. -/
@[simp]
theorem isDelta11In_false : IsDelta11In z fun _ : α × (ℕ → ℕ) => False :=
  isDelta11_false.isDelta11In z

/-- The constant-true pointset is `Δ¹₁(z)`. -/
@[simp]
theorem isDelta11In_true : IsDelta11In z fun _ : α × (ℕ → ℕ) => True :=
  isDelta11_true.isDelta11In z

/-- `Σ¹₁` pointsets are closed under finite conjunction. -/
theorem IsSigma11.and (hP : IsSigma11 P) (hQ : IsSigma11 Q) :
    IsSigma11 fun q => P q ∧ Q q := by
  obtain ⟨c₁, hc₁⟩ := isSigma11_iff.1 hP
  obtain ⟨c₂, hc₂⟩ := isSigma11_iff.1 hQ
  obtain ⟨evenQ, heven⟩ := exists_code_eval_join_left
  obtain ⟨oddQ, hodd⟩ := exists_code_eval_join_right
  obtain ⟨J, -, hJ⟩ := exists_parityJoin_join
  let c₁' : Code := c₁.subst (J evenQ (evenQ.subst oddQ))
  let c₂' : Code := c₂.subst (J evenQ (oddQ.subst oddQ))
  refine isSigma11_iff.2 ⟨Code.union c₁' c₂', fun a y => ?_⟩
  have hdom : ∀ x : ℕ → ℕ,
      (Code.eval (join y x : ℕ →. ℕ) (Code.union c₁' c₂') (encode a)).Dom ↔
        (Code.eval (join y x : ℕ →. ℕ) c₁' (encode a)).Dom ∨
          (Code.eval (join y x : ℕ →. ℕ) c₂' (encode a)).Dom := fun x => by
    simpa [PFun.Dom] using Set.ext_iff.1 (Code.dom_eval_union (join y x) c₁' c₂') (encode a)
  have h1 : ∀ x₁ x₂ : ℕ → ℕ,
      Code.eval (join y (join x₁ x₂) : ℕ →. ℕ) c₁' = Code.eval (join y x₁ : ℕ →. ℕ) c₁ := by
    intro x₁ x₂
    have ho : Code.eval (join y (join x₁ x₂) : ℕ →. ℕ) (evenQ.subst oddQ) = (x₁ : ℕ →. ℕ) := by
      rw [Code.eval_subst, hodd, heven]
    rw [Code.eval_subst, hJ (heven y (join x₁ x₂)) ho]
  have h2 : ∀ x₁ x₂ : ℕ → ℕ,
      Code.eval (join y (join x₁ x₂) : ℕ →. ℕ) c₂' = Code.eval (join y x₂ : ℕ →. ℕ) c₂ := by
    intro x₁ x₂
    have ho : Code.eval (join y (join x₁ x₂) : ℕ →. ℕ) (oddQ.subst oddQ) = (x₂ : ℕ →. ℕ) := by
      rw [Code.eval_subst, hodd, hodd]
    rw [Code.eval_subst, hJ (heven y (join x₁ x₂)) ho]
  rw [hc₁ a y, hc₂ a y, ← exists_join_iff (P := fun x =>
    ¬ (Code.eval (join y x : ℕ →. ℕ) (Code.union c₁' c₂') (encode a)).Dom)]
  simp only [hdom, not_or, h1, h2]
  exact ⟨fun ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ => ⟨x₁, x₂, hx₁, hx₂⟩,
    fun ⟨x₁, x₂, hx₁, hx₂⟩ => ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩⟩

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
private theorem isSigma11_exists_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    IsSigma11 fun q : α × (ℕ → ℕ) => ∃ k : ℕ, P ((q.1, k), q.2) := by
  obtain ⟨c, hc⟩ := isSigma11_iff.1 hP
  obtain ⟨evenQ, heven⟩ := exists_code_eval_join_left
  obtain ⟨oddQ, hodd⟩ := exists_code_eval_join_right
  obtain ⟨J, -, hJ⟩ := exists_parityJoin_join
  let c' : Code := c.subst (J evenQ (.comp oddQ .succ))
  let c'' : Code := Code.comp c' (Code.pair (Code.pair .left .right) (Code.oracle.fixInput 1))
  refine isSigma11_iff.2 ⟨c'', fun a y => ?_⟩
  have heval : ∀ x : ℕ → ℕ,
      Code.eval (join y x : ℕ →. ℕ) c'' (encode a) =
        Code.eval (join y (fun i => x (i + 1)) : ℕ →. ℕ) c (encode (a, x 0)) := fun x => by
    have hq : x 0 ∈ Code.eval (join y x : ℕ →. ℕ) (Code.oracle.fixInput 1) (encode a) := by
      rw [Code.eval_fixInput, Code.eval_oracle, PFun.coe_val]
      exact Part.mem_some_iff.2 (join_two_mul_add_one y x 0).symm
    have htail : Code.eval (join y x : ℕ →. ℕ) (.comp oddQ .succ) =
        ((fun i => x (i + 1) : ℕ → ℕ) : ℕ →. ℕ) := funext fun i => by
      rw [Code.eval_comp, Code.eval_succ, PFun.some_bind, hodd, PFun.coe_val, PFun.coe_val]
    dsimp only [c'', c']
    rw [Code.eval_comp_pair (a := encode a) (b := x 0) (by simp) hq,
      Code.eval_subst, hJ (heven y x) htail, Encodable.encode_prod_val, Encodable.encode_nat]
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
private theorem isSigma11_forall_nat {P : (α × ℕ) × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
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

/-- `Σ¹₁` pointsets are closed under existential quantification over any `Primcodable` type. -/
theorem IsSigma11.exists_primcodable {P : (α × β) × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    IsSigma11 fun q : α × (ℕ → ℕ) => ∃ b : β, P ((q.1, b), q.2) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact isSigma11_false.of_eq fun _ => by simp [IsEmpty.exists_iff]
  · obtain ⟨b₀⟩ := hβ
    have hf : Computable fun p : α × ℕ => (p.1, (decode (α := β) p.2).getD b₀) :=
      Computable.fst.pair
        ((Computable.decode.comp Computable.snd).option_getD (Computable.const b₀))
    exact (isSigma11_exists_nat (hP.preimage_fst hf)).of_eq fun q =>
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
    exact (isSigma11_forall_nat (hP.preimage_fst hf)).of_eq fun q =>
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

/-- `Σ¹₁(z)` pointsets are closed under existential quantification over Baire space. -/
theorem IsSigma11In.exists_baire {P : α × (ℕ → ℕ) → Prop} (hP : IsSigma11In z P) :
    IsSigma11In z fun q : α × (ℕ → ℕ) => ∃ w : ℕ → ℕ, P (q.1, join q.2 w) := by
  rw [isSigma11In_iff_join_right] at hP ⊢
  obtain ⟨c, hc⟩ := hP
  obtain ⟨evenQ, heven⟩ := exists_code_eval_join_left
  obtain ⟨oddQ, hodd⟩ := exists_code_eval_join_right
  obtain ⟨L, hL⟩ := exists_code_eval_join_assoc_left
  obtain ⟨J, -, hJ⟩ := exists_parityJoin_join
  let c' : Code := c.subst (J evenQ (L.subst oddQ))
  refine ⟨c', fun a y => ?_⟩
  have hstep : ∀ w x : ℕ → ℕ,
      Code.eval (join z (join (join y w) x) : ℕ →. ℕ) c (encode a) =
        Code.eval (join z (join y (join w x)) : ℕ →. ℕ) c' (encode a) := fun w x => by
    have hinner : Code.eval (join z (join y (join w x)) : ℕ →. ℕ) (L.subst oddQ) =
        (join (join y w) x : ℕ →. ℕ) := by
      rw [Code.eval_subst, hodd, hL y w x]
    dsimp only [c']
    rw [Code.eval_subst, hJ (heven z (join y (join w x))) hinner]
  refine (exists_congr fun w => hc a (join y w)).trans ?_
  simp only [hstep]
  exact exists_join_iff
    (P := fun v => ¬ (Code.eval (join z (join y v) : ℕ →. ℕ) c' (encode a)).Dom)

/-- `Π¹₁(z)` pointsets are closed under universal quantification over Baire space. -/
theorem IsPi11In.forall_baire {P : α × (ℕ → ℕ) → Prop} (hP : IsPi11In z P) :
    IsPi11In z fun q : α × (ℕ → ℕ) => ∀ w : ℕ → ℕ, P (q.1, join q.2 w) :=
  isSigma11In_not_iff.1
    ((IsSigma11In.exists_baire (isSigma11In_not_iff.2 hP)).of_eq fun _ => by simp)

/-- Projecting a `Σ¹₁(z)` pointset along Baire space yields a discrete `Σ¹₁(z)` predicate. -/
theorem IsSigma11In.exists_baire_snd {P : α × (ℕ → ℕ) → Prop} (hP : IsSigma11In z P) :
    TauCeti.IsSigma11In z fun a : α => ∃ y : ℕ → ℕ, P (a, y) := by
  obtain ⟨c, hc⟩ := isSigma11In_iff_join_right.1 hP
  refine TauCeti.isSigma11In_iff.2 ⟨c, fun a => ?_⟩
  exact (exists_congr fun y => hc a y).trans
    (exists_join_iff (P := fun v => ¬ (Code.eval (join z v : ℕ →. ℕ) c (encode a)).Dom))

/-- Universal quantification of a `Π¹₁(z)` pointset along Baire space yields a discrete `Π¹₁(z)`
predicate. -/
theorem IsPi11In.forall_baire_snd {P : α × (ℕ → ℕ) → Prop} (hP : IsPi11In z P) :
    TauCeti.IsPi11In z fun a : α => ∀ y : ℕ → ℕ, P (a, y) :=
  TauCeti.isSigma11In_not_iff.1
    ((IsSigma11In.exists_baire_snd (isSigma11In_not_iff.2 hP)).of_eq fun _ => by simp)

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
theorem IsSigma11.exists_baire_snd {P : α × (ℕ → ℕ) → Prop} (hP : IsSigma11 P) :
    TauCeti.IsSigma11 fun a : α => ∃ y : ℕ → ℕ, P (a, y) :=
  (Computable.const 0).isSigma11In_iff.1
    ((Computable.const 0).analyticalPointset_isSigma11In_iff.2 hP).exists_baire_snd

/-- Universal quantification of a `Π¹₁` pointset along Baire space yields a discrete `Π¹₁`
predicate. -/
theorem IsPi11.forall_baire_snd {P : α × (ℕ → ℕ) → Prop} (hP : IsPi11 P) :
    TauCeti.IsPi11 fun a : α => ∀ y : ℕ → ℕ, P (a, y) :=
  TauCeti.isSigma11_not_iff.1
    ((IsSigma11.exists_baire_snd (isSigma11_not_iff.2 hP)).of_eq fun _ => by simp)

end Quantifiers

end AnalyticalPointset

end TauCeti
