/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Uniform
public import TauCeti.Computability.TuringDegree
public import TauCeti.Computability.TypeTwo.Computable
import TauCeti.Computability.SingleOracle.Staged.Search

/-!
# Uniform computability over Baire space

This file specializes `TauCeti.Oracle.Single.UniformComputable` to Baire space `ℕ → ℕ`, viewed as
an indexed family of total partial oracles via the coercion `fun x : ℕ → ℕ => (x : ℕ →. ℕ)`.

## Main definitions

* `TauCeti.TypeTwo.UniformComputable`: maps `α × (ℕ → ℕ) → β` computed by one oracle program
  uniformly in the real oracle.

## Main results

* `TauCeti.TypeTwo.UniformComputable.apply_real`: querying the real oracle at a uniformly
  computable address is uniformly computable.
* `TauCeti.TypeTwo.UniformComputable.range_map`: extracting the finite prefix
  `(List.range (f p)).map p.2` of a real at a uniformly computable length is uniformly computable.
* `TauCeti.TypeTwo.uniformComputable_iff_type2Computable`: equivalence between
  `UniformComputable (fun p : ℕ × (ℕ → ℕ) => F p.2 p.1)` and `TypeTwo.Type2Computable F`.
* `TauCeti.TypeTwo.UniformComputable.exists_code_curry`: compiling a uniformly computable family of
  reals into a single curried oracle program.
* `TauCeti.TypeTwo.UniformComputable.comp`: composition with a uniformly computable family of
  reals substituted into the oracle position.
* `TauCeti.TypeTwo.UniformComputable.section_indicator`: specializing a uniformly computable map
  to the indicator of a set `Z : Set ℕ` yields a function computable in `Z.oracle`.
-/

public section

open Encodable TauCeti.Oracle.Single

namespace TauCeti.TypeTwo

universe u w y

/-- A map `f : α × (ℕ → ℕ) → β` is uniformly computable when a single oracle program computes
`encode (f (a, x))` on input `encode a` against the oracle `(x : ℕ →. ℕ)`, for all `a` and `x`. -/
abbrev UniformComputable {α : Type u} {β : Type w} [Primcodable α] [Primcodable β]
    (f : α × (ℕ → ℕ) → β) : Prop :=
  Oracle.Single.UniformComputable (fun x : ℕ → ℕ => (x : ℕ →. ℕ)) f

section API

variable {α : Type u} {β : Type w} {γ : Type y}
  [Primcodable α] [Primcodable β] [Primcodable γ]

/-- Querying the real oracle at a uniformly computable address is uniformly computable. -/
theorem UniformComputable.apply_real {f : α × (ℕ → ℕ) → ℕ} (hf : UniformComputable f) :
    UniformComputable (fun p => p.2 (f p)) := by
  obtain ⟨cf, hcf⟩ := uniformComputable_iff.1 hf
  refine uniformComputable_iff.2 ⟨Code.comp Code.oracle cf, fun a x => ?_⟩
  rw [Code.eval_comp_oracle (hcf a x), PFun.coe_val, encode_nat, encode_nat]

/-- Extracting the finite prefix `(List.range (f p)).map p.2` of a real `p.2` at a uniformly
computable length `f p` is uniformly computable. -/
theorem UniformComputable.range_map {f : α × (ℕ → ℕ) → ℕ} (hf : UniformComputable f) :
    UniformComputable (fun p => (List.range (f p)).map p.2) := by
  obtain ⟨t, ht⟩ := Code.exists_code_answers_apply
    (g := fun q : ℕ × ℕ × List ℕ => encode q.2.2)
    (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))
  have hbase : UniformComputable (fun p : ℕ × (ℕ → ℕ) => (List.range p.1).map p.2) :=
    uniformComputable_iff.2 ⟨t.curry 0, fun k x => by
      rw [Code.eval_curry, encode_nat, ht x 0 k]⟩
  exact hbase.comp_fst hf

/-- On inputs `(n, x) : ℕ × (ℕ → ℕ)`, uniform computability coincides with Type-2 computability. -/
theorem uniformComputable_iff_type2Computable {F : (ℕ → ℕ) → ℕ → ℕ} :
    UniformComputable (fun p : ℕ × (ℕ → ℕ) => F p.2 p.1) ↔ Type2Computable F := by
  simp only [UniformComputable, uniformComputable_iff, type2Computable_iff, encode_nat]
  exact exists_congr fun _ => forall_comm

/-- A uniformly computable family of reals `F : β × (ℕ → ℕ) → ℕ → ℕ` admits a single oracle
program whose curried specialization at `encode b` computes `(F (b, x) : ℕ →. ℕ)` from
`(x : ℕ →. ℕ)`. -/
theorem UniformComputable.exists_code_curry {F : β × (ℕ → ℕ) → ℕ → ℕ}
    (hF : UniformComputable (fun p : (β × ℕ) × (ℕ → ℕ) => F (p.1.1, p.2) p.1.2)) :
    ∃ cF : Code, ∀ (b : β) (x : ℕ → ℕ),
      Code.eval (x : ℕ →. ℕ) (cF.curry (encode b)) = (F (b, x) : ℕ →. ℕ) := by
  obtain ⟨cF, hcF⟩ := uniformComputable_iff.1 hF
  refine ⟨cF, fun b x => funext fun k => ?_⟩
  simpa only [Code.eval_curry, encode_prod_val, encode_nat, PFun.coe_val] using hcF (b, k) x

/-- General composition of uniformly computable maps over Baire space, substituting a uniformly
computable family of reals into the oracle position. -/
theorem UniformComputable.comp {f : β × (ℕ → ℕ) → α} {F : β × (ℕ → ℕ) → ℕ → ℕ}
    {g : α × (ℕ → ℕ) → γ} (hg : UniformComputable g) (hf : UniformComputable f)
    (hF : UniformComputable (fun p : (β × ℕ) × (ℕ → ℕ) => F (p.1.1, p.2) p.1.2)) :
    UniformComputable (fun p => g (f p, F p)) :=
  Oracle.Single.UniformComputable.comp hg hf hF.exists_code_curry

/-- Fixing the real argument of a uniformly computable map to the indicator of a set `Z` yields a
function computable in `Z.oracle`. -/
theorem UniformComputable.section_indicator {f : α × (ℕ → ℕ) → β}
    (hf : UniformComputable f) (Z : Set ℕ) :
    ComputableIn {Z.oracle} (fun a => f (a, Z.indicator 1)) := by
  rw [Z.oracle_eq_indicator]
  exact hf.section (Z.indicator 1)

end API

end TauCeti.TypeTwo
