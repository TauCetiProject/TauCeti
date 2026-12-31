/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Computability.SingleOracle.Trace
import TauCeti.Data.PFun.Basic

/-!
# Uniform computability over indexed oracle families

Given an indexed family of partial oracles `O : ι → ℕ →. ℕ` (with an arbitrary index type `ι`), a
map `f : α × ι → β` whose discrete input `α` and output `β` are `Primcodable` is **uniformly
computable** (`TauCeti.Oracle.Single.UniformComputable O f`) when a single oracle program computes
`encode (f (a, i))` on input `encode a` against the oracle `O i`, for every `a : α` and `i : ι`.

Specializing `ι` to `Unit` recovers Mathlib's `ComputableIn {O₀}`
(`uniformComputable_unit_iff_computableIn`), and specializing `ι` to `ℕ → ℕ` with the coercion
`fun x => (x : ℕ →. ℕ)` gives uniform computability over Baire space
(`TauCeti.TypeTwo.UniformComputable`).

## Main definitions

* `TauCeti.Oracle.Single.UniformComputable`: maps `α × ι → β` computed by one oracle program
  uniformly across an indexed family of partial oracles.

## Main results

* Closure under computable maps (`Computable.uniformComputable`), constants (`const`), projection
  (`fst`), pairing (`pair`), oracle-substituting composition (`comp`), same-oracle precomposition
  (`comp_fst`), and postcomposition with computable maps (`Computable.comp_uniformComputable`), all
  for arbitrary indexed families of partial oracles.
* Sectioning at any index (`UniformComputable.section`) and equivalence with `ComputableIn` for
  singleton families (`uniformComputable_unit_iff_computableIn`).
-/

public section

open Encodable Denumerable

namespace TauCeti.Oracle.Single

universe u v w x y

/-- A map `f : α × ι → β` is uniformly computable over the oracle family `O : ι → ℕ →. ℕ` when a
single oracle program computes `encode (f (a, i))` on input `encode a` against `O i`, for all `a`
and `i`. -/
def UniformComputable {ι : Type v} (O : ι → ℕ →. ℕ)
    {α : Type u} {β : Type w} [Primcodable α] [Primcodable β]
    (f : α × ι → β) : Prop :=
  ∃ c : Code, ∀ (a : α) (i : ι),
    Code.eval (O i) c (encode a) = Part.some (encode (f (a, i)))

section API

variable {ι : Type v} {ι' : Type x} {O : ι → ℕ →. ℕ} {O' : ι' → ℕ →. ℕ}
  {α : Type u} {β : Type w} {γ : Type y}
  [Primcodable α] [Primcodable β] [Primcodable γ]

/-- Characterization of `UniformComputable`. -/
theorem uniformComputable_iff {f : α × ι → β} :
    UniformComputable O f ↔ ∃ c : Code, ∀ (a : α) (i : ι),
      Code.eval (O i) c (encode a) = Part.some (encode (f (a, i))) :=
  Iff.rfl

/-- `UniformComputable` depends only on the values of the map. -/
theorem UniformComputable.of_eq {f g : α × ι → β} (hf : UniformComputable O f)
    (hfg : ∀ p, f p = g p) : UniformComputable O g := by
  have : f = g := funext hfg
  exact this ▸ hf

/-- Every computable function on the discrete coordinate is uniformly computable. -/
theorem _root_.Computable.uniformComputable {f : α → β} (hf : Computable f) :
    UniformComputable O (fun p : α × ι => f p.1) := by
  obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec (Partrec.bind_decode₂_iff.1 hf.partrec)
  exact ⟨c, fun a i => by simp [hc (O i)]⟩

/-- Constant maps are uniformly computable. -/
theorem UniformComputable.const (b : β) : UniformComputable O (fun _ : α × ι => b) :=
  (Computable.const b).uniformComputable

/-- Projection to the discrete coordinate is uniformly computable. -/
theorem UniformComputable.fst : UniformComputable O (fun p : α × ι => p.1) :=
  Computable.id.uniformComputable

/-- Pairing two uniformly computable maps is uniformly computable. -/
theorem UniformComputable.pair {f : α × ι → β} {g : α × ι → γ}
    (hf : UniformComputable O f) (hg : UniformComputable O g) :
    UniformComputable O (fun p => (f p, g p)) := by
  obtain ⟨cf, hcf⟩ := hf
  obtain ⟨cg, hcg⟩ := hg
  refine ⟨Code.pair cf cg, fun a i => ?_⟩
  rw [Code.eval_pair_of_left_eq_some (hcf a i), hcg a i, Part.map_some, encode_prod_val]

/-- General composition of uniformly computable maps over an arbitrary indexed family of partial
oracles `O : ι → ℕ →. ℕ`, substituting a uniformly compiled family of partial oracles extending
`O' (F (b, i))` into the oracle position. -/
theorem UniformComputable.comp {f : β × ι → α} {F : β × ι → ι'}
    {g : α × ι' → γ} (hg : UniformComputable O' g)
    (hf : UniformComputable O f)
    (hF : ∃ cF : Code, ∀ (b : β) (i : ι) (k y : ℕ),
      y ∈ O' (F (b, i)) k → y ∈ Code.eval (O i) (cF.curry (encode b)) k) :
    UniformComputable O (fun p => g (f p, F p)) := by
  obtain ⟨cg, hcg⟩ := hg
  obtain ⟨cf, hcf⟩ := hf
  obtain ⟨cF, hcF⟩ := hF
  refine ⟨Code.comp (cg.substParam cF) (Code.pair (Code.pair Code.left Code.right) cf),
    fun b i => ?_⟩
  rw [Code.eval_comp_pair (Code.eval_pair_left_right (encode b) ▸ Part.mem_some _)
      (hcf b i ▸ Part.mem_some _),
    Code.eval_substParam, Part.eq_some_iff]
  exact Code.mem_eval_mono_oracle (hcF b i) (hcg (f (b, i)) (F (b, i)) ▸ Part.mem_some _)

/-- Precomposing a uniformly computable map with a uniformly computable discrete map while keeping
the same oracle is uniformly computable. -/
theorem UniformComputable.comp_fst {g : α × ι → γ} {f : β × ι → α}
    (hg : UniformComputable O g) (hf : UniformComputable O f) :
    UniformComputable O (fun p => g (f p, p.2)) :=
  hg.comp hf ⟨Code.comp Code.oracle Code.right, fun _ _ _ _ hy => by
    simpa [Code.eval_curry, PFun.some_bind] using hy⟩

/-- Postcomposing a uniformly computable map with a computable function is uniformly
computable. -/
theorem _root_.Computable.comp_uniformComputable {f : α × ι → β} {g : β → γ}
    (hg : Computable g) (hf : UniformComputable O f) :
    UniformComputable O (fun p => g (f p)) :=
  (hg.uniformComputable (O := O)).comp_fst hf

/-- Fixing the oracle index of a uniformly computable map yields a function computable in that
single oracle. -/
theorem UniformComputable.section {f : α × ι → β}
    (hf : UniformComputable O f) (i : ι) :
    ComputableIn {O i} (fun a => f (a, i)) := by
  obtain ⟨c, hc⟩ := hf
  have henc : ComputableIn {O i} (encode : α → ℕ) := (Primrec.encode (α := α)).computableIn
  unfold ComputableIn RecursiveIn at henc ⊢
  refine ((Code.recursiveIn_eval (O i) c).comp henc).of_eq fun n => ?_
  cases decode (α := α) n with
  | none =>
    simp only [Part.coe_none, Part.bind_none]
    exact Part.bind_none _
  | some a =>
    simp only [Part.coe_some, Part.bind_some, Part.map_some, encode_nat]
    exact (Part.bind_some _ _).trans (hc a i)

/-- Over a singleton oracle family, `UniformComputable` agrees with Mathlib's `ComputableIn`. -/
theorem uniformComputable_unit_iff_computableIn {O₀ : ℕ →. ℕ} {f : α → β} :
    UniformComputable (fun _ : Unit => O₀) (fun q : α × Unit => f q.1) ↔
      ComputableIn {O₀} f := by
  refine ⟨fun h => h.section (), fun h => ?_⟩
  obtain ⟨c, hc⟩ := ComputableIn.exists_code h
  exact ⟨c, fun a _ => hc a⟩

end API

end TauCeti.Oracle.Single
