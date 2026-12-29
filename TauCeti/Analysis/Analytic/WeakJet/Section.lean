/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Analytic.WeakJet.Basic
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.Analysis.Analytic.Constructions
import TauCeti.Analysis.Analytic.Determinant
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.LinearAlgebra.Dual.Annihilator

/-!
# Finitely many jets detect the value of an analytic section

Let `E x : V → W` be a family of linear maps such that for each `v : V` the family `x ↦ E x v` has
weak jets at a parameter `a`, in the sense of `TauCeti.Analysis.Analytic.WeakJet.Basic`: it is
analytic when tested on a space of functionals, and its derivatives at `a` lie in `W`. An *analytic
section* at `a` is a finite sum `x ↦ ∑ i, f i x • v i` with `v i ∈ V` and scalar functions `f i`
analytic at `a`. Applying `E x` pointwise to a section `s` gives a family with weak jets.

Even if `E a` is not injective, the jets of `x ↦ E x (s x)` at `a` can detect the value `s a`. Let
`V` be finite-dimensional, and let `E b` be injective for a single parameter `b` in a preconnected
set containing `a` on which `E` is analytic. Then there are a direction `y` and an order `n` such
that every section whose first `n` jets in the direction `y` vanish has the value `0` at `a`
(`TauCeti.exists_forall_weakJet_eq_zero_imp_apply_eq_zero`). For `V = W = 𝕜` and `E x = x`, at
`a = 0`, one jet does not suffice and two do; if `E` is identically zero and `V ≠ 0` then no number
of jets suffices, so some injectivity is needed.

This is the finite-jet argument by which Langlands realizes the constituents of a parabolically
induced representation in spaces of derivatives of Eisenstein series.

## Main definitions

* `TauCeti.analyticSections 𝕜 V a`: the space of analytic sections at `a`.

## Main results

* `TauCeti.mem_analyticSections_iff`: analytic sections are finite sums `x ↦ ∑ i, f i x • v i`.
* `TauCeti.apply_mem_of_mem_analyticSections`: an analytic family of linear maps takes analytic
  sections to analytic families.
* `TauCeti.exists_forall_weakJet_eq_zero_imp_apply_eq_zero`: finitely many jets detect the value of
  a section.

## References

* R. P. Langlands, *On the notion of an automorphic representation*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), 203–207.
-/

public section

open Filter Topology Module
open Submodule (smul_mem_weakJetFamilies)

namespace TauCeti

section Sections

variable (𝕜 : Type*) {P : Type*} (V : Type*) {W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W]

/-- The space of **analytic sections** at `a`: the functions `P → V` that are finite sums of
functions `x ↦ f x • v` with `v ∈ V` and a scalar function `f` analytic at `a`. -/
def analyticSections (a : P) : Submodule 𝕜 (P → V) :=
  Submodule.span 𝕜 {s | ∃ (f : P → 𝕜) (v : V), AnalyticAt 𝕜 f a ∧ s = fun x ↦ f x • v}

variable {𝕜 V} {a : P} {s : P → V}

theorem smul_const_mem_analyticSections {f : P → 𝕜} (hf : AnalyticAt 𝕜 f a) (v : V) :
    (fun x ↦ f x • v) ∈ analyticSections 𝕜 V a :=
  Submodule.subset_span ⟨f, v, hf, rfl⟩

/-- The analytic sections are the finite sums `x ↦ ∑ i, f i x • v i` with scalar functions `f i`
analytic at `a`. -/
theorem mem_analyticSections_iff : s ∈ analyticSections 𝕜 V a ↔
    ∃ (n : ℕ) (f : Fin n → P → 𝕜) (v : Fin n → V), (∀ i, AnalyticAt 𝕜 (f i) a) ∧
      s = fun x ↦ ∑ i, f i x • v i := by
  constructor
  · intro hs
    obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 hs
    choose f v hf hg using fun i ↦ (g i).property
    exact ⟨n, fun i x ↦ c i * f i x, v, fun i ↦ analyticAt_const.fun_mul (hf i),
      funext fun x ↦ by simp [hg, smul_smul]⟩
  · rintro ⟨n, f, v, hf, rfl⟩
    simpa [Finset.sum_fn] using
      Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) ↦ smul_const_mem_analyticSections (hf i) (v i)

/-- Constant sections are analytic. -/
theorem const_mem_analyticSections (v : V) : (fun _ ↦ v) ∈ analyticSections 𝕜 V a := by
  simpa using smul_const_mem_analyticSections (a := a) (analyticAt_const (v := (1 : 𝕜))) v

/-- **Applying a family of linear maps to a section.** Let `M` be a space of functions `P → W` that
is stable under multiplication by functions analytic at `a`. If it contains `x ↦ E x v` for every
`v : V`, then it contains `x ↦ E x (s x)` for every analytic section `s`. -/
theorem apply_mem_of_mem_analyticSections {M : Submodule 𝕜 (P → W)}
    (hM : ∀ f : P → 𝕜, AnalyticAt 𝕜 f a → ∀ φ ∈ M, (fun x ↦ f x • φ x) ∈ M) {E : P → V →ₗ[𝕜] W}
    (hE : ∀ v, (fun x ↦ E x v) ∈ M) (hs : s ∈ analyticSections 𝕜 V a) :
    (fun x ↦ E x (s x)) ∈ M := by
  induction hs using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f, v, hf, rfl⟩ := h
    simpa using hM f hf _ (hE v)
  | zero => simpa [Pi.zero_def] using M.zero_mem
  | add s t _ _ hs ht => simpa [Pi.add_def] using M.add_mem hs ht
  | smul c s _ hs => simpa [Pi.smul_def] using M.smul_mem c hs

/-- The product of an analytic section and an analytic function is an analytic section. -/
theorem smul_mem_analyticSections {f : P → 𝕜} (hf : AnalyticAt 𝕜 f a)
    (hs : s ∈ analyticSections 𝕜 V a) : (fun x ↦ f x • s x) ∈ analyticSections 𝕜 V a := by
  induction hs using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g, v, hg, rfl⟩ := h
    simpa [smul_smul] using smul_const_mem_analyticSections (hf.fun_mul hg) v
  | zero => simp [← Pi.zero_def]
  | add s t _ _ hs ht => simpa [Pi.add_def] using Submodule.add_mem _ hs ht
  | smul c s _ hs => simpa [Pi.smul_def, smul_comm c] using Submodule.smul_mem _ c hs

/-- Linear functionals take analytic sections to analytic functions. -/
theorem analyticAt_of_mem_analyticSections (hs : s ∈ analyticSections 𝕜 V a) (ℓ : Dual 𝕜 V) :
    AnalyticAt 𝕜 (fun x ↦ ℓ (s x)) a := by
  induction hs using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f, v, hf, rfl⟩ := h
    simpa using hf.fun_mul analyticAt_const
  | zero => simpa using analyticAt_const
  | add s t _ _ hs ht => simpa using hs.fun_add ht
  | smul c s _ hs => simpa using analyticAt_const.fun_mul hs

/-- An analytic section takes its values in a finitely generated subspace. -/
theorem exists_finset_forall_mem_span_of_mem_analyticSections
    (hs : s ∈ analyticSections 𝕜 V a) :
    ∃ t : Finset V, ∀ x, s x ∈ Submodule.span 𝕜 (t : Set V) := by
  classical
  obtain ⟨n, f, v, -, rfl⟩ := mem_analyticSections_iff.1 hs
  exact ⟨Finset.univ.image v, fun x ↦ Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩

end Sections

section Detection

variable {𝕜 P V W : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] {L : Submodule 𝕜 (Dual 𝕜 W)} {a : P} {E : P → V →ₗ[𝕜] W}

/-- A family of linear maps with weak jets takes analytic sections to families with weak jets. -/
theorem apply_mem_weakJetFamilies {s : P → V} (hE : ∀ v, (fun x ↦ E x v) ∈ L.weakJetFamilies a)
    (hs : s ∈ analyticSections 𝕜 V a) : (fun x ↦ E x (s x)) ∈ L.weakJetFamilies a :=
  apply_mem_of_mem_analyticSections (fun _ hf _ hφ ↦ smul_mem_weakJetFamilies hf hφ) hE hs

omit [CompleteSpace 𝕜] in
/-- A function that is analytic on a preconnected set `S` and does not vanish at some point of `S`
has finite order at `a ∈ S` along some line through `a`. If `𝕜` does not have characteristic zero,
then it is totally disconnected, the function is constant on `S`, and the order is `0`. -/
private theorem exists_eq_analyticOrderAt_line {g : P → 𝕜} {S : Set P} (hg : AnalyticOnNhd 𝕜 g S)
    (hS : IsPreconnected S) (ha : a ∈ S) {b : P} (hb : b ∈ S) (hgb : g b ≠ 0) :
    ∃ (y : P) (m : ℕ), (m : ℕ∞) = analyticOrderAt (fun t : 𝕜 ↦ g (a + t • y)) 0 ∧
      (CharZero 𝕜 ∨ m = 0) := by
  by_cases hchar : CharZero 𝕜
  · have hne : ¬ g =ᶠ[𝓝 a] 0 := fun h0 ↦
      hgb (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hS ha h0 hb)
    rw [(hg a ha).eventuallyEq_zero_iff_forall_eventuallyEq_zero_comp_add_smul] at hne
    push Not at hne
    obtain ⟨y, hy⟩ := hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 fun h ↦ hy (analyticOrderAt_eq_top.1 h)
    exact ⟨y, m, hm, .inl hchar⟩
  · have : IsUltrametricDist 𝕜 := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm <|
      by_contra fun h ↦ hchar <|
        (NormedField.toAbsoluteValue 𝕜).charZero_of_not_isNonarchimedean h
    have hab : g a = g b := (hS.image g hg.continuousOn).subsingleton
      (Set.mem_image_of_mem g ha) (Set.mem_image_of_mem g hb)
    refine ⟨0, 0, ?_, .inr rfl⟩
    rw [Nat.cast_zero, eq_comm, analyticOrderAt_eq_zero]
    exact .inr (by simpa [hab] using hgb)

/-- **Finitely many jets detect the value of a section.** Let `E x : V → W` be a family of linear
maps on a finite-dimensional space `V` that is analytic on a preconnected set `S` when tested on a
separating space `L` of functionals, and suppose that `E b` is injective for one `b ∈ S`. Then for
each `a ∈ S` at which all families `x ↦ E x v` have weak jets, there are a direction `y` and an
order `n` such that an analytic section `s` at `a` vanishes at `a` as soon as the first `n` jets at
`a` of `x ↦ E x (s x)` in the direction `y` vanish. -/
theorem exists_forall_weakJet_eq_zero_imp_apply_eq_zero [FiniteDimensional 𝕜 V]
    (hL : L.dualCoannihilator = ⊥) {S : Set P} (hS : IsPreconnected S) (ha : a ∈ S) {b : P}
    (hb : b ∈ S) (hE : ∀ v, ∀ ℓ ∈ L, AnalyticOnNhd 𝕜 (fun x ↦ ℓ (E x v)) S)
    (hEa : ∀ v, (fun x ↦ E x v) ∈ L.weakJetFamilies a) (hEb : Function.Injective (E b)) :
    ∃ (y : P) (n : ℕ), ∀ (s : P → V) (hs : s ∈ analyticSections 𝕜 V a),
      (∀ i < n, weakJet hL a y i ⟨_, apply_mem_weakJetFamilies hEa hs⟩ = 0) → s a = 0 := by
  classical
  let v := finBasis 𝕜 V
  -- Choose functionals for which the matrix `A x i j = ℓ i (E x (v j))` is the identity at `b`.
  choose ℓ hℓL hℓ using fun i ↦
    Submodule.exists_mem_comp_eq_of_dualCoannihilator_eq_bot hL hEb (v.coord i)
  let A (x : P) : Matrix _ _ 𝕜 := .of fun i j ↦ ℓ i (E x (v j))
  have hA (i j) : AnalyticOnNhd 𝕜 (fun x ↦ A x i j) S := hE _ _ (hℓL i)
  have hAb : A b = 1 := by
    ext i j
    simpa [A, Matrix.one_apply, Finsupp.single_apply, eq_comm] using
      LinearMap.congr_fun (hℓ i) (v j)
  -- Its determinant has finite order `m` along some line through `a`.
  obtain ⟨y, m, hm, hchar⟩ := exists_eq_analyticOrderAt_line (g := fun x ↦ (A x).det)
    (fun x hx ↦ AnalyticAt.matrix_det fun i j ↦ hA i j x hx) hS ha hb (by simp [hAb])
  have hAy (i j) : AnalyticAt 𝕜 (fun t : 𝕜 ↦ A (a + t • y) i j) 0 := (hA i j a ha).comp_add_smul y
  refine ⟨y, m + 1, fun s hs hjet ↦ v.ext_elem fun j ↦ ?_⟩
  have hc (j) : AnalyticAt 𝕜 (fun t : 𝕜 ↦ v.repr (s (a + t • y)) j) 0 :=
    (analyticAt_of_mem_analyticSections hs (v.coord j)).comp_add_smul y
  have hAc (i) (t : 𝕜) : (A (a + t • y)).mulVec (v.repr (s (a + t • y))) i =
      ℓ i (E (a + t • y) (s (a + t • y))) := by
    conv_rhs => rw [← v.sum_repr (s (a + t • y)), map_sum, map_sum]
    simp [A, Matrix.mulVec, dotProduct, mul_comm]
  have hc0 := AnalyticAt.apply_eq_zero_of_analyticOrderAt_det_lt hAy hc (n := m + 1)
    (by rw [← hm]; exact_mod_cast m.lt_succ_self) fun i ↦ by
      simp_rw [hAc]
      obtain hchar | rfl := hchar
      · exact (forall_weakJet_eq_zero_iff hL y (m + 1) _).1 hjet _ (hℓL i)
      -- For `m = 0` the only condition is that `E a (s a)` vanishes.
      have h0 : E a (s a) = 0 := (weakJet_zero hL y _).symm.trans (hjet 0 one_pos)
      rw [zero_add, Nat.cast_one, Order.one_le_iff_pos, pos_iff_ne_zero,
        analyticOrderAt_ne_zero]
      exact ⟨(Submodule.analyticAt_of_mem_weakJetFamilies
        (apply_mem_weakJetFamilies hEa hs) (hℓL i)).comp_add_smul y, by simp [h0]⟩
  simpa using congrFun hc0 j

end Detection

end TauCeti
