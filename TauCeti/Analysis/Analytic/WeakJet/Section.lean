/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Analytic.WeakJet.Basic
import TauCeti.Analysis.Analytic.Constructions
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.LinearAlgebra.Dual.Annihilator

/-!
# Finitely many jets detect the value of an analytic section

Let `E x : V → W` be a family of linear maps depending analytically on a parameter `x`, where
analyticity in `W` is tested on a space of functionals as in
`TauCeti.Analysis.Analytic.WeakJet.Basic`. An *analytic section* at `a` is a finite sum
`x ↦ ∑ i, f i x • v i` with `v i ∈ V` and scalar functions `f i` analytic at `a`. Applying `E x`
pointwise to a section `s` gives a family with weak jets.

Even if `E a` is not injective, the jets of `x ↦ E x (s x)` at `a` can detect the value `s a`. Let
`F` be a finite-dimensional subspace of `V` on which `E b` is injective for a single parameter `b`,
in a preconnected set containing `a` on which `E` is analytic. Then there are a direction `y` and an
order `n` such that every section with values in `F` whose first `n` jets in the direction `y`
vanish has the value `0` at `a` (`TauCeti.exists_forall_weakJet_eq_zero_imp_apply_eq_zero`). For
`V = W = 𝕜` and `E x = x`, at `a = 0`, one jet does not suffice and two do; if `E` is identically
zero then no number of jets suffices, so some injectivity is needed.

This is the finite-jet argument by which Langlands realizes the constituents of a parabolically
induced representation in spaces of derivatives of Eisenstein series.

## Main definitions

* `TauCeti.analyticSections 𝕜 V a`: the space of analytic sections at `a`.

## Main results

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
  induction hs using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f, v, -, rfl⟩ := h
    exact ⟨{v}, fun x ↦ Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩
  | zero => exact ⟨∅, fun x ↦ zero_mem _⟩
  | add s t _ _ hs ht =>
    obtain ⟨u, hu⟩ := hs
    obtain ⟨u', hu'⟩ := ht
    refine ⟨u ∪ u', fun x ↦ ?_⟩
    rw [Finset.coe_union, Submodule.span_union]
    exact Submodule.add_mem_sup (hu x) (hu' x)
  | smul c s _ hs =>
    obtain ⟨u, hu⟩ := hs
    exact ⟨u, fun x ↦ Submodule.smul_mem _ c (hu x)⟩

end Sections

section Detection

variable {𝕜 P V W : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] {L : Submodule 𝕜 (Dual 𝕜 W)} {a : P} {E : P → V →ₗ[𝕜] W}

/-- A family of linear maps with weak jets takes analytic sections to families with weak jets. -/
theorem apply_mem_weakJetFamilies {s : P → V} (hE : ∀ v, (fun x ↦ E x v) ∈ weakJetFamilies L a)
    (hs : s ∈ analyticSections 𝕜 V a) : (fun x ↦ E x (s x)) ∈ weakJetFamilies L a :=
  apply_mem_of_mem_analyticSections (fun _ hf _ hφ ↦ smul_mem_weakJetFamilies hf hφ) hE hs

omit [CompleteSpace 𝕜] in
/-- If a separating space `L` of functionals and an injective linear map `T` with finite-dimensional
source are given, then every functional on the source is the pullback of one in `L`. -/
private theorem exists_mem_comp_eq (hL : L.dualCoannihilator = ⊥) {F : Type*} [AddCommGroup F]
    [Module 𝕜 F] [FiniteDimensional 𝕜 F] {T : F →ₗ[𝕜] W} (hT : Function.Injective T)
    (φ : Dual 𝕜 F) : ∃ ℓ ∈ L, ℓ ∘ₗ T = φ := by
  have h : (L.map T.dualMap).dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv ↦ hT ?_
    rw [map_zero, ← Submodule.mem_bot 𝕜, ← hL, Submodule.mem_dualCoannihilator]
    exact fun ℓ hℓ ↦ (Submodule.mem_dualCoannihilator v).1 hv _ (Submodule.mem_map_of_mem hℓ)
  rw [Submodule.dualCoannihilator_eq_bot_iff] at h
  exact Submodule.mem_map.1 (h ▸ Submodule.mem_top (x := φ))

omit [CompleteSpace 𝕜] in
/-- The determinant step of the detection theorem. If the order of `det A` at `0` is less than `n`,
while all entries of `A *ᵥ c` have order at least `n`, then `c` vanishes at `0`. -/
private theorem apply_eq_zero_of_analyticOrderAt_det_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : 𝕜 → Matrix ι ι 𝕜} {c : 𝕜 → ι → 𝕜} {n : ℕ}
    (hA : ∀ i j, AnalyticAt 𝕜 (fun t ↦ A t i j) 0) (hc : ∀ i, AnalyticAt 𝕜 (fun t ↦ c t i) 0)
    (hdet : analyticOrderAt (fun t ↦ (A t).det) 0 < n)
    (h : ∀ i, n ≤ analyticOrderAt (fun t ↦ (A t).mulVec (c t) i) 0) : c 0 = 0 := by
  funext i
  by_contra hi
  -- Cramer's rule: `det A * c i` is a combination of the entries of `A *ᵥ c`.
  have hcramer (t : 𝕜) : (A t).det * c t i = ∑ j, (A t).adjugate i j * (A t).mulVec (c t) j := by
    have := congrFun (Matrix.mulVec_mulVec (c t) (A t).adjugate (A t)) i
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at this
    exact this.symm
  have hO : (fun t ↦ (A t).det * c t i) =O[𝓝 0] fun t : 𝕜 ↦ (t - 0) ^ n := by
    simp_rw [hcramer]
    refine Asymptotics.IsBigO.fun_sum fun j _ ↦ ?_
    simpa using ((AnalyticAt.matrix_adjugate hA i j).continuousAt.isBigO_one 𝕜).mul
      ((AnalyticAt.matrix_mulVec_apply hA hc j).natCast_le_analyticOrderAt_iff_isBigO.1 (h j))
  have hdet' := AnalyticAt.matrix_det hA
  refine hdet.not_ge ?_
  rw [← add_zero (analyticOrderAt _ _), ← (hc i).analyticOrderAt_eq_zero.2 hi,
    ← analyticOrderAt_mul hdet' (hc i)]
  exact (hdet'.mul (hc i)).natCast_le_analyticOrderAt_iff_isBigO.2 hO

/-- **Finitely many jets detect the value of a section.** Let `E x : V → W` be a family of linear
maps that is analytic on a preconnected set `S` when tested on a separating space `L` of
functionals, and let `F` be a finite-dimensional subspace of `V` on which `E b` is injective for one
`b ∈ S`. Then for each `a ∈ S` there are a direction `y` and an order `n` such that an analytic
section `s` at `a` with values in `F` vanishes at `a` as soon as the first `n` jets at `a` of
`x ↦ E x (s x)` in the direction `y` vanish. -/
theorem exists_forall_weakJet_eq_zero_imp_apply_eq_zero [CharZero 𝕜]
    (hL : L.dualCoannihilator = ⊥) {S : Set P} (hS : IsPreconnected S) (ha : a ∈ S) {b : P}
    (hb : b ∈ S) (hE : ∀ v, ∀ ℓ ∈ L, AnalyticOnNhd 𝕜 (fun x ↦ ℓ (E x v)) S)
    (hEa : ∀ v, (fun x ↦ E x v) ∈ weakJetFamilies L a) {F : Submodule 𝕜 V} [FiniteDimensional 𝕜 F]
    (hF : Disjoint F (E b).ker) :
    ∃ (y : P) (n : ℕ), ∀ (s : P → V) (hs : s ∈ analyticSections 𝕜 V a), (∀ᶠ x in 𝓝 a, s x ∈ F) →
      (∀ i < n, weakJet hL a y i ⟨_, apply_mem_weakJetFamilies hEa hs⟩ = 0) → s a = 0 := by
  classical
  let v := finBasis 𝕜 F
  -- Choose functionals for which the matrix `A x i j = ℓ i (E x (v j))` is the identity at `b`.
  choose ℓ hℓL hℓ using fun i ↦ exists_mem_comp_eq hL (T := E b ∘ₗ F.subtype)
    (LinearMap.injective_domRestrict_iff.2 hF) (v.coord i)
  let A (x : P) : Matrix _ _ 𝕜 := .of fun i j ↦ ℓ i (E x (v j))
  have hA (i j) : AnalyticOnNhd 𝕜 (fun x ↦ A x i j) S := hE _ _ (hℓL i)
  have hAb : A b = 1 := by
    ext i j
    simpa [A, Matrix.one_apply, Finsupp.single_apply, eq_comm] using
      LinearMap.congr_fun (hℓ i) (v j)
  -- Its determinant is not identically zero near `a`, hence not on some line through `a`.
  have hdet : ¬ (fun x ↦ (A x).det) =ᶠ[𝓝 a] 0 := fun h0 ↦ by
    have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun x hx ↦ AnalyticAt.matrix_det fun i j ↦ hA i j x hx) hS ha h0 hb
    simp [hAb] at this
  rw [(AnalyticAt.matrix_det fun i j ↦ hA i j a ha)
    |>.eventuallyEq_zero_iff_forall_eventuallyEq_zero_comp_add_smul] at hdet
  push Not at hdet
  obtain ⟨y, hy⟩ := hdet
  have hAy (i j) : AnalyticAt 𝕜 (fun t : 𝕜 ↦ A (a + t • y) i j) 0 := (hA i j a ha).comp_add_smul y
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 fun h ↦ hy (analyticOrderAt_eq_top.1 h)
  refine ⟨y, m + 1, fun s hs hsF hjet ↦ ?_⟩
  -- Write `s` in coordinates, using a projection of `V` onto `F`.
  obtain ⟨p, hp⟩ := F.subtype.exists_leftInverse_of_injective F.ker_subtype
  have hpF {u : V} (hu : u ∈ F) : (p u : V) = u :=
    congrArg Subtype.val (LinearMap.congr_fun hp ⟨u, hu⟩)
  let c (x : P) (j) : 𝕜 := v.coord j (p (s x))
  have hc (j) : AnalyticAt 𝕜 (fun t : 𝕜 ↦ c (a + t • y) j) 0 :=
    (analyticAt_of_mem_analyticSections hs (v.coord j ∘ₗ p)).comp_add_smul y
  have hline : Tendsto (fun t : 𝕜 ↦ a + t • y) (𝓝 0) (𝓝 a) := by
    simpa using (by fun_prop : Continuous fun t : 𝕜 ↦ a + t • y).tendsto 0
  have hAc (i) : (fun t : 𝕜 ↦ ℓ i (E (a + t • y) (s (a + t • y)))) =ᶠ[𝓝 0]
      fun t ↦ (A (a + t • y)).mulVec (c (a + t • y)) i := by
    filter_upwards [hline.eventually hsF] with t ht
    have := (ℓ i ∘ₗ E (a + t • y) ∘ₗ F.subtype).congr_arg (v.sum_repr (p (s (a + t • y))))
    rw [map_sum] at this
    simpa only [map_smul, LinearMap.comp_apply, Submodule.subtype_apply, hpF ht, smul_eq_mul,
      A, c, Matrix.mulVec, dotProduct, Matrix.of_apply, Basis.coord_apply, mul_comm] using this.symm
  have hc0 := apply_eq_zero_of_analyticOrderAt_det_lt hAy hc (n := m + 1)
    (by rw [← hm]; exact_mod_cast m.lt_succ_self) fun i ↦ by
      rw [← analyticOrderAt_congr (hAc i)]
      exact (forall_weakJet_eq_zero_iff hL y (m + 1) _).1 hjet _ (hℓL i)
  have hps : p (s a) = 0 := v.ext_elem fun j ↦ by simpa [c] using congrFun hc0 j
  rw [← hpF hsF.self_of_nhds, hps, Submodule.coe_zero]

end Detection

end TauCeti
