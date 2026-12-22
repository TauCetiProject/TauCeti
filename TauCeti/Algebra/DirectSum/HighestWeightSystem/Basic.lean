/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# Uniqueness of simple highest-weight modules with given commutation relations

Let `M` be a vector space graded by an abelian group `Q`, with operators `Eᵢ^(n)` and `Fᵢ^(n)` of
degrees `n αᵢ` and `-n αᵢ`, where `Eᵢ^(0) = Fᵢ^(0) = 1`. Suppose that `Eᵢ^(a)` commutes with
`Fⱼ^(b)` for `i ≠ j`, that `Eᵢ^(a) Fᵢ^(b)` is a combination of the `Fᵢ^(b-t) Eᵢ^(a-t)` with
prescribed coefficients on each graded piece, that `M` has no proper nonzero graded subspace stable
under the operators, and that a nonzero vector of degree `λ` is killed by the `Eᵢ^(n)`, `n ≥ 1`. If
the `αᵢ` are linearly independent, then `M` with its operators is determined up to isomorphism by
`λ` and the coefficients.

No relation among the `Fᵢ^(n)`, or among the `Eᵢ^(n)`, is needed. The isomorphism is the subspace of
`M × M'` spanned by the pairs of vectors obtained from the two highest-weight vectors by the same
word in the `Fᵢ^(n)`.

## Main definitions

* `TauCeti.IsHighestWeightSystem`: the hypotheses above.

## Main results

* `TauCeti.IsHighestWeightSystem.existsUnique_linearEquiv`: the uniqueness theorem.
-/

public section

open Finset DirectSum

namespace TauCeti

variable {ι Q k M M' : Type*} [AddCommGroup Q] [DecidableEq Q] [Field k] [AddCommGroup M]
  [Module k M] [AddCommGroup M'] [Module k M']

/-- Operators `Eᵢ^(n)` and `Fᵢ^(n)` on a graded vector space `M` of degrees `n αᵢ` and `-n αᵢ`, with
`Eᵢ^(0) = Fᵢ^(0) = 1` and the commutation coefficients `c`, making `M` graded-simple with
highest-weight vector `m` of degree `λ`. -/
structure IsHighestWeightSystem (α : ι → Q) (c : ι → Q → ℕ → ℕ → ℕ → k)
    (G : InternalGrading k M Q) (E F : ι → ℕ → M →ₗ[k] M) (lam : Q) (m : M) : Prop where
  /-- `Fᵢ^(0) = 1`. -/
  f_zero (i : ι) (x : M) : F i 0 x = x
  /-- `Eᵢ^(0) = 1`. -/
  e_zero (i : ι) (x : M) : E i 0 x = x
  /-- `Eᵢ^(n)` has degree `n αᵢ`. -/
  e_mem {μ : Q} {x : M} (hx : x ∈ G.piece μ) (i : ι) (n : ℕ) : E i n x ∈ G.piece (μ + n • α i)
  /-- `Fᵢ^(n)` has degree `-n αᵢ`. -/
  f_mem {μ : Q} {x : M} (hx : x ∈ G.piece μ) (i : ι) (n : ℕ) : F i n x ∈ G.piece (μ - n • α i)
  /-- `Eᵢ^(a)` and `Fⱼ^(b)` commute for `i ≠ j`. -/
  e_f_of_ne {μ : Q} {x : M} (hx : x ∈ G.piece μ) {i j : ι} (hij : i ≠ j) (a b : ℕ) :
    E i a (F j b x) = F j b (E i a x)
  /-- The commutation relation of `Eᵢ^(a)` and `Fᵢ^(b)`. -/
  e_f_self {μ : Q} {x : M} (hx : x ∈ G.piece μ) (i : ι) (a b : ℕ) :
    E i a (F i b x) = ∑ t ∈ range (min a b + 1), c i μ a b t • F i (b - t) (E i (a - t) x)
  /-- `m` has degree `λ`. -/
  mem : m ∈ G.piece lam
  /-- `m` is nonzero. -/
  ne_zero : m ≠ 0
  /-- `m` is killed by the `Eᵢ^(n)`, `n ≥ 1`. -/
  e_apply (i : ι) (n : ℕ) : E i (n + 1) m = 0
  /-- `M` is graded-simple. -/
  eq_bot_or_eq_top (N : Submodule k M) (hE : ∀ i n, ∀ x ∈ N, E i n x ∈ N)
    (hF : ∀ i n, ∀ x ∈ N, F i n x ∈ N) (hN : ∀ x ∈ N, ∀ μ, (decompose G.piece x μ : M) ∈ N) :
    N = ⊥ ∨ N = ⊤

namespace IsHighestWeightSystem

/-- The vector obtained from `m` by a word in the operators `Fᵢ^(n)`, `n ≥ 1`. -/
private def word (F : ι → ℕ → M →ₗ[k] M) (m : M) (a : List (ι × ℕ+)) : M :=
  a.foldr (fun p x => F p.1 p.2 x) m

private theorem word_cons (F : ι → ℕ → M →ₗ[k] M) (m : M) (p : ι × ℕ+) (a : List (ι × ℕ+)) :
    word F m (p :: a) = F p.1 p.2 (word F m a) := rfl

private def wordWeight (α : ι → Q) (a : List (ι × ℕ+)) : Q := (a.map fun p => (p.2 : ℕ) • α p.1).sum

omit [DecidableEq Q] in
private theorem wordWeight_cons (α : ι → Q) (p : ι × ℕ+) (a : List (ι × ℕ+)) :
    wordWeight α (p :: a) = (p.2 : ℕ) • α p.1 + wordWeight α a := by simp [wordWeight]

omit [DecidableEq Q] in
private theorem wordWeight_cons_ne_zero {α : ι → Q} (hα : LinearIndependent ℤ α) (p : ι × ℕ+)
    (a : List (ι × ℕ+)) : wordWeight α (p :: a) ≠ 0 := by
  classical
  let deg (a : List (ι × ℕ+)) : ι →₀ ℕ := (a.map fun p => Finsupp.single p.1 (p.2 : ℕ)).sum
  have hcons (p a) : deg (p :: a) = Finsupp.single p.1 (p.2 : ℕ) + deg a := by simp [deg]
  have hdeg (a) : Finsupp.linearCombination ℤ α ((deg a).mapRange (Nat.cast) (by simp)) =
      wordWeight α a := by
    induction a with
    | nil => simp [deg, wordWeight]
    | cons p a ih =>
      rw [hcons, Finsupp.mapRange_add (by simp), map_add, ih, wordWeight_cons]
      simp
  intro h
  rw [← hdeg, ← map_zero (Finsupp.linearCombination ℤ α)] at h
  have h1 := DFunLike.congr_fun (hα h) p.1
  have h2 := p.2.pos
  simp only [Finsupp.mapRange_apply, FunLike.coe_zero, Pi.zero_apply, hcons,
    _root_.add_apply, Finsupp.single_eq_same, Nat.cast_eq_zero] at h1
  omega

variable {α : ι → Q} {c : ι → Q → ℕ → ℕ → ℕ → k} {G : InternalGrading k M Q}
  {G' : InternalGrading k M' Q} {E F : ι → ℕ → M →ₗ[k] M} {E' F' : ι → ℕ → M' →ₗ[k] M'} {lam : Q}
  {m : M} {m' : M'}

private theorem word_mem (h : IsHighestWeightSystem α c G E F lam m) (a : List (ι × ℕ+)) :
    word F m a ∈ G.piece (lam - wordWeight α a) := by
  induction a with
  | nil => simpa [word, wordWeight] using h.mem
  | cons p a ih =>
    rw [word_cons, wordWeight_cons, add_comm, ← sub_sub]
    exact h.f_mem ih _ _

/-- The span of the pairs of vectors given by the same word. -/
private def pairSpan (F : ι → ℕ → M →ₗ[k] M) (F' : ι → ℕ → M' →ₗ[k] M') (m : M) (m' : M') :
    Submodule k (M × M') :=
  Submodule.span k (Set.range fun a => (word F m a, word F' m' a))

private theorem pairSpan_f (h : IsHighestWeightSystem α c G E F lam m)
    (h' : IsHighestWeightSystem α c G' E' F' lam m') (i : ι) (n : ℕ) {z : M × M'}
    (hz : z ∈ pairSpan F F' m m') : (F i n z.1, F' i n z.2) ∈ pairSpan F F' m m' := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · rwa [h.f_zero, h'.f_zero]
  suffices hle : pairSpan F F' m m' ≤ (pairSpan F F' m m').comap ((F i n).prodMap (F' i n)) from
    hle hz
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, rfl⟩
  exact Submodule.subset_span ⟨(i, ⟨n, hn⟩) :: a, rfl⟩

private theorem pairSpan_e (h : IsHighestWeightSystem α c G E F lam m)
    (h' : IsHighestWeightSystem α c G' E' F' lam m') (i : ι) (n : ℕ) {z : M × M'}
    (hz : z ∈ pairSpan F F' m m') : (E i n z.1, E' i n z.2) ∈ pairSpan F F' m m' := by
  suffices hle : pairSpan F F' m m' ≤ (pairSpan F F' m m').comap ((E i n).prodMap (E' i n)) from
    hle hz
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, rfl⟩
  change (E i n (word F m a), E' i n (word F' m' a)) ∈ pairSpan F F' m m'
  induction a generalizing n with
  | nil =>
    obtain _ | n := n
    · rw [h.e_zero, h'.e_zero]
      exact Submodule.subset_span ⟨[], rfl⟩
    · change (E i (n + 1) m, E' i (n + 1) m') ∈ _
      rw [h.e_apply, h'.e_apply]
      exact zero_mem _
  | cons p a ih =>
    obtain ⟨j, b⟩ := p
    rw [word_cons, word_cons]
    dsimp only
    obtain rfl | hij := eq_or_ne i j
    · rw [h.e_f_self (h.word_mem a), h'.e_f_self (h'.word_mem a)]
      have h2 := sum_mem (t := range (min n b + 1)) fun t _ => Submodule.smul_mem _
        (c i (lam - wordWeight α a) n b t) (pairSpan_f h h' i (b - t) (ih (n - t)))
      convert h2 using 1
      exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
    · rw [h.e_f_of_ne (h.word_mem a) hij, h'.e_f_of_ne (h'.word_mem a) hij]
      exact pairSpan_f h h' j _ (ih n)

/-- The span of pairs is graded. -/
private theorem pairSpan_decompose (h : IsHighestWeightSystem α c G E F lam m)
    (h' : IsHighestWeightSystem α c G' E' F' lam m') (μ : Q) {z : M × M'}
    (hz : z ∈ pairSpan F F' m m') :
    ((decompose G.piece z.1 μ : M), (decompose G'.piece z.2 μ : M')) ∈ pairSpan F F' m m' := by
  suffices hle : pairSpan F F' m m' ≤ (pairSpan F F' m m').comap
      ((G.piece μ).subtype ∘ₗ component k Q _ μ ∘ₗ (decomposeLinearEquiv G.piece).toLinearMap
        |>.prodMap ((G'.piece μ).subtype ∘ₗ component k Q _ μ ∘ₗ
          (decomposeLinearEquiv G'.piece).toLinearMap)) from hle hz
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, rfl⟩
  change ((decompose G.piece (word F m a) μ : M), (decompose G'.piece (word F' m' a) μ : M')) ∈
    pairSpan F F' m m'
  obtain rfl | hμ := eq_or_ne (lam - wordWeight α a) μ
  · rw [decompose_of_mem_same _ (h.word_mem a), decompose_of_mem_same _ (h'.word_mem a)]
    exact Submodule.subset_span ⟨a, rfl⟩
  · rw [decompose_of_mem_ne _ (h.word_mem a) hμ, decompose_of_mem_ne _ (h'.word_mem a) hμ]
    exact zero_mem _

/-- In degree `λ` the span of pairs is the line of `(m, m')`. -/
private theorem pairSpan_top (hα : LinearIndependent ℤ α)
    (h : IsHighestWeightSystem α c G E F lam m) (h' : IsHighestWeightSystem α c G' E' F' lam m')
    {z : M × M'} (hz : z ∈ pairSpan F F' m m') :
    ∃ r : k, (decompose G.piece z.1 lam : M) = r • m ∧
      (decompose G'.piece z.2 lam : M') = r • m' := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, rfl⟩ := hz
    dsimp only
    obtain _ | ⟨p, a⟩ := a
    · refine ⟨1, ?_, ?_⟩
      · rw [one_smul]; exact decompose_of_mem_same G.piece h.mem
      · rw [one_smul]; exact decompose_of_mem_same G'.piece h'.mem
    · have hne : lam - wordWeight α (p :: a) ≠ lam := fun h0 =>
        wordWeight_cons_ne_zero hα p a (sub_eq_self.1 h0)
      exact ⟨0, by rw [zero_smul, decompose_of_mem_ne _ (h.word_mem _) hne],
        by rw [zero_smul, decompose_of_mem_ne _ (h'.word_mem _) hne]⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, h1, h2⟩ := hx
    obtain ⟨r', h1', h2'⟩ := hy
    exact ⟨r + r', by simp [add_smul, h1, h1'], by simp [add_smul, h2, h2']⟩
  | smul s x _ hx =>
    obtain ⟨r, h1, h2⟩ := hx
    refine ⟨s * r, ?_, ?_⟩
    · rw [Prod.smul_fst, decompose_smul, DirectSum.smul_apply, Submodule.coe_smul, h1, mul_smul]
    · rw [Prod.smul_snd, decompose_smul, DirectSum.smul_apply, Submodule.coe_smul, h2, mul_smul]

/-- The span of pairs is the graph of a function: `(0, y)` lies in it only for `y = 0`. -/
private theorem eq_zero_of_mk_zero_mem_pairSpan (hα : LinearIndependent ℤ α)
    (h : IsHighestWeightSystem α c G E F lam m) (h' : IsHighestWeightSystem α c G' E' F' lam m')
    {y : M'} (hy : (0, y) ∈ pairSpan F F' m m') : y = 0 := by
  suffices h0 : (pairSpan F F' m m').comap (LinearMap.inr k M M') = ⊥ from
    (Submodule.mem_bot k).1 (h0 ▸ hy)
  refine (h'.eq_bot_or_eq_top _ (fun i n y hy => ?_) (fun i n y hy => ?_)
    (fun y hy μ => ?_)).resolve_right fun h0 => ?_
  · simpa using pairSpan_e h h' i n hy
  · simpa using pairSpan_f h h' i n hy
  · simpa using pairSpan_decompose h h' μ hy
  · obtain ⟨r, h1, h2⟩ := pairSpan_top hα h h'
      (h0 ▸ Submodule.mem_top : m' ∈ (pairSpan F F' m m').comap (LinearMap.inr k M M'))
    have hr : r = 0 := by simpa [h.ne_zero] using h1.symm
    rw [hr, zero_smul, LinearMap.inr_apply, decompose_of_mem_same _ h'.mem] at h2
    exact h'.ne_zero h2

/-- Every vector of `M` is the first component of an element of the span of pairs. -/
private theorem exists_mk_mem_pairSpan (h : IsHighestWeightSystem α c G E F lam m)
    (h' : IsHighestWeightSystem α c G' E' F' lam m') (x : M) :
    ∃ y, (x, y) ∈ pairSpan F F' m m' := by
  suffices h0 : (pairSpan F F' m m').map (LinearMap.fst k M M') = ⊤ by
    obtain ⟨⟨_, y⟩, hz, rfl⟩ := h0 ▸ Submodule.mem_top (x := x)
    exact ⟨y, hz⟩
  have hm : (m, m') ∈ pairSpan F F' m m' := Submodule.subset_span ⟨[], rfl⟩
  refine (h.eq_bot_or_eq_top _ ?_ ?_ ?_).resolve_left fun h0 => h.ne_zero ?_
  · rintro i n _ ⟨z, hz, rfl⟩
    exact ⟨_, pairSpan_e h h' i n hz, rfl⟩
  · rintro i n _ ⟨z, hz, rfl⟩
    exact ⟨_, pairSpan_f h h' i n hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ μ
    exact ⟨_, pairSpan_decompose h h' μ hz, rfl⟩
  · exact (Submodule.mem_bot k).1 (h0 ▸ ⟨_, hm, rfl⟩)

omit [AddCommGroup Q] [DecidableEq Q] in
private theorem swap_mem_pairSpan {z : M × M'} (hz : z ∈ pairSpan F F' m m') :
    z.swap ∈ pairSpan F' F m' m := by
  suffices hle : pairSpan F F' m m' ≤
      (pairSpan F' F m' m).comap (LinearEquiv.prodComm k M M').toLinearMap from hle hz
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, rfl⟩
  exact Submodule.subset_span ⟨a, rfl⟩

/-- The span of pairs lies in the graph of every map that sends `m` to `m'` and commutes with the
`Fᵢ^(n)`. -/
private theorem apply_fst_eq_snd {e : M →ₗ[k] M'} (he : e m = m')
    (heF : ∀ i n x, e (F i n x) = F' i n (e x)) {z : M × M'} (hz : z ∈ pairSpan F F' m m') :
    e z.1 = z.2 := by
  suffices hle : pairSpan F F' m m' ≤
      LinearMap.eqLocus (e ∘ₗ LinearMap.fst k M M') (LinearMap.snd k M M') from hle hz
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, rfl⟩
  change e (word F m a) = word F' m' a
  induction a with
  | nil => exact he
  | cons p a ih => rw [word_cons, word_cons, heF, ih]

/-- **Uniqueness of simple highest-weight modules.** Two graded vector spaces with operators
`Eᵢ^(n)`, `Fᵢ^(n)` that satisfy `IsHighestWeightSystem` for the same degrees `αᵢ`, the same
commutation coefficients and the same highest weight are isomorphic, if the `αᵢ` are linearly
independent. There is exactly one isomorphism compatible with the operators, the gradings and the
highest-weight vectors. -/
theorem existsUnique_linearEquiv (hα : LinearIndependent ℤ α)
    (h : IsHighestWeightSystem α c G E F lam m)
    (h' : IsHighestWeightSystem α c G' E' F' lam m') :
    ∃! e : M ≃ₗ[k] M', e m = m' ∧ (∀ i n x, e (E i n x) = E' i n (e x)) ∧
      (∀ i n x, e (F i n x) = F' i n (e x)) ∧ ∀ μ x, x ∈ G.piece μ ↔ e x ∈ G'.piece μ := by
  let P := pairSpan F F' m m'
  have h1 : Function.Bijective (LinearMap.fst k M M' ∘ₗ P.subtype) := by
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun x => ?_⟩
    · rintro ⟨⟨x, y⟩, hz⟩ (rfl : x = 0)
      exact Subtype.ext (Prod.ext rfl (eq_zero_of_mk_zero_mem_pairSpan hα h h' hz))
    · obtain ⟨y, hy⟩ := exists_mk_mem_pairSpan h h' x
      exact ⟨⟨_, hy⟩, rfl⟩
  have h2 : Function.Bijective (LinearMap.snd k M M' ∘ₗ P.subtype) := by
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun y => ?_⟩
    · rintro ⟨⟨x, y⟩, hz⟩ (rfl : y = 0)
      exact Subtype.ext
        (Prod.ext (eq_zero_of_mk_zero_mem_pairSpan hα h' h (swap_mem_pairSpan hz)) rfl)
    · obtain ⟨x, hx⟩ := exists_mk_mem_pairSpan h' h y
      exact ⟨⟨_, swap_mem_pairSpan hx⟩, rfl⟩
  let e₁ := LinearEquiv.ofBijective _ h1
  let e₂ := LinearEquiv.ofBijective _ h2
  let e := e₁.symm.trans e₂
  have heP (x : M) : (x, e x) ∈ P := by
    have h3 : ((e₁.symm x : P) : M × M').1 = x := e₁.apply_symm_apply x
    have h4 : ((e₁.symm x : P) : M × M').2 = e x := rfl
    rw [← h4]
    nth_rw 1 [← h3]
    exact (e₁.symm x).property
  have heq {x : M} {y : M'} (hz : (x, y) ∈ P) : e x = y := by
    have h3 : e₁.symm x = ⟨(x, y), hz⟩ := e₁.symm_apply_eq.2 rfl
    change e₂ (e₁.symm x) = y
    rw [h3]
    rfl
  have hdec (μ : Q) (x : M) : e (decompose G.piece x μ) = decompose G'.piece (e x) μ :=
    heq (pairSpan_decompose h h' μ (heP x))
  refine ⟨e, ⟨heq (Submodule.subset_span ⟨[], rfl⟩), fun i n x => heq (pairSpan_e h h' i n (heP x)),
    fun i n x => heq (pairSpan_f h h' i n (heP x)), fun μ x => ⟨fun hx => ?_, fun hx => ?_⟩⟩,
    fun e' he' => LinearEquiv.ext fun x =>
      apply_fst_eq_snd (e := e'.toLinearMap) he'.1 he'.2.2.1 (heP x)⟩
  · rw [← decompose_of_mem_same _ hx, hdec]
    exact (decompose G'.piece (e x) μ).property
  · have h3 := hdec μ x
    rw [decompose_of_mem_same _ hx] at h3
    rw [← e.injective h3]
    exact (decompose G.piece x μ).property

end IsHighestWeightSystem

end TauCeti
