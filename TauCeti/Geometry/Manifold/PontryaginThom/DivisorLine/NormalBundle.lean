/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Core.ContinuousLocalEquations
import TauCeti.Topology.Algebra.GroupWithZero
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The line bundle `𝒪(Σ mᵢ Cᵢ)` of the cores of tubes on line bundles

Let `N i` be line bundles over spaces `S i`, over a nontrivially normed field `𝕜`, and let
`Φ i : N i → B` be open embeddings of their total spaces, tubes around the maps `f i : S i → B`
given by the zero sections. Suppose that the cores `Cᵢ = f i (S i)` are closed, pairwise disjoint
and locally finite; the tubes themselves may overlap. For natural numbers `m i`, this file
constructs the line bundle `𝒪(Σ mᵢ Cᵢ)` with its canonical section, from local equations
(`TauCeti.tubeLocalEquations`): the equation is `1` off the cores, and near a point of `Cᵢ` it is
`v ^ mᵢ`, for the fibre coordinate `v` of the tube `Φ i` in a local trivialization of `N i`
(`TauCeti.tubeFiberCoord`). Two trivializations of `N i` change `v` by a factor vanishing nowhere,
so the equations differ by such factors.

The canonical section vanishes exactly on the cores with `mᵢ ≠ 0`
(`TauCeti.tubeLocalEquations_canonicalSection_eq_zero_iff`). For framed tubes with disjoint
images in the complex case, that is for trivial bundles `N i`, compare `TauCeti.tubeDivisorCore`.
The bundles `N i` are arbitrary here, which is needed for the normal bundles of closed curves of
nonzero self-intersection.

## Main definitions

* `TauCeti.tubeFiberCoord`: the fibre coordinate of a tube in a local trivialization.
* `TauCeti.tubeLocalEquations`: the local equations of `Σ mᵢ Cᵢ`, whose line bundle
  `TauCeti.ContinuousLocalEquations.core` is `𝒪(Σ mᵢ Cᵢ)`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1,
  Section 1 (the line bundle of a divisor and its canonical section).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5.
-/

public section

noncomputable section

open Bundle Function Set Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} [TopologicalSpace B]

/-! ### The fibre coordinate of a tube -/

section Coord

variable {S : Type*} [TopologicalSpace S] {N : S → Type*} [TopologicalSpace (TotalSpace 𝕜 N)]
  [∀ x, TopologicalSpace (N x)] [FiberBundle 𝕜 N] {Φ : TotalSpace 𝕜 N → B}

variable (Φ) in
/-- The **fibre coordinate** of a tube `Φ : N → B` on a line bundle `N` at `x`: the point `Φ v` goes
to the coordinate of `v` in the preferred trivialization of `N` at `x`, and the points outside the
tube go to `1`. -/
def tubeFiberCoord (x : S) : B → 𝕜 :=
  extend Φ (fun v ↦ (trivializationAt 𝕜 N x v).2) 1

omit [TopologicalSpace B] in
@[simp]
theorem tubeFiberCoord_apply (hΦ : Injective Φ) (x : S) (v : TotalSpace 𝕜 N) :
    tubeFiberCoord Φ x (Φ v) = (trivializationAt 𝕜 N x v).2 :=
  hΦ.extend_apply _ _ v

omit [TopologicalSpace B] in
/-- Off the tube, the fibre coordinate is `1`. -/
theorem tubeFiberCoord_of_notMem_range (x : S) {b : B} (hb : b ∉ range Φ) :
    tubeFiberCoord Φ x b = 1 :=
  extend_apply' _ _ _ hb

/-- The fibre coordinate at `x` is continuous on the part of the tube over the domain of the
trivialization at `x`. -/
theorem continuousOn_tubeFiberCoord (hΦ : IsEmbedding Φ) (x : S) :
    ContinuousOn (tubeFiberCoord Φ x) (Φ '' (trivializationAt 𝕜 N x).source) := by
  rw [hΦ.isInducing.continuousOn_image_iff, tubeFiberCoord, extend_comp hΦ.injective]
  exact continuous_snd.comp_continuousOn (trivializationAt 𝕜 N x).continuousOn

/-- The part of the tube over the domain of the trivialization at `x` lies in the closure of the
points where the fibre coordinate at `x` does not vanish. -/
theorem image_source_subset_closure_tubeFiberCoord_ne_zero [∀ x, Zero (N x)]
    (hΦ : IsEmbedding Φ) (x : S) :
    Φ '' (trivializationAt 𝕜 N x).source ⊆ closure {b | tubeFiberCoord Φ x b ≠ 0} := by
  rintro _ ⟨v, hv, rfl⟩
  set e := trivializationAt 𝕜 N x
  by_cases h0 : (e v).2 = 0
  swap
  · exact subset_closure (by rwa [mem_ofPred_eq, tubeFiberCoord_apply hΦ.injective])
  have hb := e.mem_source.1 hv
  -- Move away from the core along the fibre.
  have hlim : Filter.Tendsto (fun w : 𝕜 ↦ Φ ⟨v.proj, e.symm v.proj w⟩) (𝓝[≠] 0) (𝓝 (Φ v)) := by
    have hc : ContinuousAt (fun w : 𝕜 ↦ Φ ⟨v.proj, e.symm v.proj w⟩) 0 :=
      hΦ.continuous.continuousAt.comp (ContinuousAt.comp (f := fun w : 𝕜 ↦ (v.proj, w))
        (e.continuousAt_mk_symm hb 0) (continuousAt_const.prodMk continuousAt_id))
    have hv0 : (⟨v.proj, e.symm v.proj 0⟩ : TotalSpace 𝕜 N) = v := by
      rw [← h0]
      exact congrArg (TotalSpace.mk v.proj) (e.symm_apply_apply_mk hb v.snd)
    simpa only [hv0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun w hw ↦ ?_)
  rw [mem_ofPred_eq, tubeFiberCoord_apply hΦ.injective]
  exact (congrArg Prod.snd (e.apply_mk_symm hb w)).trans_ne hw

variable [∀ x, AddCommGroup (N x)] [∀ x, Module 𝕜 (N x)]

omit [TopologicalSpace B] in
/-- The fibre coordinate at `x` vanishes exactly on the core, on the part of the tube over the
domain of the trivialization at `x`. -/
theorem tubeFiberCoord_eq_zero_iff [VectorBundle 𝕜 𝕜 N] (hΦ : Injective Φ) {x : S} {b : B}
    (hb : b ∈ Φ '' (trivializationAt 𝕜 N x).source) :
    tubeFiberCoord Φ x b = 0 ↔ b ∈ range (Φ ∘ zeroSection 𝕜 N) := by
  obtain ⟨v, hv, rfl⟩ := hb
  rw [tubeFiberCoord_apply hΦ, (trivializationAt 𝕜 N x).snd_apply_eq_zero_iff 𝕜
    ((trivializationAt 𝕜 N x).mem_source.1 hv)]
  refine ⟨fun h ↦ ⟨v.proj, congrArg Φ (TotalSpace.ext rfl (heq_of_eq h.symm))⟩, ?_⟩
  rintro ⟨y, hy⟩
  rw [← hΦ hy, zeroSection_snd]

/-- The fibre coordinates at two points differ by a continuous factor vanishing nowhere. -/
theorem exists_tubeFiberCoord_eq_mul [VectorBundle 𝕜 𝕜 N] (hΦ : IsEmbedding Φ) (x y : S) :
    ∃ u : B → 𝕜, ContinuousOn u (Φ '' (trivializationAt 𝕜 N x).source ∩
        Φ '' (trivializationAt 𝕜 N y).source) ∧
      ∀ b ∈ Φ '' (trivializationAt 𝕜 N x).source ∩ Φ '' (trivializationAt 𝕜 N y).source,
        u b ≠ 0 ∧ tubeFiberCoord Φ y b = u b * tubeFiberCoord Φ x b := by
  set e := trivializationAt 𝕜 N x
  set e' := trivializationAt 𝕜 N y
  rw [← image_inter hΦ.injective]
  refine ⟨extend Φ (fun v ↦ e.scalarCoordChange e' (.refl 𝕜 𝕜) (.refl 𝕜 𝕜) v.proj) 1,
    hΦ.isInducing.continuousOn_image_iff.2 ?_, ?_⟩
  · rw [extend_comp hΦ.injective]
    simp only [Trivialization.scalarCoordChange_def, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.refl_symm]
    exact ((continuousOn_coordChange 𝕜 e e').comp (FiberBundle.continuous_proj 𝕜 N).continuousOn
      fun v (hv : v ∈ e.source ∩ e'.source) ↦
        ⟨e.mem_source.1 hv.1, e'.mem_source.1 hv.2⟩).clm_apply continuousOn_const
  · rintro _ ⟨v, hv, rfl⟩
    have hb : v.proj ∈ e.baseSet ∩ e'.baseSet := ⟨e.mem_source.1 hv.1, e'.mem_source.1 hv.2⟩
    rw [hΦ.injective.extend_apply, tubeFiberCoord_apply hΦ.injective,
      tubeFiberCoord_apply hΦ.injective]
    refine ⟨e.scalarCoordChange_ne_zero e' _ _ _, ?_⟩
    simpa only [ContinuousLinearEquiv.refl_apply, e.coordChangeL_apply_snd 𝕜 e' hb.1 hb.2] using
      e.apply_coordChangeL_eq_scalarCoordChange_mul e' (.refl 𝕜 𝕜) (.refl 𝕜 𝕜) v.proj (e v).2

end Coord

/-! ### The local equations of `Σ mᵢ Cᵢ` -/

section Equations

variable {ι : Type*} {S : ι → Type*} [∀ i, TopologicalSpace (S i)] {N : ∀ i, S i → Type*}
  [∀ i, TopologicalSpace (TotalSpace 𝕜 (N i))] [∀ i x, TopologicalSpace (N i x)]
  [∀ i, FiberBundle 𝕜 (N i)] {f : ∀ i, S i → B} {Φ : ∀ i, TotalSpace 𝕜 (N i) → B}

variable (f Φ) in
/-- The cover carrying the local equations of `Σ mᵢ Cᵢ`: the complement of the cores for `none`,
and for `some ⟨i, x⟩` the part of the tube `Φ i` over the domain of the trivialization at `x`, off
the other cores. -/
private def tubeEquationSet : Option (Σ i, S i) → Set B
  | none => (⋃ i, range (f i))ᶜ
  | some q => Φ q.1 '' (trivializationAt 𝕜 (N q.1) q.2).source ∩
      (⋃ l : {l // l ≠ q.1}, range (f l))ᶜ

variable (Φ) in
/-- The equations of `Σ mᵢ Cᵢ`: `1` off the cores, and the power `mᵢ` of the fibre coordinate of the
tube `Φ i`. -/
private def tubeEquation (m : ι → ℕ) : Option (Σ i, S i) → B → 𝕜
  | none => 1
  | some q => fun b ↦ tubeFiberCoord (Φ q.1) q.2 b ^ m q.1

open Classical in
variable (f) in
/-- The index of a member of the cover containing a point. -/
private def tubeEquationIndexAt (b : B) : Option (Σ i, S i) :=
  if h : ∃ q : Σ i, S i, f q.1 q.2 = b then some h.choose else none

variable [∀ i x, AddCommGroup (N i x)] [∀ i x, Module 𝕜 (N i x)] [∀ i, VectorBundle 𝕜 𝕜 (N i)]

omit [TopologicalSpace B] [∀ i x, Module 𝕜 (N i x)] [∀ i, VectorBundle 𝕜 𝕜 (N i)] in
/-- A point `f i x` of the core `Cᵢ` lies in the member of the cover indexed by `some ⟨i, x⟩`. -/
private theorem apply_mem_tubeEquationSet (hΦf : ∀ i x, Φ i (zeroSection 𝕜 (N i) x) = f i x)
    (hd : Pairwise (Disjoint on fun i ↦ range (f i))) (i : ι) (x : S i) :
    f i x ∈ tubeEquationSet f Φ (some ⟨i, x⟩) := by
  refine ⟨⟨zeroSection 𝕜 (N i) x, (trivializationAt 𝕜 (N i) x).mem_source.2
    (mem_baseSet_trivializationAt 𝕜 _ x), hΦf i x⟩, ?_⟩
  simp only [mem_compl_iff, mem_iUnion, not_exists]
  exact fun l hl ↦ (hd l.property).ne_of_mem hl (mem_range_self x) rfl

omit [TopologicalSpace B] [∀ i x, Module 𝕜 (N i x)] [∀ i, VectorBundle 𝕜 𝕜 (N i)] in
private theorem mem_tubeEquationSet_indexAt (hΦf : ∀ i x, Φ i (zeroSection 𝕜 (N i) x) = f i x)
    (hd : Pairwise (Disjoint on fun i ↦ range (f i))) (b : B) :
    b ∈ tubeEquationSet f Φ (tubeEquationIndexAt f b) := by
  by_cases h : ∃ q : Σ i, S i, f q.1 q.2 = b
  · rw [tubeEquationIndexAt, dite_eq_left h]
    have hb := apply_mem_tubeEquationSet hΦf hd h.choose.1 h.choose.2
    rw [h.choose_spec] at hb
    exact hb
  · rw [tubeEquationIndexAt, dite_eq_right h]
    simp only [tubeEquationSet, mem_compl_iff, mem_iUnion, mem_range, not_exists]
    exact fun i x hx ↦ h ⟨⟨i, x⟩, hx⟩

/-- Off the cores the equations do not vanish. -/
private theorem tubeEquation_ne_zero (hΦ : ∀ i, IsOpenEmbedding (Φ i))
    (hΦf : ∀ i x, Φ i (zeroSection 𝕜 (N i) x) = f i x) (m : ι → ℕ) {q : Option (Σ i, S i)} {b : B}
    (hq : b ∈ tubeEquationSet f Φ q) (hb : ∀ i, b ∉ range (f i)) : tubeEquation Φ m q b ≠ 0 := by
  match q with
  | none => exact one_ne_zero
  | some q =>
    refine pow_ne_zero _ fun h ↦ hb q.1 ?_
    obtain ⟨x, hx⟩ := (tubeFiberCoord_eq_zero_iff (hΦ q.1).injective hq.1).1 h
    exact ⟨x, (hΦf q.1 x).symm.trans hx⟩

omit [∀ i x, AddCommGroup (N i x)] [∀ i x, Module 𝕜 (N i x)] [∀ i, VectorBundle 𝕜 𝕜 (N i)] in
private theorem continuousOn_tubeEquation (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (m : ι → ℕ)
    (q : Option (Σ i, S i)) : ContinuousOn (tubeEquation Φ m q) (tubeEquationSet f Φ q) := by
  match q with
  | none => exact continuousOn_const
  | some q =>
    exact ((continuousOn_tubeFiberCoord (hΦ q.1).isEmbedding q.2).mono inter_subset_left).pow _

/-- Any two equations differ by a continuous factor vanishing nowhere: by a power of the transition
function of `N i` along the core `Cᵢ`, and by their quotient off the cores. -/
private theorem exists_tubeEquation_eq_mul (hΦ : ∀ i, IsOpenEmbedding (Φ i))
    (hΦf : ∀ i x, Φ i (zeroSection 𝕜 (N i) x) = f i x) (m : ι → ℕ) (p q : Option (Σ i, S i)) :
    ∃ u : B → 𝕜, ContinuousOn u (tubeEquationSet f Φ p ∩ tubeEquationSet f Φ q) ∧
      ∀ b ∈ tubeEquationSet f Φ p ∩ tubeEquationSet f Φ q,
        u b ≠ 0 ∧ tubeEquation Φ m q b = u b * tubeEquation Φ m p b := by
  by_cases h : ∀ b ∈ tubeEquationSet f Φ p ∩ tubeEquationSet f Φ q, ∀ i, b ∉ range (f i)
  · exact ((continuousOn_tubeEquation hΦ m p).mono
      inter_subset_left).exists_continuousOn_eq_mul_of_ne_zero
      ((continuousOn_tubeEquation hΦ m q).mono inter_subset_right)
      (fun b hb ↦ tubeEquation_ne_zero hΦ hΦf m hb.1 (h b hb))
      (fun b hb ↦ tubeEquation_ne_zero hΦ hΦf m hb.2 (h b hb))
  · push Not at h
    obtain ⟨b, ⟨hp, hq⟩, l, hl⟩ := h
    -- A chart meeting the core `l` is a chart of the tube `l`.
    have key {r : Option (Σ i, S i)} (hr : b ∈ tubeEquationSet f Φ r) :
        ∃ x : S l, r = some ⟨l, x⟩ := by
      match r with
      | none => exact (hr (mem_iUnion.2 ⟨l, hl⟩)).elim
      | some ⟨i, x⟩ =>
        obtain rfl : l = i := by_contra fun hli ↦ hr.2 (mem_iUnion.2 ⟨⟨l, hli⟩, hl⟩)
        exact ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := key hp
    obtain ⟨y, rfl⟩ := key hq
    obtain ⟨u, hu, hu'⟩ := exists_tubeFiberCoord_eq_mul (hΦ l).isEmbedding x y
    refine ⟨fun b ↦ u b ^ m l,
      (hu.mono (inter_subset_inter inter_subset_left inter_subset_left)).pow _, fun b hb ↦ ?_⟩
    obtain ⟨h₀, h⟩ := hu' b ⟨hb.1.1, hb.2.1⟩
    exact ⟨pow_ne_zero _ h₀, by simp only [tubeEquation, h, mul_pow]⟩

/-- **The local equations of `Σ mᵢ Cᵢ`**, for the cores `Cᵢ = f i (S i)` of tubes `Φ i` on line
bundles `N i`, closed, pairwise disjoint and locally finite. The equation is `1` on the complement
of the cores (index `none`), and `v ^ mᵢ` on the part of the tube `Φ i` over the domain of the
preferred trivialization of `N i` at `x`, off the other cores (index `some ⟨i, x⟩`), for the fibre
coordinate `v = tubeFiberCoord (Φ i) x`; off these sets it is `0`. Its line bundle
`TauCeti.ContinuousLocalEquations.core` is `𝒪(Σ mᵢ Cᵢ)`. -/
def tubeLocalEquations (hΦ : ∀ i, IsOpenEmbedding (Φ i))
    (hΦf : ∀ i x, Φ i (zeroSection 𝕜 (N i) x) = f i x) (hf : ∀ i, IsClosed (range (f i)))
    (hl : LocallyFinite fun i ↦ range (f i)) (hd : Pairwise (Disjoint on fun i ↦ range (f i)))
    (m : ι → ℕ) : ContinuousLocalEquations 𝕜 B (Option (Σ i, S i)) :=
  .ofIndicator (tubeEquationSet f Φ)
    (fun
      | none => (hl.isClosed_iUnion hf).isOpen_compl
      | some q => ((hΦ q.1).isOpenMap _ (trivializationAt 𝕜 (N q.1) q.2).open_source).inter
          ((hl.comp_injective Subtype.val_injective).isClosed_iUnion fun l ↦ hf l.val).isOpen_compl)
    (tubeEquationIndexAt f) (mem_tubeEquationSet_indexAt hΦf hd) (tubeEquation Φ m)
    (continuousOn_tubeEquation hΦ m)
    (fun
      | none => fun _ _ ↦ subset_closure one_ne_zero
      | some q => inter_subset_left.trans
          ((image_source_subset_closure_tubeFiberCoord_ne_zero (hΦ q.1).isEmbedding q.2).trans
            (closure_mono fun _ hb ↦ pow_ne_zero _ hb)))
    (exists_tubeEquation_eq_mul hΦ hΦf m)

variable (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i x, Φ i (zeroSection 𝕜 (N i) x) = f i x)
  (hf : ∀ i, IsClosed (range (f i))) (hl : LocallyFinite fun i ↦ range (f i))
  (hd : Pairwise (Disjoint on fun i ↦ range (f i))) (m : ι → ℕ)

private theorem tubeLocalEquations_baseSet :
    (tubeLocalEquations hΦ hΦf hf hl hd m).baseSet = tubeEquationSet f Φ :=
  ContinuousLocalEquations.ofIndicator_baseSet ..

private theorem tubeLocalEquations_eqn {q : Option (Σ i, S i)} {b : B}
    (hb : b ∈ (tubeLocalEquations hΦ hΦf hf hl hd m).baseSet q) :
    (tubeLocalEquations hΦ hΦf hf hl hd m).eqn q b = tubeEquation Φ m q b := by
  rw [tubeLocalEquations_baseSet] at hb
  exact (congrFun (ContinuousLocalEquations.ofIndicator_eqn ..) b).trans (indicator_of_mem hb _)

@[simp]
theorem tubeLocalEquations_baseSet_none :
    (tubeLocalEquations hΦ hΦf hf hl hd m).baseSet none = (⋃ i, range (f i))ᶜ :=
  congrFun (tubeLocalEquations_baseSet hΦ hΦf hf hl hd m) none

@[simp]
theorem tubeLocalEquations_baseSet_some (i : ι) (x : S i) :
    (tubeLocalEquations hΦ hΦf hf hl hd m).baseSet (some ⟨i, x⟩) =
      Φ i '' (trivializationAt 𝕜 (N i) x).source ∩ (⋃ l : {l // l ≠ i}, range (f l))ᶜ :=
  congrFun (tubeLocalEquations_baseSet hΦ hΦf hf hl hd m) (some ⟨i, x⟩)

/-- Off the cores, the local equation of `Σ mᵢ Cᵢ` indexed by `none` is `1`. -/
@[simp]
theorem tubeLocalEquations_eqn_none {b : B} (hb : ∀ i x, f i x ≠ b) :
    (tubeLocalEquations hΦ hΦf hf hl hd m).eqn none b = 1 :=
  tubeLocalEquations_eqn hΦ hΦf hf hl hd m (by simpa using hb)

/-- On its base set, the local equation of `Σ mᵢ Cᵢ` indexed by `some ⟨i, x⟩` is the power `m i` of
the fibre coordinate of the tube `Φ i` at `x`. -/
theorem tubeLocalEquations_eqn_some {i : ι} {x : S i} {b : B}
    (hb : b ∈ (tubeLocalEquations hΦ hΦf hf hl hd m).baseSet (some ⟨i, x⟩)) :
    (tubeLocalEquations hΦ hΦf hf hl hd m).eqn (some ⟨i, x⟩) b =
      tubeFiberCoord (Φ i) x b ^ m i :=
  tubeLocalEquations_eqn hΦ hΦf hf hl hd m hb

private theorem tubeLocalEquations_indexAt :
    (tubeLocalEquations hΦ hΦf hf hl hd m).indexAt = tubeEquationIndexAt f :=
  ContinuousLocalEquations.ofIndicator_indexAt ..

/-- The index of the local equations of `Σ mᵢ Cᵢ` chosen at the point `f i x` of the core `Cᵢ` is
`some ⟨i, x⟩`. -/
@[simp]
theorem tubeLocalEquations_indexAt_apply (i : ι) (x : S i) :
    (tubeLocalEquations hΦ hΦf hf hl hd m).indexAt (f i x) = some ⟨i, x⟩ := by
  have key : ∀ q : Σ i, S i, f q.1 q.2 = f i x → q = ⟨i, x⟩ := by
    rintro ⟨j, y⟩ hy
    obtain rfl : j = i := by_contra fun hji ↦
      (hd hji).ne_of_mem (mem_range_self y) (mem_range_self x) hy
    rw [← hΦf, ← hΦf] at hy
    exact congrArg (Sigma.mk j) (congrArg TotalSpace.proj ((hΦ j).injective hy))
  have hex : ∃ q : Σ i, S i, f q.1 q.2 = f i x := ⟨⟨i, x⟩, rfl⟩
  rw [tubeLocalEquations_indexAt, tubeEquationIndexAt, dite_eq_left hex]
  exact congrArg some (key _ hex.choose_spec)

/-- The index of the local equations of `Σ mᵢ Cᵢ` chosen at a point off the cores is `none`. -/
theorem tubeLocalEquations_indexAt_of_notMem {b : B} (hb : ∀ i, b ∉ range (f i)) :
    (tubeLocalEquations hΦ hΦf hf hl hd m).indexAt b = none := by
  rw [tubeLocalEquations_indexAt, tubeEquationIndexAt, dite_eq_right]
  exact fun ⟨q, hq⟩ ↦ hb q.1 ⟨q.2, hq⟩

/-- **The zeros of the canonical section.** The canonical section of `𝒪(Σ mᵢ Cᵢ)` vanishes exactly
on the cores `Cᵢ` with `mᵢ ≠ 0`. -/
@[simp]
theorem tubeLocalEquations_canonicalSection_eq_zero_iff {b : B} :
    (tubeLocalEquations hΦ hΦf hf hl hd m).canonicalSection b = 0 ↔
      ∃ i, m i ≠ 0 ∧ b ∈ range (f i) := by
  by_cases hb : ∃ i, b ∈ range (f i)
  · obtain ⟨i, x, rfl⟩ := hb
    have hx : f i x ∈ (tubeLocalEquations hΦ hΦf hf hl hd m).baseSet (some ⟨i, x⟩) := by
      rw [tubeLocalEquations_baseSet]
      exact apply_mem_tubeEquationSet hΦf hd i x
    rw [ContinuousLocalEquations.canonicalSection_eq_zero_iff _ hx,
      tubeLocalEquations_eqn_some hΦ hΦf hf hl hd m hx, pow_eq_zero_iff',
      tubeFiberCoord_eq_zero_iff (hΦ i).injective
        ((tubeLocalEquations_baseSet_some hΦ hΦf hf hl hd m i x).subset hx).1]
    refine ⟨fun h ↦ ⟨i, h.2, mem_range_self x⟩, fun ⟨j, hj, hxj⟩ ↦ ?_⟩
    obtain rfl : j = i := by_contra fun hji ↦ (hd hji).ne_of_mem hxj (mem_range_self x) rfl
    exact ⟨⟨x, hΦf j x⟩, hj⟩
  · have hb' : b ∈ (tubeLocalEquations hΦ hΦf hf hl hd m).baseSet none := by simpa using hb
    rw [ContinuousLocalEquations.canonicalSection_eq_zero_iff _ hb',
      tubeLocalEquations_eqn_none hΦ hΦf hf hl hd m fun i x hx ↦ hb ⟨i, x, hx⟩]
    exact iff_of_false one_ne_zero fun ⟨i, _, hi⟩ ↦ hb ⟨i, hi⟩

end Equations

end TauCeti
