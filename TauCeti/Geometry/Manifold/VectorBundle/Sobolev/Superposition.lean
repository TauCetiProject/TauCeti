/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
import TauCeti.Analysis.Sobolev.ContinuousW1p.Superposition
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.TotalSpace
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Atlas.Transfer
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContinuousW1p
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Superposition operators on `W^{1,p}` sections of vector bundles

Let `V` and `W` be smooth real vector bundles with finite-dimensional fibres over a closed manifold
`M`, and let `Φ x : V x → W x` be a family of maps of the fibres, in general nonlinear. When the
elements of `W^{1,p}(V)` have continuous representatives, for instance for `p` above the dimension
of `M` (`TauCeti.SobolevSection.HasContinuousRepresentatives.of_finrank_lt`), this family acts on
sections by `(Φ ∘ w) x = Φ x (w x)`. This file shows that `w ↦ Φ ∘ w` is a `C^n` map from
`W^{1,p}(V)` to `W^{1,p}(W)` near every `w` such that the map `v ↦ Φ v` of total spaces is `C^{n+1}`
at the values of `w`. This is the omega lemma for `W^{1,p}` sections. The family `Φ` only has to be
smooth near the values of `w`, so the result applies to maps defined on an open subset of the total
space, such as the changes of coordinates between exponential charts of spaces of `W^{1,p}` maps
into a manifold.

In a chart, the reading of `Φ ∘ w` is `y ↦ g (y, u y)`, with `u` the reading of `w` and `g` the
reading of `Φ`, and the theorem is the smoothness of the superposition operators of
`TauCeti.ContinuousW1p` (`TauCeti.ContinuousW1p.contDiffAt_superposition_idProd`).

## Main definitions

* `TauCeti.SobolevSection.superposition`: the superposition operator `w ↦ Φ ∘ w`.

## Main results

* `TauCeti.SobolevSection.toSection_superposition`: it is computed pointwise.
* `TauCeti.SobolevSection.contDiffAt_superposition`,
  `TauCeti.SobolevSection.contDiffOn_superposition`: the omega lemma.
* `TauCeti.SobolevSection.contDiffAt_superposition_prodMk`: the omega lemma with parameters, for a
  family `Ψ a x : V x → W x` depending on a point `a` of a Banach space.
* `TauCeti.SobolevSection.toSection_fderiv_superposition_apply`: the derivative at `w` is
  `η ↦ (x ↦ (Φ x)'(w x) (η x))`, the derivatives being taken along the fibres.
* `TauCeti.SobolevSection.superposition_superposition`: superposition operators compose.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1, where these operators are the changes of coordinates of spaces of Sobolev maps.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]

/-! ### The reading of a fibre-preserving map -/

section Reading

variable (A : FiniteBundleAtlas E M F V) (Φ : ∀ x, V x → W x)

/-- The reading `(y, v) ↦ Φ y v` of the family `Φ` in the manifold chart `i` and the
trivializations of `V` and `W` at its centre. -/
private def reading (i : Fin A.n) (z : E × F) : G :=
  (trivializationAt G W (A.center i) ⟨(A.totalSpaceChart i z).proj,
    Φ _ (A.totalSpaceChart i z).snd⟩).2

variable {A Φ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [∀ x, Module ℝ (V x)]
  [VectorBundle ℝ F V] [NormedSpace ℝ G] [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [VectorBundle ℝ G W] in
private theorem reading_coord {i : Fin A.n} (s : ∀ x, V x) {y : E}
    (hy : (A.chart i).symm y ∈ (A.triv i).baseSet) :
    reading A Φ i (y, A.coord i s y) = (trivializationAt G W (A.center i)
      ⟨(A.chart i).symm y, Φ _ (s ((A.chart i).symm y))⟩).2 := by
  rw [reading, A.totalSpaceChart_coord s hy]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Ψ : P → ∀ x, V x → W x}

omit [FiniteDimensional ℝ E] in
private theorem contDiffAt_reading_prodMk [IsManifold 𝓘(ℝ, E) ∞ M]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)] {n : ℕ∞ω}
    (hn : n ≤ (∞ : ℕ∞ω)) {i : Fin A.n} {a : P} {s : ∀ x, V x} {y : E}
    (hy : y ∈ (A.chart i).target) (hyb : (A.chart i).symm y ∈ (A.triv i).baseSet)
    (hyb' : (A.chart i).symm y ∈ (trivializationAt G W (A.center i)).baseSet)
    (hΨ : ContMDiffAt (𝓘(ℝ, P).prod (𝓘(ℝ, E).prod 𝓘(ℝ, F))) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) n
      (fun q : P × TotalSpace F V ↦ TotalSpace.mk' G q.2.proj (Ψ q.1 q.2.proj q.2.snd))
      (a, ⟨(A.chart i).symm y, s ((A.chart i).symm y)⟩)) :
    ContDiffAt ℝ n (fun q : P × E × F ↦ (reading A (Ψ q.1) i q.2 : G)) (a, y, A.coord i s y) := by
  have : IsManifold 𝓘(ℝ, E) n M := .of_le hn
  have : ContMDiffVectorBundle n F V 𝓘(ℝ, E) := .of_le hn
  have : ContMDiffVectorBundle n G W 𝓘(ℝ, E) := .of_le hn
  have h₁ : ContMDiffAt 𝓘(ℝ, P × E × F) (𝓘(ℝ, P).prod (𝓘(ℝ, E).prod 𝓘(ℝ, F))) n
      (fun q : P × E × F ↦ (q.1, A.totalSpaceChart i q.2)) (a, y, A.coord i s y) :=
    contDiffAt_fst.contMDiffAt.prodMk
      ((A.contMDiffAt_totalSpaceChart (n := n) (z := (y, A.coord i s y)) hy hyb).comp
        (a, y, A.coord i s y) contDiffAt_snd.contMDiffAt)
  have h₂ := ((A.totalSpaceChart_coord s hyb).symm ▸ hΨ : ContMDiffAt _ _ n _
    (a, A.totalSpaceChart i (y, A.coord i s y))).comp (a, y, A.coord i s y) h₁
  have hb : (A.totalSpaceChart i (y, A.coord i s y)).proj ∈
      (trivializationAt G W (A.center i)).baseSet := by rwa [A.totalSpaceChart_proj]
  exact (((trivializationAt G W (A.center i)).contMDiffAt_iff
    ((Trivialization.mem_source _).2 hb)).1 h₂).2.contDiffAt

omit [FiniteDimensional ℝ E] in
private theorem contDiffAt_reading [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
    [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)] {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω)) {i : Fin A.n}
    {s : ∀ x, V x} {y : E} (hy : y ∈ (A.chart i).target)
    (hyb : (A.chart i).symm y ∈ (A.triv i).baseSet)
    (hyb' : (A.chart i).symm y ∈ (trivializationAt G W (A.center i)).baseSet)
    (hΦ : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) n
      (fun z : TotalSpace F V ↦ TotalSpace.mk' G z.proj (Φ z.proj z.snd))
      ⟨(A.chart i).symm y, s ((A.chart i).symm y)⟩) :
    ContDiffAt ℝ n (reading A Φ i : E × F → G) (y, A.coord i s y) :=
  (contDiffAt_reading_prodMk (P := ℝ) (a := 0) (Ψ := fun _ ↦ Φ) hn hy hyb hyb'
    (hΦ.comp (0, _) contMDiffAt_snd)).comp (y, A.coord i s y)
      (contDiffAt_const.prodMk contDiffAt_id)

end Reading

namespace SobolevSection

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {A : FiniteBundleAtlas E M F V} (B : FiniteBundleAtlas E M G W) (Φ : ∀ x, V x → W x)

open scoped Classical in
/-- **The superposition operator** `w ↦ Φ ∘ w` of a family of maps `Φ x : V x → W x` between the
fibres of two bundles: the element of `W^{1,p}(W)` represented by the section `x ↦ Φ x (w x)`, for
`w x` the values of the continuous representative of `w`. If there is no such element, the value is
`0`. It exists when `Φ` is `C¹` near the values of `w`
(`TauCeti.SobolevSection.represents_superposition`). -/
def superposition (w : SobolevSection A μ p 1) : SobolevSection B μ p 1 :=
  if h : ∃ v : SobolevSection B μ p 1, v.Represents fun x ↦ Φ x (toSection w x) then h.choose else 0

variable {Φ}

/-- If the section `x ↦ Φ x (w x)` represents an element of `W^{1,p}(W)`, it represents the value of
the superposition operator. -/
theorem represents_superposition_of_exists {w : SobolevSection A μ p 1}
    (h : ∃ v : SobolevSection B μ p 1, v.Represents fun x ↦ Φ x (toSection w x)) :
    (superposition B Φ w).Represents fun x ↦ Φ x (toSection w x) := by
  rw [superposition, dite_eq_left h]
  exact h.choose_spec

/-- The superposition operator vanishes at `w` when the section `x ↦ Φ x (w x)` does not represent
an element of `W^{1,p}(W)`. -/
theorem superposition_eq_zero_of_not_exists {w : SobolevSection A μ p 1}
    (h : ¬ ∃ v : SobolevSection B μ p 1, v.Represents fun x ↦ Φ x (toSection w x)) :
    superposition B Φ w = 0 := by
  rw [superposition, dite_eq_right h]

variable [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]

/-! ### Two bundles read in the same charts -/

section Joint

variable (h : HasContinuousRepresentatives A μ p 1)
  (hA : ∀ i, closure (A.dom i) ⊆ (trivializationAt G W (A.center i)).baseSet)

include hA in
omit [FiniteDimensional ℝ G] in
private theorem contDiffAt_reading_coordContinuousW1pL {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω))
    {w : SobolevSection A μ p 1}
    (hw : ∀ x, ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) n
      (fun z : TotalSpace F V ↦ TotalSpace.mk' G z.proj (Φ z.proj z.snd)) ⟨x, toSection w x⟩)
    (i : Fin A.n) (y : closure (A.image i : Set E)) :
    ContDiffAt ℝ n (reading A Φ i : E × F → G)
      (y.val, WeakDerivStep.prev _ (coordContinuousW1pL h i w) y) := by
  have hy := A.closure_image_subset_target_inter_preimage_baseSet i y.property
  rw [prev_coordContinuousW1pL_apply]
  exact contDiffAt_reading hn hy.1 hy.2
    (A.symm_mem_baseSet_trivializationAt_of_mem_closure_image hA y.property) (hw _)

private theorem prev_superposition_reading {w : SobolevSection A μ p 1}
    (hw : ∀ x, ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) 1
      (fun z : TotalSpace F V ↦ TotalSpace.mk' G z.proj (Φ z.proj z.snd)) ⟨x, toSection w x⟩)
    (i : Fin A.n) (y : closure (A.image i : Set E)) :
    WeakDerivStep.prev _ (ContinuousW1p.superposition (reading A Φ i)
      (ContinuousW1p.idProd (coordContinuousW1pL h i w))) y =
        (A.ofBaseSet hA).coord i (fun x ↦ Φ x (toSection w x)) y := by
  rw [ContinuousW1p.prev_superposition_idProd_apply
    (contDiffAt_reading_coordContinuousW1pL h hA (by simp) hw i), prev_coordContinuousW1pL_apply,
    reading_coord _ (A.closure_image_subset_target_inter_preimage_baseSet i y.property).2]
  exact ((A.ofBaseSet hA).coord_def i (fun x ↦ Φ x (toSection w x)) y).symm

include h in
private theorem exists_represents_joint {w : SobolevSection A μ p 1}
    (hw : ∀ x, ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) 1
      (fun z : TotalSpace F V ↦ TotalSpace.mk' G z.proj (Φ z.proj z.snd)) ⟨x, toSection w x⟩) :
    ∃ v : SobolevSection (A.ofBaseSet hA) μ p 1, v.Represents fun x ↦ Φ x (toSection w x) :=
  have (i : Fin (A.ofBaseSet hA).n) : CompactSpace (closure (A.image i : Set E)) :=
    A.compactSpace_closure_image i
  exists_represents_of_continuousW1p (A := A.ofBaseSet hA) (Ω := A.image)
    (fun i ↦ (A.image_ofBaseSet (h := hA) i).symm) _ (prev_superposition_reading h hA hw)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Ψ : P → ∀ x, V x → W x} {a : P}

include h in
omit [FiniteDimensional ℝ G] in
/-- If the total-space map of the family `Ψ` is `C¹` at the pairs of `a` and the values of `w`, then
for `b` near `a` and `v` near `w` the total-space map of `Ψ b` is `C¹` at the values of `v`. -/
private theorem eventually_contMDiffAt_prodMk {w : SobolevSection A μ p 1}
    (hw : ∀ x, ContMDiffAt (𝓘(ℝ, P).prod (𝓘(ℝ, E).prod 𝓘(ℝ, F))) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) 1
      (fun q : P × TotalSpace F V ↦ TotalSpace.mk' G q.2.proj (Ψ q.1 q.2.proj q.2.snd))
      (a, ⟨x, toSection w x⟩)) :
    ∀ᶠ q : P × SobolevSection A μ p 1 in 𝓝 (a, w), ∀ x,
      ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) 1
        (fun z : TotalSpace F V ↦ TotalSpace.mk' G z.proj (Ψ q.1 z.proj z.snd))
          ⟨x, toSection q.2 x⟩ := by
  have := A.compactSpace
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F V 𝓘(ℝ, E) := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 G W 𝓘(ℝ, E) := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 1 (TotalSpace F V) :=
    Bundle.TotalSpace.isManifold (IB := 𝓘(ℝ, E)) F V
  have : IsManifold (𝓘(ℝ, E).prod 𝓘(ℝ, G)) 1 (TotalSpace G W) :=
    Bundle.TotalSpace.isManifold (IB := 𝓘(ℝ, E)) G W
  -- The image of `w` in the total space is compact, so the tube lemma applies.
  obtain ⟨S, U, hS, hU, haS, hwU, hSU⟩ := generalized_tube_lemma (isCompact_singleton (x := a))
    (isCompact_range (continuous_toSection h w)) (isOpen_setOfPred_contMDiffAt
      (I := 𝓘(ℝ, P).prod (𝓘(ℝ, E).prod 𝓘(ℝ, F))) (I' := 𝓘(ℝ, E).prod 𝓘(ℝ, G)) (n := 1)
      (f := fun q : P × TotalSpace F V ↦ TotalSpace.mk' G q.2.proj (Ψ q.1 q.2.proj q.2.snd))
      (by simp)) (by
        rintro ⟨b, _⟩ ⟨rfl, x, rfl⟩
        exact hw x)
  filter_upwards [prod_mem_nhds (hS.mem_nhds (haS rfl))
    ((isOpen_setOfPred_forall_mk_toSection_mem h hU).mem_nhds fun x ↦ hwU ⟨x, rfl⟩)] with q hq x
  exact ContMDiffAt.comp (x := (⟨x, toSection q.2 x⟩ : TotalSpace F V))
    (hSU (mk_mem_prod hq.1 (hq.2 x))) (contMDiffAt_const.prodMk contMDiffAt_id)

include h in
omit [FiniteDimensional ℝ G] in
/-- If the total-space map of `Φ` is `C¹` at the values of `w`, so it is at the values of all nearby
elements. This is `eventually_contMDiffAt_prodMk` for a constant family. -/
private theorem eventually_contMDiffAt {w : SobolevSection A μ p 1}
    (hw : ∀ x, ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) 1
      (fun z : TotalSpace F V ↦ TotalSpace.mk' G z.proj (Φ z.proj z.snd)) ⟨x, toSection w x⟩) :
    ∀ᶠ v : SobolevSection A μ p 1 in 𝓝 w, ∀ x,
      ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) 1
        (fun z : TotalSpace F V ↦ TotalSpace.mk' G z.proj (Φ z.proj z.snd)) ⟨x, toSection v x⟩ :=
  ((Continuous.prodMk_right (0 : ℝ)).tendsto w).eventually
    (eventually_contMDiffAt_prodMk h (Ψ := fun _ ↦ Φ) fun x ↦ (hw x).comp (0, _) contMDiffAt_snd)

include h in
private theorem contDiffAt_superposition_joint [CompleteSpace P] (n : ℕ∞)
    {w : SobolevSection A μ p 1}
    (hw : ∀ x, ContMDiffAt (𝓘(ℝ, P).prod (𝓘(ℝ, E).prod 𝓘(ℝ, F))) (𝓘(ℝ, E).prod 𝓘(ℝ, G))
      ((n + 1 : ℕ∞) : ℕ∞ω)
      (fun q : P × TotalSpace F V ↦ TotalSpace.mk' G q.2.proj (Ψ q.1 q.2.proj q.2.snd))
      (a, ⟨x, toSection w x⟩)) :
    ContDiffAt ℝ (n : ℕ∞ω) (fun q : P × SobolevSection A μ p 1 ↦
      (superposition (A.ofBaseSet hA) (Ψ q.1) q.2 : SobolevSection (A.ofBaseSet hA) μ p 1))
        (a, w) := by
  have (i : Fin (A.ofBaseSet hA).n) : CompactSpace (closure (A.image i : Set E)) :=
    A.compactSpace_closure_image i
  refine contDiffAt_of_continuousW1p (A := A.ofBaseSet hA) (Ω := A.image)
    (g := fun (i : Fin A.n) q ↦ ContinuousW1p.superposition (reading A (Ψ q.1) i)
      (ContinuousW1p.idProd (coordContinuousW1pL h i q.2)))
    (fun i ↦ (A.image_ofBaseSet (h := hA) i).symm) (fun (i : Fin A.n) ↦ ?_) ?_
  · have hu (y : closure (A.image i : Set E)) :
        ContDiffAt ℝ ((n + 1 : ℕ∞) : ℕ∞ω) (fun q : P × E × F ↦ (reading A (Ψ q.1) i q.2 : G))
          (a, WeakDerivStep.prev _ (ContinuousW1p.idProd (coordContinuousW1pL h i w)) y) := by
      have hy := A.closure_image_subset_target_inter_preimage_baseSet i y.property
      rw [ContinuousW1p.prev_idProd_apply, prev_coordContinuousW1pL_apply]
      exact contDiffAt_reading_prodMk (by exact_mod_cast le_top) hy.1 hy.2
        (A.symm_mem_baseSet_trivializationAt_of_mem_closure_image hA y.property) (hw _)
    have hL : ContDiff ℝ (n : ℕ∞ω) fun v : SobolevSection A μ p 1 ↦
        ContinuousW1p.idProd (coordContinuousW1pL h i v) :=
      ContinuousW1p.contDiff_idProd.comp (coordContinuousW1pL h i).contDiff
    exact (ContinuousW1p.contDiffAt_superposition_prodMk n hu).comp (a, w)
      (contDiffAt_fst.prodMk (hL.contDiffAt.comp _ contDiffAt_snd))
  · filter_upwards [eventually_contMDiffAt_prodMk h fun x ↦ (hw x).of_le (by simp)] with q hq
    intro (i : Fin A.n)
    filter_upwards [represents_superposition_of_exists _ (exists_represents_joint h hA hq) i,
      ae_restrict_mem ((A.ofBaseSet hA).image i).isOpen.measurableSet] with y hy hyi
    have hyi' : y ∈ A.image i := A.image_ofBaseSet_subset (h := hA) i hyi
    rw [hy, ContinuousMap.extendZero_of_mem _ (subset_closure hyi'),
      prev_superposition_reading h hA hq]

end Joint

/-! ### Arbitrary atlases -/

/-- **Existence.** Suppose the elements of `W^{1,p}(V)` have continuous representatives. If the map
of total spaces defined by `Φ` is `C¹` at the values of `w`, the section `x ↦ Φ x (w x)` represents
an element of `W^{1,p}(W)`, for every finite bundle atlas `B` of `W`; it represents the value of the
superposition operator. -/
theorem represents_superposition (h : HasContinuousRepresentatives A μ p 1)
    {w : SobolevSection A μ p 1}
    (hw : ∀ x, ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) 1
      (fun z : TotalSpace F V ↦ TotalSpace.mk' G z.proj (Φ z.proj z.snd)) ⟨x, toSection w x⟩) :
    (superposition B Φ w).Represents fun x ↦ Φ x (toSection w x) := by
  have := A.compactSpace
  have := A.t2Space
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  refine represents_superposition_of_exists B ?_
  obtain ⟨C, hC⟩ :=
    FiniteBundleAtlas.exists_closure_dom_subset_baseSet (E := E) (F := F) (V := V) G W
  have hAC : TransfersTo A C μ p 1 := transfersTo_of_contMDiffVectorBundle
  have hCA : TransfersTo C A μ p 1 := transfersTo_of_contMDiffVectorBundle
  have hDB : TransfersTo (C.ofBaseSet hC) B μ p 1 := transfersTo_of_contMDiffVectorBundle
  obtain ⟨v, hv⟩ := exists_represents_joint (h.of_transfersTo hCA) hC (Φ := Φ)
    (w := changeAtlas hAC w) (by simpa only [toSection_changeAtlas h] using hw)
  rw [toSection_changeAtlas h] at hv
  exact ⟨changeAtlas hDB v, chartValueL_changeAtlas_ae hDB hv⟩

/-- **The superposition operator is computed pointwise.** Suppose the elements of `W^{1,p}(V)` have
continuous representatives. If the map of total spaces defined by `Φ` is `C¹` at the values of `w`,
then the continuous representative of `superposition B Φ w` is `x ↦ Φ x (w x)`. -/
theorem toSection_superposition (h : HasContinuousRepresentatives A μ p 1)
    {w : SobolevSection A μ p 1}
    (hw : ∀ x, ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) 1
      (fun z : TotalSpace F V ↦ TotalSpace.mk' G z.proj (Φ z.proj z.snd)) ⟨x, toSection w x⟩) :
    toSection (superposition B Φ w) = fun x ↦ Φ x (toSection w x) :=
  (eq_toSection (continuous_iff_continuousAt.2 fun x ↦ (hw x).continuousAt.comp
    (f := fun x ↦ TotalSpace.mk' F x (toSection w x)) (continuous_toSection h w).continuousAt)
      (represents_superposition B h hw)).symm

/-- **The omega lemma for `W^{1,p}` sections, with parameters.** Suppose the elements of
`W^{1,p}(V)` have continuous representatives, and let `Ψ b x : V x → W x` be a family of maps of the
fibres depending on a parameter `b` in a Banach space `P`. If the map `(b, v) ↦ Ψ b v` from `P × V`
to `W` is `C^{n+1}` at the pairs of `a` and the values of `w`, with `n ≤ ∞`, then
`(b, v) ↦ Ψ b ∘ v` is `C^n` at `(a, w)`, as a map from `P × W^{1,p}(V)` to `W^{1,p}(W)`. -/
theorem contDiffAt_superposition_prodMk {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] (h : HasContinuousRepresentatives A μ p 1) (n : ℕ∞)
    {Ψ : P → ∀ x, V x → W x} {a : P} {w : SobolevSection A μ p 1}
    (hw : ∀ x, ContMDiffAt (𝓘(ℝ, P).prod (𝓘(ℝ, E).prod 𝓘(ℝ, F))) (𝓘(ℝ, E).prod 𝓘(ℝ, G))
      ((n + 1 : ℕ∞) : ℕ∞ω)
      (fun q : P × TotalSpace F V ↦ TotalSpace.mk' G q.2.proj (Ψ q.1 q.2.proj q.2.snd))
      (a, ⟨x, toSection w x⟩)) :
    ContDiffAt ℝ (n : ℕ∞ω) (fun q : P × SobolevSection A μ p 1 ↦
      (superposition B (Ψ q.1) q.2 : SobolevSection B μ p 1)) (a, w) := by
  have := A.compactSpace
  have := A.t2Space
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  -- Compute in an atlas of `V` whose charts also form an atlas of `W`.
  obtain ⟨C, hC⟩ :=
    FiniteBundleAtlas.exists_closure_dom_subset_baseSet (E := E) (F := F) (V := V) G W
  have hAC : TransfersTo A C μ p 1 := transfersTo_of_contMDiffVectorBundle
  have hCA : TransfersTo C A μ p 1 := transfersTo_of_contMDiffVectorBundle
  have hDB : TransfersTo (C.ofBaseSet hC) B μ p 1 := transfersTo_of_contMDiffVectorBundle
  have hc := h.of_transfersTo hCA
  have hj := contDiffAt_superposition_joint hc hC (Ψ := Ψ) (a := a) n (w := changeAtlas hAC w)
    (by simpa only [toSection_changeAtlas h] using hw)
  refine ((changeAtlas hDB).contDiff.contDiffAt.comp (a, w) (hj.comp (a, w)
    (contDiffAt_fst.prodMk ((changeAtlas hAC).contDiff.contDiffAt.comp _
      contDiffAt_snd)))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_contMDiffAt_prodMk h fun x ↦ (hw x).of_le (by simp)] with q hq
  have hq' := represents_superposition (C.ofBaseSet hC) hc (Φ := Ψ q.1)
    (w := changeAtlas hAC q.2) (by simpa only [toSection_changeAtlas h] using hq)
  rw [toSection_changeAtlas h] at hq'
  exact (changeAtlas_eq_of_ae_eq_coord hDB hq' (represents_superposition B h hq)).symm

/-- **The omega lemma for `W^{1,p}` sections.** Suppose the elements of `W^{1,p}(V)` have continuous
representatives, and the map of total spaces defined by the family `Φ x : V x → W x` is `C^{n+1}` at
the values of `w`, with `n ≤ ∞`. Then the superposition operator `v ↦ Φ ∘ v` from `W^{1,p}(V)` to
`W^{1,p}(W)` is `C^n` at `w`. -/
theorem contDiffAt_superposition (h : HasContinuousRepresentatives A μ p 1) (n : ℕ∞)
    {w : SobolevSection A μ p 1}
    (hw : ∀ x, ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) ((n + 1 : ℕ∞) : ℕ∞ω)
      (fun z : TotalSpace F V ↦ TotalSpace.mk' G z.proj (Φ z.proj z.snd)) ⟨x, toSection w x⟩) :
    ContDiffAt ℝ (n : ℕ∞ω)
      (superposition B Φ : SobolevSection A μ p 1 → SobolevSection B μ p 1) w :=
  (contDiffAt_superposition_prodMk B h n (P := ℝ) (Ψ := fun _ ↦ Φ) (a := 0) fun x ↦
    (hw x).comp (0, _) contMDiffAt_snd).comp w (contDiffAt_const.prodMk contDiffAt_id)

/-- **The omega lemma for `W^{1,p}` sections**, on an open set. Suppose the elements of `W^{1,p}(V)`
have continuous representatives, and the map of total spaces defined by `Φ` is `C^{n+1}` on an open
subset `U` of the total space, with `n ≤ ∞`. Then the superposition operator is `C^n` on the set of
the elements with values in `U`, which is open by
`TauCeti.SobolevSection.isOpen_setOfPred_forall_mk_toSection_mem`. -/
theorem contDiffOn_superposition (h : HasContinuousRepresentatives A μ p 1) (n : ℕ∞)
    {U : Set (TotalSpace F V)} (hU : IsOpen U)
    (hΦ : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) ((n + 1 : ℕ∞) : ℕ∞ω)
      (fun z : TotalSpace F V ↦ TotalSpace.mk' G z.proj (Φ z.proj z.snd)) U) :
    ContDiffOn ℝ (n : ℕ∞ω) (superposition B Φ : SobolevSection A μ p 1 → SobolevSection B μ p 1)
      {w | ∀ x, TotalSpace.mk' F x (toSection w x) ∈ U} :=
  fun _ hw ↦ (contDiffAt_superposition B h n fun x ↦
    hΦ.contMDiffAt (hU.mem_nhds (hw x))).contDiffWithinAt

/-- **The derivative of the superposition operator** is computed pointwise. Suppose the elements of
both `W^{1,p}(V)` and `W^{1,p}(W)` have continuous representatives, and the map of total spaces
defined by `Φ` is `C²` at the values of `w`. If `Φ'` is the derivative of `Φ x` at `w x`, for a
point `x`, then the continuous representative of the derivative of the superposition operator at `w`
in the direction `η` has the value `Φ' (η x)` at `x`. -/
theorem toSection_fderiv_superposition_apply
    (h : HasContinuousRepresentatives A μ p 1) {w : SobolevSection A μ p 1}
    (hw : ∀ x, ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) 2
      (fun z : TotalSpace F V ↦ TotalSpace.mk' G z.proj (Φ z.proj z.snd)) ⟨x, toSection w x⟩)
    (hB : HasContinuousRepresentatives B μ p 1) (η : SobolevSection A μ p 1) {x : M}
    {Φ' : V x →L[ℝ] W x} (hΦ' : HasFDerivAt (Φ x) Φ' (toSection w x)) :
    toSection (fderiv ℝ
      (superposition B Φ : SobolevSection A μ p 1 → SobolevSection B μ p 1) w η) x =
        Φ' (toSection η x) := by
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  have : IsTopologicalAddGroup (V x) := VectorBundle.isTopologicalAddGroup ℝ F V x
  have : ContinuousSMul ℝ (V x) := VectorBundle.continuousSMul ℝ F V x
  have : IsTopologicalAddGroup (W x) := VectorBundle.isTopologicalAddGroup ℝ G W x
  have : ContinuousSMul ℝ (W x) := VectorBundle.continuousSMul ℝ G W x
  have : T2Space (W x) := FiberBundle.t2Space G W x
  have hd := (contDiffAt_superposition B h 1 (Φ := Φ) (w := w) fun x ↦
    (hw x).of_le (by norm_num)).differentiableAt (by simp)
  have heq : evalL hB x ∘ superposition B Φ =ᶠ[𝓝 w] Φ x ∘ evalL h x := by
    filter_upwards [eventually_contMDiffAt h fun x ↦ (hw x).of_le one_le_two] with v hv
    simp only [Function.comp_apply, evalL_apply, toSection_superposition B h hv]
  rw [← evalL_apply h] at hΦ'
  have key := DFunLike.congr_fun (((evalL hB x).hasFDerivAt.comp w hd.hasFDerivAt).unique
    ((hΦ'.comp w (evalL h x).hasFDerivAt).congr_of_eventuallyEq heq)) η
  simpa only [ContinuousLinearMap.comp_apply, evalL_apply] using key

variable (A) in
omit [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- If the elements of `W^{1,p}(V)` have continuous representatives, superposition with the identity
family, from `W^{1,p}(V)` to itself for one atlas `A`, is the identity. -/
@[simp]
theorem superposition_id (h : HasContinuousRepresentatives A μ p 1) (w : SobolevSection A μ p 1) :
    superposition A (fun _ v ↦ v) w = w := by
  have hw := chartValueL_ae_eq_coord_toSection h w
  exact eq_of_ae_eq_coord (represents_superposition_of_exists A ⟨w, hw⟩) hw

/-- **Superposition operators compose.** Suppose the elements of `W^{1,p}(V)` have continuous
representatives. If the maps of total spaces defined by `Φ` and `Ψ` are `C¹` at the values of `w`
and of `Φ ∘ w`, respectively, then superposition with `Ψ` after superposition with `Φ` agrees at `w`
with superposition with the family `Ψ x ∘ Φ x`. -/
theorem superposition_superposition {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] {X : M → Type*} [TopologicalSpace (TotalSpace H X)]
    [∀ x, AddCommGroup (X x)] [∀ x, Module ℝ (X x)] [∀ x, TopologicalSpace (X x)]
    [FiberBundle H X] [VectorBundle ℝ H X] [ContMDiffVectorBundle ∞ H X 𝓘(ℝ, E)]
    (C : FiniteBundleAtlas E M H X) {Ψ : ∀ x, W x → X x}
    (h : HasContinuousRepresentatives A μ p 1) {w : SobolevSection A μ p 1}
    (hw : ∀ x, ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) 1
      (fun z : TotalSpace F V ↦ TotalSpace.mk' G z.proj (Φ z.proj z.snd)) ⟨x, toSection w x⟩)
    (hw' : ∀ x, ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, G)) (𝓘(ℝ, E).prod 𝓘(ℝ, H)) 1
      (fun z : TotalSpace G W ↦ TotalSpace.mk' H z.proj (Ψ z.proj z.snd))
        ⟨x, Φ x (toSection w x)⟩) :
    superposition C Ψ (superposition B Φ w) = superposition C (fun x v ↦ Ψ x (Φ x v)) w := by
  have hs := toSection_superposition B h hw
  have h₁ := represents_superposition C h (Φ := fun x v ↦ Ψ x (Φ x v)) (w := w)
    fun x ↦ ContMDiffAt.comp (x := (⟨x, toSection w x⟩ : TotalSpace F V)) (hw' x) (hw x)
  have h₂ := represents_superposition_of_exists C (Φ := Ψ) (w := superposition B Φ w)
    (by rw [hs]; exact ⟨_, h₁⟩)
  rw [hs] at h₂
  exact eq_of_ae_eq_coord h₂ h₁

end SobolevSection

end TauCeti
