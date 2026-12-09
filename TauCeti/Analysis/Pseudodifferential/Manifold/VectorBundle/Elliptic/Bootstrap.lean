/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Wkp
public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CriticalEmbedding.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Algebra

/-!
# The regularity bootstrap for semilinear elliptic equations between bundles

Let `M` be a compact manifold of dimension `n`, `E`, `F` smooth complex vector bundles over `M`
with finite bundle atlases `A` and `B`, and `P : Γ(E) → Γ(F)` an elliptic classical
pseudodifferential operator of positive natural order `m`. This file studies Sobolev solutions
`f ∈ W^{k,p}(E)`, `k = l + m`, `1 < p < ∞`, of the semilinear equation

`P f = Q(f, …, f)`,

where `Q` is a smooth fibrewise multilinear map `E_x × ⋯ × E_x → F_x`, for instance a smooth
fibrewise bilinear map. The equation is read through the extension
`P_k : W^{k,p}(E) → W^{l,p}(F)` of `P` (`TauCeti.sectionWkpExtension`): the image of `f` is
represented by the section `x ↦ Q x (f x, …, f x)`.

**Above the critical order such solutions are smooth.** If `(l + 1) p > n`, then `f` lies in
`W^{k+d,p}(E)` for every `d`, and its extension of order `k + d` solves the same equation
(`exists_lowerOrdersL_eq_of_sectionWkpExtension_represents_multilinear_apply`, in the namespace
`TauCeti.IsSectionClassicalElliptic`), so `f` is the class of a smooth section of `E`
(`exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_multilinear_apply`, in the same
namespace). For a first-order operator, `m = 1` and `l = 0`, the condition is `p > n`: on a
compact four-manifold a `W^{1,6}` solution of `D f = Q(f, f)` is smooth.

## The argument

The bootstrap gains one derivative at a time. Suppose `f` lies in `W^{k+d,p}(E)`. Since `m ≥ 1`,
it lies in `W^{l+d+1,p}(E)`, and `(l + d + 1) p > n`. By the algebra property of `W^{l+d+1,p}`
above the critical order, read in the charts of `B`
(`exists_represents_contMDiffSection_apply_of_finrank_lt_mul_of_contMDiffVectorBundle`, in the
namespace `TauCeti.SobolevSection`), the right side `Q(f, …, f)` lies in `W^{l+d+1,p}(F)`. The
extension of `P` of order `k + d` solves the same equation, since the extensions commute with
forgetting derivatives (`TauCeti.lowerOrdersL_sectionWkpExtension_apply`,
`TauCeti.sectionWkpExtension_lowerOrdersL_apply`). Elliptic regularity on the `W^{k,p}` scale
(`exists_lowerOrderL_eq_of_sectionWkpExtension_eq_lowerOrderL`, in the namespace
`TauCeti.IsSectionClassicalElliptic`) then places `f` in `W^{k+d+1,p}(E)`. Finally the elements
of `W^{k,p}(E)` that lift to every higher order are the smooth sections
(`TauCeti.SobolevSection.exists_eq_ofContMDiffSection_of_forall_exists_chartValueL_ae_eq`).

## Main results

* `exists_lowerOrdersL_eq_of_sectionWkpExtension_represents_multilinear_apply`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: a `W^{l+m,p}` solution of `P f = Q(f, …, f)` with
  `(l + 1) p > n` lies in `W^{l+m+d,p}` for every `d`.
* `exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_multilinear_apply`, in the
  namespace `TauCeti.IsSectionClassicalElliptic`: such a solution is smooth.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II,
  (5.1)–(5.8) (the parametrix bootstrap of regularity for nonlinear elliptic equations).
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003),
  Theorem 4.39 (the algebra property of `W^{k,p}` for `k p > n`).
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped ContDiff Manifold ENNReal

namespace TauCeti.IsSectionClassicalElliptic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]
  (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
  (B : FiniteBundleAtlas (CoordinateSpace n) M W F)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, Module ℂ (E x)]
  [∀ x, IsScalarTower ℝ ℂ (E x)] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- A section representing an element of `W^{j',p}(E)` represents an element of `W^{j,p}(E)` for
every `j ≤ j'`: forget the highest derivatives. -/
private theorem exists_represents_of_le {j j' : ℕ} (hj : j ≤ j') {s : ∀ x, E x}
    (h : ∃ v : SobolevSection A volume p j', v.Represents s) :
    ∃ v : SobolevSection A volume p j, v.Represents s := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨v, hv⟩ := h
  exact ⟨A.sectionChartData.lowerOrdersL volume p j e v, fun i ↦ by
    rw [SectionChartData.chartValueL_lowerOrdersL]
    exact hv i⟩

open SobolevSection in
/-- **Sobolev solutions of semilinear elliptic equations lie in every `W^{k,p}`.** On a compact
manifold of dimension `n`, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential
operator of positive natural order `m`, let `Q` be a smooth fibrewise multilinear map
`E_x × ⋯ × E_x → F_x`, and let `1 < p < ∞` and `l + m = k` with `(l + 1) p > n`. If
`f ∈ W^{k,p}(E)`, represented by a section `s`, solves `P f = Q(f, …, f)`, that is, the extension
`P_k f ∈ W^{l,p}(F)` of `P` (`TauCeti.sectionWkpExtension`) is represented by
`x ↦ Q x (s x, …, s x)`, then for every `d` it lies in `W^{k+d,p}(E)`: it is some
`f' ∈ W^{k+d,p}(E)` with its `d` highest derivatives forgotten, and `P_{k+d} f' ∈ W^{l+d,p}(F)` is
represented by the same section. -/
theorem exists_lowerOrdersL_eq_of_sectionWkpExtension_represents_multilinear_apply {m : ℕ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) (hm : 0 < m) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {k l : ℕ} (hkl : l + m = k) (hlp : (n : ℝ) < (l + 1) * p.toReal)
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ContinuousMultilinearMap ℝ (fun _ : ι ↦ V) W,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ E x) (F x)⟯)
    {f : SobolevSection A volume p k} {s : ∀ x, E x} (hs : f.Represents s)
    (hf : (sectionWkpExtension A B P k l f).Represents fun x ↦ Q x fun _ ↦ s x) (d : ℕ) :
    ∃ f' : SobolevSection A volume p (k + d), A.sectionChartData.lowerOrdersL volume p k d f' = f ∧
      (sectionWkpExtension A B P (k + d) (l + d) f').Represents fun x ↦ Q x fun _ ↦ s x := by
  have hkl₀ : (l : ℝ) + m ≤ k := by exact_mod_cast hkl.le
  have hkl' (e : ℕ) : ((l + e : ℕ) : ℝ) + m ≤ ((k + e : ℕ) : ℝ) := by
    rw [← hkl]
    push_cast
    linarith
  -- An element of `W^{k+e,p}(E)` represented by `s` is `f` with derivatives added, and its
  -- extension of order `k + e` solves the equation.
  have hsol (e : ℕ) (v : SobolevSection A volume p (k + e)) (hv : v.Represents s) :
      A.sectionChartData.lowerOrdersL volume p k e v = f ∧
        (sectionWkpExtension A B P (k + e) (l + e) v).Represents fun x ↦ Q x fun _ ↦ s x := by
    have hvf : A.sectionChartData.lowerOrdersL volume p k e v = f :=
      SobolevSection.eq_of_ae_eq_coord (fun i ↦ by
        rw [SectionChartData.chartValueL_lowerOrdersL]
        exact hv i) hs
    refine ⟨hvf, fun i ↦ ?_⟩
    have h := hf i
    rw [← hvf, sectionWkpExtension_lowerOrdersL_apply A B hP hp hp_top e hkl₀,
      ← lowerOrdersL_sectionWkpExtension_apply A B hP hp hp_top e (hkl' e) v,
      SectionChartData.chartValueL_lowerOrdersL] at h
    exact h
  -- The bootstrap: if `s` represents an element of `W^{k+e,p}(E)`, it represents one of
  -- `W^{k+e+1,p}(E)`.
  have hstep (e : ℕ) : ∃ v : SobolevSection A volume p (k + e), v.Represents s := by
    induction e with
    | zero => exact ⟨f, hs⟩
    | succ e ih =>
      obtain ⟨v, hv⟩ := ih
      -- The right side `Q(s, …, s)` lies in `W^{l+e+1,p}(F)`, since `l + e + 1 ≤ k + e`.
      obtain ⟨u, hu⟩ :=
        exists_represents_of_le A (j := l + e + 1) (j' := k + e) (by omega) ⟨v, hv⟩
      obtain ⟨g, hg⟩ :=
        exists_represents_contMDiffSection_apply_of_finrank_lt_mul_of_contMDiffVectorBundle A B
          (by simpa using lt_of_lt_of_le hlp (by gcongr; linarith))
          (ContMDiffSection.ofLE ENat.LEInfty.out Q) (ξ := fun _ ↦ u) (s := fun _ ↦ s) fun _ ↦ hu
      simp only [ContMDiffSection.coe_ofLE] at hg
      have hPv : sectionWkpExtension A B P (k + e) (l + e) v =
          B.sectionChartData.lowerOrderL volume p (l + e) g :=
        SobolevSection.eq_of_ae_eq_coord (hsol e v hv).2 fun i ↦ by
          rw [← SectionChartData.lowerOrdersL_one, SectionChartData.chartValueL_lowerOrdersL]
          exact hg i
      obtain ⟨v', hv', -⟩ := exists_lowerOrderL_eq_of_sectionWkpExtension_eq_lowerOrderL A B hP hPe
        hp hp_top (by rw [← hkl]; push_cast; ring) hPv
      -- `v'` has order `k + e + 1`, which is `k + (e + 1)` by the definition of `Nat.add`.
      refine ⟨v', fun i ↦ ?_⟩
      have h := hv i
      rw [← hv', ← SectionChartData.lowerOrdersL_one, SectionChartData.chartValueL_lowerOrdersL]
        at h
      exact h
  obtain ⟨v, hv⟩ := hstep d
  exact ⟨v, hsol d v hv⟩

/-- **Sobolev solutions of semilinear elliptic equations are smooth.** On a compact manifold of
dimension `n`, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
positive natural order `m`, let `Q` be a smooth fibrewise multilinear map
`E_x × ⋯ × E_x → F_x`, and let `1 < p < ∞` and `l + m = k` with `(l + 1) p > n`. If
`f ∈ W^{k,p}(E)`, represented by a section `s`, solves `P f = Q(f, …, f)`, that is, the extension
`P_k f ∈ W^{l,p}(F)` of `P` (`TauCeti.sectionWkpExtension`) is represented by
`x ↦ Q x (s x, …, s x)`, then `f` is the Sobolev class of a smooth section of `E`. For instance,
for a first-order elliptic `D`, a `W^{1,p}` solution of `D f = Q(f, f)` with `p > n` is smooth. -/
theorem exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_multilinear_apply {m : ℕ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) (hm : 0 < m) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {k l : ℕ} (hkl : l + m = k) (hlp : (n : ℝ) < (l + 1) * p.toReal)
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ContinuousMultilinearMap ℝ (fun _ : ι ↦ V) W,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ E x) (F x)⟯)
    {f : SobolevSection A volume p k} {s : ∀ x, E x} (hs : f.Represents s)
    (hf : (sectionWkpExtension A B P k l f).Represents fun x ↦ Q x fun _ ↦ s x) :
    ∃ t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      f = SobolevSection.ofContMDiffSection A volume p k ⟨t, t.contMDiff.of_le ENat.LEInfty.out⟩ :=
  SobolevSection.exists_eq_ofContMDiffSection_of_forall_exists_chartValueL_ae_eq (q := p)
    fun d ↦ by
      obtain ⟨f', hf', -⟩ :=
        exists_lowerOrdersL_eq_of_sectionWkpExtension_represents_multilinear_apply A B hP hPe hm hp
          hp_top hkl hlp Q hs hf d
      exact ⟨f', fun i ↦ by rw [← hf', SectionChartData.chartValueL_lowerOrdersL]⟩

end TauCeti.IsSectionClassicalElliptic
