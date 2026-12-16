/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Wkp
public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Semilinear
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

**Below the critical order, one gain in integrability may suffice.** If `P` has order `k ≥ 1` and
`f ∈ W^{k,q}(E)` with `q` too small for the bootstrap, the Sobolev embedding and Hölder's
inequality still place `Q(f, …, f)` in `Lʳ(F)` for `1/r = |ι| (1/q - k/n)`, and elliptic
regularity in the exponent places `f` in `W^{k,r}(E)`
(`exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_multilinear_apply`). When `q ≤ r` and
`r > n` the bootstrap then applies at the exponent `r`, so `f` is smooth
(`exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_multilinear_apply_of_inv_add`,
in the namespace `TauCeti.IsSectionClassicalElliptic`). The model case is a first-order elliptic
`D` and a smooth fibrewise bilinear `Q` on a compact four-manifold: a `W^{1,3}` solution of
`D f = Q(f, f)` is smooth, through `f ∈ L^{12}(E)`, `Q(f, f) ∈ L⁶(F)` and `f ∈ W^{1,6}(E)`
(`exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_bilinear`, in the same
namespace).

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
* `exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_multilinear_apply_of_inv_add`,
  in the namespace `TauCeti.IsSectionClassicalElliptic`: a `W^{k,q}` solution with
  `1/r = |ι| (1/q - k/n)`, `q ≤ r < ∞` and `n < r` is smooth.
* `exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_bilinear`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: on a compact four-manifold, a `W^{1,3}` solution of
  `D f = Q(f, f)` for a first-order elliptic `D` and a smooth fibrewise bilinear `Q` is smooth.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II,
  (5.1)–(5.8) (the parametrix bootstrap of regularity for nonlinear elliptic equations).
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003),
  Theorem 4.12 (the Sobolev embedding) and Theorem 4.39 (the algebra property of `W^{k,p}` for
  `k p > n`).
-/

public section

noncomputable section

open Bundle MeasureTheory Module
open scoped ContDiff Manifold ENNReal

namespace TauCeti.IsSectionClassicalElliptic

section General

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
      eq_of_ae_eq_coord (hv.lowerOrdersL e) hs
    refine ⟨hvf, (represents_lowerOrdersL_iff e).1 ?_⟩
    rwa [lowerOrdersL_sectionWkpExtension_apply A B hP hp hp_top e (hkl' e) v,
      ← sectionWkpExtension_lowerOrdersL_apply A B hP hp hp_top e hkl₀, hvf]
  -- The bootstrap: if `s` represents an element of `W^{k+e,p}(E)`, it represents one of
  -- `W^{k+e+1,p}(E)`.
  have hstep (e : ℕ) : ∃ v : SobolevSection A volume p (k + e), v.Represents s := by
    induction e with
    | zero => exact ⟨f, hs⟩
    | succ e ih =>
      obtain ⟨v, hv⟩ := ih
      -- The right side `Q(s, …, s)` lies in `W^{l+e+1,p}(F)`, since `l + e + 1 ≤ k + e`.
      obtain ⟨u, hu⟩ := exists_represents_of_le (j := l + e + 1) (by omega) ⟨v, hv⟩
      -- The critical-order condition for `l + e + 1`; `CoordinateSpace n` has dimension `n`
      -- (`finrank_euclideanSpace_fin`).
      have hle : (n : ℝ) < ((l + e + 1 : ℕ) : ℝ) * p.toReal :=
        hlp.trans_le (by gcongr; push_cast; linarith)
      obtain ⟨g, hg⟩ :=
        exists_represents_contMDiffSection_apply_of_finrank_lt_mul_of_contMDiffVectorBundle A B
          (by rwa [finrank_euclideanSpace_fin])
          (ContMDiffSection.ofLE ENat.LEInfty.out Q) (ξ := fun _ ↦ u) (s := fun _ ↦ s) fun _ ↦ hu
      simp only [ContMDiffSection.coe_ofLE] at hg
      have hPv : sectionWkpExtension A B P (k + e) (l + e) v =
          B.sectionChartData.lowerOrderL volume p (l + e) g :=
        eq_of_ae_eq_coord (hsol e v hv).2 hg.lowerOrderL
      obtain ⟨v', hv', -⟩ := exists_lowerOrderL_eq_of_sectionWkpExtension_eq_lowerOrderL A B hP hPe
        hp hp_top (by rw [← hkl]; push_cast; ring) hPv
      -- `v'` has order `k + e + 1`, which is `k + (e + 1)` by the definition of `Nat.add`.
      rw [← hv', represents_lowerOrderL_iff] at hv
      exact ⟨v', hv⟩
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

open SobolevSection in
/-- **Sobolev solutions of semilinear elliptic equations are smooth after one gain in
integrability.** On a compact manifold of dimension `n`, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of positive natural order `k` and `Q` a smooth fibrewise
multilinear map `E_x × ⋯ × E_x → F_x` with `|ι|` arguments. Let `1/q⋆ + k/n = 1/q` with `1 < q`,
and `|ι|/q⋆ = 1/r` with `q ≤ r < ∞` and `n < r` (so `q⋆ < ∞`). If `f ∈ W^{k,q}(E)`, represented
by a section `s`, solves `P f = Q(f, …, f)`, that is, the extension `P_k f ∈ L^q(F)` of `P`
(`TauCeti.sectionWkpExtension`) is represented by `x ↦ Q x (s x, …, s x)`, then `f` is the Sobolev
class of a smooth section of `E`. Here `f` need not satisfy the critical-order condition `q > n`
of `exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_multilinear_apply`: the
equation first places `f` in `W^{k,r}(E)`. No condition relates the charts of `A` to the
trivializations of `F`. -/
theorem exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_multilinear_apply_of_inv_add
    {k : ℕ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators k)
    (hPe : IsSectionClassicalElliptic k P) (hk : 0 < k) {q qstar r : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 1 < q) (hexp : qstar⁻¹ + k * (n : ℝ≥0∞)⁻¹ = q⁻¹)
    (hr : Fintype.card ι * qstar⁻¹ = r⁻¹) (hqr : q ≤ r) (hnr : (n : ℝ) < r.toReal)
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ContinuousMultilinearMap ℝ (fun _ : ι ↦ V) W,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ E x) (F x)⟯)
    {f : SobolevSection A volume q k} {s : ∀ x, E x} (hs : f.Represents s)
    (hf : (sectionWkpExtension A B P k 0 f).Represents fun x ↦ Q x fun _ ↦ s x) :
    ∃ t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      f = ofContMDiffSection A volume q k ⟨t, t.contMDiff.of_le ENat.LEInfty.out⟩ := by
  have : Fact (1 ≤ r) := ⟨(Fact.out : 1 ≤ q).trans hqr⟩
  -- `n < r` forces `r < ∞`, since `(∞ : ℝ≥0∞).toReal = 0`.
  have hr_top : r ≠ ⊤ := by
    rintro rfl
    exact (Nat.cast_nonneg n).not_gt (by simpa using hnr)
  -- If `q⋆ = ∞`, then `1/r = |ι|/q⋆ = 0`, that is, `r = ∞`.
  have hqstar : qstar ≠ ⊤ := fun h ↦ hr_top (by simpa [h] using hr.symm)
  -- The equation places `f` in `W^{k,r}(E)`: it is `f'` read in `W^{k,q}(E)`.
  obtain ⟨f', rfl, hf'⟩ :=
    exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_contMDiffSection_apply A B hP hPe
      hq hqstar hexp hr hqr hr_top (ContMDiffSection.ofLE (𝕜 := ℝ) zero_le Q) hs
      (by simpa only [ContMDiffSection.coe_ofLE] using hf)
  have hs' : f'.Represents s := fun i ↦ by
    simpa only [SectionChartData.coeFn_chartValueL_ofExponentLEL] using hs i
  -- Since `r > n`, the bootstrap lifts `f'` to every `W^{k+d,r}(E)`.
  refine exists_eq_ofContMDiffSection_of_forall_exists_chartValueL_ae_eq (q := r) fun d ↦ ?_
  obtain ⟨f'', hf'', -⟩ :=
    exists_lowerOrdersL_eq_of_sectionWkpExtension_represents_multilinear_apply A B hP hPe hk
      (hq.trans_le hqr) hr_top (zero_add k) (by simpa using hnr) Q hs'
      (by simpa only [ContMDiffSection.coe_ofLE] using hf') d
  exact ⟨f'', fun i ↦ by
    rw [SectionChartData.coeFn_chartValueL_ofExponentLEL, ← hf'',
      SectionChartData.chartValueL_lowerOrdersL]⟩

end General

section DimensionFour

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace 4) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace 4) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace 4)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace 4)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]
  (A : FiniteBundleAtlas (CoordinateSpace 4) M V E)
  (B : FiniteBundleAtlas (CoordinateSpace 4) M W F)
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); W, F⟯}

/-- **`W^{1,3}` solutions of a quadratic elliptic equation in dimension four are smooth.** On a
compact four-manifold, let `D : Γ(E) → Γ(F)` be a first-order elliptic classical
pseudodifferential operator, such as an elliptic first-order differential operator, and `Q` a
smooth fibrewise bilinear map `E_x × E_x → F_x`. If `f ∈ W^{1,3}(E)`, represented by a section
`s`, solves `D f = Q(f, f)`, that is, the extension `D_1 f ∈ L³(F)` of `D` is represented by
`x ↦ Q x (s x, s x)`, then `f` is the Sobolev class of a smooth section of `E`. The exponents are
`f ∈ L^{12}(E)` by the Sobolev embedding (`1/12 = 1/3 - 1/4`), `Q(f, f) ∈ L⁶(F)` by Hölder's
inequality (`1/6 = 1/12 + 1/12`), hence `f ∈ W^{1,6}(E)`, and `6` exceeds the dimension. -/
theorem exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_bilinear
    (hD : D ∈ sectionClassicalPseudodifferentialOperators 1)
    (hDe : IsSectionClassicalElliptic 1 D)
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ V) W,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E x) (F x)⟯)
    {f : SobolevSection A volume 3 1} {s : ∀ x, E x} (hs : f.Represents s)
    (hf : (sectionWkpExtension A B D 1 0 f).Represents fun x ↦ Q x fun _ ↦ s x) :
    ∃ t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); V, E⟯,
      f = SobolevSection.ofContMDiffSection A volume 3 1
        ⟨t, t.contMDiff.of_le ENat.LEInfty.out⟩ := by
  -- The equation places `f` in `W^{1,6}(E)`: it is `f'` read in `W^{1,3}(E)`.
  obtain ⟨f', rfl, hf'⟩ := exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_bilinear A B
    hD hDe ⟨Q, Q.contMDiff.of_le zero_le⟩ hs hf
  have hs' : f'.Represents s := fun i ↦ by
    simpa only [SectionChartData.coeFn_chartValueL_ofExponentLEL] using hs i
  -- Since `6 > 4`, the bootstrap at the exponent `6` makes `f'` smooth.
  obtain ⟨t, rfl⟩ :=
    exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_multilinear_apply A B
      (by simpa using hD) (by simpa using hDe) (hm := one_pos) (hp := by norm_num)
      (hp_top := by simp) (hkl := zero_add 1) (hlp := by norm_num) Q hs' hf'
  exact ⟨t, SobolevSection.ofExponentLEL_ofContMDiffSection _ _⟩

end DimensionFour

end TauCeti.IsSectionClassicalElliptic
