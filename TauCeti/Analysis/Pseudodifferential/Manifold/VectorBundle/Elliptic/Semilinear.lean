/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Wkp
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Holder
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Atlas.Equiv
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Atlas.Transfer
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection

/-!
# Integrability of Sobolev solutions of semilinear elliptic equations between bundles

Let `M` be a compact manifold modelled on `ℝⁿ`, `E`, `F` smooth complex vector bundles over `M`
with finite bundle atlases `A` and `B`, and `P : Γ(E) → Γ(F)` an elliptic classical
pseudodifferential operator of natural order `k`. This file studies Sobolev solutions
`f ∈ W^{k,q}(E)` of the semilinear equation

`P f = φ(f, …, f)`,

where `φ` is a fibrewise multilinear map `E_x × ⋯ × E_x → F_x` with `|ι|` arguments and
coefficients in `L^{p₀}`, for instance a continuous fibrewise bilinear map. The equation is read
through the extension `P_k : W^{k,q}(E) → W^{0,q}(F) = L^q(F)` of `P`
(`TauCeti.sectionWkpExtension`): the image of `f` is represented by the section
`x ↦ φ x (f x, …, f x)`.

Solutions are more integrable than assumed, as long as the nonlinearity is not too strong. By the
Sobolev embedding `W^{k,q}(E) ⊆ L^{q⋆}(E)`, `1/q⋆ = 1/q - k/n`
(`TauCeti.SobolevSection.exists_sobolevEmbeddingL_of_inv_add_eq`), and Hölder's inequality
(`TauCeti.SobolevSection.exists_represents_multilinear_apply_of_inv_add_sum_inv_eq_inv`), the
right-hand side lies in `Lʳ(F)` for `1/r = 1/p₀ + |ι|/q⋆`. When `q ≤ r < ∞`, elliptic regularity
in the integrability exponent
(`exists_ofExponentLEL_eq_of_sectionWkpExtension_eq_ofExponentLEL`, in the namespace
`TauCeti.IsSectionClassicalElliptic`) places `f` in `W^{k,r}(E)`
(`exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_multilinear_apply`, in the namespace
`TauCeti.IsSectionClassicalElliptic`). The right-hand side, built in the charts of `A`, is read
in the charts of `B` by the transfer of Sobolev sections between atlases
(`TauCeti.SobolevSection.transfersTo_of_contMDiffVectorBundle`).

The model case is a first-order elliptic `D` and a quadratic nonlinearity on a four-manifold:
`D f = Q(f, f)` with `Q` a continuous fibrewise bilinear map and `f ∈ W^{1,3}(E)`. The exponents
are `1/12 = 1/3 - 1/4` and `1/6 = 1/12 + 1/12`, so `Q(f, f) ∈ L⁶(F)` and `f ∈ W^{1,6}(E)`
(`exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_bilinear`, in the namespace
`TauCeti.IsSectionClassicalElliptic`). Since `6 > 4`, Morrey's embedding
(`TauCeti.SobolevSection.HasContinuousRepresentatives.of_finrank_lt`) then makes `f` continuous
(`exists_continuous_represents_of_sectionWkpExtension_represents_bilinear`, in the namespace
`TauCeti.IsSectionClassicalElliptic`).
This is the first round of the bootstrap of Taylor's Lecture II, (5.1)–(5.8), which continues by
gaining one derivative at a time on the `W^{k,6}` scale. Its Euclidean, interior counterpart, for
an operator `Op(c)` on `ℝ⁴` elliptic on an open set, is
`TauCeti.Symbol.IsEllipticAbove.exists_contDiff_ae_eq_smul_of_eq_bilin`.

## Main results

* `exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_multilinear_apply`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: a `W^{k,q}` solution of `P f = φ(f, …, f)` with
  `1/r = 1/p₀ + |ι| (1/q - k/n)` and `q ≤ r < ∞` lies in `W^{k,r}`.
* `exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_bilinear`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: on a four-manifold, a `W^{1,3}` solution of
  `D f = Q(f, f)` for a first-order elliptic `D` and a continuous fibrewise bilinear `Q` lies in
  `W^{1,6}`.
* `exists_continuous_represents_of_sectionWkpExtension_represents_bilinear`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: such a solution has a continuous representative.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II,
  (5.1)–(5.8) (the parametrix bootstrap of regularity for nonlinear elliptic equations).
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003),
  Theorem 4.12 (the Sobolev embedding).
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
  (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt W F (A.center i)).baseSet)

/-- **Integrability of Sobolev solutions of semilinear elliptic equations.** On a compact manifold
of dimension `n`, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of
natural order `k`, and let `φ` represent an `L^{p₀}` section of the bundle of fibrewise
multilinear maps `x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ E x) (F x)`. Let
`1/q⋆ + k/n = 1/q` with `1 < q` and `q⋆ < ∞`, and `1/p₀ + |ι|/q⋆ = 1/r` with `q ≤ r < ∞`. If
`f ∈ W^{k,q}(E)`, represented by a section `s`, solves `P f = φ(f, …, f)`, that is, the extension
`P_k f ∈ L^q(F)` of `P` (`TauCeti.sectionWkpExtension`) is represented by
`x ↦ φ x (s x, …, s x)`, then `f` lies in `W^{k,r}(E)`: it is some `f' ∈ W^{k,r}(E)` read in
`W^{k,q}(E)`, and `P_k f'` is represented by the same section. -/
theorem exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_multilinear_apply
    {k : ℕ} (hP : P ∈ sectionClassicalPseudodifferentialOperators k)
    (hPe : IsSectionClassicalElliptic k P) {ι : Type*} [Fintype ι] {q qstar p₀ r : ℝ≥0∞}
    [Fact (1 ≤ q)] [Fact (1 ≤ p₀)] [Fact (1 ≤ r)] (hq : 1 < q) (hqstar : qstar ≠ ⊤)
    (hexp : qstar⁻¹ + k * (n : ℝ≥0∞)⁻¹ = q⁻¹) (hr : p₀⁻¹ + Fintype.card ι * qstar⁻¹ = r⁻¹)
    (hqr : q ≤ r) (hr_top : r ≠ ⊤)
    {α : SobolevSection (A.continuousMultilinearMap ℝ ι h) volume p₀ 0}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ E x) (F x)} (hφ : α.Represents φ)
    {f : SobolevSection A volume q k} {s : ∀ x, E x} (hs : f.Represents s)
    (hf : (sectionWkpExtension A B P k 0 f).Represents fun x ↦ φ x fun _ ↦ s x) :
    ∃ f' : SobolevSection A volume r k, A.sectionChartData.ofExponentLEL volume k hqr f' = f ∧
      (sectionWkpExtension A B P k 0 f').Represents fun x ↦ φ x fun _ ↦ s x := by
  have : Fact (1 ≤ qstar) := ⟨one_le_of_inv_add_eq_inv hexp⟩
  -- The Sobolev embedding places `s` in `L^{q⋆}(E)`.
  have hemb := SobolevSection.exists_sobolevEmbeddingL_of_inv_add_eq A volume 0 k hqstar
    (by simpa using hexp)
  -- The embedding is stated on `W^{0 + k,q}`; `0 + k` is not syntactically `k`.
  rw [zero_add] at hemb
  obtain ⟨T, hT⟩ := hemb
  -- Hölder's inequality places `φ(s, …, s)` in `Lʳ`, in the charts of `A` and then of `B`.
  obtain ⟨w, hw⟩ :=
    SobolevSection.exists_represents_multilinear_apply_of_inv_add_sum_inv_eq_inv A h
      (p := fun _ ↦ qstar) (by simpa [Finset.card_univ, nsmul_eq_mul] using hr) hφ
      (ξ := fun _ ↦ T f) fun _ i ↦ (hT f i).trans (hs i)
  obtain ⟨g, hg⟩ := SobolevSection.transfersTo_iff.1
    (SobolevSection.transfersTo_of_contMDiffVectorBundle (A := A.ofBaseSet h) (B := B)) w _ hw
  -- So the equation reads `P_k f = g` in `L^q(F)`, with `g ∈ Lʳ(F)`.
  have hfg : sectionWkpExtension A B P k 0 f = B.sectionChartData.ofExponentLEL volume 0 hqr g :=
    SobolevSection.eq_of_ae_eq_coord hf fun i ↦ by
      rw [SectionChartData.coeFn_chartValueL_ofExponentLEL]
      exact hg i
  obtain ⟨f', hf', hPf'⟩ := exists_ofExponentLEL_eq_of_sectionWkpExtension_eq_ofExponentLEL A B hP
    hPe hq hqr hr_top (by simp) hfg
  exact ⟨f', hf', hPf' ▸ hg⟩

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
  (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt W F (A.center i)).baseSet)

include h in
/-- **The first round of the bootstrap for a quadratic elliptic equation in dimension four.** On a
compact four-manifold, let `D : Γ(E) → Γ(F)` be a first-order elliptic classical
pseudodifferential operator, such as an elliptic first-order differential operator, and `Q` a
continuous fibrewise bilinear map `E_x × E_x → F_x`. If `f ∈ W^{1,3}(E)`, represented by a
section `s`, solves `D f = Q(f, f)`, that is, the extension `D_1 f ∈ L³(F)` of `D` is represented
by `x ↦ Q x (s x, s x)`, then `f` lies in `W^{1,6}(E)`: it is some `f' ∈ W^{1,6}(E)` read in
`W^{1,3}(E)`, and `D_1 f'` is represented by the same section. The exponents are `f ∈ L^{12}(E)`
by the Sobolev embedding (`1/12 = 1/3 - 1/4`) and `Q(f, f) ∈ L⁶(F)` by Hölder's inequality
(`1/6 = 1/12 + 1/12`). -/
theorem exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_bilinear
    (hD : D ∈ sectionClassicalPseudodifferentialOperators 1)
    (hDe : IsSectionClassicalElliptic 1 D)
    (Q : Cₛ^0⟮𝓘(ℝ, CoordinateSpace 4); ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ V) W,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E x) (F x)⟯)
    {f : SobolevSection A volume 3 1} {s : ∀ x, E x} (hs : f.Represents s)
    (hf : (sectionWkpExtension A B D 1 0 f).Represents fun x ↦ Q x fun _ ↦ s x) :
    ∃ f' : SobolevSection A volume 6 1,
      A.sectionChartData.ofExponentLEL volume 1 (by norm_num) f' = f ∧
        (sectionWkpExtension A B D 1 0 f').Represents fun x ↦ Q x fun _ ↦ s x :=
  exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_multilinear_apply A B h
    (k := 1) (by simpa using hD) (by simpa using hDe) (qstar := 12) (p₀ := ⊤) (r := 6)
    (hq := by norm_num) (hqstar := by simp)
    (hexp := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
        ENNReal.toReal_add (by simp) (by simp)]
      simp [ENNReal.toReal_inv]
      norm_num)
    (hr := by
      rw [ENNReal.inv_top, zero_add, Fintype.card_fin,
        ← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)]
      simp [ENNReal.toReal_inv]
      norm_num)
    (hqr := by norm_num) (hr_top := by simp)
    (SobolevSection.chartValueL_ofContMDiffSection_ae _ volume ⊤ 0 Q) hs hf

include h in
/-- **Continuity of `W^{1,3}` solutions of a quadratic elliptic equation in dimension four.** On a
compact four-manifold, let `D : Γ(E) → Γ(F)` be a first-order elliptic classical
pseudodifferential operator and `Q` a continuous fibrewise bilinear map `E_x × E_x → F_x`. If
`f ∈ W^{1,3}(E)`, represented by a section `s`, solves `D f = Q(f, f)`, then `f` has a continuous
representative: a continuous section `t` of `E` whose readings in the charts agree almost
everywhere with the chart data of `f`. Indeed `f ∈ W^{1,6}(E)`
(`exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_bilinear`), and `W^{1,6}` sections
are continuous by Morrey's embedding, since `6` exceeds the dimension. -/
theorem exists_continuous_represents_of_sectionWkpExtension_represents_bilinear
    (hD : D ∈ sectionClassicalPseudodifferentialOperators 1)
    (hDe : IsSectionClassicalElliptic 1 D)
    (Q : Cₛ^0⟮𝓘(ℝ, CoordinateSpace 4); ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ V) W,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E x) (F x)⟯)
    {f : SobolevSection A volume 3 1} {s : ∀ x, E x} (hs : f.Represents s)
    (hf : (sectionWkpExtension A B D 1 0 f).Represents fun x ↦ Q x fun _ ↦ s x) :
    ∃ t : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' V x (t x)) ∧ f.Represents t := by
  obtain ⟨f', rfl, -⟩ :=
    exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_bilinear A B h hD hDe Q hs hf
  -- Morrey's embedding: `W^{1,6}` sections are continuous in dimension `4 < 6`.
  obtain ⟨t, ht, hft⟩ := SobolevSection.hasContinuousRepresentatives_iff.1
    (SobolevSection.HasContinuousRepresentatives.of_finrank_lt (A := A) (μ := volume) (p := 6)
      (by norm_num)) f'
  refine ⟨t, ht, fun i ↦ ?_⟩
  rw [SectionChartData.coeFn_chartValueL_ofExponentLEL]
  exact hft i

end DimensionFour

end TauCeti.IsSectionClassicalElliptic
