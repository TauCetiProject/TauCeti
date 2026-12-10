/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Bootstrap
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Holder
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Atlas.Equiv
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Atlas.Transfer
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection

/-!
# Integrability and smoothness of Sobolev solutions of semilinear elliptic equations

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
Sobolev embedding `W^{k,q}(E) ⊆ L^{q⋆}(E)`, `1/q⋆ = 1/q - k/n`, and Hölder's inequality
(`TauCeti.SobolevSection.exists_represents_multilinear_apply_const_of_inv_add_card_mul_inv_eq_inv`),
the right-hand side lies in `Lʳ(F)` for `1/r = 1/p₀ + |ι|/q⋆`. When `q ≤ r < ∞`, elliptic regularity
in the integrability exponent
(`exists_ofExponentLEL_eq_of_sectionWkpExtension_eq_ofExponentLEL`, in the namespace
`TauCeti.IsSectionClassicalElliptic`) places `f` in `W^{k,r}(E)`
(`exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_multilinear_apply`, in the namespace
`TauCeti.IsSectionClassicalElliptic`). The right-hand side, built in the charts of `A`, is read
in the charts of `B` by the transfer of Sobolev sections between atlases
(`TauCeti.SobolevSection.transfersTo_of_contMDiffVectorBundle`). For a continuous coefficient `φ`,
which is an `L^∞` section, no condition relates the charts of `A` to the trivializations of `F`
(`exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_contMDiffSection_apply`, in the
namespace `TauCeti.IsSectionClassicalElliptic`).

When `φ` is smooth, `k > 0` and `r > n`, the solution is then smooth
(`exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_multilinear_apply_of_lt`, in the
namespace `TauCeti.IsSectionClassicalElliptic`): in `W^{k,r}(E)` it lies above the critical order,
where the bootstrap gains one derivative at a time
(`exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_multilinear_apply`, in the
namespace `TauCeti.IsSectionClassicalElliptic`). So a solution below the critical order, `k q ≤ n`,
is smooth as soon as one gain of integrability carries it past the dimension.

The model case is a first-order elliptic `D` and a quadratic nonlinearity on a four-manifold:
`D f = Q(f, f)` with `Q` a continuous fibrewise bilinear map and `f ∈ W^{1,3}(E)`. The exponents
are `1/12 = 1/3 - 1/4` and `1/6 = 1/12 + 1/12`, so `Q(f, f) ∈ L⁶(F)` and `f ∈ W^{1,6}(E)`
(`exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_bilinear`, in the namespace
`TauCeti.IsSectionClassicalElliptic`). Since `6 > 4`, Morrey's embedding
(`TauCeti.SobolevSection.HasContinuousRepresentatives.of_finrank_lt`) then makes `f` continuous
(`exists_continuous_represents_of_sectionWkpExtension_represents_bilinear`, in the namespace
`TauCeti.IsSectionClassicalElliptic`). For a smooth `Q`, the bootstrap of Taylor's Lecture II,
(5.1)–(5.8), continues by gaining one derivative at a time on the `W^{k,6}` scale, and `f` is
smooth (`exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_bilinear`, in the namespace
`TauCeti.IsSectionClassicalElliptic`). Its Euclidean, interior counterpart, for an operator
`Op(c)` on `ℝ⁴` elliptic on an open set, is
`TauCeti.Symbol.IsEllipticAbove.exists_contDiff_ae_eq_smul_of_eq_bilin`.

## Main results

* `exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_multilinear_apply`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: a `W^{k,q}` solution of `P f = φ(f, …, f)` with
  `1/r = 1/p₀ + |ι| (1/q - k/n)` and `q ≤ r < ∞` lies in `W^{k,r}`.
* `exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_contMDiffSection_apply`, in the
  namespace `TauCeti.IsSectionClassicalElliptic`: the same for a continuous `φ`, `p₀ = ∞`, in any
  atlases.
* `exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_multilinear_apply_of_lt`, in the
  namespace `TauCeti.IsSectionClassicalElliptic`: for a smooth `φ`, `k > 0` and `r > n`, such a
  solution is smooth.
* `exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_bilinear`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: on a four-manifold, a `W^{1,3}` solution of
  `D f = Q(f, f)` for a first-order elliptic `D` and a continuous fibrewise bilinear `Q` lies in
  `W^{1,6}`.
* `exists_continuous_represents_of_sectionWkpExtension_represents_bilinear`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: such a solution has a continuous representative.
* `exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_bilinear`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: for a smooth `Q`, such a solution is smooth.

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

omit [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)] in
/-- If the right-hand side `t` of the equation `P_k f = t`, for `f ∈ W^{k,q}(E)`, represents an
`Lʳ` section of `F` with `q ≤ r < ∞`, then `f ∈ W^{k,r}(E)`. This is elliptic regularity in the
integrability exponent
(`exists_ofExponentLEL_eq_of_sectionWkpExtension_eq_ofExponentLEL`), read through
representatives. -/
private theorem exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_of_represents
    {k : ℕ} (hP : P ∈ sectionClassicalPseudodifferentialOperators k)
    (hPe : IsSectionClassicalElliptic k P) {q r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)] (hq : 1 < q)
    (hqr : q ≤ r) (hr_top : r ≠ ⊤) {f : SobolevSection A volume q k} {t : ∀ x, F x}
    {g : SobolevSection B volume r 0} (hg : g.Represents t)
    (hf : (sectionWkpExtension A B P k 0 f).Represents t) :
    ∃ f' : SobolevSection A volume r k, A.sectionChartData.ofExponentLEL volume k hqr f' = f ∧
      (sectionWkpExtension A B P k 0 f').Represents t := by
  -- The equation reads `P_k f = g` in `L^q(F)`, with `g ∈ Lʳ(F)`.
  have hfg : sectionWkpExtension A B P k 0 f = B.sectionChartData.ofExponentLEL volume 0 hqr g :=
    SobolevSection.eq_of_ae_eq_coord hf fun i ↦ by
      rw [SectionChartData.coeFn_chartValueL_ofExponentLEL]
      exact hg i
  obtain ⟨f', hf', hPf'⟩ := exists_ofExponentLEL_eq_of_sectionWkpExtension_eq_ofExponentLEL A B hP
    hPe hq hqr hr_top (by simp) hfg
  exact ⟨f', hf', hPf' ▸ hg⟩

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
  -- The Sobolev embedding `W^{k,q}(E) ⊆ L^{q⋆}(E)` and Hölder's inequality place `φ(s, …, s)` in
  -- `Lʳ`, in the charts of `A` and then of `B`.
  obtain ⟨w, hw⟩ :=
    SobolevSection.exists_represents_multilinear_apply_const_of_inv_add_card_mul_inv_eq_inv A h
      hqstar (by simpa using hexp) hr hφ hs
  obtain ⟨g, hg⟩ := SobolevSection.transfersTo_iff.1
    (SobolevSection.transfersTo_of_contMDiffVectorBundle (A := A.ofBaseSet h) (B := B)) w _ hw
  exact exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_of_represents A B hP hPe hq hqr
    hr_top hg hf

/-- **Integrability of Sobolev solutions of semilinear elliptic equations, continuous
coefficients.** On a compact manifold of dimension `n`, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of natural order `k`, and let `Q` be a continuous fibrewise
multilinear map `E_x × ⋯ × E_x → F_x` with `|ι|` arguments. Let `1/q⋆ + k/n = 1/q` with `1 < q`
and `q⋆ < ∞`, and `|ι|/q⋆ = 1/r` with `q ≤ r < ∞`. If `f ∈ W^{k,q}(E)`, represented by a section
`s`, solves `P f = Q(f, …, f)`, that is, the extension `P_k f ∈ L^q(F)` of `P`
(`TauCeti.sectionWkpExtension`) is represented by `x ↦ Q x (s x, …, s x)`, then `f` lies in
`W^{k,r}(E)`: it is some `f' ∈ W^{k,r}(E)` read in `W^{k,q}(E)`, and `P_k f'` is represented by
the same section. Unlike
`exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_multilinear_apply`, no condition relates
the charts of `A` to the trivializations of `F`. -/
theorem exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_contMDiffSection_apply
    {k : ℕ} (hP : P ∈ sectionClassicalPseudodifferentialOperators k)
    (hPe : IsSectionClassicalElliptic k P) {ι : Type*} [Fintype ι] {q qstar r : ℝ≥0∞}
    [Fact (1 ≤ q)] [Fact (1 ≤ r)] (hq : 1 < q) (hqstar : qstar ≠ ⊤)
    (hexp : qstar⁻¹ + k * (n : ℝ≥0∞)⁻¹ = q⁻¹) (hr : Fintype.card ι * qstar⁻¹ = r⁻¹)
    (hqr : q ≤ r) (hr_top : r ≠ ⊤)
    (Q : Cₛ^0⟮𝓘(ℝ, CoordinateSpace n); ContinuousMultilinearMap ℝ (fun _ : ι ↦ V) W,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ E x) (F x)⟯)
    {f : SobolevSection A volume q k} {s : ∀ x, E x} (hs : f.Represents s)
    (hf : (sectionWkpExtension A B P k 0 f).Represents fun x ↦ Q x fun _ ↦ s x) :
    ∃ f' : SobolevSection A volume r k, A.sectionChartData.ofExponentLEL volume k hqr f' = f ∧
      (sectionWkpExtension A B P k 0 f').Represents fun x ↦ Q x fun _ ↦ s x := by
  -- The Sobolev embedding `W^{k,q}(E) ⊆ L^{q⋆}(E)` and Hölder's inequality place `Q(s, …, s)` in
  -- `Lʳ`, read in the charts of `B`.
  obtain ⟨g, hg⟩ :=
    SobolevSection.exists_represents_contMDiffSection_apply_const_of_inv_add_card_mul_inv_eq_inv A
      B hqstar (by simpa using hexp) hr Q hs
  exact exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_of_represents A B hP hPe hq hqr
    hr_top hg hf

/-- **Smoothness of Sobolev solutions of semilinear elliptic equations below the critical order.**
On a compact manifold of dimension `n`, let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of positive natural order `k`, and let `Q` be a smooth fibrewise
multilinear map `E_x × ⋯ × E_x → F_x` with `|ι|` arguments. Let `1/q⋆ + k/n = 1/q` with `1 < q`
and `q⋆ < ∞`, and `|ι|/q⋆ = 1/r` with `q ≤ r` and `n < r`. If `f ∈ W^{k,q}(E)`, represented by a
section `s`, solves `P f = Q(f, …, f)`, that is, the extension `P_k f ∈ L^q(F)` of `P`
(`TauCeti.sectionWkpExtension`) is represented by `x ↦ Q x (s x, …, s x)`, then `f` is the Sobolev
class of a smooth section of `E`. Here `f` need not lie above the critical order, `k q ≤ n` being
allowed: one gain of integrability places it in `W^{k,r}(E)` with `r > n`, where Sobolev solutions
are smooth
(`exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_multilinear_apply`). -/
theorem exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_multilinear_apply_of_lt
    {k : ℕ} (hP : P ∈ sectionClassicalPseudodifferentialOperators k)
    (hPe : IsSectionClassicalElliptic k P) (hk : 0 < k) {ι : Type*} [Fintype ι]
    {q qstar r : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hqstar : qstar ≠ ⊤)
    (hexp : qstar⁻¹ + k * (n : ℝ≥0∞)⁻¹ = q⁻¹) (hr : Fintype.card ι * qstar⁻¹ = r⁻¹)
    (hqr : q ≤ r) (hnr : (n : ℝ) < r.toReal)
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ContinuousMultilinearMap ℝ (fun _ : ι ↦ V) W,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ E x) (F x)⟯)
    {f : SobolevSection A volume q k} {s : ∀ x, E x} (hs : f.Represents s)
    (hf : (sectionWkpExtension A B P k 0 f).Represents fun x ↦ Q x fun _ ↦ s x) :
    ∃ t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      f = SobolevSection.ofContMDiffSection A volume q k
        ⟨t, t.contMDiff.of_le ENat.LEInfty.out⟩ := by
  have : Fact (1 ≤ r) := ⟨hq.le.trans hqr⟩
  -- `n < r` forces `r < ∞`, since `(∞ : ℝ≥0∞).toReal = 0`.
  have hr_top : r ≠ ⊤ := by
    rintro rfl
    exact (Nat.cast_nonneg n).not_gt (by simpa using hnr)
  -- One gain of integrability: `f ∈ W^{k,r}(E)`.
  obtain ⟨f', rfl, hf'⟩ :=
    exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_contMDiffSection_apply A B hP hPe
      hq hqstar hexp hr hqr hr_top (ContMDiffSection.ofLE (𝕜 := ℝ) zero_le Q) hs
      (by simpa only [ContMDiffSection.coe_ofLE] using hf)
  -- Above the critical order, `r > n`, Sobolev solutions are smooth.
  obtain ⟨t, rfl⟩ :=
    exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_multilinear_apply A B
      (p := r) hP hPe hk (hq.trans_le hqr) hr_top (zero_add k) (by simpa using hnr) Q
      (s := s) (fun i ↦ by simpa only [SectionChartData.coeFn_chartValueL_ofExponentLEL] using hs i)
      (by simpa only [ContMDiffSection.coe_ofLE] using hf')
  exact ⟨t, SobolevSection.ofExponentLEL_ofContMDiffSection hqr _⟩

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

/-- The Sobolev exponent of `W^{1,3}` in dimension four: `1/12 + 1/4 = 1/3`. -/
private theorem inv_twelve_add_one_mul_inv_four :
    (12 : ℝ≥0∞)⁻¹ + ((1 : ℕ) : ℝ≥0∞) * ((4 : ℕ) : ℝ≥0∞)⁻¹ = 3⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
  simp [ENNReal.toReal_inv]
  norm_num

/-- The Hölder exponent of a product of two `L^{12}` factors: `2/12 = 1/6`. -/
private theorem card_fin_two_mul_inv_twelve :
    (Fintype.card (Fin 2) : ℝ≥0∞) * (12 : ℝ≥0∞)⁻¹ = 6⁻¹ := by
  rw [Fintype.card_fin,
    ← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)]
  simp [ENNReal.toReal_inv]
  norm_num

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
  exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_contMDiffSection_apply A B
    (k := 1) (by simpa using hD) (by simpa using hDe) (qstar := 12) (r := 6)
    (hq := by norm_num) (hqstar := by simp) inv_twelve_add_one_mul_inv_four
    card_fin_two_mul_inv_twelve (hqr := by norm_num) (hr_top := by simp) Q hs hf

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
    exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_bilinear A B hD hDe Q hs hf
  -- Morrey's embedding: `W^{1,6}` sections are continuous in dimension `4 < 6`.
  obtain ⟨t, ht, hft⟩ := SobolevSection.hasContinuousRepresentatives_iff.1
    (SobolevSection.HasContinuousRepresentatives.of_finrank_lt (A := A) (μ := volume) (p := 6)
      (by norm_num)) f'
  refine ⟨t, ht, fun i ↦ ?_⟩
  rw [SectionChartData.coeFn_chartValueL_ofExponentLEL]
  exact hft i

/-- **Smoothness of `W^{1,3}` solutions of a quadratic elliptic equation in dimension four.** On a
compact four-manifold, let `D : Γ(E) → Γ(F)` be a first-order elliptic classical
pseudodifferential operator, such as an elliptic first-order differential operator, and `Q` a
smooth fibrewise bilinear map `E_x × E_x → F_x`. If `f ∈ W^{1,3}(E)`, represented by a section
`s`, solves `D f = Q(f, f)`, that is, the extension `D_1 f ∈ L³(F)` of `D` is represented by
`x ↦ Q x (s x, s x)`, then `f` is the Sobolev class of a smooth section of `E`. Indeed
`f ∈ W^{1,6}(E)` (`exists_ofExponentLEL_eq_of_sectionWkpExtension_represents_bilinear`), and
`W^{1,6}` solutions are smooth since `6` exceeds the dimension. -/
theorem exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_bilinear
    (hD : D ∈ sectionClassicalPseudodifferentialOperators 1)
    (hDe : IsSectionClassicalElliptic 1 D)
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ V) W,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E x) (F x)⟯)
    {f : SobolevSection A volume 3 1} {s : ∀ x, E x} (hs : f.Represents s)
    (hf : (sectionWkpExtension A B D 1 0 f).Represents fun x ↦ Q x fun _ ↦ s x) :
    ∃ t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 4); V, E⟯,
      f = SobolevSection.ofContMDiffSection A volume 3 1
        ⟨t, t.contMDiff.of_le ENat.LEInfty.out⟩ :=
  exists_eq_ofContMDiffSection_of_sectionWkpExtension_represents_multilinear_apply_of_lt A B
    (k := 1) (by simpa using hD) (by simpa using hDe) one_pos (qstar := 12) (r := 6)
    (hq := by norm_num) (hqstar := by simp) inv_twelve_add_one_mul_inv_four
    card_fin_two_mul_inv_twelve (hqr := by norm_num) (by norm_num) Q hs hf

end DimensionFour

end TauCeti.IsSectionClassicalElliptic
