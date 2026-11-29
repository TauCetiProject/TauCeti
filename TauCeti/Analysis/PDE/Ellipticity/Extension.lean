/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Calculus.ContDiff.BoundedDerivatives
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.Analysis.Normed.Operator.Holder
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Extending a uniformly elliptic field to the whole space

Results about a divergence-form operator on the whole space or on a half-space, such as global
`H²` regularity, ask for a coefficient field that is uniformly elliptic and Lipschitz there. A field
`a` that is uniformly elliptic and Lipschitz only on a set `S`, possibly up to part of its
boundary, can be brought into that form near a compact set `C` without changing it on `S` near
`C`. Extend `a` from `S` entrywise by McShane's extension to a Lipschitz field `ā` on the whole
space, and take a smooth cutoff `χ` equal to one near `C` and supported in an open `U ⊇ C`. The
field `χ ā + (1 - χ) λ I` is bounded and Lipschitz on the whole space, it agrees with `a` on
`S ∩ W` for an open `W` with `C ⊆ W ⊆ U`, and it is uniformly elliptic with the same constants
`λ, Λ` on any prescribed set `T` with `T ∩ U ⊆ S`, such as a half-space that coincides with `S`
near `C`.

When `a` has entries of class `Cᵏ` near `C`, for some `k ≥ 1`, the same cutoff gives a field `a'`
whose entries are of class `Cᵏ`, with derivatives of every order at most `k` bounded on the whole
space, since `a' - λ I` has compact support. This is the form needed by the higher regularity
theorems on a half-space.

The case of a field that is locally Lipschitz and uniformly elliptic on an open set `Ω`, with
`C ⊆ Ω` and `T` the whole space, is a corollary: apply the construction with `S` a compact
neighbourhood of `C` in `Ω`, on which `a` is Lipschitz.

Without any regularity there is a simpler extension: a measurable field that is uniformly elliptic
on an open set `Ω`, extended by `λ I` off `Ω`, is a measurable field that is uniformly elliptic with
the same constants on the whole space. The boundary De Giorgi estimates use it to pass from a
subsolution on `Ω` to its zero extension on the whole space.

## Main declarations

* `TauCeti.PDE.UniformlyEllipticOn.exists_lipschitzWith_eqOn_inter`: a field uniformly elliptic
  and Lipschitz on a set `S` agrees, near a compact set `C` that may meet the boundary of `S`,
  with a bounded Lipschitz field on the whole space that is uniformly elliptic on a prescribed
  set `T`, such as a half-space that coincides with `S` near `C`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_contDiff_eqOn_inter`: the same for a field with entries
  of class `Cᵏ` near `C`, giving a field with entries of class `Cᵏ` whose derivatives of every
  order at most `k` are bounded.
* `TauCeti.PDE.UniformlyEllipticOn.exists_lipschitzWith_eqOn`: near a compact subset of `Ω`, a
  locally Lipschitz uniformly elliptic field agrees with a Lipschitz uniformly elliptic field on
  the whole space.
* `TauCeti.PDE.UniformlyEllipticOn.exists_aestronglyMeasurable_eqOn`: a measurable field uniformly
  elliptic on `Ω`, extended by `λ I` off `Ω`, is measurable and uniformly elliptic on the whole
  space.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, §8.3
  (localization of the coefficients in the proof of Theorem 8.8).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff NNReal

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}

/-- **Blending a Lipschitz field with a constant one by a smooth cutoff is bounded and Lipschitz.**
If `x ↦ matrixBilinearForm (abar x)` is Lipschitz and `χ` is a `C¹` compactly supported weight with
values in `[0, 1]`, then the bilinear forms of `χ abar + (1 - χ) c` are Lipschitz and bounded, for
every constant matrix `c`. -/
private theorem exists_lipschitzWith_and_norm_le_matrixBilinearForm_smul_add_one_sub_smul
    {L : ℝ≥0} {abar : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hLbar : LipschitzWith L (fun x => matrixBilinearForm (abar x)))
    {χ : EuclideanSpace ℝ ι → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (c : Matrix ι ι ℝ) :
    ∃ (K' : ℝ≥0) (M : ℝ),
      LipschitzWith K' (fun x => matrixBilinearForm (χ x • abar x + (1 - χ x) • c)) ∧
        ∀ x, ‖matrixBilinearForm (χ x • abar x + (1 - χ x) • c)‖ ≤ M := by
  have hχ0 : ∀ x ∉ tsupport χ, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨C0, hC0⟩ : ∃ C0, matrixBilinearForm c = C0 := ⟨_, rfl⟩
  -- On the compact set `tsupport χ`, `F = B(ā) - C0` is Lipschitz and bounded.
  set F := fun x => matrixBilinearForm (abar x) + -C0
  have hF : LipschitzWith (_ + 0) F := hLbar.add (LipschitzWith.const (-C0))
  obtain ⟨B, hB⟩ := hχc.bddAbove_image (Continuous.norm
    (E := EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) hF.continuous).continuousOn
  have hFb : ∀ x ∈ tsupport χ, ‖F x‖ ≤ B.toNNReal := fun x hx =>
    (hB ⟨x, hx, rfl⟩).trans (Real.le_coe_toNNReal _)
  obtain ⟨Lχ, hLχ⟩ := hχ.lipschitzWith_of_hasCompactSupport hχc (by simp)
  have hχF := (holderWith_one.2 hLχ).smul_of_eq_zero (holderOnWith_one.2 hF.lipschitzOnWith)
    (Mc := 1) (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχI x).1, NNReal.coe_one]
      exact (hχI x).2) hFb hχ0
  -- The bilinear forms of `χ ā + (1 - χ) λ I` are `C0 + χ F`.
  have hBform : (fun x => matrixBilinearForm (χ x • abar x + (1 - χ x) • c)) =
      fun x => C0 + χ x • F x := by
    ext x η ξ
    simp only [F, ← hC0, matrixBilinearForm_add_apply, matrixBilinearForm_smul_apply, add_apply,
      FunLike.coe_smul, FunLike.coe_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  obtain ⟨K', hK'⟩ : ∃ K', LipschitzWith K' fun x =>
      matrixBilinearForm (χ x • abar x + (1 - χ x) • c) :=
    ⟨_, by rw [hBform]; exact (LipschitzWith.const C0).add (holderWith_one.1 hχF)⟩
  refine ⟨K', ‖C0‖ + B.toNNReal, hK', fun x => ?_⟩
  rw [show matrixBilinearForm (χ x • abar x + (1 - χ x) • c) = C0 + χ x • F x from
    congrFun hBform x]
  have hχFx : ‖χ x • F x‖ ≤ B.toNNReal := by
    refine (ContinuousLinearMap.opNorm_smul_le (χ x) (F x)).trans ?_
    by_cases hx : x ∈ tsupport χ
    · rw [Real.norm_eq_abs, abs_of_nonneg (hχI x).1]
      exact (mul_le_of_le_one_left (norm_nonneg (F x)) (hχI x).2).trans (hFb x hx)
    · rw [hχ0 x hx, norm_zero, zero_mul]
      exact NNReal.coe_nonneg _
  linarith [norm_add_le C0 (χ x • F x)]

/-- **Blending a uniformly elliptic field with `λ I` by a cutoff that is one near `C`.** Let `a`
be uniformly elliptic on `S` with constants `λ, Λ`, and let `T ∩ U ⊆ S`. If `χ` takes values in
`[0, 1]`, is supported in `U` and equals one near `C`, then `χ a + (1 - χ) λ I` is uniformly
elliptic on `T`, and `χ = 1` on an open `W` with `C ⊆ W ⊆ U`. -/
private theorem exists_uniformlyEllipticOn_smul_add_one_sub_smul [DecidableEq ι] {lam Lam : ℝ}
    {S T C : Set (EuclideanSpace ℝ ι)} {U : Opens (EuclideanSpace ℝ ι)}
    (ha : UniformlyEllipticOn S a lam Lam) (hTU : T ∩ U ⊆ S) {χ : EuclideanSpace ℝ ι → ℝ}
    (hχr : range χ ⊆ Icc 0 1) (hχ1 : C ⊆ interior (χ ⁻¹' {1})) (hχs : tsupport χ ⊆ U) :
    ∃ W : Opens (EuclideanSpace ℝ ι), C ⊆ W ∧ W ≤ U ∧
      UniformlyEllipticOn T (fun x => χ x • a x + (1 - χ x) • (lam • 1)) lam Lam ∧
        ∀ x ∈ W, χ x = 1 := by
  classical
  have hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x => hχr (mem_range_self x)
  have hχ0 : ∀ x ∉ tsupport χ, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  refine ⟨⟨interior (χ ⁻¹' {1}), isOpen_interior⟩, hχ1, fun x hx => ?_, ?_,
    fun x hx => interior_subset hx⟩
  · have hχx : χ x = 1 := interior_subset hx
    exact hχs (subset_tsupport _ (by simp [hχx]))
  · -- On `T`, the weight vanishes off `S`, since `T ∩ U ⊆ S` and `tsupport χ ⊆ U`.
    have hT := ha.smul_add_one_sub_smul
      (uniformlyEllipticOn_const_smul_one univ ha.pos le_rfl ha.le)
      (χ := fun x => if x ∈ T then χ x else 0)
      (fun x => by split_ifs <;> simp [hχI x])
      (fun x hx => by
        split_ifs with hxT
        · exact hχ0 x fun h => hx (hTU ⟨hxT, hχs h⟩)
        · rfl)
    refine (hT.mono_set (subset_univ T)).congr fun x hx => ?_
    simp only [hx, ite_true]

/-- **A uniformly elliptic field, Lipschitz up to part of the boundary, agrees near a compact set
with a Lipschitz field on the whole space.** Let `a` be uniformly elliptic on a set `S` with
constants `λ, Λ`, with `x ↦ a(x)` Lipschitz on `S` in the operator norm of its bilinear forms. Let
`U` be open, let `T` be a set with `T ∩ U ⊆ S`, and let `C ⊆ U` be compact. Then there is a bounded
field `a'` on the whole space, Lipschitz there and uniformly elliptic on `T` with the same
constants, that agrees with `a` on `S ∩ W` for an open `W` with `C ⊆ W ⊆ U`.

Here `C` need not lie in `S`: typically `S = Ω ∩ U` for a domain `Ω` and a half-space `T` with
`Ω ∩ U = T ∩ U`, and `C` meets the flat part of `∂Ω`. One may take
`a' = χ ā + (1 - χ) λ I`, where `ā` extends `a` from `S` entrywise by McShane's extension
(`LipschitzOnWith.extend_real`) and `χ` is a smooth cutoff equal to one near `C` and supported
in `U`. -/
theorem UniformlyEllipticOn.exists_lipschitzWith_eqOn_inter [DecidableEq ι] {lam Lam : ℝ}
    {K : ℝ≥0} {S T C : Set (EuclideanSpace ℝ ι)} {U : Opens (EuclideanSpace ℝ ι)}
    (ha : UniformlyEllipticOn S a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) S)
    (hTU : T ∩ U ⊆ S) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ, ∃ K' : ℝ≥0, ∃ M : ℝ,
      ∃ W : Opens (EuclideanSpace ℝ ι), C ⊆ W ∧ W ≤ U ∧ UniformlyEllipticOn T a' lam Lam ∧
        LipschitzWith K' (fun x => matrixBilinearForm (a' x)) ∧
          (∀ x, ‖matrixBilinearForm (a' x)‖ ≤ M) ∧ EqOn a' a (S ∩ W) := by
  classical
  obtain ⟨abar, _, habar, hLbar⟩ := exists_lipschitzWith_matrixBilinearForm_eqOn hK
  obtain ⟨χ, hχ, hχr, hχ1, hχc, hχs⟩ := hC.exists_contDiff_cutoff U.isOpen hCU
  obtain ⟨W, hCW, hWU, hT, hW1⟩ :=
    exists_uniformlyEllipticOn_smul_add_one_sub_smul (ha.congr habar) hTU hχr hχ1 hχs
  obtain ⟨K', M, hK', hM⟩ :=
    exists_lipschitzWith_and_norm_le_matrixBilinearForm_smul_add_one_sub_smul hLbar
    (hχ.of_le (by simp)) hχc (fun x => hχr (mem_range_self x)) (lam • 1)
  exact ⟨_, K', M, W, hCW, hWU, hT, hK', hM, fun x hx => by simp [hW1 x hx.2, habar hx.1]⟩

/-- **A locally Lipschitz uniformly elliptic field agrees near a compact set with a Lipschitz
uniformly elliptic field on the whole space.** Let `a` be uniformly elliptic on `Ω` with
constants `λ, Λ`, with `x ↦ a(x)` locally Lipschitz on `Ω` in the operator norm of its bilinear
forms, and let `S ⊆ Ω` be compact. Then there is a field `a'` on the whole space, uniformly
elliptic there with the same constants and Lipschitz, that agrees with `a` on an open `U` with
`S ⊆ U ⊆ Ω`.

One may take `a' = χ a + (1 - χ) λ I` for a smooth cutoff `χ` equal to one near `S` and supported
in `Ω`. This is the case `T = ℝⁿ` of
`TauCeti.PDE.UniformlyEllipticOn.exists_lipschitzWith_eqOn_inter`, applied on a compact
neighbourhood of `S` in `Ω`. -/
theorem UniformlyEllipticOn.exists_lipschitzWith_eqOn [DecidableEq ι] {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LocallyLipschitzOn (Omega : Set (EuclideanSpace ℝ ι))
      fun x => matrixBilinearForm (a x))
    {S : Set (EuclideanSpace ℝ ι)} (hS : IsCompact S)
    (hSΩ : S ⊆ (Omega : Set (EuclideanSpace ℝ ι))) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ, ∃ K' : ℝ≥0, ∃ U : Opens (EuclideanSpace ℝ ι),
      S ⊆ U ∧ U ≤ Omega ∧ UniformlyEllipticOn univ a' lam Lam ∧
        LipschitzWith K' (fun x => matrixBilinearForm (a' x)) ∧
          EqOn a' a (U : Set (EuclideanSpace ℝ ι)) := by
  -- On a compact neighbourhood `L ⊆ Ω` of `S`, the field is Lipschitz.
  obtain ⟨L, hL, hSL, hLΩ⟩ := exists_compact_between hS Omega.isOpen hSΩ
  obtain ⟨K0, hK0⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hL (hK.mono hLΩ)
  obtain ⟨a', K', -, W, hSW, hWL, ha', hK', -, haa'⟩ :=
    (ha.mono_set hLΩ).exists_lipschitzWith_eqOn_inter (T := univ)
      (U := ⟨interior L, isOpen_interior⟩) hK0 (fun x hx => interior_subset hx.2) hS hSL
  have hWL' : (W : Set (EuclideanSpace ℝ ι)) ⊆ L := fun x hx => interior_subset (hWL hx)
  exact ⟨a', K', W, hSW, fun x hx => hLΩ (hWL' hx), ha', hK',
    fun x hx => haa' ⟨hWL' hx, hx⟩⟩

/-- **Blending a `Cᵏ` field on `U` with a constant one by a cutoff supported in `U`.** If
`k ≠ 0`, the entries of `a` are of class `Cᵏ` on an open `U` and `χ` is smooth with compact support
in `U`, then `χ a + (1 - χ) c` has entries of class `Cᵏ` whose derivatives of every order at most
`k` are bounded, and its bilinear forms are bounded and Lipschitz, for every constant matrix `c`. -/
private theorem exists_lipschitzWith_contDiff_smul_add_one_sub_smul {k : ℕ} (hk : k ≠ 0)
    {U : Opens (EuclideanSpace ℝ ι)} (hsmooth : ∀ i j, ContDiffOn ℝ k (fun x => a x i j) U)
    {χ : EuclideanSpace ℝ ι → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ U) (c : Matrix ι ι ℝ) :
    ∃ K : ℝ≥0, ∃ M : ℝ, (∀ i j, ContDiff ℝ k fun x => (χ x • a x + (1 - χ x) • c) i j) ∧
      LipschitzWith K (fun x => matrixBilinearForm (χ x • a x + (1 - χ x) • c)) ∧
      (∀ i j, BddDerivOn ℝ k (fun x => (χ x • a x + (1 - χ x) • c) i j) univ) ∧
      ∀ x, ‖matrixBilinearForm (χ x • a x + (1 - χ x) • c)‖ ≤ M := by
  set a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun x => χ x • a x + (1 - χ x) • c
  -- Each entry of `a'` is a constant plus the compactly supported `Cᵏ` function `χ (aᵢⱼ - cᵢⱼ)`.
  set g : ι → ι → EuclideanSpace ℝ ι → ℝ := fun i j x => χ x • (a x i j - c i j)
  have hg : ∀ i j, ContDiff ℝ k (g i j) := fun i j =>
    ((hsmooth i j).sub contDiffOn_const).contDiff_smul_of_tsupport_subset U.isOpen
      (hχ.of_le (by exact_mod_cast le_top)).contDiffOn hχs
  have hgc : ∀ i j, HasCompactSupport (g i j) := fun i j => hχc.smul_right
  have ha'g : ∀ i j, (fun x => a' x i j) = fun x => g i j x + c i j := fun i j => by
    funext x
    simp only [a', g, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  -- Lipschitz bounds and bounds for the entries.
  choose L hL using fun i j =>
    (hg i j).lipschitzWith_of_hasCompactSupport (hgc i j) (by exact_mod_cast hk)
  choose B hB using fun i j => (hgc i j).exists_bound_of_continuous (hg i j).continuous
  have hLa : ∀ i j, LipschitzWith (L i j) fun x => a' x i j := fun i j => by
    rw [ha'g]
    simpa using (hL i j).add (LipschitzWith.const (c i j))
  refine ⟨∑ i, ∑ j, L i j, ∑ i, ∑ j, (B i j + |c i j|), fun i j => ?_,
    lipschitzOnWith_univ.1 (holderOnWith_one.1 (holderOnWith_matrixBilinearForm_of_forall
      fun i j => (holderWith_one.2 (hLa i j)).holderOnWith univ)), fun i j => ?_, fun x => ?_⟩
  · rw [ha'g]
    exact (hg i j).add contDiff_const
  · -- The derivatives of `g i j` are bounded, and the constant `c i j` only adds to the value.
    rw [ha'g]
    exact ((hgc i j).bddDerivOn (hg i j) univ).add_const _
  · refine (norm_matrixBilinearForm_le_sum_abs (a' x)).trans
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    rw [show a' x i j = g i j x + c i j from congrFun (ha'g i j) x]
    exact (abs_add_le _ _).trans (add_le_add_left (hB i j x) _)

/-- **A uniformly elliptic field of class `Cᵏ` near part of the boundary agrees near a compact set
with a `Cᵏ` field on the whole space.** Let `k ≠ 0`, and let `a` be uniformly elliptic on a
set `S` with constants `λ, Λ`, with entries of class `Cᵏ` on an open set `U`. Let `T` be a set with
`T ∩ U ⊆ S`, and let `C ⊆ U` be compact. Then there is a field `a'` on the whole space, uniformly
elliptic on `T` with the same constants, that agrees with `a` on an open `W` with `C ⊆ W ⊆ U`; its
entries are of class `Cᵏ` with derivatives of every order at most `k` bounded on the whole space,
and its bilinear forms are bounded and Lipschitz.

As in `TauCeti.PDE.UniformlyEllipticOn.exists_lipschitzWith_eqOn_inter`, `C` need not lie in `S`:
typically `S = Ω ∩ U` for a domain `Ω` and a half-space `T` with `Ω ∩ U = T ∩ U`. One may take
`a' = χ a + (1 - χ) λ I` for a smooth cutoff `χ` equal to one near `C` and supported in `U`; then
`a' - λ I` has compact support, which bounds its derivatives of order at most `k`. -/
theorem UniformlyEllipticOn.exists_contDiff_eqOn_inter [DecidableEq ι] {lam Lam : ℝ}
    {S T C : Set (EuclideanSpace ℝ ι)} {U : Opens (EuclideanSpace ℝ ι)}
    (ha : UniformlyEllipticOn S a lam Lam) {k : ℕ} (hk : k ≠ 0)
    (hsmooth : ∀ i j, ContDiffOn ℝ k (fun x => a x i j) U)
    (hTU : T ∩ U ⊆ S) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ, ∃ K : ℝ≥0, ∃ M : ℝ,
      ∃ W : Opens (EuclideanSpace ℝ ι), C ⊆ W ∧ W ≤ U ∧ UniformlyEllipticOn T a' lam Lam ∧
        (∀ i j, ContDiff ℝ k fun x => a' x i j) ∧
        LipschitzWith K (fun x => matrixBilinearForm (a' x)) ∧
        (∀ i j, BddDerivOn ℝ k (fun x => a' x i j) univ) ∧
        (∀ x, ‖matrixBilinearForm (a' x)‖ ≤ M) ∧ EqOn a' a (W : Set (EuclideanSpace ℝ ι)) := by
  classical
  obtain ⟨χ, hχ, hχr, hχ1, hχc, hχs⟩ := hC.exists_contDiff_cutoff U.isOpen hCU
  obtain ⟨W, hCW, hWU, hT, hW1⟩ :=
    exists_uniformlyEllipticOn_smul_add_one_sub_smul ha hTU hχr hχ1 hχs
  obtain ⟨K, M, hsm, hK, hbd, hM⟩ :=
    exists_lipschitzWith_contDiff_smul_add_one_sub_smul hk hsmooth hχ hχc hχs (lam • 1)
  exact ⟨_, K, M, W, hCW, hWU, hT, hsm, hK, hbd, hM, fun x hx => by
    simp only [hW1 x hx, one_smul, sub_self, zero_smul, add_zero]⟩

private theorem norm_iteratedFDeriv_cutoff_mul_le
    {U : Opens (EuclideanSpace ℝ ι)} {χ f : EuclideanSpace ℝ ι → ℝ} {k : ℕ} {N M : ℝ}
    (hN₀ : 0 ≤ N) (hM₀ : 0 ≤ M) (hχ : ContDiff ℝ k χ) (hχs : tsupport χ ⊆ U)
    (hf : ContDiffOn ℝ k f U)
    (hN : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ N)
    (hM : ∀ j ≤ k, ∀ x ∈ U, ‖iteratedFDeriv ℝ j f x‖ ≤ M) :
    ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (fun y => χ y * f y) x‖ ≤ (2 : ℝ) ^ j * N * M := by
  intro j hj x
  by_cases hx : x ∈ tsupport χ
  · have hxU := hχs hx
    have hprod := norm_iteratedFDerivWithin_mul_le hχ.contDiffOn hf U.isOpen.uniqueDiffOn hxU
      (n := j) (by exact_mod_cast hj)
    simp only [iteratedFDerivWithin_of_isOpen _ U.isOpen hxU] at hprod
    refine hprod.trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * N * M := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hN i hi' x) (by positivity))
          (hM (j - i) ((Nat.sub_le j i).trans hj) x hxU) (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have hchoose : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [hchoose]
  · have hcomp : ∀ᶠ y in nhds x, y ∉ tsupport χ :=
      (isClosed_tsupport χ).isOpen_compl.mem_nhds hx
    have hzero : (fun y => χ y * f y) =ᶠ[nhds x] fun _ => (0 : ℝ) :=
      hcomp.mono fun y hy => by
        change χ y * f y = 0
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    rw [(hzero.iteratedFDeriv ℝ j).eq_of_nhds]
    change ‖iteratedFDeriv ℝ j (0 : EuclideanSpace ℝ ι → ℝ) x‖ ≤ _
    simpa only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero] using
      (show 0 ≤ (2 : ℝ) ^ j * N * M by positivity)

private theorem contDiff_and_norm_iteratedFDeriv_blend_entry_le
    {U : Opens (EuclideanSpace ℝ ι)} {χ f : EuclideanSpace ℝ ι → ℝ} {k : ℕ} {N M B c : ℝ}
    (hN₀ : 0 ≤ N) (hM₀ : 0 ≤ M) (hB₀ : 0 ≤ B) (hc : ‖c‖ ≤ B)
    (hχ : ContDiff ℝ k χ) (hχs : tsupport χ ⊆ U) (hf : ContDiffOn ℝ k f U)
    (hN : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ N)
    (hM : ∀ j ≤ k, ∀ x ∈ U, ‖iteratedFDeriv ℝ j f x‖ ≤ M) :
    ContDiff ℝ k (fun x => χ x * (f x - c) + c) ∧
      ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (fun y => χ y * (f y - c) + c) x‖ ≤
        (2 : ℝ) ^ k * N * (M + B) + B := by
  let g := fun x => χ x * (f x - c)
  have hf' : ContDiffOn ℝ k (fun x => f x - c) U := hf.sub contDiffOn_const
  have hg : ContDiff ℝ k g := by
    simpa only [g, smul_eq_mul] using
      hf'.contDiff_smul_of_tsupport_subset U.isOpen hχ.contDiffOn hχs
  have hM' : ∀ j ≤ k, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ j (fun y => f y - c) x‖ ≤ M + B := by
    intro j hj x hx
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (norm_sub_le _ _).trans (add_le_add
        (by simpa only [norm_iteratedFDeriv_zero] using hM 0 (Nat.zero_le k) x hx) hc)
    | succ j =>
      rw [show (fun y => f y - c) = (fun y => f y + -c) from funext fun y => sub_eq_add_neg _ _,
        iteratedFDeriv_succ_add_const]
      exact (hM (j + 1) hj x hx).trans (le_add_of_nonneg_right hB₀)
  have hg₁ j hj x := norm_iteratedFDeriv_cutoff_mul_le hN₀ (add_nonneg hM₀ hB₀)
    hχ hχs hf' hN hM' j hj x
  refine ⟨hg.add contDiff_const, ?_⟩
  intro j hj x
  have hgle : ‖iteratedFDeriv ℝ j g x‖ ≤ (2 : ℝ) ^ k * N * (M + B) :=
    (hg₁ j hj x).trans (by gcongr; norm_num)
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero] at hgle ⊢
    exact (norm_add_le _ _).trans (add_le_add hgle hc)
  | succ j =>
    change ‖iteratedFDeriv ℝ (j + 1) (fun y => g y + c) x‖ ≤ _
    rw [iteratedFDeriv_succ_add_const]
    exact hgle.trans (le_add_of_nonneg_right hB₀)

/-- A single smooth cutoff extends a family of uniformly elliptic ambient `Cᵏ` fields near a
compact patch. For fields elliptic on `T ∩ U`, with a common entrywise derivative bound through
order `k` on the open set `U`, the blended fields are elliptic on `T` with the same constants.
Their global derivative and bilinear operator-norm bounds are uniform over the family. At positive
orders the same bounds give a common global Lipschitz constant. The extension is `λ I` off the
cutoff support, and agrees with the original field near the compact patch. -/
theorem exists_contDiff_cutoff_uniformlyEllipticOn_with_derivative_bounds [DecidableEq ι]
    {lam Lam M : ℝ} (hlam : 0 < lam) (hM₀ : 0 ≤ M)
    {U : Opens (EuclideanSpace ℝ ι)} {C T : Set (EuclideanSpace ℝ ι)} (k : ℕ)
    (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ (χ : EuclideanSpace ℝ ι → ℝ) (B : ℝ), ContDiff ℝ ∞ χ ∧ 0 ≤ B ∧
      range χ ⊆ Icc 0 1 ∧ C ⊆ interior (χ ⁻¹' {1}) ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}, UniformlyEllipticOn (T ∩ U) a lam Lam →
        (∀ i j, ContDiffOn ℝ k (fun x => a x i j) U) →
        (∀ i j l, l ≤ k → ∀ x ∈ U, ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ M) →
        let a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ :=
          fun x => χ x • a x + (1 - χ x) • (lam • 1)
        UniformlyEllipticOn T a' lam Lam ∧
          EqOn a' a (interior (χ ⁻¹' {1})) ∧ EqOn a' (fun _ => lam • 1) (tsupport χ)ᶜ ∧
          (∀ i j, ContDiff ℝ k (fun x => a' x i j)) ∧
          (∀ i j l, l ≤ k → ∀ x, ‖iteratedFDeriv ℝ l (fun y => a' y i j) x‖ ≤ B) ∧
          (∀ x, ‖matrixBilinearForm (a' x)‖ ≤ ∑ _i : ι, ∑ _j : ι, B) ∧
          (k ≠ 0 → LipschitzWith (∑ _i : ι, ∑ _j : ι, B.toNNReal)
            (fun x => matrixBilinearForm (a' x))) := by
  obtain ⟨χ, hχ, hχr, hχ1, hχc, hχs⟩ := hC.exists_contDiff_cutoff U.isOpen hCU
  have hχk : ContDiff ℝ k χ := hχ.of_le (by simp)
  obtain ⟨N, hN⟩ := (hχc.bddDerivOn hχk univ).exists_bound
  let B : ℝ := (2 : ℝ) ^ k * (max N 0) * (M + lam) + lam
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨χ, B, hχ, hB₀, hχr, hχ1, hχc, hχs, ?_⟩
  intro a ha has hM
  dsimp only
  obtain ⟨_, _, _, hT, _⟩ := exists_uniformlyEllipticOn_smul_add_one_sub_smul
    ha (T := T) (U := U) subset_rfl hχr hχ1 hχs
  have hentry (i j : ι) :
      (fun x => (χ x • a x + (1 - χ x) • (lam • (1 : Matrix ι ι ℝ))) i j) =
      fun x => χ x * (a x i j - (lam • (1 : Matrix ι ι ℝ)) i j) +
        (lam • (1 : Matrix ι ι ℝ)) i j := by
    funext x
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hjet (i j : ι) := contDiff_and_norm_iteratedFDeriv_blend_entry_le
    (N := max N 0) (M := M) (B := lam) (c := (lam • (1 : Matrix ι ι ℝ)) i j)
    (le_max_right _ _) hM₀ hlam.le (by
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg hlam.le]
      exact mul_le_of_le_one_right hlam.le (by by_cases h : i = j <;> simp [Matrix.one_apply, h]))
    hχk hχs (has i j) (fun l hl x => (hN l hl x (mem_univ x)).trans (le_max_left _ _)) (hM i j)
  have hs (i j : ι) := hentry i j ▸ (hjet i j).1
  have hder (i j : ι) := hentry i j ▸ (hjet i j).2
  refine ⟨hT, ?_, ?_, hs, hder, ?_, ?_⟩
  · intro x hx
    have h : χ x = 1 := interior_subset hx
    simp [h]
  · intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  · intro x
    refine (norm_matrixBilinearForm_le_sum_abs _).trans (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => ?_)
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hder i j 0 (Nat.zero_le _) x
  · intro hk
    refine lipschitzWith_matrixBilinearForm_of_forall (L := fun _ _ => B.toNNReal) fun i j => ?_
    refine lipschitzWith_of_nnNorm_fderiv_le ((hs i j).differentiable (by exact_mod_cast hk)) ?_
    intro x
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hB₀, ← norm_iteratedFDeriv_one]
    exact hder i j 1 (Nat.one_le_iff_ne_zero.mpr hk) x

/-- **Extending a measurable uniformly elliptic field by `λ I`.** A field `a`, measurable and
uniformly elliptic on `Ω` with constants `λ, Λ`, agrees on `Ω` with a field that is measurable and
uniformly elliptic with the same constants on the whole space, namely `a` extended by `λ I` off
`Ω`. -/
theorem UniformlyEllipticOn.exists_aestronglyMeasurable_eqOn [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      UniformlyEllipticOn (univ : Set (EuclideanSpace ℝ ι)) a' lam Lam ∧
        AEStronglyMeasurable a' mu ∧ EqOn a' a (Omega : Set (EuclideanSpace ℝ ι)) := by
  classical
  have hI := uniformlyEllipticOn_const_smul_one (n := ι) (univ : Set (EuclideanSpace ℝ ι))
    h.pos le_rfl h.le
  refine ⟨(Omega : Set (EuclideanSpace ℝ ι)).piecewise a fun _ => lam • (1 : Matrix ι ι ℝ),
    UniformlyEllipticOn.of_bounds h.pos h.le (fun x _ ξ => ?_) (fun x _ η ξ => ?_),
    ha.piecewise Omega.isOpen.measurableSet.nullMeasurableSet aestronglyMeasurable_const,
    piecewise_eqOn _ _ _⟩
  · by_cases hx : x ∈ (Omega : Set (EuclideanSpace ℝ ι))
    · rw [piecewise_eq_of_mem _ _ _ hx]
      exact h.lower_bound hx ξ
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      exact hI.lower_bound (mem_univ x) ξ
  · by_cases hx : x ∈ (Omega : Set (EuclideanSpace ℝ ι))
    · rw [piecewise_eq_of_mem _ _ _ hx]
      exact h.upper_bound hx η ξ
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      exact hI.upper_bound (mem_univ x) η ξ

end PDE

end TauCeti
