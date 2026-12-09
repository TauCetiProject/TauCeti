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
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Topology.Algebra.Support

/-!
# Extending a uniformly elliptic field to the whole space

Results about a divergence-form operator on the whole space or on a half-space, such as global
`H²` regularity, ask for a coefficient field that is uniformly elliptic and Lipschitz there. A field
`a` that is uniformly elliptic and Lipschitz only on a set `S`, possibly up to part of its
boundary, can be brought into that form near a compact set `C` without changing it on `S` near
`C`. Extend `a` from `S` entrywise by McShane's extension, and clamp each extended entry to
`[-Λ, Λ]`, the entrywise bound of a field uniformly elliptic with constants `λ, Λ`. This gives a
field `ā` on the whole space that agrees with `a` on `S`, has Lipschitz bilinear forms, and is
bounded. Take a smooth cutoff `χ` equal to one near `C` and supported in an open `U ⊇ C`. The
field `χ ā + (1 - χ) λ I` is bounded and Lipschitz on the whole space, it agrees with `a` on
`S ∩ W` for an open `W` with `C ⊆ W ⊆ U`, and it is uniformly elliptic with the same constants
`λ, Λ` on any prescribed set `T` with `T ∩ U ⊆ S`, such as a half-space that coincides with `S`
near `C`. For a fixed cutoff, its Lipschitz constant `K'` and norm bound `M` depend only on the
Lipschitz bound `K` of `a`, on `λ, Λ` and on the cutoff, not on the field itself.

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

* `TauCeti.PDE.exists_lipschitzWith_matrixBilinearForm_eqOn`: a coefficient field with
  `K`-Lipschitz bilinear forms on a set agrees there with one whose bilinear forms are
  `∑ i, ∑ j, K`-Lipschitz on the whole space.
* `TauCeti.PDE.exists_bounded_lipschitzWith_matrixBilinearForm_eqOn`: the same extension,
  clamped at an entrywise bound `Λ`, has bilinear-form norm at most `(card ι)² Λ`.
* `TauCeti.PDE.lipschitzWith_and_norm_le_matrixBilinearForm_smul_add_one_sub_smul`: explicit
  Lipschitz and norm bounds for `χ ā + (1 - χ) c`.
* `TauCeti.PDE.UniformlyEllipticOn.smul_add_one_sub_smul_smul_one`: `χ a + (1 - χ) λ I` keeps the
  ellipticity constants `λ, Λ` on `T` when `tsupport χ ∩ T` lies in the domain of `a`.
* `TauCeti.PDE.exists_bounded_lipschitzWith_extension_of_cutoff`: for a fixed cutoff, constants
  `K'` and `M` such that every uniformly elliptic `K`-Lipschitz field on `S` has a bounded
  `K'`-Lipschitz extension, uniformly elliptic on `T`, that agrees with it on the part of `S`
  where the cutoff is one.
* `TauCeti.PDE.UniformlyEllipticOn.exists_lipschitzWith_eqOn_inter`: a field uniformly elliptic
  and Lipschitz on a set `S` agrees, near a compact set `C` that may meet the boundary of `S`,
  with a bounded Lipschitz field on the whole space that is uniformly elliptic on a prescribed
  set `T`, such as a half-space that coincides with `S` near `C`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_contDiff_eqOn_inter`: the same for a field with entries
  of class `Cᵏ` near `C`, giving a field with entries of class `Cᵏ` whose derivatives of every
  order at most `k` are bounded.
* `TauCeti.PDE.exists_lipschitzWith_contDiff_smul_add_one_sub_smul`: blending a field with entries
  of class `Cᵏ` on `U` with a constant matrix by a cutoff supported in `U` gives entries of class
  `Cᵏ` on the whole space with bounded derivatives and bounded Lipschitz bilinear forms.
* `TauCeti.PDE.norm_iteratedFDeriv_smul_add_one_sub_smul_le`: if the field is uniformly elliptic
  with Lipschitz bilinear forms and entries of class `C^{m+1}` whose derivatives are bounded by
  multiples of `λ`, then so are those of `χ a + (1 - χ) λ I`, with a factor depending only on `m`,
  the cutoff and the bounds, not on the field.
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

open MeasureTheory Set TopologicalSpace
open scoped ContDiff NNReal

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}

/-- Extend each matrix entry with the same Lipschitz bound as the original bilinear forms. -/
theorem exists_lipschitzWith_entries_eqOn {X : Type*} [PseudoMetricSpace X]
    {a : X → Matrix ι ι ℝ} {K : ℝ≥0} {S : Set X}
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) S) :
    ∃ g : ι → ι → X → ℝ, (∀ i j, LipschitzWith K (g i j)) ∧
      ∀ i j, EqOn (g i j) (fun x => a x i j) S := by
  choose g hgL hgS using fun i j =>
    (lipschitzOnWith_apply_apply_of_matrixBilinearForm hK i j).extend_real
  exact ⟨g, hgL, fun i j x hx => (hgS i j hx).symm⟩

/-- **A field that is Lipschitz on a set extends to a Lipschitz field on the whole space.** If
`x ↦ a x` is `K`-Lipschitz on `S` in the operator norm of its bilinear forms, then `a` agrees on
`S` with a field `abar` on the whole space whose bilinear forms are Lipschitz with constant
`∑ i, ∑ j, K`, obtained by extending each entry by McShane's extension. -/
theorem exists_lipschitzWith_matrixBilinearForm_eqOn {X : Type*} [PseudoMetricSpace X]
    {a : X → Matrix ι ι ℝ} {K : ℝ≥0} {S : Set X}
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) S) :
    ∃ abar : X → Matrix ι ι ℝ, EqOn abar a S ∧
      LipschitzWith (∑ _i : ι, ∑ _j : ι, K) (fun x => matrixBilinearForm (abar x)) := by
  obtain ⟨g, hgL, hgS⟩ := exists_lipschitzWith_entries_eqOn hK
  refine ⟨fun x => Matrix.of fun i j => g i j x, ?_, ?_⟩
  · exact fun x hx => Matrix.ext fun i j => hgS i j hx
  · exact lipschitzWith_matrixBilinearForm_of_forall (a := fun x => Matrix.of
      fun i j => g i j x) hgL

/-- Entrywise Lipschitz extension and clamping give a global bound on the bilinear-form norm.
The Lipschitz bound is the sum of the entrywise constants. -/
theorem exists_bounded_lipschitzWith_matrixBilinearForm_eqOn {X : Type*} [PseudoMetricSpace X]
    {a : X → Matrix ι ι ℝ} {S : Set X} {K : ℝ≥0} {Lam : ℝ} (hM₀ : 0 ≤ Lam)
    (hM : ∀ x ∈ S, ∀ i j, |a x i j| ≤ Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) S) :
    ∃ abar : X → Matrix ι ι ℝ, EqOn abar a S ∧
      (∀ x, ‖matrixBilinearForm (abar x)‖ ≤ (Fintype.card ι : ℝ) ^ 2 * Lam) ∧
      LipschitzWith (∑ _i : ι, ∑ _j : ι, K) (fun x => matrixBilinearForm (abar x)) := by
  classical
  obtain ⟨g, hgL, hgS⟩ := exists_lipschitzWith_entries_eqOn hK
  let g' (i j : ι) (x : X) := min (max (g i j x) (-Lam)) Lam
  refine ⟨fun x => Matrix.of fun i j => g' i j x, ?_, ?_, ?_⟩
  · intro x hx
    ext i j
    obtain ⟨hl, hu⟩ := abs_le.mp (hM x hx i j)
    simp only [Matrix.of_apply, g']
    rw [hgS i j hx, max_eq_left hl, min_eq_left hu]
  · intro x
    refine (norm_matrixBilinearForm_le_sum_abs _).trans ?_
    calc
      _ ≤ ∑ _i : ι, ∑ _j : ι, Lam := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ =>
          abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  · exact lipschitzWith_matrixBilinearForm_of_forall
      (a := fun x => Matrix.of fun i j => g' i j x)
      fun i j => ((hgL i j).max_const (-Lam)).min_const Lam

private theorem matrixBilinearForm_smul_add_one_sub_smul
    (a c : Matrix ι ι ℝ) (t : ℝ) :
    matrixBilinearForm (t • a + (1 - t) • c) =
      matrixBilinearForm c + t • (matrixBilinearForm a + -matrixBilinearForm c) := by
  ext η ξ
  simp only [matrixBilinearForm_add_apply, matrixBilinearForm_smul_apply, add_apply,
    FunLike.coe_smul, FunLike.coe_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- Blending a Lipschitz field with a constant matrix by a Lipschitz cutoff has explicit bounds in
the bilinear-form norm, in terms of the Lipschitz constants and a bound on the difference on the
cutoff support. -/
theorem lipschitzWith_and_norm_le_matrixBilinearForm_smul_add_one_sub_smul
    {X : Type*} [PseudoMetricSpace X] {K L B : ℝ≥0} {abar : X → Matrix ι ι ℝ}
    (hK : LipschitzWith K (fun x => matrixBilinearForm (abar x)))
    {χ : X → ℝ} (hL : LipschitzWith L χ)
    (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (c : Matrix ι ι ℝ)
    (hB : ∀ x ∈ tsupport χ, ‖matrixBilinearForm (abar x) + -matrixBilinearForm c‖ ≤ B) :
    LipschitzWith (K + B * L)
        (fun x => matrixBilinearForm (χ x • abar x + (1 - χ x) • c)) ∧
      ∀ x, ‖matrixBilinearForm (χ x • abar x + (1 - χ x) • c)‖ ≤ ‖matrixBilinearForm c‖ + B := by
  let C := matrixBilinearForm c
  let F := fun x => matrixBilinearForm (abar x) + -C
  have hF := hK.add (LipschitzWith.const (-C))
  have hχ0 : ∀ x ∉ tsupport χ, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hχabs (x) : ‖χ x‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hχI x).1] using (hχI x).2
  have hχF := (holderWith_one.2 hL).smul_of_eq_zero (holderOnWith_one.2 hF.lipschitzOnWith)
    (Mc := 1) (by simpa only [NNReal.coe_one] using hχabs) hB hχ0
  have hform : (fun x => matrixBilinearForm (χ x • abar x + (1 - χ x) • c)) =
      fun x => C + χ x • F x :=
    funext fun x => matrixBilinearForm_smul_add_one_sub_smul (abar x) c (χ x)
  rw [hform]
  refine ⟨?_, fun x => ?_⟩
  · simpa only [zero_add, add_zero, one_mul] using
      (LipschitzWith.const C).add (holderWith_one.1 hχF)
  · rw [congrFun hform x]
    have hscaled : ‖χ x • F x‖ ≤ (B : ℝ) := by
      refine (ContinuousLinearMap.opNorm_smul_le (χ x) (F x)).trans ?_
      by_cases hx : x ∈ tsupport χ
      · exact (mul_le_of_le_one_left (norm_nonneg (F x)) (hχabs x)).trans (hB x hx)
      · rw [hχ0 x hx, norm_zero, zero_mul]
        exact B.coe_nonneg
    exact (norm_add_le C (χ x • F x)).trans (add_le_add le_rfl hscaled)

/-- Blending with the constant elliptic matrix preserves the original ellipticity constants
where the support of the cutoff lies in the original coefficient domain. -/
theorem UniformlyEllipticOn.smul_add_one_sub_smul_smul_one [DecidableEq ι] {X : Type*}
    [TopologicalSpace X] {a : X → Matrix ι ι ℝ} {lam Lam : ℝ} {S T : Set X}
    (ha : UniformlyEllipticOn S a lam Lam)
    {χ : X → ℝ} (hχI : ∀ x, χ x ∈ Icc 0 1) (hχs : tsupport χ ∩ T ⊆ S) :
    UniformlyEllipticOn T (fun x => χ x • a x + (1 - χ x) • (lam • 1)) lam Lam := by
  classical
  have hT := ha.smul_add_one_sub_smul
    (uniformlyEllipticOn_const_smul_one univ ha.pos le_rfl ha.le)
    (χ := fun x => if x ∈ T then χ x else 0)
    (fun x => by split_ifs <;> simp [hχI x])
    (fun x hx => by
      split_ifs with hxT
      · exact image_eq_zero_of_notMem_tsupport fun h => hx (hχs ⟨h, hxT⟩)
      · rfl)
  refine (hT.mono_set (subset_univ T)).congr fun x hx => ?_
  simp only [hx, ite_true]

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
  exact ⟨⟨interior (χ ⁻¹' {1}), isOpen_interior⟩, hχ1,
    (interior_subset.trans (preimage_one_subset_tsupport χ)).trans hχs,
    ha.smul_add_one_sub_smul_smul_one hχI fun _ hx => hTU ⟨hx.2, hχs hx.1⟩,
    fun x hx => interior_subset hx⟩

/-- A uniformly elliptic Lipschitz matrix field extends across a cutoff, with uniform global
norm and Lipschitz bounds fixed before the coefficient field is chosen. The extension has the
same ellipticity constants on the prescribed target set and agrees with the field on the part of
`S` where the cutoff equals one. -/
theorem exists_bounded_lipschitzWith_extension_of_cutoff [DecidableEq ι] {X : Type*}
    [PseudoMetricSpace X] {lam Lam : ℝ} {K : ℝ≥0} {T S : Set X} {χ : X → ℝ} {L : ℝ≥0}
    (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hL : LipschitzWith L χ)
    (hχs : tsupport χ ∩ T ⊆ S) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ K' : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧
      ∀ {a : X → Matrix ι ι ℝ},
        UniformlyEllipticOn S a lam Lam →
        LipschitzOnWith K (fun x => matrixBilinearForm (a x)) S →
        ∃ a' : X → Matrix ι ι ℝ, UniformlyEllipticOn T a' lam Lam ∧
          (∀ x, ‖matrixBilinearForm (a' x)‖ ≤ M) ∧
          LipschitzWith K' (fun x => matrixBilinearForm (a' x)) ∧
          EqOn a' a (S ∩ χ ⁻¹' {1}) := by
  classical
  let B : ℝ := (Fintype.card ι : ℝ) ^ 2 * Lam + lam
  have hLam₀ : 0 ≤ Lam := hlam.le.trans hLam
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨(∑ _i : ι, ∑ _j : ι, K) + B.toNNReal * L, lam + B, add_nonneg hlam.le hB, ?_⟩
  intro a ha hK
  obtain ⟨abar, hab, hMbar, hKbar⟩ := exists_bounded_lipschitzWith_matrixBilinearForm_eqOn
    hLam₀ (fun x hx i j => ha.abs_apply_le hx i j) hK
  let C := matrixBilinearForm (lam • (1 : Matrix ι ι ℝ))
  let a' := fun x => χ x • abar x + (1 - χ x) • (lam • 1)
  have hC : ‖C‖ ≤ lam := opNorm_matrixBilinearForm_smul_one_le (abs_of_pos hlam).le
  have hCneg : ‖-C‖ ≤ lam := (ContinuousLinearMap.opNorm_neg C).trans_le hC
  have hF (x) (_ : x ∈ tsupport χ) : ‖matrixBilinearForm (abar x) + -C‖ ≤ B.toNNReal := by
    calc
      ‖matrixBilinearForm (abar x) + -C‖ ≤ ‖matrixBilinearForm (abar x)‖ + ‖-C‖ :=
        norm_add_le (matrixBilinearForm (abar x)) (-C)
      _ ≤ B := add_le_add (hMbar x) hCneg
      _ ≤ B.toNNReal := Real.le_coe_toNNReal B
  obtain ⟨hLip, hnorm⟩ := lipschitzWith_and_norm_le_matrixBilinearForm_smul_add_one_sub_smul
    hKbar hL hχI (lam • 1) hF
  refine ⟨a', (ha.congr hab).smul_add_one_sub_smul_smul_one hχI hχs, ?_, hLip, ?_⟩
  · intro x
    rw [Real.coe_toNNReal B hB] at hnorm
    exact (hnorm x).trans (add_le_add hC le_rfl)
  · intro x hx
    have hχ1 : χ x = 1 := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx.2)
    simp [a', hχ1, hab hx.1]

/-- **A uniformly elliptic field, Lipschitz up to part of the boundary, agrees near a compact set
with a Lipschitz field on the whole space.** Let `a` be uniformly elliptic on a set `S` with
constants `λ, Λ`, with `x ↦ a(x)` Lipschitz on `S` in the operator norm of its bilinear forms. Let
`U` be open, let `T` be a set with `T ∩ U ⊆ S`, and let `C ⊆ U` be compact. Then there is a bounded
field `a'` on the whole space, Lipschitz there and uniformly elliptic on `T` with the same
constants, that agrees with `a` on `S ∩ W` for an open `W` with `C ⊆ W ⊆ U`.

Here `C` need not lie in `S`: typically `S = Ω ∩ U` for a domain `Ω` and a half-space `T` with
`Ω ∩ U = T ∩ U`, and `C` meets the flat part of `∂Ω`. One may take
`a' = χ ā + (1 - χ) λ I`, where `ā` extends `a` from `S` entrywise by McShane's extension
(`LipschitzOnWith.extend_real`) followed by clamping at the original coefficient bound.
The smooth cutoff `χ` equals one near `C` and is supported in `U`. -/
theorem UniformlyEllipticOn.exists_lipschitzWith_eqOn_inter [DecidableEq ι] {lam Lam : ℝ}
    {K : ℝ≥0} {S T C : Set (EuclideanSpace ℝ ι)} {U : Opens (EuclideanSpace ℝ ι)}
    (ha : UniformlyEllipticOn S a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) S)
    (hTU : T ∩ U ⊆ S) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ, ∃ K' : ℝ≥0, ∃ M : ℝ,
      ∃ W : Opens (EuclideanSpace ℝ ι), C ⊆ W ∧ W ≤ U ∧ UniformlyEllipticOn T a' lam Lam ∧
        LipschitzWith K' (fun x => matrixBilinearForm (a' x)) ∧
          (∀ x, ‖matrixBilinearForm (a' x)‖ ≤ M) ∧ EqOn a' a (S ∩ W) := by
  obtain ⟨χ, hχ, hχr, hχ1, hχc, hχs⟩ := hC.exists_contDiff_cutoff U.isOpen hCU
  obtain ⟨L, hL⟩ := (hχ.of_le (m := 1) (by simp)).lipschitzWith_of_hasCompactSupport hχc (by simp)
  obtain ⟨K', M, -, hext⟩ := exists_bounded_lipschitzWith_extension_of_cutoff (ι := ι)
    (K := K) (T := T) (S := S) (fun x => hχr (mem_range_self x)) hL
    (fun _ hx => hTU ⟨hx.2, hχs hx.1⟩) ha.pos ha.le
  obtain ⟨a', hT, hM, hK', heq⟩ := hext ha hK
  let W : Opens (EuclideanSpace ℝ ι) := ⟨interior (χ ⁻¹' {1}), isOpen_interior⟩
  exact ⟨a', K', M, W, hχ1, (interior_subset.trans (preimage_one_subset_tsupport χ)).trans hχs,
    hT, hK', hM, fun x hx => heq ⟨hx.1, interior_subset hx.2⟩⟩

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
theorem exists_lipschitzWith_contDiff_smul_add_one_sub_smul {k : ℕ} (hk : k ≠ 0)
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

/-- **The Leibniz bound for a cutoff.** Let `s` be open, let `χ` be smooth with derivatives of
order at most `m + 1` bounded by `N`, let `g` be of class `C^{m+1}` on `s` with derivatives of order
at most `m + 1` bounded by `B ≥ 0` there, and let `tsupport χ ∩ T ⊆ s`. At every point of `T` the
product `χ g` is of class `Cˡ` for `l ≤ m + 1`, with `‖Dˡ(χ g)‖ ≤ 2 ^ l N B`. -/
private theorem contDiffAt_and_norm_iteratedFDeriv_mul_le_of_tsupport {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s T : Set X} (hs : IsOpen s) {χ g : X → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ∩ T ⊆ s) {m : ℕ} {N B : ℝ}
    (hN : ∀ l ≤ m + 1, ∀ x, ‖iteratedFDeriv ℝ l χ x‖ ≤ N) (hg : ContDiffOn ℝ (m + 1) g s)
    (hgB : ∀ r ≤ m + 1, ∀ y ∈ s, ‖iteratedFDeriv ℝ r g y‖ ≤ B) (hB : 0 ≤ B) {l : ℕ}
    (hl : l ≤ m + 1) {x : X} (hx : x ∈ T) :
    ContDiffAt ℝ l (fun y => χ y * g y) x ∧
      ‖iteratedFDeriv ℝ l (fun y => χ y * g y) x‖ ≤ 2 ^ l * N * B := by
  have hN₀ : 0 ≤ N := (norm_nonneg _).trans (hN 0 (Nat.zero_le _) x)
  by_cases hxs : x ∈ tsupport χ
  · have hxs' : x ∈ s := hχs ⟨hxs, hx⟩
    have hχs' : ContDiffOn ℝ (m + 1) χ s := (hχ.of_le (by exact_mod_cast le_top)).contDiffOn
    refine ⟨(hχs'.mul hg).contDiffAt (hs.mem_nhds hxs') |>.of_le (by exact_mod_cast hl), ?_⟩
    rw [← iteratedFDerivWithin_of_isOpen l hs hxs']
    refine (norm_iteratedFDerivWithin_mul_le hχs' hg hs.uniqueDiffOn hxs'
      (by exact_mod_cast hl)).trans ?_
    calc ∑ r ∈ Finset.range (l + 1), (l.choose r : ℝ) * ‖iteratedFDerivWithin ℝ r χ s x‖ *
          ‖iteratedFDerivWithin ℝ (l - r) g s x‖
        ≤ ∑ r ∈ Finset.range (l + 1), (l.choose r : ℝ) * N * B := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrl : r ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
          rw [iteratedFDerivWithin_of_isOpen r hs hxs',
            iteratedFDerivWithin_of_isOpen (l - r) hs hxs']
          gcongr
          · exact hN r (hrl.trans hl) x
          · exact hgB (l - r) ((Nat.sub_le l r).trans hl) x hxs'
      _ = 2 ^ l * N * B := by
          have h2 := congrArg (Nat.cast (R := ℝ)) (Nat.sum_range_choose l)
          push_cast at h2
          rw [← Finset.sum_mul, ← Finset.sum_mul, h2]
  · -- Off the support of `χ`, the product vanishes near `x`.
    have h0 : (fun y => χ y * g y) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxs] with y hy
      simp [hy]
    refine ⟨(contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0, ?_⟩
    rw [(h0.iteratedFDeriv ℝ l).eq_of_nhds]
    rcases l with _ | l
    · simp only [norm_iteratedFDeriv_zero, norm_zero]
      positivity
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l), Pi.zero_apply, norm_zero]
      positivity

/-- The entries of a uniformly elliptic field shifted by a constant `c` with `|c| ≤ λ`: if
`Λ ≤ M λ`, the field is `K`-Lipschitz with `K ≤ M λ` and its derivatives of orders `2` to
`m + 1` are bounded by `M λ` on the open set `s`, then the derivatives of `aᵢⱼ - c` of every order
`r ≤ m + 1` are bounded by `(M + 1) λ` there. -/
private theorem norm_iteratedFDeriv_apply_apply_sub_le [DecidableEq ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X} (hs : IsOpen s) {a : X → Matrix ι ι ℝ}
    {lam Lam M c : ℝ} {K : ℝ≥0} {m : ℕ} (ha : UniformlyEllipticOn s a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) s)
    (hsmooth : ∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) s) (hΛ : Lam ≤ M * lam)
    (hKM : (K : ℝ) ≤ M * lam)
    (hbd : ∀ i j l, 2 ≤ l → l ≤ m + 1 → ∀ x ∈ s,
      ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ M * lam)
    (hc : |c| ≤ lam) (i j : ι) {r : ℕ} (hr : r ≤ m + 1) {y : X} (hy : y ∈ s) :
    ‖iteratedFDeriv ℝ r (fun y => a y i j - c) y‖ ≤ (M + 1) * lam := by
  have hlam := ha.pos
  rcases r with _ | r
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    calc |a y i j - c| ≤ |a y i j| + |c| := abs_sub _ _
      _ ≤ Lam + lam := add_le_add (ha.abs_apply_le hy i j) hc
      _ = Lam + 1 * lam := by ring
      _ ≤ (M + 1) * lam := by rw [add_mul]; exact add_le_add hΛ le_rfl
  · -- A constant shift does not change the derivatives of positive order.
    have h := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := r + 1) (x := y)
      (f := fun y => a y i j) (g := fun _ => -c)
      ((hsmooth i j).contDiffAt (hs.mem_nhds hy) |>.of_le (by exact_mod_cast hr))
      contDiffAt_const
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r), Pi.zero_apply, add_zero] at h
    rw [show (fun y => a y i j - c) = (fun y => a y i j) + fun _ => -c from
      funext fun y => sub_eq_add_neg _ _, h]
    exact (ha.norm_iteratedFDeriv_apply_apply_le_max hs hK hbd i j hr hy).trans
      (max_le (max_le (by linarith) (by linarith)) (by linarith))

/-- **Derivative bounds for a field blended with `λ I` by a cutoff.** Let `s` be open, let `a`
be uniformly elliptic on `s` with constants `λ ≤ Λ`, with `x ↦ a(x)` `K`-Lipschitz on `s` as a
bilinear form and with entries of class `C^{m+1}` on `s`, and suppose that `Λ ≤ M λ`, `K ≤ M λ`
and `‖Dˡ aⁱʲ‖ ≤ M λ` on `s` for `2 ≤ l ≤ m + 1`. Let `χ` be smooth with values in `[0, 1]` and
`‖Dˡ χ‖ ≤ N` for `l ≤ m + 1`, and let `T` be a set with `tsupport χ ∩ T ⊆ s`. Then the entries of
`χ a + (1 - χ) λ I` have their derivatives of every order `l ≤ m + 1` bounded on `T` by
`(2 ^ (m + 1) N (M + 1) + 1) λ`. The bound is linear in `λ` and otherwise depends only on `m`,
`N` and `M`, not on the field. -/
theorem norm_iteratedFDeriv_smul_add_one_sub_smul_le [DecidableEq ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s T : Set X} (hs : IsOpen s) {χ : X → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ∩ T ⊆ s) {m : ℕ} {N : ℝ}
    (hN : ∀ l ≤ m + 1, ∀ x, ‖iteratedFDeriv ℝ l χ x‖ ≤ N) {a : X → Matrix ι ι ℝ}
    {lam Lam M : ℝ} {K : ℝ≥0} (ha : UniformlyEllipticOn s a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) s)
    (hsmooth : ∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) s) (hΛ : Lam ≤ M * lam)
    (hKM : (K : ℝ) ≤ M * lam)
    (hbd : ∀ i j l, 2 ≤ l → l ≤ m + 1 → ∀ x ∈ s,
      ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ M * lam)
    (i j : ι) {l : ℕ} (hl : l ≤ m + 1) {x : X} (hx : x ∈ T) :
    ‖iteratedFDeriv ℝ l (fun y => (χ y • a y + (1 - χ y) • (lam • 1 : Matrix ι ι ℝ)) i j) x‖ ≤
      (2 ^ (m + 1) * N * (M + 1) + 1) * lam := by
  have hlam := ha.pos
  have hM : 0 ≤ M + 1 := by nlinarith [ha.le]
  have hN₀ : 0 ≤ N := (norm_nonneg _).trans (hN 0 (Nat.zero_le _) x)
  -- The entry is `χ (aᵢⱼ - c) + c` for the entry `c` of `λ I`, with `|c| ≤ λ`.
  set c : ℝ := (lam • (1 : Matrix ι ι ℝ)) i j
  have hc : |c| ≤ lam := by
    simp only [c, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [abs_of_pos hlam, hlam.le]
  have hfg : (fun y => (χ y • a y + (1 - χ y) • (lam • 1 : Matrix ι ι ℝ)) i j) =
      (fun y => χ y * (a y i j - c)) + fun _ => c := by
    funext y
    simp only [c, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  obtain ⟨hχgx, hχg⟩ := contDiffAt_and_norm_iteratedFDeriv_mul_le_of_tsupport hs hχ hχs hN
    ((hsmooth i j).sub contDiffOn_const)
    (fun r hr y hy => norm_iteratedFDeriv_apply_apply_sub_le hs ha hK hsmooth hΛ hKM hbd hc i j hr
      hy) (by positivity) hl hx
  -- The constant `c` contributes only at order `0`.
  have hconst : ‖iteratedFDeriv ℝ l (fun _ : X => c) x‖ ≤ lam := by
    rcases l with _ | l
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact hc
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l), Pi.zero_apply, norm_zero]
      exact hlam.le
  rw [hfg, iteratedFDeriv_add_apply hχgx contDiffAt_const]
  refine (norm_add_le _ _).trans ((add_le_add hχg hconst).trans ?_)
  have h2 : (2 : ℝ) ^ l * N * ((M + 1) * lam) ≤ 2 ^ (m + 1) * N * ((M + 1) * lam) := by
    gcongr
    · norm_num
  nlinarith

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
