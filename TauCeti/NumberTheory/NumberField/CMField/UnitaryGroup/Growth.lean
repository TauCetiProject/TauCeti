/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Moderate growth and rapid decay on adelic unitary groups

Let `V = (J, x)` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, with
first minimum `λ(V)` and height `ht_V(g) = 1/λ(V·g)` on the adelic unitary group `G(s)`
(`TauCeti.FramedHermitianSpace.height`). A function `F` on `G(s)` has **moderate growth** if
`‖F(g)‖ ≤ C·ht_V(g)^B` for some constants `C` and `B`, and **rapid decay** if
`‖F(g)‖·ht_V(g)^B` is bounded for every `B`. These are the growth conditions in which automorphic
forms on `G(s)` are measured.

The main result compares heights at translated points: for a compact set `S ⊆ G(s)` there is a
constant `C` with `λ(V) ≤ C·λ(V·h)` for every `h ∈ S` and every space `V`
(`TauCeti.FramedHermitianSpace.exists_firstMinimum_le_mul_firstMinimum_smul`). Consequently
`ht_V(gh) ≤ C·ht_V(g)` for `h ∈ S`, and the height is bounded on compact sets. The height is also
left invariant under the rational points `Γ_V`, since a rational point carries the lattice of `V`
isometrically onto that of the moved space. So both growth conditions are invariant under right
translation by `G(s)` and left translation by `Γ_V`. Bounded functions have moderate growth, and
continuous functions with compact support decay rapidly.

## Main definitions

* `TauCeti.FramedHermitianSpace.HasModerateGrowth`: `‖F(g)‖ ≤ C·ht_V(g)^B` for some `C`, `B`.
* `TauCeti.FramedHermitianSpace.HasRapidDecay`: `‖F(g)‖·ht_V(g)^B` is bounded for every `B`.

## Main results

* `TauCeti.FramedHermitianSpace.exists_height_mul_le`: `ht_V(gh) ≤ C·ht_V(g)` uniformly for `h`
  in a compact set.
* `TauCeti.FramedHermitianSpace.height_rationalEmbedding_mul`: `ht_V(γg) = ht_V(g)` for rational
  points `γ`.
* `TauCeti.FramedHermitianSpace.HasModerateGrowth.comp_mul_right`,
  `TauCeti.FramedHermitianSpace.HasRapidDecay.comp_mul_right`: invariance under right
  translation.
* `TauCeti.FramedHermitianSpace.HasRapidDecay.of_norm_le_mul`: a function bounded by a rapidly
  decaying function times a function of moderate growth decays rapidly.
* `TauCeti.FramedHermitianSpace.hasRapidDecay_of_hasCompactSupport`: continuous functions with
  compact support decay rapidly.

The definitions follow `[ShortProof]`, `src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean`
(`New.Space.IsModerate`, `New.Space.IsRapid`) in grh-lean, https://github.com/lsernau/grh-lean,
at commit `72fead102f663d5c7a407964a13dc0cf9d977207`. The comparison of heights and the closure
properties are not taken from that project, and no code from it is copied.
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField Set
open scoped NumberField.AdeleRing BoundedContinuousFunction

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

/-! ### Comparison of first minima under translation -/

section Comparison

variable (V : FramedHermitianSpace E s)

/-- The archimedean coordinates of `V` are those of the moved space `V·h` multiplied by the
archimedean component `h_∞`, read in `ℂ` at each infinite place. -/
theorem archCoords_apply_eq_sum_mul_archCoords_smul (h : adelicUnitaryGroup E s) (y : ι → E)
    (i : ι) (w : InfinitePlace E) :
    V.archCoords y (i, w) = ∑ j, InfinitePlace.Completion.extensionEmbedding w
      ((h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 i j w) *
        (MulOpposite.op h • V).archCoords y (j, w) := by
  -- `x_∞⁻¹ = h_∞ (x_∞ h_∞)⁻¹`, and the frame of `V·h` is `x h`.
  have hframe : (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) =
      (↑(h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)) *
        (↑(MulOpposite.op h • V).frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) := by
    rw [frame_smul, MulOpposite.unop_op, Prod.fst_mul, _root_.mul_inv_rev, ← Units.val_mul,
      mul_inv_cancel_left]
  rw [archCoords_apply, hframe, ← mulVec_mulVec, mulVec_apply_eq_sum, Finset.sum_apply,
    map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.mul_apply, map_mul, archCoords_apply]

/-- The sum of the norms of the entries of the archimedean component of `h`, at all infinite
places: it bounds the operator norm of `h_∞` acting on archimedean coordinates. -/
private def entryNormSum (h : adelicUnitaryGroup E s) : ℝ :=
  ∑ i, ∑ j, ∑ w : InfinitePlace E,
    ‖((h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)) i j w‖

private theorem continuous_entryNormSum :
    Continuous (entryNormSum : adelicUnitaryGroup E s → ℝ) := by
  unfold entryNormSum
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_finsetSum _ fun w _ ↦ ?_
  have h₁ : Continuous fun h : adelicUnitaryGroup E s ↦
      ((h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)) :=
    Units.continuous_val.comp (continuous_fst.comp continuous_subtypeVal)
  exact ((continuous_apply w).comp ((continuous_apply j).comp ((continuous_apply i).comp h₁))).norm

/-- Lengths in `V` are at most `entryNormSum h` times lengths in the moved space `V·h`. -/
private theorem vectorLength_le_entryNormSum_mul (h : adelicUnitaryGroup E s) (y : ι → E) :
    V.vectorLength y ≤ entryNormSum h * (MulOpposite.op h • V).vectorLength y := by
  set V' := MulOpposite.op h • V
  have hcoord (i : ι) (w : InfinitePlace E) : ‖V.archCoords y (i, w)‖ ≤
      (∑ j, ‖((h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 :
        Matrix ι ι (InfiniteAdeleRing E)) i j w‖) * V'.vectorLength y := by
    rw [V.archCoords_apply_eq_sum_mul_archCoords_smul h, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _), vectorLength_def]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (norm_nonneg _)
  calc V.vectorLength y ≤ ∑ p : ι × InfinitePlace E, ‖V.archCoords y p‖ := by
        rw [vectorLength_def]
        exact PiLp.norm_le_sum_norm _
    _ ≤ ∑ p : ι × InfinitePlace E, (∑ j, ‖((h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 :
          Matrix ι ι (InfiniteAdeleRing E)) p.1 j p.2‖) * V'.vectorLength y :=
        Finset.sum_le_sum fun p _ ↦ hcoord p.1 p.2
    _ = entryNormSum h * V'.vectorLength y := by
        rw [← Finset.sum_mul, Fintype.sum_prod_type, entryNormSum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Finset.sum_comm

-- Not `@[simp]`: `simp` rewrites `N • y` to `↑N * y` on `ι → E` first (`nsmul_eq_mul`).
/-- Scaling a vector by a natural number scales its archimedean coordinates. -/
theorem archCoords_nsmul (N : ℕ) (y : ι → E) : V.archCoords (N • y) = N • V.archCoords y :=
  map_nsmul (AddMonoidHom.mk' V.archCoords V.archCoords_add) N y

-- Not `@[simp]`, for the same reason as `archCoords_nsmul`.
/-- Scaling a vector by a natural number scales its length. -/
theorem vectorLength_nsmul (N : ℕ) (y : ι → E) : V.vectorLength (N • y) = N * V.vectorLength y := by
  rw [vectorLength_def, archCoords_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast,
    vectorLength_def]

/-- **A common denominator for a compact set of finite components.** For a compact set `S` of
`G(s)` there is a positive integer `N` such that `N y` lies in the lattice of `V` whenever `y`
lies in the lattice of the moved space `V·h`, for every `h ∈ S` and every space `V`. -/
theorem exists_nsmul_mem_lattice_of_mem_lattice_smul {S : Set (adelicUnitaryGroup E s)}
    (hS : IsCompact S) : ∃ N : ℕ, N ≠ 0 ∧ ∀ h ∈ S, ∀ (V : FramedHermitianSpace E s) (y : ι → E),
      y ∈ (MulOpposite.op h • V).lattice → N • y ∈ V.lattice := by
  -- the entries of the finite components of the points of `S` form a compact set
  let T : Set 𝔸ᶠ[E] := ⋃ i, ⋃ j, (fun h : adelicUnitaryGroup E s ↦
    ((h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 : Matrix ι ι 𝔸ᶠ[E]) i j) '' S
  have hfin : Continuous fun h : adelicUnitaryGroup E s ↦
      ((h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 : Matrix ι ι 𝔸ᶠ[E]) :=
    Units.continuous_val.comp (continuous_snd.comp continuous_subtypeVal)
  have hT : IsCompact T := isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦
    hS.image ((continuous_apply j).comp ((continuous_apply i).comp hfin))
  obtain ⟨b, hb, hbT⟩ := FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles_of_isCompact hT
  -- replace the denominator `b ∈ 𝓞_E` by the positive integer `N(b) ∈ (b)`
  have hb0 : Ideal.span {b} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 (nonZeroDivisors.ne_zero hb)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {b}))
  refine ⟨Ideal.absNorm (Ideal.span {b}), (Ideal.absNorm_eq_zero_iff.not.2 hb0), ?_⟩
  intro h hh V y hy
  set N := Ideal.absNorm (Ideal.span {b})
  set g := (h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2
  have hN (i j : ι) : (N : 𝔸ᶠ[E]) * (g : Matrix ι ι 𝔸ᶠ[E]) i j ∈
      FiniteAdeleRing.integralAdeles (𝓞 E) E := by
    have hmem := hbT _ (mem_iUnion₂.2 ⟨i, j, h, hh, rfl⟩)
    have hNcb : (N : 𝔸ᶠ[E]) = algebraMap (𝓞 E) 𝔸ᶠ[E] c * algebraMap (𝓞 E) 𝔸ᶠ[E] b := by
      rw [← map_mul, hc, map_natCast]
    rw [hNcb, mul_assoc, mul_comm (algebraMap (𝓞 E) 𝔸ᶠ[E] b)]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) hmem
  -- `x_f⁻¹ (N y) = (N h_f) ((x h)_f⁻¹ y)`
  have hframe : (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) =
      (↑g : Matrix ι ι 𝔸ᶠ[E]) * (↑(MulOpposite.op h • V).frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) := by
    rw [frame_smul, MulOpposite.unop_op, Prod.snd_mul, _root_.mul_inv_rev, ← Units.val_mul,
      mul_inv_cancel_left]
  have hcomp : algebraMap E 𝔸ᶠ[E] ∘ (N • y) = (N : 𝔸ᶠ[E]) • (algebraMap E 𝔸ᶠ[E] ∘ y) := by
    ext i
    simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, Pi.natCast_apply, nsmul_eq_mul,
      map_mul, map_natCast, smul_eq_mul]
  rw [mem_lattice_iff] at hy ⊢
  intro i
  rw [hcomp, mulVec_smul, hframe, ← mulVec_mulVec, Pi.smul_apply, mulVec_apply_eq_sum,
    smul_eq_mul, Finset.mul_sum]
  refine sum_mem fun j _ ↦ ?_
  rw [← mul_assoc]
  exact mul_mem (hN i j) (hy j)

/-- **Comparison of first minima under translation.** For a compact set `S` of `G(s)` there is a
constant `C > 0` with `λ(V) ≤ C·λ(V·h)` for every `h ∈ S` and every space `V`. -/
theorem exists_firstMinimum_le_mul_firstMinimum_smul {S : Set (adelicUnitaryGroup E s)}
    (hS : IsCompact S) : ∃ C : ℝ, 0 < C ∧ ∀ h ∈ S, ∀ V : FramedHermitianSpace E s,
      V.firstMinimum ≤ C * (MulOpposite.op h • V).firstMinimum := by
  obtain ⟨N, hN0, hN⟩ := exists_nsmul_mem_lattice_of_mem_lattice_smul hS
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
    (continuous_entryNormSum (E := E) (s := s)).continuousOn
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hN0)
  set C := (N : ℝ) * max M 1
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le hN1 (le_max_right _ _)
  refine ⟨C, zero_lt_one.trans_le hC1, fun h hh V ↦ ?_⟩
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  rw [← div_le_iff₀' hCpos, le_firstMinimum_iff]
  refine ⟨(div_le_one hCpos).2 (V.firstMinimum_le_one.trans hC1), fun y hy hy0 ↦ ?_⟩
  rw [div_le_iff₀' hCpos]
  have hNy : N • y ≠ 0 := smul_ne_zero hN0 hy0
  calc V.firstMinimum ≤ V.vectorLength (N • y) :=
        V.firstMinimum_le_vectorLength (hN h hh V y hy) hNy
    _ = N * V.vectorLength y := V.vectorLength_nsmul N y
    _ ≤ N * (entryNormSum h * (MulOpposite.op h • V).vectorLength y) :=
        mul_le_mul_of_nonneg_left (V.vectorLength_le_entryNormSum_mul h y) (Nat.cast_nonneg N)
    _ ≤ C * (MulOpposite.op h • V).vectorLength y := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
          (vectorLength_nonneg _ _)
        exact ((Real.le_norm_self _).trans (hM h hh)).trans (le_max_left _ _)

/-- **Heights under right translation.** For a compact set `S` of `G(s)` there is a constant
`C > 0` with `ht_V(g h) ≤ C·ht_V(g)` for all `g ∈ G(s)` and `h ∈ S`. -/
theorem exists_height_mul_le {S : Set (adelicUnitaryGroup E s)} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ S, ∀ g, V.height (g * h) ≤ C * V.height g := by
  obtain ⟨C, hC, hle⟩ := exists_firstMinimum_le_mul_firstMinimum_smul hS
  refine ⟨C, hC, fun h hh g ↦ ?_⟩
  have hmin := hle h hh (MulOpposite.op g • V)
  rw [smul_smul, ← MulOpposite.op_mul] at hmin
  rw [height_def, height_def]
  calc (MulOpposite.op (g * h) • V).firstMinimum⁻¹
      ≤ ((MulOpposite.op g • V).firstMinimum / C)⁻¹ :=
        inv_anti₀ (div_pos (firstMinimum_pos _) hC) ((div_le_iff₀' hC).2 hmin)
    _ = C * (MulOpposite.op g • V).firstMinimum⁻¹ := by rw [inv_div, div_eq_mul_inv]

/-- The height is bounded on compact sets. -/
theorem exists_height_le_of_isCompact {S : Set (adelicUnitaryGroup E s)} (hS : IsCompact S) :
    ∃ C : ℝ, ∀ h ∈ S, V.height h ≤ C := by
  obtain ⟨C, -, hC⟩ := V.exists_height_mul_le hS
  exact ⟨C * V.height 1, fun h hh ↦ by simpa only [one_mul] using hC h hh 1⟩

end Comparison

/-! ### Invariance of the height under rational points -/

section Rational

variable (V : FramedHermitianSpace E s)

/-- A rational point `γ ∈ U(J)(E⁺)` carries the archimedean coordinates of `y` in `V` to those of
`γ y` in the moved space `V·(x⁻¹ γ x)`. -/
@[simp]
theorem archCoords_smul_rationalEmbedding_mulVec (γ : unitaryGroupOf V.gram) (y : ι → E) :
    (MulOpposite.op (V.rationalEmbedding γ) • V).archCoords (((γ : GL ι E) : Matrix ι ι E) *ᵥ y) =
      V.archCoords y := by
  -- `(γ x_∞)⁻¹ (γ y) = x_∞⁻¹ y`
  have hvec : algebraMap E (InfiniteAdeleRing E) ∘ (((γ : GL ι E) : Matrix ι ι E) *ᵥ y) =
      (↑(GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) (γ : GL ι E)) :
        Matrix ι ι (InfiniteAdeleRing E)) *ᵥ (algebraMap E (InfiniteAdeleRing E) ∘ y) :=
    funext fun i ↦ RingHom.map_mulVec _ _ _ i
  ext ⟨i, w⟩
  rw [archCoords_apply, archCoords_apply, hvec, mulVec_mulVec, ← Units.val_mul,
    frame_smul_rationalEmbedding_fst, _root_.mul_inv_rev, inv_mul_cancel_right]

/-- A rational point `γ` preserves lengths: `‖γ y‖_{V·(x⁻¹ γ x)} = ‖y‖_V`. -/
@[simp]
theorem vectorLength_smul_rationalEmbedding_mulVec (γ : unitaryGroupOf V.gram) (y : ι → E) :
    (MulOpposite.op (V.rationalEmbedding γ) • V).vectorLength
      (((γ : GL ι E) : Matrix ι ι E) *ᵥ y) = V.vectorLength y := by
  rw [vectorLength_def, vectorLength_def, archCoords_smul_rationalEmbedding_mulVec]

/-- A rational point `γ` carries the lattice of `V` onto that of `V·(x⁻¹ γ x)`. -/
@[simp]
theorem mulVec_mem_lattice_smul_rationalEmbedding_iff (γ : unitaryGroupOf V.gram) {y : ι → E} :
    ((γ : GL ι E) : Matrix ι ι E) *ᵥ y ∈ (MulOpposite.op (V.rationalEmbedding γ) • V).lattice ↔
      y ∈ V.lattice := by
  -- `(γ x_f)⁻¹ (γ y) = x_f⁻¹ y`
  have hvec : algebraMap E 𝔸ᶠ[E] ∘ (((γ : GL ι E) : Matrix ι ι E) *ᵥ y) =
      (↑(GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL ι E)) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ
        (algebraMap E 𝔸ᶠ[E] ∘ y) :=
    funext fun i ↦ RingHom.map_mulVec _ _ _ i
  rw [mem_lattice_iff, mem_lattice_iff, hvec, mulVec_mulVec, ← Units.val_mul,
    frame_smul_rationalEmbedding_snd, _root_.mul_inv_rev, inv_mul_cancel_right]

/-- **Rational points preserve the first minimum**: `λ(V·(x⁻¹ γ x)) = λ(V)`. -/
@[simp]
theorem firstMinimum_smul_rationalEmbedding (γ : unitaryGroupOf V.gram) :
    (MulOpposite.op (V.rationalEmbedding γ) • V).firstMinimum = V.firstMinimum := by
  set V' := MulOpposite.op (V.rationalEmbedding γ) • V
  set A : Matrix ι ι E := ((γ : GL ι E) : Matrix ι ι E)
  set A' : Matrix ι ι E := ((γ⁻¹ : GL ι E) : Matrix ι ι E)
  have hAA' (z : ι → E) : A *ᵥ (A' *ᵥ z) = z := by
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  have hA'A (z : ι → E) : A' *ᵥ (A *ᵥ z) = z := by
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  refine le_antisymm ((le_firstMinimum_iff _).2 ⟨firstMinimum_le_one _, fun y hy hy0 ↦ ?_⟩)
    ((le_firstMinimum_iff _).2 ⟨firstMinimum_le_one _, fun z hz hz0 ↦ ?_⟩)
  · -- `γ y` is a nonzero vector of the lattice of `V'` of the same length as `y`
    have hAy : A *ᵥ y ≠ 0 := fun h0 ↦ hy0 (by rw [← hA'A y, h0, mulVec_zero])
    rw [← V.vectorLength_smul_rationalEmbedding_mulVec γ y]
    exact V'.firstMinimum_le_vectorLength
      ((V.mulVec_mem_lattice_smul_rationalEmbedding_iff γ).2 hy) hAy
  · -- `z = γ (γ⁻¹ z)` with `γ⁻¹ z` a nonzero vector of the lattice of `V`
    have hz' : A' *ᵥ z ∈ V.lattice := by
      rw [← V.mulVec_mem_lattice_smul_rationalEmbedding_iff γ, hAA']
      exact hz
    have hz0' : A' *ᵥ z ≠ 0 := fun h0 ↦ hz0 (by rw [← hAA' z, h0, mulVec_zero])
    rw [← hAA' z, V.vectorLength_smul_rationalEmbedding_mulVec γ]
    exact V.firstMinimum_le_vectorLength hz' hz0'

/-- **The height is left invariant under the rational points**: `ht_V(γ g) = ht_V(g)` for
`γ ∈ Γ_V`. -/
@[simp]
theorem height_rationalEmbedding_mul (γ : unitaryGroupOf V.gram) (g : adelicUnitaryGroup E s) :
    V.height (V.rationalEmbedding γ * g) = V.height g := by
  -- in the moved space `W = V·g` the point `γ` embeds as `g⁻¹ (x⁻¹ γ x) g`
  set W := MulOpposite.op g • V
  have hW : MulOpposite.op (W.rationalEmbedding γ) • W =
      MulOpposite.op (V.rationalEmbedding γ * g) • V := by
    rw [smul_smul, ← MulOpposite.op_mul, rationalEmbedding_smul, MulOpposite.unop_op,
      MulAut.conj_apply, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [height_def, height_def, ← hW]
  exact congrArg (·⁻¹) (W.firstMinimum_smul_rationalEmbedding γ)

end Rational

/-! ### Moderate growth and rapid decay -/

section Growth

variable (V : FramedHermitianSpace E s) {W W' W'' : Type*} [SeminormedAddCommGroup W]
  [SeminormedAddCommGroup W'] [SeminormedAddCommGroup W'']

/-- A function `F` on `G(s)` has **moderate growth** (for the height of `V`) if
`‖F(g)‖ ≤ C·ht_V(g)^B` for some constants `C` and `B`. -/
def HasModerateGrowth (F : adelicUnitaryGroup E s → W) : Prop :=
  ∃ C : ℝ, ∃ B : ℕ, ∀ g, ‖F g‖ ≤ C * V.height g ^ B

/-- A function `F` on `G(s)` has **rapid decay** (for the height of `V`) if `‖F(g)‖·ht_V(g)^B` is
bounded for every `B`. -/
def HasRapidDecay (F : adelicUnitaryGroup E s → W) : Prop :=
  ∀ B : ℕ, ∃ C : ℝ, ∀ g, ‖F g‖ * V.height g ^ B ≤ C

/-- The defining property of moderate growth. -/
theorem hasModerateGrowth_iff {F : adelicUnitaryGroup E s → W} :
    V.HasModerateGrowth F ↔ ∃ C : ℝ, ∃ B : ℕ, ∀ g, ‖F g‖ ≤ C * V.height g ^ B :=
  Iff.rfl

/-- The defining property of rapid decay. -/
theorem hasRapidDecay_iff {F : adelicUnitaryGroup E s → W} :
    V.HasRapidDecay F ↔ ∀ B : ℕ, ∃ C : ℝ, ∀ g, ‖F g‖ * V.height g ^ B ≤ C :=
  Iff.rfl

variable {V}

/-- The constant of a moderate growth bound can be taken nonnegative. -/
theorem HasModerateGrowth.exists_nonneg {F : adelicUnitaryGroup E s → W}
    (hF : V.HasModerateGrowth F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ B : ℕ, ∀ g, ‖F g‖ ≤ C * V.height g ^ B := by
  obtain ⟨C, B, hC⟩ := hF
  refine ⟨max C 0, le_max_right _ _, B, fun g ↦ (hC g).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (V.height_pos g).le _)

/-- A function bounded in norm by a function of moderate growth has moderate growth. -/
theorem HasModerateGrowth.of_norm_le {F : adelicUnitaryGroup E s → W}
    {G : adelicUnitaryGroup E s → W'} (hG : V.HasModerateGrowth G) (h : ∀ g, ‖F g‖ ≤ ‖G g‖) :
    V.HasModerateGrowth F := by
  obtain ⟨C, B, hC⟩ := hG
  exact ⟨C, B, fun g ↦ (h g).trans (hC g)⟩

/-- A function bounded in norm by a function of rapid decay has rapid decay. -/
theorem HasRapidDecay.of_norm_le {F : adelicUnitaryGroup E s → W}
    {G : adelicUnitaryGroup E s → W'} (hG : V.HasRapidDecay G) (h : ∀ g, ‖F g‖ ≤ ‖G g‖) :
    V.HasRapidDecay F := fun B ↦ by
  obtain ⟨C, hC⟩ := hG B
  exact ⟨C, fun g ↦ (mul_le_mul_of_nonneg_right (h g) (pow_nonneg (V.height_pos g).le _)).trans
    (hC g)⟩

/-- Bounded functions have moderate growth. -/
theorem hasModerateGrowth_of_norm_le {F : adelicUnitaryGroup E s → W} (C : ℝ)
    (h : ∀ g, ‖F g‖ ≤ C) : V.HasModerateGrowth F :=
  ⟨C, 0, fun g ↦ by simpa only [pow_zero, mul_one] using h g⟩

/-- Constant functions have moderate growth. -/
theorem hasModerateGrowth_const (w : W) : V.HasModerateGrowth fun _ ↦ w :=
  hasModerateGrowth_of_norm_le ‖w‖ fun _ ↦ le_rfl

/-- Bounded continuous functions have moderate growth. -/
theorem hasModerateGrowth_boundedContinuousFunction (F : adelicUnitaryGroup E s →ᵇ W) :
    V.HasModerateGrowth F :=
  hasModerateGrowth_of_norm_le ‖F‖ F.norm_coe_le_norm

variable (V) in
/-- The height itself has moderate growth. -/
theorem hasModerateGrowth_height : V.HasModerateGrowth V.height :=
  ⟨1, 1, fun g ↦ by rw [Real.norm_of_nonneg (V.height_pos g).le, pow_one, one_mul]⟩

/-- Rapidly decaying functions have moderate growth: they are bounded. -/
theorem HasRapidDecay.hasModerateGrowth {F : adelicUnitaryGroup E s → W}
    (hF : V.HasRapidDecay F) : V.HasModerateGrowth F := by
  obtain ⟨C, hC⟩ := hF 0
  exact hasModerateGrowth_of_norm_le C fun g ↦ by simpa only [pow_zero, mul_one] using hC g

/-- The zero function has rapid decay. -/
theorem hasRapidDecay_zero : V.HasRapidDecay (0 : adelicUnitaryGroup E s → W) :=
  fun _ ↦ ⟨0, fun _ ↦ by rw [Pi.zero_apply, norm_zero, zero_mul]⟩

/-- **Products.** If `‖u(g)‖ ≤ ‖a(g)‖·‖b(g)‖` with `a` and `b` of moderate growth, then `u` has
moderate growth. -/
theorem HasModerateGrowth.of_norm_le_mul {a : adelicUnitaryGroup E s → W}
    {b : adelicUnitaryGroup E s → W'} {u : adelicUnitaryGroup E s → W''}
    (ha : V.HasModerateGrowth a) (hb : V.HasModerateGrowth b)
    (h : ∀ g, ‖u g‖ ≤ ‖a g‖ * ‖b g‖) : V.HasModerateGrowth u := by
  obtain ⟨Ca, hCa, Ba, ha⟩ := ha.exists_nonneg
  obtain ⟨Cb, -, Bb, hb⟩ := hb.exists_nonneg
  refine ⟨Ca * Cb, Ba + Bb, fun g ↦ (h g).trans ?_⟩
  have hpos := pow_nonneg (V.height_pos g).le
  calc ‖a g‖ * ‖b g‖ ≤ (Ca * V.height g ^ Ba) * (Cb * V.height g ^ Bb) :=
        mul_le_mul (ha g) (hb g) (norm_nonneg _) (mul_nonneg hCa (hpos _))
    _ = Ca * Cb * V.height g ^ (Ba + Bb) := by rw [pow_add]; ring

/-- **Products.** If `‖u(g)‖ ≤ ‖a(g)‖·‖b(g)‖` with `a` of rapid decay and `b` of moderate growth,
then `u` has rapid decay. -/
theorem HasRapidDecay.of_norm_le_mul {a : adelicUnitaryGroup E s → W}
    {b : adelicUnitaryGroup E s → W'} {u : adelicUnitaryGroup E s → W''}
    (ha : V.HasRapidDecay a) (hb : V.HasModerateGrowth b)
    (h : ∀ g, ‖u g‖ ≤ ‖a g‖ * ‖b g‖) : V.HasRapidDecay u := fun B ↦ by
  obtain ⟨Cb, hCb, Bb, hb⟩ := hb.exists_nonneg
  obtain ⟨Ca, ha⟩ := ha (B + Bb)
  refine ⟨Cb * Ca, fun g ↦ ?_⟩
  have hpos := pow_nonneg (V.height_pos g).le
  calc ‖u g‖ * V.height g ^ B ≤ ‖a g‖ * (Cb * V.height g ^ Bb) * V.height g ^ B :=
        mul_le_mul_of_nonneg_right ((h g).trans
          (mul_le_mul_of_nonneg_left (hb g) (norm_nonneg _))) (hpos _)
    _ = Cb * (‖a g‖ * V.height g ^ (B + Bb)) := by rw [pow_add]; ring
    _ ≤ Cb * Ca := mul_le_mul_of_nonneg_left (ha g) hCb

/-- Sums of functions of moderate growth have moderate growth. -/
theorem HasModerateGrowth.add {F G : adelicUnitaryGroup E s → W} (hF : V.HasModerateGrowth F)
    (hG : V.HasModerateGrowth G) : V.HasModerateGrowth (F + G) := by
  obtain ⟨C₁, hC₁, B₁, hF⟩ := hF.exists_nonneg
  obtain ⟨C₂, hC₂, B₂, hG⟩ := hG.exists_nonneg
  refine ⟨C₁ + C₂, max B₁ B₂, fun g ↦ (norm_add_le _ _).trans ?_⟩
  -- powers of the height increase with the exponent, as the height is at least one
  have hpow {m n : ℕ} (hmn : m ≤ n) := pow_le_pow_right₀ (V.one_le_height g) hmn
  rw [add_mul]
  exact add_le_add ((hF g).trans (mul_le_mul_of_nonneg_left (hpow (le_max_left _ _)) hC₁))
    ((hG g).trans (mul_le_mul_of_nonneg_left (hpow (le_max_right _ _)) hC₂))

/-- Sums of rapidly decaying functions decay rapidly. -/
theorem HasRapidDecay.add {F G : adelicUnitaryGroup E s → W} (hF : V.HasRapidDecay F)
    (hG : V.HasRapidDecay G) : V.HasRapidDecay (F + G) := fun B ↦ by
  obtain ⟨C₁, hC₁⟩ := hF B
  obtain ⟨C₂, hC₂⟩ := hG B
  refine ⟨C₁ + C₂, fun g ↦ ?_⟩
  calc ‖(F + G) g‖ * V.height g ^ B ≤ (‖F g‖ + ‖G g‖) * V.height g ^ B :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg (V.height_pos g).le _)
    _ ≤ C₁ + C₂ := by rw [add_mul]; exact add_le_add (hC₁ g) (hC₂ g)

/-- Negation preserves moderate growth. -/
theorem HasModerateGrowth.neg {F : adelicUnitaryGroup E s → W} (hF : V.HasModerateGrowth F) :
    V.HasModerateGrowth (-F) :=
  hF.of_norm_le fun g ↦ (norm_neg (F g)).le

/-- Negation preserves rapid decay. -/
theorem HasRapidDecay.neg {F : adelicUnitaryGroup E s → W} (hF : V.HasRapidDecay F) :
    V.HasRapidDecay (-F) :=
  hF.of_norm_le fun g ↦ (norm_neg (F g)).le

/-- Differences of functions of moderate growth have moderate growth. -/
theorem HasModerateGrowth.sub {F G : adelicUnitaryGroup E s → W} (hF : V.HasModerateGrowth F)
    (hG : V.HasModerateGrowth G) : V.HasModerateGrowth (F - G) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

/-- Differences of rapidly decaying functions decay rapidly. -/
theorem HasRapidDecay.sub {F G : adelicUnitaryGroup E s → W} (hF : V.HasRapidDecay F)
    (hG : V.HasRapidDecay G) : V.HasRapidDecay (F - G) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

section SMul

variable {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 W] [IsBoundedSMul 𝕜 W]

/-- A scalar function of moderate growth times a function of moderate growth has moderate
growth. -/
theorem HasModerateGrowth.smul {f : adelicUnitaryGroup E s → 𝕜} {F : adelicUnitaryGroup E s → W}
    (hf : V.HasModerateGrowth f) (hF : V.HasModerateGrowth F) : V.HasModerateGrowth (f • F) :=
  hf.of_norm_le_mul hF fun g ↦ norm_smul_le (f g) (F g)

/-- A rapidly decaying scalar function times a function of moderate growth decays rapidly. -/
theorem HasRapidDecay.smul {f : adelicUnitaryGroup E s → 𝕜} {F : adelicUnitaryGroup E s → W}
    (hf : V.HasRapidDecay f) (hF : V.HasModerateGrowth F) : V.HasRapidDecay (f • F) :=
  hf.of_norm_le_mul hF fun g ↦ norm_smul_le (f g) (F g)

/-- A scalar function of moderate growth times a rapidly decaying function decays rapidly. -/
theorem HasModerateGrowth.smul_hasRapidDecay {f : adelicUnitaryGroup E s → 𝕜}
    {F : adelicUnitaryGroup E s → W} (hf : V.HasModerateGrowth f) (hF : V.HasRapidDecay F) :
    V.HasRapidDecay (f • F) :=
  hF.of_norm_le_mul hf fun g ↦ (norm_smul_le (f g) (F g)).trans_eq (mul_comm _ _)

/-- Scalar multiples of functions of moderate growth have moderate growth. -/
theorem HasModerateGrowth.const_smul {F : adelicUnitaryGroup E s → W}
    (hF : V.HasModerateGrowth F) (c : 𝕜) : V.HasModerateGrowth (c • F) :=
  (hasModerateGrowth_const c).smul hF

/-- Scalar multiples of rapidly decaying functions decay rapidly. -/
theorem HasRapidDecay.const_smul {F : adelicUnitaryGroup E s → W} (hF : V.HasRapidDecay F)
    (c : 𝕜) : V.HasRapidDecay (c • F) :=
  (hasModerateGrowth_const c).smul_hasRapidDecay hF

end SMul

section Mul

variable {R : Type*} [NonUnitalSeminormedRing R]

/-- Products of functions of moderate growth have moderate growth. -/
theorem HasModerateGrowth.mul {f F : adelicUnitaryGroup E s → R} (hf : V.HasModerateGrowth f)
    (hF : V.HasModerateGrowth F) : V.HasModerateGrowth (f * F) :=
  hf.of_norm_le_mul hF fun g ↦ norm_mul_le (f g) (F g)

/-- A rapidly decaying function times a function of moderate growth decays rapidly. -/
theorem HasRapidDecay.mul {f F : adelicUnitaryGroup E s → R} (hf : V.HasRapidDecay f)
    (hF : V.HasModerateGrowth F) : V.HasRapidDecay (f * F) :=
  hf.of_norm_le_mul hF fun g ↦ norm_mul_le (f g) (F g)

/-- A function of moderate growth times a rapidly decaying function decays rapidly. -/
theorem HasModerateGrowth.mul_hasRapidDecay {f F : adelicUnitaryGroup E s → R}
    (hf : V.HasModerateGrowth f) (hF : V.HasRapidDecay F) : V.HasRapidDecay (f * F) :=
  hF.of_norm_le_mul hf fun g ↦ (norm_mul_le (f g) (F g)).trans_eq (mul_comm _ _)

end Mul

/-! ### Invariance under translations -/

/-- **Moderate growth is invariant under right translation** by `h ∈ G(s)`. -/
theorem HasModerateGrowth.comp_mul_right {F : adelicUnitaryGroup E s → W}
    (hF : V.HasModerateGrowth F) (h : adelicUnitaryGroup E s) :
    V.HasModerateGrowth fun g ↦ F (g * h) := by
  obtain ⟨C, hC, B, hF⟩ := hF.exists_nonneg
  obtain ⟨D, -, hle⟩ := V.exists_height_mul_le (isCompact_singleton (x := h))
  refine ⟨C * D ^ B, B, fun g ↦ (hF (g * h)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.height_pos _).le (hle h rfl g) B) hC

/-- **Rapid decay is invariant under right translation** by `h ∈ G(s)`. -/
theorem HasRapidDecay.comp_mul_right {F : adelicUnitaryGroup E s → W} (hF : V.HasRapidDecay F)
    (h : adelicUnitaryGroup E s) : V.HasRapidDecay fun g ↦ F (g * h) := fun B ↦ by
  -- `ht_V(g) = ht_V((g h) h⁻¹) ≤ D·ht_V(g h)`
  obtain ⟨D, hD, hle⟩ := V.exists_height_mul_le (isCompact_singleton (x := h⁻¹))
  obtain ⟨C, hC⟩ := hF B
  refine ⟨D ^ B * C, fun g ↦ ?_⟩
  have hg : V.height g ≤ D * V.height (g * h) := by
    simpa only [mul_inv_cancel_right] using hle h⁻¹ rfl (g * h)
  calc ‖F (g * h)‖ * V.height g ^ B ≤ ‖F (g * h)‖ * (D * V.height (g * h)) ^ B :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.height_pos _).le hg B) (norm_nonneg _)
    _ = D ^ B * (‖F (g * h)‖ * V.height (g * h) ^ B) := by rw [mul_pow]; ring
    _ ≤ D ^ B * C := mul_le_mul_of_nonneg_left (hC _) (pow_nonneg hD.le _)

/-- Moderate growth is invariant under left translation by the rational points `Γ_V`. -/
theorem HasModerateGrowth.comp_rationalEmbedding_mul {F : adelicUnitaryGroup E s → W}
    (hF : V.HasModerateGrowth F) (γ : unitaryGroupOf V.gram) :
    V.HasModerateGrowth fun g ↦ F (V.rationalEmbedding γ * g) := by
  obtain ⟨C, B, hF⟩ := hF
  refine ⟨C, B, fun g ↦ ?_⟩
  rw [← V.height_rationalEmbedding_mul γ g]
  exact hF _

/-- Rapid decay is invariant under left translation by the rational points `Γ_V`. -/
theorem HasRapidDecay.comp_rationalEmbedding_mul {F : adelicUnitaryGroup E s → W}
    (hF : V.HasRapidDecay F) (γ : unitaryGroupOf V.gram) :
    V.HasRapidDecay fun g ↦ F (V.rationalEmbedding γ * g) := fun B ↦ by
  obtain ⟨C, hF⟩ := hF B
  refine ⟨C, fun g ↦ ?_⟩
  rw [← V.height_rationalEmbedding_mul γ g]
  exact hF _

/-- **Continuous functions with compact support decay rapidly**: the height is bounded on the
support. -/
theorem hasRapidDecay_of_hasCompactSupport {F : adelicUnitaryGroup E s → W} (hF : Continuous F)
    (hc : HasCompactSupport F) : V.HasRapidDecay F := fun B ↦ by
  obtain ⟨H, hH⟩ := V.exists_height_le_of_isCompact hc.isCompact
  obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max M 0 * max H 1 ^ B, fun g ↦ ?_⟩
  by_cases hg : g ∈ tsupport F
  · exact mul_le_mul ((hM g hg).trans (le_max_left _ _)) (pow_le_pow_left₀ (V.height_pos g).le
      ((hH g hg).trans (le_max_left _ _)) B) (pow_nonneg (V.height_pos g).le _)
      (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hg, norm_zero, zero_mul]
    exact mul_nonneg (le_max_right _ _) (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)

end Growth

end TauCeti.FramedHermitianSpace
