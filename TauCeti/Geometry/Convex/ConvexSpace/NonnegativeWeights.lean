/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import TauCeti.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.Logic.Function.Extend

/-!
# Normalizing and scaling nonnegative simplex weights

Normalize a nonnegative vector of nonzero total to a point of the real standard simplex.
Conversely, scaling the simplex by a nonnegative height gives a quotient map onto the orthant
when the finite vertex type is nonempty.
-/

public section

open Topology

namespace Convexity.StdSimplex

/-- Normalize nonnegative real weights to a point of the real standard simplex. -/
noncomputable def normalizeNNReal {ι : Type*} [Fintype ι] (w : ι → NNReal) (hs : ∑ i, w i ≠ 0) :
    StdSimplex ℝ ι :=
  StdSimplex.normalize (fun i ↦ (w i : ℝ)) (fun _ ↦ NNReal.coe_nonneg _) (by exact_mod_cast hs)

/-- Normalization of nonnegative real weights is continuous off the zero vector. -/
theorem continuous_normalizeNNReal {ι : Type*} [Fintype ι] :
    Continuous (fun x : {w : ι → NNReal // ∑ i, w i ≠ 0} ↦ normalizeNNReal x.val x.property) := by
  let g : {w : ι → NNReal // ∑ i, w i ≠ 0} →
      {v : ι → ℝ // (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≠ 0} :=
    fun x ↦ ⟨fun i ↦ (x.val i : ℝ), fun _ ↦ NNReal.coe_nonneg _,
      by simpa [← NNReal.coe_sum] using NNReal.coe_ne_zero.mpr x.property⟩
  have hg : Continuous g := Continuous.subtype_mk
    (continuous_pi fun i ↦
      NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtypeVal)) _
  have h := continuous_induced_rng.mp (StdSimplex.continuous_normalize (R := ℝ) (ι := ι))
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff]
  exact h.comp hg

/-- Normalizing nonnegative real weights commutes with extension by zero. -/
theorem map_normalizeNNReal_extend {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → κ} (hf : f.Injective) (w : ι → NNReal)
    (hs₁ : ∑ i, w i ≠ 0) (hs₂ : ∑ j, Function.extend f w 0 j ≠ 0) :
    (normalizeNNReal w hs₁).map f = normalizeNNReal (Function.extend f w 0) hs₂ := by
  have hext : (fun j ↦ NNReal.toReal (Function.extend f w 0 j)) =
      Function.extend f (fun i ↦ (w i : ℝ)) 0 :=
    Function.comp_extend_zero NNReal.toReal rfl f w
  have h1 := StdSimplex.map_normalize_extend hf (fun i ↦ (w i : ℝ))
    (fun _ ↦ NNReal.coe_nonneg _) (by exact_mod_cast hs₁)
    (fun j ↦ by rw [← hext]; exact NNReal.coe_nonneg _)
    (by rw [← hext]; simpa [← NNReal.coe_sum] using NNReal.coe_ne_zero.mpr hs₂)
  refine h1.trans ?_
  unfold normalizeNNReal
  congr 1
  exact hext.symm

/-- Multiplying normalized coordinates by their original total recovers the weights. -/
theorem sum_mul_toNNReal_normalizeNNReal_weights {ι : Type*} [Fintype ι] (v : ι → NNReal)
    (hs : ∑ i, v i ≠ 0) (i : ι) :
    (∑ j, v j) * Real.toNNReal ((normalizeNNReal v hs).weights i) = v i := by
  apply NNReal.eq
  have hsum : ∑ j, (v j : ℝ) ≠ 0 := by exact_mod_cast hs
  rw [NNReal.coe_mul, NNReal.coe_sum, Real.coe_toNNReal _ ((normalizeNNReal v hs).nonneg i),
    normalizeNNReal, weights_normalize, mul_div_cancel₀ _ hsum]

/-- Scaling simplex weights by a nonnegative height is a quotient map onto the orthant. -/
theorem isQuotientMap_smul_weights {ι : Type*} [Finite ι] [Nonempty ι] :
    IsQuotientMap (fun wr : StdSimplex ℝ ι × NNReal ↦
      fun i ↦ wr.2 * Real.toNNReal (wr.1.weights i)) := by
  classical
  let := Fintype.ofFinite ι
  let g : StdSimplex ℝ ι × NNReal → (ι → NNReal) :=
    fun wr i ↦ wr.2 * Real.toNNReal (wr.1.weights i)
  have hg_cont : Continuous g := continuous_pi fun i ↦ continuous_snd.mul
    (continuous_real_toNNReal.comp ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst))
  have hg_surj : Function.Surjective g := fun v ↦ by
    by_cases hs : ∑ i, v i = 0
    · refine ⟨(StdSimplex.single (Classical.choice ‹Nonempty ι›), 0), ?_⟩
      ext i
      have hv0 : v i = 0 := (Finset.sum_eq_zero_iff.mp hs) i (Finset.mem_univ i)
      simp [g, hv0]
    · refine ⟨(normalizeNNReal v hs, ∑ i, v i), ?_⟩
      exact funext (sum_mul_toNNReal_normalizeNNReal_weights v hs)
  have hg_proper : IsProperMap g := isProperMap_iff_isCompact_preimage.mpr ⟨hg_cont, fun K hK ↦ by
    have hK_sum : IsCompact ((fun v : ι → NNReal ↦ ∑ i, v i) '' K) :=
      hK.image (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
    refine (isCompact_univ.prod hK_sum).of_isClosed_subset (hK.isClosed.preimage hg_cont) ?_
    rintro ⟨w, r⟩ hmem
    refine ⟨Set.mem_univ _, g (w, r), hmem, ?_⟩
    apply NNReal.eq
    simp [g, ← Finset.mul_sum, Real.coe_toNNReal _ (w.nonneg _), w.total_of_fintype]⟩
  exact hg_proper.isClosedMap.isQuotientMap hg_cont hg_surj

end Convexity.StdSimplex
