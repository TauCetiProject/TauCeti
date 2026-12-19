/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import TauCeti.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import TauCeti.Geometry.Convex.ConvexSpace.NNReal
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

/-- The weights of a normalized nonnegative vector are its coordinates divided by the total
weight. -/
@[simp]
theorem weights_normalizeNNReal {ι : Type*} [Fintype ι] (w : ι → NNReal) (hs : ∑ i, w i ≠ 0)
    (i : ι) : (normalizeNNReal w hs).weights i = (w i : ℝ) / ∑ j, (w j : ℝ) :=
  weights_normalize (fun j ↦ (w j : ℝ)) (fun _ ↦ NNReal.coe_nonneg _) (by exact_mod_cast hs) i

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
  exact (StdSimplex.continuous_normalize (R := ℝ) (ι := ι)).comp hg

/-- Normalization commutes with extension by zero along an injection. -/
theorem map_normalizeNNReal_extend {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → κ} (hf : f.Injective) (w : ι → NNReal) (hs : ∑ i, w i ≠ 0) :
    (normalizeNNReal w hs).map f =
      normalizeNNReal (Function.extend f w 0)
        (by rwa [Finset.sum_extend_zero_of_injective w hf fun _ ↦ Finset.mem_univ _]) := by
  have hext : (fun j ↦ NNReal.toReal (Function.extend f w 0 j)) =
      Function.extend f (fun i ↦ (w i : ℝ)) 0 :=
    Function.comp_extend_zero NNReal.toReal NNReal.coe_zero f w
  refine (StdSimplex.map_normalize_extend hf (fun i ↦ (w i : ℝ))
    (fun _ ↦ NNReal.coe_nonneg _) (by exact_mod_cast hs)).trans ?_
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
    weights_normalizeNNReal, mul_div_cancel₀ _ hsum]

/-- Along an equivalence of vertex types, two real standard simplices correspond iff their
nonnegative weight vectors correspond under `e`. -/
theorem map_equiv_eq_iff_toNNReal_weights {X Y : Type*} (e : X ≃ Y)
    (w₁ : StdSimplex ℝ X) (w₂ : StdSimplex ℝ Y) :
    w₁.map e = w₂ ↔ (fun i ↦ Real.toNNReal (w₂.weights i)) ∘ e =
      (fun i ↦ Real.toNNReal (w₁.weights i)) := by
  rw [StdSimplex.map_equiv_eq_iff]
  exact ⟨fun h ↦ funext fun i ↦ congrArg Real.toNNReal (h i), fun h i ↦
    (Real.toNNReal_eq_toNNReal_iff (w₂.nonneg _) (w₁.nonneg _)).mp (congrFun h i)⟩

/-- Scaling simplex weights by a nonnegative height is a quotient map onto the orthant. -/
theorem isQuotientMap_mul_toNNReal_weights {ι : Type*} [Finite ι] [Nonempty ι] :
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
  have hcomp : (fun v : ι → NNReal ↦ ∑ i, v i) ∘ g = Prod.snd := by
    funext ⟨w, r⟩
    have hw (i : ι) : Real.toNNReal (w.weights i) = w.toNNReal.weights i := by
      rw [← w.coe_weights_toNNReal i, Real.toNNReal_coe]
    change ∑ i, r * Real.toNNReal (w.weights i) = r
    simp_rw [hw]
    rw [← Finset.mul_sum, w.toNNReal.total_of_fintype, mul_one]
  have hproper : IsProperMap ((fun v : ι → NNReal ↦ ∑ i, v i) ∘ g) := by
    rw [hcomp]
    exact isProperMap_snd_of_compactSpace
  have hg_proper : IsProperMap g := isProperMap_of_comp_of_t2 hg_cont
    (continuous_finsetSum _ fun i _ ↦ continuous_apply i) hproper
  exact hg_proper.isClosedMap.isQuotientMap hg_cont hg_surj

end Convexity.StdSimplex
