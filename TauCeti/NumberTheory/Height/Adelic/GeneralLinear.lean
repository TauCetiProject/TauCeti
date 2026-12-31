/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Local.GeneralLinear
public import TauCeti.NumberTheory.Height.Adelic.Tuple
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# The dual-augmented height of an adelic matrix

Let `K` be a number field. The **dual-augmented height** of `g ∈ GL_ι(𝔸_K)` is the height
`TauCeti.GlobalNumberFields.adelicTupleHeight` of the tuple of the entries of `g` and of `g⁻¹`. In
positive rank it is

`∏_w (∑ |g_{ij}|_w ^ 2 + ∑ |(g⁻¹)_{ij}|_w ^ 2) ^ (mult w / 2)
  * ∏_v max (|g_{ij}|_v, |(g⁻¹)_{ij}|_v)`,

over the infinite places `w` and the finite places `v`
(`Matrix.GeneralLinearGroup.dualAugmentedHeight_eq`): the product of the local norms of the block
matrix `diag(g, (g⁻¹)ᵀ)`, the Hilbert–Schmidt norm to the power `[K_w : ℝ]` at `w` and the largest
normalised absolute value of an entry at `v`. In rank zero it is `1`, although the Hilbert–Schmidt
norm of the empty matrix is `0`.

## Main definitions

* `Matrix.GeneralLinearGroup.dualAugmentedHeight`: the dual-augmented height.

## Main results

* `Matrix.GeneralLinearGroup.dualAugmentedHeight_mul_le`: the height is submultiplicative.
* `Matrix.GeneralLinearGroup.dualAugmentedHeight_inv`: it is invariant under inversion.
* `Matrix.GeneralLinearGroup.dualAugmentedHeight_le_of_map_snd_eq_one`: replacing the finite
  component by `1` does not increase the height.
* `Matrix.GeneralLinearGroup.dualAugmentedHeight_mul_of_integral`: it is unchanged under right
  multiplication by a matrix that is `1` at the infinite places and integral, with integral inverse,
  at the finite places.
* `Matrix.GeneralLinearGroup.dualAugmentedHeight_one`: the identity of `GL_ι` with `ι` nonempty has
  height `√(2 * card ι) ^ [K : ℚ]`.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §13, p. 70, which
  uses the height of an adelic matrix over `ℚ`.
-/

public section

open Function IsDedekindDomain NumberField TauCeti TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace Matrix.GeneralLinearGroup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **dual-augmented height** of an invertible adelic matrix: the height of the tuple of its
entries and the entries of its inverse. -/
noncomputable def dualAugmentedHeight (g : GL ι 𝔸[K]) : ℝ := adelicTupleHeight g.entriesAndInv

theorem dualAugmentedHeight_def (g : GL ι 𝔸[K]) :
    dualAugmentedHeight g = adelicTupleHeight g.entriesAndInv := (rfl)

/-- The tuple of entries of the component of `g` at an infinite place. -/
theorem entriesAndInv_map_infiniteProj (g : GL ι 𝔸[K]) (w : InfinitePlace K) :
    (map (AdeleRing.infiniteProj K w : 𝔸[K] →+* w.Completion) g).entriesAndInv =
      fun s ↦ (g.entriesAndInv s).1 w := by
  rw [entriesAndInv_map]
  exact funext fun s ↦ AdeleRing.infiniteProj_apply w _

/-- The tuple of entries of the component of `g` at a finite place. -/
theorem entriesAndInv_map_proj (g : GL ι 𝔸[K]) (v : HeightOneSpectrum (𝓞 K)) :
    (map (AdeleRing.proj K v : 𝔸[K] →+* v.adicCompletion K) g).entriesAndInv =
      fun s ↦ (g.entriesAndInv s).2 v := by
  rw [entriesAndInv_map]
  exact funext fun s ↦ AdeleRing.proj_apply v _

theorem one_le_dualAugmentedHeight (g : GL ι 𝔸[K]) : 1 ≤ dualAugmentedHeight g :=
  one_le_adelicTupleHeight _

theorem dualAugmentedHeight_pos (g : GL ι 𝔸[K]) : 0 < dualAugmentedHeight g :=
  adelicTupleHeight_pos _

@[fun_prop]
theorem continuous_dualAugmentedHeight : Continuous (dualAugmentedHeight : GL ι 𝔸[K] → ℝ) :=
  continuous_adelicTupleHeight.comp continuous_entriesAndInv

/-- **The dual-augmented height is invariant under inversion.** -/
@[simp]
theorem dualAugmentedHeight_inv (g : GL ι 𝔸[K]) :
    dualAugmentedHeight g⁻¹ = dualAugmentedHeight g := by
  rw [dualAugmentedHeight, entriesAndInv_inv, adelicTupleHeight_comp_equiv, dualAugmentedHeight]

/-- If the finite component of `g` is `1`, the local factors of the height of `g` at the finite
places are `1`. -/
theorem supLocalHeight_entriesAndInv_of_map_snd_eq_one {g : GL ι 𝔸[K]}
    (hg : map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K]) g = 1) (v : HeightOneSpectrum (𝓞 K)) :
    supLocalHeight (fun s ↦ (g.entriesAndInv s).2 v) = 1 := by
  have h : (fun s ↦ (g.entriesAndInv s).2 v) =
      (map (FiniteAdeleRing.proj K v : 𝔸ᶠ[K] →+* v.adicCompletion K)
        (map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K]) g)).entriesAndInv := by
    simp only [entriesAndInv_map, funext_iff, Function.comp_apply, RingHom.coe_snd, RingHom.coe_coe,
      FiniteAdeleRing.proj_apply, implies_true]
  rw [h, hg, map_one, supLocalHeight_entriesAndInv_one]

/-- **Replacing the finite component by `1` does not increase the height**: every local factor
of the height is at least `1`. -/
theorem dualAugmentedHeight_le_of_map_snd_eq_one {g h : GL ι 𝔸[K]}
    (hinf : map (RingHom.fst (InfiniteAdeleRing K) 𝔸ᶠ[K]) g =
      map (RingHom.fst (InfiniteAdeleRing K) 𝔸ᶠ[K]) h)
    (hfin : map (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K]) g = 1) :
    dualAugmentedHeight g ≤ dualAugmentedHeight h := by
  have hi s : (g.entriesAndInv s).1 = (h.entriesAndInv s).1 := by
    simpa only [entriesAndInv_map, Function.comp_apply, RingHom.coe_fst] using
      congrFun (congrArg entriesAndInv hinf) s
  simp only [dualAugmentedHeight, adelicTupleHeight_def, hi,
    supLocalHeight_entriesAndInv_of_map_snd_eq_one hfin, finprod_one, mul_one]
  exact le_mul_of_one_le_right
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (euclideanLocalHeight_pos _).le _)
    (one_le_finprod fun _ ↦ one_le_supLocalHeight _)

/-- **The dual-augmented height is submultiplicative.** -/
theorem dualAugmentedHeight_mul_le (g h : GL ι 𝔸[K]) :
    dualAugmentedHeight (g * h) ≤ dualAugmentedHeight g * dualAugmentedHeight h := by
  have hsupp (x : GL ι 𝔸[K]) := hasFiniteMulSupport_supLocalHeight fun s ↦ (x.entriesAndInv s).2
  rw [dualAugmentedHeight, dualAugmentedHeight, dualAugmentedHeight,
    adelicTupleHeight_def g.entriesAndInv, adelicTupleHeight_def h.entriesAndInv]
  refine adelicTupleHeight_le_mul (hsupp g) (hsupp h) (fun w ↦ ?_) fun v ↦ ?_
  · rw [← mul_pow]
    refine pow_le_pow_left₀ (euclideanLocalHeight_pos _).le ?_ _
    simp only [← entriesAndInv_map_infiniteProj, map_mul]
    exact euclideanLocalHeight_entriesAndInv_mul_le _ _
  · simp only [← entriesAndInv_map_proj, map_mul]
    exact supLocalHeight_entriesAndInv_mul_le _ _

/-- **The dual-augmented height is right invariant under integral matrices**: it is unchanged under
right multiplication by a matrix `u` that is `1` at every infinite place and such that `u` and `u⁻¹`
have integral entries at every finite place. -/
theorem dualAugmentedHeight_mul_of_integral (g : GL ι 𝔸[K]) {u : GL ι 𝔸[K]}
    (hinf : ∀ w : InfinitePlace K,
      map (AdeleRing.infiniteProj K w : 𝔸[K] →+* w.Completion) u = 1)
    (hfin : ∀ (v : HeightOneSpectrum (𝓞 K)) s,
      (u.entriesAndInv s).2 v ∈ v.adicCompletionIntegers K) :
    dualAugmentedHeight (g * u) = dualAugmentedHeight g := by
  rw [dualAugmentedHeight, dualAugmentedHeight, adelicTupleHeight_def, adelicTupleHeight_def]
  simp only [← entriesAndInv_map_infiniteProj, ← entriesAndInv_map_proj, map_mul, hinf, mul_one]
  refine congrArg _ (finprod_congr fun v ↦ supLocalHeight_entriesAndInv_mul_of_eq_one _ ?_)
  rw [entriesAndInv_map_proj]
  exact supLocalHeight_eq_one_iff_mem_adicCompletionIntegers.2 (hfin v)

/-- The height of the empty matrix is `1`. -/
@[simp]
theorem dualAugmentedHeight_of_isEmpty [IsEmpty ι] (g : GL ι 𝔸[K]) : dualAugmentedHeight g = 1 :=
  adelicTupleHeight_of_isEmpty _

/-- **The defining formula of the dual-augmented height in positive rank**: the product over the
infinite places `w` of the Hilbert–Schmidt norm of `diag(g_w, (g_w⁻¹)ᵀ)` to the power `[K_w : ℝ]`
and over the finite places of the largest absolute value of an entry of `g_v` or `g_v⁻¹`. -/
theorem dualAugmentedHeight_eq [Nonempty ι] (g : GL ι 𝔸[K]) :
    dualAugmentedHeight g =
      (∏ w : InfinitePlace K, √(∑ s, ‖(g.entriesAndInv s).1 w‖ ^ 2) ^ w.mult) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖fun s ↦ (g.entriesAndInv s).2 v‖ := by
  rw [dualAugmentedHeight, adelicTupleHeight_def]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [← entriesAndInv_map_infiniteProj, euclideanLocalHeight_entriesAndInv,
      entriesAndInv_map_infiniteProj]
  · refine finprod_congr fun v ↦ ?_
    rw [← entriesAndInv_map_proj, supLocalHeight_entriesAndInv]

/-- The identity matrix of positive rank has height `√(2 * card ι) ^ [K : ℚ]`. -/
@[simp]
theorem dualAugmentedHeight_one [Nonempty ι] :
    dualAugmentedHeight (1 : GL ι 𝔸[K]) = √(2 * Fintype.card ι) ^ Module.finrank ℚ K := by
  rw [dualAugmentedHeight, adelicTupleHeight_def]
  simp only [← entriesAndInv_map_infiniteProj, ← entriesAndInv_map_proj, map_one,
    supLocalHeight_entriesAndInv_one, euclideanLocalHeight_entriesAndInv_one, finprod_one, mul_one]
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

end Matrix.GeneralLinearGroup
