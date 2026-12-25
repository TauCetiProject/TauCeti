/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum
import TauCeti.Analysis.CStarAlgebra.InfiniteSum

/-!
# Maps between Hilbert direct sums of Hilbert C⋆-modules

Functoriality of the Hilbert direct sum `TauCeti.hilbertSum A E` in its summands and in its index
type.

* `TauCeti.hilbertSum.map T hT`: a uniformly bounded family of adjointable maps `T i : E i → F i`
  acts coordinatewise as an adjointable map, with adjoint `map (fun i ↦ (T i).adjoint)`
  (`TauCeti.hilbertSum.adjoint_map`). If every `T i` is an isometry, so is `map T hT`
  (`TauCeti.hilbertSum.adjoint_comp_map_eq_id`).
* `TauCeti.hilbertSum.reindex A E e`: relabelling along an equivalence `e : ι ≃ κ` is a module
  unitary.
* `TauCeti.hilbertSum.sigmaUnitary A E`: for complete modules, the Hilbert direct sum over a sigma
  type is the iterated Hilbert direct sum.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
-/

public section

open CStarModule
open scoped InnerProductSpace

namespace TauCeti.hilbertSum

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {ι : Type*}

/-! ### Coordinatewise maps -/

section Map

variable {E F G : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [∀ i, SMul A (E i)]
  [∀ i, CStarModule A (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)] [∀ i, SMul A (F i)]
  [∀ i, CStarModule A (F i)]
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)] [∀ i, SMul A (G i)]
  [∀ i, CStarModule A (G i)]

/-- For `‖T i‖ ≤ C`, the inner squares of the images are at most `C ^ 2` times those of the
arguments. -/
private theorem inner_map_map_le {T : ∀ i, AdjointableMap A (E i) (F i)} {C : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ C) (x : ∀ i, E i) (i : ι) :
    ⟪T i (x i), T i (x i)⟫_A ≤ C ^ 2 • ⟪x i, x i⟫_A :=
  ((T i).inner_map_map_le_norm_sq_smul (x i)).trans <|
    smul_le_smul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hT i) 2) inner_self_nonneg

/-- A uniformly bounded family of adjointable maps sends the Hilbert direct sum to itself. -/
theorem map_mem {T : ∀ i, AdjointableMap A (E i) (F i)} {C : ℝ} (hT : ∀ i, ‖T i‖ ≤ C)
    (x : hilbertSum A E) :
    ((fun i ↦ T i (x i) : ∀ i, F i) : HilbertSumCarrier F) ∈ hilbertSum A F :=
  mem_hilbertSum_iff.mpr <| CStarAlgebra.summable_of_nonneg_of_le (fun _ ↦ inner_self_nonneg)
    (inner_map_map_le hT x) ((summable_inner_self x).const_smul (C ^ 2))

/-- The bounded linear map underlying `TauCeti.hilbertSum.map`. -/
private noncomputable def mapCLM (T : ∀ i, AdjointableMap A (E i) (F i)) {C : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ C) : hilbertSum A E →L[ℂ] hilbertSum A F :=
  LinearMap.mkContinuous
    { toFun x := ⟨_, map_mem hT x⟩
      map_add' x y := ext fun i ↦ map_add (T i) (x i) (y i)
      map_smul' c x := ext fun i ↦ map_smul (T i) c (x i) } |C| fun x ↦ by
    refine le_of_sq_le_sq (norm_sq_le_of_forall_sum_le _ fun s ↦ ?_) (by positivity)
    calc ‖∑ i ∈ s, ⟪T i (x i), T i (x i)⟫_A‖ ≤ ‖C ^ 2 • ∑ i ∈ s, ⟪x i, x i⟫_A‖ := by
          refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_
            (Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg)
          rw [Finset.smul_sum]
          exact Finset.sum_le_sum fun i _ ↦ inner_map_map_le hT x i
      _ ≤ (|C| * ‖x‖) ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, sq_abs]
          gcongr
          exact norm_sum_inner_self_le x s

/-- A family of adjointable maps `T i : E i → F i` with `‖T i‖ ≤ C` for all `i` acts coordinatewise
on the Hilbert direct sums, as an adjointable map `x ↦ (T i (x i))_i`. -/
noncomputable def map (T : ∀ i, AdjointableMap A (E i) (F i)) {C : ℝ} (hT : ∀ i, ‖T i‖ ≤ C) :
    AdjointableMap A (hilbertSum A E) (hilbertSum A F) where
  toContinuousLinearMap := mapCLM T hT
  adjoint' := mapCLM (fun i ↦ (T i).adjoint) fun i ↦ (T i).norm_adjoint.trans_le (hT i)
  inner_map_eq' x y := tsum_congr fun i ↦ ((T i).adjoint_inner_right (x i) (y i)).symm

variable {T : ∀ i, AdjointableMap A (E i) (F i)} {C : ℝ} (hT : ∀ i, ‖T i‖ ≤ C)

/-- The coordinates of `map T hT x` are the vectors `T i (x i)`. -/
@[simp]
theorem map_apply (x : hilbertSum A E) (i : ι) : map T hT x i = T i (x i) := (rfl)

/-- The coordinates of `(map T hT)* y` are the vectors `(T i)* (y i)`. -/
@[simp]
theorem adjoint_map_apply (y : hilbertSum A F) (i : ι) :
    (map T hT).adjoint y i = (T i).adjoint (y i) := by
  rw [map, AdjointableMap.adjoint_mk_apply]
  rfl

/-- The adjoint of a coordinatewise map is the coordinatewise map of the adjoints. -/
theorem adjoint_map :
    (map T hT).adjoint =
      map (fun i ↦ (T i).adjoint) fun i ↦ (T i).norm_adjoint.trans_le (hT i) := by
  ext y i
  rw [adjoint_map_apply, map_apply]

/-- Coordinatewise maps compose coordinatewise. -/
theorem map_comp_map {S : ∀ i, AdjointableMap A (F i) (G i)} {D : ℝ} (hS : ∀ i, ‖S i‖ ≤ D)
    {K : ℝ} (hST : ∀ i, ‖(S i).comp (T i)‖ ≤ K) :
    (map S hS).comp (map T hT) = map (fun i ↦ (S i).comp (T i)) hST := by
  ext x i
  simp

/-- A coordinatewise map restricts to `T i` on the `i`-th summand. -/
@[simp]
theorem map_single [DecidableEq ι] (i : ι) (x : E i) :
    map T hT (single A E i x) = single A F i (T i x) := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [Pi.single_eq_of_ne hj]

/-- A coordinatewise map of adjointable isometries is an adjointable isometry. -/
theorem adjoint_comp_map_eq_id (h : ∀ i, (T i).adjoint.comp (T i) = .id A (E i)) :
    (map T hT).adjoint.comp (map T hT) = .id A (hilbertSum A E) := by
  ext x i
  simpa using DFunLike.congr_fun (h i) (x i)

end Map

/-! ### Relabelling the summands -/

section Reindex

variable {κ : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  [∀ i, SMul A (E i)] [∀ i, CStarModule A (E i)]

private theorem reindex_mem (e : ι ≃ κ) (x : hilbertSum A E) :
    ((fun k ↦ x (e.symm k) : ∀ k, E (e.symm k)) : HilbertSumCarrier fun k ↦ E (e.symm k)) ∈
      hilbertSum A fun k ↦ E (e.symm k) :=
  mem_hilbertSum_iff.mpr (e.symm.summable_iff.mpr (summable_inner_self x))

private theorem reindex_surjective (e : ι ≃ κ) :
    Function.Surjective fun x : hilbertSum A E ↦
      (⟨_, reindex_mem e x⟩ : hilbertSum A fun k ↦ E (e.symm k)) := by
  intro y
  have h (k : κ) : (Equiv.piCongrLeft' E e).symm (⇑y) (e.symm k) = y k :=
    congrFun ((Equiv.piCongrLeft' E e).apply_symm_apply (⇑y)) k
  refine ⟨⟨(Equiv.piCongrLeft' E e).symm (⇑y), mem_hilbertSum_iff.mpr ?_⟩, ext h⟩
  refine e.symm.summable_iff.mp ((summable_inner_self y).congr fun k ↦ ?_)
  exact (congrArg (fun z ↦ ⟪z, z⟫_A) (h k)).symm

variable (A E) in
/-- Relabelling the summands of a Hilbert direct sum along `e : ι ≃ κ`, as a module unitary. -/
noncomputable def reindex (e : ι ≃ κ) :
    CStarModuleUnitary A (hilbertSum A E) (hilbertSum A fun k ↦ E (e.symm k)) :=
  .ofSurjective _ (reindex_surjective e) fun x y ↦
    e.symm.tsum_eq fun i ↦ ⟪x i, y i⟫_A

/-- The coordinate of `reindex A E e x` at `k` is that of `x` at `e.symm k`. -/
@[simp]
theorem reindex_apply (e : ι ≃ κ) (x : hilbertSum A E) (k : κ) :
    reindex A E e x k = x (e.symm k) := by
  simp [reindex]

/-- The coordinate of `(reindex A E e).symm y` at `e.symm k` is that of `y` at `k`. -/
@[simp]
theorem reindex_symm_apply_symm (e : ι ≃ κ) (y : hilbertSum A fun k ↦ E (e.symm k)) (k : κ) :
    (reindex A E e).symm y (e.symm k) = y k := by
  rw [← reindex_apply, CStarModuleUnitary.apply_symm_apply]

end Reindex

/-! ### Iterated Hilbert direct sums -/

section Sigma

variable {κ : ι → Type*} {E : ∀ i, κ i → Type*} [∀ i k, NormedAddCommGroup (E i k)]
  [∀ i k, NormedSpace ℂ (E i k)] [∀ i k, SMul A (E i k)] [∀ i k, CStarModule A (E i k)]

private theorem sigma_mem (x : hilbertSum A fun p : Σ i, κ i ↦ E p.1 p.2) (i : ι) :
    ((fun k ↦ x ⟨i, k⟩ : ∀ k, E i k) : HilbertSumCarrier (E i)) ∈ hilbertSum A (E i) :=
  mem_hilbertSum_iff.mpr ((summable_inner_self x).sigma_factor i)

private theorem sigma_mem' (x : hilbertSum A fun p : Σ i, κ i ↦ E p.1 p.2) :
    ((fun i ↦ ⟨_, sigma_mem x i⟩ : ∀ i, hilbertSum A (E i)) :
      HilbertSumCarrier fun i ↦ hilbertSum A (E i)) ∈ hilbertSum A fun i ↦ hilbertSum A (E i) :=
  mem_hilbertSum_iff.mpr (summable_inner_self x).sigma

/-- The map `x ↦ ((x ⟨i, k⟩)_k)_i` underlying `TauCeti.hilbertSum.sigmaUnitary`. -/
private noncomputable def toIterated (x : hilbertSum A fun p : Σ i, κ i ↦ E p.1 p.2) :
    hilbertSum A fun i ↦ hilbertSum A (E i) :=
  ⟨_, sigma_mem' x⟩

private theorem inner_toIterated (x y : hilbertSum A fun p : Σ i, κ i ↦ E p.1 p.2) :
    ⟪toIterated x, toIterated y⟫_A = ⟪x, y⟫_A :=
  ((summable_inner x y).tsum_sigma).symm

private theorem toIterated_single [DecidableEq ι] [∀ i, DecidableEq (κ i)] (i : ι) (k : κ i)
    (v : E i k) :
    toIterated (single A (fun p : Σ i, κ i ↦ E p.1 p.2) ⟨i, k⟩ v) =
      single A (fun i ↦ hilbertSum A (E i)) i (single A (E i) k v) := by
  refine ext fun j ↦ ext fun l ↦ ?_
  change single A (fun p : Σ i, κ i ↦ E p.1 p.2) ⟨i, k⟩ v ⟨j, l⟩ = _
  rcases eq_or_ne j i with rfl | hj
  · rcases eq_or_ne l k with rfl | hl
    · simp
    · rw [single_apply_ne (by simpa using hl), single_apply_self, single_apply_ne hl]
  · rw [single_apply_ne (by simp [hj]), single_apply_ne hj, zero_apply]

variable [∀ i k, CompleteSpace (E i k)]

/-- The range of `toIterated` is closed, since it preserves norms and its domain is complete, and it
contains the generators of the iterated sum. -/
private theorem toIterated_surjective :
    Function.Surjective (toIterated : (hilbertSum A fun p : Σ i, κ i ↦ E p.1 p.2) → _) := by
  classical
  let U : (hilbertSum A fun p : Σ i, κ i ↦ E p.1 p.2) →ₗᵢ[ℂ]
      hilbertSum A fun i ↦ hilbertSum A (E i) :=
    { toFun := toIterated
      map_add' _ _ := ext fun _ ↦ ext fun _ ↦ rfl
      map_smul' _ _ := ext fun _ ↦ ext fun _ ↦ rfl
      norm_map' x := CStarModule.norm_eq_of_inner_self_eq (A := A) (inner_toIterated x x) }
  have hclosed :
      IsClosed (U.toLinearMap.range : Set (hilbertSum A fun i ↦ hilbertSum A (E i))) := by
    rw [LinearMap.coe_range]
    exact U.isometry.isClosedEmbedding.isClosed_range
  refine (LinearMap.range_eq_top (f := U.toLinearMap)).mp <|
    eq_top_of_isClosed_of_single_mem hclosed fun i ↦ Submodule.eq_top_iff'.mp <|
      eq_top_of_isClosed_of_single_mem
        (N := U.toLinearMap.range.comap
          (single A (fun i ↦ hilbertSum A (E i)) i).toContinuousLinearMap.toLinearMap)
        (hclosed.preimage (single A (fun i ↦ hilbertSum A (E i)) i).continuous) fun k v ↦ ?_
  exact ⟨_, toIterated_single i k v⟩

variable (A E) in
/-- For complete modules `E i k`, the Hilbert direct sum over the sigma type `Σ i, κ i` is the
iterated Hilbert direct sum, by the module unitary that preserves coordinates. -/
noncomputable def sigmaUnitary :
    CStarModuleUnitary A (hilbertSum A fun p : Σ i, κ i ↦ E p.1 p.2)
      (hilbertSum A fun i ↦ hilbertSum A (E i)) :=
  .ofSurjective toIterated toIterated_surjective inner_toIterated

/-- The coordinate of `sigmaUnitary A E x` at `i` and `k` is that of `x` at `⟨i, k⟩`. -/
@[simp]
theorem sigmaUnitary_apply (x : hilbertSum A fun p : Σ i, κ i ↦ E p.1 p.2) (i : ι) (k : κ i) :
    sigmaUnitary A E x i k = x ⟨i, k⟩ := by
  rw [sigmaUnitary, CStarModuleUnitary.ofSurjective_apply]
  rfl

/-- The coordinate of `(sigmaUnitary A E).symm y` at `p` is that of `y` at `p.1` and `p.2`. -/
@[simp]
theorem sigmaUnitary_symm_apply (y : hilbertSum A fun i ↦ hilbertSum A (E i)) (p : Σ i, κ i) :
    (sigmaUnitary A E).symm y p = y p.1 p.2 := by
  rw [← sigmaUnitary_apply, CStarModuleUnitary.apply_symm_apply]

end Sigma

end TauCeti.hilbertSum
