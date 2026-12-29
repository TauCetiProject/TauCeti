/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum
import TauCeti.Analysis.CStarAlgebra.InfiniteSum
import TauCeti.Logic.Function.Extend

/-!
# Maps between Hilbert direct sums of Hilbert C⋆-modules

Functoriality of the Hilbert direct sum `TauCeti.hilbertSum A E` in its summands and in its index
type.

* `TauCeti.hilbertSum.map T hT`: a uniformly bounded family of adjointable maps `T i : E i → F i`
  acts coordinatewise as an adjointable map, with adjoint `map (fun i ↦ (T i).adjoint)`
  (`TauCeti.hilbertSum.adjoint_map`) and with the same norm bound
  (`TauCeti.hilbertSum.norm_map_le`). If every `T i` is an isometry, so is `map T hT`
  (`TauCeti.hilbertSum.adjoint_map_comp_map_eq_id`).
* `TauCeti.hilbertSum.reindex A E e`: relabelling along an equivalence `e : ι ≃ κ` is a module
  unitary.
* `TauCeti.hilbertSum.sigmaUnitary A E`: the Hilbert direct sum over a sigma type is the
  iterated Hilbert direct sum.
* `TauCeti.hilbertSum.natUnitary A E`: the unitary `ℓ²(ℕ, ℓ²(ℕ, E)) ≅ ℓ²(ℕ, E)` of the pairing
  function `ℕ × ℕ ≃ ℕ`.
* `TauCeti.hilbertSum.ampliationStarAlgHom A ι E`: the ampliation `T ↦ ⊕_{i : ι} T` of the
  adjointable endomorphisms of a module to the Hilbert direct sum of copies of it, as a unital star
  homomorphism.
* `TauCeti.hilbertSum.extendByZero A E hf`: extension by zero along an injection `f : κ → ι` of
  index sets, an adjointable isometry whose adjoint is restriction along `f`. Injections with
  disjoint ranges give isometries with orthogonal ranges
  (`TauCeti.hilbertSum.adjoint_extendByZero_comp_extendByZero_of_disjoint`).
* `TauCeti.hilbertSum.shift A E`: for a sequence of modules, the shift
  `(x₀, x₁, …) ↦ (0, x₀, x₁, …)`, an adjointable isometry whose adjoint deletes the first
  coordinate. Its range is the orthogonal complement of the first summand
  (`TauCeti.hilbertSum.single_comp_adjoint_add_shift_comp_adjoint`).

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

/-- If `‖T i‖ ≤ C` for all `i`, then for `x` in the Hilbert direct sum of the `E i` the family
`(T i (x i))_i` lies in the Hilbert direct sum of the `F i`. -/
theorem map_mem {T : ∀ i, AdjointableMap A (E i) (F i)} {C : ℝ} (hT : ∀ i, ‖T i‖ ≤ C)
    (x : hilbertSum A E) :
    ((fun i ↦ T i (x i) : ∀ i, F i) : HilbertSumCarrier F) ∈ hilbertSum A F :=
  mem_hilbertSum_iff.mpr <| CStarAlgebra.summable_of_nonneg_of_le (fun _ ↦ inner_self_nonneg)
    (inner_map_map_le hT x) ((summable_inner_self x).const_smul (C ^ 2))

/-- The coordinatewise image of `x` under a family bounded by `C` has norm at most `|C| * ‖x‖`. -/
private theorem norm_mk_map_le {T : ∀ i, AdjointableMap A (E i) (F i)} {C : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ C) (x : hilbertSum A E) :
    ‖(⟨_, map_mem hT x⟩ : hilbertSum A F)‖ ≤ |C| * ‖x‖ := by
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

/-- The bounded linear map underlying `TauCeti.hilbertSum.map`. -/
private noncomputable def mapCLM (T : ∀ i, AdjointableMap A (E i) (F i)) {C : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ C) : hilbertSum A E →L[ℂ] hilbertSum A F :=
  LinearMap.mkContinuous
    { toFun x := ⟨_, map_mem hT x⟩
      map_add' x y := ext fun i ↦ map_add (T i) (x i) (y i)
      map_smul' c x := ext fun i ↦ map_smul (T i) c (x i) } |C| (norm_mk_map_le hT)

private theorem mapCLM_apply {T : ∀ i, AdjointableMap A (E i) (F i)} {C : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ C) (x : hilbertSum A E) (i : ι) : mapCLM T hT x i = T i (x i) := rfl

/-- A family of adjointable maps `T i : E i → F i` with `‖T i‖ ≤ C` for all `i` acts coordinatewise
on the Hilbert direct sums, as an adjointable map `x ↦ (T i (x i))_i`. -/
noncomputable def map (T : ∀ i, AdjointableMap A (E i) (F i)) {C : ℝ} (hT : ∀ i, ‖T i‖ ≤ C) :
    AdjointableMap A (hilbertSum A E) (hilbertSum A F) where
  toContinuousLinearMap := mapCLM T hT
  adjoint' := mapCLM (fun i ↦ (T i).adjoint) fun i ↦ (T i).norm_adjoint.trans_le (hT i)
  inner_map_eq' x y := by
    simp only [inner_def, mapCLM_apply, AdjointableMap.adjoint_inner_right]

variable {T : ∀ i, AdjointableMap A (E i) (F i)} {C : ℝ} (hT : ∀ i, ‖T i‖ ≤ C)

/-- The coordinates of `map T hT x` are the vectors `T i (x i)`. -/
@[simp]
theorem map_apply (x : hilbertSum A E) (i : ι) : map T hT x i = T i (x i) :=
  mapCLM_apply hT x i

/-- The coordinates of `(map T hT)* y` are the vectors `(T i)* (y i)`. -/
@[simp]
theorem adjoint_map_apply (y : hilbertSum A F) (i : ι) :
    (map T hT).adjoint y i = (T i).adjoint (y i) :=
  (DFunLike.congr_fun (AdjointableMap.adjoint_mk_apply _ _ _ y) i).trans (mapCLM_apply _ y i)

/-- A coordinatewise map satisfies the norm bound of its coordinates. -/
theorem norm_map_le (hC : 0 ≤ C) : ‖map T hT‖ ≤ C := by
  refine AdjointableMap.opNorm_le_bound _ hC fun x ↦ ?_
  have hx : map T hT x = ⟨_, map_mem hT x⟩ := ext (map_apply hT x)
  rw [hx]
  exact (norm_mk_map_le hT x).trans_eq (by rw [abs_of_nonneg hC])

/-- The adjoint of a coordinatewise map is the coordinatewise map of the adjoints. -/
theorem adjoint_map :
    (map T hT).adjoint =
      map (fun i ↦ (T i).adjoint) fun i ↦ (T i).norm_adjoint.trans_le (hT i) := by
  ext y i
  rw [adjoint_map_apply, map_apply]

/-- The coordinatewise map of the identities is the identity. -/
@[simp]
theorem map_id (h : ∀ i, ‖AdjointableMap.id A (E i)‖ ≤ C) :
    map (fun i ↦ .id A (E i)) h = .id A (hilbertSum A E) := by
  ext x i
  simp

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
theorem adjoint_map_comp_map_eq_id (h : ∀ i, (T i).adjoint.comp (T i) = .id A (E i)) :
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
    Equiv.piCongrLeft'_symm_apply_apply E e (⇑y) k
  refine ⟨⟨(Equiv.piCongrLeft' E e).symm (⇑y), mem_hilbertSum_iff.mpr ?_⟩, ext h⟩
  refine e.symm.summable_iff.mp ((summable_inner_self y).congr fun k ↦ ?_)
  exact (congrArg (fun z ↦ ⟪z, z⟫_A) (h k)).symm

variable (A E) in
/-- Relabelling the summands of a Hilbert direct sum along `e : ι ≃ κ`, as a module unitary. -/
noncomputable def reindex (e : ι ≃ κ) :
    CStarModuleUnitary A (hilbertSum A E) (hilbertSum A fun k ↦ E (e.symm k)) :=
  .ofSurjective _ (reindex_surjective e) fun x y ↦ by
    simp only [inner_def, mk_apply]
    exact e.symm.tsum_eq fun i ↦ ⟪x i, y i⟫_A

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
  mem_hilbertSum_iff.mpr <| by
    simpa only [inner_def, mk_apply] using (summable_inner_self x).sigma

/-- The map `x ↦ ((x ⟨i, k⟩)_k)_i` underlying `TauCeti.hilbertSum.sigmaUnitary`. -/
private noncomputable def toIterated (x : hilbertSum A fun p : Σ i, κ i ↦ E p.1 p.2) :
    hilbertSum A fun i ↦ hilbertSum A (E i) :=
  ⟨_, sigma_mem' x⟩

private theorem toIterated_apply (x : hilbertSum A fun p : Σ i, κ i ↦ E p.1 p.2) (i : ι) (k : κ i) :
    toIterated x i k = x ⟨i, k⟩ := rfl

private theorem inner_toIterated (x y : hilbertSum A fun p : Σ i, κ i ↦ E p.1 p.2) :
    ⟪toIterated x, toIterated y⟫_A = ⟪x, y⟫_A := by
  simp only [inner_def, toIterated_apply]
  exact (summable_inner x y).tsum_sigma.symm

private theorem toIterated_surjective :
    Function.Surjective (toIterated : (hilbertSum A fun p : Σ i, κ i ↦ E p.1 p.2) → _) := by
  intro y
  refine ⟨⟨fun p ↦ y p.1 p.2, mem_hilbertSum_iff.mpr
    ((CStarAlgebra.summable_sigma_of_nonneg fun _ ↦ CStarModule.inner_self_nonneg).mpr
      ⟨fun i ↦ summable_inner_self (y i), summable_inner_self y⟩)⟩, ?_⟩
  ext i k
  rw [toIterated_apply, mk_apply]

variable (A E) in
/-- The Hilbert direct sum over the sigma type `Σ i, κ i` is the iterated Hilbert direct
sum, by the module unitary that preserves coordinates. -/
noncomputable def sigmaUnitary :
    CStarModuleUnitary A (hilbertSum A fun p : Σ i, κ i ↦ E p.1 p.2)
      (hilbertSum A fun i ↦ hilbertSum A (E i)) :=
  .ofSurjective toIterated toIterated_surjective inner_toIterated

/-- The coordinate of `sigmaUnitary A E x` at `i` and `k` is that of `x` at `⟨i, k⟩`. -/
@[simp]
theorem sigmaUnitary_apply (x : hilbertSum A fun p : Σ i, κ i ↦ E p.1 p.2) (i : ι) (k : κ i) :
    sigmaUnitary A E x i k = x ⟨i, k⟩ := by
  rw [sigmaUnitary, CStarModuleUnitary.ofSurjective_apply, toIterated_apply]

/-- The coordinate of `(sigmaUnitary A E).symm y` at `p` is that of `y` at `p.1` and `p.2`. -/
@[simp]
theorem sigmaUnitary_symm_apply (y : hilbertSum A fun i ↦ hilbertSum A (E i)) (p : Σ i, κ i) :
    (sigmaUnitary A E).symm y p = y p.1 p.2 := by
  rw [← sigmaUnitary_apply, CStarModuleUnitary.apply_symm_apply]

end Sigma

/-! ### Countable sums of countable sums -/

section Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

variable (A E) in
/-- The Hilbert direct sum of countably many copies of `ℓ²(ℕ, E)` is `ℓ²(ℕ, E)`, through the pairing
function `ℕ × ℕ ≃ ℕ`. -/
noncomputable def natUnitary :
    CStarModuleUnitary A (hilbertSum A fun _ : ℕ ↦ hilbertSum A fun _ : ℕ ↦ E)
      (hilbertSum A fun _ : ℕ ↦ E) :=
  (sigmaUnitary A fun _ _ : ℕ ↦ E).symm.trans
    (reindex A (fun _ : Σ _ : ℕ, ℕ ↦ E) ((Equiv.sigmaEquivProd ℕ ℕ).trans Nat.pairEquiv))

/-- The coordinate of `natUnitary A E x` at `n` is that of `x` at the two components of
`n.unpair`. -/
@[simp]
theorem natUnitary_apply (x : hilbertSum A fun _ : ℕ ↦ hilbertSum A fun _ : ℕ ↦ E) (n : ℕ) :
    natUnitary A E x n = x n.unpair.1 n.unpair.2 := by
  simp [natUnitary]

/-- The coordinate of `(natUnitary A E).symm y` at `m` and `n` is that of `y` at `Nat.pair m n`. -/
@[simp]
theorem natUnitary_symm_apply (y : hilbertSum A fun _ : ℕ ↦ E) (m n : ℕ) :
    (natUnitary A E).symm y m n = y (Nat.pair m n) := by
  obtain ⟨x, rfl⟩ := (natUnitary A E).surjective y
  simp

end Nat

/-! ### Ampliations -/

section Ampliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

variable (A E ι) in
/-- The ampliation `T ↦ ⊕_{i : ι} T` of the adjointable endomorphisms of `E` to the Hilbert direct
sum of copies of `E`, as a unital star homomorphism. -/
noncomputable def ampliationStarAlgHom :
    AdjointableMap A E E →⋆ₐ[ℂ]
      AdjointableMap A (hilbertSum A fun _ : ι ↦ E) (hilbertSum A fun _ : ι ↦ E) where
  toFun T := map (fun _ ↦ T) fun _ ↦ le_rfl
  map_one' := by ext x i; simp
  map_mul' S T := by ext x i; simp
  map_zero' := by ext x i; simp
  map_add' S T := by ext x i; simp
  commutes' c := by ext x i; simp [Algebra.algebraMap_eq_smul_one]
  map_star' T := by ext x i; simp [AdjointableMap.star_eq_adjoint]

/-- The ampliation of `T` acts by `T` in every coordinate. -/
@[simp]
theorem ampliationStarAlgHom_apply_apply (T : AdjointableMap A E E)
    (x : hilbertSum A fun _ : ι ↦ E) (i : ι) :
    ampliationStarAlgHom A ι E T x i = T (x i) := by
  simp [ampliationStarAlgHom]

/-- The ampliation of `T` is the coordinatewise map of the constant family `T`. -/
theorem ampliationStarAlgHom_apply (T : AdjointableMap A E E) :
    ampliationStarAlgHom A ι E T = map (fun _ ↦ T) fun _ ↦ le_rfl :=
  (rfl)

/-- The ampliation of `T` restricts to `T` on every summand. -/
@[simp]
theorem ampliationStarAlgHom_single [DecidableEq ι] (T : AdjointableMap A E E) (i : ι) (x : E) :
    ampliationStarAlgHom A ι E T (single A (fun _ ↦ E) i x) = single A (fun _ ↦ E) i (T x) := by
  rw [ampliationStarAlgHom_apply, map_single]

end Ampliation

/-! ### Extension by zero -/

section ExtendByZero

variable {κ : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  [∀ i, SMul A (E i)] [∀ i, CStarModule A (E i)] {f : κ → ι}

private theorem piExtend_mem (hf : Function.Injective f) (x : hilbertSum A fun k ↦ E (f k)) :
    ((hf.piExtend x 0 : ∀ i, E i) : HilbertSumCarrier E) ∈ hilbertSum A E := by
  refine mem_hilbertSum_iff.mpr ((hf.summable_iff fun i hi ↦ ?_).mp ?_)
  · simp [hf.piExtend_apply_of_notMem _ _ hi]
  · simpa [Function.comp_def] using summable_inner_self x

private theorem inner_piExtend (hf : Function.Injective f) (x : hilbertSum A fun k ↦ E (f k))
    (y : hilbertSum A E) :
    ⟪(⟨_, piExtend_mem hf x⟩ : hilbertSum A E), y⟫_A =
      ⟪x, (⟨fun k ↦ y (f k), mem_hilbertSum_iff.mpr <| (summable_inner_self y).comp_injective hf⟩ :
        hilbertSum A fun k ↦ E (f k))⟫_A := by
  rw [inner_def, inner_def, ← hf.tsum_eq fun i hi ↦ ?_]
  · simp
  · by_contra h
    exact hi (by simp [hf.piExtend_apply_of_notMem _ _ h])

private theorem exists_extendByZero (hf : Function.Injective f) :
    ∃ V : AdjointableMap A (hilbertSum A fun k ↦ E (f k)) (hilbertSum A E),
      ∀ x, V x = ⟨_, piExtend_mem hf x⟩ := by
  -- Linearity is automatic for a map with an adjoint.
  let T : (hilbertSum A fun k ↦ E (f k)) →L[ℂ] hilbertSum A E :=
    (isAdjointPair_inner_iff.mpr
        (inner_piExtend hf)).toLinearMapCStarModule.mkContinuous 1 fun x ↦ by
      rw [one_mul, LinearMap.IsAdjointPair.toLinearMapCStarModule_apply]
      refine (CStarModule.norm_eq_of_inner_self_eq (A := A) ((inner_piExtend hf x _).trans ?_)).le
      exact congrArg _ (ext fun k ↦ by simp)
  obtain ⟨V, hV⟩ := (AdjointableMap.mem_range_toContinuousLinearMap_iff (A := A) (T := T)).mpr
    ⟨_, fun x y ↦ (congrArg (⟪·, y⟫_A) (by simp [T])).trans (inner_piExtend hf x y)⟩
  exact ⟨V, fun x ↦ (DFunLike.congr_fun hV x).trans (by simp [T])⟩

variable (A E) in
/-- **Extension by zero** along an injection `f : κ → ι` of index sets: the adjointable isometry
from the Hilbert direct sum of the modules `E (f k)` to that of the modules `E i` which puts `x k`
in the coordinate `f k` and `0` in the coordinates outside the range of `f`. Its adjoint is
restriction along `f` (`TauCeti.hilbertSum.adjoint_extendByZero_apply`). -/
noncomputable def extendByZero (hf : Function.Injective f) :
    AdjointableMap A (hilbertSum A fun k ↦ E (f k)) (hilbertSum A E) :=
  (exists_extendByZero hf).choose

private theorem extendByZero_eq (hf : Function.Injective f) (x : hilbertSum A fun k ↦ E (f k)) :
    extendByZero A E hf x = ⟨_, piExtend_mem hf x⟩ :=
  (exists_extendByZero hf).choose_spec x

variable (hf : Function.Injective f)

/-- The coordinate of `extendByZero A E hf x` at `f k` is `x k`. -/
@[simp]
theorem extendByZero_apply (x : hilbertSum A fun k ↦ E (f k)) (k : κ) :
    extendByZero A E hf x (f k) = x k := by
  simp [extendByZero_eq]

/-- The coordinates of `extendByZero A E hf x` outside the range of `f` vanish. -/
theorem extendByZero_apply_of_notMem_range (x : hilbertSum A fun k ↦ E (f k)) {i : ι}
    (hi : i ∉ Set.range f) : extendByZero A E hf x i = 0 := by
  simp [extendByZero_eq, hf.piExtend_apply_of_notMem _ _ hi]

/-- The adjoint of extension by zero along `f` is restriction along `f`. -/
@[simp]
theorem adjoint_extendByZero_apply (y : hilbertSum A E) (k : κ) :
    (extendByZero A E hf).adjoint y k = y (f k) := by
  have h : (extendByZero A E hf).adjoint y = ⟨fun k ↦ y (f k), mem_hilbertSum_iff.mpr <|
      (summable_inner_self y).comp_injective hf⟩ := CStarModule.ext_inner_left (A := A) fun x ↦ by
    rw [AdjointableMap.adjoint_inner_right, extendByZero_eq, inner_piExtend hf]
  simp [h]

/-- Extension by zero is an isometry: its adjoint is a left inverse. -/
@[simp]
theorem adjoint_extendByZero_comp_extendByZero :
    (extendByZero A E hf).adjoint.comp (extendByZero A E hf) = .id A _ := by
  ext x
  simp

/-- Extension by zero maps the `k`-th summand to the summand with index `f k`. -/
@[simp]
theorem extendByZero_single [DecidableEq κ] [DecidableEq ι] (k : κ) (x : E (f k)) :
    extendByZero A E hf (single A (fun k ↦ E (f k)) k x) = single A E (f k) x := by
  ext i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨l, rfl⟩ := hi
    rcases eq_or_ne l k with rfl | hl
    · simp
    · simp [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne (hf.ne hl)]
  · have hik : i ≠ f k := fun h ↦ hi ⟨k, h.symm⟩
    simp [extendByZero_apply_of_notMem_range hf _ hi, Pi.single_eq_of_ne hik]

/-- The adjoint of extension by zero maps the summand with index `f k` to the `k`-th summand. -/
@[simp]
theorem adjoint_extendByZero_single [DecidableEq κ] [DecidableEq ι] (k : κ) (x : E (f k)) :
    (extendByZero A E hf).adjoint (single A E (f k) x) = single A (fun k ↦ E (f k)) k x := by
  rw [← extendByZero_single hf, ← AdjointableMap.comp_apply,
    adjoint_extendByZero_comp_extendByZero, AdjointableMap.id_apply]

/-- The adjoint of extension by zero vanishes on the summands with index outside the range of
`f`. -/
theorem adjoint_extendByZero_single_of_notMem_range [DecidableEq ι] {i : ι}
    (hi : i ∉ Set.range f) (x : E i) : (extendByZero A E hf).adjoint (single A E i x) = 0 := by
  ext k
  simp [Pi.single_eq_of_ne fun h : f k = i ↦ hi ⟨k, h⟩]

/-- The range of extension by zero is orthogonal to the summands with index outside the range of
`f`. -/
theorem adjoint_single_comp_extendByZero_of_notMem_range [DecidableEq ι] {i : ι}
    (hi : i ∉ Set.range f) : (single A E i).adjoint.comp (extendByZero A E hf) = 0 := by
  ext x
  simp [extendByZero_apply_of_notMem_range hf x hi]

/-- Extensions by zero along maps with disjoint ranges have orthogonal ranges. -/
theorem adjoint_extendByZero_comp_extendByZero_of_disjoint {μ : Type*} {g : μ → ι}
    (hg : Function.Injective g) (h : Disjoint (Set.range f) (Set.range g)) :
    (extendByZero A E hf).adjoint.comp (extendByZero A E hg) = 0 := by
  ext x k
  simp [extendByZero_apply_of_notMem_range hg x (h.notMem_of_mem_left ⟨k, rfl⟩)]

end ExtendByZero

/-! ### The shift -/

section Shift

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
  [∀ n, SMul A (E n)] [∀ n, CStarModule A (E n)]

variable (A E) in
/-- The shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)` of a Hilbert direct sum of a sequence of modules, as
an adjointable isometry: extension by zero along `n ↦ n + 1`. Its adjoint deletes the first
coordinate (`TauCeti.hilbertSum.adjoint_shift_apply`). -/
noncomputable def shift : AdjointableMap A (hilbertSum A fun n ↦ E (n + 1)) (hilbertSum A E) :=
  extendByZero A E (add_left_injective 1)

/-- The first coordinate of a shifted sequence is `0`. -/
@[simp]
theorem shift_apply_zero (x : hilbertSum A fun n ↦ E (n + 1)) : shift A E x 0 = 0 :=
  extendByZero_apply_of_notMem_range _ x (by simp)

/-- The coordinates of a shifted sequence after the first are those of the sequence. -/
@[simp]
theorem shift_apply_succ (x : hilbertSum A fun n ↦ E (n + 1)) (n : ℕ) :
    shift A E x (n + 1) = x n :=
  extendByZero_apply (add_left_injective 1) x n

/-- The shift maps the `n`-th summand to the summand with index `n + 1`. -/
@[simp]
theorem shift_single (n : ℕ) (x : E (n + 1)) :
    shift A E (single A (fun n ↦ E (n + 1)) n x) = single A E (n + 1) x :=
  extendByZero_single (add_left_injective 1) n x

/-- The adjoint of the shift deletes the first coordinate. -/
@[simp]
theorem adjoint_shift_apply (y : hilbertSum A E) (n : ℕ) :
    (shift A E).adjoint y n = y (n + 1) :=
  adjoint_extendByZero_apply (add_left_injective 1) y n

/-- The adjoint of the shift vanishes on the first summand. -/
@[simp]
theorem adjoint_shift_single_zero (x : E 0) : (shift A E).adjoint (single A E 0 x) = 0 :=
  adjoint_extendByZero_single_of_notMem_range _ (by simp) x

/-- The adjoint of the shift maps the summand with index `n + 1` to the `n`-th summand. -/
@[simp]
theorem adjoint_shift_single_succ (n : ℕ) (x : E (n + 1)) :
    (shift A E).adjoint (single A E (n + 1) x) = single A (fun n ↦ E (n + 1)) n x :=
  adjoint_extendByZero_single (add_left_injective 1) n x

/-- The shift is an isometry: its adjoint is a left inverse. -/
@[simp]
theorem adjoint_shift_comp_shift : (shift A E).adjoint.comp (shift A E) = .id A _ :=
  adjoint_extendByZero_comp_extendByZero (add_left_injective 1)

/-- The range of the shift is orthogonal to the first summand. -/
@[simp]
theorem adjoint_single_zero_comp_shift : (single A E 0).adjoint.comp (shift A E) = 0 :=
  adjoint_single_comp_extendByZero_of_notMem_range _ (by simp)

/-- The first summand and the range of the shift are complementary. -/
theorem single_comp_adjoint_add_shift_comp_adjoint :
    (single A E 0).comp (single A E 0).adjoint + (shift A E).comp (shift A E).adjoint =
      .id A (hilbertSum A E) := by
  refine AdjointableMap.ext fun x ↦ ext fun n ↦ ?_
  cases n <;> simp

end Shift

end TauCeti.hilbertSum
