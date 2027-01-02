/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.MapCLM
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Adjoints of direct sums of operators on Hilbert sums

For Hilbert spaces `E i`, the space `lp E 2` is their Hilbert direct sum, with inner product
`⟪x, y⟫ = ∑' i, ⟪x i, y i⟫`. A uniformly bounded family `T i : E i →L[𝕜] F i` of operators between
Hilbert spaces has the direct sum `⊕ T i = lp.mapCLM 2 T hK hTK : lp E 2 →L[𝕜] lp F 2`, whose
coordinate, algebraic and norm laws are in `TauCeti.Analysis.Normed.Lp.MapCLM`.

This file proves that the adjoint of a direct sum is the direct sum of the adjoints,
`(⊕ T i)† = ⊕ (T i)†`. Together with the additive and multiplicative laws, this makes
`T ↦ ⊕ T i` compatible with the star operation on bounded operators, so that direct sums of
star representations are star representations; in particular `⊕ T i` is self-adjoint exactly when
every summand is. For the ampliation `lp.ampliation ι 2 T` of a single operator this reads
`(⊕ T)† = ⊕ T†`, and its matrix coefficients are the sums `∑' i, ⟪η i, T (ξ i)⟫`.

## Main results

* `lp.orthogonalFamily_single`, `lp.orthogonalFamily_single_linearIsometry`,
  `lp.isHilbertSum_single`, `lp.isHilbertSum_single_linearIsometryEquiv`: `lp E 2` is a Hilbert sum
  of the summands `E i` along the coordinate isometries `lp.singleLI 𝕜 E 2 i`, with identity
  synthesis map and equivalence.
* `IsHilbertSum.completeSpace`: the summands of a Hilbert sum are complete.
* `IsHilbertSum.topologicalClosure_iSup_range_eq_top`: the algebraic sum of the summands of a
  Hilbert sum is dense, and `IsHilbertSum.topologicalClosure_iSup_eq_top`, the case of subspaces.
* `lp.adjoint_mapCLM`: `(⊕ T i)† = ⊕ (T i)†`.
* `lp.star_mapCLM`: the same identity for families of endomorphisms, stated with `star`.
* `lp.isSelfAdjoint_mapCLM_iff`: `⊕ T i` is self-adjoint iff every `T i` is.
* `lp.adjoint_singleContinuousLinearMap`: the adjoint of the inclusion of a summand is
  the evaluation at its coordinate.
* `lp.inner_eq_sum_of_forall_notMem`: the inner product with a finitely supported element is a
  finite sum.
* `lp.inner_ampliation_apply`, `lp.adjoint_ampliation`: matrix coefficients and adjoints of
  ampliations.
* `lp.ampliationStarAlgHom`: the ampliation as a star algebra homomorphism.
* `lp.exists_inner_ampliation_apply_eq_sum`: a finite sum of matrix coefficients of ampliations
  to `ℓ²(ℕ, ·)` is a single matrix coefficient of the ampliation.
* `lp.summable_inner_prod`, `lp.inner_eq_tsum_prod`: summability and product-sum formula for inner
  products in iterated `ℓ²` Hilbert sums.
* `IsHilbertSum.collectedHilbertBasis`: Hilbert bases of the summands of a Hilbert sum combine to a
  Hilbert basis of the sum.

## References

* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer GTM 96, 1990, §II.1.
-/

public section

open scoped ENNReal InnerProduct InnerProductSpace lp

/-- The summands of a Hilbert sum are complete. -/
theorem IsHilbertSum.completeSpace {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace 𝕜 (E i)] {V : ∀ i, E i →ₗᵢ[𝕜] H} (h : IsHilbertSum 𝕜 E V) (i : ι) :
    CompleteSpace (E i) := by
  classical
  let e := h.linearIsometryEquiv
  -- The `i`-th coordinate is a continuous left inverse of `V i`.
  have hinv (x : E i) : lp.evalCLM 𝕜 E 2 i (e (V i x)) = x := by
    rw [← h.linearIsometryEquiv_symm_apply_single, e.apply_symm_apply]
    simp
  have hcl : IsClosed (Set.range (V i)) :=
    Function.LeftInverse.isClosed_range (f := fun y ↦ lp.evalCLM 𝕜 E 2 i (e y)) hinv
      ((lp.evalCLM 𝕜 E 2 i).continuous.comp e.continuous) (V i).continuous
  exact (V i).isometry.isUniformInducing.completeSpace hcl.isComplete

/-- The algebraic sum of the summands of a Hilbert sum is dense. -/
theorem IsHilbertSum.topologicalClosure_iSup_range_eq_top {ι 𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)] {V : ∀ i, E i →ₗᵢ[𝕜] H}
    (h : IsHilbertSum 𝕜 E V) :
    (⨆ i, LinearMap.range (V i).toLinearMap).topologicalClosure = ⊤ := by
  have := h.completeSpace
  rw [← h.OrthogonalFamily.range_linearIsometry, LinearMap.range_eq_top]
  exact h.surjective_isometry

/-- If a Hilbert space is the Hilbert sum of a family of subspaces, then the algebraic sum of the
subspaces is dense. -/
theorem IsHilbertSum.topologicalClosure_iSup_eq_top {ι 𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {V : ι → Submodule 𝕜 H}
    (h : IsHilbertSum 𝕜 (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ) :
    (⨆ i, V i).topologicalClosure = ⊤ := by
  simpa using h.topologicalClosure_iSup_range_eq_top

namespace lp

section HilbertSum

variable {ι 𝕜 : Type*} [RCLike 𝕜] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]

/-- The single-coordinate isometries `lp.singleLI 𝕜 E 2 i` form an orthogonal family in `lp E 2`. -/
theorem orthogonalFamily_single [DecidableEq ι] :
    OrthogonalFamily 𝕜 E (fun i ↦ lp.singleLI 𝕜 E 2 i) := by
  intro i j hij x y
  simp [lp.inner_single_left, lp.single_apply_ne 2 j y hij]

/-- The synthesis isometry associated with `lp.orthogonalFamily_single` is the identity on
`lp E 2`. -/
@[simp]
theorem orthogonalFamily_single_linearIsometry [∀ i, CompleteSpace (E i)] [DecidableEq ι] :
    (orthogonalFamily_single (𝕜 := 𝕜) (E := E)).linearIsometry = LinearIsometry.id :=
  LinearIsometry.ext fun x ↦
    ((orthogonalFamily_single (𝕜 := 𝕜) (E := E)).hasSum_linearIsometry x).unique
      (by simpa [lp.singleLI_apply] using lp.hasSum_single (by norm_num) x)

/-- `lp E 2` is a Hilbert sum of the family `E` along the coordinate isometries
`lp.singleLI 𝕜 E 2 i`. -/
theorem isHilbertSum_single [∀ i, CompleteSpace (E i)] [DecidableEq ι] :
    IsHilbertSum 𝕜 E (fun i ↦ lp.singleLI 𝕜 E 2 i) :=
  IsHilbertSum.ofSurjective orthogonalFamily_single fun x ↦
    ⟨x, by simp [orthogonalFamily_single_linearIsometry]⟩

/-- The canonical equivalence associated with `lp.isHilbertSum_single` is the identity on
`lp E 2`. -/
@[simp]
theorem isHilbertSum_single_linearIsometryEquiv [∀ i, CompleteSpace (E i)] [DecidableEq ι] :
    (isHilbertSum_single (𝕜 := 𝕜) (E := E)).linearIsometryEquiv =
      LinearIsometryEquiv.refl 𝕜 (lp E 2) := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  rw [LinearIsometryEquiv.coe_refl, id_eq, ← LinearIsometryEquiv.eq_symm_apply,
    IsHilbertSum.linearIsometryEquiv_symm_apply,
    ← (orthogonalFamily_single (𝕜 := 𝕜) (E := E)).linearIsometry_apply,
    orthogonalFamily_single_linearIsometry, LinearIsometry.id_apply]

end HilbertSum

variable {ι 𝕜 : Type*} [RCLike 𝕜] {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)] [∀ i, CompleteSpace (F i)]

/-- **Adjoint of a direct sum.** The adjoint of the direct sum `⊕ T i` on the Hilbert sums is the
direct sum of the adjoints, `(⊕ T i)† = ⊕ (T i)†`. -/
theorem adjoint_mapCLM (T : ∀ i, E i →L[𝕜] F i) {K L : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) (hL : 0 ≤ L) (hTL : ∀ i, ‖(T i)†‖ ≤ L) :
    (mapCLM 2 T hK hTK)† = mapCLM 2 (fun i ↦ (T i)†) hL hTL := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  simp [lp.inner_eq_tsum, ContinuousLinearMap.adjoint_inner_left]

/-- The adjoint of the inclusion of the `i`-th summand is the evaluation at the `i`-th
coordinate. -/
@[simp]
theorem adjoint_singleContinuousLinearMap [DecidableEq ι] (i : ι) :
    (singleContinuousLinearMap 𝕜 E 2 i)† = evalCLM 𝕜 E 2 i :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ by simp [lp.inner_single_right]).symm

/-- **Star of a direct sum.** For families of endomorphisms, `star (⊕ T i) = ⊕ star (T i)`. -/
theorem star_mapCLM (T : ∀ i, E i →L[𝕜] E i) {K L : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) (hL : 0 ≤ L) (hTL : ∀ i, ‖star (T i)‖ ≤ L) :
    star (mapCLM 2 T hK hTK) = mapCLM 2 (fun i ↦ star (T i)) hL hTL := by
  simp only [ContinuousLinearMap.star_eq_adjoint] at hTL ⊢
  exact adjoint_mapCLM T hK hTK hL hTL

/-- A direct sum of endomorphisms is self-adjoint exactly when every summand is. -/
theorem isSelfAdjoint_mapCLM_iff (T : ∀ i, E i →L[𝕜] E i) {K : ℝ} (hK : 0 ≤ K)
    (hTK : ∀ i, ‖T i‖ ≤ K) :
    IsSelfAdjoint (mapCLM 2 T hK hTK) ↔ ∀ i, IsSelfAdjoint (T i) := by
  have hTK' : ∀ i, ‖star (T i)‖ ≤ K := fun i ↦ (norm_star (T i)).trans_le (hTK i)
  simp only [isSelfAdjoint_iff, star_mapCLM T hK hTK hK hTK', mapCLM_inj, funext_iff]

section FiniteSum

variable {ι 𝕜 : Type*} [RCLike 𝕜] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace 𝕜 (G i)]

/-- If `x ∈ ℓ²` vanishes outside a finite set `s`, then `⟪x, y⟫` is the finite sum
`∑ i ∈ s, ⟪x i, y i⟫`. -/
theorem inner_eq_sum_of_forall_notMem {s : Finset ι} {x : lp G 2} (hx : ∀ i ∉ s, x i = 0)
    (y : lp G 2) : ⟪x, y⟫_𝕜 = ∑ i ∈ s, ⟪x i, y i⟫_𝕜 := by
  rw [lp.inner_eq_tsum]
  exact tsum_eq_sum fun i hi ↦ by rw [hx i hi, inner_zero_left]

end FiniteSum

section Ampliation

variable {ι 𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [InnerProductSpace 𝕜 Y]

section Coefficients

variable [NormedSpace 𝕜 X]

/-- The matrix coefficients of an ampliation are the sums of the matrix coefficients of the
operator over the coordinates. -/
theorem inner_ampliation_apply (T : X →L[𝕜] Y) (x : ℓ²(ι, X)) (y : ℓ²(ι, Y)) :
    ⟪y, ampliation ι 2 T x⟫_𝕜 = ∑' i, ⟪y i, T (x i)⟫_𝕜 := by
  simp [lp.inner_eq_tsum]

/-- **Finite sums of ampliation coefficients.** A finite sum of matrix coefficients of ampliations
to `ℓ²(ℕ, ·)` is a single such coefficient, simultaneously for all operators: interleaving the
vectors turns `∑ i ∈ s, ⟪η i, (⊕ T) (ξ i)⟫` into `⟪η', (⊕ T) ξ'⟫`. -/
theorem exists_inner_ampliation_apply_eq_sum {κ : Type*} (s : Finset κ) (ξ : κ → ℓ²(ℕ, X))
    (η : κ → ℓ²(ℕ, Y)) : ∃ (ξ' : ℓ²(ℕ, X)) (η' : ℓ²(ℕ, Y)), ∀ T : X →L[𝕜] Y,
      ⟪η', ampliation ℕ 2 T ξ'⟫_𝕜 = ∑ i ∈ s, ⟪η i, ampliation ℕ 2 T (ξ i)⟫_𝕜 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, fun T ↦ by simp⟩
  | insert i s hi ih =>
    obtain ⟨ξ', η', h⟩ := ih
    -- interleave the new pair with the pair representing the sum over `s`
    refine ⟨⟨_, (lp.memℓp (ξ i)).interleave (lp.memℓp ξ')⟩,
      ⟨_, (lp.memℓp (η i)).interleave (lp.memℓp η')⟩, fun T ↦ ?_⟩
    rw [Finset.sum_insert hi, ← h]
    refine (lp.hasSum_inner _ _).unique (HasSum.even_add_odd ?_ ?_)
    · simpa using lp.hasSum_inner (η i) (ampliation ℕ 2 T (ξ i))
    · have hk (k : ℕ) : (2 * k + 1) / 2 = k := by omega
      simpa [hk] using lp.hasSum_inner η' (ampliation ℕ 2 T ξ')

end Coefficients

variable [InnerProductSpace 𝕜 X] [CompleteSpace X] [CompleteSpace Y]

/-- **Adjoint of an ampliation.** `(⊕ T)† = ⊕ T†`. -/
@[simp]
theorem adjoint_ampliation (T : X →L[𝕜] Y) : (ampliation ι 2 T)† = ampliation ι 2 (T†) := by
  rw [ampliation_eq_mapCLM, ampliation_eq_mapCLM]
  exact adjoint_mapCLM (fun _ ↦ T) (norm_nonneg T) (fun _ ↦ le_rfl) (norm_nonneg (T†))
    fun _ ↦ le_rfl

/-- **Star of an ampliation.** `star (⊕ T) = ⊕ star T`. -/
@[simp]
theorem star_ampliation (T : X →L[𝕜] X) : star (ampliation ι 2 T) = ampliation ι 2 (star T) := by
  simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_ampliation]

variable (ι 𝕜 X) in
/-- The ampliation `T ↦ ⊕_{i : ι} T` of bounded endomorphisms of a Hilbert space to `ℓ²(ι, X)`,
bundled as a star algebra homomorphism. -/
noncomputable def ampliationStarAlgHom :
    (X →L[𝕜] X) →⋆ₐ[𝕜] (ℓ²(ι, X) →L[𝕜] ℓ²(ι, X)) where
  toFun := ampliation ι 2
  map_one' := ampliation_one
  map_mul' := ampliation_mul
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]
  map_star' T := (star_ampliation T).symm

@[simp]
theorem coe_ampliationStarAlgHom :
    ⇑(ampliationStarAlgHom ι 𝕜 X) = ampliation ι 2 :=
  (rfl)

theorem ampliationStarAlgHom_apply (T : X →L[𝕜] X) :
    ampliationStarAlgHom ι 𝕜 X T = ampliation ι 2 T :=
  (rfl)

end Ampliation

section Iterated
variable {ι₁ ι₂ 𝕜 : Type*} [RCLike 𝕜] {G : ι₁ → ι₂ → Type*}
  [∀ i j, NormedAddCommGroup (G i j)] [∀ i j, InnerProductSpace 𝕜 (G i j)]

/-- For `f, g` in an iterated `ℓ²` Hilbert sum, `⟪f p.1 p.2, g p.1 p.2⟫` is summable over
`ι₁ × ι₂`. -/
theorem summable_inner_prod (f g : lp (fun i ↦ lp (G i) 2) 2) :
    Summable fun p : ι₁ × ι₂ ↦ ⟪f p.1 p.2, g p.1 p.2⟫_𝕜 :=
  lp.summable_inner (G := fun p : ι₁ × ι₂ ↦ G p.1 p.2)
    ⟨fun p ↦ f p.1 p.2, lp.memℓp_prod f⟩ ⟨fun p ↦ g p.1 p.2, lp.memℓp_prod g⟩

/-- The inner product on an iterated `ℓ²` Hilbert sum is the sum over `ι₁ × ι₂`. -/
theorem inner_eq_tsum_prod (f g : lp (fun i ↦ lp (G i) 2) 2) :
    ⟪f, g⟫_𝕜 = ∑' p : ι₁ × ι₂, ⟪f p.1 p.2, g p.1 p.2⟫_𝕜 :=
  ((summable_inner_prod (𝕜 := 𝕜) f g).tsum_prod' fun i ↦ lp.summable_inner (f i) (g i)).symm
end Iterated

end lp

namespace IsHilbertSum

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
  [∀ i, InnerProductSpace 𝕜 (F i)] {V : ∀ i, F i →ₗᵢ[𝕜] E}

/-- A vector orthogonal to every summand of a Hilbert sum is zero. -/
theorem eq_zero_of_forall_inner_eq_zero (hV : IsHilbertSum 𝕜 F V) {x : E}
    (hx : ∀ i y, ⟪V i y, x⟫_𝕜 = 0) : x = 0 := by
  obtain ⟨w, hw⟩ := hV.surjective_isometry x
  have h := (hV.OrthogonalFamily.hasSum_linearIsometry w).mapL (innerSL 𝕜 x)
  simp only [hw, innerSL_apply_apply, inner_eq_zero_symm.1 (hx _ _)] at h
  exact inner_self_eq_zero.1 (h.unique hasSum_zero)

variable {κ : ι → Type*}

/-- Hilbert bases of the summands of a Hilbert sum, taken together, form a Hilbert basis of the
sum. -/
noncomputable def collectedHilbertBasis (hV : IsHilbertSum 𝕜 F V)
    (b : ∀ i, HilbertBasis (κ i) 𝕜 (F i)) : HilbertBasis (Σ i, κ i) 𝕜 E :=
  .mkOfOrthogonalEqBot (v := fun p : Σ i, κ i ↦ V p.1 (b p.1 p.2))
    (hV.OrthogonalFamily.orthonormal_sigma_orthonormal fun i ↦ (b i).orthonormal) <| by
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦ hV.eq_zero_of_forall_inner_eq_zero fun i y ↦ ?_
    have h : (innerSL 𝕜 x).comp (V i).toContinuousLinearMap = 0 :=
      (b i).ext_continuousLinearMap fun j ↦ by
        simpa [inner_eq_zero_symm] using hx _ (Submodule.subset_span ⟨⟨i, j⟩, rfl⟩)
    simpa [inner_eq_zero_symm] using DFunLike.congr_fun h y

/-- The vectors of the combined basis are the images of the basis vectors of the summands. -/
@[simp]
theorem collectedHilbertBasis_apply (hV : IsHilbertSum 𝕜 F V)
    (b : ∀ i, HilbertBasis (κ i) 𝕜 (F i)) (p : Σ i, κ i) :
    hV.collectedHilbertBasis b p = V p.1 (b p.1 p.2) := by
  rw [collectedHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end IsHilbertSum
