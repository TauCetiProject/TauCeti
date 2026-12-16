/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Normed.Operator.Banach
public import TauCeti.LinearAlgebra.Dual.Annihilator
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.LocallyConvex.Transpose
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.RingOpNorm.OpenMapping
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp

/-!
# Kernels and ranges of adjoints, and the closed-range theorem

The adjoint of a continuous linear map `T : E →L[𝕜] F` between topological modules over a
normed field is precomposition
`ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E`. Annihilators are
Mathlib's `Submodule.orthogonalBilin` for the canonical pairing `topDualPairing`: for `S ≤ E`,
`S.orthogonalBilin (topDualPairing 𝕜 E).flip` is the annihilator of `S` in the dual, and for
`G ≤ StrongDual 𝕜 E`, `G.orthogonalBilin (topDualPairing 𝕜 E)` is the preannihilator of `G`
in `E`.

This file proves `ker T* = (range T)ᗮ` and, when functionals separate points of `F`,
`ker T = (range T*)_⊥`. The transpose range identity for maps with closed range comes from
`TauCeti.Analysis.LocallyConvex.Transpose`.
For a bounded operator between Banach spaces it then proves the **closed-range theorem**:
`range T` is closed iff `range T*` is closed, in which case `range T* = (ker T)ᗮ`.
It also proves that a bounded map between Banach spaces is bijective iff its transpose is.

If `T` has closed range of finite codimension, every functional vanishing on `range T` is
continuous, so the kernel of the transpose agrees with the kernel of the algebraic dual map
`T^*` (`ContinuousLinearMap.kerPrecompEquivKerDualMap`); both are the dual of the cokernel of `T`.

The reverse implication only needs the domain to be complete. It goes through the criterion
that a map whose adjoint is bounded below is surjective: geometric Hahn–Banach shows that the
closure of the image of a ball contains a ball, and Banach's lemma
`ContinuousLinearMap.exists_preimage_norm_le_of_mem_closure` upgrades this to surjectivity.
Completeness of the domain cannot be dropped: the inclusion of finitely supported sequences
into `ℓ²` has dense proper range, while its adjoint is surjective.

Dually, a map that is bounded below has a surjective adjoint, with quantitative control: if
`‖x‖ ≤ K ‖T x‖`, the Hahn–Banach theorem extends `ψ (T x) = φ x` from the range of `T` to a
functional `ψ` with `‖ψ‖ ≤ K ‖φ‖`. Norming functionals give the converse, so `δ ‖x‖ ≤ ‖T x‖`
holds for all `x` exactly when the adjoint maps the closed unit ball of the dual of the codomain
onto a set containing the closed ball of radius `δ` in the dual of the domain. Neither space
needs to be complete.

## Main declarations

* `ContinuousLinearMap.ker_precomp_eq_orthogonalBilin_range`: `ker T* = (range T)ᗮ`.
* `ContinuousLinearMap.topologicalClosure_range_eq_orthogonalBilin_ker_precomp`: over real or
  complex scalars, the closure of `range T` in a polynormable codomain is `(ker T*)_⊥`.
* `ContinuousLinearMap.injective_precomp_iff_denseRange`: `T*` is injective iff `T` has dense
  range.
* `ContinuousLinearMap.ker_eq_orthogonalBilin_range_precomp`: `ker T = (range T*)_⊥`.
* `ContinuousLinearMap.exists_norm_le_mul_norm_precomp_of_isOpenMap`: the adjoint of an open
  continuous linear map is bounded below.
* `ContinuousLinearMap.surjective_of_norm_le_norm_comp`: a map whose adjoint is bounded below
  is surjective.
* `ContinuousLinearMap.exists_comp_eq_of_norm_le_mul_norm`: along a map that is bounded below,
  every functional lifts with control of its norm.
* `ContinuousLinearMap.surjective_precomp_of_norm_le_mul_norm`: a map that is bounded below has
  surjective adjoint.
* `ContinuousLinearMap.closedBall_subset_image_precomp_closedBall_iff`: a map is bounded below
  by `δ` iff its adjoint maps the dual unit ball onto a set containing the `δ`-ball.
* `ContinuousLinearMap.isClosed_range_precomp_iff`: the closed-range theorem.
* `ContinuousLinearMap.bijective_precomp_iff`: a map is bijective iff its transpose is.
* `ContinuousLinearMap.exists_pos_mul_norm_le_norm_flip_of_surjective`: a bounded bilinear form
  `B : E →L[𝕜] F⋆` on a Banach space that is onto `F⋆` satisfies the inf-sup condition.
* `ContinuousLinearMap.kerPrecompEquivKerDualMap`: for closed range of finite codimension, the
  kernel of the transpose is the kernel of the algebraic dual map.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., Theorems 4.12, 4.14 and 4.15.
-/

public section

open Function Metric Set Topology
open scoped NNReal

namespace ContinuousLinearMap

variable {𝕜 E F : Type*}

section Algebraic

variable [NormedField 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]

/-- The kernel of the adjoint is the annihilator of the range. -/
theorem ker_precomp_eq_orthogonalBilin_range (T : E →L[𝕜] F) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).ker =
      T.range.orthogonalBilin (topDualPairing 𝕜 F).flip := by
  ext g
  simp only [mem_ker_precomp_iff, Submodule.mem_orthogonalBilin, LinearMap.mem_range,
    LinearMap.flip_apply, topDualPairing_apply, forall_exists_index, forall_apply_eq_imp_iff,
    coe_coe]

/-- When continuous functionals separate the points of `F`, the kernel of a map is the
preannihilator of the range of its adjoint. -/
theorem ker_eq_orthogonalBilin_range_precomp [SeparatingDual 𝕜 F] (T : E →L[𝕜] F) :
    T.ker = (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range.orthogonalBilin
      (topDualPairing 𝕜 E) := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_orthogonalBilin, LinearMap.mem_range,
    topDualPairing_apply, forall_exists_index, forall_apply_eq_imp_iff,
    precomp_apply, comp_apply, coe_coe]
  exact SeparatingDual.eq_zero_iff_forall_dual_eq_zero (T x)

end Algebraic

/-- Over real or complex scalars, the closure of the range of `T` in a polynormable codomain
is the preannihilator of the kernel of its transpose `precomp 𝕜 T`. -/
theorem topologicalClosure_range_eq_orthogonalBilin_ker_precomp
    [NormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
    [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]
    [PolynormableSpace 𝕜 F] (T : E →L[𝕜] F) :
    @Submodule.topologicalClosure 𝕜 F _ _ _ _ _
      (PolynormableSpace.isTopologicalAddGroup 𝕜 F).toContinuousAdd T.range =
      (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).ker.orthogonalBilin
        (topDualPairing 𝕜 F) := by
  rw [T.ker_precomp_eq_orthogonalBilin_range]
  symm
  exact T.range.orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure

/-- The adjoint is bounded below if the induced map to the separated target is open. -/
theorem exists_norm_le_mul_norm_precomp_of_isOpenMap_separationQuotient
    [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (hT : IsOpenMap ((SeparationQuotient.mkCLM 𝕜 F).comp T)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ v : StrongDual 𝕜 F, ‖v‖ ≤ C * ‖T.precomp 𝕜 v‖ := by
  let Q := SeparationQuotient.mkCLM 𝕜 F
  obtain ⟨C, hC, hpre⟩ := (Q.comp T).toLinearMap.exists_preimage_norm_le_of_isOpenMap hT
  refine ⟨⟨C, hC.le⟩, hC, fun v ↦ ?_⟩
  refine v.opNorm_le_bound (mul_nonneg hC.le (norm_nonneg _)) fun y ↦ ?_
  obtain ⟨x, hxy, hx⟩ := hpre (Q y)
  have hsep : SeparationQuotient.mk (T x) = SeparationQuotient.mk y := by
    simpa only [Q, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      SeparationQuotient.mkCLM_apply] using hxy
  have heval : v (T x) = v y :=
    ((SeparationQuotient.mk_eq_mk.1 hsep).map v.continuous).eq
  have hx' : ‖x‖ ≤ C * ‖y‖ := by simpa [Q, SeparationQuotient.norm_mk] using hx
  calc ‖v y‖ = ‖T.precomp 𝕜 v x‖ := by
          rw [precomp_apply, comp_apply, heval]
    _ ≤ ‖T.precomp 𝕜 v‖ * ‖x‖ := (T.precomp 𝕜 v).le_opNorm x
    _ ≤ C * ‖T.precomp 𝕜 v‖ * ‖y‖ := by
      rw [mul_comm C, mul_assoc]
      exact mul_le_mul_of_nonneg_left hx' (norm_nonneg _)

/-- The adjoint of an open continuous linear map is bounded below. -/
theorem exists_norm_le_mul_norm_precomp_of_isOpenMap
    [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (hT : IsOpenMap T) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ v : StrongDual 𝕜 F, ‖v‖ ≤ C * ‖T.precomp 𝕜 v‖ :=
  T.exists_norm_le_mul_norm_precomp_of_isOpenMap_separationQuotient
    (SeparationQuotient.isOpenMap_mk.comp hT)

section HahnBanach

variable [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- If a bounded operator between Banach spaces has closed range, then so does its adjoint. -/
theorem isClosed_range_precomp_of_isClosed_range (T : E →L[𝕜] F)
    (hT : IsClosed (T.range : Set F)) :
    IsClosed ((precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range :
      Set (StrongDual 𝕜 E)) := by
  have h := ker_precomp_eq_orthogonalBilin_range (𝕜 := 𝕜) T.ker.subtypeL
  rw [Submodule.toLinearMap_subtypeL, Submodule.range_subtype] at h
  rw [T.range_precomp_eq_orthogonalBilin_ker hT, ← h]
  exact isClosed_ker _

end HahnBanach

section BoundedBelow

variable [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Lifting functionals along a map that is bounded below.** If `‖x‖ ≤ K * ‖T x‖` for all `x`,
then every continuous functional `φ` on `E` factors as `ψ ∘ T` through a continuous functional
`ψ` on `F` with `‖ψ‖ ≤ K * ‖φ‖`. Thus the adjoint `precomp 𝕜 T` is onto, and every functional
has a preimage of norm at most `K` times its own. -/
theorem exists_comp_eq_of_norm_le_mul_norm (T : E →L[𝕜] F) {K : ℝ≥0}
    (hT : ∀ x, ‖x‖ ≤ K * ‖T x‖) (φ : StrongDual 𝕜 E) :
    ∃ ψ : StrongDual 𝕜 F, ψ.comp T = φ ∧ ‖ψ‖ ≤ K * ‖φ‖ := by
  obtain ⟨ψ, hψ, hnorm⟩ := LinearMap.exists_comp_eq_of_norm_le (φ : E →ₗ[𝕜] 𝕜) (T : E →ₗ[𝕜] F)
    (by positivity : (0 : ℝ) ≤ K * ‖φ‖) fun x ↦
      calc ‖φ x‖ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
        _ ≤ ‖φ‖ * (K * ‖T x‖) := by gcongr; exact hT x
        _ = K * ‖φ‖ * ‖T x‖ := by ring
  exact ⟨ψ, ext fun x ↦ LinearMap.congr_fun hψ x, hnorm⟩

/-- A map that is bounded below, `‖x‖ ≤ K * ‖T x‖` for all `x`, has surjective adjoint. -/
theorem surjective_precomp_of_norm_le_mul_norm (T : E →L[𝕜] F) {K : ℝ≥0}
    (hT : ∀ x, ‖x‖ ≤ K * ‖T x‖) :
    Surjective (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) := fun φ ↦
  let ⟨ψ, hψ, _⟩ := T.exists_comp_eq_of_norm_le_mul_norm hT φ
  ⟨ψ, by rw [precomp_apply, hψ]⟩

end BoundedBelow

section RCLike

variable [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If the adjoint of `S` is bounded below with constant `K`, then every `y` lies in the closure
of the image of the closed ball of radius `K * ‖y‖`. -/
theorem mem_closure_image_closedBall_of_norm_le_norm_comp
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (S : E →L[𝕜] F) {K : ℝ≥0}
    (hK : ∀ g : StrongDual 𝕜 F, ‖g‖ ≤ K * ‖g.comp S‖) (y : F) :
    y ∈ closure (S '' closedBall 0 (K * ‖y‖)) := by
  set r : ℝ := K * ‖y‖ with hr_def
  have hr : 0 ≤ r := by positivity
  by_contra hy
  -- Separate `y` from the closed real-convex hull of the image of the ball.
  obtain ⟨f, u, hfK, hfy⟩ : ∃ (f : StrongDual 𝕜 F) (u : ℝ),
      (∀ a ∈ closure (S '' closedBall (0 : E) r), RCLike.re (f a) < u) ∧
        u < RCLike.re (f y) := by
    let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
    let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
    have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
    have : IsScalarTower ℝ 𝕜 F := .restrictScalars ℝ 𝕜 F
    have hconv : Convex ℝ (S '' closedBall (0 : E) r) :=
      (convex_closedBall 0 r).linear_image ((S : E →ₗ[𝕜] F).restrictScalars ℝ)
    exact RCLike.geometric_hahn_banach_closed_point hconv.closure isClosed_closure hy
  have hfS := (StrongDual.re_apply_add_mul_norm_le_iff (f := f.comp S) (x := 0) hr).2 fun x hx ↦
    (hfK _ (subset_closure ⟨x, hx, rfl⟩)).le
  rw [map_zero, map_zero, zero_add] at hfS
  have hfy' := (RCLike.re_le_norm (f y)).trans (f.le_opNorm y)
  have : ‖f‖ * ‖y‖ ≤ r * ‖f.comp S‖ :=
    calc ‖f‖ * ‖y‖ ≤ K * ‖f.comp S‖ * ‖y‖ := by gcongr; exact hK f
      _ = r * ‖f.comp S‖ := by rw [hr_def]; ring
  linarith

/-- A bounded operator on a complete seminormed space whose adjoint is bounded below is
surjective. -/
theorem surjective_of_norm_le_norm_comp [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (S : E →L[𝕜] F) {K : ℝ≥0}
    (hK : ∀ g : StrongDual 𝕜 F, ‖g‖ ≤ K * ‖g.comp S‖) : Surjective S := fun y ↦
  let ⟨x, hx, _⟩ := S.exists_preimage_norm_le_of_mem_closure
    (S.mem_closure_image_closedBall_of_norm_le_norm_comp hK) (lt_add_one _) y
  ⟨x, hx⟩

/-- **Lifting the dual ball along a map that is bounded below.** For real `δ`, the map `T`
satisfies `δ * ‖x‖ ≤ ‖T x‖` for all `x` if and only if its adjoint `precomp 𝕜 T` maps the closed
unit ball of the dual of `F` onto a set containing the closed ball of radius `δ` in the dual of
`E`. That is, every functional `φ` on `E` with `‖φ‖ ≤ δ` is `ψ ∘ T` for a functional `ψ` on `F`
with `‖ψ‖ ≤ 1`. -/
theorem closedBall_subset_image_precomp_closedBall_iff [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] (T : E →L[𝕜] F) (δ : ℝ) :
    closedBall (0 : StrongDual 𝕜 E) δ ⊆
        (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) '' closedBall 0 1 ↔
      ∀ x, δ * ‖x‖ ≤ ‖T x‖ := by
  constructor
  · intro h x
    rcases le_or_gt δ 0 with hδ | hδ
    · exact (mul_nonpos_of_nonpos_of_nonneg hδ (norm_nonneg x)).trans (norm_nonneg _)
    -- Lift `δ` times a norming functional of `x`.
    obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector'' 𝕜 x
    have hδφ : ‖(δ : 𝕜) • φ‖ ≤ δ := by
      simpa [norm_smul, abs_of_pos hδ] using mul_le_of_le_one_right hδ.le hφ
    obtain ⟨ψ, hψ, hψT⟩ := h (mem_closedBall_zero_iff.2 hδφ)
    rw [mem_closedBall_zero_iff] at hψ
    calc δ * ‖x‖ = ‖((δ : 𝕜) • φ) x‖ := by simp [hφx, abs_of_pos hδ]
      _ = ‖ψ (T x)‖ := by rw [← hψT, precomp_apply, comp_apply]
      _ ≤ ‖ψ‖ * ‖T x‖ := ψ.le_opNorm _
      _ ≤ ‖T x‖ := mul_le_of_le_one_left (norm_nonneg _) hψ
  · intro hT φ hφ
    rw [mem_closedBall_zero_iff] at hφ
    rcases le_or_gt δ 0 with hδ | hδ
    · refine ⟨0, mem_closedBall_self zero_le_one, ?_⟩
      ext x
      rw [map_zero, zero_apply, eq_comm, ← norm_le_zero_iff]
      exact (φ.le_opNorm x).trans (mul_nonpos_of_nonpos_of_nonneg (hφ.trans hδ) (norm_nonneg x))
    obtain ⟨ψ, hψ, hnorm⟩ := T.exists_comp_eq_of_norm_le_mul_norm
      (K := ⟨δ⁻¹, inv_nonneg.2 hδ.le⟩) (fun x ↦ (le_inv_mul_iff₀ hδ).2 (hT x)) φ
    refine ⟨ψ, mem_closedBall_zero_iff.2 ?_, by rw [precomp_apply, hψ]⟩
    calc ‖ψ‖ ≤ δ⁻¹ * ‖φ‖ := hnorm
      _ ≤ δ⁻¹ * δ := by gcongr
      _ = 1 := inv_mul_cancel₀ hδ.ne'

/-- **Closed-range theorem, reverse implication.** If the adjoint of a bounded operator on a
complete seminormed space has closed range, then the operator has closed range. The codomain
need not be complete. -/
theorem isClosed_range_of_isClosed_range_precomp [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F)
    (h : IsClosed ((precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range :
      Set (StrongDual 𝕜 E))) :
    IsClosed (T.range : Set F) := by
  let : NormedAddCommGroup (StrongDual 𝕜 E) := ContinuousLinearMap.normedAddCommGroup
  -- Corestrict `T` to the closure `Z` of its range; it suffices to show this is surjective.
  set Z := T.range.topologicalClosure
  have hmem : ∀ x, T x ∈ Z := fun x ↦ T.range.le_topologicalClosure ⟨x, rfl⟩
  let T₀ : E →L[𝕜] Z := T.codRestrict Z hmem
  have hT₀ : Z.subtypeL ∘ T₀ = T := funext (T.coe_codRestrict_apply Z hmem)
  have hdense : DenseRange T₀ := by
    refine Z.isEmbedding_subtypeL.isInducing.dense_iff.2 fun z ↦ ?_
    have hz : (z : F) ∈ closure (T.range : Set F) := by
      rw [← Submodule.topologicalClosure_coe]
      exact z.property
    rwa [← Set.range_comp, hT₀, ← coe_coe, ← LinearMap.coe_range]
  -- The adjoint of `T₀` is injective, and by Hahn–Banach it has the same range as that of `T`.
  let A : StrongDual 𝕜 Z →L[𝕜] StrongDual 𝕜 E := precomp 𝕜 T₀
  have hinj : Injective A := injective_precomp_of_denseRange hdense
  have hrange : Set.range A =
      ((precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range : Set (StrongDual 𝕜 E)) := by
    ext φ
    constructor
    · rintro ⟨ψ, rfl⟩
      obtain ⟨g, hg, -⟩ := exists_extension_norm_eq Z ψ
      exact ⟨g, ext fun x ↦ by simpa [A, T₀] using hg (T₀ x)⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g.comp Z.subtypeL, ext fun x ↦ by simp [A, T₀]⟩
  -- So the adjoint of `T₀` is bounded below, and `T₀` is surjective.
  obtain ⟨K, hK⟩ := A.antilipschitz_of_injective_of_isClosed_range hinj (hrange ▸ h)
  have hsurj : Surjective T₀ :=
    T₀.surjective_of_norm_le_norm_comp fun ψ ↦ by simpa [A] using A.bound_of_antilipschitz hK ψ
  have hZ : (T.range : Set F) = Z := by
    refine subset_antisymm T.range.le_topologicalClosure fun z hz ↦ ?_
    obtain ⟨x, hx⟩ := hsurj ⟨z, hz⟩
    exact ⟨x, by simpa [T₀] using congrArg Subtype.val hx⟩
  rw [hZ]
  exact T.range.isClosed_topologicalClosure

end RCLike

/-- Over `ℝ` or `ℂ`, the transpose `precomp 𝕜 T` on strong duals is injective if and only if `T`
has dense range. -/
@[simp]
theorem injective_precomp_iff_denseRange [RCLike 𝕜] [AddCommGroup E] [TopologicalSpace E]
    [Module 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    Injective (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) ↔ DenseRange T := by
  rw [← coe_coe, ← LinearMap.ker_eq_bot, ker_precomp_eq_orthogonalBilin_range,
    ← Submodule.dense_iff_orthogonalBilin_topDualPairing_flip_eq_bot, LinearMap.coe_range, coe_coe]
  rfl

section Complete

variable [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Closed-range theorem.** A bounded operator between Banach spaces has closed range if and
only if its adjoint has closed range. -/
theorem isClosed_range_precomp_iff [CompleteSpace F] (T : E →L[𝕜] F) :
    IsClosed ((precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range :
      Set (StrongDual 𝕜 E)) ↔ IsClosed (T.range : Set F) :=
  ⟨T.isClosed_range_of_isClosed_range_precomp, T.isClosed_range_precomp_of_isClosed_range⟩

/-- A bounded map between Banach spaces is bijective if and only if its Banach transpose
is bijective. The transpose here is precomposition on the continuous dual, not the Hilbert
adjoint. -/
@[simp]
theorem bijective_precomp_iff [CompleteSpace F] (T : E →L[𝕜] F) :
    Bijective (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) ↔ Bijective T := by
  constructor
  · intro hT
    refine ⟨fun x y hxy ↦ (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun f ↦ ?_, ?_⟩
    · obtain ⟨g, rfl⟩ := hT.2 f
      simp only [precomp_apply, comp_apply]
      exact congrArg g hxy
    · -- The open mapping theorem bounds the inverse transpose; Hahn–Banach then gives
      -- surjectivity of the original map on its complete domain.
      let A : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E := precomp 𝕜 T
      obtain ⟨K, hK⟩ := A.antilipschitz_of_injective_of_isClosed_range hT.1
        (by rw [hT.2.range_eq]; exact isClosed_univ)
      exact T.surjective_of_norm_le_norm_comp fun g ↦ A.bound_of_antilipschitz hK g
  · intro hT
    let e := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT.1)
      (LinearMap.range_eq_top.mpr hT.2)
    refine ⟨fun f g hfg ↦ ext fun y ↦ ?_, fun f ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hT.2 y
      exact DFunLike.congr_fun hfg x
    · exact ⟨f.comp e.symm.toContinuousLinearMap, ext fun x ↦ by simp [e]⟩

/-- **Inf-sup condition from surjectivity.** If a bounded bilinear form `B : E →L[𝕜] F⋆` on a
Banach space `E` is onto `F⋆`, then its transpose is bounded below: `β ‖q‖ ≤ ‖B.flip q‖` for some
`β > 0`. This is the converse of
`TauCeti.exists_apply_eq_and_mul_norm_le_of_mul_norm_le_norm_flip`, and needs no reflexivity. -/
theorem exists_pos_mul_norm_le_norm_flip_of_surjective
    (B : E →L[𝕜] StrongDual 𝕜 F) (hB : Surjective B) :
    ∃ β > 0, ∀ q, β * ‖q‖ ≤ ‖B.flip q‖ := by
  -- The open mapping theorem gives preimages `u` of `g` with `‖u‖ ≤ C ‖g‖`, and then
  -- `‖g q‖ = ‖B.flip q u‖ ≤ C ‖B.flip q‖ ‖g‖`.
  obtain ⟨C, hC, hpre⟩ := B.exists_preimage_norm_le hB
  refine ⟨C⁻¹, inv_pos.2 hC, fun q ↦ ?_⟩
  rw [inv_mul_le_iff₀ hC]
  refine NormedSpace.norm_le_dual_bound 𝕜 q (by positivity) fun g ↦ ?_
  obtain ⟨u, rfl, hu⟩ := hpre g
  calc ‖B u q‖ = ‖B.flip q u‖ := by rw [flip_apply]
    _ ≤ ‖B.flip q‖ * ‖u‖ := (B.flip q).le_opNorm u
    _ ≤ ‖B.flip q‖ * (C * ‖B u‖) := by gcongr
    _ = C * ‖B.flip q‖ * ‖B u‖ := by ring

end Complete

section FiniteCodimension

open Module

variable [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F]
  (T : E →L[𝕜] F) (hT : IsClosed (T.range : Set F)) [FiniteDimensional 𝕜 (F ⧸ T.range)]

/-- **The kernel of the transpose.** If `T` has closed range of finite codimension, every
functional vanishing on the range of `T` is continuous, so the inclusion of continuous functionals
into all functionals identifies the kernel of the transpose `T'` with the kernel of the algebraic
dual map `T^*`. Both are the dual of the cokernel of `T` (`LinearMap.kerDualMapEquiv`). -/
noncomputable def kerPrecompEquivKerDualMap :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).ker ≃ₗ[𝕜]
      LinearMap.ker (T : E →ₗ[𝕜] F).dualMap :=
  LinearEquiv.ofBijective
    ((coeLM 𝕜 : StrongDual 𝕜 F →ₗ[𝕜] Dual 𝕜 F).restrict fun φ hφ ↦
      LinearMap.mem_ker.2 <| LinearMap.ext fun x ↦ by
        simpa using mem_ker_precomp_iff.1 hφ x)
    ⟨fun φ ψ h ↦ Subtype.ext <| coe_injective <| congrArg Subtype.val h, fun ψ ↦ by
      have hψ : T.range ≤ LinearMap.ker (ψ : Dual 𝕜 F) := by
        rw [LinearMap.range_le_ker_iff, ← LinearMap.dualMap_apply']
        exact LinearMap.mem_ker.1 ψ.property
      -- `ψ` factors through the Hausdorff finite-dimensional quotient by the closed range.
      have : IsClosed (T.range : Set F) := hT
      have hcont : Continuous (ψ : Dual 𝕜 F) := by
        rw [← T.range.liftQ_mkQ (ψ : Dual 𝕜 F) hψ, LinearMap.coe_comp]
        exact (T.range.liftQ _ hψ).continuous_of_finiteDimensional.comp continuous_quot_mk
      refine ⟨⟨⟨ψ, hcont⟩, mem_ker_precomp_iff.2 fun x ↦ ?_⟩, rfl⟩
      simpa only [coe_mk', coe_coe] using
        LinearMap.mem_ker.1 (hψ (LinearMap.mem_range_self _ x))⟩

@[simp]
theorem coe_kerPrecompEquivKerDualMap_apply
    (φ : (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).ker) :
    (kerPrecompEquivKerDualMap T hT φ : Dual 𝕜 F) = (φ : StrongDual 𝕜 F) :=
  (rfl)

@[simp]
theorem coe_kerPrecompEquivKerDualMap_symm_apply (ψ : LinearMap.ker (T : E →ₗ[𝕜] F).dualMap) :
    (((kerPrecompEquivKerDualMap T hT).symm ψ : StrongDual 𝕜 F) : Dual 𝕜 F) = ψ := by
  rw [← coe_kerPrecompEquivKerDualMap_apply T hT, LinearEquiv.apply_symm_apply]

include hT in
/-- The kernel of the transpose has the dimension of the cokernel of `T`. -/
theorem finrank_ker_precomp_eq_finrank_quotient_range :
    finrank 𝕜 (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).ker =
      finrank 𝕜 (F ⧸ T.range) :=
  (kerPrecompEquivKerDualMap T hT).finrank_eq.trans
    (T : E →ₗ[𝕜] F).finrank_ker_dualMap_eq_finrank_quotient_range

end FiniteCodimension

end ContinuousLinearMap
