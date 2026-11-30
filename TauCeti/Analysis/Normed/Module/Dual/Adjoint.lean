/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.Analysis.Normed.Operator.Banach
public import TauCeti.LinearAlgebra.Dual.Annihilator
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Basic

/-!
# Kernels and ranges of adjoints, and the closed-range theorem

The adjoint of a continuous linear map `T : E →L[𝕜] F` between topological modules over a
normed field is precomposition
`ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E`. Annihilators are
Mathlib's `Submodule.orthogonalBilin` for the canonical pairing `topDualPairing`: for `S ≤ E`,
`S.orthogonalBilin (topDualPairing 𝕜 E).flip` is the annihilator of `S` in the dual, and for
`G ≤ StrongDual 𝕜 E`, `G.orthogonalBilin (topDualPairing 𝕜 E)` is the preannihilator of `G`
in `E`.

This file proves the unconditional identities `ker T* = (range T)ᗮ`,
`range T* ≤ (ker T)ᗮ` and, when functionals separate points of `F`, `ker T = (range T*)_⊥`.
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

## Main declarations

* `ContinuousLinearMap.ker_precomp_eq_orthogonalBilin_range`: `ker T* = (range T)ᗮ`.
* `ContinuousLinearMap.injective_precomp_iff_denseRange`: `T*` is injective iff `T` has dense
  range.
* `ContinuousLinearMap.topologicalClosure_range_eq_orthogonalBilin_ker_precomp`: the closure of
  `range T` is the preannihilator of `ker T*` for a polynormable codomain over a field satisfying
  `IsRCLikeNormedField`.
* `ContinuousLinearMap.ker_eq_orthogonalBilin_range_precomp`: `ker T = (range T*)_⊥`.
* `ContinuousLinearMap.range_precomp_eq_orthogonalBilin_ker`: if `range T` is closed, then
  `range T* = (ker T)ᗮ`.
* `ContinuousLinearMap.surjective_of_norm_le_norm_comp`: a map whose adjoint is bounded below
  is surjective.
* `ContinuousLinearMap.isClosed_range_precomp_iff`: the closed-range theorem.
* `ContinuousLinearMap.bijective_precomp_iff`: a map is bijective iff its transpose is.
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
  simp only [LinearMap.mem_ker, Submodule.mem_orthogonalBilin, LinearMap.mem_range,
    LinearMap.flip_apply, topDualPairing_apply, forall_exists_index,
    forall_apply_eq_imp_iff, coe_coe, ContinuousLinearMap.ext_iff, precomp_apply, comp_apply,
    zero_apply]

/-- The range of the adjoint annihilates the kernel. -/
theorem range_precomp_le_orthogonalBilin_ker (T : E →L[𝕜] F) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range ≤
      T.ker.orthogonalBilin (topDualPairing 𝕜 E).flip := by
  rintro _ ⟨g, rfl⟩ x hx
  simp_all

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

/-- If `T` has dense range, then its transpose `precomp 𝕜 T` on strong duals is injective. -/
theorem injective_precomp_of_denseRange {T : E →L[𝕜] F} (hT : DenseRange T) :
    Injective (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :=
  fun f g hfg ↦ DFunLike.coe_injective <|
    hT.equalizer f.continuous g.continuous (funext fun x ↦ DFunLike.congr_fun hfg x)

end Algebraic

section HahnBanach

variable [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Closed-range theorem, range of the adjoint.** If a bounded operator between Banach
spaces has closed range, then the range of its adjoint is exactly the annihilator of its
kernel. -/
theorem range_precomp_eq_orthogonalBilin_ker (T : E →L[𝕜] F)
    (hT : IsClosed (T.range : Set F)) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range =
      T.ker.orthogonalBilin (topDualPairing 𝕜 E).flip := by
  refine le_antisymm T.range_precomp_le_orthogonalBilin_ker fun f hf ↦ ?_
  -- The open mapping theorem makes the functional induced on the range continuous.
  have : CompleteSpace T.range := hT.completeSpace_coe
  have hsurj : Surjective T.rangeRestrict := T.toLinearMap.surjective_rangeRestrict
  let g : T.range →ₗ[𝕜] 𝕜 := T.rangeRestrict.toLinearMap.liftOfSurjective hsurj
    ⟨f.toLinearMap, fun x hx ↦ hf x (by simpa using hx)⟩
  have hg (x : E) : g (T.rangeRestrict x) = f x :=
    LinearMap.equivOfSurjective_apply _ _
  let g' : StrongDual 𝕜 T.range :=
    { g with
      cont := (T.rangeRestrict.isQuotientMap hsurj).continuous_iff.mpr
        (f.continuous.congr fun x ↦ (hg x).symm) }
  -- Extend this functional from the range to the whole codomain by Hahn–Banach.
  obtain ⟨G, hG, -⟩ := exists_extension_norm_eq T.range g'
  refine ⟨G, ext fun x ↦ ?_⟩
  exact (hG (T.rangeRestrict x)).trans (hg x)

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

/-- For a polynormable codomain over a field satisfying `IsRCLikeNormedField`, the closure of
`T.range` is the preannihilator of the kernel of the transpose `precomp 𝕜 T`. Geometric
Hahn–Banach separates points outside the closure of the range from that closed subspace. -/
@[simp ←]
theorem topologicalClosure_range_eq_orthogonalBilin_ker_precomp
    [NormedField 𝕜] [IsRCLikeNormedField 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
    [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F] [ContinuousAdd F] [PolynormableSpace 𝕜 F]
    (T : E →L[𝕜] F) :
    T.range.topologicalClosure =
      (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).ker.orthogonalBilin
        (topDualPairing 𝕜 F) := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : Module ℝ F := .restrictScalars ℝ 𝕜 F
  let : IsScalarTower ℝ 𝕜 F := .restrictScalars ℝ 𝕜 F
  let : IsTopologicalAddGroup F := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  let : LocallyConvexSpace ℝ F := (PolynormableSpace.withSeminorms 𝕜 F).toLocallyConvexSpace
  rw [ker_precomp_eq_orthogonalBilin_range]
  refine le_antisymm (T.range.topologicalClosure_minimal ?_ ?_) ?_
  · simpa only [LinearMap.flip_flip] using
      T.range.le_orthogonalBilin_flip_orthogonalBilin (B := (topDualPairing 𝕜 F).flip)
  · exact Submodule.isClosed_orthogonalBilin (topDualPairing 𝕜 F) _ fun f _ ↦
      f.continuous.congr fun x ↦ (topDualPairing_apply f x).symm
  · intro x hx
    by_contra h
    obtain ⟨f, u, hfu, hux⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
      (T.range.topologicalClosure.restrictScalars ℝ).convex T.range.isClosed_topologicalClosure h
    have hf : f ∈ T.range.orthogonalBilin (topDualPairing 𝕜 F).flip := by
      simp only [Submodule.mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply]
      intro y hy
      by_contra hne
      have hlt := hfu _ (T.range.le_topologicalClosure
        (T.range.smul_mem (((u + 1 : ℝ) : 𝕜) / f y) hy))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, RCLike.ofReal_re] at hlt
      linarith
    have hfx : f x = 0 := Submodule.mem_orthogonalBilin.mp hx f hf
    have hu := hfu 0 T.range.topologicalClosure.zero_mem
    rw [map_zero, map_zero] at hu
    rw [hfx, map_zero] at hux
    exact (hu.trans hux).false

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
        simpa using DFunLike.congr_fun (LinearMap.mem_ker.1 hφ) x)
    ⟨fun φ ψ h ↦ Subtype.ext <| coe_injective <| congrArg Subtype.val h, fun ψ ↦ by
      have hψ : T.range ≤ LinearMap.ker (ψ : Dual 𝕜 F) := by
        rintro _ ⟨x, rfl⟩
        exact LinearMap.congr_fun (LinearMap.mem_ker.1 ψ.property) x
      -- `ψ` factors through the Hausdorff finite-dimensional quotient by the closed range.
      have : IsClosed (T.range : Set F) := hT
      have hcont : Continuous (ψ : Dual 𝕜 F) := by
        rw [← T.range.liftQ_mkQ (ψ : Dual 𝕜 F) hψ, LinearMap.coe_comp]
        exact (T.range.liftQ _ hψ).continuous_of_finiteDimensional.comp continuous_quot_mk
      exact ⟨⟨⟨ψ, hcont⟩, LinearMap.mem_ker.2 <| ContinuousLinearMap.ext fun x ↦ hψ ⟨x, rfl⟩⟩,
        rfl⟩⟩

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
