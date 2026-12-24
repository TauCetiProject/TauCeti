/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Splitting.Family
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.LinearAlgebra.LinearMap.Bordered
import TauCeti.LinearAlgebra.Prod

/-!
# Block borderings of a family of operators

Let `T x : E →L[𝕜] F` be a family of operators between normed spaces, and border each `T x` by a
fixed vector `c : F` and a fixed functional `ℓ : E →L[𝕜] 𝕜` to the block map
`(e, w) ↦ (T x e + w • c, ℓ e)` from `E × 𝕜` to `F × 𝕜`. The bordered family is continuous
wherever `T` is. When `T x₀` is an operator between Banach spaces with kernel the line through
`v` and range the kernel of a functional `φ`, and `ℓ v = 1` and `φ c = 1`, the block map of `T x₀`
is bijective (`LinearMap.bijective_coprod_smulRight_prod`), hence invertible by the open mapping
theorem, and so the block map of `T x` stays invertible for `x` near `x₀`. For a family of
Fredholm operators this is a kernel chart of the determinant line valid near `x₀`.

An operator `A : E → F` with a right inverse can also be bordered by constraints `ℓ : E → G` alone,
to `x ↦ (A x, ℓ x)`. When some `P : G → E` is nearly a right inverse of `ℓ` with values in the
kernel of `A`, this map has a right inverse whose norm is controlled by those of the right inverse
of `A`, of `ℓ` and of `P`, so uniformly along a family of operators with uniform bounds. When the
kernel of `A` has the dimension of `G`, such a right inverse is a two-sided inverse, and its
restriction to `F × 0` is the right inverse of `A` whose range is the kernel of `ℓ`.

## Main results

* `ContinuousAt.coprod_smulRight_prod`: the bordered family is continuous at `x₀` when `T` is.
* `ContinuousAt.eventually_isInvertible_coprod_smulRight_prod`: near an operator with
  one-dimensional kernel and cokernel, the block bordering is invertible.
* `ContinuousLinearMap.exists_rightInverse_prod_of_norm_comp_le`: a bounded right inverse of an
  operator bordered by constraints, from an approximate one of the constraints in the kernel.
* `ContinuousLinearMap.comp_prod_eq_id_of_finrank_ker_eq`: a right inverse of an operator bordered
  by as many constraints as its kernel has dimensions is a two-sided inverse.
* `ContinuousLinearMap.eventually_exists_inverse_prod_of_tendsto`: operators bordered by
  constraints along a filter are eventually invertible, with uniformly bounded inverses.
* `ContinuousLinearMap.comp_comp_inl_of_prod_comp_eq_id` and
  `ContinuousLinearMap.mem_range_comp_inl_iff`: an inverse of an operator bordered by constraints
  restricts to a right inverse of the operator, with range the kernel of the constraints.
-/

public section

open Filter Topology
open LinearMap (ker range)

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace X] {T : X → E →L[𝕜] F} {x₀ : X}

/-- **Continuity of a block bordering.** If `T` is continuous at `x₀`, then so is the block
bordering `x ↦ ((e, w) ↦ (T x e + w • c, ℓ e))` by a fixed vector `c` and functional `ℓ`. -/
theorem ContinuousAt.coprod_smulRight_prod (hT : ContinuousAt T x₀) (c : F)
    (ℓ : StrongDual 𝕜 E) :
    ContinuousAt (fun x ↦ ((T x).coprod ((ContinuousLinearMap.id 𝕜 𝕜).smulRight c)).prod
      (ℓ ∘L ContinuousLinearMap.fst 𝕜 E 𝕜)) x₀ :=
  (ContinuousLinearMap.prodL 𝕜).continuous.continuousAt.comp
    ((hT.continuousLinearMapCoprod
      (continuousAt_const (y := (ContinuousLinearMap.id 𝕜 𝕜).smulRight c))).prodMk
      (continuousAt_const (y := ℓ ∘L ContinuousLinearMap.fst 𝕜 E 𝕜)))

/-- **Bordered kernel charts near an operator with one-dimensional kernel and cokernel.** Let
`T x₀` be an operator between Banach spaces with kernel the line through `v` and range the kernel
of `φ`, and let `ℓ v = 1` and `φ c = 1`. For a family `T` continuous at `x₀`, the block bordering
`(e, w) ↦ (T x e + w • c, ℓ e)` is invertible for every `x` near `x₀`. -/
theorem ContinuousAt.eventually_isInvertible_coprod_smulRight_prod [CompleteSpace 𝕜]
    [CompleteSpace E] [CompleteSpace F] (hT : ContinuousAt T x₀) {v : E}
    (hker : ker (T x₀ : E →ₗ[𝕜] F) = 𝕜 ∙ v) {φ : StrongDual 𝕜 F}
    (hrange : range (T x₀ : E →ₗ[𝕜] F) = ker (φ : F →ₗ[𝕜] 𝕜)) {ℓ : StrongDual 𝕜 E}
    (hℓ : ℓ v = 1) {c : F} (hc : φ c = 1) :
    ∀ᶠ x in nhds x₀, (((T x).coprod ((ContinuousLinearMap.id 𝕜 𝕜).smulRight c)).prod
      (ℓ ∘L ContinuousLinearMap.fst 𝕜 E 𝕜)).IsInvertible := by
  obtain ⟨U, hU, hx₀, h⟩ := ContinuousLinearMap.exists_isOpen_isInvertible_prod
    (A := fun x ↦ (T x).coprod ((ContinuousLinearMap.id 𝕜 𝕜).smulRight c))
    (q := ℓ ∘L ContinuousLinearMap.fst 𝕜 E 𝕜) (hT.continuousLinearMapCoprod continuousAt_const)
    (ContinuousLinearMap.isInvertible_iff_bijective.2
      (LinearMap.bijective_coprod_smulRight_prod (φ := (φ : F →ₗ[𝕜] 𝕜)) hker hrange hℓ hc))
  exact Filter.eventually_of_mem (hU.mem_nhds hx₀) h

namespace ContinuousLinearMap

/-- **Right inverses of an operator with constraints.** Let `Q` be a bounded linear right inverse
of `A : E → F`, and let `ℓ : E → G` be constraints. Suppose that `P : G → E` is nearly a right
inverse of `ℓ` with values in the kernel of `A`: `‖A ∘ P‖ ≤ δ` and `‖ℓ ∘ P - id‖ ≤ δ`. If
`‖Q‖ ≤ C`, `‖ℓ‖ ≤ L`, `‖P‖ ≤ m` and `δ (1 + L C) ≤ 1 / 2`, then `x ↦ (A x, ℓ x)` has a bounded
linear right inverse of norm at most `2 (C + m (1 + L C))`. Its restriction to `F × 0` is a right
inverse of `A` with range in the kernel of `ℓ`. -/
theorem exists_rightInverse_prod_of_norm_comp_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] [CompleteSpace F] [CompleteSpace G] {A : E →L[𝕜] F} {ℓ : E →L[𝕜] G}
    {Q : F →L[𝕜] E} (hQ : A.comp Q = ContinuousLinearMap.id 𝕜 F) {P : G →L[𝕜] E} {C L m δ : ℝ}
    (hQC : ‖Q‖ ≤ C) (hℓ : ‖ℓ‖ ≤ L) (hP : ‖P‖ ≤ m) (hAP : ‖A.comp P‖ ≤ δ)
    (hℓP : ‖ℓ.comp P - ContinuousLinearMap.id 𝕜 G‖ ≤ δ) (hδ : δ * (1 + L * C) ≤ 1 / 2) :
    ∃ S : F × G →L[𝕜] E, (A.prod ℓ).comp S = ContinuousLinearMap.id 𝕜 (F × G) ∧
      ‖S‖ ≤ 2 * (C + m * (1 + L * C)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hQC
  have hL : 0 ≤ L := (norm_nonneg _).trans hℓ
  have hm : 0 ≤ m := (norm_nonneg _).trans hP
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hAP
  -- `c - ℓ (Q y)` is what remains of the constraint `c` after solving `A x = y` by `Q`.
  have hres (z : F × G) : ‖z.2 - ℓ (Q z.1)‖ ≤ (1 + L * C) * ‖z‖ := by
    have h₁ : ‖ℓ (Q z.1)‖ ≤ L * (C * ‖z‖) :=
      ℓ.le_of_opNorm_le_of_le hℓ (Q.le_of_opNorm_le_of_le hQC (_root_.norm_fst_le z))
    linarith [norm_sub_le z.2 (ℓ (Q z.1)), _root_.norm_snd_le z]
  set S₀ : F × G →L[𝕜] E := Q.comp (fst 𝕜 F G) + P.comp (snd 𝕜 F G - ℓ.comp (Q.comp (fst 𝕜 F G)))
  have hS₀ (z : F × G) : S₀ z = Q z.1 + P (z.2 - ℓ (Q z.1)) := rfl
  obtain ⟨S, hS, hSn⟩ := (A.prod ℓ).exists_rightInverse_of_norm_comp_sub_id_le_half S₀ (by
    refine (opNorm_le_bound _ (by positivity) fun z ↦ ?_).trans hδ
    have e : ((A.prod ℓ).comp S₀ - ContinuousLinearMap.id 𝕜 (F × G)) z =
        (A.comp P (z.2 - ℓ (Q z.1)),
          (ℓ.comp P - ContinuousLinearMap.id 𝕜 G) (z.2 - ℓ (Q z.1))) := by
      have h : A (Q z.1) = z.1 := congrArg (fun T ↦ T z.1) hQ
      refine Prod.ext ?_ ?_
      · simp [hS₀, h]
      · simp only [sub_apply, comp_apply, prod_apply, id_apply, Prod.snd_sub, hS₀]
        rw [map_add]
        abel
    rw [e, mul_assoc]
    exact norm_prod_le_iff.2 ⟨(A.comp P).le_of_opNorm_le_of_le hAP (hres z),
      (ℓ.comp P - ContinuousLinearMap.id 𝕜 G).le_of_opNorm_le_of_le hℓP (hres z)⟩)
  refine ⟨S, hS, hSn.trans (mul_le_mul_of_nonneg_left
    (opNorm_le_bound _ (by positivity) fun z ↦ ?_) zero_le_two)⟩
  rw [hS₀, add_mul, mul_assoc m]
  exact (norm_add_le _ _).trans (add_le_add (Q.le_of_opNorm_le_of_le hQC (_root_.norm_fst_le z))
    (P.le_of_opNorm_le_of_le hP (hres z)))

section Inverse

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **As many constraints as the kernel has dimensions.** If the kernel of `D : E → F` is
finite-dimensional, of the same dimension as `G`, then a right inverse of `x ↦ (D x, ℓ x)`, for
constraints `ℓ : E → G`, is a two-sided inverse. -/
theorem comp_prod_eq_id_of_finrank_ker_eq [FiniteDimensional 𝕜 G] {D : E →L[𝕜] F}
    [FiniteDimensional 𝕜 (ker (D : E →ₗ[𝕜] F))] {ℓ : E →L[𝕜] G}
    (hD : Module.finrank 𝕜 (ker (D : E →ₗ[𝕜] F)) = Module.finrank 𝕜 G) {S : F × G →L[𝕜] E}
    (hS : (D.prod ℓ).comp S = ContinuousLinearMap.id 𝕜 _) :
    S.comp (D.prod ℓ) = ContinuousLinearMap.id 𝕜 _ := by
  have hr : Function.RightInverse S (D.prod ℓ) := fun y ↦ DFunLike.congr_fun hS y
  have hs : Function.Surjective ((D : E →ₗ[𝕜] F).prod (ℓ : E →ₗ[𝕜] G)) := hr.surjective
  have hb := LinearMap.surjective_prod_iff.1 hs
  have hi : Function.Injective ((D : E →ₗ[𝕜] F).prod (ℓ : E →ₗ[𝕜] G)) :=
    (LinearMap.bijective_prod_iff.2
      ⟨hb.1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hD).2 hb.2, hb.2⟩).1
  exact ContinuousLinearMap.ext fun e ↦ hi (hr (D.prod ℓ e))

/-- **Uniform invertibility of operators bordered by constraints.** Let `D i : E → F` be operators
between Banach spaces with uniformly bounded right inverses, whose kernels have the finite
dimension of `G`, and let `ℓ i : E → G` be uniformly bounded constraints. Suppose that uniformly
bounded `P i : G → E` are asymptotically right inverses of `ℓ i` with values in the kernel of
`D i`: `‖D i ∘ P i‖ → 0` and `‖ℓ i ∘ P i - id‖ → 0`. Then `x ↦ (D i x, ℓ i x)` is eventually
invertible, with uniformly bounded inverses. -/
theorem eventually_exists_inverse_prod_of_tendsto {ι : Type*} {l : Filter ι} [CompleteSpace F]
    [CompleteSpace G] [FiniteDimensional 𝕜 G] {D : ι → E →L[𝕜] F} {ℓ : ι → E →L[𝕜] G}
    {P : ι → G →L[𝕜] E} {C L m : ℝ}
    (hD : ∀ᶠ i in l, ∃ Q : F →L[𝕜] E, (D i).comp Q = ContinuousLinearMap.id 𝕜 _ ∧ ‖Q‖ ≤ C)
    (hker : ∀ᶠ i in l, FiniteDimensional 𝕜 (ker (D i : E →ₗ[𝕜] F)) ∧
      Module.finrank 𝕜 (ker (D i : E →ₗ[𝕜] F)) = Module.finrank 𝕜 G)
    (hℓ : ∀ᶠ i in l, ‖ℓ i‖ ≤ L) (hP : ∀ᶠ i in l, ‖P i‖ ≤ m)
    (hDP : Tendsto (fun i ↦ ‖(D i).comp (P i)‖) l (𝓝 0))
    (hℓP : Tendsto (fun i ↦ ‖(ℓ i).comp (P i) - ContinuousLinearMap.id 𝕜 G‖) l (𝓝 0)) :
    ∀ᶠ i in l, ∃ S : F × G →L[𝕜] E,
      ((D i).prod (ℓ i)).comp S = ContinuousLinearMap.id 𝕜 _ ∧
        S.comp ((D i).prod (ℓ i)) = ContinuousLinearMap.id 𝕜 _ ∧
        ‖S‖ ≤ 2 * (C + m * (1 + L * C)) := by
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, δ * (1 + L * C) ≤ 1 / 2 := by
    have h : Tendsto (fun δ ↦ δ * (1 + L * C)) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_mul_const (1 + L * C)).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδ, hδ0⟩ :=
      ((h.eventually_le_const one_half_pos).and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ0, hδ⟩
  filter_upwards [hD, hker, hℓ, hP, hDP.eventually_le_const hδ0, hℓP.eventually_le_const hδ0]
    with i ⟨Q, hQ, hQC⟩ ⟨_, hk⟩ hℓi hPi hDPi hℓPi
  obtain ⟨S, hS, hSn⟩ := exists_rightInverse_prod_of_norm_comp_le hQ hQC hℓi hPi hDPi hℓPi hδ
  exact ⟨S, hS, comp_prod_eq_id_of_finrank_ker_eq hk hS, hSn⟩

/-- A right inverse `S` of `x ↦ (D x, ℓ x)` restricts to the right inverse `y ↦ S (y, 0)` of
`D`. -/
theorem comp_comp_inl_of_prod_comp_eq_id {D : E →L[𝕜] F} {ℓ : E →L[𝕜] G} {S : F × G →L[𝕜] E}
    (hS : (D.prod ℓ).comp S = ContinuousLinearMap.id 𝕜 _) :
    D.comp (S.comp (inl 𝕜 F G)) = ContinuousLinearMap.id 𝕜 _ :=
  ContinuousLinearMap.ext fun y ↦ congrArg Prod.fst (DFunLike.congr_fun hS (y, 0))

/-- The restriction `y ↦ S (y, 0)` of a two-sided inverse `S` of `x ↦ (D x, ℓ x)` has the kernel
of `ℓ` as its range. -/
theorem mem_range_comp_inl_iff {D : E →L[𝕜] F} {ℓ : E →L[𝕜] G} {S : F × G →L[𝕜] E}
    (hS : (D.prod ℓ).comp S = ContinuousLinearMap.id 𝕜 _)
    (hS' : S.comp (D.prod ℓ) = ContinuousLinearMap.id 𝕜 _) {e : E} :
    e ∈ Set.range (S.comp (inl 𝕜 F G)) ↔ ℓ e = 0 := by
  refine ⟨?_, fun he ↦ ⟨D e, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact congrArg Prod.snd (DFunLike.congr_fun hS (y, 0))
  · have h : S (D e, ℓ e) = e := DFunLike.congr_fun hS' e
    rwa [he] at h

end Inverse

end ContinuousLinearMap
