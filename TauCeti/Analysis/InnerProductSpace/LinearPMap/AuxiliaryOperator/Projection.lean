/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AuxiliaryOperator.Basic
public import TauCeti.LinearAlgebra.LinearPMap.Comap
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.Normed.Operator.Dense.Range

/-!
# The auxiliary operator of an antisymmetric operator composed with a projection

Let `A` be a partially defined antisymmetric operator on a Hilbert space `H`, let `P` be the
orthogonal projection onto a subspace `K`, and let `B` be the auxiliary operator
(`LinearPMap.IsAuxiliaryOperator`) of `A ∘ P`. This file proves the bounds on `B` that enter the
hypocoercivity theorem of Dolbeault, Mouhot and Schmeiser for a generator with antisymmetric part
`A` and with a symmetric part that is coercive only on the orthogonal complement of `K`.

The composite `A ∘ P`, with domain `{x | P x ∈ D(A)}`, is the pullback `A.comap P LinearMap.id`
(`LinearPMap.comap`); it is closed when `A` is (`LinearPMap.IsClosed.comap`). Antisymmetry of `A` is
the statement `A.IsFormalAdjoint (-A)`. Unbounded operators are evaluated through their graphs:
`(x, y) ∈ A.graph` says that `x` lies in the domain of `A` and `A x = y`.

## Main results

* `LinearPMap.mul_norm_sq_starProjection_le`: a lower bound `Λ ‖P x‖² ≤ ‖A P x‖²` extends from a
  subspace on which `1 - P A² P` has dense range to every `x` with `P x` in the domain of `A`.

The others are in the namespace `LinearPMap.IsAuxiliaryOperator`.

* `apply_mem_of_comap_starProjection`: `B` takes values in `K`.
* `mem_graph_comap_starProjection_iff`, `inner_add_inner_of_comap_starProjection`: `A ∘ P` and `A`
  agree at `B h`, and the variational identity of `B` on the graph of `A`. These, and the previous
  one, hold for every operator `A` from `H` to an inner product space, without antisymmetry.
* `norm_apply_le_norm_sub_starProjection`, `norm_le_norm_sub_starProjection`: if `P A P = 0` on a
  dense set, then `‖B h‖ ≤ ‖h - P h‖ / 2` and `‖A (B h)‖ ≤ ‖h - P h‖` for every `h`.
* `apply_eq_smul_apply`, `norm_apply_le_of_starProjection_eq_smul`: if `P A y = c • P A x`, then
  `B y = c • B x`, and `‖B y‖ ≤ ‖c‖ / 2 * ‖x - P x‖` when also `P A P x = 0`. This is the criterion
  for the bound on `B S`, for an operator `S` with `P A S = c • P A`.
* `norm_apply_le_mul_of_dense`: the criterion for the bound `‖B (A v)‖ ≤ c ‖v‖`, from an estimate of
  `A² P x` by `x - P A² P x`.
* `le_re_inner_apply_starProjection`: macroscopic coercivity,
  `Λ / (1 + Λ) ‖P x‖² ≤ re ⟪B (A P x), P x⟫`.

## References

* J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations conserving
  mass*, Trans. Amer. Math. Soc. 367 (2015), 3807–3828, Lemma 1.
* M. Grothaus, P. Stilgenbauer, *Hypocoercivity for Kolmogorov backward evolution equations and
  applications*, J. Funct. Anal. 267 (2014), 3515–3556, Lemmas 2.4, 2.12 and 2.14,
  Corollary 2.13 and Proposition 2.15.
-/

public section

open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {K : Submodule 𝕜 H} [K.HasOrthogonalProjection]

/-- The graph of `A ∘ P`. -/
private theorem mem_graph_comap_starProjection {A : H →ₗ.[𝕜] F} {x : H} {y : F} :
    (x, y) ∈ (A.comap (K.starProjection : H →ₗ[𝕜] H) LinearMap.id).graph ↔
      (K.starProjection x, y) ∈ A.graph :=
  mem_graph_comap_iff Function.injective_id

/-- For `A` antisymmetric, `(P A y, y)` is orthogonal to the graph of `A ∘ P`. -/
private theorem inner_starProjection_add_inner {A : H →ₗ.[𝕜] H} (hA : A.IsFormalAdjoint (-A))
    {x y y' z' : H} (hx : (K.starProjection x, y) ∈ A.graph) (hz : (y', z') ∈ A.graph) :
    ⟪x, K.starProjection z'⟫_𝕜 + ⟪y, y'⟫_𝕜 = 0 := by
  rw [← K.inner_starProjection_left_eq_right, hA.inner_eq_neg_of_mem_graph hx hz, add_neg_cancel]

/-- **Macroscopic coercivity extends from a core.** Let `A` be antisymmetric and let `D` be a
subspace such that the vectors `x - P A² P x`, for `x ∈ D` with `P x` and `A P x` in the domain of
`A`, are dense. If `Λ ‖P x‖² ≤ ‖A P x‖²` for these `x`, then this holds for every `x` with `P x` in
the domain of `A`. Neither the closedness of `A` nor a sign of `Λ` is needed. -/
theorem mul_norm_sq_starProjection_le [CompleteSpace H] {A : H →ₗ.[𝕜] H}
    (hA : A.IsFormalAdjoint (-A)) {D : Submodule 𝕜 H}
    (hD : Dense {w | ∃ x ∈ D, ∃ y z, (K.starProjection x, y) ∈ A.graph ∧ (y, z) ∈ A.graph ∧
      w = x - K.starProjection z}) {Λ : ℝ}
    (hΛ : ∀ x ∈ D, ∀ y ∈ A.domain, (K.starProjection x, y) ∈ A.graph →
      Λ * ‖K.starProjection x‖ ^ 2 ≤ ‖y‖ ^ 2) {x y : H} (hx : (K.starProjection x, y) ∈ A.graph) :
    Λ * ‖K.starProjection x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  -- In the Hilbert sum `H ⊕ H`, project `(x, y)` onto the closure of the subspace `M` of the pairs
  -- `(a, A P a)` with `a ∈ D` and `A P a` in the domain of `A`.
  let M : Submodule 𝕜 (WithLp 2 (H × H)) :=
    ((A.comap (K.starProjection : H →ₗ[𝕜] H) LinearMap.id).graph ⊓ D.prod A.domain).comap
      (WithLp.linearEquiv 2 𝕜 (H × H)).toLinearMap
  have hM {w : WithLp 2 (H × H)} : w ∈ M ↔
      (K.starProjection w.fst, w.snd) ∈ A.graph ∧ w.fst ∈ D ∧ w.snd ∈ A.domain := by
    simp [M, mem_graph_comap_iff (c := LinearMap.id) Function.injective_id, -mem_graph_iff]
  let a : WithLp 2 (H × H) := WithLp.toLp 2 (x, y)
  let q := M.topologicalClosure.starProjection a
  have hq : q ∈ _root_.closure (M : Set (WithLp 2 (H × H))) :=
    M.topologicalClosure.starProjection_apply_mem a
  have hqa (w) (hw : w ∈ M) : ⟪x - q.fst, w.fst⟫_𝕜 + ⟪y - q.snd, w.snd⟫_𝕜 = 0 := by
    have h := M.topologicalClosure.starProjection_inner_eq_zero a w (M.le_topologicalClosure hw)
    rwa [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_fst,
      WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd] at h
  -- By antisymmetry, `⟪b, P A y'⟫ + ⟪c, y'⟫ = 0` for `(b, c)` in the closure of the graph.
  have hanti : ∀ y' z', (y', z') ∈ A.graph →
      ⟪q.fst, K.starProjection z'⟫_𝕜 + ⟪q.snd, y'⟫_𝕜 = 0 := by
    intro y' z' hz
    refine closure_minimal (s := (M : Set (WithLp 2 (H × H))))
      (t := {w | ⟪w.fst, K.starProjection z'⟫_𝕜 + ⟪w.snd, y'⟫_𝕜 = 0}) (fun w hw ↦ ?_)
      (isClosed_eq (by fun_prop) continuous_const) hq
    exact inner_starProjection_add_inner hA (hM.1 hw).1 hz
  -- Hence the first component of `(x, y)` is unchanged by the projection.
  have hfst : q.fst = x := by
    refine (sub_eq_zero.1 (hD.eq_zero_of_inner_left 𝕜 ?_)).symm
    rintro _ ⟨x', hx', y', z', hy, hz, rfl⟩
    have h1 : ⟪x - q.fst, x'⟫_𝕜 + ⟪y - q.snd, y'⟫_𝕜 = 0 := by
      simpa only [WithLp.toLp_fst, WithLp.toLp_snd] using
        hqa (WithLp.toLp 2 (x', y')) (hM.2 ⟨hy, hx', mem_domain_of_mem_graph hz⟩)
    have h2 := inner_starProjection_add_inner hA hx hz
    have h3 := hanti y' z' hz
    rw [inner_sub_left, inner_sub_left] at h1
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    linear_combination h1 - h2 + h3
  have hcl : Λ * ‖K.starProjection q.fst‖ ^ 2 ≤ ‖q.snd‖ ^ 2 :=
    closure_minimal (s := (M : Set (WithLp 2 (H × H))))
      (t := {w | Λ * ‖K.starProjection w.fst‖ ^ 2 ≤ ‖w.snd‖ ^ 2})
      (fun w hw ↦ hΛ w.fst (hM.1 hw).2.1 w.snd (hM.1 hw).2.2 (hM.1 hw).1)
      (isClosed_le (by fun_prop) (by fun_prop)) hq
  -- The projection does not increase the norm, so it does not increase that of the second one.
  have hnorm : ‖q‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    gcongr
    exact M.topologicalClosure.norm_starProjection_apply_le a
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, hfst] at hnorm
  rw [hfst] at hcl
  exact hcl.trans (le_of_add_le_add_left hnorm)

namespace IsAuxiliaryOperator

section Comap

variable {A : H →ₗ.[𝕜] F} {B : F →L[𝕜] H}
  (hB : (A.comap (K.starProjection : H →ₗ[𝕜] H) LinearMap.id).IsAuxiliaryOperator B)

include hB

/-- The auxiliary operator of `A ∘ P` takes values in the range `K` of the projection `P`. -/
theorem apply_mem_of_comap_starProjection (h : F) : B h ∈ K := by
  rw [← K.orthogonal_orthogonal]
  refine Submodule.orthogonal_le (fun g hg ↦ ?_) (hB.apply_mem_orthogonal_ker h)
  rw [ker_comap Function.injective_id, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    K.starProjection_apply_eq_zero_iff.2 hg]
  exact zero_mem _

/-- A point `(B h, y)` lies on the graph of `A ∘ P` exactly when it lies on the graph of `A`, for
the auxiliary operator `B` of `A ∘ P`. -/
theorem mem_graph_comap_starProjection_iff {h y : F} :
    (B h, y) ∈ (A.comap (K.starProjection : H →ₗ[𝕜] H) LinearMap.id).graph ↔
      (B h, y) ∈ A.graph := by
  rw [mem_graph_comap_starProjection,
    K.starProjection_eq_self_iff.2 (hB.apply_mem_of_comap_starProjection h)]

/-- The auxiliary operator of `A ∘ P` takes values in the domain of `A`. -/
theorem apply_mem_domain_of_comap_starProjection (h : F) : B h ∈ A.domain :=
  mem_domain_of_mem_graph <| hB.mem_graph_comap_starProjection_iff.1 <|
    mem_graph _ ⟨B h, hB.apply_mem_domain h⟩

/-- The variational identity of the auxiliary operator `B` of `A ∘ P`, on the graph of `A`:
`⟪B h, g⟫ + ⟪A (B h), A (P g)⟫ = ⟪h, A (P g)⟫` whenever `P g` lies in the domain of `A`. -/
theorem inner_add_inner_of_comap_starProjection {h y z : F} {g : H}
    (hy : (B h, y) ∈ A.graph) (hz : (K.starProjection g, z) ∈ A.graph) :
    ⟪B h, g⟫_𝕜 + ⟪y, z⟫_𝕜 = ⟪h, z⟫_𝕜 :=
  hB.inner_add_inner (hB.mem_graph_comap_starProjection_iff.2 hy)
    (mem_graph_comap_starProjection.2 hz)

end Comap

variable {A : H →ₗ.[𝕜] H} {B : H →L[𝕜] H}
  (hB : (A.comap (K.starProjection : H →ₗ[𝕜] H) LinearMap.id).IsAuxiliaryOperator B)

include hB

/-! ### Bounds by the distance to the range of the projection -/

/-- **First criterion.** For `A` antisymmetric and `x`, `y` in its domain with
`P A y = c • P A x`, the auxiliary operator `B` of `A ∘ P` satisfies `B y = c • B x`. For an
operator `S` with `P A S x = c • P A x` this gives `B (S x) = c • B x`. -/
theorem apply_eq_smul_apply (hA : A.IsFormalAdjoint (-A)) {x w y z : H} {c : 𝕜}
    (hx : (x, w) ∈ A.graph) (hy : (y, z) ∈ A.graph)
    (hc : K.starProjection z = c • K.starProjection w) : B y = c • B x := by
  rw [← sub_eq_zero, ← _root_.map_smul, ← _root_.map_sub, hB.apply_eq_zero_iff]
  intro g u hu
  have hd := A.graph.sub_mem hy (A.graph.smul_mem c hx)
  have h0 := hA.inner_eq_neg_of_mem_graph hd (mem_graph_comap_starProjection.1 hu)
  rw [← K.inner_starProjection_left_eq_right] at h0
  simpa [hc] using h0.symm

/-- If `P x` lies in the domain of `A` and `P A P x = 0`, then `B (P x) = 0` for the auxiliary
operator `B` of `A ∘ P`. -/
theorem apply_starProjection_eq_zero (hA : A.IsFormalAdjoint (-A)) {x y : H}
    (hx : (K.starProjection x, y) ∈ A.graph) (hy : K.starProjection y = 0) :
    B (K.starProjection x) = 0 := by
  simpa using hB.apply_eq_smul_apply hA (c := 0) hx hx (by simpa using hy)

/-- If `P x` lies in the domain of `A` and `P A P x = 0`, then `‖B x‖ ≤ ‖x - P x‖ / 2` for the
auxiliary operator `B` of `A ∘ P`. -/
theorem norm_apply_le_of_starProjection_eq_zero (hA : A.IsFormalAdjoint (-A)) {x y : H}
    (hx : (K.starProjection x, y) ∈ A.graph) (hy : K.starProjection y = 0) :
    ‖B x‖ ≤ ‖x - K.starProjection x‖ / 2 := by
  simpa [hB.apply_starProjection_eq_zero hA hx hy] using
    hB.norm_apply_le (x - K.starProjection x)

/-- **First criterion, as a bound.** Let `A` be antisymmetric, let `x` and `P x` lie in its domain
with `P A P x = 0`, and let `y` in its domain satisfy `P A y = c • P A x`. Then
`‖B y‖ ≤ ‖c‖ / 2 * ‖x - P x‖` for the auxiliary operator `B` of `A ∘ P`. It is applied to
`y = S x`, for an operator `S` with `P A S x = c • P A x`. -/
theorem norm_apply_le_of_starProjection_eq_smul (hA : A.IsFormalAdjoint (-A)) {x v w y z : H}
    {c : 𝕜} (hPx : (K.starProjection x, v) ∈ A.graph) (hv : K.starProjection v = 0)
    (hx : (x, w) ∈ A.graph) (hy : (y, z) ∈ A.graph)
    (hc : K.starProjection z = c • K.starProjection w) :
    ‖B y‖ ≤ ‖c‖ / 2 * ‖x - K.starProjection x‖ := by
  rw [hB.apply_eq_smul_apply hA hx hy hc, norm_smul, div_mul_eq_mul_div, mul_div_assoc]
  gcongr
  exact hB.norm_apply_le_of_starProjection_eq_zero hA hPx hv

section Dense

variable {D : Set H} (hA : A.IsFormalAdjoint (-A)) (hD : Dense D)
  (hPAP : ∀ x ∈ D, ∃ y, (K.starProjection x, y) ∈ A.graph ∧ K.starProjection y = 0)

include hA hD hPAP

/-- If `P A P = 0` on a dense set, then the auxiliary operator of `A ∘ P` only depends on the
component orthogonal to `K`: `B (h - P h) = B h`. -/
theorem apply_sub_starProjection (h : H) : B (h - K.starProjection h) = B h := by
  have h0 : B ∘L K.starProjection = 0 := by
    refine ContinuousLinearMap.ext_on (hD.mono Submodule.subset_span) fun x hx ↦ ?_
    obtain ⟨y, hy, hy0⟩ := hPAP x hx
    exact hB.apply_starProjection_eq_zero hA hy hy0
  have h1 : B (K.starProjection h) = 0 := by simpa using DFunLike.congr_fun h0 h
  rw [_root_.map_sub, h1, sub_zero]

/-- If `P A P = 0` on a dense set, then `‖B h‖ ≤ ‖h - P h‖ / 2` for every `h`, where `B` is the
auxiliary operator of `A ∘ P`. -/
theorem norm_apply_le_norm_sub_starProjection (h : H) :
    ‖B h‖ ≤ ‖h - K.starProjection h‖ / 2 := by
  simpa only [hB.apply_sub_starProjection hA hD hPAP] using
    hB.norm_apply_le (h - K.starProjection h)

/-- If `P A P = 0` on a dense set, then `‖A (B h)‖ ≤ ‖h - P h‖` for every `h`, where `B` is the
auxiliary operator of `A ∘ P`. -/
theorem norm_le_norm_sub_starProjection {h y : H} (hy : (B h, y) ∈ A.graph) :
    ‖y‖ ≤ ‖h - K.starProjection h‖ := by
  refine hB.norm_le_of_mem_graph ?_
  rw [hB.apply_sub_starProjection hA hD hPAP]
  exact hB.mem_graph_comap_starProjection_iff.2 hy

end Dense

/-! ### The criterion through `1 - P A² P` -/

/-- For `A` antisymmetric and `P x`, `A P x` in its domain, the auxiliary operator `B` of `A ∘ P`
satisfies `⟪B h, x - P A² P x⟫ = ⟪h, A P x⟫` for every `h`. -/
theorem inner_apply_sub_starProjection (hA : A.IsFormalAdjoint (-A)) (h : H) {x y z : H}
    (hy : (K.starProjection x, y) ∈ A.graph) (hz : (y, z) ∈ A.graph) :
    ⟪B h, x - K.starProjection z⟫_𝕜 = ⟪h, y⟫_𝕜 := by
  have hu := A.mem_graph ⟨B h, hB.apply_mem_domain_of_comap_starProjection h⟩
  rw [inner_sub_right, ← K.inner_starProjection_left_eq_right,
    K.starProjection_eq_self_iff.2 (hB.apply_mem_of_comap_starProjection h),
    ← hB.inner_add_inner_of_comap_starProjection hu hy, hA.inner_eq_neg_of_mem_graph hu hz,
    sub_eq_add_neg]

/-- **Second criterion.** Let `A` be antisymmetric, and suppose that the vectors `x - P A² P x`,
for `x ∈ D` with `P x` and `A P x` in the domain of `A`, are dense and satisfy
`‖A² P x‖ ≤ c ‖x - P A² P x‖`. Then `‖B (A v)‖ ≤ c ‖v‖` for every `v` in the domain of `A`, where
`B` is the auxiliary operator of `A ∘ P`. If `x` and `P x` lie in the domain of `A`, this applies to
`v = x - P x` and bounds `B A (1 - P) x`. -/
theorem norm_apply_le_mul_of_dense (hA : A.IsFormalAdjoint (-A)) {D : Set H}
    (hD : Dense {w | ∃ x ∈ D, ∃ y z, (K.starProjection x, y) ∈ A.graph ∧ (y, z) ∈ A.graph ∧
      w = x - K.starProjection z}) {c : ℝ}
    (hc : ∀ x ∈ D, ∀ y z, (K.starProjection x, y) ∈ A.graph → (y, z) ∈ A.graph →
      ‖z‖ ≤ c * ‖x - K.starProjection z‖) {v u : H} (hv : (v, u) ∈ A.graph) :
    ‖B u‖ ≤ c * ‖v‖ := by
  -- A nonzero vector of the dense set shows that `c` is nonnegative.
  have h0 : 0 ≤ c * ‖v‖ := by
    obtain rfl | hv0 := eq_or_ne v 0
    · simp
    · obtain ⟨_, hw, x, hx, y, z, hy, hz, rfl⟩ :=
        hD.inter_open_nonempty {0}ᶜ isOpen_compl_singleton ⟨v, hv0⟩
      exact mul_nonneg (nonneg_of_mul_nonneg_left ((norm_nonneg z).trans (hc x hx y z hy hz))
        (norm_pos_iff.2 hw)) (norm_nonneg v)
  -- It suffices to prove `|⟪B u, w⟫| ≤ c ‖v‖ ‖w‖` for `w` in the dense set.
  rw [← innerSL_apply_norm (𝕜 := 𝕜) (B u)]
  refine (innerSL 𝕜 (B u)).opNorm_le_of_denseRange hD.denseRange_subtypeVal h0 ?_
  rintro ⟨_, x, hx, y, z, hy, hz, rfl⟩
  rw [innerSL_apply_apply, hB.inner_apply_sub_starProjection hA u hy hz,
    hA.inner_eq_neg_of_mem_graph hv hz, norm_neg]
  calc ‖⟪v, z⟫_𝕜‖ ≤ ‖v‖ * ‖z‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (c * ‖x - K.starProjection z‖) := by gcongr; exact hc x hx y z hy hz
    _ = c * ‖v‖ * ‖x - K.starProjection z‖ := by ring

/-- **Macroscopic coercivity.** Under the hypotheses of
`LinearPMap.mul_norm_sq_starProjection_le` and for `0 ≤ Λ`, the auxiliary operator `B` of `A ∘ P`
satisfies `Λ / (1 + Λ) ‖P x‖² ≤ re ⟪B (A P x), P x⟫` for every `x` with `P x` in the domain of
`A`. -/
theorem le_re_inner_apply_starProjection [CompleteSpace H]
    (hA : A.IsFormalAdjoint (-A)) {D : Submodule 𝕜 H}
    (hD : Dense {w | ∃ x ∈ D, ∃ y z, (K.starProjection x, y) ∈ A.graph ∧ (y, z) ∈ A.graph ∧
      w = x - K.starProjection z}) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ x ∈ D, ∀ y ∈ A.domain, (K.starProjection x, y) ∈ A.graph →
      Λ * ‖K.starProjection x‖ ^ 2 ≤ ‖y‖ ^ 2) {x y : H} (hx : (K.starProjection x, y) ∈ A.graph) :
    Λ / (1 + Λ) * ‖K.starProjection x‖ ^ 2 ≤ RCLike.re ⟪B y, K.starProjection x⟫_𝕜 := by
  set p := K.starProjection x
  have hu := A.mem_graph ⟨B y, hB.apply_mem_domain_of_comap_starProjection y⟩
  set u := A ⟨B y, hB.apply_mem_domain_of_comap_starProjection y⟩
  -- `v = P x - B (A P x)` is the point of `K` representing `g ↦ ⟪P x, g⟫` for the graph inner
  -- product of `A ∘ P`, and `A v = y - u`.
  have hv : (p - B y, y - u) ∈ A.graph := A.graph.sub_mem hx hu
  have hPv : K.starProjection (p - B y) = p - B y :=
    K.starProjection_eq_self_iff.2 <|
      K.sub_mem (K.starProjection_apply_mem x) (hB.apply_mem_of_comap_starProjection y)
  have henergy : ‖p - B y‖ ^ 2 + ‖y - u‖ ^ 2 = RCLike.re ⟪p, p - B y⟫_𝕜 := by
    have h1 := hB.inner_add_inner_of_comap_starProjection hu (hPv.symm ▸ hv)
    have h2 : ⟪p - B y, p - B y⟫_𝕜 + ⟪y - u, y - u⟫_𝕜 = ⟪p, p - B y⟫_𝕜 := by
      rw [inner_sub_left p, inner_sub_left y, ← h1]
      ring
    rw [← h2, _root_.map_add, norm_sq_eq_re_inner (𝕜 := 𝕜) (p - B y),
      norm_sq_eq_re_inner (𝕜 := 𝕜) (y - u)]
  have hmac := mul_norm_sq_starProjection_le hA hD hΛ (hPv.symm ▸ hv)
  rw [hPv] at hmac
  have hcs := re_inner_le_norm (𝕜 := 𝕜) p (p - B y)
  -- So `(1 + Λ) ‖v‖ ≤ ‖P x‖`.
  have hle : (1 + Λ) * ‖p - B y‖ ≤ ‖p‖ := by
    by_contra! h
    have := norm_nonneg p
    nlinarith [norm_nonneg (p - B y)]
  have hre : RCLike.re ⟪B y, p⟫_𝕜 = ‖p‖ ^ 2 - RCLike.re ⟪p, p - B y⟫_𝕜 := by
    rw [inner_sub_right, _root_.map_sub, ← norm_sq_eq_re_inner, sub_sub_cancel, inner_re_symm]
  rw [hre, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg p, mul_le_mul_of_nonneg_left hle (norm_nonneg p)]

end IsAuxiliaryOperator

end LinearPMap
