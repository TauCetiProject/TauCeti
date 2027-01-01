/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Topology.MetricSpace.SimultaneousApproximation

/-!
# Goldstine's theorem and norm approximation from the bidual

**Goldstine's theorem** says that the canonical embedding of a normed space `E` into its bidual
maps the closed unit ball of `E` onto a weak-star dense subset of the closed unit ball of the
bidual. We prove it for every closed ball: the weak-star closure of the image of
`closedBall x r` under `NormedSpace.inclusionInDoubleDualWeak` is the closed ball of radius `r`
about the image of `x`. In particular `E` is weak-star dense in its bidual.

No completeness or separability is assumed, and seminormed spaces are allowed. Together with
Banach–Alaoglu (`WeakDual.isCompact_closedBall`), Goldstine's theorem relates weak compactness
of the unit ball of `E` to reflexivity of `E`.

Combined with weak-star continuity of bidual adjoints and convex weak-norm closure
(`Convex.toWeakSpace_closure`), Goldstine's theorem turns exact operator identities solved in a
bidual ball into norm-bounded approximate solutions in the original space: if `Φ ∈ E**` has
`‖Φ‖ ≤ r` and `T** Φ = J_F y`, then `y ∈ closure (T '' closedBall 0 r)`. Applied to a finite
product, finitely many equations `Sᵢ** Φ = J (zᵢ)` can be approximately solved simultaneously in
norm by a single vector of norm at most `r`, and for an arbitrary family of equations this yields
a proper filter eventually bounded in norm by `r` along which every `Sₖ x → zₖ` (used to construct
bounded approximate identities and bounded approximate diagonals from bidual witnesses).

## Main results

* `NormedSpace.closure_image_inclusionInDoubleDualWeak_closedBall`: Goldstine's theorem.
* `NormedSpace.closure_image_inclusionInDoubleDualWeak_closedBall_zero_one`: its unit-ball form.
* `NormedSpace.denseRange_inclusionInDoubleDualWeak`: `E` is weak-star dense in its bidual, over
  any nontrivially normed field.
* `ContinuousLinearMap.mem_closure_image_closedBall_of_precomp_precomp_eq`: if `‖Φ‖ ≤ r` and
  `T** Φ = J_F y`, then `y ∈ closure (T '' closedBall 0 r)`.
* `StrongDual.exists_norm_le_and_forall_norm_sub_lt`: simultaneous norm approximation on a closed
  ball for finitely many operators whose bidual adjoints send `Φ` into canonical images.
* `StrongDual.exists_neBot_eventually_norm_le_and_forall_tendsto`: proper filter on a closed ball
  approximating an arbitrary family of operators whose bidual adjoints send `Φ` into canonical
  images.
* `StrongDual.exists_neBot_eventually_norm_le_and_tendsto_apply`: proper filter on a closed ball
  along which every functional `φ` tends to `Φ φ`.
* `Submodule.mem_iff_forall_tendsto_zero`: a closed subspace `P` of the dual contains exactly the
  functionals that tend to `0` along every filter on the unit ball along which all members of `P`
  do.

## References

* R. E. Megginson, *An Introduction to Banach Space Theory*, §2.6, Theorem 2.6.26.
-/

public section

open Filter Metric NormedSpace RCLike Set
open scoped Topology

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

namespace NormedSpace

variable (𝕜 E)

/-- **Goldstine's theorem.** The weak-star closure of the image of the closed ball `closedBall x r`
under the canonical embedding into the bidual is the closed ball of radius `r` about the image
of `x`. -/
theorem closure_image_inclusionInDoubleDualWeak_closedBall (x : E) (r : ℝ) :
    closure (inclusionInDoubleDualWeak 𝕜 E '' (toWeakSpace 𝕜 E '' closedBall x r)) =
      WeakDual.toStrongDual ⁻¹' closedBall (inclusionInDoubleDual 𝕜 E x) r := by
  -- The real structure on `E` gives convexity of balls.
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := .of_algebraMap_smul fun _ _ ↦ rfl
  set S := inclusionInDoubleDualWeak 𝕜 E '' (toWeakSpace 𝕜 E '' closedBall x r)
  have hS : S ⊆ WeakDual.toStrongDual ⁻¹' closedBall (inclusionInDoubleDual 𝕜 E x) r := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    -- The bidual's metric is not reducibly the one of its normed group, so name the type.
    rw [Set.mem_preimage, inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
      StrongDual.toStrongDual_toWeakDual,
      mem_closedBall_iff_norm (E := StrongDual 𝕜 (StrongDual 𝕜 E)),
      ← map_sub (inclusionInDoubleDual 𝕜 E) y x]
    exact (double_dual_bound 𝕜 E _).trans (mem_closedBall_iff_norm.1 hy)
  refine (closure_minimal hS (WeakDual.isClosed_closedBall _ _)).antisymm fun φ hφ ↦ ?_
  -- A point `φ` of the bidual ball outside the weak-star closure is separated from it by
  -- Hahn–Banach, through a weak-star continuous functional, which is evaluation at some `f` in
  -- the dual. `StrongDual.re_apply_add_mul_norm_le_iff` bounds `re (f x) + r * ‖f‖` by the
  -- separating constant, while `φ` lying in the ball bounds `re (φ f)` by `re (f x) + r * ‖f‖`,
  -- which contradicts the separation.
  by_contra hφS
  have hconv : Convex ℝ S := by
    simp only [S, Set.image_image]
    exact (convex_closedBall x r).linear_image
      (((inclusionInDoubleDualWeak 𝕜 E).toLinearMap ∘ₗ
        (toWeakSpace 𝕜 E).toLinearMap).restrictScalars ℝ)
  obtain ⟨l, u, hl, hlφ⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hconv.closure isClosed_closure hφS
  -- Every weak-star continuous functional on the bidual is evaluation at a point of the dual.
  obtain ⟨f, hf⟩ := WeakDual.exists_forall_apply_eq_apply l
  have hfu : ∀ y ∈ closedBall x r, re (f y) ≤ u := fun y hy ↦ by
    have := (hl _ (subset_closure ⟨_, ⟨y, hy, rfl⟩, rfl⟩)).le
    rwa [hf, inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
      StrongDual.toWeakDual_apply, dual_def] at this
  have hfx := (StrongDual.re_apply_add_mul_norm_le_iff (dist_nonneg.trans hφ)).2 hfu
  -- On the other hand `re (φ f) ≤ re (f x) + ‖φ - J x‖ * ‖f‖ ≤ re (f x) + r * ‖f‖`.
  have hφf : re (φ f) ≤ re (f x) + r * ‖f‖ := by
    have hφ' := (mem_closedBall_iff_norm (E := StrongDual 𝕜 (StrongDual 𝕜 E))).1 hφ
    have key := (re_le_norm _).trans
      (((WeakDual.toStrongDual φ - inclusionInDoubleDual 𝕜 E x).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right hφ' (norm_nonneg f)))
    rw [sub_apply, dual_def, WeakDual.toStrongDual_apply, map_sub] at key
    linarith
  rw [hf] at hlφ
  exact (hlφ.trans_le hφf).not_ge hfx

/-- **Goldstine's theorem**, unit-ball form: the closed unit ball of `E` has weak-star dense
image in the closed unit ball of its bidual. -/
theorem closure_image_inclusionInDoubleDualWeak_closedBall_zero_one :
    closure (inclusionInDoubleDualWeak 𝕜 E '' (toWeakSpace 𝕜 E '' closedBall 0 1)) =
      WeakDual.toStrongDual ⁻¹' closedBall 0 1 := by
  simpa using closure_image_inclusionInDoubleDualWeak_closedBall 𝕜 E 0 1

/-- A normed space over any nontrivially normed field is weak-star dense in its bidual. This needs
no Hahn–Banach theorem, as the approximating vectors are not bounded in norm. -/
theorem denseRange_inclusionInDoubleDualWeak (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    DenseRange (inclusionInDoubleDualWeak 𝕜 E) := by
  classical
  intro φ
  -- The weak-star topology is that of pointwise convergence, so it suffices to find, for finitely
  -- many functionals `f ∈ s`, a vector `x` with `f x = φ f` for all of them.
  have hind : Topology.IsInducing fun (ψ : WeakDual 𝕜 (StrongDual 𝕜 E)) f ↦ ψ f :=
    WeakDual.isWeak.isInducing
  rw [hind.closure_eq_preimage_closure_image, mem_preimage, _root_.mem_closure_iff]
  intro o ho hφ
  obtain ⟨s, u, hu, hs⟩ := isOpen_pi_iff.1 ho _ hφ
  let N := Submodule.span 𝕜 (s : Set (StrongDual 𝕜 E))
  have : FiniteDimensional 𝕜 N := FiniteDimensional.span_finset 𝕜 s
  let P := ((topDualPairing 𝕜 E).domRestrict N).flip
  have hP : Function.Injective P.flip := by
    simp only [P, LinearMap.flip_flip]
    exact topDualPairing_injective.comp N.injective_subtype
  have hsurj : Function.Surjective P :=
    (@LinearMap.flip_injective_iff₂ 𝕜 E N _ _ _ _ _ P _).mp hP
  obtain ⟨x, hx⟩ := hsurj (φ.toStrongDual.toLinearMap.domRestrict N)
  refine ⟨_, hs ?_, _, ⟨(toWeakSpace 𝕜 E) x, rfl⟩, rfl⟩
  intro f hf
  have heq : f x = φ f := by
    simpa only [P, LinearMap.flip_apply, LinearMap.domRestrict_apply, topDualPairing_apply,
      ContinuousLinearMap.coe_coe, WeakDual.toStrongDual_apply] using
        LinearMap.congr_fun hx ⟨f, Submodule.subset_span hf⟩
  simpa using heq ▸ (hu f hf).2

end NormedSpace

namespace ContinuousLinearMap

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `Φ ∈ E**` has `‖Φ‖ ≤ r` and the bidual adjoint of `T : E →L[𝕜] F` sends `Φ` to the canonical
image of `y ∈ F`, then `y` lies in the norm closure of `T '' closedBall 0 r`. -/
theorem mem_closure_image_closedBall_of_precomp_precomp_eq (T : E →L[𝕜] F)
    {Φ : StrongDual 𝕜 (StrongDual 𝕜 E)} {r : ℝ} (hr : ‖Φ‖ ≤ r) {y : F}
    (hy : precomp 𝕜 (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) Φ =
      inclusionInDoubleDual 𝕜 F y) :
    y ∈ closure (T '' closedBall 0 r) := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  let : IsScalarTower ℝ 𝕜 F := .restrictScalars ℝ 𝕜 F
  -- Goldstine places `Φ` in the weak-star closure of the `r`-ball of `E`; `T**` pushes this to
  -- the weak-star bidual of `F`.
  have hΦ : StrongDual.toWeakDual Φ ∈
      closure (inclusionInDoubleDualWeak 𝕜 E '' (toWeakSpace 𝕜 E '' closedBall 0 r)) := by
    rw [closure_image_inclusionInDoubleDualWeak_closedBall, map_zero, mem_preimage,
      StrongDual.toStrongDual_toWeakDual]
    exact (mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 E))).2 hr
  have himg := image_closure_subset_closure_image (WeakDual.continuous_precomp (precomp 𝕜 T))
    (mem_image_of_mem _ hΦ)
  simp only [StrongDual.toStrongDual_toWeakDual, hy, image_image,
    T.toWeakDual_precomp_precomp_inclusionInDoubleDualWeak] at himg
  have hy' : inclusionInDoubleDualWeak 𝕜 F (toWeakSpace 𝕜 F y) ∈
      closure (inclusionInDoubleDualWeak 𝕜 F '' (toWeakSpace 𝕜 F '' (T '' closedBall 0 r))) := by
    simpa only [inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply, image_image]
      using himg
  -- Pull back along the inducing canonical map into `F**`, then upgrade weak closure to norm
  -- closure by convexity of `T '' closedBall 0 r`.
  rw [← mem_preimage,
    ← (isInducing_inclusionInDoubleDualWeak 𝕜 F).closure_eq_preimage_closure_image] at hy'
  have hconv : Convex ℝ (T '' closedBall 0 r) :=
    (convex_closedBall 0 r).linear_image ((T : E →ₗ[𝕜] F).restrictScalars ℝ)
  rw [← hconv.toWeakSpace_closure 𝕜] at hy'
  exact (toWeakSpace 𝕜 F).injective.mem_set_image.1 hy'

/-- Pointwise form of `mem_closure_image_closedBall_of_precomp_precomp_eq`: if `‖Φ‖ ≤ r` and
`Φ (f ∘ T) = f y` for every `f ∈ F*`, then `y ∈ closure (T '' closedBall 0 r)`. -/
theorem mem_closure_image_closedBall_of_forall_apply_comp_eq (T : E →L[𝕜] F)
    {Φ : StrongDual 𝕜 (StrongDual 𝕜 E)} {r : ℝ} (hr : ‖Φ‖ ≤ r) {y : F}
    (hy : ∀ f : StrongDual 𝕜 F, Φ (f.comp T) = f y) :
    y ∈ closure (T '' closedBall 0 r) :=
  T.mem_closure_image_closedBall_of_precomp_precomp_eq hr <|
    ext fun f ↦ by simpa only [precomp_apply, comp_apply, dual_def] using hy f

end ContinuousLinearMap

namespace StrongDual

/-- Simultaneous norm approximation from a bidual element: if `Φ ∈ E**` satisfies `‖Φ‖ ≤ r` and
`Φ (f ∘ S i) = f (z i)` for every `i` in a finite index type and every `f ∈ (Z i)*`, then for every
`ε > 0` there is `x : E` with `‖x‖ ≤ r` and `‖S i x - z i‖ < ε` for all `i`. -/
theorem exists_norm_le_and_forall_norm_sub_lt
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 E)) {ι : Type*} [Finite ι] {Z : ι → Type*}
    [∀ i, SeminormedAddCommGroup (Z i)] [∀ i, NormedSpace 𝕜 (Z i)]
    (S : ∀ i, E →L[𝕜] Z i) (z : ∀ i, Z i)
    (hz : ∀ i (f : StrongDual 𝕜 (Z i)), Φ (f.comp (S i)) = f (z i))
    {r : ℝ} (hr : ‖Φ‖ ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, ‖x‖ ≤ r ∧ ∀ i, ‖S i x - z i‖ < ε := by
  cases nonempty_fintype ι
  classical
  have hmem : z ∈ closure ((ContinuousLinearMap.pi S) '' closedBall 0 r) := by
    refine (ContinuousLinearMap.pi S).mem_closure_image_closedBall_of_forall_apply_comp_eq hr
      fun F ↦ ?_
    have hF : F.comp (ContinuousLinearMap.pi S) =
        ∑ i, (F.comp (.single 𝕜 Z i)).comp (S i) := by
      ext x
      rw [ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.sum_comp_single (L := F) (v := ContinuousLinearMap.pi S x)]
      simp
    rw [hF, map_sum]
    simpa only [hz] using ContinuousLinearMap.sum_comp_single (L := F) (v := z)
  obtain ⟨_, ⟨x, hx, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 hmem ε hε
  rw [dist_comm, dist_eq_norm] at hdist
  exact ⟨x, mem_closedBall_zero_iff.1 hx, fun i ↦ by
    simpa only [Pi.sub_apply, ContinuousLinearMap.pi_apply] using (pi_norm_lt_iff hε).1 hdist i⟩

/-- Simultaneous filter approximation from a bidual element: if `Φ ∈ E**` satisfies `‖Φ‖ ≤ r` and
`Φ (f ∘ S k) = f (z k)` for every `k` in an arbitrary index type and every `f ∈ (Z k)*`, then there
is a proper filter on `E` eventually bounded in norm by `r` along which `S k x → z k` for every
`k`. -/
theorem exists_neBot_eventually_norm_le_and_forall_tendsto
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 E)) {κ : Type*} {Z : κ → Type*}
    [∀ k, SeminormedAddCommGroup (Z k)] [∀ k, NormedSpace 𝕜 (Z k)]
    (S : ∀ k, E →L[𝕜] Z k) (z : ∀ k, Z k)
    (hz : ∀ k (f : StrongDual 𝕜 (Z k)), Φ (f.comp (S k)) = f (z k))
    {r : ℝ} (hr : ‖Φ‖ ≤ r) :
    ∃ l : Filter E, l.NeBot ∧ (∀ᶠ x in l, ‖x‖ ≤ r) ∧ ∀ k, Tendsto (S k) l (𝓝 (z k)) :=
  (TauCeti.exists_neBot_tendsto_iff_forall_finset_dist_lt (p := fun x : E ↦ ‖x‖ ≤ r)
    (F := fun k ↦ S k) (x := z)).2 fun s ε hε ↦ by
  obtain ⟨x, hx, happrox⟩ := Φ.exists_norm_le_and_forall_norm_sub_lt
    (fun k : s ↦ S k.val) (fun k : s ↦ z k.val) (fun k ↦ hz k.val) hr hε
  exact ⟨x, hx, fun k hk ↦ by simpa only [dist_eq_norm] using happrox ⟨k, hk⟩⟩

/-- **Goldstine's theorem** for filters: if `Φ ∈ E**` satisfies `‖Φ‖ ≤ r`, then there is a proper
filter on `E` eventually bounded in norm by `r` along which every functional `φ` tends to `Φ φ`. -/
theorem exists_neBot_eventually_norm_le_and_tendsto_apply
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 E)) {r : ℝ} (hr : ‖Φ‖ ≤ r) :
    ∃ l : Filter E, l.NeBot ∧ (∀ᶠ x in l, ‖x‖ ≤ r) ∧
      ∀ φ : StrongDual 𝕜 E, Tendsto φ l (𝓝 (Φ φ)) := by
  refine Φ.exists_neBot_eventually_norm_le_and_forall_tendsto (fun φ ↦ φ) Φ (fun φ f ↦ ?_) hr
  have : f.comp φ = f 1 • φ := by
    ext x
    exact (Dual.apply_one_mul_eq f.toLinearMap (φ x)).symm
  rw [this, map_smul]
  exact Dual.apply_one_mul_eq f.toLinearMap (Φ φ)

end StrongDual

/-- A norm closed subspace `P` of the dual of `E` contains exactly the functionals that are
continuous at `0` on the unit ball of `E` for pointwise convergence on `P`: those that tend to `0`
along every filter on the ball along which all members of `P` do. -/
theorem Submodule.mem_iff_forall_tendsto_zero {P : Submodule 𝕜 (StrongDual 𝕜 E)}
    (hP : IsClosed (P : Set (StrongDual 𝕜 E))) {ψ : StrongDual 𝕜 E} :
    ψ ∈ P ↔ ∀ l : Filter E, (∀ᶠ x in l, ‖x‖ ≤ 1) →
      (∀ φ ∈ P, Tendsto φ l (𝓝 0)) → Tendsto ψ l (𝓝 0) := by
  refine ⟨fun hψ l _ h ↦ h ψ hψ, fun h ↦ ?_⟩
  -- A functional on the dual that vanishes on `P` and takes the distance of `ψ` to `P` as its value
  -- at `ψ` is a limit of vectors of the unit ball, so this distance is zero.
  obtain ⟨Φ, hΦP, hΦ, hΦψ⟩ := P.exists_dual_eq_infDist ψ
  obtain ⟨l, _, hl, ht⟩ := Φ.exists_neBot_eventually_norm_le_and_tendsto_apply hΦ
  have h0 : Φ ψ = 0 := tendsto_nhds_unique (ht ψ) <| h l hl fun φ hφ ↦ hΦP φ hφ ▸ ht φ
  rw [hΦψ, RCLike.ofReal_eq_zero] at h0
  exact (hP.mem_iff_infDist_zero P.nonempty).2 h0
