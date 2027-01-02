/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Algebra.Monoid
import TauCeti.LinearAlgebra.Basis.Span.Extend
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Ordered products of curves in a Lie group

For a family of curves `c i` in a Lie group `G`, indexed by a finite linear order, this file studies
the product `t ↦ c i₁ (t i₁) * ⋯ * c iₙ (t iₙ)` of their values at independent times
(`TauCeti.curveProd`). If every curve passes through `1` at time `0` with velocity `w i`, the
differential of the product at `0` is `t ↦ ∑ i, t i • w i`. So when the curves are `C¹` and their
velocities form a basis of the Lie algebra, the product gives local coordinates of `G` at the
identity. For the one-parameter subgroups of a basis these are the coordinates of the second kind
`TauCeti.lieExpProd`.

It follows that a submonoid of a finite-dimensional preconnected Lie group, in particular a
subgroup, is the whole group as soon as it contains `C¹` curves through `1` whose initial velocities
span the Lie algebra.

## Main definitions

* `TauCeti.curveProd c t`: the ordered product of the values `c i (t i)`.

## Main results

* `TauCeti.curveProd_zero` and `TauCeti.curveProd_single`: evaluation at zero and on a coordinate
  axis.
* `TauCeti.curveProd_of_isEmpty` and `TauCeti.curveProd_succ`: the empty product, and the first
  factor of an ordered product indexed by `Fin (n + 1)`.
* `TauCeti.continuous_curveProd`, `TauCeti.contMDiff_curveProd` and
  `TauCeti.mdifferentiableAt_curveProd`: regularity.
* `TauCeti.mfderiv_curveProd_zero_apply`: the differential at zero.
* `TauCeti.isLocalDiffeomorphAt_curveProd_zero`: when the initial velocities of `C^n` curves,
  `1 ≤ n`, form a basis of the Lie algebra, the product is a `C^n` local diffeomorphism at zero.
* `Submonoid.eq_top_of_span_velocity_eq_top` and `Subgroup.eq_top_of_span_velocity_eq_top`: a
  submonoid or subgroup of a finite-dimensional preconnected Lie group containing `C¹` curves
  through `1` whose velocities span the Lie algebra is the whole group.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer (2013), Theorem 4.5 (the inverse
  function theorem) and Proposition 20.8 (the one-parameter subgroups).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Appendix 4.
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

section Product

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {R G : Type*}

/-- The ordered product `c i₁ (t i₁) * ⋯ * c iₙ (t iₙ)` of the values of the curves `c i` at the
independent times `t i`, with the indices `i₁ < ⋯ < iₙ` in increasing order. -/
def curveProd [Monoid G] (c : ι → R → G) (t : ι → R) : G :=
  ((Finset.univ.sort (· ≤ ·)).map fun i ↦ c i (t i)).prod

/-- The ordered product at `t` is the product of the factors `c i (t i)` in increasing order of `i`;
the body of `curveProd` is not exposed to importing modules. -/
theorem curveProd_def [Monoid G] (c : ι → R → G) (t : ι → R) :
    curveProd c t = ((Finset.univ.sort (· ≤ ·)).map fun i ↦ c i (t i)).prod :=
  (rfl)

/-- The ordered product of an empty family of curves is `1`. -/
@[simp]
theorem curveProd_of_isEmpty [Monoid G] [IsEmpty ι] (c : ι → R → G) (t : ι → R) :
    curveProd c t = 1 := by
  simp [curveProd_def]

/-- The ordered product of `n + 1` curves is the first factor times the ordered product of the
others. -/
theorem curveProd_succ [Monoid G] {n : ℕ} (c : Fin (n + 1) → R → G) (t : Fin (n + 1) → R) :
    curveProd c t = c 0 (t 0) * curveProd (fun i : Fin n ↦ c i.succ) fun i ↦ t i.succ := by
  simp [curveProd_def, Fin.sort_univ, List.finRange_succ, Function.comp_def]

/-- A submonoid containing each factor `c i (t i)` contains their ordered product. -/
theorem curveProd_mem [Monoid G] {S : Type*} [SetLike S G] [SubmonoidClass S G] {s : S}
    {c : ι → R → G} {t : ι → R} (h : ∀ i, c i (t i) ∈ s) : curveProd c t ∈ s := by
  rw [curveProd_def]
  exact list_prod_mem fun _ hg ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    exact h i

/-- The ordered product at zero times of curves through `1` is `1`. -/
@[simp]
theorem curveProd_zero [Monoid G] [Zero R] {c : ι → R → G} (h₀ : ∀ i, c i 0 = 1) :
    curveProd c 0 = 1 := by
  simp [curveProd_def, h₀]

/-- Along the `i`-th coordinate axis the ordered product of curves through `1` is the curve
`c i`. -/
@[simp]
theorem curveProd_single [Monoid G] [Zero R] {c : ι → R → G} (h₀ : ∀ i, c i 0 = 1) (i : ι)
    (s : R) : curveProd c (Pi.single i s) = c i s := by
  rw [curveProd_def, List.prod_map_eq_pow_single i,
    List.count_eq_one_of_mem (Finset.sort_nodup _ _) (by simp)]
  · simp
  · intro j hj _
    simp [hj, h₀]

/-- The ordered product of continuous curves is continuous in the time coordinates. -/
theorem continuous_curveProd [Monoid G] [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace R]
    {c : ι → R → G} (hc : ∀ i, Continuous (c i)) : Continuous (curveProd c) := by
  rw [funext (curveProd_def c)]
  exact continuous_list_prod _ fun i _ ↦ (hc i).comp (continuous_apply i)

end Product

section Smooth

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]

/-- The ordered product of `C^n` curves is `C^n` in the time coordinates. -/
theorem contMDiff_curveProd [Monoid G] {n : ℕ∞ω} [ContMDiffMul I n G] {c : ι → 𝕜 → G}
    (hc : ∀ i, ContMDiff 𝓘(𝕜, 𝕜) I n (c i)) :
    ContMDiff 𝓘(𝕜, ι → 𝕜) I n (curveProd c) := by
  rw [funext (curveProd_def c)]
  refine contMDiff_list_prod _ fun i _ ↦ ?_
  have hi := (hc i).comp (contDiff_apply 𝕜 (fun _ : ι ↦ 𝕜) i).contMDiff
  simpa only [Function.comp_def] using hi

/-- The ordered product of curves is differentiable at `t` if each curve `c i` is differentiable at
`t i`. -/
theorem mdifferentiableAt_curveProd [Monoid G] [ContMDiffMul I 1 G] {c : ι → 𝕜 → G} {t : ι → 𝕜}
    (hc : ∀ i, MDifferentiableAt 𝓘(𝕜, 𝕜) I (c i) (t i)) :
    MDifferentiableAt 𝓘(𝕜, ι → 𝕜) I (curveProd c) t := by
  have hci (i : ι) : MDifferentiableAt 𝓘(𝕜, ι → 𝕜) I (fun s : ι → 𝕜 ↦ c i (s i)) t :=
    MDifferentiableAt.comp t (hc i)
      ((contDiff_apply 𝕜 (fun _ : ι ↦ 𝕜) i (n := 1)).contMDiff.mdifferentiableAt one_ne_zero)
  have hlist (l : List ι) : MDifferentiableAt 𝓘(𝕜, ι → 𝕜) I
      (fun s : ι → 𝕜 ↦ (l.map fun i ↦ c i (s i)).prod) t := by
    induction l with
    | nil => simpa only [List.map_nil, List.prod_nil] using mdifferentiableAt_const
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact MDifferentiableAt.comp t ((contMDiff_mul I 1).mdifferentiableAt one_ne_zero)
        ((hci i).prodMk ih)
  rw [funext (curveProd_def c)]
  exact hlist _

variable [Group G] [ContMDiffMul I 1 G] {c : ι → 𝕜 → G} {w : ι → GroupLieAlgebra I G}

/-- The differential at zero of the ordered product sends the `i`-th coordinate vector to the
initial velocity of `c i`. -/
private theorem mfderiv_curveProd_single (h₀ : ∀ i, c i 0 = 1)
    (hw : ∀ i, HasMFDerivAt 𝓘(𝕜, 𝕜) I (c i) 0 ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (w i))) (i : ι) :
    mfderiv 𝓘(𝕜, ι → 𝕜) I (curveProd c) 0 (Pi.single i 1) = w i := by
  set L := ContinuousLinearMap.single 𝕜 (fun _ : ι ↦ 𝕜) i
  have hfun : curveProd c ∘ L = c i := by
    funext s
    simp [L, curveProd_single h₀]
  have hvel := (hw i).mfderiv
  rw [← hfun] at hvel
  have hcomp := mfderiv_comp_apply_of_eq (0 : 𝕜)
    (mdifferentiableAt_curveProd fun i ↦ (hw i).mdifferentiableAt) L.mdifferentiableAt
    (map_zero L) (1 : 𝕜)
  rw [hvel, ContinuousLinearMap.mfderiv_eq] at hcomp
  -- `hcomp` is an equation in the tangent space at `curveProd c 0`, `hX` one in the tangent space
  -- `GroupLieAlgebra I G` at `1`; both tangent spaces are the model space `E`.
  have hX : (1 : 𝕜 →L[𝕜] 𝕜).smulRight (w i) 1 = w i := by simp
  exact hcomp.symm.trans hX

/-- **The differential of an ordered product of curves.** If the curves `c i` pass through `1` at
time `0` with velocities `w i`, the differential at `0` of their ordered product sends `t` to
`∑ i, t i • w i`. -/
theorem mfderiv_curveProd_zero_apply (h₀ : ∀ i, c i 0 = 1)
    (hw : ∀ i, HasMFDerivAt 𝓘(𝕜, 𝕜) I (c i) 0 ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (w i))) (t : ι → 𝕜) :
    mfderiv 𝓘(𝕜, ι → 𝕜) I (curveProd c) 0 t = (∑ i, t i • w i : GroupLieAlgebra I G) := by
  -- The differential is typed into the tangent space at the identity, `GroupLieAlgebra I G`, so
  -- that it can be compared with the linear combination on the standard basis.
  set D : (ι → 𝕜) →L[𝕜] GroupLieAlgebra I G := mfderiv 𝓘(𝕜, ι → 𝕜) I (curveProd c) 0
  have h : D.toLinearMap = Fintype.linearCombination 𝕜 w :=
    (Pi.basisFun 𝕜 ι).ext fun i ↦ by
      simp only [ContinuousLinearMap.coe_coe, Pi.basisFun_apply,
        Fintype.linearCombination_apply_single, one_smul]
      exact mfderiv_curveProd_single h₀ hw i
  exact (LinearMap.congr_fun h t).trans (Fintype.linearCombination_apply 𝕜 w t)

end General

/-- **Curves with independent velocities give coordinates.** If the initial velocities of `C^n`
curves through the identity, `1 ≤ n`, form a basis of the Lie algebra, their ordered product is a
`C^n` local diffeomorphism at zero. -/
theorem isLocalDiffeomorphAt_curveProd_zero {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] {n : ℕ∞ω} [ContMDiffMul I n G]
    (hn : 1 ≤ n) {c : ι → 𝕜 → G} (b : Module.Basis ι 𝕜 (GroupLieAlgebra I G))
    (h₀ : ∀ i, c i 0 = 1) (hc : ∀ i, ContMDiff 𝓘(𝕜, 𝕜) I n (c i))
    (hb : ∀ i, HasMFDerivAt 𝓘(𝕜, 𝕜) I (c i) 0 ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (b i))) :
    IsLocalDiffeomorphAt 𝓘(𝕜, ι → 𝕜) I n (curveProd c) 0 := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le hn
  -- The differential at zero is the coordinate equivalence of `b`.
  let e : TangentSpace 𝓘(𝕜, ι → 𝕜) (0 : ι → 𝕜) ≃L[𝕜] TangentSpace I (curveProd c 0) :=
    b.equivFun.symm.toContinuousLinearEquiv
  refine isLocalDiffeomorphAt_of_mfderiv_eq (contMDiff_curveProd hc).contMDiffOn
    isOpen_univ (mem_univ 0) BoundarylessManifold.isInteriorPoint hn (e := e) ?_
  exact ContinuousLinearMap.ext fun t ↦ (Module.Basis.equivFun_symm_apply b t).trans
    (mfderiv_curveProd_zero_apply h₀ hb t).symm

end Smooth

/-- **Curves whose velocities span the Lie algebra generate a connected Lie group.** Let `U` be a
submonoid of a finite-dimensional preconnected Lie group `G`, not assumed closed. If the Lie algebra
of `G` is spanned by the initial velocities of `C¹` curves through `1` with values in `U`, then
`U = G`. -/
theorem _root_.Submonoid.eq_top_of_span_velocity_eq_top {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
    [PreconnectedSpace G] {U : Submonoid G} {W : Set (GroupLieAlgebra I G)}
    (hW : Submodule.span 𝕜 W = ⊤)
    (h : ∀ w ∈ W, ∃ c : 𝕜 → G, ContMDiff 𝓘(𝕜, 𝕜) I 1 c ∧ (∀ t, c t ∈ U) ∧ c 0 = 1 ∧
      HasMFDerivAt 𝓘(𝕜, 𝕜) I c 0 ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    U = ⊤ := by
  have := topologicalGroup_of_lieGroup I 1 (G := G)
  -- `GroupLieAlgebra I G` is the model space `E` by definition.
  have : FiniteDimensional 𝕜 (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional 𝕜 E)
  -- Choose a basis inside `W`, and curves in `U` with these velocities.
  obtain ⟨v, hvW⟩ := (Module.finBasis 𝕜 _).exists_forall_mem_of_span_eq_top hW
  choose c hc hcU hc₀ hcv using fun i ↦ h (v i) (hvW i)
  -- Their ordered product takes values in `U` and covers a neighbourhood of the identity.
  have hloc := isLocalDiffeomorphAt_curveProd_zero le_rfl v hc₀ hc hcv
  have hnhds : range (curveProd c) ∈ 𝓝 (1 : G) := by
    rw [← curveProd_zero hc₀]
    exact hloc.localInverse_eventuallyEq_right.mono fun y hy ↦ ⟨_, hy⟩
  have hsub : range (curveProd c) ⊆ (U : Set G) := by
    rintro _ ⟨t, rfl⟩
    exact curveProd_mem fun i ↦ hcU i (t i)
  exact Submonoid.eq_top_of_mem_nhds_one (mem_of_superset hnhds hsub)

/-- **A subgroup containing curves whose velocities span the Lie algebra is the whole group.** This
is `Submonoid.eq_top_of_span_velocity_eq_top` for a subgroup `U`, not assumed closed, of a
finite-dimensional preconnected Lie group `G`. -/
theorem _root_.Subgroup.eq_top_of_span_velocity_eq_top {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
    [PreconnectedSpace G] {U : Subgroup G} {W : Set (GroupLieAlgebra I G)}
    (hW : Submodule.span 𝕜 W = ⊤)
    (h : ∀ w ∈ W, ∃ c : 𝕜 → G, ContMDiff 𝓘(𝕜, 𝕜) I 1 c ∧ (∀ t, c t ∈ U) ∧ c 0 = 1 ∧
      HasMFDerivAt 𝓘(𝕜, 𝕜) I c 0 ((1 : 𝕜 →L[𝕜] 𝕜).smulRight w)) :
    U = ⊤ :=
  Subgroup.toSubmonoid_injective
    (Submonoid.eq_top_of_span_velocity_eq_top (U := U.toSubmonoid) hW h)

end TauCeti
