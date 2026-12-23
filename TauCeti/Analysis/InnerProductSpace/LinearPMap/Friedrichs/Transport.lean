/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.Basic
public import TauCeti.LinearAlgebra.LinearPMap.Conj
import TauCeti.Analysis.InnerProductSpace.Isometry
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.RCLike.Basic

/-!
# Transport of the Friedrichs extension

Let `S` be a densely defined symmetric operator with a lower bound on a Hilbert space `E`, and
`S_F` its Friedrichs extension (`LinearPMap.friedrichsExtension`). This file shows that `S_F` is
carried along with `S` by isometric equivalences.

* Let `V : E ≃ E'` be a semilinear isometric equivalence, for instance a unitary map or a complex
  conjugation, which maps the graph of `S` onto that of an operator `S'` on `E'`. Then `V` maps the
  graph of `S_F` onto that of `S'_F` (`LinearPMap.mem_graph_friedrichsExtension_map_iff`). In
  particular `S_F` commutes with every unitary or antiunitary symmetry of `S`.
* For a linear isometric equivalence `U`, the Friedrichs extension of `U S U⁻¹` is `U S_F U⁻¹`
  (`LinearPMap.friedrichsExtension_conj`).
* The lower bound used to form the Friedrichs extension does not matter
  (`LinearPMap.friedrichsExtension_eq_of_isSymmetricBoundedBelow`).

All three rest on a criterion for membership in the form domain, the range of
`LinearPMap.friedrichsInclusion` (`LinearPMap.apply_mem_range_friedrichsInclusion`): if a map `G`
from a normed group `X` is continuous into `E`, and on a dense subgroup of `X` it takes values in
the domain of `S` with form norm bounded by the norm of `X`, then `G` takes all its values in the
form domain.

## Main results

* `LinearPMap.apply_mem_range_friedrichsInclusion`: a criterion for the form domain.
* `LinearPMap.mem_graph_friedrichsExtension_map_iff`: transport along a semilinear isometric
  equivalence.
* `LinearPMap.friedrichsExtension_conj`: transport along a linear isometric equivalence.
* `LinearPMap.friedrichsExtension_eq_of_isSymmetricBoundedBelow`: independence of the lower bound.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, AMS (2009), §2.3, for the
  Friedrichs extension.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {S : E →ₗ.[𝕜] E} {γ : ℝ}

/-- **A criterion for the form domain of the Friedrichs extension.** Let `G : X → E` be a
continuous map on a normed group, and let `i : D → X` be a homomorphism with dense range such that
`G (i d)` is an element `g d` of the domain of `S`, additive in `d`, whose form norm is at most
`C ‖i d‖`. Then all values of `G` lie in the range of `LinearPMap.friedrichsInclusion`, the form
domain of the Friedrichs extension of `S`. -/
theorem apply_mem_range_friedrichsInclusion (hS : S.IsSymmetricBoundedBelow γ)
    {X D : Type*} [SeminormedAddCommGroup X] [AddGroup D] {i : D →+ X} (hi : DenseRange i)
    {g : D →+ S.domain} {C : ℝ} (hg : ∀ d, ‖toFriedrichsSpace hS (g d)‖ ≤ C * ‖i d‖)
    {G : X → E} (hG : Continuous G) (hGi : ∀ d, G (i d) = g d) (x : X) :
    G x ∈ Set.range (friedrichsInclusion hS) := by
  obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 (hi x)
  choose d hd using hy
  obtain rfl : (fun n ↦ i (d n)) = y := funext hd
  -- The form norm of `g (d m) - g (d n)` is bounded by the distance of `i (d m)` and `i (d n)`.
  have hcauchy : CauchySeq fun n ↦ toFriedrichsSpace hS (g (d n)) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h := (cauchySeq_iff_tendsto_dist_atTop_0.1 hyx.cauchySeq).const_mul C
    rw [mul_zero] at h
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_) h
    rw [dist_eq_norm, dist_eq_norm, ← _root_.map_sub, ← _root_.map_sub, ← _root_.map_sub]
    exact hg _
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨u, tendsto_nhds_unique (((friedrichsInclusion hS).continuous.tendsto u).comp hu) ?_⟩
  simpa only [Function.comp_def, friedrichsInclusion_toFriedrichsSpace, ← hGi] using
    (hG.tendsto x).comp hyx

section Transport

variable {𝕜' E' : Type*} [RCLike 𝕜'] [NormedAddCommGroup E'] [InnerProductSpace 𝕜' E']
  [CompleteSpace E'] {S' : E' →ₗ.[𝕜'] E'} {γ' : ℝ} {σ : 𝕜 →+* 𝕜'} {σ' : 𝕜' →+* 𝕜}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- If `V` maps the graph of `S` into that of `S'`, then it maps the form domain of `S` into that
of `S'`: it is bounded for the form norms. -/
private theorem map_friedrichsInclusion_mem_range (hS : S.IsSymmetricBoundedBelow γ)
    (hS' : S'.IsSymmetricBoundedBelow γ') (V : E ≃ₛₗᵢ[σ] E')
    (hV : ∀ x y, (x, y) ∈ S.graph → (V x, V y) ∈ S'.graph) (u : FriedrichsSpace S γ hS) :
    V (friedrichsInclusion hS u) ∈ Set.range (friedrichsInclusion hS') := by
  have hdom (a : S.domain) : V a ∈ S'.domain := mem_domain_of_mem_graph (hV _ _ (S.mem_graph a))
  have happ (a : S.domain) : S' ⟨V a, hdom a⟩ = V (S a) :=
    S'.mem_graph_snd_inj (S'.mem_graph _) (hV _ _ (S.mem_graph a)) rfl
  let g : S.domain →+ S'.domain :=
    { toFun a := ⟨V a, hdom a⟩
      map_zero' := Subtype.ext V.map_zero
      map_add' a b := Subtype.ext (V.map_add (a : E) b) }
  have hg (a : S.domain) :
      ‖toFriedrichsSpace hS' (g a)‖ ≤ (1 + |γ - γ'|) * ‖toFriedrichsSpace hS a‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h₁ : ‖toFriedrichsSpace hS' (g a)‖ ^ 2 =
        ‖toFriedrichsSpace hS a‖ ^ 2 + (γ - γ') * ‖(a : E)‖ ^ 2 := by
      rw [norm_toFriedrichsSpace_sq, norm_toFriedrichsSpace_sq]
      simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, happ, V.re_inner_map_map, V.norm_map]
      ring
    have h₂ : ‖(a : E)‖ ^ 2 ≤ ‖toFriedrichsSpace hS a‖ ^ 2 := by
      gcongr
      simpa using norm_friedrichsInclusion_apply_le hS (toFriedrichsSpace hS a)
    have h₃ : (γ - γ') * ‖(a : E)‖ ^ 2 ≤ |γ - γ'| * ‖toFriedrichsSpace hS a‖ ^ 2 :=
      mul_le_mul (le_abs_self _) h₂ (sq_nonneg _) (abs_nonneg _)
    rw [h₁, mul_pow]
    nlinarith [mul_nonneg (abs_nonneg (γ - γ')) (sq_nonneg ‖toFriedrichsSpace hS a‖),
      mul_nonneg (sq_nonneg |γ - γ'|) (sq_nonneg ‖toFriedrichsSpace hS a‖)]
  exact apply_mem_range_friedrichsInclusion hS'
    (i := (toFriedrichsSpace hS).toAddMonoidHom) (denseRange_toFriedrichsSpace hS) (g := g) hg
    (G := fun w ↦ V (friedrichsInclusion hS w))
    (V.continuous.comp (friedrichsInclusion hS).continuous)
    (fun a ↦ congrArg V (friedrichsInclusion_toFriedrichsSpace hS a)) u

/-- One inclusion of `LinearPMap.mem_graph_friedrichsExtension_map_iff`. -/
private theorem mem_graph_friedrichsExtension_map (hS : S.IsSymmetricBoundedBelow γ)
    (hdense : Dense (S.domain : Set E)) (hS' : S'.IsSymmetricBoundedBelow γ')
    (hdense' : Dense (S'.domain : Set E')) (V : E ≃ₛₗᵢ[σ] E')
    (hV : ∀ x y, (V x, V y) ∈ S'.graph ↔ (x, y) ∈ S.graph) {x y : E}
    (h : (x, y) ∈ (friedrichsExtension hS hdense).graph) :
    (V x, V y) ∈ (friedrichsExtension hS' hdense').graph := by
  obtain ⟨u, rfl, hu⟩ := (mem_graph_friedrichsExtension_iff hS hdense).1 h
  obtain ⟨u', hu'⟩ := map_friedrichsInclusion_mem_range hS hS' V (fun x y ↦ (hV x y).2) u
  refine (mem_graph_friedrichsExtension_iff hS' hdense').2 ⟨u', hu', fun v ↦
    (denseRange_toFriedrichsSpace hS').induction_on v
      (isClosed_eq (by fun_prop) (by fun_prop)) fun b ↦ ?_⟩
  rw [friedrichsForm_toFriedrichsSpace_right, friedrichsInclusion_toFriedrichsSpace, hu']
  -- Both sides are linear in `b`, so it is enough to compare their real parts.
  have hre (b : S'.domain) : RCLike.re ⟪V (friedrichsInclusion hS u), S' b⟫_𝕜' =
      RCLike.re ⟪V y, (b : E')⟫_𝕜' := by
    -- Write `b = V a` with `a` in the domain of `S`, so that `S' b = V (S a)`.
    obtain ⟨a, ha⟩ := V.surjective b
    have haS : (a, V.symm (S' b)) ∈ S.graph := by
      rw [← hV, ha, V.apply_symm_apply]
      exact S'.mem_graph b
    obtain ⟨a, rfl, haS⟩ := S.mem_graph_iff.1 haS
    have hbS : S' b = V (S a) := by rw [haS, V.apply_symm_apply]
    have hua := hu (toFriedrichsSpace hS a)
    rw [friedrichsForm_toFriedrichsSpace_right, friedrichsInclusion_toFriedrichsSpace] at hua
    rw [hbS, ← ha, V.re_inner_map_map, V.re_inner_map_map, hua]
  exact RCLike.apply_eq_of_re_eq_of_re_I_smul_eq
    (f := (innerₛₗ 𝕜' (V (friedrichsInclusion hS u))).comp S'.toFun)
    (g := (innerₛₗ 𝕜' (V y)).comp S'.domain.subtype) (hre b) (hre _)

/-- **Transport of the Friedrichs extension.** If a semilinear isometric equivalence `V`, such as
a unitary map or a complex conjugation, maps the graph of `S` onto the graph of `S'`, then it maps
the graph of the Friedrichs extension of `S` onto that of the Friedrichs extension of `S'`. The
lower bounds from which the two extensions are formed need not agree. -/
theorem mem_graph_friedrichsExtension_map_iff (hS : S.IsSymmetricBoundedBelow γ)
    (hdense : Dense (S.domain : Set E)) (hS' : S'.IsSymmetricBoundedBelow γ')
    (hdense' : Dense (S'.domain : Set E')) (V : E ≃ₛₗᵢ[σ] E')
    (hV : ∀ x y, (V x, V y) ∈ S'.graph ↔ (x, y) ∈ S.graph) {x y : E} :
    (V x, V y) ∈ (friedrichsExtension hS' hdense').graph ↔
      (x, y) ∈ (friedrichsExtension hS hdense).graph := by
  refine ⟨fun h ↦ ?_, mem_graph_friedrichsExtension_map hS hdense hS' hdense' V hV⟩
  simpa only [V.symm_apply_apply] using
    mem_graph_friedrichsExtension_map hS' hdense' hS hdense V.symm
      (fun x y ↦ by rw [← hV, V.apply_symm_apply, V.apply_symm_apply]) h

end Transport

/-- **Unitary transport of the Friedrichs extension**: the Friedrichs extension of `U S U⁻¹` is
`U S_F U⁻¹`. -/
theorem friedrichsExtension_conj {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
    [CompleteSpace E'] (hS : S.IsSymmetricBoundedBelow γ) (hdense : Dense (S.domain : Set E))
    (U : E ≃ₗᵢ[𝕜] E') {γ' : ℝ}
    (hS' : (S.conj ((U : E ≃L[𝕜] E') : E ≃ₗ[𝕜] E')).IsSymmetricBoundedBelow γ')
    (hdense' : Dense ((S.conj ((U : E ≃L[𝕜] E') : E ≃ₗ[𝕜] E')).domain : Set E')) :
    friedrichsExtension hS' hdense' =
      (friedrichsExtension hS hdense).conj ((U : E ≃L[𝕜] E') : E ≃ₗ[𝕜] E') := by
  refine eq_of_eq_graph (SetLike.ext fun ⟨x, y⟩ ↦ ?_)
  obtain ⟨x, rfl⟩ := U.surjective x
  obtain ⟨y, rfl⟩ := U.surjective y
  rw [mem_graph_friedrichsExtension_map_iff hS hdense hS' hdense' U fun x y ↦ ?_]
  all_goals
    rw [mem_graph_conj_iff]
    simp

/-- **The Friedrichs extension does not depend on the lower bound** from which it is formed. -/
theorem friedrichsExtension_eq_of_isSymmetricBoundedBelow (hS : S.IsSymmetricBoundedBelow γ)
    {γ' : ℝ} (hS' : S.IsSymmetricBoundedBelow γ') (hdense : Dense (S.domain : Set E)) :
    friedrichsExtension hS hdense = friedrichsExtension hS' hdense :=
  eq_of_eq_graph <| SetLike.ext fun _ ↦
    mem_graph_friedrichsExtension_map_iff hS' hdense hS hdense (LinearIsometryEquiv.refl 𝕜 E)
      fun _ _ ↦ Iff.rfl

end LinearPMap
