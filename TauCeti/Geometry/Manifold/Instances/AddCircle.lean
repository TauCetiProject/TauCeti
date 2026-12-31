/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Instances.ZMultiples
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Geometry.Manifold.IsManifold.Pi
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.MFDeriv.OfCompLeft

/-!
# The circle `AddCircle p` as a smooth manifold

For a positive real `p`, the circle `AddCircle p = ℝ ⧸ pℤ` is the orbit space of the action of
`Multiplicative ℤ` on the real line by `n • t = t + n p`. This action is free and properly
discontinuous and acts by analytic maps, so `MulAction.instIsManifoldQuotient` makes its orbit space
an analytic manifold modelled on `ℝ`. This file transports that structure to Mathlib's
topological circle `AddCircle p`, along the homeomorphism of the orbit space with `AddCircle p`.
The quotient map `((↑) : ℝ → AddCircle p)` is then an analytic local diffeomorphism; it is a
covering map by Mathlib's `AddCircle.isCoveringMap_coe`.

So that `ℝ` itself does not acquire a `p`-dependent action of `Multiplicative ℤ`, the action lives
on the type synonym `TauCeti.PeriodLine p` of `ℝ`, which carries the topology and the manifold
structure of `ℝ`. The equivalence `TauCeti.PeriodLine.ofReal p` identifies `ℝ` with it.

The charts of `AddCircle p` are local lifts to `ℝ`: every chart `c` of the atlas satisfies
`(c x : AddCircle p) = x` on its source (`AddCircle.coe_apply_of_mem_atlas`). Read in these
charts, the quotient map and every translation have derivative `1`, and `AddCircle p` is an
analytic additive Lie group. For a second positive period `q`, the rescaling
`AddCircle.equivAddCircle p q`, sending the class of `t` to the class of `t * (p⁻¹ * q)`, is an
analytic diffeomorphism with derivative `p⁻¹ * q`.

## Main definitions

* `TauCeti.PeriodLine p`: the real line, with the action of `Multiplicative ℤ` by translations
  by integer multiples of `p`.
* `TauCeti.PeriodLine.quotientHomeomorph p`: the homeomorphism of the orbit space of this action
  with `AddCircle p`.
* `AddCircle.instChartedSpace`, `AddCircle.instIsManifold`: the charts of `AddCircle p`, and the
  analytic manifold structure they form.
* `TauCeti.PeriodLine.quotientDiffeomorph p n`: the orbit space is diffeomorphic to
  `AddCircle p`.
* `AddCircle.diffeomorphAddCircle p q n`: the rescaling diffeomorphism `AddCircle p ≃ AddCircle q`.

## Main results

* `TauCeti.PeriodLine.instProperlyDiscontinuousSMul`, `TauCeti.PeriodLine.instIsCancelSMul`,
  `TauCeti.PeriodLine.instContMDiffConstSMul`: the action is properly discontinuous, free and by
  analytic maps.
* `AddCircle.isLocalDiffeomorph_coe`: the quotient map `ℝ → AddCircle p` is an analytic local
  diffeomorphism.
* `AddCircle.coe_apply_of_mem_atlas`: the charts of `AddCircle p` are local lifts to `ℝ`.
* `AddCircle.symm_apply_of_coe_apply`, `AddCircle.mfderiv_of_coe_apply`,
  `AddCircle.mfderiv_extChartAt_symm`: the inverse of a local lift is the quotient map, and local
  lifts and the inverses of the extended charts have derivative the identity of `ℝ`.
* `AddCircle.coe_extChartAt_apply`, `AddCircle.coe_extChartAt_self`,
  `AddCircle.extChartAt_symm_apply`: the extended charts are local lifts, and their inverses are
  the quotient map on their targets. Hence a `C^n` map into `AddCircle p` is, near each point, the
  class of a `C^n` real function (`AddCircle.exists_contMDiffOn_coe_comp_eq`). On a torus
  `∀ i, AddCircle (p i)`, the inverses of the extended charts are the coordinatewise quotient map
  (`AddCircle.extChartAt_pi_symm_apply`).
* `AddCircle.exists_extChartAt_coe_self_eq_add_zsmul`,
  `AddCircle.exists_eventually_extChartAt_coe_eq_add_zsmul`: read along the quotient map, an
  extended chart is near each point a translation by an integer multiple of the period. So a map
  of circles with a continuous lift `F`, read in charts, is near each point `F` plus such a
  multiple (`AddCircle.exists_extChartAt_comp_eventuallyEq_add_zsmul`), and its iterated
  derivatives of positive order in charts are those of `F`
  (`AddCircle.iteratedFDerivWithin_extChartAt_comp_of_lift`).
* `AddCircle.contDiffAt_chartAt_comp_coe`, `AddCircle.hasFDerivAt_chartAt_comp_coe`: a map out of
  `AddCircle p`, lifted to `ℝ` and read in a chart of its target, keeps its smoothness and its
  derivative.
* `AddCircle.contMDiff_of_comp_prodMap_coe`, `AddCircle.contMDiff_of_comp_prodMap_id_coe`: a map out
  of `AddCircle p × X`, or of `X × AddCircle p`, is `C^n` if its lift to `ℝ × X`, or `X × ℝ`, is.
* `AddCircle.instLieAddGroup`: `AddCircle p` is an analytic additive Lie group. In particular,
  multiplication by an integer is analytic (`TauCeti.contMDiff_zsmul`).
* `AddCircle.contMDiff_of_comp_coe_eq`, `AddCircle.hasMFDerivAt_of_comp_coe_eq`: a map
  `AddCircle p → AddCircle q` lifting a map `f : ℝ → ℝ` is as smooth as `f`, and has the
  derivative of `f`. Conversely a continuous lift of a `C^n` map is `C^n`
  (`AddCircle.contDiff_of_comp_coe_eq`).
* `Function.Periodic.contMDiff_lift_iff`: the lift of a `p`-periodic function to `AddCircle p` is
  `C^n` exactly when the function is.
* `AddCircle.hasMFDerivAt_coe`, `AddCircle.mfderiv_add_right`: the quotient map and the
  translations have derivative the identity of `ℝ`.
* `AddCircle.isLocalDiffeomorph_prodMap_coe`, `AddCircle.hasMFDerivAt_prodMap_coe`,
  `AddCircle.mfderiv_prodMap_coe`: the quotient map
  `ℝ × ℝ → AddCircle p × AddCircle q` is an analytic local diffeomorphism whose differential is the
  identity of `ℝ × ℝ`.
* `AddCircle.mvfderiv_eq_smulRight_of_hasDerivAt`: the differential of a vector-valued function on
  `AddCircle p` is the derivative of its lift to `ℝ`.
* `AddCircle.mvfderiv_prodMap_coe_apply`: the differential of a vector-valued function on
  `AddCircle p × AddCircle q` is the derivative of its lift to `ℝ × ℝ`.
* `AddCircle.hasMFDerivAt_add_coe_comp`: the velocity of a curve `s ↦ x + [f s]` is the derivative
  of `f`.
* `AddCircle.hasDerivAt_of_hasMFDerivAt_coe_comp`: conversely, a continuous lift `Θ` of a curve
  `s ↦ [Θ s]` has the derivative given by its velocity.
* `AddCircle.mfderiv_zsmul`: multiplication by an integer `k` has derivative multiplication by `k`.
* `AddCircle.mfderiv_diffeomorphAddCircle`: the rescaling from period `p` to period `q` has
  derivative multiplication by `p⁻¹ * q`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 21 (quotients by discrete group actions).
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

/-- The real line, as the covering space of the circle `AddCircle p`: a type synonym of `ℝ`
carrying the action of `Multiplicative ℤ` by translations by integer multiples of `p`. -/
@[expose] def PeriodLine (_p : ℝ) : Type := ℝ

namespace PeriodLine

variable (p : ℝ)

instance : TopologicalSpace (PeriodLine p) := inferInstanceAs (TopologicalSpace ℝ)

instance : T2Space (PeriodLine p) := inferInstanceAs (T2Space ℝ)

instance : LocallyCompactSpace (PeriodLine p) := inferInstanceAs (LocallyCompactSpace ℝ)

instance : ChartedSpace ℝ (PeriodLine p) := inferInstanceAs (ChartedSpace ℝ ℝ)

instance {n : ℕ∞ω} : IsManifold 𝓘(ℝ) n (PeriodLine p) := inferInstanceAs (IsManifold 𝓘(ℝ) n ℝ)

/-- The identification of the real line with `PeriodLine p`. -/
def ofReal : ℝ ≃ PeriodLine p := Equiv.refl ℝ

/-- The chart of `PeriodLine p` at any point is the identification with `ℝ`. -/
theorem chartAt_apply (s t : PeriodLine p) : chartAt ℝ s t = (ofReal p).symm t := (rfl)

/- `PeriodLine p` carries the topology and the manifold structure of `ℝ`, and `ofReal p` is the
identity of `ℝ`, so its regularity is that of the identity map. -/

/-- The identification of the real line with `PeriodLine p` is continuous. -/
theorem continuous_ofReal : Continuous (ofReal p) := continuous_id

/-- The identification of `PeriodLine p` with the real line is continuous. -/
theorem continuous_ofReal_symm : Continuous (ofReal p).symm := continuous_id

/-- The identification of the real line with `PeriodLine p` is analytic. -/
theorem contMDiff_ofReal (n : ℕ∞ω) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n (ofReal p) := contMDiff_id

/-- The identification of `PeriodLine p` with the real line is analytic. -/
theorem contMDiff_ofReal_symm (n : ℕ∞ω) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n (ofReal p).symm := contMDiff_id

/-- The identification of the real line with `PeriodLine p` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_ofReal (n : ℕ∞ω) : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) n (ofReal p) :=
  Diffeomorph.isLocalDiffeomorph
    { toEquiv := ofReal p
      contMDiff_toFun := contMDiff_ofReal p n
      contMDiff_invFun := contMDiff_ofReal_symm p n }

/-! ### The action of `Multiplicative ℤ` -/

instance : SMul (Multiplicative ℤ) (PeriodLine p) where
  smul n t := ofReal p ((ofReal p).symm t + n.toAdd • p)

/-- The integer `n` acts on `PeriodLine p` by translation by `n • p`. -/
theorem smul_def (n : Multiplicative ℤ) (t : PeriodLine p) :
    n • t = ofReal p ((ofReal p).symm t + n.toAdd • p) := (rfl)

/-- The integer `n` acts on `PeriodLine p` by translation by `n • p`, read in `ℝ`. -/
@[simp]
theorem ofReal_symm_smul (n : Multiplicative ℤ) (t : PeriodLine p) :
    (ofReal p).symm (n • t) = (ofReal p).symm t + n.toAdd • p := (rfl)

/-- The integer `n` acts on `PeriodLine p` by translation by `n • p`, read in `ℝ`. -/
@[simp]
theorem smul_ofReal (n : Multiplicative ℤ) (t : ℝ) :
    n • ofReal p t = ofReal p (t + n.toAdd • p) := (rfl)

/-- `Multiplicative ℤ` acts on the real line by translations by integer multiples of `p`. -/
instance : MulAction (Multiplicative ℤ) (PeriodLine p) where
  one_smul t := by simp [smul_def]
  mul_smul m n t := by simp [smul_def]; ring

/-- The action is jointly continuous. -/
instance : ContinuousSMul (Multiplicative ℤ) (PeriodLine p) where
  continuous_smul := by
    simp_rw [smul_def]
    exact (continuous_ofReal p).comp (((continuous_ofReal_symm p).comp continuous_snd).add
      ((continuous_of_discreteTopology (f := fun n : Multiplicative ℤ ↦ n.toAdd • p)).comp
        continuous_fst))

/-- The action is by analytic maps. -/
instance instContMDiffConstSMul {n : ℕ∞ω} :
    ContMDiffConstSMul 𝓘(ℝ) n (Multiplicative ℤ) (PeriodLine p) where
  contMDiff_const_smul m := by
    simp_rw [smul_def]
    exact (contMDiff_ofReal p n).comp
      ((contMDiff_id.add contMDiff_const).comp (contMDiff_ofReal_symm p n))

/-! ### The orbit space -/

/-- Two points of `PeriodLine p` lie in one orbit exactly when the real numbers they represent have
the same image in `AddCircle p`. -/
theorem orbitRel_iff {s t : PeriodLine p} :
    MulAction.orbitRel (Multiplicative ℤ) (PeriodLine p) s t ↔
      ((ofReal p).symm s : AddCircle p) = (ofReal p).symm t := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, QuotientAddGroup.eq,
    AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨-n.toAdd, by simp [neg_smul]⟩
  · rintro ⟨k, hk⟩
    refine ⟨Multiplicative.ofAdd (-k), (ofReal p).symm.injective ?_⟩
    simp only [ofReal_symm_smul, toAdd_ofAdd, neg_smul, hk]
    abel

/-- The orbit space of the action of `Multiplicative ℤ` on `PeriodLine p` is homeomorphic to
`AddCircle p`. -/
def quotientHomeomorph :
    MulAction.orbitRel.Quotient (Multiplicative ℤ) (PeriodLine p) ≃ₜ AddCircle p :=
  Homeomorph.Quotient.congr
    { toEquiv := (ofReal p).symm
      continuous_toFun := continuous_ofReal_symm p
      continuous_invFun := continuous_ofReal p }
    fun _ _ ↦ (orbitRel_iff p).trans Quotient.eq

/-- The orbit of `t` corresponds to the image of `t` in `AddCircle p`. -/
@[simp]
theorem quotientHomeomorph_mk (t : PeriodLine p) :
    quotientHomeomorph p (Quotient.mk _ t) = ((ofReal p).symm t : AddCircle p) := (rfl)

/-- The image of `t` in `AddCircle p` corresponds to the orbit of `t`. -/
@[simp]
theorem quotientHomeomorph_symm_coe (t : ℝ) :
    (quotientHomeomorph p).symm (t : AddCircle p) = Quotient.mk _ (ofReal p t) := (rfl)

variable [hp : Fact (0 < p)]

/-- For positive `p`, the action is free: a translation by a nonzero multiple of `p` has no fixed
point. -/
instance instIsCancelSMul : IsCancelSMul (Multiplicative ℤ) (PeriodLine p) where
  left_cancel' n s t h := by
    simpa using congrArg (ofReal p).symm h
  right_cancel' m n t h := by
    have h' : m.toAdd • p = n.toAdd • p := by simpa using congrArg (ofReal p).symm h
    exact Multiplicative.toAdd.injective (smul_left_injective ℤ hp.out.ne' h')

/-- For positive `p`, the action is properly discontinuous: only finitely many integers translate a
compact set to meet another compact set. -/
instance instProperlyDiscontinuousSMul :
    ProperlyDiscontinuousSMul (Multiplicative ℤ) (PeriodLine p) where
  finite_disjoint_inter_image {K L} hK hL := by
    -- If `n • t ∈ L` for some `t ∈ K`, then `n • p` is the difference of a point of `L` and a
    -- point of `K`, which lies in a compact set.
    have hC : IsCompact ((fun x ↦ (ofReal p).symm x.1 - (ofReal p).symm x.2) '' L ×ˢ K) :=
      (hL.prod hK).image
        (((continuous_ofReal_symm p).comp continuous_fst).sub
          ((continuous_ofReal_symm p).comp continuous_snd))
    have hfin := tendsto_cofinite_cocompact_iff.mp
      (Int.tendsto_zmultiplesHom_cofinite hp.out.ne') _ hC
    refine (hfin.preimage Multiplicative.toAdd.injective.injOn).subset fun n hn ↦ ?_
    obtain ⟨_, ⟨t, ht, rfl⟩, hnt⟩ := hn
    exact ⟨(n • t, t), ⟨hnt, ht⟩, by simp⟩

end PeriodLine

end TauCeti

/-! ### The manifold structure of `AddCircle p` -/

namespace AddCircle

open TauCeti PeriodLine

variable (p : ℝ) [Fact (0 < p)]

/-- The charts of `AddCircle p`, transported from the orbit space of the action of
`Multiplicative ℤ` on `PeriodLine p` along `TauCeti.PeriodLine.quotientHomeomorph p`. -/
noncomputable instance instChartedSpace : ChartedSpace ℝ (AddCircle p) :=
  (quotientHomeomorph p).symm.pullbackChartedSpace

/-- The circle `AddCircle p` is an analytic manifold modelled on `ℝ`. -/
instance instIsManifold {n : ℕ∞ω} : IsManifold 𝓘(ℝ) n (AddCircle p) :=
  (quotientHomeomorph p).symm.pullback_isManifold 𝓘(ℝ) n

end AddCircle

namespace TauCeti.PeriodLine

variable (p : ℝ) [Fact (0 < p)]

/-- The orbit space of the action of `Multiplicative ℤ` on `PeriodLine p` is diffeomorphic to
`AddCircle p`. -/
noncomputable def quotientDiffeomorph (n : ℕ∞ω) :
    MulAction.orbitRel.Quotient (Multiplicative ℤ) (PeriodLine p) ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯
      AddCircle p :=
  ((quotientHomeomorph p).symm.pullbackDiffeomorph 𝓘(ℝ) n).symm

/-- The underlying map of `quotientDiffeomorph p n` is `quotientHomeomorph p`. -/
@[simp]
theorem coe_quotientDiffeomorph (n : ℕ∞ω) :
    ⇑(quotientDiffeomorph p n) = quotientHomeomorph p := by
  simp [quotientDiffeomorph]

/-- The underlying map of the inverse of `quotientDiffeomorph p n` is the inverse of
`quotientHomeomorph p`. -/
@[simp]
theorem coe_quotientDiffeomorph_symm (n : ℕ∞ω) :
    ⇑(quotientDiffeomorph p n).symm = (quotientHomeomorph p).symm :=
  (quotientHomeomorph p).symm.coe_pullbackDiffeomorph 𝓘(ℝ) n

end TauCeti.PeriodLine

namespace AddCircle

open TauCeti PeriodLine

variable (p : ℝ) [Fact (0 < p)]

/-- The quotient map `ℝ → AddCircle p` is an analytic local diffeomorphism. -/
theorem isLocalDiffeomorph_coe (n : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) n ((↑) : ℝ → AddCircle p) := by
  have h : ((↑) : ℝ → AddCircle p) =
      quotientDiffeomorph p n ∘ Quotient.mk _ ∘ ofReal p := by
    funext t
    simp
  rw [h]
  intro t
  have h₁ := isLocalDiffeomorph_ofReal p n t
  have h₂ : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) n
      (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) (PeriodLine p))) :=
    isLocalDiffeomorph_quotientMk
  exact h₁.comp _ _ ((h₂ _).comp _ _ ((quotientDiffeomorph p n).isLocalDiffeomorph _))

/-- The quotient map `ℝ → AddCircle p` is analytic. -/
theorem contMDiff_coe (n : ℕ∞ω) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n ((↑) : ℝ → AddCircle p) :=
  (isLocalDiffeomorph_coe p n).contMDiff

variable {p} in
/-- The charts of `AddCircle p` are local lifts to `ℝ`: a chart sends each point of its source to
a real number representing it. -/
theorem coe_apply_of_mem_atlas {c : OpenPartialHomeomorph (AddCircle p) ℝ}
    (hc : c ∈ atlas ℝ (AddCircle p)) {x : AddCircle p} (hx : x ∈ c.source) :
    (c x : AddCircle p) = x := by
  rw [Homeomorph.pullbackChartedSpace_atlas] at hc
  -- A chart of the orbit space is a local section of the orbit projection followed by a chart of
  -- `PeriodLine p`.
  obtain ⟨_, hc, rfl⟩ := hc
  obtain ⟨s, z, rfl, hs⟩ := exists_trans_eq_of_mem_atlas_quotient hc
  rw [Homeomorph.transOpenPartialHomeomorph_source, mem_preimage,
    OpenPartialHomeomorph.trans_source] at hx
  -- The orbit projection undoes the local section, so `quotientHomeomorph p` sends the lifted point
  -- back to `x`.
  have h := congrArg (quotientHomeomorph p) (hs _ hx.1)
  simp only [quotientHomeomorph_mk, Homeomorph.apply_symm_apply] at h
  simp only [Homeomorph.transOpenPartialHomeomorph_apply, OpenPartialHomeomorph.coe_trans,
    Function.comp_apply, chartAt_apply]
  exact h

omit [Fact (0 < p)] in
variable {p} in
/-- The inverse of a local lift of `AddCircle p` to `ℝ` is the quotient map on its target. -/
theorem symm_apply_of_coe_apply {c : OpenPartialHomeomorph (AddCircle p) ℝ}
    (hc : ∀ x ∈ c.source, (c x : AddCircle p) = x) {u : ℝ} (hu : u ∈ c.target) :
    c.symm u = (u : AddCircle p) := by
  rw [← hc _ (c.map_target hu), c.right_inv hu]

variable {p} in
/-- A local lift of `AddCircle p` to `ℝ`, a partial homeomorphism sending each point of its source
to a real number representing it, is a chart of the maximal atlas of `AddCircle p`. -/
theorem mem_maximalAtlas_of_coe_apply {n : ℕ∞ω} {c : OpenPartialHomeomorph (AddCircle p) ℝ}
    (hc : ∀ x ∈ c.source, (c x : AddCircle p) = x) :
    c ∈ IsManifold.maximalAtlas 𝓘(ℝ) n (AddCircle p) := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  exact ⟨((isLocalDiffeomorph_coe p n).comp_contMDiffOn_iff c.continuousOn).1
      (contMDiffOn_id.congr fun x hx ↦ hc x hx),
    (contMDiff_coe p n).contMDiffOn.congr fun _ hu ↦ symm_apply_of_coe_apply hc hu⟩

omit [Fact (0 < p)] in
variable {p} in
/-- Two local lifts of `AddCircle p` to `ℝ` differ, near each point of their common source, by a
fixed integer multiple of `p`. -/
theorem exists_eventuallyEq_add_zsmul {c c' : OpenPartialHomeomorph (AddCircle p) ℝ}
    (hc : ∀ x ∈ c.source, (c x : AddCircle p) = x)
    (hc' : ∀ x ∈ c'.source, (c' x : AddCircle p) = x) {x : AddCircle p} (hx : x ∈ c.source)
    (hx' : x ∈ c'.source) :
    ∃ k : ℤ, c' =ᶠ[𝓝 x] fun y ↦ c y + k • p := by
  have hdiff : ∀ y ∈ c.source ∩ c'.source, ∃ k : ℤ, c' y - c y = k • p := fun y hy ↦ by
    have h : ((c y : ℝ) : AddCircle p) = c' y := by rw [hc y hy.1, hc' y hy.2]
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h)
    exact ⟨k, by rw [hk]; abel⟩
  obtain ⟨k, hk⟩ := hdiff x ⟨hx, hx'⟩
  refine ⟨k, ?_⟩
  -- For `p = 0` the lifts agree on the common source.
  rcases eq_or_ne p 0 with rfl | hp
  · filter_upwards [c.open_source.mem_nhds hx, c'.open_source.mem_nhds hx'] with y hy hy'
    obtain ⟨m, hm⟩ := hdiff y ⟨hy, hy'⟩
    rw [smul_zero] at hm ⊢
    linarith
  have hp' : 0 < |p| := abs_pos.mpr hp
  -- The difference is continuous, so near `x` it stays within `|p|` of `k • p`, and the only
  -- multiple of `p` there is `k • p` itself.
  have hnear : ∀ᶠ y in 𝓝 x, |(c' y - c y) - k • p| < |p| := by
    have h : ContinuousAt (fun y ↦ c' y - c y) x := (c'.continuousAt hx').sub (c.continuousAt hx)
    filter_upwards [h.eventually (Metric.ball_mem_nhds _ hp')] with y hy
    rwa [Real.dist_eq, hk] at hy
  filter_upwards [c.open_source.mem_nhds hx, c'.open_source.mem_nhds hx', hnear]
    with y hy hy' hyk
  obtain ⟨m, hm⟩ := hdiff y ⟨hy, hy'⟩
  have hmk : |((m - k : ℤ) : ℝ)| < 1 := by
    rw [hm, ← sub_smul, zsmul_eq_mul, abs_mul] at hyk
    exact (mul_lt_iff_lt_one_left hp').mp hyk
  have hmk' : |m - k| < 1 := by exact_mod_cast hmk
  rw [← sub_eq_zero.mp (Int.abs_lt_one_iff.mp hmk'), ← hm]
  abel

/-! ### The additive Lie group structure -/

/-- The circle `AddCircle p` is an analytic additive Lie group: the quotient map `ℝ → AddCircle p`
is a surjective additive local diffeomorphism. -/
instance instLieAddGroup {n : ℕ∞ω} : LieAddGroup 𝓘(ℝ) n (AddCircle p) :=
  (isLocalDiffeomorph_coe p n).lieAddGroup (QuotientAddGroup.mk' _) QuotientAddGroup.mk_surjective

/-- The quotient map `ℝ → AddCircle p` has derivative the identity of `ℝ`, the tangent spaces of
`AddCircle p` being read in its charts, which are local real lifts. -/
theorem hasMFDerivAt_coe (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) t (ContinuousLinearMap.id ℝ ℝ) := by
  -- The chart `c` at the image of `t` is a local real lift, so near `t` the quotient map read in
  -- `c` is the translation by a fixed multiple of `p`.
  have hσ := isLocalDiffeomorph_coe p ⊤ t
  set c := chartAt ℝ (t : AddCircle p)
  obtain ⟨k, hk⟩ := exists_eventuallyEq_add_zsmul (c := hσ.localInverse.toOpenPartialHomeomorph)
    (c' := c) (fun y hy ↦ hσ.localInverse_right_inv hy) (fun y hy ↦ coe_apply_of_mem_atlas
      (chart_mem_atlas ℝ _) hy) hσ.localInverse_mem_source (mem_chart_source ℝ _)
  have hc : (c ∘ ((↑) : ℝ → AddCircle p)) =ᶠ[𝓝 t] fun u ↦ u + k • p := by
    filter_upwards [hk.comp_tendsto (contMDiff_coe p 0).continuous.continuousAt,
      hσ.localInverse_eventuallyEq_left] with u h₁ h₂
    simp only [Function.comp_apply, id] at h₁ h₂ ⊢
    rw [h₁]
    exact congrArg (· + k • p) h₂
  refine ⟨(contMDiff_coe p 0).continuous.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
    Set.range_id, hasFDerivWithinAt_univ, extChartAt_coe, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.id_comp, Function.comp_id, id_eq]
  convert ((hasFDerivAt_id t).add_const (k • p)).congr_of_eventuallyEq hc using 1
  -- The derivative carries the identifications `tangentSpaceCastModel` of the tangent spaces with
  -- the model `ℝ`, which are the identity by definition.
  ext
  rfl

/-- The derivative of the quotient map `ℝ → AddCircle p` is the identity of `ℝ`. -/
@[simp]
theorem mfderiv_coe (t : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) t = ContinuousLinearMap.id ℝ ℝ :=
  (hasMFDerivAt_coe p t).mfderiv

variable {p} in
/-- If `f : ℝ → ℝ` has derivative `f'` at `t`, the curve `s ↦ x + [f s]` of `AddCircle p` has
velocity `f'` at `t`, read in the tangent line of `AddCircle p`. -/
theorem hasMFDerivAt_add_coe_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t)
    (x : AddCircle p) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s ↦ x + (f s : AddCircle p)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight f') := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  -- The curve is the image of the real curve `s ↦ a + f s` under the quotient map, whose
  -- derivative is the identity.
  have h : (fun s ↦ (a : AddCircle p) + (f s : AddCircle p)) =
      ((↑) : ℝ → AddCircle p) ∘ fun s ↦ a + f s :=
    funext fun s ↦ (coe_add p a (f s)).symm
  rw [h]
  exact ((hasMFDerivAt_coe p (a + f t)).comp t
    (hf.const_add a).hasFDerivAt.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.id_comp _)

variable {p} in
/-- **The derivative of a continuous lift.** If `Θ : ℝ → ℝ` is continuous at `s` and the curve
`u ↦ [Θ u]` of `AddCircle p` has velocity `w` at `s`, read in the tangent line of `AddCircle p`,
then `Θ` has derivative `w` at `s`. -/
theorem hasDerivAt_of_hasMFDerivAt_coe_comp {Θ : ℝ → ℝ} {s w : ℝ} (hΘ : ContinuousAt Θ s)
    (h : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun u ↦ (Θ u : AddCircle p)) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight w)) :
    HasDerivAt Θ w s := by
  -- The quotient map has derivative the identity, which is its own left inverse.
  have h' := HasMFDerivWithinAt.of_comp_of_leftInverse (L := ContinuousLinearMap.id ℝ ℝ)
    (hasMFDerivAt_coe p (Θ s)).hasMFDerivWithinAt hΘ.continuousWithinAt (s := univ)
    h.hasMFDerivWithinAt fun _ ↦ rfl
  rw [hasMFDerivWithinAt_univ] at h'
  exact hasDerivAt_iff_hasFDerivAt.2
    (hasMFDerivAt_iff_hasFDerivAt.1 (h'.congr_mfderiv (ContinuousLinearMap.id_comp _)))

variable {p} in
/-- At the image of `t`, a map out of `AddCircle p` has the derivative of its
periodic lift at `t`. -/
theorem mfderiv_comp_coe {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] {g : AddCircle p → N} {t : ℝ} :
    mfderiv 𝓘(ℝ) I' (g ∘ (↑)) t = mfderiv 𝓘(ℝ) I' g (t : AddCircle p) := by
  by_cases hg : MDifferentiableAt 𝓘(ℝ) I' g (t : AddCircle p)
  · rw [mfderiv_comp t hg (hasMFDerivAt_coe p t).mdifferentiableAt, mfderiv_coe]
    -- Composing with the identity of `ℝ`, read as the tangent space at `t`, changes nothing.
    rfl
  -- Near `t`, `g` is `g ∘ (↑)` after a local inverse of the quotient map, so `g ∘ (↑)` is not
  -- differentiable at `t` either, and both derivatives vanish by convention.
  have hgc : ¬MDifferentiableAt 𝓘(ℝ) I' (g ∘ (↑)) t :=
    ((isLocalDiffeomorph_coe p 1 t).mdifferentiableAt_comp_iff one_ne_zero).not.mpr hg
  rw [mfderiv_zero_of_not_mdifferentiableAt hg, mfderiv_zero_of_not_mdifferentiableAt hgc]
  -- Both `TangentSpace`s unfold to `ℝ`, so the two zero maps coincide.
  rfl

variable {p} in
/-- If the lift `f ∘ (↑)` of a function `f` on `AddCircle p` with values in a normed space has
derivative `c` at `t`, the differential of `f` at the image of `t` is `u ↦ u • c`, the tangent
line of `AddCircle p` being read in its charts as `ℝ`. -/
theorem mvfderiv_eq_smulRight_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : AddCircle p → F} {c : F} {t : ℝ}
    (h : HasDerivAt (f ∘ (↑)) c t) :
    mvfderiv 𝓘(ℝ) f (t : AddCircle p) = (1 : ℝ →L[ℝ] ℝ).smulRight c := by
  rw [mvfderiv, ← mfderiv_comp_coe, h.hasFDerivAt.hasMFDerivAt.mfderiv]
  -- The tangent lines of `ℝ` and of the circle are `ℝ` by definition, and so is the
  -- identification `NormedSpace.fromTangentSpace`.
  rfl

variable {p} in
/-- A local lift of `AddCircle p` to `ℝ` has derivative the identity of `ℝ` at each point of its
source. -/
theorem mfderiv_of_coe_apply {c : OpenPartialHomeomorph (AddCircle p) ℝ}
    (hc : ∀ x ∈ c.source, (c x : AddCircle p) = x) {x : AddCircle p} (hx : x ∈ c.source) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) c x = ContinuousLinearMap.id ℝ ℝ := by
  have hd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) c x :=
    ((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_of_coe_apply (n := 1) hc)).contMDiffAt
      (c.open_source.mem_nhds hx)).mdifferentiableAt one_ne_zero
  -- The quotient map undoes `c` near `x`, and has derivative the identity.
  have hid : ((↑) : ℝ → AddCircle p) ∘ c =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (c.open_source.mem_nhds hx) hc
  have h := mfderiv_comp x (hasMFDerivAt_coe p (c x)).mdifferentiableAt hd
  rw [hid.mfderiv_eq, mfderiv_id, mfderiv_coe] at h
  exact h.symm

variable {p} in
/-- The extended charts of `AddCircle p` are local lifts to `ℝ`: an extended chart sends each point
of its source to a real number representing it. -/
theorem coe_extChartAt_apply (x : AddCircle p) {y : AddCircle p}
    (hy : y ∈ (extChartAt 𝓘(ℝ) x).source) : (extChartAt 𝓘(ℝ) x y : AddCircle p) = y := by
  simpa using coe_apply_of_mem_atlas (chart_mem_atlas ℝ x) (by simpa using hy)

variable {p} in
/-- The extended chart of `AddCircle p` at `x` sends `x` to a real number representing it. -/
theorem coe_extChartAt_self (x : AddCircle p) : (extChartAt 𝓘(ℝ) x x : AddCircle p) = x :=
  coe_extChartAt_apply x (mem_extChartAt_source x)

section LocalLift

variable {p} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- **Smooth local lifts to `ℝ`.** A `C^n` map `g` into `AddCircle p` is, near each point `x`, the
class of a `C^n` real function: on the open neighbourhood `g ⁻¹' (chartAt ℝ (g x)).source` of `x`,
the function `extChartAt 𝓘(ℝ) (g x) ∘ g` is `C^n` and represents `g`. -/
theorem exists_contMDiffOn_coe_comp_eq {n : ℕ∞ω} {g : N → AddCircle p} (hg : ContMDiff I 𝓘(ℝ) n g)
    (x : N) : ∃ W : Set N, IsOpen W ∧ x ∈ W ∧ ∃ f : N → ℝ, ContMDiffOn I 𝓘(ℝ) n f W ∧
      ∀ y ∈ W, (f y : AddCircle p) = g y := by
  refine ⟨g ⁻¹' (chartAt ℝ (g x)).source,
    (chartAt ℝ (g x)).open_source.preimage hg.continuous, mem_chart_source ℝ (g x),
    extChartAt 𝓘(ℝ) (g x) ∘ g, ?_, fun y hy ↦ coe_extChartAt_apply (g x) (by simpa using hy)⟩
  exact (contMDiffOn_extChartAt (n := n)).comp hg.contMDiffOn fun y hy ↦ hy

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]

/-- A map on `AddCircle p × X` is `C^n` if its composite with the quotient map
`ℝ × X → AddCircle p × X` is. -/
theorem contMDiff_of_comp_prodMap_coe {n : ℕ∞ω} {f : AddCircle p × X → N}
    (hf : ContMDiff (𝓘(ℝ).prod I') I n (f ∘ Prod.map ((↑) : ℝ → AddCircle p) id)) :
    ContMDiff (𝓘(ℝ).prod I') I n f :=
  (((isLocalDiffeomorph_coe p n).prodMap
    (Diffeomorph.refl I' X n).isLocalDiffeomorph).contMDiff_comp_iff
      (QuotientAddGroup.mk_surjective.prodMap Function.surjective_id) le_rfl).1 hf

/-- A map on `X × AddCircle p` is `C^n` if its composite with the quotient map
`X × ℝ → X × AddCircle p` is. -/
theorem contMDiff_of_comp_prodMap_id_coe {n : ℕ∞ω} {f : X × AddCircle p → N}
    (hf : ContMDiff (I'.prod 𝓘(ℝ)) I n (f ∘ Prod.map id ((↑) : ℝ → AddCircle p))) :
    ContMDiff (I'.prod 𝓘(ℝ)) I n f :=
  (((Diffeomorph.refl I' X n).isLocalDiffeomorph.prodMap
    (isLocalDiffeomorph_coe p n)).contMDiff_comp_iff
      (Function.surjective_id.prodMap QuotientAddGroup.mk_surjective) le_rfl).1 hf

end LocalLift

variable {p} in
/-- On its target, the inverse of an extended chart of `AddCircle p` is the quotient map
`ℝ → AddCircle p`. -/
theorem extChartAt_symm_apply (x : AddCircle p) {z : ℝ} (hz : z ∈ (extChartAt 𝓘(ℝ) x).target) :
    (extChartAt 𝓘(ℝ) x).symm z = (z : AddCircle p) := by
  simpa using symm_apply_of_coe_apply
    (fun y hy ↦ coe_apply_of_mem_atlas (chart_mem_atlas ℝ x) hy) (by simpa using hz)

/-- On its target, the inverse of an extended chart of a torus `∀ i, AddCircle (p i)` is the
coordinatewise quotient map. -/
theorem extChartAt_pi_symm_apply {ι : Type*} [Fintype ι] {p : ι → ℝ} [∀ i, Fact (0 < p i)]
    (x : ∀ i, AddCircle (p i)) {y : ι → ℝ}
    (hy : y ∈ (extChartAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) x).target) :
    (extChartAt (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) x).symm y =
      fun i ↦ (y i : AddCircle (p i)) := by
  rw [extChartAt_pi] at hy ⊢
  rw [PartialEquiv.pi_symm_apply]
  exact funext fun i ↦ extChartAt_symm_apply (x i) (hy i (Set.mem_univ i))

variable {p} in
/-- The extended chart of `AddCircle p` at the class of `w` sends it to a representative
`w + j • p` of that class. -/
theorem exists_extChartAt_coe_self_eq_add_zsmul (w : ℝ) :
    ∃ j : ℤ, extChartAt 𝓘(ℝ) (w : AddCircle p) w = w + j • p := by
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (QuotientAddGroup.eq.mp (coe_extChartAt_self (w : AddCircle p)))
  exact ⟨-j, by rw [neg_smul, hj]; abel⟩

variable {p} in
/-- An extended chart of `AddCircle p`, read along the quotient map `ℝ → AddCircle p`, is near
each point of the preimage of its source a translation by an integer multiple of the period. -/
theorem exists_eventually_extChartAt_coe_eq_add_zsmul (y : AddCircle p) {u : ℝ}
    (hu : (u : AddCircle p) ∈ (extChartAt 𝓘(ℝ) y).source) :
    ∃ k : ℤ, ∀ᶠ v : ℝ in 𝓝 u, extChartAt 𝓘(ℝ) y (v : AddCircle p) = v + k • p := by
  -- Compare the chart with the local inverse of the quotient map on `(u - p / 2, u + p / 2)`.
  have hp : (0 : ℝ) < p := Fact.out
  set e := openPartialHomeomorphCoe p (u - p / 2)
  have hu' : u ∈ e.source := ⟨by linarith, by linarith⟩
  have hsrc : e u ∈ (chartAt ℝ y).source := by
    rwa [← extChartAt_source 𝓘(ℝ)]
  obtain ⟨k, hk⟩ := exists_eventuallyEq_add_zsmul (c := e.symm) (c' := chartAt ℝ y)
    (fun a _ ↦ by rw [openPartialHomeomorphCoe_symm_apply, coe_equivIco])
    (fun a ha ↦ coe_apply_of_mem_atlas (chart_mem_atlas ℝ y) ha)
    (e.map_source hu') hsrc
  refine ⟨k, ?_⟩
  filter_upwards [continuous_quotient_mk'.continuousAt.eventually hk,
    e.open_source.mem_nhds hu'] with v hv hve
  have hinv : e.symm (v : AddCircle p) = v := e.left_inv hve
  rw [extChartAt_coe, Function.comp_apply, modelWithCornersSelf_coe, id]
  exact hv.trans (congrArg (· + k • p) hinv)

variable {p} in
/-- At each point of its target, the inverse of an extended chart of `AddCircle p` has derivative
the identity of `ℝ`: near that point it is the quotient map `ℝ → AddCircle p`. -/
theorem mfderiv_extChartAt_symm (x : AddCircle p) {z : ℝ}
    (hz : z ∈ (extChartAt 𝓘(ℝ) x).target) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) x).symm z = ContinuousLinearMap.id ℝ ℝ := by
  have h : (extChartAt 𝓘(ℝ) x).symm =ᶠ[𝓝 z] ((↑) : ℝ → AddCircle p) := by
    filter_upwards [isOpen_extChartAt_target x |>.mem_nhds hz] with u hu
    exact extChartAt_symm_apply x hu
  rw [h.mfderiv_eq, mfderiv_coe]
  -- The identification `tangentSpaceCast` of tangent spaces at equal points is the identity.
  rfl

variable {p} in
/-- A `C^k` map out of `AddCircle p`, precomposed with the quotient map `ℝ → AddCircle p` and read
in a chart of its target, is `C^k`. -/
theorem contDiffAt_chartAt_comp_coe {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace N] [ChartedSpace E' N] {k : ℕ∞ω} {f : AddCircle p → N} {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E') k f t) :
    ContDiffAt ℝ k (fun s : ℝ ↦ chartAt E' (f t) (f s)) t := by
  have h := (contMDiffAt_iff.1 (hf.comp t ((contMDiff_coe p k) t))).2
  simpa [Function.comp_def, contDiffWithinAt_univ] using h

variable {p} in
/-- A map out of `AddCircle p` with derivative `L`, precomposed with the quotient map
`ℝ → AddCircle p` and read in a chart of its target, has derivative `L`. -/
theorem hasFDerivAt_chartAt_comp_coe {E' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace N] [ChartedSpace E' N] {f : AddCircle p → N} {t : ℝ} {L : ℝ →L[ℝ] E'}
    (hf : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E') f t L) :
    HasFDerivAt (fun s : ℝ ↦ chartAt E' (f t) (f s)) L t := by
  have h := (hf.comp t (hasMFDerivAt_coe p t)).2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, Set.range_id,
    hasFDerivWithinAt_univ] at h
  -- The tangent spaces are the model spaces, and the casts between them are identities.
  convert h using 1
  · funext s
    simp
  · ext
    rfl
  · rfl

/-! ### Maps between circles lifting maps of `ℝ` -/

section Lift

variable {p} {q : ℝ} [Fact (0 < q)]

/-- **Circle maps read in charts.** Read in the extended charts at `x` and `y`, a map `f` of
circles with a continuous lift `F` is near each tested point `F` plus an integer multiple of the
period of the target. -/
theorem exists_extChartAt_comp_eventuallyEq_add_zsmul {f : AddCircle p → AddCircle q}
    {F : ℝ → ℝ} (hF : Continuous F) (hfF : ∀ x : ℝ, f x = F x) {x : AddCircle p}
    {y : AddCircle q} {z : ℝ} (hz : z ∈ (extChartAt 𝓘(ℝ) x).target)
    (hy : f z ∈ (extChartAt 𝓘(ℝ) y).source) :
    ∃ k : ℤ, extChartAt 𝓘(ℝ) y ∘ f ∘ (extChartAt 𝓘(ℝ) x).symm =ᶠ[𝓝 z]
      fun w ↦ F w + k • q := by
  rw [hfF] at hy
  obtain ⟨k, hk⟩ := exists_eventually_extChartAt_coe_eq_add_zsmul y hy
  refine ⟨k, ?_⟩
  filter_upwards [(isOpen_extChartAt_target x).mem_nhds hz, hF.continuousAt.eventually hk]
    with w hw hwk
  rw [Function.comp_apply, Function.comp_apply, extChartAt_symm_apply x hw, hfF]
  exact hwk

/-- Read in charts, a map of circles with a continuous lift `F` has the iterated derivatives of
positive order of `F`. -/
theorem iteratedFDerivWithin_extChartAt_comp_of_lift {f : AddCircle p → AddCircle q}
    {F : ℝ → ℝ} (hF : Continuous F) (hfF : ∀ x : ℝ, f x = F x) {x : AddCircle p}
    {y : AddCircle q} {z : ℝ} (hz : z ∈ (extChartAt 𝓘(ℝ) x).target)
    (hy : f z ∈ (extChartAt 𝓘(ℝ) y).source) {m : ℕ} (hm : m ≠ 0) :
    iteratedFDerivWithin ℝ m (extChartAt 𝓘(ℝ) y ∘ f ∘ (extChartAt 𝓘(ℝ) x).symm)
      (extChartAt 𝓘(ℝ) x).target z = iteratedFDeriv ℝ m F z := by
  obtain ⟨k, hk⟩ := exists_extChartAt_comp_eventuallyEq_add_zsmul hF hfF hz hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [iteratedFDerivWithin_of_isOpen _ (isOpen_extChartAt_target x) hz,
    (Filter.EventuallyEq.iteratedFDeriv ℝ hk _).eq_of_nhds,
    TauCeti.iteratedFDeriv_succ_add_const]

/-- A map `g : AddCircle p → AddCircle q` lifting a `C^n` map `f : ℝ → ℝ`, in the sense that
`g ∘ (↑) = (↑) ∘ f`, is `C^n`. -/
theorem contMDiff_of_comp_coe_eq {n : ℕ∞ω} {g : AddCircle p → AddCircle q} {f : ℝ → ℝ}
    (h : g ∘ (↑) = (↑) ∘ f) (hf : ContDiff ℝ n f) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n g := by
  rw [← (isLocalDiffeomorph_coe p n).contMDiff_comp_iff QuotientAddGroup.mk_surjective le_rfl, h]
  exact (contMDiff_coe q n).comp hf.contMDiff

/-- Conversely, a continuous lift `f : ℝ → ℝ` of a `C^n` map `g : AddCircle p → AddCircle q`, in
the sense that `g ∘ (↑) = (↑) ∘ f`, is `C^n`, since the quotient map is a local diffeomorphism. -/
theorem contDiff_of_comp_coe_eq {n : ℕ∞ω} {g : AddCircle p → AddCircle q} {f : ℝ → ℝ}
    (h : g ∘ (↑) = (↑) ∘ f) (hf : Continuous f) (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n g) :
    ContDiff ℝ n f := by
  refine contMDiff_iff_contDiff.1 (((isLocalDiffeomorph_coe q n).comp_contMDiff_iff hf).1 ?_)
  rw [← h]
  exact hg.comp (contMDiff_coe p n)

/-- A map `g : AddCircle p → AddCircle q` lifting a map `f : ℝ → ℝ`, in the sense that
`g ∘ (↑) = (↑) ∘ f`, has at the image of `t` the derivative of `f` at `t`. -/
theorem hasMFDerivAt_of_comp_coe_eq {g : AddCircle p → AddCircle q} {f : ℝ → ℝ}
    {f' : ℝ →L[ℝ] ℝ} {t : ℝ} (h : g ∘ (↑) = (↑) ∘ f) (hf : HasFDerivAt f f' t) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) g (t : AddCircle p) f' := by
  -- Near the image of `t`, `g` is `(↑) ∘ f ∘ σ` for a local inverse `σ` of the quotient map.
  have hσ := isLocalDiffeomorph_coe p 1 t
  have hg : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) g (t : AddCircle p) := by
    have h₀ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (((↑) : ℝ → AddCircle q) ∘ f ∘ hσ.localInverse)
        (t : AddCircle p) :=
      (hasMFDerivAt_coe q _).mdifferentiableAt.comp_of_eq (hy := rfl)
        (hf := hf.differentiableAt.mdifferentiableAt.comp_of_eq
          (hf := hσ.contMDiffAt_localInverse.mdifferentiableAt one_ne_zero)
          (hy := hσ.localInverse_left_inv hσ.localInverse_mem_target))
    refine h₀.congr_of_eventuallyEq ?_
    filter_upwards [hσ.localInverse_eventuallyEq_right] with y hy
    simp only [Function.comp_apply, id] at hy ⊢
    exact (congrArg g hy).symm.trans (congrFun h _)
  have hlift : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (g ∘ (↑)) t f' := by
    rw [h]
    exact (hasMFDerivAt_coe q (f t)).comp t hf.hasMFDerivAt
  rw [← mfderiv_comp_coe.symm.trans hlift.mfderiv]
  exact hg.hasMFDerivAt

end Lift

/-- Every translation of `AddCircle p` has derivative the identity of `ℝ`. -/
@[simp]
theorem mfderiv_add_right (a x : AddCircle p) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (· + a) x = ContinuousLinearMap.id ℝ ℝ := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact (hasMFDerivAt_of_comp_coe_eq (g := (· + (s : AddCircle p))) (f := (· + s))
    (funext fun u ↦ (coe_add p u s).symm)
    ((hasFDerivAt_id t).add_const s)).mfderiv

/-- Multiplication by an integer `k` on `AddCircle p` has derivative multiplication by `k`, with its
sign, at every point. -/
@[simp]
theorem mfderiv_zsmul (k : ℤ) (x : AddCircle p) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun y : AddCircle p ↦ k • y) x = k • ContinuousLinearMap.id ℝ ℝ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  -- Multiplication by `k` lifts multiplication by `k` on `ℝ`.
  exact (hasMFDerivAt_of_comp_coe_eq (funext fun u ↦ (QuotientAddGroup.mk_zsmul _ u k).symm)
    ((hasFDerivAt_id t).const_smul k)).mfderiv

end AddCircle

/-! ### Functions on a circle lifting periodic functions -/

namespace Function.Periodic

variable {p : ℝ} [Fact (0 < p)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}

/-- The lift of a `p`-periodic function to `AddCircle p` is `C^n` exactly when the function is. -/
theorem contMDiff_lift_iff (hf : Periodic f p) {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) n hf.lift ↔ ContDiff ℝ n f := by
  rw [← (AddCircle.isLocalDiffeomorph_coe p n).contMDiff_comp_iff QuotientAddGroup.mk_surjective
    le_rfl, hf.lift_comp_coe, contMDiff_iff_contDiff]

/-- The lift of a `C^n` periodic function to the circle is `C^n`. -/
theorem contMDiff_lift (hf : Periodic f p) {n : ℕ∞ω} (h : ContDiff ℝ n f) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) n hf.lift :=
  hf.contMDiff_lift_iff.2 h

end Function.Periodic

namespace AddCircle

open TauCeti PeriodLine

variable (p : ℝ) [Fact (0 < p)]

/-! ### Rescaling the period -/

variable (q r : ℝ) [Fact (0 < q)] [Fact (0 < r)]

/-- The rescaling `AddCircle p ≃ AddCircle q` sending the class of `t` to the class of
`t * (p⁻¹ * q)`, as an analytic diffeomorphism. It is `AddCircle.equivAddCircle`, the descent of
multiplication by `p⁻¹ * q` on `ℝ`. -/
noncomputable def diffeomorphAddCircle (n : ℕ∞ω) :
    AddCircle p ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle q where
  toEquiv := (equivAddCircle p q (Fact.out : 0 < p).ne' (Fact.out : 0 < q).ne').toEquiv
  contMDiff_toFun := contMDiff_of_comp_coe_eq rfl (contDiff_id.mul contDiff_const)
  contMDiff_invFun := contMDiff_of_comp_coe_eq rfl (contDiff_id.mul contDiff_const)

/-- The underlying map of `diffeomorphAddCircle p q n` is `AddCircle.equivAddCircle`. -/
theorem coe_diffeomorphAddCircle (n : ℕ∞ω) :
    ⇑(diffeomorphAddCircle p q n) =
      equivAddCircle p q (Fact.out : 0 < p).ne' (Fact.out : 0 < q).ne' := (rfl)

/-- The rescaling sends the class of `t` to the class of `t * (p⁻¹ * q)`. -/
@[simp]
theorem diffeomorphAddCircle_apply_mk (n : ℕ∞ω) (t : ℝ) :
    diffeomorphAddCircle p q n t = (t * (p⁻¹ * q) : ℝ) := (rfl)

/-- The underlying homeomorphism of `diffeomorphAddCircle p q n` is
`AddCircle.homeomorphAddCircle`. -/
@[simp]
theorem toHomeomorph_diffeomorphAddCircle (n : ℕ∞ω) :
    (diffeomorphAddCircle p q n).toHomeomorph =
      homeomorphAddCircle p q (Fact.out : 0 < p).ne' (Fact.out : 0 < q).ne' := (rfl)

/-- The inverse of the rescaling from `AddCircle p` to `AddCircle q` is the rescaling back. -/
@[simp]
theorem diffeomorphAddCircle_symm (n : ℕ∞ω) :
    (diffeomorphAddCircle p q n).symm = diffeomorphAddCircle q p n := (rfl)

/-- The rescaling is additive. -/
@[simp]
theorem diffeomorphAddCircle_add (n : ℕ∞ω) (x y : AddCircle p) :
    diffeomorphAddCircle p q n (x + y) =
      diffeomorphAddCircle p q n x + diffeomorphAddCircle p q n y := by
  simp only [coe_diffeomorphAddCircle, map_add]

/-- The rescaling commutes with integer multiplication. -/
@[simp]
theorem diffeomorphAddCircle_zsmul (n : ℕ∞ω) (k : ℤ) (x : AddCircle p) :
    diffeomorphAddCircle p q n (k • x) = k • diffeomorphAddCircle p q n x := by
  simp only [coe_diffeomorphAddCircle, map_zsmul]

/-- Rescaling `AddCircle p` to its own period is the identity. -/
@[simp]
theorem diffeomorphAddCircle_self (n : ℕ∞ω) :
    diffeomorphAddCircle p p n = Diffeomorph.refl 𝓘(ℝ) (AddCircle p) n := by
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp [(Fact.out : 0 < p).ne']

/-- Rescaling from `AddCircle p` to `AddCircle q` and then to `AddCircle r` is the rescaling from
`AddCircle p` to `AddCircle r`. -/
@[simp]
theorem diffeomorphAddCircle_trans (n : ℕ∞ω) :
    (diffeomorphAddCircle p q n).trans (diffeomorphAddCircle q r n) =
      diffeomorphAddCircle p r n := by
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [Diffeomorph.coe_trans, Function.comp_apply, diffeomorphAddCircle_apply_mk]
  congr 1
  field_simp [(Fact.out : 0 < q).ne']

/-- Rescaling a point of `AddCircle p` to `AddCircle q` and then to `AddCircle r` is rescaling it
from `AddCircle p` to `AddCircle r`, whatever the smoothness exponents of the two rescalings. -/
@[simp]
theorem diffeomorphAddCircle_apply_diffeomorphAddCircle (n m : ℕ∞ω) (x : AddCircle p) :
    diffeomorphAddCircle q r m (diffeomorphAddCircle p q n x) = diffeomorphAddCircle p r n x :=
  DFunLike.congr_fun (diffeomorphAddCircle_trans p q r n) x

/-- The rescaling from `AddCircle p` to `AddCircle q` has derivative multiplication by `p⁻¹ * q`
at every point. -/
@[simp]
theorem mfderiv_diffeomorphAddCircle (n : ℕ∞ω) (x : AddCircle p) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (diffeomorphAddCircle p q n) x =
      (p⁻¹ * q) • ContinuousLinearMap.id ℝ ℝ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact (hasMFDerivAt_of_comp_coe_eq (funext (diffeomorphAddCircle_apply_mk p q n))
    ((hasFDerivAt_id t).mul_const (p⁻¹ * q))).mfderiv

/-! ### The quotient map of a torus of two circles -/

omit [Fact (0 < p)] [Fact (0 < q)] in
/-- The quotient map `ℝ × ℝ → AddCircle p × AddCircle q` is surjective. -/
theorem prodMap_coe_surjective :
    Function.Surjective (Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q)) :=
  QuotientAddGroup.mk_surjective.prodMap QuotientAddGroup.mk_surjective

/-- The quotient map `ℝ × ℝ → AddCircle p × AddCircle q` is an analytic local diffeomorphism. -/
theorem isLocalDiffeomorph_prodMap_coe (n : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) n
      (Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q)) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact (isLocalDiffeomorph_coe p n).prodMap (isLocalDiffeomorph_coe q n)

/-- The quotient map `ℝ × ℝ → AddCircle p × AddCircle q` has derivative the identity of `ℝ × ℝ`,
the tangent spaces of both circles being read in their charts. -/
theorem hasMFDerivAt_prodMap_coe (z : ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ))
      (Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q)) z
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
  -- The product of the identity derivatives of the two factors is the identity of `ℝ × ℝ`.
  have hid : (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    ext <;> simp
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  refine ((hasMFDerivAt_coe p z.1).prodMap (hasMFDerivAt_coe q z.2)).congr_mfderiv ?_
  rw [mfderiv_coe, mfderiv_coe]
  exact hid

/-- The derivative of the quotient map `ℝ × ℝ → AddCircle p × AddCircle q` is the identity of
`ℝ × ℝ`. -/
@[simp]
theorem mfderiv_prodMap_coe (z : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ))
        (Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q)) z =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
  (hasMFDerivAt_prodMap_coe p q z).mfderiv

variable {p q} in
/-- At the image of `z`, the differential of a vector-valued function `σ` on
`AddCircle p × AddCircle q` is the derivative of its lift to `ℝ × ℝ`. -/
theorem mvfderiv_prodMap_coe_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {σ : AddCircle p × AddCircle q → F} {z : ℝ × ℝ}
    (hσ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, F) σ
      (Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q) z)) (v : ℝ × ℝ) :
    mvfderiv (𝓘(ℝ).prod 𝓘(ℝ)) σ
        (Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q) z) v =
      fderiv ℝ (σ ∘ Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q)) z v := by
  have hπ := hasMFDerivAt_prodMap_coe p q z
  have h := mvfderiv_comp_apply z hσ hπ.mdifferentiableAt v
  rw [hπ.mfderiv, mvfderiv_eq_fderiv] at h
  exact h.symm

end AddCircle
