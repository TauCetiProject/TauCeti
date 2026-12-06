/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.Topology.MetricSpace.SphericallyComplete
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.Normed.Module.Seminorm.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Nonarchimedean
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Weakly convergent sequences in nonarchimedean locally convex spaces

Over a spherically complete normed field `K`, sequential convergence in a locally convex `K`-space
defined by a family of nonarchimedean seminorms agrees with weak sequential convergence: a sequence
`u : ℕ → V` converges to `x` if and only if `f (u n) → f x` for every continuous linear functional
`f : StrongDual K V` (`WithSeminorms.tendsto_iff_forall_strongDual_tendsto_of_isNonarchimedean`),
equivalently if and only if `toWeakSpace K V (u n) → toWeakSpace K V x`
(`WithSeminorms.tendsto_toWeakSpace_iff_of_isNonarchimedean`).

The argument reduces to each continuous nonarchimedean seminorm `q`: endowing `V` with the
ultrapseudometric seminormed structure induced by `q`, every continuous functional for `q` is
continuous for the original topology on `V`, so the seminormed nonarchimedean Schur property applies
and yields `q (u n - x) → 0`
(`Seminorm.tendsto_zero_of_forall_strongDual_tendsto_of_isNonarchimedean`).

## Main results

* `Seminorm.tendsto_zero_of_forall_strongDual_tendsto_of_isNonarchimedean`: a continuous
  nonarchimedean seminorm sends every weakly null sequence to zero.
* `WithSeminorms.tendsto_iff_forall_strongDual_tendsto_of_isNonarchimedean`: sequential
  convergence in a locally convex space defined by nonarchimedean seminorms is equivalent to
  convergence under every continuous linear functional.
* `WithSeminorms.tendsto_toWeakSpace_iff_of_isNonarchimedean`: sequential convergence in
  `WeakSpace K V` is equivalent to convergence in `V`.

## References

* G. Dospinescu and A.-C. Le Bras, *Revêtements du demi-plan de Drinfeld et correspondance de
  Langlands p-adique*, Ann. of Math. 186 (2017), 321–411, Lemme 5.10.
* P. Schneider, *Nonarchimedean Functional Analysis*, Springer, 2002, §9, Proposition 9.9.
* C. Perez-Garcia and W. H. Schikhof, *Locally Convex Spaces over Non-Archimedean Valued Fields*,
  Cambridge Studies in Advanced Mathematics 119, Cambridge University Press, 2010, Chapter 4.
-/

public section

open Filter Topology

namespace Seminorm

section Helper

-- `Carrier V` is a type synonym for `V` used to equip `V` with the `SeminormedAddCommGroup`
-- (and hence `TopologicalSpace`) induced by a single seminorm `q` without clashing with the
-- existing locally convex `TopologicalSpace V` instance.
private structure Carrier (V : Type*) where
  val : V

private def carrierEquiv (V : Type*) : Carrier V ≃ V where
  toFun := Carrier.val
  invFun := Carrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance {V : Type*} [AddCommGroup V] : AddCommGroup (Carrier V) :=
  (carrierEquiv V).addCommGroup

private def carrierAddEquiv (V : Type*) [AddCommGroup V] : Carrier V ≃+ V where
  toEquiv := carrierEquiv V
  map_add' _ _ := rfl

private instance {K V : Type*} [Semiring K] [AddCommGroup V] [Module K V] :
    Module K (Carrier V) :=
  (carrierAddEquiv V).module K

end Helper

section Nonarchimedean

variable {K V : Type*} [NormedField K] [TauCeti.SphericallyCompleteSpace K]
  [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- Over a spherically complete normed field, every continuous nonarchimedean seminorm on a
topological vector space sends weakly null sequences to zero. -/
theorem tendsto_zero_of_forall_strongDual_tendsto_of_isNonarchimedean
    (q : Seminorm K V) (hq_na : IsNonarchimedean q) (hq_cont : Continuous q) {u : ℕ → V}
    (hu : ∀ f : StrongDual K V, Tendsto (fun n ↦ f (u n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ q (u n)) atTop (𝓝 0) := by
  let e : V ≃ₗ[K] Carrier V := ((carrierAddEquiv V).linearEquiv K).symm
  let q' : Seminorm K (Carrier V) := q.comp e.symm.toLinearMap
  let _ : SeminormedAddCommGroup (Carrier V) := q'.toAddGroupSeminorm.toSeminormedAddCommGroup
  have hnorm' (x : Carrier V) : ‖x‖ = q' x := q'.norm_toSeminormedAddCommGroup x
  let _ : NormedSpace K (Carrier V) := ⟨fun a x ↦ by
    rw [hnorm', hnorm']
    exact (map_smul_eq_mul q' a x).le⟩
  have _ : IsUltrametricDist (Carrier V) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y ↦ by
      simpa only [hnorm', q', Seminorm.comp_apply, LinearEquiv.coe_toLinearMap, map_add] using
        hq_na (e.symm x) (e.symm y)
  have hnorm (x : V) : ‖e x‖ = q x := by
    rw [hnorm']
    simp only [q', Seminorm.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have he_cont : Continuous e := by
    refine continuous_of_continuousAt_zero e.toLinearMap ?_
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [LinearEquiv.coe_toLinearMap, hnorm, map_zero] using hq_cont.tendsto 0
  let eCLM : V →L[K] Carrier V := ⟨e.toLinearMap, he_cont⟩
  have hweak : ∀ f : StrongDual K (Carrier V),
      Tendsto (fun n ↦ f (e (u n))) atTop (𝓝 0) := fun f ↦ hu (f.comp eCLM)
  have hlim : Tendsto (fun n ↦ e (u n)) atTop (𝓝 0) :=
    (TauCeti.tendsto_iff_forall_strongDual_tendsto_of_sphericallyComplete (K := K)).2 fun f ↦ by
      rw [map_zero]
      exact hweak f
  simpa only [hnorm, norm_zero] using hlim.norm

end Nonarchimedean

end Seminorm

namespace WithSeminorms

variable {K V ι : Type*} [NormedField K] [TauCeti.SphericallyCompleteSpace K]
  [AddCommGroup V] [Module K V] [TopologicalSpace V] {p : SeminormFamily K V ι}

/-- **Nonarchimedean Schur property for locally convex spaces**: over a spherically complete
normed field, a sequence in a locally convex space defined by a family of nonarchimedean seminorms
converges if and only if every continuous linear functional converges along it. -/
theorem tendsto_iff_forall_strongDual_tendsto_of_isNonarchimedean (hp : WithSeminorms p)
    (hp_na : ∀ i, IsNonarchimedean (p i)) {u : ℕ → V} {x : V} :
    Tendsto u atTop (𝓝 x) ↔ ∀ f : StrongDual K V, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) := by
  refine ⟨fun h f ↦ (f.continuous.tendsto x).comp h, fun h ↦ ?_⟩
  have : IsTopologicalAddGroup V := hp.isTopologicalAddGroup
  rw [hp.tendsto_nhds_iff_tendsto_zero]
  intro i
  refine (p i).tendsto_zero_of_forall_strongDual_tendsto_of_isNonarchimedean (hp_na i)
    (hp.continuous_seminorm i) fun f ↦ ?_
  simpa only [map_sub, sub_self] using (h f).sub_const (f x)

/-- Over a spherically complete normed field, a sequence in a locally convex space defined by a
family of nonarchimedean seminorms converges in `WeakSpace K V` if and only if it converges in the
original topology. -/
theorem tendsto_toWeakSpace_iff_of_isNonarchimedean (hp : WithSeminorms p)
    (hp_na : ∀ i, IsNonarchimedean (p i)) {u : ℕ → V} {x : V} :
    Tendsto (fun n ↦ toWeakSpace K V (u n)) atTop (𝓝 (toWeakSpace K V x)) ↔
      Tendsto u atTop (𝓝 x) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.trans
    (hp.tendsto_iff_forall_strongDual_tendsto_of_isNonarchimedean hp_na).symm

end WithSeminorms
