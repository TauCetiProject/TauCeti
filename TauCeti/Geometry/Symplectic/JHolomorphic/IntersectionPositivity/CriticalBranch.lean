/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Perturbation
import Mathlib.Analysis.Complex.Tietze
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Isolating
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.Prod.Difference
import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional
import TauCeti.Analysis.Normed.Module.GeneralPosition
import TauCeti.Analysis.Normed.Operator.Determinant
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.Geometry.Symplectic.JHolomorphic.Coincidence
import TauCeti.LinearAlgebra.Complex.Coprod
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.LinearMap.Coprod
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Positivity of local intersections of pseudoholomorphic discs, critical branches included

Let `J` be an almost complex structure on `ℂ²`, not necessarily integrable, and let `u₁` and `u₂`
be `J`-holomorphic discs with `u₁(a) = u₂(b) = x₀`, where `J(x₀) = i`. This normalization makes
the orientation of `ℂ²` induced by `J` at `x₀` the standard one; some such orientation condition
is needed. If the intersection is isolated, its local index, the local index at `(a, b)` of the
map `(z, w) ↦ u₁(z) - u₂(w)` for the same orientation of `ℂ²` on source and target, is positive
(`TauCeti.localIndex_pos_of_eventually_eq_sub_of_cauchyRiemann`). Neither disc is assumed to be
immersed, and either may be multiply covered. When one of the two is immersed, positivity follows
from the similarity principle in coordinates adapted to it
(`TauCeti.localIndex_pos_of_cauchyRiemann`); at a common critical point there are no such
coordinates.

In a frame of a four-dimensional space `V` that carries `J` at the intersection point to `i`, the
same holds for discs in `V`, so an isolated intersection of two pseudoholomorphic discs in `V`,
possibly critical, persists under every uniformly small perturbation of the difference
(`TauCeti.exists_pos_forall_exists_eq_zero_of_cauchyRiemann`), because an isolated zero of nonzero
local index does
(`TauCeti.HomologicalOrientation.exists_pos_forall_exists_mem_ball_apply_eq_of_localIndex_ne_zero`).
In particular an isolated intersection of two perturbed discs persists when the parameters of the
perturbations move a little (`TauCeti.IsCauchyRiemannPerturbation.eventually_exists_mem_apply_eq`).

If `J` is of class `C⁴` near `x₀`, two refinements hold. The local index at an isolated intersection
is at least two if one of the two discs is critical there
(`TauCeti.one_lt_localIndex_of_eventually_eq_sub_of_cauchyRiemann`). Further, if all other
intersections near `(a, b)` are isolated, then so is `(a, b)`, even if both discs are critical; in
a frame as above this holds for discs in any real four-dimensional space `V`
(`TauCeti.eventually_ne_of_eventually_isolated_of_cauchyRiemann`).

## Proof

Perturb the two discs through `J`-holomorphic discs with the same centres, moving their first jets
by small vectors `v₁` and `v₂` (`TauCeti.exists_isCauchyRiemannPerturbation`). Away from the centres
the difference `u₁(z; v₁) - u₂(w; v₂)` is a submersion in all variables together, so by Sard's
theorem its zeros other than `(a, b)` are transverse for a dense set of `(v₁, v₂)`. At `(a, b)`
itself, which remains a zero, the derivative depends only on the two first jets, which are
independent over `ℂ` for a suitable choice in this dense set. At each of these transverse zeros the
derivative is a real isomorphism from `(ℂ², i)` to `(ℂ², J)` that is complex linear, and `J` is
close to `i` there because `J(x₀) = i`, so the local index is `1`. The local degree on a small ball
about `(a, b)` is unchanged by the perturbation. Hence the local index is the number of zeros of
the perturbed difference in this ball, which is at least one
(`TauCeti.HomologicalOrientation.localIndex_pos_of_forall_exists`).

The same perturbations show that the local degree of `u₁(z; v₁) - u₂(w; v₂)` on the ball is at least
the number of isolated zeros there, for every small `(v₁, v₂)` without zeros on the sphere: isolated
zeros persist when the parameters are moved to a regular value. If `u₂` is critical at `b`, then for
some small `v₂` the disc `u₂(·; v₂)` passes through `x₀` a second time near `b`
(`TauCeti.IsCauchyRiemannPerturbation.exists_apply_eq_center`), so the perturbed difference has two
zeros and the local index is at least two. If isolated zeros of `u₁(z) - u₂(w)` accumulated at
`(a, b)`, then their number in a ball would be unbounded, while it is at most the local degree.

## Main results

* `TauCeti.localIndex_pos_of_eventually_eq_sub_of_cauchyRiemann`: the local index of an isolated
  intersection of two pseudoholomorphic discs in `ℂ²` at a point `x₀` with `J(x₀) = i` is
  positive, for the same orientation of `ℂ²` on source and target.
* `TauCeti.exists_pos_forall_exists_eq_zero_of_cauchyRiemann`: in dimension four, an isolated
  intersection of two pseudoholomorphic discs, possibly critical, persists under every uniformly
  small perturbation.
* `TauCeti.IsCauchyRiemannPerturbation.eventually_exists_mem_apply_eq`: an isolated intersection of
  two perturbed discs persists under a small change of the parameters.
* `TauCeti.one_lt_localIndex_of_eventually_eq_sub_of_cauchyRiemann`: the local index is at least two
  if the second disc is critical at the intersection.
* `TauCeti.eventually_ne_of_eventually_isolated_of_cauchyRiemann`: in dimension four, isolated
  intersections of two pseudoholomorphic discs do not accumulate at an intersection.

## References

* D. McDuff, *The local behaviour of holomorphic curves in almost complex 4-manifolds*,
  J. Differential Geom. 34 (1991), 143–164.
* M. J. Micallef and B. White, *The structure of branch points in minimal surfaces and in
  pseudoholomorphic curves*, Ann. of Math. 141 (1995), 35–85.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.6 and Appendix E.
-/

public section

noncomputable section

open Complex Filter Function Metric Module Set TopologicalSpace
open scoped Topology

namespace TauCeti

/-! ### Transversality for the perturbed discs -/

/-- Every nonempty open set of pairs of perturbations contains a pair in a given dense set which
makes two given vectors of `ℂ²` linearly independent. -/
private theorem exists_mem_linearIndependent {S : Set ((ℂ × ℂ) × ℂ × ℂ)} (hS : Dense S)
    {N : Set ((ℂ × ℂ) × ℂ × ℂ)} (hNo : IsOpen N) (hN : N.Nonempty) (a₁ a₂ : ℂ × ℂ) :
    ∃ v ∈ N, v ∈ S ∧ LinearIndependent ℂ ![a₁ + v.1, a₂ + v.2] := by
  -- The perturbations making the two vectors independent form a dense open set.
  let L : Set ((ℂ × ℂ) × ℂ × ℂ) := {v | LinearIndependent ℂ ![a₁ + v.1, a₂ + v.2]}
  have hL : L = (fun v ↦ (a₁, a₂) + v) ⁻¹' {w | LinearIndependent ℂ ![w.1, w.2]} := rfl
  have hLo : IsOpen L := by
    rw [hL]
    have hc : Continuous fun w : (ℂ × ℂ) × ℂ × ℂ ↦ ![w.1, w.2] :=
      continuous_fst.matrixVecCons (continuous_snd.matrixVecCons continuous_const)
    exact (isOpen_setOfPred_linearIndependent.preimage hc).preimage (by fun_prop)
  have hLd : Dense L := by
    let e := (Homeomorph.addLeft ((a₁, a₂) : (ℂ × ℂ) × ℂ × ℂ)).trans Homeomorph.finTwoArrow.symm
    have he : L = e ⁻¹' {w | LinearIndependent ℂ w} := by
      ext v
      simp only [L, e, mem_preimage, mem_ofPred_eq, Homeomorph.trans_apply, Homeomorph.coe_addLeft,
        Homeomorph.finTwoArrow_symm_apply, Prod.fst_add, Prod.snd_add]
    rw [he]
    exact (dense_setOfPred_linearIndependent (by simp [one_add_one_eq_two])).preimage e.isOpenMap
  obtain ⟨v, ⟨hvN, hvL⟩, hvS⟩ := hS.inter_open_nonempty _ (hNo.inter hLo)
    (hLd.inter_open_nonempty _ hNo hN)
  exact ⟨v, hvN, hvS, hvL⟩

/-- The difference of two perturbed discs, as a function of the points and the perturbations. -/
private def perturbedDiff {V : Type*} [Sub V] (Φ₁ Φ₂ : V → ℂ → V) (p : (ℂ × ℂ) × V × V) : V :=
  Φ₁ p.2.1 p.1.1 - Φ₂ p.2.2 p.1.2

section PerturbedDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : V → V →L[ℝ] V}
  {u₁ u₂ : ℂ → V} {a b : ℂ} {r c₁ c₂ : ℝ} {Φ₁ Φ₂ : V → ℂ → V}

private theorem contDiffAt_perturbedDiff (h₁ : IsCauchyRiemannPerturbation J u₁ a r c₁ Φ₁)
    (h₂ : IsCauchyRiemannPerturbation J u₂ b r c₂ Φ₂) {q : ℂ × ℂ} (hq : q ∈ ball (a, b) r)
    {v : V × V} (hv : v ∈ ball 0 r) : ContDiffAt ℝ 1 (perturbedDiff Φ₁ Φ₂) (q, v) := by
  rw [← ball_prod_same] at hq
  rw [← Prod.mk_zero_zero, ← ball_prod_same] at hv
  have hp₁ : ContDiff ℝ 1 fun p : (ℂ × ℂ) × V × V ↦ (p.2.1, p.1.1) := by fun_prop
  have hp₂ : ContDiff ℝ 1 fun p : (ℂ × ℂ) × V × V ↦ (p.2.2, p.1.2) := by fun_prop
  exact ((h₁.contDiffAt hv.1 hq.1).comp (q, v) hp₁.contDiffAt).sub
    ((h₂.contDiffAt hv.2 hq.2).comp (q, v) hp₂.contDiffAt)

/-- Away from the centres, the difference of the perturbed discs is a submersion. -/
private theorem surjective_fderiv_perturbedDiff [FiniteDimensional ℝ V] (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (h₁ : IsCauchyRiemannPerturbation J u₁ a r c₁ Φ₁)
    (h₂ : IsCauchyRiemannPerturbation J u₂ b r c₂ Φ₂)
    {q : ℂ × ℂ} (hq : q ∈ ball (a, b) r) (hqab : q ≠ (a, b)) {v : V × V} (hv : v ∈ ball 0 r) :
    Surjective (fderiv ℝ (perturbedDiff Φ₁ Φ₂) (q, v)) := by
  have hG := (contDiffAt_perturbedDiff h₁ h₂ hq hv).differentiableAt one_ne_zero
  rw [← ball_prod_same] at hq
  rw [← Prod.mk_zero_zero, ← ball_prod_same] at hv
  -- Vary only the perturbation of a disc whose point is away from its centre.
  rcases not_and_or.1 (fun h ↦ hqab (Prod.ext h.1 h.2) : ¬ (q.1 = a ∧ q.2 = b)) with hz | hw
  · refine hG.surjective_fderiv_of_comp (f := fun x ↦ (q, (x, v.2))) (by fun_prop) ?_
    have he : perturbedDiff Φ₁ Φ₂ ∘ (fun x ↦ (q, (x, v.2))) = fun x ↦ Φ₁ x q.1 - Φ₂ v.2 q.2 := by
      funext x
      simp only [comp_apply, perturbedDiff]
    rw [he, fderiv_sub_const]
    exact h₁.surjective_fderiv hc₁ hv.1 hq.1 hz
  · refine hG.surjective_fderiv_of_comp (f := fun x ↦ (q, (v.1, x))) (by fun_prop) ?_
    have he : perturbedDiff Φ₁ Φ₂ ∘ (fun x ↦ (q, (v.1, x))) = fun x ↦ Φ₁ v.1 q.1 - Φ₂ x q.2 := by
      funext x
      simp only [comp_apply, perturbedDiff]
    rw [he, fderiv_const_sub]
    intro y
    obtain ⟨x, hx⟩ := h₂.surjective_fderiv hc₂ hv.2 hq.2 hw (-y)
    exact ⟨x, by rw [neg_apply, hx, neg_neg]⟩

/-- Near every parameter, the perturbed difference is uniformly close on a compact set to the one at
this parameter. -/
private theorem eventually_forall_norm_perturbedDiff_sub_lt
    (h₁ : IsCauchyRiemannPerturbation J u₁ a r c₁ Φ₁)
    (h₂ : IsCauchyRiemannPerturbation J u₂ b r c₂ Φ₂) {K : Set (ℂ × ℂ)}
    (hK : IsCompact K) (hKr : K ⊆ ball (a, b) r) {v₀ : V × V} (hv₀ : v₀ ∈ ball 0 r)
    {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ v in 𝓝 v₀, ∀ q ∈ K, ‖perturbedDiff Φ₁ Φ₂ (q, v) - perturbedDiff Φ₁ Φ₂ (q, v₀)‖ < β := by
  have hc (q) (hq : q ∈ K) :
      ContinuousAt (uncurry fun v q ↦ perturbedDiff Φ₁ Φ₂ (q, v)) (v₀, q) :=
    (contDiffAt_perturbedDiff h₁ h₂ (hKr hq) hv₀).continuousAt.comp_of_eq
      continuous_swap.continuousAt rfl
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hK.tendstoUniformlyOn_of_continuousAt hc) β hβ]
    with v hv q hq
  simpa [dist_eq_norm'] using hv q hq

end PerturbedDiff

/-! ### Counting the intersections of a perturbation -/

/-- At a transverse intersection of two discs which are holomorphic for a complex structure `K`
there, close to `i`, the local index is one. -/
private theorem localIndex_eq_one_of_injective_coprod {n : ℕ} (hn : finrank ℝ (ℂ × ℂ) = n)
    (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) n) {g : C(ℂ × ℂ, ℂ × ℂ)} {ψ₁ ψ₂ : ℂ → ℂ × ℂ}
    {q : ℂ × ℂ} {K : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hg : ∀ᶠ p in 𝓝 q, g p = ψ₁ p.1 - ψ₂ p.2)
    (h₁ : DifferentiableAt ℝ ψ₁ q.1) (h₂ : DifferentiableAt ℝ ψ₂ q.2)
    (hKK : ∀ v, K (K v) = -v)
    (hK : ∀ D : ℂ × ℂ →L[ℝ] ℂ × ℂ, (∀ v, D (I • v) = K (D v)) → Injective D → 0 < D.det)
    (hCR₁ : fderiv ℝ ψ₁ q.1 1 + K (fderiv ℝ ψ₁ q.1 I) = 0)
    (hCR₂ : fderiv ℝ ψ₂ q.2 1 + K (fderiv ℝ ψ₂ q.2 I) = 0)
    (hinj : Injective ((fderiv ℝ ψ₁ q.1).coprod (-fderiv ℝ ψ₂ q.2))) :
    o.localIndex o g q = 1 := by
  have hD : HasFDerivAt g ((fderiv ℝ ψ₁ q.1).coprod (-fderiv ℝ ψ₂ q.2)) q :=
    (h₁.hasFDerivAt.comp_fst_sub_comp_snd h₂.hasFDerivAt).congr_of_eventuallyEq hg
  have hlin (ψ : ℂ →L[ℝ] ℂ × ℂ) (h : ψ 1 + K (ψ I) = 0) (z : ℂ) : ψ (I * z) = K (ψ z) :=
    (LinearMap.forall_apply_I_mul_eq_iff (ψ : ℂ →ₗ[ℝ] ℂ × ℂ)
      (A := (K : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)) hKK).2 h z
  have hdet := hK _ (fun v ↦ by
    simp [hlin _ hCR₁, hlin _ hCR₂]) hinj
  rw [o.localIndex_eq_sign_det hn hD hdet.ne', sign_pos hdet, SignType.coe_one]

section Pair

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {u₁ u₂ : ℂ → ℂ × ℂ} {a b : ℂ} {r c₁ c₂ : ℝ}
  {Φ₁ Φ₂ : ℂ × ℂ → ℂ → ℂ × ℂ}

/-- **The perturbed intersections count one.** Let the perturbation `v` be regular away from the
centre and let the perturbed first jets at the centre be independent. Then every intersection of
the perturbed discs at which `J` is close to `i` has local index one. -/
private theorem localIndex_perturbedDiff_eq_one {n : ℕ} (hn : finrank ℝ (ℂ × ℂ) = n)
    (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) n) (h₁ : IsCauchyRiemannPerturbation J u₁ a r c₁ Φ₁)
    (h₂ : IsCauchyRiemannPerturbation J u₂ b r c₂ Φ₂) (hJ₁ : ∀ v, J (u₁ a) v = I • v)
    {U : Set ((ℂ × ℂ) × (ℂ × ℂ) × ℂ × ℂ)}
    {v : (ℂ × ℂ) × ℂ × ℂ} (hv : v ∈ ball 0 r)
    (hreg : IsRegularParameterOn (perturbedDiff Φ₁ Φ₂) U 0 v)
    (hind : LinearIndependent ℂ ![fderiv ℝ u₁ a 1 + v.1, fderiv ℝ u₂ b 1 + v.2])
    {q : ℂ × ℂ} (hq : q ∈ ball (a, b) r) (hqU : q ≠ (a, b) → (q, v) ∈ U)
    {g : C(ℂ × ℂ, ℂ × ℂ)} (hg : ∀ᶠ p in 𝓝 q, g p = perturbedDiff Φ₁ Φ₂ (p, v)) (hgq : g q = 0)
    (hKK : ∀ w, J (Φ₁ v.1 q.1) (J (Φ₁ v.1 q.1) w) = -w)
    (hK : ∀ D : ℂ × ℂ →L[ℝ] ℂ × ℂ, (∀ w, D (I • w) = J (Φ₁ v.1 q.1) (D w)) →
      Injective D → 0 < D.det) :
    o.localIndex o g q = 1 := by
  have hq0 : perturbedDiff Φ₁ Φ₂ (q, v) = 0 := hg.self_of_nhds ▸ hgq
  have heq : Φ₁ v.1 q.1 = Φ₂ v.2 q.2 := sub_eq_zero.1 hq0
  have hG := ((contDiffAt_perturbedDiff h₁ h₂ hq hv).differentiableAt one_ne_zero).hasFDerivAt
  have hq' := hq
  have hv' := hv
  rw [← ball_prod_same] at hq'
  rw [← Prod.mk_zero_zero, ← ball_prod_same] at hv'
  have hd₁ := h₁.differentiableAt hv'.1 hq'.1
  have hd₂ := h₂.differentiableAt hv'.2 hq'.2
  have hCR₁ := h₁.cauchyRiemann _ hv'.1 _ hq'.1
  have hCR₂ := h₂.cauchyRiemann _ hv'.2 _ hq'.2
  refine localIndex_eq_one_of_injective_coprod hn o (ψ₁ := Φ₁ v.1) (ψ₂ := Φ₂ v.2) hg hd₁ hd₂ hKK hK
    hCR₁ (heq ▸ hCR₂) ?_
  by_cases hqab : q = (a, b)
  · subst hqab
    -- Both discs pass through the point where `J` is `i`.
    have hab : u₁ a = u₂ b := by rwa [h₁.apply_center _ hv'.1, h₂.apply_center _ hv'.2] at heq
    rw [h₁.apply_center _ hv'.1, hJ₁] at hCR₁
    rw [h₂.apply_center _ hv'.2, ← hab, hJ₁] at hCR₂
    refine (LinearMap.injective_coprod_neg_iff _ _).2
      ((LinearMap.injective_coprod_iff_linearIndependent_apply_one
        (ψ₁ := (fderiv ℝ (Φ₁ v.1) a : ℂ →ₗ[ℝ] ℂ × ℂ)) (ψ₂ := (fderiv ℝ (Φ₂ v.2) b : ℂ →ₗ[ℝ] ℂ × ℂ))
        hCR₁ hCR₂).2 ?_)
    simpa only [ContinuousLinearMap.coe_coe, h₁.fderiv_center_one _ hv'.1,
      h₂.fderiv_center_one _ hv'.2] using hind
  · have hs := isRegularParameterOn_iff.1 hreg q (hqU hqab) hq0
    have he : (fderiv ℝ (perturbedDiff Φ₁ Φ₂) (q, v)).comp (.inl ℝ (ℂ × ℂ) ((ℂ × ℂ) × ℂ × ℂ)) =
        (fderiv ℝ (Φ₁ v.1) q.1).coprod (-fderiv ℝ (Φ₂ v.2) q.2) :=
      (hG.comp (f := fun p : ℂ × ℂ ↦ (p, v)) q (hasFDerivAt_prodMk_left q v)).unique
        (hd₁.hasFDerivAt.comp_fst_sub_comp_snd hd₂.hasFDerivAt)
    rw [he] at hs
    exact (LinearMap.injective_iff_surjective
      (f := ((fderiv ℝ (Φ₁ v.1) q.1).coprod (-fderiv ℝ (Φ₂ v.2) q.2) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).2 hs

/-- The unperturbed difference. -/
private theorem perturbedDiff_zero (h₁ : IsCauchyRiemannPerturbation J u₁ a r c₁ Φ₁)
    (h₂ : IsCauchyRiemannPerturbation J u₂ b r c₂ Φ₂) (q : ℂ × ℂ) :
    perturbedDiff Φ₁ Φ₂ (q, 0) = u₁ q.1 - u₂ q.2 := by
  simp [perturbedDiff, h₁.zero_apply, h₂.zero_apply]

/-- The difference of two perturbed discs extends continuously from a smaller closed ball. -/
private theorem exists_eq_perturbedDiff (h₁ : IsCauchyRiemannPerturbation J u₁ a r c₁ Φ₁)
    (h₂ : IsCauchyRiemannPerturbation J u₂ b r c₂ Φ₂) {s : ℝ} (hsr : s < r)
    {v : (ℂ × ℂ) × ℂ × ℂ} (hv : v ∈ ball 0 r) :
    ∃ g : C(ℂ × ℂ, ℂ × ℂ), ∀ q ∈ closedBall (a, b) s, g q = perturbedDiff Φ₁ Φ₂ (q, v) := by
  have hcont : ContinuousOn (fun q ↦ perturbedDiff Φ₁ Φ₂ (q, v)) (closedBall (a, b) s) :=
    fun q hq ↦ (ContinuousAt.comp (x := q) (g := perturbedDiff Φ₁ Φ₂) (f := fun q ↦ (q, v))
      (contDiffAt_perturbedDiff h₁ h₂ (closedBall_subset_ball hsr hq) hv).continuousAt
      (by fun_prop)).continuousWithinAt
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (Y := ℂ × ℂ) isClosed_closedBall
    ⟨_, hcont.domRestrict⟩
  exact ⟨g, fun q hq ↦ congr($hg ⟨q, hq⟩)⟩

/-- Every nonempty open set of small parameters contains one for which all intersections of the
perturbed discs count one. -/
private theorem exists_mem_localIndex_eq_one {n : ℕ} (hn : finrank ℝ (ℂ × ℂ) = n)
    (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) n) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : IsCauchyRiemannPerturbation J u₁ a r c₁ Φ₁)
    (h₂ : IsCauchyRiemannPerturbation J u₂ b r c₂ Φ₂)
    (hJ₁ : ∀ v, J (u₁ a) v = I • v) {s δ : ℝ} (hsr : s < r)
    (hK : ∀ v ∈ ball (0 : ℂ × ℂ) δ, ∀ z ∈ ball a s, (∀ w, J (Φ₁ v z) (J (Φ₁ v z) w) = -w) ∧
      ∀ D : ℂ × ℂ →L[ℝ] ℂ × ℂ, (∀ w, D (I • w) = J (Φ₁ v z) (D w)) → Injective D → 0 < D.det)
    {O : Set ((ℂ × ℂ) × ℂ × ℂ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOr : O ⊆ ball 0 r)
    (hOδ : O ⊆ ball 0 δ) :
    ∃ v ∈ O, ∃ g : C(ℂ × ℂ, ℂ × ℂ),
      (∀ q ∈ closedBall (a, b) s, g q = perturbedDiff Φ₁ Φ₂ (q, v)) ∧
      ∀ q ∈ ball (a, b) s, g q = 0 → o.localIndex o g q = 1 := by
  have hKr : closedBall (a, b) s ⊆ ball (a, b) r := closedBall_subset_ball hsr
  -- Choose a regular perturbation with independent first jets at the centre.
  let U : Set ((ℂ × ℂ) × (ℂ × ℂ) × ℂ × ℂ) :=
    {p | p.1 ∈ ball (a, b) r ∧ p.1 ≠ (a, b) ∧ p.2 ∈ ball 0 r}
  have hdense : Dense {v | IsRegularParameterOn (perturbedDiff Φ₁ Φ₂) U 0 v} :=
    dense_setOf_isRegularParameterOn (n := 1)
      (fun p hp _ ↦ contDiffAt_perturbedDiff h₁ h₂ hp.1 hp.2.2)
      (fun p hp _ ↦ surjective_fderiv_perturbedDiff hc₁ hc₂ h₁ h₂ hp.1 hp.2.1 hp.2.2) (by simp)
  obtain ⟨v, hvO, hreg, hind⟩ :=
    exists_mem_linearIndependent hdense hO hOne (fderiv ℝ u₁ a 1) (fderiv ℝ u₂ b 1)
  have hvδ := hOδ hvO
  rw [← Prod.mk_zero_zero, ← ball_prod_same] at hvδ
  obtain ⟨g, hg⟩ := exists_eq_perturbedDiff h₁ h₂ hsr (hOr hvO)
  refine ⟨v, hvO, g, hg, fun q hq hgq ↦ ?_⟩
  have hqr := hKr (ball_subset_closedBall hq)
  have hq₁ : q.1 ∈ ball a s := by
    rw [← ball_prod_same] at hq
    exact hq.1
  have hKq := hK v.1 hvδ.1 q.1 hq₁
  refine localIndex_perturbedDiff_eq_one hn o h₁ h₂ hJ₁ (hOr hvO) hreg hind hqr
    (fun h ↦ ⟨hqr, h, hOr hvO⟩) ?_ hgq hKq.1 hKq.2
  filter_upwards [isOpen_ball.mem_nhds hq] with p hp using hg p (ball_subset_closedBall hp)

end Pair

/-! ### Perturbed pairs of discs -/

/-- Two pseudoholomorphic discs in `ℂ²` through a point where `J = i`, each with a family of
perturbations, all with values in an open set where `J` is of class `C^ℓ` and close to `i`. -/
private structure IsPerturbedPair (ℓ : ℕ) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (u₁ u₂ : ℂ → ℂ × ℂ)
    (a b : ℂ) (r c₁ c₂ : ℝ) (Φ₁ Φ₂ : ℂ × ℂ → ℂ → ℂ × ℂ) (Ω : Set (ℂ × ℂ)) : Prop where
  left : IsCauchyRiemannPerturbation J u₁ a r c₁ Φ₁
  right : IsCauchyRiemannPerturbation J u₂ b r c₂ Φ₂
  pos : 0 < r
  pos_left : 0 < c₁
  pos_right : 0 < c₂
  apply_eq : u₁ a = u₂ b
  structure_center (v : ℂ × ℂ) : J (u₁ a) v = I • v
  isOpen : IsOpen Ω
  contDiffOn_structure : ContDiffOn ℝ ℓ J Ω
  sq_eq (x : ℂ × ℂ) (hx : x ∈ Ω) (v : ℂ × ℂ) : J x (J x v) = -v
  det_pos (x : ℂ × ℂ) (hx : x ∈ Ω) (D : ℂ × ℂ →L[ℝ] ℂ × ℂ) (hD : ∀ w, D (I • w) = J x (D w))
    (hinj : Injective D) : 0 < D.det
  mapsTo_left (v : ℂ × ℂ) (hv : v ∈ ball 0 r) : MapsTo (Φ₁ v) (ball a r) Ω
  mapsTo_right (v : ℂ × ℂ) (hv : v ∈ ball 0 r) : MapsTo (Φ₂ v) (ball b r) Ω

/-- Two pseudoholomorphic discs in `ℂ²` through a point where `J = i` have perturbations. -/
private theorem exists_isPerturbedPair {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {u₁ u₂ : ℂ → ℂ × ℂ} {a b : ℂ} (hJ : ContDiffAt ℝ ℓ J (u₁ a))
    (hJi : ∀ v, J (u₁ a) v = I • v) (hJJ : ∀ᶠ x in 𝓝 (u₁ a), ∀ v, J x (J x v) = -v)
    (hu₁ : ContDiffAt ℝ 4 u₁ a)
    (hCR₁ : ∀ᶠ z in 𝓝 a, fderiv ℝ u₁ z 1 + J (u₁ z) (fderiv ℝ u₁ z I) = 0)
    (hu₂ : ContDiffAt ℝ 4 u₂ b)
    (hCR₂ : ∀ᶠ z in 𝓝 b, fderiv ℝ u₂ z 1 + J (u₂ z) (fderiv ℝ u₂ z I) = 0)
    (hab : u₁ a = u₂ b) :
    ∃ r c₁ c₂ Φ₁ Φ₂ Ω, IsPerturbedPair ℓ J u₁ u₂ a b r c₁ c₂ Φ₁ Φ₂ Ω := by
  have hJ3 : ContDiffAt ℝ 3 J (u₁ a) := hJ.of_le (by exact_mod_cast hℓ)
  obtain ⟨r₁, hr₁, c₁, hc₁, Φ₁, h₁⟩ := exists_isCauchyRiemannPerturbation hJ3 hJJ hu₁ hCR₁
  obtain ⟨r₂, hr₂, c₂, hc₂, Φ₂, h₂⟩ := exists_isCauchyRiemannPerturbation (hab ▸ hJ3)
    (hab ▸ hJJ) hu₂ hCR₂
  have hJi' : J (u₁ a) = I • ContinuousLinearMap.id ℝ (ℂ × ℂ) :=
    ContinuousLinearMap.ext fun v ↦ by simpa using hJi v
  have hdet := hJ.continuousAt.eventually (hJi' ▸
    ContinuousLinearMap.eventually_forall_det_pos_of_apply_I_smul (F := ℂ × ℂ))
  obtain ⟨Ω, hΩ, hΩo, hΩa⟩ := _root_.eventually_nhds_iff.1
    ((hJ.eventually (by simp)).and (hJJ.and hdet))
  obtain ⟨δ₁, hδ₁, hm₁⟩ := h₁.exists_pos_forall_mem hr₁ (hΩo.mem_nhds hΩa)
  obtain ⟨δ₂, hδ₂, hm₂⟩ := h₂.exists_pos_forall_mem hr₂ (hΩo.mem_nhds (hab ▸ hΩa))
  have hle₁ : min (min r₁ r₂) (min δ₁ δ₂) ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hle₂ : min (min r₁ r₂) (min δ₁ δ₂) ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨min (min r₁ r₂) (min δ₁ δ₂), c₁, c₂, Φ₁, Φ₂, Ω,
    { left := h₁.mono ((min_le_left _ _).trans (min_le_left _ _))
      right := h₂.mono ((min_le_left _ _).trans (min_le_right _ _))
      pos := lt_min (lt_min hr₁ hr₂) (lt_min hδ₁ hδ₂)
      pos_left := hc₁
      pos_right := hc₂
      apply_eq := hab
      structure_center := hJi
      isOpen := hΩo
      contDiffOn_structure := fun x hx ↦ (hΩ x hx).1.contDiffWithinAt
      sq_eq := fun x hx ↦ (hΩ x hx).2.1
      det_pos := fun x hx ↦ (hΩ x hx).2.2
      mapsTo_left := fun v hv z hz ↦ hm₁ v (ball_subset_ball hle₁ hv) z (ball_subset_ball hle₁ hz)
      mapsTo_right := fun v hv z hz ↦
        hm₂ v (ball_subset_ball hle₂ hv) z (ball_subset_ball hle₂ hz) }⟩

/-- A closed ball about an isolated zero `(a, b)` of `F`, of radius less than `r`, on which `F` is
the difference of two discs. -/
private theorem exists_closedBall_isolating {F : C(ℂ × ℂ, ℂ × ℂ)} {u₁ u₂ : ℂ → ℂ × ℂ} {a b : ℂ}
    {r : ℝ} (hr : 0 < r) (hF : ∀ᶠ q in 𝓝 (a, b), F q = u₁ q.1 - u₂ q.2)
    (hiso : ∀ᶠ q in 𝓝[≠] (a, b), F q ≠ 0) :
    ∃ s > 0, s < r ∧ ∀ q ∈ closedBall (a, b) s, F q = u₁ q.1 - u₂ q.2 ∧ (q ≠ (a, b) → F q ≠ 0) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hF.and (eventually_nhdsWithin_iff.1 hiso))
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hr hε)
  exact ⟨s, hs, hs'.trans_le (min_le_left _ _),
    fun q hq ↦ hball q (closedBall_subset_ball (hs'.trans_le (min_le_right _ _)) hq)⟩

/-- **Positivity of the local intersection index of two pseudoholomorphic discs.** Let `J` be a
field of real endomorphisms of `ℂ²`, of class `C³` near a point `x₀`, with `J(x)² = -1` near `x₀`
and `J(x₀) = i`. Let `u₁` and `u₂` be `J`-holomorphic discs of class `C⁴` near `a` and near `b`,
`∂ₛu + J(u) ∂ₜu = 0`, with `u₁(a) = u₂(b) = x₀`; both may be critical there. If `(a, b)` is an
isolated solution of `u₁(z) = u₂(w)`, then the map `F(z, w) = u₁(z) - u₂(w)` has positive local
index at `(a, b)`, for the same orientation of `ℂ²` on source and target. -/
theorem localIndex_pos_of_eventually_eq_sub_of_cauchyRiemann {n : ℕ} (hn : finrank ℝ (ℂ × ℂ) = n)
    (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) n) {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {u₁ u₂ : ℂ → ℂ × ℂ} {a b : ℂ} (hJ : ContDiffAt ℝ 3 J (u₁ a))
    (hJi : ∀ v, J (u₁ a) v = I • v) (hJJ : ∀ᶠ x in 𝓝 (u₁ a), ∀ v, J x (J x v) = -v)
    (hu₁ : ContDiffAt ℝ 4 u₁ a)
    (hCR₁ : ∀ᶠ z in 𝓝 a, fderiv ℝ u₁ z 1 + J (u₁ z) (fderiv ℝ u₁ z I) = 0)
    (hu₂ : ContDiffAt ℝ 4 u₂ b)
    (hCR₂ : ∀ᶠ z in 𝓝 b, fderiv ℝ u₂ z 1 + J (u₂ z) (fderiv ℝ u₂ z I) = 0)
    (hab : u₁ a = u₂ b) {F : C(ℂ × ℂ, ℂ × ℂ)} (hF : ∀ᶠ q in 𝓝 (a, b), F q = u₁ q.1 - u₂ q.2)
    (hiso : ∀ᶠ q in 𝓝[≠] (a, b), F q ≠ 0) : 0 < o.localIndex o F (a, b) := by
  obtain ⟨r, c₁, c₂, Φ₁, Φ₂, Ω, h⟩ := exists_isPerturbedPair le_rfl hJ hJi hJJ hu₁ hCR₁ hu₂ hCR₂ hab
  -- A closed ball on which `F` is the difference of the discs, with no other intersection.
  obtain ⟨s, hs, hsr, hball⟩ := exists_closedBall_isolating h.pos hF hiso
  have hcl : closure (ball (a, b) s) = closedBall (a, b) s := closure_ball _ hs.ne'
  refine o.localIndex_pos_of_forall_exists o hn (U := ⟨ball (a, b) s, isOpen_ball⟩) (y := 0)
    (hcl ▸ isCompact_closedBall _ _) (mem_ball_self hs) (fun q hq hFq ↦ ?_) fun β hβ ↦ ?_
  · by_contra hne
    exact (hball q (hcl ▸ hq)).2 hne hFq
  · have h₀ : (0 : (ℂ × ℂ) × ℂ × ℂ) ∈ ball 0 r := mem_ball_self h.pos
    have hev := eventually_forall_norm_perturbedDiff_sub_lt h.left h.right
      (isCompact_closedBall (a, b) s) (closedBall_subset_ball hsr) h₀ hβ
    -- Near the intersection point, `J` is close to `i`.
    obtain ⟨v, ⟨hv, hvr⟩, g, hg, hind⟩ := exists_mem_localIndex_eq_one hn o h.pos_left h.pos_right
      h.left h.right h.structure_center hsr (δ := r) (fun v hv z hz ↦
        have hz' := h.mapsTo_left v hv (ball_subset_ball hsr.le hz)
        ⟨h.sq_eq _ hz', h.det_pos _ hz'⟩) (isOpen_interior.inter isOpen_ball)
      ⟨0, mem_interior_iff_mem_nhds.2 hev, h₀⟩ inter_subset_right inter_subset_right
    rw [← Prod.mk_zero_zero, ← ball_prod_same] at hvr
    refine ⟨g, fun q hq ↦ ?_, ⟨(a, b), mem_ball_self hs, ?_⟩,
      fun q hq hgq ↦ zero_lt_one.trans_eq (hind q hq hgq).symm⟩
    · have hq' : q ∈ closedBall (a, b) s := hcl ▸ frontier_subset_closure hq
      rw [(hball q hq').1, hg q hq', ← perturbedDiff_zero h.left h.right]
      exact interior_subset hv q hq'
    · rw [hg _ (mem_closedBall_self hs.le), perturbedDiff, h.left.apply_center _ hvr.1,
        h.right.apply_center _ hvr.2, hab, sub_self]

/-! ### Isolated intersections persist -/

section Persist

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : V → V →L[ℝ] V}

/-- The field of endomorphisms of `ℂ²` read from a field `J` on `V` in a frame `A : ℂ² ≃ V`. -/
private def frameStructure (A : (ℂ × ℂ) ≃L[ℝ] V) (J : V → V →L[ℝ] V) (x : ℂ × ℂ) :
    ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (A.symm : V →L[ℝ] ℂ × ℂ) ∘L J (A x) ∘L (A : ℂ × ℂ →L[ℝ] V)

/-- Read in a frame `A : ℂ² ≃ V` which is complex linear for `J x₀`, a field `J` of class `C^ℓ`
near `x₀` with `J² = -1` there is a field on `ℂ²` with the same properties which is `i` at
`A⁻¹ x₀`, and `J`-holomorphic discs are read as holomorphic discs for it. -/
private theorem frameStructure_props {ℓ : ℕ} {x₀ : V} (A : (ℂ × ℂ) ≃L[ℝ] V)
    (hA : ∀ w, A (I • w) = J x₀ (A w)) (hJ : ContDiffAt ℝ ℓ J x₀)
    (hJJ : ∀ᶠ x in 𝓝 x₀, ∀ v, J x (J x v) = -v) :
    ContDiffAt ℝ ℓ (frameStructure A J) (A.symm x₀) ∧
      (∀ v, frameStructure A J (A.symm x₀) v = I • v) ∧
      (∀ᶠ x in 𝓝 (A.symm x₀), ∀ v, frameStructure A J x (frameStructure A J x v) = -v) ∧
      ∀ (u : ℂ → V) (z : ℂ), fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0 →
        fderiv ℝ (A.symm ∘ u) z 1 +
          frameStructure A J ((A.symm ∘ u) z) (fderiv ℝ (A.symm ∘ u) z I) = 0 := by
  refine ⟨contDiffAt_const.clm_comp ((ContDiffAt.comp (A.symm x₀) (by simpa using hJ)
    A.contDiff.contDiffAt).clm_comp contDiffAt_const), fun v ↦ by simp [frameStructure, ← hA],
    ?_, fun u z h ↦ ?_⟩
  · have h : Tendsto A (𝓝 (A.symm x₀)) (𝓝 x₀) := by
      simpa using A.continuous.tendsto (A.symm x₀)
    filter_upwards [h.eventually hJJ] with x hx v
    simp [frameStructure, hx]
  · rw [A.symm.comp_fderiv]
    simpa [frameStructure] using congr(A.symm $h)

/-- In a frame `A : ℂ² → V` which is complex linear at the intersection point, an isolated
intersection of two pseudoholomorphic discs has positive local index. -/
private theorem localIndex_pos_of_frame {u₁ u₂ : ℂ → V} {a b : ℂ} (A : (ℂ × ℂ) ≃L[ℝ] V)
    (hA : ∀ w, A (I • w) = J (u₁ a) (A w)) (hn : finrank ℝ (ℂ × ℂ) = 4)
    (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) 4) (hJ : ContDiffAt ℝ 3 J (u₁ a))
    (hJJ : ∀ᶠ x in 𝓝 (u₁ a), ∀ v, J x (J x v) = -v) (hu₁ : ContDiffAt ℝ 4 u₁ a)
    (hCR₁ : ∀ᶠ z in 𝓝 a, fderiv ℝ u₁ z 1 + J (u₁ z) (fderiv ℝ u₁ z I) = 0)
    (hu₂ : ContDiffAt ℝ 4 u₂ b)
    (hCR₂ : ∀ᶠ z in 𝓝 b, fderiv ℝ u₂ z 1 + J (u₂ z) (fderiv ℝ u₂ z I) = 0)
    (hab : u₁ a = u₂ b) {F : C(ℂ × ℂ, ℂ × ℂ)}
    (hF : ∀ᶠ q in 𝓝 (a, b), F q = A.symm (u₁ q.1 - u₂ q.2))
    (hiso : ∀ᶠ q in 𝓝[≠] (a, b), F q ≠ 0) : 0 < o.localIndex o F (a, b) := by
  obtain ⟨hJ', hJi', hJJ', hCR'⟩ := frameStructure_props A hA hJ hJJ
  exact localIndex_pos_of_eventually_eq_sub_of_cauchyRiemann hn o hJ' hJi' hJJ'
    (A.symm.contDiff.contDiffAt.comp a hu₁) (hCR₁.mono fun z hz ↦ hCR' u₁ z hz)
    (A.symm.contDiff.contDiffAt.comp b hu₂) (hCR₂.mono fun z hz ↦ hCR' u₂ z hz)
    (congrArg A.symm hab) (hF.mono fun q hq ↦ by rw [hq, map_sub, comp_apply, comp_apply]) hiso

/-- **Isolated intersections of pseudoholomorphic discs persist.** Let `J` be a field of
endomorphisms of a real four-dimensional space, of class `C³` near a point, with `J² = -1` there,
and let `u₁` and `u₂` be `J`-holomorphic discs of class `C⁴` through this point, `u₁(a) = u₂(b)`;
both may be critical there. If `(a, b)` is an isolated solution of `u₁(z) = u₂(w)`, then on some
arbitrarily small ball about `(a, b)` every continuous map uniformly close to
`(z, w) ↦ u₁(z) - u₂(w)` has a zero in this ball. -/
theorem exists_pos_forall_exists_eq_zero_of_cauchyRiemann (hV : finrank ℝ V = 4) {u₁ u₂ : ℂ → V}
    {a b : ℂ} (hJ : ContDiffAt ℝ 3 J (u₁ a)) (hJJ : ∀ᶠ x in 𝓝 (u₁ a), ∀ v, J x (J x v) = -v)
    (hu₁ : ContDiffAt ℝ 4 u₁ a)
    (hCR₁ : ∀ᶠ z in 𝓝 a, fderiv ℝ u₁ z 1 + J (u₁ z) (fderiv ℝ u₁ z I) = 0)
    (hu₂ : ContDiffAt ℝ 4 u₂ b)
    (hCR₂ : ∀ᶠ z in 𝓝 b, fderiv ℝ u₂ z 1 + J (u₂ z) (fderiv ℝ u₂ z I) = 0)
    (hab : u₁ a = u₂ b) (hiso : ∀ᶠ q in 𝓝[≠] (a, b), u₁ q.1 ≠ u₂ q.2) {N : Set (ℂ × ℂ)}
    (hN : N ∈ 𝓝 (a, b)) :
    ∃ s > 0, closedBall (a, b) s ⊆ N ∧ ∃ β > 0, ∀ g : ℂ × ℂ → V,
      ContinuousOn g (closedBall (a, b) s) →
      (∀ q ∈ closedBall (a, b) s, ‖g q - (u₁ q.1 - u₂ q.2)‖ < β) →
        ∃ q ∈ ball (a, b) s, g q = 0 := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by lia)
  have hn : finrank ℝ (ℂ × ℂ) = 4 := by simp [finrank_real_of_complex]
  -- A frame in which `J` is multiplication by `i` at the intersection point.
  obtain ⟨A, hA⟩ := (J (u₁ a)).exists_continuousLinearEquiv_comp_eq_comp_I_smul_of_finrank_eq
    (V := ℂ × ℂ) (by ext v; simpa using hJJ.self_of_nhds v) (hn.trans hV.symm)
  let o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) 4 :=
    Classical.choice (HomologicalOrientation.nonempty_of_simplyConnectedSpace hn)
  -- A closed ball in `N` on which the discs are continuous and meet only at the centre.
  have hc₁ : ∀ᶠ z in 𝓝 a, ContinuousAt u₁ z :=
    ((hu₁.of_le (m := 1) (by norm_num)).eventually (by simp)).mono fun _ h ↦ h.continuousAt
  have hc₂ : ∀ᶠ z in 𝓝 b, ContinuousAt u₂ z :=
    ((hu₂.of_le (m := 1) (by norm_num)).eventually (by simp)).mono fun _ h ↦ h.continuousAt
  obtain ⟨s, hs, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((eventually_mem_set.2 hN).and ((eventually_nhdsWithin_iff.1 hiso).and
      (hc₁.prodMk_nhds hc₂)))
  have hcont : ContinuousOn (fun q : ℂ × ℂ ↦ A.symm (u₁ q.1 - u₂ q.2)) (closedBall (a, b) s) :=
    fun q hq ↦ (A.symm.continuous.continuousAt.comp
      (((hball hq).2.2.1.comp continuousAt_fst).sub
        ((hball hq).2.2.2.comp continuousAt_snd))).continuousWithinAt
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (Y := ℂ × ℂ) isClosed_closedBall
    ⟨_, hcont.domRestrict⟩
  have hF' (q) (hq : q ∈ closedBall (a, b) s) : F q = A.symm (u₁ q.1 - u₂ q.2) :=
    congr($hF ⟨q, hq⟩)
  have hFne (q) (hq : q ∈ closedBall (a, b) s) (h : F q = 0) : q = (a, b) := by
    rw [hF' q hq, map_eq_zero_iff _ A.symm.injective, sub_eq_zero] at h
    exact by_contra fun hne ↦ (hball hq).2.1 hne h
  -- The zero `(a, b)` of the difference has positive local index, so it persists.
  have hs' := closedBall_mem_nhds (a, b) hs
  have hpos : 0 < o.localIndex o F (a, b) :=
    localIndex_pos_of_frame A (fun w ↦ by simpa using congr($hA w).symm) hn o
      hJ hJJ hu₁ hCR₁ hu₂ hCR₂ hab (eventually_of_mem hs' hF') (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hs', self_mem_nhdsWithin] with q hq hne h
        using hne (hFne q hq h))
  have hF0 : F (a, b) = 0 := by rw [hF' _ (mem_closedBall_self hs.le), sub_eq_zero.2 hab, map_zero]
  obtain ⟨β, hβ, hpers⟩ :=
    o.exists_pos_forall_exists_mem_ball_apply_eq_of_localIndex_ne_zero o hn hs hpos.ne'
  refine ⟨s, hs, fun q hq ↦ (hball hq).1, β / (‖(A.symm : V →L[ℝ] ℂ × ℂ)‖ + 1), by positivity,
    fun g hg hgβ ↦ ?_⟩
  obtain ⟨q, hq, hgq⟩ := hpers (A.symm ∘ g) (A.symm.continuous.comp_continuousOn hg) fun q hq ↦ by
    rw [hF' q hq, comp_apply, ← map_sub]
    refine ((A.symm : V →L[ℝ] ℂ × ℂ).le_opNorm _).trans_lt ?_
    have h := (lt_div_iff₀ (by positivity)).1 (hgβ q hq)
    nlinarith [norm_nonneg (g q - (u₁ q.1 - u₂ q.2))]
  exact ⟨q, hq, (map_eq_zero_iff _ A.symm.injective).1 (hgq.trans hF0)⟩

/-- **Isolated intersections of perturbed discs persist.** Let `J` be a field of endomorphisms of a
real four-dimensional space, of class `C⁴` on an open set `Ω` with `J² = -1` there, and let `Φ₁`
and `Φ₂` be families of perturbations of two pseudoholomorphic discs. If the perturbed discs
`Φ₁ v₁` and `Φ₂ v₂` have values in `Ω` and meet at an isolated solution `q` of
`Φ₁ v₁ z = Φ₂ v₂ w`, then for all parameters near `(v₁, v₂)` the perturbed discs meet near `q`. -/
theorem IsCauchyRiemannPerturbation.eventually_exists_mem_apply_eq (hV : finrank ℝ V = 4)
    {u₁ u₂ : ℂ → V} {a b : ℂ} {r c₁ c₂ : ℝ} {Φ₁ Φ₂ : V → ℂ → V}
    (h₁ : IsCauchyRiemannPerturbation J u₁ a r c₁ Φ₁)
    (h₂ : IsCauchyRiemannPerturbation J u₂ b r c₂ Φ₂) {Ω : Set V} (hΩ : IsOpen Ω)
    (hJ : ContDiffOn ℝ 4 J Ω) (hsq : ∀ x ∈ Ω, ∀ w, J x (J x w) = -w) {v : V × V}
    (hv : v ∈ ball 0 r) (hm₁ : MapsTo (Φ₁ v.1) (ball a r) Ω) (hm₂ : MapsTo (Φ₂ v.2) (ball b r) Ω)
    {q : ℂ × ℂ} (hq : q ∈ ball (a, b) r) (hq0 : Φ₁ v.1 q.1 = Φ₂ v.2 q.2)
    (hiso : ∀ᶠ p in 𝓝[≠] q, Φ₁ v.1 p.1 ≠ Φ₂ v.2 p.2) {N : Set (ℂ × ℂ)} (hN : N ∈ 𝓝 q) :
    ∀ᶠ v' in 𝓝 v, ∃ p ∈ N, Φ₁ v'.1 p.1 = Φ₂ v'.2 p.2 := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by lia)
  have hv' := hv
  rw [← Prod.mk_zero_zero, ← ball_prod_same] at hv'
  have hq' := hq
  rw [← ball_prod_same] at hq'
  have hΩq : Ω ∈ 𝓝 (Φ₁ v.1 q.1) := hΩ.mem_nhds (hm₁ hq'.1)
  have hn₁ : ball a r ∈ 𝓝 q.1 := isOpen_ball.mem_nhds hq'.1
  have hn₂ : ball b r ∈ 𝓝 q.2 := isOpen_ball.mem_nhds hq'.2
  obtain ⟨s, -, hsN, β, hβ, hpers⟩ := exists_pos_forall_exists_eq_zero_of_cauchyRiemann hV
    ((hJ.contDiffAt hΩq).of_le (by norm_num)) (eventually_of_mem hΩq hsq)
    ((h₁.contDiffOn_apply (ℓ := 4) hΩ hJ hsq hv'.1 hm₁).contDiffAt hn₁)
    (eventually_of_mem hn₁ (h₁.cauchyRiemann _ hv'.1))
    ((h₂.contDiffOn_apply (ℓ := 4) hΩ hJ hsq hv'.2 hm₂).contDiffAt hn₂)
    (eventually_of_mem hn₂ (h₂.cauchyRiemann _ hv'.2)) hq0 hiso
    (inter_mem hN (isOpen_ball.mem_nhds hq))
  filter_upwards [eventually_forall_norm_perturbedDiff_sub_lt h₁ h₂
    (isCompact_closedBall q s) (hsN.trans inter_subset_right) hv hβ,
    isOpen_ball.mem_nhds hv] with v' hv'β hv'r
  obtain ⟨p, hp, hp0⟩ := hpers (fun p ↦ perturbedDiff Φ₁ Φ₂ (p, v')) (fun p hp ↦
    (ContinuousAt.comp (x := p) (g := perturbedDiff Φ₁ Φ₂) (f := fun p ↦ (p, v'))
      (contDiffAt_perturbedDiff h₁ h₂ (hsN hp).2 hv'r).continuousAt
      (by fun_prop)).continuousWithinAt) hv'β
  exact ⟨p, (hsN (ball_subset_closedBall hp)).1, sub_eq_zero.1 hp0⟩

end Persist

/-! ### Critical branches meet with multiplicity, and isolated intersections do not accumulate -/

namespace IsPerturbedPair

variable {ℓ : ℕ} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {u₁ u₂ : ℂ → ℂ × ℂ} {a b : ℂ} {r c₁ c₂ : ℝ}
  {Φ₁ Φ₂ : ℂ × ℂ → ℂ → ℂ × ℂ} {Ω : Set (ℂ × ℂ)}

private theorem contDiffOn_left (h : IsPerturbedPair ℓ J u₁ u₂ a b r c₁ c₂ Φ₁ Φ₂ Ω) {v : ℂ × ℂ}
    (hv : v ∈ ball 0 r) : ContDiffOn ℝ ℓ (Φ₁ v) (ball a r) :=
  h.left.contDiffOn_apply (ℓ := ℓ) h.isOpen h.contDiffOn_structure h.sq_eq hv
    (h.mapsTo_left v hv)

private theorem contDiffOn_right (h : IsPerturbedPair ℓ J u₁ u₂ a b r c₁ c₂ Φ₁ Φ₂ Ω) {v : ℂ × ℂ}
    (hv : v ∈ ball 0 r) : ContDiffOn ℝ ℓ (Φ₂ v) (ball b r) :=
  h.right.contDiffOn_apply (ℓ := ℓ) h.isOpen h.contDiffOn_structure h.sq_eq hv
    (h.mapsTo_right v hv)

/-- An isolated intersection of two perturbed discs persists for nearby perturbations. -/
private theorem eventually_exists_perturbedDiff_eq_zero
    (h : IsPerturbedPair 4 J u₁ u₂ a b r c₁ c₂ Φ₁ Φ₂ Ω) {v : (ℂ × ℂ) × ℂ × ℂ} (hv : v ∈ ball 0 r)
    {q : ℂ × ℂ} (hq : q ∈ ball (a, b) r) (hq0 : perturbedDiff Φ₁ Φ₂ (q, v) = 0)
    (hiso : ∀ᶠ p in 𝓝[≠] q, perturbedDiff Φ₁ Φ₂ (p, v) ≠ 0) {N : Set (ℂ × ℂ)} (hN : N ∈ 𝓝 q) :
    ∀ᶠ v' in 𝓝 v, ∃ p ∈ N, perturbedDiff Φ₁ Φ₂ (p, v') = 0 := by
  have hv' := hv
  rw [← Prod.mk_zero_zero, ← ball_prod_same] at hv'
  filter_upwards [h.left.eventually_exists_mem_apply_eq (by simp [finrank_real_of_complex]) h.right
    h.isOpen h.contDiffOn_structure h.sq_eq hv (h.mapsTo_left _ hv'.1) (h.mapsTo_right _ hv'.2) hq
    (sub_eq_zero.1 hq0) (hiso.mono fun p hp ↦ sub_ne_zero.1 hp) hN] with v' ⟨p, hp, hp0⟩
  exact ⟨p, hp, sub_eq_zero.2 hp0⟩

/-- **Isolated intersections are counted by the local degree.** If the perturbed discs do not meet
over the boundary of a ball, then the number of isolated intersections over this ball is at most
the local degree of the difference of the two discs. -/
private theorem card_le_localDegree (h : IsPerturbedPair 4 J u₁ u₂ a b r c₁ c₂ Φ₁ Φ₂ Ω) {n : ℕ}
    (hn : finrank ℝ (ℂ × ℂ) = n) (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) n)
    {v : (ℂ × ℂ) × ℂ × ℂ} (hv : v ∈ ball 0 r) {s : ℝ} (hs : 0 < s) (hsr : s < r)
    {g : C(ℂ × ℂ, ℂ × ℂ)} (hg : ∀ q ∈ closedBall (a, b) s, g q = perturbedDiff Φ₁ Φ₂ (q, v))
    (hne : ∀ q ∈ sphere (a, b) s, perturbedDiff Φ₁ Φ₂ (q, v) ≠ 0) {T : Finset (ℂ × ℂ)}
    (hT : ∀ q ∈ T, q ∈ ball (a, b) s ∧ perturbedDiff Φ₁ Φ₂ (q, v) = 0 ∧
      ∀ᶠ p in 𝓝[≠] q, perturbedDiff Φ₁ Φ₂ (p, v) ≠ 0) :
    (T.card : ℤ) ≤ (o.comap (⟨ball (a, b) s, isOpen_ball⟩ : Opens (ℂ × ℂ)).isOpenEmbedding'
      ).localDegree o hn (g.restrict (ball (a, b) s)) 0 := by
  have hcl : closure (ball (a, b) s) = closedBall (a, b) s := closure_ball _ hs.ne'
  have hfr : frontier (ball (a, b) s) = sphere (a, b) s := frontier_ball _ hs.ne'
  have hKr : closedBall (a, b) s ⊆ ball (a, b) r := closedBall_subset_ball hsr
  have hU : IsCompact (closure ((⟨ball (a, b) s, isOpen_ball⟩ : Opens (ℂ × ℂ)) : Set (ℂ × ℂ))) :=
    hcl ▸ isCompact_closedBall _ _
  have hsc := sphere_subset_closedBall (x := (a, b)) (ε := s)
  obtain ⟨β, hβ, hβg, hdeg⟩ := o.exists_pos_forall_localDegree_restrict_eq o hn hn hU (f := g)
    (y := 0) fun q hq ↦ by
      replace hq : q ∈ sphere (a, b) s := hfr ▸ hq
      exact hg q (hsc hq) ▸ hne q hq
  -- Each isolated intersection persists in its own neighbourhood.
  obtain ⟨W, hW, hWd⟩ := T.finite_toSet.t2_separation
  have hev := (eventually_forall_norm_perturbedDiff_sub_lt h.left h.right
    (isCompact_closedBall (a, b) s) hKr hv hβ).and ((Finset.eventually_all T).2 fun q hq ↦
      h.eventually_exists_perturbedDiff_eq_zero hv (hKr (ball_subset_closedBall (hT q hq).1))
        (hT q hq).2.1 (hT q hq).2.2
        (inter_mem ((hW q).2.mem_nhds (hW q).1) (isOpen_ball.mem_nhds (hT q hq).1)))
  -- Near `v` there is a perturbation all of whose intersections count one.
  obtain ⟨v', hv', g', hg', hind⟩ := exists_mem_localIndex_eq_one hn o h.pos_left h.pos_right
    h.left h.right h.structure_center hsr (δ := r) (fun v hv z hz ↦
      have hz' := h.mapsTo_left v hv (ball_subset_ball hsr.le hz)
      ⟨h.sq_eq _ hz', h.det_pos _ hz'⟩) (isOpen_interior.inter isOpen_ball)
    ⟨v, mem_interior_iff_mem_nhds.2 hev, hv⟩ inter_subset_right inter_subset_right
  obtain ⟨hclose, hzero⟩ := interior_subset hv'.1
  have hlt (q) (hq : q ∈ frontier (ball (a, b) s)) : ‖g' q - g q‖ < β := by
    have hq' := hsc (hfr ▸ hq)
    rw [hg q hq', hg' q hq']
    exact hclose q hq'
  obtain ⟨hfin, hle⟩ := o.finite_and_ncard_le_localDegree_restrict o hn hn hU (f := g') (y := 0)
    (fun q hq h0 ↦ (hβg q hq).not_gt (by simpa [h0] using hlt q hq))
    fun q hq h0 ↦ zero_lt_one.trans_eq (hind q hq h0).symm
  choose! p hp hp0 using hzero
  refine le_trans ?_ (hle.trans_eq (hdeg g' hlt))
  rw [← ncard_coe_finset, Nat.cast_le]
  refine ncard_le_ncard_of_injOn p (fun q hq ↦ ⟨?_, (hp q hq).2⟩) (fun q hq q' hq' heq ↦ ?_) hfin
  · exact (hg' _ (ball_subset_closedBall (hp q hq).2)).trans (hp0 q hq)
  · exact hWd.elim_set hq hq' (p q) (hp q hq).1 (heq ▸ (hp q' hq').1)

/-- Arbitrarily small perturbations of two discs, the second one critical, meet twice at the same
point, with the first one immersed. -/
private theorem exists_mem_apply_eq_center (h : IsPerturbedPair 4 J u₁ u₂ a b r c₁ c₂ Φ₁ Φ₂ Ω)
    (hcrit : fderiv ℝ u₂ b = 0) {s δ : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hδ : 0 < δ) :
    ∃ v ∈ ball (0 : (ℂ × ℂ) × ℂ × ℂ) δ, (∀ z ∈ ball a r, fderiv ℝ (Φ₁ v.1) z ≠ 0) ∧
      ∃ z ∈ ball b s, z ≠ b ∧ Φ₂ v.2 z = u₂ b := by
  obtain ⟨δ', hδ', hδ'm⟩ := exists_between (lt_min hδ h.pos)
  have hδ'δ : ball (0 : ℂ × ℂ) δ' ⊆ ball 0 δ := ball_subset_ball (hδ'm.le.trans (min_le_left _ _))
  obtain ⟨z, hz, hzb, v₂, hv₂, hv₂z⟩ := h.right.exists_apply_eq_center h.pos_right hcrit hs
    hsr hδ' (hδ'm.trans_le (min_le_right _ _))
  obtain ⟨v₁, hv₁, himm⟩ := h.left.exists_mem_forall_fderiv_ne_zero h.pos_left
    (by simp [finrank_real_of_complex])
    (fun v hv ↦ (h.contDiffOn_left hv).of_le (by norm_num)) isOpen_ball ⟨0, mem_ball_self hδ'⟩
    (ball_subset_ball (hδ'm.le.trans (min_le_right _ _)))
  refine ⟨(v₁, v₂), ?_, himm, z, hz, hzb, hv₂z⟩
  rw [← Prod.mk_zero_zero, ← ball_prod_same]
  exact ⟨hδ'δ hv₁, hδ'δ hv₂⟩

/-- If the first perturbed disc is immersed and the perturbed discs do not meet over the boundary of
a ball, then they have finitely many intersections over this ball. -/
private theorem finite_setOf_perturbedDiff_eq_zero
    (h : IsPerturbedPair 4 J u₁ u₂ a b r c₁ c₂ Φ₁ Φ₂ Ω) {v : (ℂ × ℂ) × ℂ × ℂ} (hv : v ∈ ball 0 r)
    (himm : ∀ z ∈ ball a r, fderiv ℝ (Φ₁ v.1) z ≠ 0) {s : ℝ} (hsr : s < r)
    (hne : ∀ q ∈ sphere (a, b) s, perturbedDiff Φ₁ Φ₂ (q, v) ≠ 0) :
    {q ∈ ball (a, b) s | Φ₁ v.1 q.1 = Φ₂ v.2 q.2}.Finite := by
  obtain ⟨g, hg⟩ := exists_eq_perturbedDiff h.left h.right hsr hv
  have hcpt : IsCompact {q ∈ ball (a, b) s | Φ₁ v.1 q.1 = Φ₂ v.2 q.2} := by
    convert (isCompact_closedBall (a, b) s).inter_right
      (isClosed_singleton (x := (0 : ℂ × ℂ)).preimage g.continuous) using 1
    ext q
    constructor
    · exact fun hq ↦ ⟨ball_subset_closedBall hq.1,
        (hg q (ball_subset_closedBall hq.1)).trans (sub_eq_zero.2 hq.2)⟩
    · intro hq
      have h0 := (hg q hq.1).symm.trans hq.2
      refine ⟨(mem_closedBall.1 hq.1).lt_of_ne fun hqs ↦ hne q hqs h0, sub_eq_zero.1 h0⟩
  rw [← Prod.mk_zero_zero, ← ball_prod_same] at hv
  have hsub : ball (a, b) s ⊆ ball a r ×ˢ ball b r :=
    ball_prod_same a b r ▸ ball_subset_ball hsr.le
  exact finite_setOf_apply_eq_of_isCompact isOpen_ball h.isOpen
    ((h.contDiffOn_left hv.1).of_le (by norm_num)) (h.contDiffOn_structure.of_le (by norm_num))
    (h.mapsTo_left _ hv.1) (fun z hz ↦ h.sq_eq _ (h.mapsTo_left _ hv.1 hz))
    (h.left.cauchyRiemann _ hv.1) isOpen_ball ((h.contDiffOn_right hv.2).of_le (by norm_num))
    (h.right.cauchyRiemann _ hv.2) isOpen_ball hsub hcpt fun q hq _ ↦ himm _ (hsub hq).1

/-- If the first perturbed disc is immersed and the perturbed discs meet twice over a ball but not
over its boundary, then the local degree of their difference is at least two. -/
private theorem one_lt_localDegree (h : IsPerturbedPair 4 J u₁ u₂ a b r c₁ c₂ Φ₁ Φ₂ Ω) {n : ℕ}
    (hn : finrank ℝ (ℂ × ℂ) = n) (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) n)
    {v : (ℂ × ℂ) × ℂ × ℂ} (hv : v ∈ ball 0 r)
    (himm : ∀ z ∈ ball a r, fderiv ℝ (Φ₁ v.1) z ≠ 0) {s : ℝ} (hs : 0 < s) (hsr : s < r)
    {g : C(ℂ × ℂ, ℂ × ℂ)} (hg : ∀ q ∈ closedBall (a, b) s, g q = perturbedDiff Φ₁ Φ₂ (q, v))
    (hne : ∀ q ∈ sphere (a, b) s, perturbedDiff Φ₁ Φ₂ (q, v) ≠ 0) {z : ℂ} (hz : z ∈ ball b s)
    (hzb : z ≠ b) (hvz : Φ₂ v.2 z = u₂ b) :
    1 < (o.comap (⟨ball (a, b) s, isOpen_ball⟩ : Opens (ℂ × ℂ)).isOpenEmbedding'
      ).localDegree o hn (g.restrict (ball (a, b) s)) 0 := by
  have hfin := h.finite_setOf_perturbedDiff_eq_zero hv himm hsr hne
  have hT := h.card_le_localDegree hn o hv hs hsr hg hne (T := {(a, b), (a, z)}) fun q hq ↦ by
    have hqb : q ∈ ball (a, b) s ∧ perturbedDiff Φ₁ Φ₂ (q, v) = 0 := by
      rw [← Prod.mk_zero_zero, ← ball_prod_same] at hv
      rw [← ball_prod_same]
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact ⟨⟨mem_ball_self hs, mem_ball_self hs⟩, sub_eq_zero.2 (by
          rw [h.left.apply_center _ hv.1, h.right.apply_center _ hv.2, h.apply_eq])⟩
      · obtain rfl := Finset.mem_singleton.1 hq
        exact ⟨⟨mem_ball_self hs, hz⟩, sub_eq_zero.2 (by
          rw [h.left.apply_center _ hv.1, hvz, h.apply_eq])⟩
    refine ⟨hqb.1, hqb.2, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hqb.1),
      (hfin.subset (sdiff_subset (t := {q}))).isClosed.isOpen_compl.mem_nhds (x := q)
        (fun hq ↦ hq.2 rfl) |> mem_nhdsWithin_of_mem_nhds, self_mem_nhdsWithin] with p hp hp' hpq h0
      using hp' ⟨⟨hp, sub_eq_zero.1 h0⟩, hpq⟩
  rw [Finset.card_pair (by simpa using hzb.symm)] at hT
  lia

end IsPerturbedPair

/-- **Critical branches meet with multiplicity.** Let `J` be a field of real endomorphisms of `ℂ²`,
of class `C⁴` near a point `x₀`, with `J(x)² = -1` near `x₀` and `J(x₀) = i`. Let `u₁` and `u₂` be
`J`-holomorphic discs of class `C⁴` near `a` and near `b`, with `u₁(a) = u₂(b) = x₀`, and suppose
that `u₂` is critical at `b`; the disc `u₁` may be critical too. If `(a, b)` is an isolated solution
of `u₁(z) = u₂(w)`, then the local index at `(a, b)` of `F(z, w) = u₁(z) - u₂(w)` is at least
two. -/
theorem one_lt_localIndex_of_eventually_eq_sub_of_cauchyRiemann {n : ℕ}
    (hn : finrank ℝ (ℂ × ℂ) = n)
    (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) n) {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {u₁ u₂ : ℂ → ℂ × ℂ} {a b : ℂ} (hJ : ContDiffAt ℝ 4 J (u₁ a))
    (hJi : ∀ v, J (u₁ a) v = I • v) (hJJ : ∀ᶠ x in 𝓝 (u₁ a), ∀ v, J x (J x v) = -v)
    (hu₁ : ContDiffAt ℝ 4 u₁ a)
    (hCR₁ : ∀ᶠ z in 𝓝 a, fderiv ℝ u₁ z 1 + J (u₁ z) (fderiv ℝ u₁ z I) = 0)
    (hu₂ : ContDiffAt ℝ 4 u₂ b)
    (hCR₂ : ∀ᶠ z in 𝓝 b, fderiv ℝ u₂ z 1 + J (u₂ z) (fderiv ℝ u₂ z I) = 0)
    (hab : u₁ a = u₂ b) (hcrit : fderiv ℝ u₂ b = 0) {F : C(ℂ × ℂ, ℂ × ℂ)}
    (hF : ∀ᶠ q in 𝓝 (a, b), F q = u₁ q.1 - u₂ q.2) (hiso : ∀ᶠ q in 𝓝[≠] (a, b), F q ≠ 0) :
    1 < o.localIndex o F (a, b) := by
  obtain ⟨r, c₁, c₂, Φ₁, Φ₂, Ω, h⟩ :=
    exists_isPerturbedPair (by norm_num) hJ hJi hJJ hu₁ hCR₁ hu₂ hCR₂ hab
  obtain ⟨s, hs, hsr, hball⟩ := exists_closedBall_isolating h.pos hF hiso
  have hcl : closure (ball (a, b) s) = closedBall (a, b) s := closure_ball _ hs.ne'
  have hfr : frontier (ball (a, b) s) = sphere (a, b) s := frontier_ball _ hs.ne'
  have hsc := sphere_subset_closedBall (x := (a, b)) (ε := s)
  have hKr : closedBall (a, b) s ⊆ ball (a, b) r := closedBall_subset_ball hsr
  have hF0 : F (a, b) = 0 := by rw [(hball _ (mem_closedBall_self hs.le)).1, hab, sub_self]
  have honly (q) (hq : q ∈ closedBall (a, b) s) (h0 : F q = 0) : q = (a, b) :=
    by_contra fun hne ↦ (hball q hq).2 hne h0
  obtain ⟨β, hβ, hβF, hdeg⟩ := o.exists_pos_forall_localDegree_restrict_eq o hn hn
    (U := ⟨ball (a, b) s, isOpen_ball⟩) (hcl ▸ isCompact_closedBall _ _) (f := F) (y := 0)
    fun q hq h0 ↦ by
      replace hq : q ∈ sphere (a, b) s := hfr ▸ hq
      exact ne_of_mem_sphere hq hs.ne' (honly q (hsc hq) h0)
  -- Choose a perturbation with a second intersection at the same point.
  obtain ⟨δ, hδ, hδβ⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_forall_norm_perturbedDiff_sub_lt h.left h.right (isCompact_closedBall (a, b) s)
      hKr (mem_ball_self h.pos) hβ).and (isOpen_ball.mem_nhds (mem_ball_self h.pos)))
  obtain ⟨v, hv, himm, z, hz, hzb, hvz⟩ := h.exists_mem_apply_eq_center hcrit hs hsr.le hδ
  obtain ⟨hvβ, hvr⟩ := hδβ v hv
  obtain ⟨g, hg⟩ := exists_eq_perturbedDiff h.left h.right hsr hvr
  have hgF (q) (hq : q ∈ closedBall (a, b) s) : ‖g q - F q‖ < β := by
    rw [hg q hq, (hball q hq).1, ← perturbedDiff_zero h.left h.right]
    exact hvβ q hq
  have hlt := h.one_lt_localDegree hn o hvr himm hs hsr hg (fun q hq h0 ↦
    (hβF q (hfr ▸ hq)).not_gt (by simpa [hg q (hsc hq), h0] using hgF q (hsc hq))) hz hzb hvz
  rw [o.localIndex_eq_localDegree_comp o hn hn
    (⟨ball (a, b) s, isOpen_ball⟩ : Opens (ℂ × ℂ)).isOpenEmbedding' F
    (u := ⟨(a, b), mem_ball_self hs⟩) fun z hz ↦ Subtype.ext
      (honly z (ball_subset_closedBall z.property) (hz.trans hF0)), hF0]
  exact hlt.trans_eq (hdeg g fun q hq ↦ hgF q (hsc (hfr ▸ hq)))

/-- Isolated intersections of two pseudoholomorphic discs in `ℂ²` do not accumulate at an
intersection where `J = i`. -/
private theorem eventually_ne_of_eventually_isolated_of_structure_center
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {u₁ u₂ : ℂ → ℂ × ℂ} {a b : ℂ} (hJ : ContDiffAt ℝ 4 J (u₁ a))
    (hJi : ∀ v, J (u₁ a) v = I • v) (hJJ : ∀ᶠ x in 𝓝 (u₁ a), ∀ v, J x (J x v) = -v)
    (hu₁ : ContDiffAt ℝ 4 u₁ a)
    (hCR₁ : ∀ᶠ z in 𝓝 a, fderiv ℝ u₁ z 1 + J (u₁ z) (fderiv ℝ u₁ z I) = 0)
    (hu₂ : ContDiffAt ℝ 4 u₂ b)
    (hCR₂ : ∀ᶠ z in 𝓝 b, fderiv ℝ u₂ z 1 + J (u₂ z) (fderiv ℝ u₂ z I) = 0)
    (hab : u₁ a = u₂ b)
    (hiso : ∀ᶠ q in 𝓝[≠] (a, b), u₁ q.1 = u₂ q.2 → ∀ᶠ p in 𝓝[≠] q, u₁ p.1 ≠ u₂ p.2) :
    ∀ᶠ q in 𝓝[≠] (a, b), u₁ q.1 ≠ u₂ q.2 := by
  obtain ⟨r, c₁, c₂, Φ₁, Φ₂, Ω, h⟩ :=
    exists_isPerturbedPair (by norm_num) hJ hJi hJJ hu₁ hCR₁ hu₂ hCR₂ hab
  have hn : finrank ℝ (ℂ × ℂ) = 4 := by simp [finrank_real_of_complex]
  let o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) 4 :=
    Classical.choice (HomologicalOrientation.nonempty_of_simplyConnectedSpace hn)
  have h0 (q) : perturbedDiff Φ₁ Φ₂ (q, 0) = 0 ↔ u₁ q.1 = u₂ q.2 := by
    rw [perturbedDiff_zero h.left h.right, sub_eq_zero]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hiso)
  set Z : Set (ℂ × ℂ) := {q ∈ ball (a, b) ε | q ≠ (a, b) ∧ u₁ q.1 = u₂ q.2}
  have hZ (q) (hq : q ∈ Z) : ∀ᶠ p in 𝓝[≠] q, u₁ p.1 ≠ u₂ p.2 := hball q hq.1 hq.2.1 hq.2.2
  -- The intersections other than `(a, b)` are countable, so they avoid a small sphere.
  have hZc : Z.Countable := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete <|
    isDiscrete_iff_nhdsNE.2 fun q hq ↦ inf_principal_eq_bot.2 <|
      (hZ q hq).mono fun p hp hpZ ↦ hp hpZ.2.2
  obtain ⟨s, hsZ, hs, hsm⟩ := ((hZc.image (dist · (a, b))).dense_compl ℝ).exists_between
    (lt_min h.pos hε)
  have hsr := hsm.trans_le (min_le_left _ _)
  have hsε := hsm.trans_le (min_le_right _ _)
  have hr0 : (0 : (ℂ × ℂ) × ℂ × ℂ) ∈ ball 0 r := mem_ball_self h.pos
  obtain ⟨g, hg⟩ := exists_eq_perturbedDiff h.left h.right hsr hr0
  have hne (q) (hq : q ∈ sphere (a, b) s) : perturbedDiff Φ₁ Φ₂ (q, 0) ≠ 0 := fun hq0 ↦
    hsZ ⟨q, ⟨closedBall_subset_ball hsε (sphere_subset_closedBall hq),
      ne_of_mem_sphere hq hs.ne', (h0 q).1 hq0⟩, hq⟩
  -- The local degree bounds the number of these intersections in the ball.
  have hfin : (Z ∩ ball (a, b) s).Finite := by
    by_contra hinf
    obtain ⟨T, hTZ, hT⟩ := Set.Infinite.exists_subset_card_eq hinf
      (((o.comap (⟨ball (a, b) s, isOpen_ball⟩ : Opens (ℂ × ℂ)).isOpenEmbedding'
        ).localDegree o hn (g.restrict (ball (a, b) s)) 0).toNat + 1)
    have hle := h.card_le_localDegree hn o hr0 hs hsr hg hne (T := T) fun q hq ↦
      ⟨(hTZ hq).2, (h0 q).2 (hTZ hq).1.2.2, (hZ q (hTZ hq).1).mono fun p hp ↦ (h0 p).not.2 hp⟩
    lia
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (a, b) hs),
    mem_nhdsWithin_of_mem_nhds (hfin.isClosed.isOpen_compl.mem_nhds (x := (a, b))
      fun hq ↦ hq.1.2.1 rfl), self_mem_nhdsWithin] with q hq hq' hqab heq
    using hq' ⟨⟨ball_subset_ball hsε.le hq, hqab, heq⟩, hq⟩

/-- **Isolated intersections do not accumulate at an intersection.** Let `J` be a field of
endomorphisms of a real four-dimensional space, of class `C⁴` near a point `x₀`, with `J(x)² = -1`
near `x₀`. Let `u₁` and `u₂` be `J`-holomorphic discs of class `C⁴` near `a` and near `b`, with
`u₁(a) = u₂(b) = x₀`; both may be critical there. If all solutions of `u₁(z) = u₂(w)` near `(a, b)`,
other than `(a, b)` itself, are isolated, then `(a, b)` is isolated too. -/
theorem eventually_ne_of_eventually_isolated_of_cauchyRiemann {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hV : finrank ℝ V = 4) {J : V → V →L[ℝ] V} {u₁ u₂ : ℂ → V} {a b : ℂ}
    (hJ : ContDiffAt ℝ 4 J (u₁ a)) (hJJ : ∀ᶠ x in 𝓝 (u₁ a), ∀ v, J x (J x v) = -v)
    (hu₁ : ContDiffAt ℝ 4 u₁ a)
    (hCR₁ : ∀ᶠ z in 𝓝 a, fderiv ℝ u₁ z 1 + J (u₁ z) (fderiv ℝ u₁ z I) = 0)
    (hu₂ : ContDiffAt ℝ 4 u₂ b)
    (hCR₂ : ∀ᶠ z in 𝓝 b, fderiv ℝ u₂ z 1 + J (u₂ z) (fderiv ℝ u₂ z I) = 0)
    (hab : u₁ a = u₂ b)
    (hiso : ∀ᶠ q in 𝓝[≠] (a, b), u₁ q.1 = u₂ q.2 → ∀ᶠ p in 𝓝[≠] q, u₁ p.1 ≠ u₂ p.2) :
    ∀ᶠ q in 𝓝[≠] (a, b), u₁ q.1 ≠ u₂ q.2 := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by lia)
  have hn : finrank ℝ (ℂ × ℂ) = 4 := by simp [finrank_real_of_complex]
  -- A frame in which `J` is multiplication by `i` at the intersection point.
  obtain ⟨A, hA⟩ := (J (u₁ a)).exists_continuousLinearEquiv_comp_eq_comp_I_smul_of_finrank_eq
    (V := ℂ × ℂ) (by ext v; simpa using hJJ.self_of_nhds v) (hn.trans hV.symm)
  obtain ⟨hJ', hJi', hJJ', hCR'⟩ :=
    frameStructure_props A (fun w ↦ by simpa using congr($hA w).symm) hJ hJJ
  refine (eventually_ne_of_eventually_isolated_of_structure_center hJ' hJi' hJJ'
    (A.symm.contDiff.contDiffAt.comp a hu₁) (hCR₁.mono fun z hz ↦ hCR' u₁ z hz)
    (A.symm.contDiff.contDiffAt.comp b hu₂) (hCR₂.mono fun z hz ↦ hCR' u₂ z hz)
    (congrArg A.symm hab) ?_).mono fun q hq h ↦ hq (congrArg A.symm h)
  exact hiso.mono fun q hq heq ↦ (hq (A.symm.injective heq)).mono fun p hp h ↦
    hp (A.symm.injective h)

end TauCeti
