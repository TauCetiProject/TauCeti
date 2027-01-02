/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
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
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Perturbation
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

## Main results

* `TauCeti.localIndex_pos_of_eventually_eq_sub_of_cauchyRiemann`: the local index of an isolated
  intersection of two pseudoholomorphic discs in `ℂ²` at a point `x₀` with `J(x₀) = i` is
  positive, for the same orientation of `ℂ²` on source and target.
* `TauCeti.exists_pos_forall_exists_eq_zero_of_cauchyRiemann`: in dimension four, an isolated
  intersection of two pseudoholomorphic discs, possibly critical, persists under every uniformly
  small perturbation.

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

/-- Every neighbourhood of `0` in the space of pairs of perturbations contains a pair in a given
dense set which makes two given vectors of `ℂ²` linearly independent. -/
private theorem exists_mem_linearIndependent {S : Set ((ℂ × ℂ) × ℂ × ℂ)} (hS : Dense S)
    {N : Set ((ℂ × ℂ) × ℂ × ℂ)} (hN : N ∈ 𝓝 0) (a₁ a₂ : ℂ × ℂ) :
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
  obtain ⟨v, ⟨hvN, hvL⟩, hvS⟩ := hS.inter_open_nonempty _ (isOpen_interior.inter hLo)
    (hLd.inter_open_nonempty _ isOpen_interior ⟨0, mem_interior_iff_mem_nhds.2 hN⟩)
  exact ⟨v, interior_subset hvN, hvS, hvL⟩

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

/-- Near the unperturbed parameter, the perturbed difference is uniformly close to the unperturbed
one on a compact set. -/
private theorem eventually_forall_norm_perturbedDiff_sub_lt (hr : 0 < r)
    (h₁ : IsCauchyRiemannPerturbation J u₁ a r c₁ Φ₁)
    (h₂ : IsCauchyRiemannPerturbation J u₂ b r c₂ Φ₂) {K : Set (ℂ × ℂ)}
    (hK : IsCompact K) (hKr : K ⊆ ball (a, b) r) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ v in 𝓝 (0 : (ℂ × ℂ) × ℂ × ℂ), ∀ q ∈ K,
      ‖perturbedDiff Φ₁ Φ₂ (q, v) - (u₁ q.1 - u₂ q.2)‖ < β := by
  have hc (q) (hq : q ∈ K) :
      ContinuousAt (uncurry fun v q ↦ perturbedDiff Φ₁ Φ₂ (q, v)) (0, q) :=
    (contDiffAt_perturbedDiff h₁ h₂ (hKr hq) (mem_ball_self hr)).continuousAt.comp_of_eq
      continuous_swap.continuousAt rfl
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hK.tendstoUniformlyOn_of_continuousAt hc) β hβ]
    with v hv q hq
  simpa [dist_eq_norm', perturbedDiff, h₁.zero_apply, h₂.zero_apply] using hv q hq

/-- The maps required by `TauCeti.HomologicalOrientation.localIndex_pos_of_forall_exists`:
arbitrarily small perturbations of the two discs all of whose intersections count one. -/
private theorem exists_perturbation_localIndex_eq_one {n : ℕ} (hn : finrank ℝ (ℂ × ℂ) = n)
    (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) n) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : IsCauchyRiemannPerturbation J u₁ a r c₁ Φ₁)
    (h₂ : IsCauchyRiemannPerturbation J u₂ b r c₂ Φ₂)
    (hJ₁ : ∀ v, J (u₁ a) v = I • v) (hab : u₁ a = u₂ b) {s δ : ℝ} (hs : 0 < s) (hsr : s < r)
    (hδ : 0 < δ)
    (hK : ∀ v ∈ ball (0 : ℂ × ℂ) δ, ∀ z ∈ ball a s, (∀ w, J (Φ₁ v z) (J (Φ₁ v z) w) = -w) ∧
      ∀ D : ℂ × ℂ →L[ℝ] ℂ × ℂ, (∀ w, D (I • w) = J (Φ₁ v z) (D w)) → Injective D → 0 < D.det)
    {β : ℝ} (hβ : 0 < β) :
    ∃ g : C(ℂ × ℂ, ℂ × ℂ),
      (∀ q ∈ closedBall (a, b) s, ‖g q - (u₁ q.1 - u₂ q.2)‖ < β) ∧ g (a, b) = 0 ∧
      ∀ q ∈ ball (a, b) s, g q = 0 → o.localIndex o g q = 1 := by
  have hr := hs.trans hsr
  have hKr : closedBall (a, b) s ⊆ ball (a, b) r := closedBall_subset_ball hsr
  -- Choose a regular perturbation, small and with independent first jets at the centre.
  let U : Set ((ℂ × ℂ) × (ℂ × ℂ) × ℂ × ℂ) :=
    {p | p.1 ∈ ball (a, b) r ∧ p.1 ≠ (a, b) ∧ p.2 ∈ ball 0 r}
  have hdense : Dense {v | IsRegularParameterOn (perturbedDiff Φ₁ Φ₂) U 0 v} :=
    dense_setOf_isRegularParameterOn (n := 1)
      (fun p hp _ ↦ contDiffAt_perturbedDiff h₁ h₂ hp.1 hp.2.2)
      (fun p hp _ ↦ surjective_fderiv_perturbedDiff hc₁ hc₂ h₁ h₂ hp.1 hp.2.1 hp.2.2) (by simp)
  obtain ⟨v, ⟨⟨hvr, hvδ⟩, hvβ⟩, hreg, hind⟩ := exists_mem_linearIndependent hdense
    (Filter.inter_mem (Filter.inter_mem (ball_mem_nhds 0 hr) (ball_mem_nhds 0 hδ))
      (eventually_forall_norm_perturbedDiff_sub_lt hr h₁ h₂ (isCompact_closedBall (a, b) s) hKr hβ))
    (fderiv ℝ u₁ a 1) (fderiv ℝ u₂ b 1)
  -- Extend the difference of the perturbed discs continuously from the closed ball.
  have hcont : ContinuousOn (fun q ↦ perturbedDiff Φ₁ Φ₂ (q, v)) (closedBall (a, b) s) :=
    fun q hq ↦ (ContinuousAt.comp (x := q) (g := perturbedDiff Φ₁ Φ₂) (f := fun q ↦ (q, v))
      (contDiffAt_perturbedDiff h₁ h₂ (hKr hq) hvr).continuousAt (by fun_prop)).continuousWithinAt
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (Y := ℂ × ℂ) isClosed_closedBall
    ⟨_, hcont.domRestrict⟩
  have hg' (q) (hq : q ∈ closedBall (a, b) s) : g q = perturbedDiff Φ₁ Φ₂ (q, v) :=
    congr($hg ⟨q, hq⟩)
  have hv' := hvr
  have hvδ' := hvδ
  rw [← Prod.mk_zero_zero, ← ball_prod_same] at hv' hvδ'
  refine ⟨g, fun q hq ↦ by rw [hg' q hq]; exact hvβ q hq, ?_, fun q hq hgq ↦ ?_⟩
  · rw [hg' _ (mem_closedBall_self hs.le), perturbedDiff, h₁.apply_center _ hv'.1,
      h₂.apply_center _ hv'.2, hab, sub_self]
  · have hqr := hKr (ball_subset_closedBall hq)
    have hq₁ : q.1 ∈ ball a s := by
      rw [← ball_prod_same] at hq
      exact hq.1
    have hKq := hK v.1 hvδ'.1 q.1 hq₁
    refine localIndex_perturbedDiff_eq_one hn o h₁ h₂ hJ₁ hvr hreg hind hqr
      (fun h ↦ ⟨hqr, h, hvr⟩) ?_ hgq hKq.1 hKq.2
    filter_upwards [isOpen_ball.mem_nhds hq] with p hp using hg' p (ball_subset_closedBall hp)

end Pair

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
  obtain ⟨r₁, hr₁, c₁, hc₁, Φ₁, h₁⟩ := exists_isCauchyRiemannPerturbation hJ hJJ hu₁ hCR₁
  obtain ⟨r₂, hr₂, c₂, hc₂, Φ₂, h₂⟩ := exists_isCauchyRiemannPerturbation (hab ▸ hJ)
    (hab ▸ hJJ) hu₂ hCR₂
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hP₁ := h₁.mono (min_le_left r₁ r₂)
  have hP₂ := h₂.mono (min_le_right r₁ r₂)
  -- Near the intersection point, `J` is close to `i`.
  have hJi' : J (u₁ a) = I • ContinuousLinearMap.id ℝ (ℂ × ℂ) :=
    ContinuousLinearMap.ext fun v ↦ by simpa using hJi v
  have hdet := hJ.continuousAt.eventually (hJi' ▸
    ContinuousLinearMap.eventually_forall_det_pos_of_apply_I_smul (F := ℂ × ℂ))
  have hN₀ : {x | (∀ w, J x (J x w) = -w) ∧ ∀ D : ℂ × ℂ →L[ℝ] ℂ × ℂ,
      (∀ w, D (I • w) = J x (D w)) → Injective D → 0 < D.det} ∈ 𝓝 (u₁ a) := by
    filter_upwards [hJJ, hdet] with x hx hx' using ⟨hx, hx'⟩
  obtain ⟨δ, hδ, hN⟩ := hP₁.exists_pos_forall_mem hr hN₀
  -- A closed ball on which `F` is the difference of the discs, with no other intersection.
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hF.and (eventually_nhdsWithin_iff.1 hiso))
  obtain ⟨s, hs, hsr, hsδ, hsε⟩ : ∃ s > 0, s < min r₁ r₂ ∧ s < δ ∧ s < ε := by
    obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hr (lt_min hδ hε))
    exact ⟨s, hs, hs'.trans_le (min_le_left _ _),
      hs'.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hs'.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hsub : closedBall (a, b) s ⊆ ball (a, b) ε := closedBall_subset_ball hsε
  have hcl : closure (ball (a, b) s) = closedBall (a, b) s := closure_ball _ hs.ne'
  refine o.localIndex_pos_of_forall_exists o hn (U := ⟨ball (a, b) s, isOpen_ball⟩) (y := 0)
    (hcl ▸ isCompact_closedBall _ _) (mem_ball_self hs) (fun q hq hFq ↦ ?_) fun β hβ ↦ ?_
  · by_contra h
    exact (hball q (hsub (hcl ▸ hq))).2 h hFq
  · obtain ⟨g, hg, hg₀, h⟩ := exists_perturbation_localIndex_eq_one hn o hc₁ hc₂ hP₁ hP₂ hJi hab
      hs hsr hδ (fun v hv z hz ↦ hN v hv z (ball_subset_ball hsδ.le hz)) hβ
    refine ⟨g, fun q hq ↦ ?_, ⟨(a, b), mem_ball_self hs, hg₀⟩,
      fun q hq hgq ↦ zero_lt_one.trans_eq (h q hq hgq).symm⟩
    have hq' : q ∈ closedBall (a, b) s := hcl ▸ frontier_subset_closure hq
    rw [(hball q (hsub hq')).1]
    exact hg q hq'

/-! ### Isolated intersections persist -/

section Persist

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : V → V →L[ℝ] V}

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
  let J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun x ↦
    (A.symm : V →L[ℝ] ℂ × ℂ) ∘L J (A x) ∘L (A : ℂ × ℂ →L[ℝ] V)
  have hJ' (u : ℂ → V) (z : ℂ) (h : fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) :
      fderiv ℝ (A.symm ∘ u) z 1 + J' ((A.symm ∘ u) z) (fderiv ℝ (A.symm ∘ u) z I) = 0 := by
    rw [A.symm.comp_fderiv]
    simpa [J'] using congr(A.symm $h)
  refine localIndex_pos_of_eventually_eq_sub_of_cauchyRiemann hn o (J := J')
    (u₁ := A.symm ∘ u₁) (u₂ := A.symm ∘ u₂) ?_ (fun v ↦ ?_) ?_
    (A.symm.contDiff.contDiffAt.comp a hu₁) (hCR₁.mono fun z hz ↦ hJ' u₁ z hz)
    (A.symm.contDiff.contDiffAt.comp b hu₂) (hCR₂.mono fun z hz ↦ hJ' u₂ z hz)
    (congrArg A.symm hab) (hF.mono fun q hq ↦ by rw [hq, map_sub, comp_apply, comp_apply]) hiso
  · exact contDiffAt_const.clm_comp ((ContDiffAt.comp (A.symm (u₁ a)) (by simpa using hJ)
      A.contDiff.contDiffAt).clm_comp contDiffAt_const)
  · simp [J', ← hA]
  · have h : Tendsto A (𝓝 ((A.symm ∘ u₁) a)) (𝓝 (u₁ a)) := by
      simpa using A.continuous.tendsto ((A.symm ∘ u₁) a)
    filter_upwards [h.eventually hJJ] with x hx v
    simp [J', hx]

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

end Persist

end TauCeti
