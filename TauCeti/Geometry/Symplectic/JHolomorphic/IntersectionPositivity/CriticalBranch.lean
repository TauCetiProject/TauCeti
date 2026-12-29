/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import Mathlib.Analysis.Complex.Tietze
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Isolating
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.Analysis.Calculus.FDeriv.Antilipschitz
import TauCeti.Analysis.Calculus.FDeriv.Prod.Difference
import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional
import TauCeti.Analysis.Normed.Operator.ComplexStructure
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Perturbation
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.LinearMap.Coprod

/-!
# Positivity of local intersections of pseudoholomorphic discs, critical branches included

Let `J` be an almost complex structure on `ℂ²`, not necessarily integrable, and let `u₁` and `u₂`
be `J`-holomorphic discs with `u₁(a) = u₂(b)`. If this intersection is isolated, its local index,
the local index at `(a, b)` of the map `(z, w) ↦ u₁(z) - u₂(w)`, is positive
(`TauCeti.localIndex_pos_of_eventually_eq_sub_of_cauchyRiemann`). Neither disc is assumed to be
immersed, and either may be multiply covered. When one of the two is immersed, positivity follows
from the similarity principle in coordinates adapted to it
(`TauCeti.localIndex_pos_of_cauchyRiemann`); at a common critical point there are no such
coordinates.

## Proof

Perturb the two discs through `J`-holomorphic discs with the same centres, moving their first jets
by small vectors `v₁` and `v₂`
(`TauCeti.exists_pos_exists_contDiffOn_uncurry_cauchyRiemann_perturbation`). Away from the centres
the difference `u₁(z; v₁) - u₂(w; v₂)` is a submersion in all variables together, so by Sard's
theorem its zeros other than `(a, b)` are transverse for a dense set of `(v₁, v₂)`. At `(a, b)`
itself, which remains a zero, the derivative depends only on the two first jets, which are
independent over `ℂ` for a suitable choice in this dense set. At each of these transverse zeros the
derivative is a real isomorphism from `(ℂ², i)` to `(ℂ², J)` that is complex linear, and `J` is
close to `i` there, so the local index is `1`. The local degree on a small ball about `(a, b)` is
unchanged by the perturbation. Hence the local index is the number of zeros of the perturbed
difference in this ball, which is at least one.

## Main results

* `TauCeti.localIndex_pos_of_eventually_eq_sub_of_cauchyRiemann`: the local index of an isolated
  intersection of two pseudoholomorphic discs in `ℂ²` is positive.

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
  let p (v : (ℂ × ℂ) × ℂ × ℂ) : ℂ :=
    (a₁ + v.1).1 * (a₂ + v.2).2 - (a₁ + v.1).2 * (a₂ + v.2).1
  have hp : Continuous p := by fun_prop
  -- Along `t ↦ ((t, 0), (0, t))` the determinant `p` is a monic polynomial of degree two in `t`.
  let γ (t : ℂ) : (ℂ × ℂ) × ℂ × ℂ := ((t, 0), (0, t))
  have hγ : Continuous γ := by fun_prop
  have hne : (interior N ∩ {v | p v ≠ 0}).Nonempty := by
    by_contra hempty
    have h0 (t : ℂ) (ht : γ t ∈ interior N) : p (γ t) = 0 := by
      by_contra h
      exact hempty ⟨γ t, ht, h⟩
    have hnhds (k : ℂ) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), γ (k * t) ∈ interior N := by
      have h : Continuous fun t ↦ γ (k * t) := by fun_prop
      exact ((h.tendsto 0).eventually (isOpen_interior.mem_nhds
        (show γ (k * 0) ∈ interior N by
          rw [mul_zero]
          exact mem_interior_iff_mem_nhds.2 hN))).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨h₁, h₂, h₃⟩, ht⟩ :=
      (((hnhds 1).and ((hnhds 2).and (hnhds 3))).and self_mem_nhdsWithin).exists
    have h₁ := h0 _ h₁
    have h₂ := h0 _ h₂
    have h₃ := h0 _ h₃
    simp only [p, γ, Prod.fst_add, Prod.snd_add] at h₁ h₂ h₃
    have : 2 * t ^ 2 = 0 := by linear_combination h₃ - 2 * h₂ + h₁
    exact ht (by simpa using this)
  obtain ⟨v, ⟨hvN, hvp⟩, hvS⟩ := hS.inter_open_nonempty _
    (isOpen_interior.inter (isOpen_ne_fun hp continuous_const)) hne
  refine ⟨v, interior_subset hvN, hvS, LinearIndependent.pair_iff.2 fun s t hst ↦ ?_⟩
  have h₁ : s * (a₁ + v.1).1 + t * (a₂ + v.2).1 = 0 := congrArg Prod.fst hst
  have h₂ : s * (a₁ + v.1).2 + t * (a₂ + v.2).2 = 0 := congrArg Prod.snd hst
  constructor
  · refine (mul_eq_zero.1 (?_ : s * p v = 0)).resolve_right hvp
    linear_combination (a₂ + v.2).2 * h₁ - (a₂ + v.2).1 * h₂
  · refine (mul_eq_zero.1 (?_ : t * p v = 0)).resolve_right hvp
    linear_combination (a₁ + v.1).1 * h₂ - (a₁ + v.1).2 * h₁

/-- The family of perturbations of the disc `u` centred at `a` provided by
`TauCeti.exists_pos_exists_contDiffOn_uncurry_cauchyRiemann_perturbation`. -/
private structure IsPerturbation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : V → V →L[ℝ] V) (u : ℂ → V) (a : ℂ) (r c : ℝ) (Φ : V → ℂ → V) : Prop where
  contDiffOn : ContDiffOn ℝ 1 (uncurry Φ) (ball 0 r ×ˢ ball a r)
  zero_apply : ∀ z, Φ 0 z = u z
  apply_centre : ∀ v ∈ ball (0 : V) r, Φ v a = u a
  jet : ∀ v ∈ ball (0 : V) r, fderiv ℝ (Φ v) a 1 = fderiv ℝ u a 1 + v
  cauchyRiemann : ∀ v ∈ ball (0 : V) r, ∀ z ∈ ball a r,
    fderiv ℝ (Φ v) z 1 + J (Φ v z) (fderiv ℝ (Φ v) z I) = 0
  le_norm_sub : ∀ v ∈ ball (0 : V) r, ∀ v' ∈ ball (0 : V) r, ∀ z ∈ ball a r,
    c * ‖v - v'‖ * ‖z - a‖ ≤ ‖Φ v z - Φ v' z‖

namespace IsPerturbation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : V → V →L[ℝ] V} {u : ℂ → V}
  {a : ℂ} {r c : ℝ} {Φ : V → ℂ → V}

private theorem mono (h : IsPerturbation J u a r c Φ) {r' : ℝ} (hr : r' ≤ r) :
    IsPerturbation J u a r' c Φ := by
  have hV : ball (0 : V) r' ⊆ ball 0 r := ball_subset_ball hr
  have hC : ball a r' ⊆ ball a r := ball_subset_ball hr
  exact ⟨h.contDiffOn.mono (prod_mono hV hC), h.zero_apply, fun v hv ↦ h.apply_centre v (hV hv),
    fun v hv ↦ h.jet v (hV hv), fun v hv z hz ↦ h.cauchyRiemann v (hV hv) z (hC hz),
    fun v hv v' hv' z hz ↦ h.le_norm_sub v (hV hv) v' (hV hv') z (hC hz)⟩

private theorem contDiffAt (h : IsPerturbation J u a r c Φ) {v : V} (hv : v ∈ ball 0 r) {z : ℂ}
    (hz : z ∈ ball a r) : ContDiffAt ℝ 1 (uncurry Φ) (v, z) :=
  h.contDiffOn.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hv, hz⟩)

private theorem differentiableAt (h : IsPerturbation J u a r c Φ) {v : V} (hv : v ∈ ball 0 r)
    {z : ℂ} (hz : z ∈ ball a r) : DifferentiableAt ℝ (Φ v) z :=
  ((h.contDiffAt hv hz).comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero

/-- Away from the centre, the perturbed point moves in every direction. -/
private theorem surjective_fderiv [FiniteDimensional ℝ V] (h : IsPerturbation J u a r c Φ)
    (hc : 0 < c) {v : V} (hv : v ∈ ball 0 r) {z : ℂ} (hz : z ∈ ball a r) (hza : z ≠ a) :
    Surjective (fderiv ℝ (fun v ↦ Φ v z) v) := by
  have hd : DifferentiableAt ℝ (fun v ↦ Φ v z) v :=
    ((h.contDiffAt hv hz).comp v (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      one_ne_zero
  have hpos : 0 < c * ‖z - a‖ := mul_pos hc (norm_pos_iff.2 (sub_ne_zero.2 hza))
  have hanti := hd.hasFDerivAt.antilipschitzWith_of_eventually_dist_le_mul_dist
    (C := (c * ‖z - a‖).toNNReal⁻¹) (by
      filter_upwards [isOpen_ball.mem_nhds hv] with v' hv'
      rw [NNReal.coe_inv, Real.coe_toNNReal _ hpos.le, le_inv_mul_iff₀ hpos, dist_eq_norm,
        dist_eq_norm]
      exact (le_of_eq (by ring)).trans (h.le_norm_sub v hv v' hv' z hz))
  exact (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (fun v ↦ Φ v z) v : V →ₗ[ℝ] V))).1 hanti.injective

end IsPerturbation

/-- The difference of two perturbed discs, as a function of the points and the perturbations. -/
private def perturbedDiff {V : Type*} [Sub V] (Φ₁ Φ₂ : V → ℂ → V) (p : (ℂ × ℂ) × V × V) : V :=
  Φ₁ p.2.1 p.1.1 - Φ₂ p.2.2 p.1.2

section PerturbedDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : V → V →L[ℝ] V}
  {u₁ u₂ : ℂ → V} {a b : ℂ} {r c₁ c₂ : ℝ} {Φ₁ Φ₂ : V → ℂ → V}

private theorem contDiffAt_perturbedDiff (h₁ : IsPerturbation J u₁ a r c₁ Φ₁)
    (h₂ : IsPerturbation J u₂ b r c₂ Φ₂) {q : ℂ × ℂ} (hq : q ∈ ball (a, b) r) {v : V × V}
    (hv : v ∈ ball 0 r) : ContDiffAt ℝ 1 (perturbedDiff Φ₁ Φ₂) (q, v) := by
  rw [← ball_prod_same] at hq
  rw [← Prod.mk_zero_zero, ← ball_prod_same] at hv
  have hp₁ : ContDiff ℝ 1 fun p : (ℂ × ℂ) × V × V ↦ (p.2.1, p.1.1) := by fun_prop
  have hp₂ : ContDiff ℝ 1 fun p : (ℂ × ℂ) × V × V ↦ (p.2.2, p.1.2) := by fun_prop
  exact ((h₁.contDiffAt hv.1 hq.1).comp (q, v) hp₁.contDiffAt).sub
    ((h₂.contDiffAt hv.2 hq.2).comp (q, v) hp₂.contDiffAt)

/-- Away from the centres, the difference of the perturbed discs is a submersion. -/
private theorem surjective_fderiv_perturbedDiff [FiniteDimensional ℝ V] (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (h₁ : IsPerturbation J u₁ a r c₁ Φ₁) (h₂ : IsPerturbation J u₂ b r c₂ Φ₂)
    {q : ℂ × ℂ} (hq : q ∈ ball (a, b) r) (hqab : q ≠ (a, b)) {v : V × V} (hv : v ∈ ball 0 r) :
    Surjective (fderiv ℝ (perturbedDiff Φ₁ Φ₂) (q, v)) := by
  have hG := ((contDiffAt_perturbedDiff h₁ h₂ hq hv).differentiableAt one_ne_zero).hasFDerivAt
  rw [← ball_prod_same] at hq
  rw [← Prod.mk_zero_zero, ← ball_prod_same] at hv
  rcases not_and_or.1 (fun h ↦ hqab (Prod.ext h.1 h.2) : ¬ (q.1 = a ∧ q.2 = b)) with hz | hw
  · have hd := hG.comp v.1 ((hasFDerivAt_const q v.1).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) v.1).prodMk (hasFDerivAt_const v.2 v.1)))
    have he : fderiv ℝ (fun x ↦ Φ₁ x q.1) v.1 = _ :=
      (hd.add_const (Φ₂ v.2 q.2)).congr_of_eventuallyEq
        (.of_forall fun x ↦ by simp [perturbedDiff]) |>.fderiv
    have hs := h₁.surjective_fderiv hc₁ hv.1 hq.1 hz
    rw [he] at hs
    exact Surjective.of_comp hs
  · have hd := hG.comp v.2 ((hasFDerivAt_const q v.2).prodMk
      ((hasFDerivAt_const v.1 v.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) v.2)))
    have he : (fderiv ℝ (fun x ↦ Φ₂ x q.2) v.2) = _ :=
      (hd.const_sub (Φ₁ v.1 q.1)).congr_of_eventuallyEq
        (.of_forall fun x ↦ by simp [perturbedDiff]) |>.fderiv
    have hs := h₂.surjective_fderiv hc₂ hv.2 hq.2 hw
    rw [he] at hs
    intro y
    obtain ⟨x, hx⟩ := hs (-y)
    exact ⟨_, neg_injective hx⟩

end PerturbedDiff

/-! ### Counting the intersections of a perturbation -/

/-- **Positivity from a perturbation.** Let `F : ℂ² → ℂ²` have no zero in the closed ball of radius
`s > 0` about `q₀` other than `q₀`. Suppose that there are maps `g` arbitrarily close to `F` on this
closed ball, vanishing at `q₀`, each of whose zeros in the open ball is isolated and of local index
one. Then `F` has positive local index at `q₀`, the number of zeros of `g` in the ball. -/
private theorem localIndex_pos_of_forall_exists {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hE : finrank ℝ E = n) (o : HomologicalOrientation E E n)
    {F : C(E, E)} {q₀ : E} {s : ℝ} (hs : 0 < s) (hF₀ : F q₀ = 0)
    (hF : ∀ q ∈ closedBall q₀ s, F q = 0 → q = q₀)
    (h : ∀ β > 0, ∃ g : C(E, E), (∀ q ∈ closedBall q₀ s, ‖g q - F q‖ < β) ∧ g q₀ = 0 ∧
      ∀ q ∈ ball q₀ s, g q = 0 → (∀ᶠ p in 𝓝[≠] q, g p ≠ 0) ∧ o.localIndex o g q = 1) :
    0 < o.localIndex o F q₀ := by
  let U : Opens E := ⟨ball q₀ s, isOpen_ball⟩
  have hU : IsCompact (closure (U : Set E)) := by
    simpa [U, closure_ball q₀ hs.ne'] using isCompact_closedBall q₀ s
  have hfr : frontier (U : Set E) = sphere q₀ s := frontier_ball q₀ hs.ne'
  obtain ⟨β, hβ, hβF, hdeg⟩ := o.exists_pos_forall_localDegree_restrict_eq o hE hE hU (f := F)
    (y := 0) fun x hx hx0 ↦ by
      rw [hfr] at hx
      rw [hF x (sphere_subset_closedBall hx) hx0] at hx
      exact hs.ne (by simpa using hx)
  obtain ⟨g, hgF, hg₀, hg⟩ := h β hβ
  have hfrK {x} (hx : x ∈ frontier (U : Set E)) : x ∈ closedBall q₀ s :=
    sphere_subset_closedBall (hfr ▸ hx)
  -- The zeros of `g` in the closed ball are interior and isolated, so there are finitely many.
  have hint {x} (hx : x ∈ closedBall q₀ s) (hgx : g x = 0) : x ∈ ball q₀ s := by
    by_contra hxb
    have hxf : x ∈ frontier (U : Set E) := by
      rw [hfr, mem_sphere]
      exact le_antisymm hx (not_lt.1 hxb)
    have h₁ := hgF x hx
    rw [hgx, zero_sub, norm_neg] at h₁
    exact absurd (hβF x hxf) (by simpa using h₁)
  have hfin : (g ⁻¹' {0} ∩ U).Finite := by
    have hK : (g ⁻¹' {0} ∩ closedBall q₀ s).Finite := by
      refine ((isCompact_closedBall q₀ s).inter_left
        (isClosed_singleton.preimage g.continuous)).finite_of_finite_nhdsWithin fun x hx ↦ ?_
      refine ⟨{x}, ?_, finite_singleton x⟩
      have h₁ := eventually_nhdsWithin_iff.1 (hg x (hint hx.2 hx.1) hx.1).1
      filter_upwards [mem_nhdsWithin_of_mem_nhds h₁, self_mem_nhdsWithin] with p hp hpg
      by_contra hpx
      exact hp hpx hpg.1
    exact hK.subset (inter_subset_inter_right _ ball_subset_closedBall)
  have hFU : F ⁻¹' {0} ∩ U = {q₀} := by
    ext x
    refine ⟨fun hx ↦ hF x (ball_subset_closedBall hx.2) hx.1, ?_⟩
    rintro rfl
    exact ⟨hF₀, mem_ball_self hs⟩
  have hFfin : (F ⁻¹' {0} ∩ U).Finite := hFU ▸ finite_singleton q₀
  have key := hdeg g fun x hx ↦ hgF x (hfrK hx)
  rw [o.localDegree_restrict_eq_sum_localIndex o hE hE hfin,
    o.localDegree_restrict_eq_sum_localIndex o hE hE hFfin,
    Finset.sum_congr rfl fun x hx ↦ (hg x ((hfin.mem_toFinset.1 hx).2)
      (hfin.mem_toFinset.1 hx).1).2] at key
  have hsing : hFfin.toFinset = {q₀} := by ext x; simp [hFU]
  rw [hsing, Finset.sum_singleton] at key
  rw [← key]
  have : hfin.toFinset.Nonempty := ⟨q₀, hfin.mem_toFinset.2 ⟨hg₀, mem_ball_self hs⟩⟩
  simpa using this.card_pos

/-- At a transverse intersection of two discs which are holomorphic for a complex structure `K`
there, close to `i`, the local index is one. -/
private theorem eventually_ne_and_localIndex_eq_one {n : ℕ} (hn : finrank ℝ (ℂ × ℂ) = n)
    (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) n) {g : C(ℂ × ℂ, ℂ × ℂ)} {ψ₁ ψ₂ : ℂ → ℂ × ℂ}
    {q : ℂ × ℂ} {K : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hg : ∀ᶠ p in 𝓝 q, g p = ψ₁ p.1 - ψ₂ p.2)
    (h₁ : DifferentiableAt ℝ ψ₁ q.1) (h₂ : DifferentiableAt ℝ ψ₂ q.2)
    (hKK : ∀ v, K (K v) = -v)
    (hK : ∀ D : ℂ × ℂ →L[ℝ] ℂ × ℂ, (∀ v, D (I • v) = K (D v)) → Injective D → 0 < D.det)
    (hCR₁ : fderiv ℝ ψ₁ q.1 1 + K (fderiv ℝ ψ₁ q.1 I) = 0)
    (hCR₂ : fderiv ℝ ψ₂ q.2 1 + K (fderiv ℝ ψ₂ q.2 I) = 0)
    (hinj : Injective ((fderiv ℝ ψ₁ q.1).coprod (-fderiv ℝ ψ₂ q.2))) :
    (∀ᶠ p in 𝓝[≠] q, g p ≠ 0) ∧ o.localIndex o g q = 1 := by
  have hD : HasFDerivAt g ((fderiv ℝ ψ₁ q.1).coprod (-fderiv ℝ ψ₂ q.2)) q :=
    (h₁.hasFDerivAt.comp_fst_sub_comp_snd h₂.hasFDerivAt).congr_of_eventuallyEq hg
  have hlin (ψ : ℂ →L[ℝ] ℂ × ℂ) (h : ψ 1 + K (ψ I) = 0) (z : ℂ) : ψ (I * z) = K (ψ z) :=
    (LinearMap.forall_apply_I_mul_eq_iff (ψ : ℂ →ₗ[ℝ] ℂ × ℂ)
      (A := (K : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)) hKK).2 h z
  have hdet := hK _ (fun v ↦ by
    simp [hlin _ hCR₁, hlin _ hCR₂]) hinj
  refine ⟨hD.eventually_ne ⟨_, (((fderiv ℝ ψ₁ q.1).coprod
    (-fderiv ℝ ψ₂ q.2)).toContinuousLinearEquivOfDetNeZero hdet.ne').antilipschitzWith⟩, ?_⟩
  rw [o.localIndex_eq_sign_det hn hD hdet.ne', sign_pos hdet]
  rfl

/-- The perturbed discs meet at the centre transversely if their first jets are independent. -/
private theorem injective_coprod_of_linearIndependent {ψ₁ ψ₂ : ℂ →L[ℝ] ℂ × ℂ}
    (h₁ : ψ₁ 1 + I • ψ₁ I = 0) (h₂ : ψ₂ 1 + I • ψ₂ I = 0)
    (h : LinearIndependent ℂ ![ψ₁ 1, ψ₂ 1]) : Injective (ψ₁.coprod (-ψ₂)) := by
  have hlin (ψ : ℂ →L[ℝ] ℂ × ℂ) (h : ψ 1 + I • ψ I = 0) (z : ℂ) : ψ z = z • ψ 1 := by
    have hI (z : ℂ) : ψ (I * z) = I • ψ z :=
      (LinearMap.forall_apply_I_mul_eq_iff (ψ : ℂ →ₗ[ℝ] ℂ × ℂ)
        (A := ((I • ContinuousLinearMap.id ℝ (ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))
        fun v ↦ by simp [smul_smul]).2 (by simpa using h) z
    simpa using LinearMap.map_smul_of_map_I_smul (ψ : ℂ →ₗ[ℝ] ℂ × ℂ) hI z 1
  convert LinearMap.injective_fst_smulRight_sub_snd_smulRight_iff.2 h using 1
  funext p
  simp [hlin _ h₁ p.1, hlin _ h₂ p.2, sub_eq_add_neg]

section Pair

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {u₁ u₂ : ℂ → ℂ × ℂ} {a b : ℂ} {r c₁ c₂ : ℝ}
  {Φ₁ Φ₂ : ℂ × ℂ → ℂ → ℂ × ℂ}

/-- **The perturbed intersections count one.** Let the perturbation `v` be regular away from the
centre and let the perturbed first jets at the centre be independent. Then every intersection of
the perturbed discs at which `J` is close to `i` is isolated and has local index one. -/
private theorem isolated_and_localIndex_eq_one {n : ℕ} (hn : finrank ℝ (ℂ × ℂ) = n)
    (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) n) (h₁ : IsPerturbation J u₁ a r c₁ Φ₁)
    (h₂ : IsPerturbation J u₂ b r c₂ Φ₂) (hJ₁ : ∀ v, J (u₁ a) v = I • v)
    (hJ₂ : ∀ v, J (u₂ b) v = I • v) {U : Set ((ℂ × ℂ) × (ℂ × ℂ) × ℂ × ℂ)}
    {v : (ℂ × ℂ) × ℂ × ℂ} (hv : v ∈ ball 0 r)
    (hreg : IsRegularParameterOn (perturbedDiff Φ₁ Φ₂) U 0 v)
    (hind : LinearIndependent ℂ ![fderiv ℝ u₁ a 1 + v.1, fderiv ℝ u₂ b 1 + v.2])
    {q : ℂ × ℂ} (hq : q ∈ ball (a, b) r) (hqU : q ≠ (a, b) → (q, v) ∈ U)
    {g : C(ℂ × ℂ, ℂ × ℂ)} (hg : ∀ᶠ p in 𝓝 q, g p = perturbedDiff Φ₁ Φ₂ (p, v)) (hgq : g q = 0)
    (hKK : ∀ w, J (Φ₁ v.1 q.1) (J (Φ₁ v.1 q.1) w) = -w)
    (hK : ∀ D : ℂ × ℂ →L[ℝ] ℂ × ℂ, (∀ w, D (I • w) = J (Φ₁ v.1 q.1) (D w)) →
      Injective D → 0 < D.det) :
    (∀ᶠ p in 𝓝[≠] q, g p ≠ 0) ∧ o.localIndex o g q = 1 := by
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
  refine eventually_ne_and_localIndex_eq_one hn o (ψ₁ := Φ₁ v.1) (ψ₂ := Φ₂ v.2) hg hd₁ hd₂ hKK hK
    hCR₁ (heq ▸ hCR₂) ?_
  by_cases hqab : q = (a, b)
  · subst hqab
    rw [h₁.apply_centre _ hv'.1, hJ₁] at hCR₁
    rw [h₂.apply_centre _ hv'.2, hJ₂] at hCR₂
    refine injective_coprod_of_linearIndependent hCR₁ hCR₂ ?_
    simpa only [h₁.jet _ hv'.1, h₂.jet _ hv'.2] using hind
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
    (h₁ : IsPerturbation J u₁ a r c₁ Φ₁) (h₂ : IsPerturbation J u₂ b r c₂ Φ₂) {K : Set (ℂ × ℂ)}
    (hK : IsCompact K) (hKr : K ⊆ ball (a, b) r) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ v in 𝓝 (0 : (ℂ × ℂ) × ℂ × ℂ), ∀ q ∈ K,
      ‖perturbedDiff Φ₁ Φ₂ (q, v) - (u₁ q.1 - u₂ q.2)‖ < β := by
  refine hK.eventually_forall_of_forall_eventually (P := fun v q ↦
    ‖perturbedDiff Φ₁ Φ₂ (q, v) - (u₁ q.1 - u₂ q.2)‖ < β) fun q hq ↦ ?_
  have h0 (p : ℂ × ℂ) : perturbedDiff Φ₁ Φ₂ (p, 0) = u₁ p.1 - u₂ p.2 := by
    simp [perturbedDiff, h₁.zero_apply, h₂.zero_apply]
  have hc : ContinuousAt (perturbedDiff Φ₁ Φ₂) (q, 0) :=
    (contDiffAt_perturbedDiff h₁ h₂ (hKr hq) (mem_ball_self hr)).continuousAt
  have hf₁ : ContinuousAt (fun z : ((ℂ × ℂ) × ℂ × ℂ) × ℂ × ℂ ↦ (z.2, z.1)) (0, q) := by fun_prop
  have hf₂ : ContinuousAt (fun z : ((ℂ × ℂ) × ℂ × ℂ) × ℂ × ℂ ↦
      (z.2, (0 : (ℂ × ℂ) × ℂ × ℂ))) (0, q) := by fun_prop
  have hc₁ := hc.comp_of_eq hf₁ rfl
  have hc₂ := hc.comp_of_eq hf₂ rfl
  have hlim := (hc₁.sub hc₂).norm.eventually_lt continuousAt_const
    (show ‖perturbedDiff Φ₁ Φ₂ (q, 0) - perturbedDiff Φ₁ Φ₂ (q, 0)‖ < β by simpa using hβ)
  exact hlim.mono fun z hz ↦ by rw [← h0]; exact hz

/-- The perturbed disc stays in a given neighbourhood of the centre near the centre. -/
private theorem IsPerturbation.exists_pos_forall_mem {u : ℂ → ℂ × ℂ} {c : ℝ}
    {Φ : ℂ × ℂ → ℂ → ℂ × ℂ} (hr : 0 < r) (h : IsPerturbation J u a r c Φ) {N : Set (ℂ × ℂ)}
    (hN : N ∈ 𝓝 (u a)) : ∃ δ > 0, ∀ v ∈ ball (0 : ℂ × ℂ) δ, ∀ z ∈ ball a δ, Φ v z ∈ N := by
  have hc := (h.contDiffAt (mem_ball_self hr) (mem_ball_self hr)).continuousAt
  have hN' : uncurry Φ ⁻¹' N ∈ 𝓝 ((0 : ℂ × ℂ), a) := hc.preimage_mem_nhds (by
    simpa [uncurry, h.zero_apply] using hN)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hN'
  refine ⟨δ, hδ, fun v hv z hz ↦ (?_ : (v, z) ∈ uncurry Φ ⁻¹' N)⟩
  refine hsub ?_
  rw [← ball_prod_same]
  exact ⟨hv, hz⟩

/-- The maps required by `localIndex_pos_of_forall_exists`: arbitrarily small perturbations of the
two discs all of whose intersections count one. -/
private theorem exists_perturbation_localIndex_eq_one {n : ℕ} (hn : finrank ℝ (ℂ × ℂ) = n)
    (o : HomologicalOrientation (ℂ × ℂ) (ℂ × ℂ) n) (hr : 0 < r) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : IsPerturbation J u₁ a r c₁ Φ₁) (h₂ : IsPerturbation J u₂ b r c₂ Φ₂)
    (hJ₁ : ∀ v, J (u₁ a) v = I • v) (hab : u₁ a = u₂ b) {s δ : ℝ} (hs : 0 < s) (hsr : s < r)
    (hδ : 0 < δ)
    (hK : ∀ v ∈ ball (0 : ℂ × ℂ) δ, ∀ z ∈ ball a s, (∀ w, J (Φ₁ v z) (J (Φ₁ v z) w) = -w) ∧
      ∀ D : ℂ × ℂ →L[ℝ] ℂ × ℂ, (∀ w, D (I • w) = J (Φ₁ v z) (D w)) → Injective D → 0 < D.det)
    {β : ℝ} (hβ : 0 < β) :
    ∃ g : C(ℂ × ℂ, ℂ × ℂ),
      (∀ q ∈ closedBall (a, b) s, ‖g q - (u₁ q.1 - u₂ q.2)‖ < β) ∧ g (a, b) = 0 ∧
      ∀ q ∈ ball (a, b) s, g q = 0 → (∀ᶠ p in 𝓝[≠] q, g p ≠ 0) ∧ o.localIndex o g q = 1 := by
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
  · rw [hg' _ (mem_closedBall_self hs.le), perturbedDiff, h₁.apply_centre _ hv'.1,
      h₂.apply_centre _ hv'.2, hab, sub_self]
  · have hqr := hKr (ball_subset_closedBall hq)
    have hq₁ : q.1 ∈ ball a s := by
      rw [← ball_prod_same] at hq
      exact hq.1
    have hKq := hK v.1 hvδ'.1 q.1 hq₁
    refine isolated_and_localIndex_eq_one hn o h₁ h₂ hJ₁ (hab ▸ hJ₁) hvr hreg hind hqr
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
  obtain ⟨r₁, hr₁, c₁, hc₁, Φ₁, hΦ₁, h0₁, h₁⟩ :=
    exists_pos_exists_contDiffOn_uncurry_cauchyRiemann_perturbation hJ hJJ hu₁ hCR₁
  obtain ⟨r₂, hr₂, c₂, hc₂, Φ₂, hΦ₂, h0₂, h₂⟩ :=
    exists_pos_exists_contDiffOn_uncurry_cauchyRiemann_perturbation (hab ▸ hJ) (hab ▸ hJJ) hu₂ hCR₂
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hP₁ : IsPerturbation J u₁ a (min r₁ r₂) c₁ Φ₁ := IsPerturbation.mono ⟨hΦ₁, h0₁,
    fun v hv ↦ (h₁ v hv).1, fun v hv ↦ (h₁ v hv).2.1, fun v hv ↦ (h₁ v hv).2.2.1,
    fun v hv ↦ (h₁ v hv).2.2.2⟩ (min_le_left _ _)
  have hP₂ : IsPerturbation J u₂ b (min r₁ r₂) c₂ Φ₂ := IsPerturbation.mono ⟨hΦ₂, h0₂,
    fun v hv ↦ (h₂ v hv).1, fun v hv ↦ (h₂ v hv).2.1, fun v hv ↦ (h₂ v hv).2.2.1,
    fun v hv ↦ (h₂ v hv).2.2.2⟩ (min_le_right _ _)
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
  refine localIndex_pos_of_forall_exists hn o hs ?_ (fun q hq hFq ↦ ?_) fun β hβ ↦ ?_
  · rw [hF.self_of_nhds, hab, sub_self]
  · by_contra h
    exact (hball q (hsub hq)).2 h hFq
  · obtain ⟨g, hg, h⟩ := exists_perturbation_localIndex_eq_one hn o hr hc₁ hc₂ hP₁ hP₂ hJi hab hs
      hsr hδ (fun v hv z hz ↦ hN v hv z (ball_subset_ball hsδ.le hz)) hβ
    exact ⟨g, fun q hq ↦ by rw [(hball q (hsub hq)).1]; exact hg q hq, h⟩

end TauCeti
