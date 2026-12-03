/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ChargePositivity
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ClosedCurve
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Regularity
public import TauCeti.Geometry.Symplectic.Manifold.PositiveCohomologyAssignment
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.RingTheory.Polynomial.Vieta

/-!
# The positive cohomology assignment of the root multigraph

Let `b₁, …, b_m` be `C¹` functions on an open set `U` of the base `ℂ`, with `b_j(y) = e_j(R(y))`
for the multiset `R(y)` of the `m` roots of

`P_y(W) = ∏_{a ∈ R(y)} (W - a) = Wᵐ - b₁(y) W^(m-1) + ⋯ + (-1)ᵐ b_m(y)`,

solving the equation of the elementary symmetric functions of `m` solutions of the real
Cauchy–Riemann operator `D_C = \bar∂ + ν W + μ \bar W`,

`\bar∂ b_j + j ν b_j + (∑_{w ∈ R} \bar w e_{j-1}(R ∖ w)) μ = 0`,  `1 ≤ j ≤ m`.

In Taubes's analysis of Seiberg–Witten solutions concentrating along a pseudoholomorphic curve
`C`, these are the limits of the Newton coefficients of the normal moments of the curvature
current, and the root multigraph `Z = {(y, w) : y ∈ U, w ∈ R(y)}` in the normal model `ℂ × ℂ`,
with the almost complex structure `J_N` of `D_C` (`TauCeti.smoothNormalModelStructure`), is the
candidate limiting curve. Taubes reconstructs a pseudoholomorphic curve from a closed set together
with a positive cohomology assignment to it (`TauCeti.PositiveCohomologyAssignment`). This file
supplies that assignment for the root multigraph, on the open set `V = U × ℂ` of the points lying
over `U`, with the restriction of `J_N` (smooth coefficients `ν`, `μ` are assumed so that `J_N` is
a smooth almost complex structure).

* **The root polynomial.** `(y, w) ↦ P_y(w)` is a continuous function on `V`
  (`TauCeti.rootPolynomialMap`): by Vieta's formulas it is the polynomial in `w` with coefficients
  `± b_j(y)`. Its zero set is the root multigraph
  (`TauCeti.preimage_rootPolynomialMap_zero`).
* **Positivity.** A disc `σ` in `V` meeting the multigraph, with compact preimage of it, that is
  the restriction of a map pseudoholomorphic on the unit disc for the restriction of `J_N`, has
  positive zero charge for the root polynomial
  (`TauCeti.zeroCharge_rootPolynomialMap_pos`). Read through the inclusion `V ⊆ ℂ × ℂ`, such a
  map is `J_N`-holomorphic in the sense of `TauCeti.IsJHolomorphicOn`
  (`TauCeti.isPseudoholomorphicOn_iff_isJHolomorphicOn`), hence `C¹`, smooth coefficients being
  Hölder continuous (`TauCeti.IsJHolomorphicOn.contDiffOn_one_of_normalModelStructure`). So the
  positivity of intersections of `C¹` `J_N`-holomorphic discs with the root multigraph applies
  (`TauCeti.zeroCharge_pos_of_isJHolomorphicOn_normalModelStructure`).
* **The assignment.** The integer of a disc `σ` with compact preimage of `Z` is the zero charge
  of `σ` for the root polynomial (`ContinuousMap.zeroCharge`): the number of zeros of
  `P_{σ₁}(σ₂)` on the disc, counted with their topological multiplicities
  (`TauCeti.PositiveCohomologyAssignment.rootMultigraph`,
  `TauCeti.PositiveCohomologyAssignment.charge_rootMultigraph`). The vacuum, homotopy, degree and
  additivity laws hold for the zero charges of every continuous function, and positivity is the
  previous item.
* **Vertical discs.** The disc `z ↦ (y₀, c + r z)` in the fibre over `y₀` has zero charge the
  number of roots `a ∈ R(y₀)`, with multiplicity, in the open disc of centre `c` and radius `r`
  (`TauCeti.zeroCharge_rootPolynomialMap_eq_card_filter`). When that disc contains all of them,
  its integer is `m`: the multigraph has degree `m` over the base
  (`TauCeti.PositiveCohomologyAssignment.charge_rootMultigraph_eq_of_forall_norm_sub_lt`).

The local charges of the assignment at the isolated points of a disc are the local intersection
multiplicities of the disc with the branches of the multigraph, counted with the multiplicities of
the roots, and the general theory of positive cohomology assignments applies to them
(`TauCeti.PositiveCohomologyAssignment.charge_eq_sum_localCharge`).

## Main definitions

* `TauCeti.rootPolynomialMap`: the root polynomial `(y, w) ↦ P_y(w)` on the points over `U`.
* `TauCeti.PositiveCohomologyAssignment.rootMultigraph`: the positive cohomology assignment of
  the root multigraph for `J_N`.

## Main results

* `TauCeti.zeroCharge_rootPolynomialMap_pos`: positivity on pseudoholomorphic discs.
* `TauCeti.zeroCharge_rootPolynomialMap_eq_card_filter`: the zero charges of vertical discs.
* `TauCeti.PositiveCohomologyAssignment.charge_rootMultigraph_eq_of_forall_norm_sub_lt`: the
  degree `m` of the multigraph over the base.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 6 and 7.
-/

public section

noncomputable section

open Complex Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff Complex.UnitDisc

namespace TauCeti

variable {U : Opens ℂ} {m : ℕ} {b : ℕ → ℂ → ℂ} {R : ℂ → Multiset ℂ}

/-- **The root polynomial** `(y, w) ↦ P_y(w) = ∏_{a ∈ R(y)} (w - a)` on the open set
`Opens.comap (ContinuousMap.fst) U` of the points of `ℂ × ℂ` lying over `U`. It is continuous
because, by Vieta's formulas, it is `wᵐ + ∑_{j = 1}^m (-1)ʲ b_j(y) w^(m-j)` for coefficients
`b_j(y) = e_j(R(y))` continuous on `U`. -/
def rootPolynomialMap (hb : ∀ j ∈ Finset.Icc 1 m, ContinuousOn (b j) U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Finset.Icc 1 m, b j y = (R y).esymm j) :
    C(Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U, ℂ) where
  toFun p := ((R (p : ℂ × ℂ).1).map fun a ↦ (p : ℂ × ℂ).2 - a).prod
  continuous_toFun := by
    have hfst : Continuous fun p : Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U ↦
        (p : ℂ × ℂ).1 := continuous_fst.comp continuous_subtypeVal
    have hsnd : Continuous fun p : Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U ↦
        (p : ℂ × ℂ).2 := continuous_snd.comp continuous_subtypeVal
    have hΨ : Continuous fun p : Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U ↦
        (p : ℂ × ℂ).2 ^ m +
          ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * b j (p : ℂ × ℂ).1 * (p : ℂ × ℂ).2 ^ (m - j) :=
      (hsnd.pow m).add (continuous_finsetSum _ fun j hj ↦
        (continuous_const.mul ((hb j hj).comp_continuous hfst fun p ↦ p.property)).mul (hsnd.pow _))
    exact hΨ.congr fun p ↦ Multiset.pow_add_sum_eq_prod_map_sub (hR _ p.property).1
      (hR _ p.property).2 _

section RootPolynomial

variable {hb : ∀ j ∈ Finset.Icc 1 m, ContinuousOn (b j) U}
  {hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Finset.Icc 1 m, b j y = (R y).esymm j}

@[simp]
theorem rootPolynomialMap_apply (p : Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U) :
    rootPolynomialMap hb hR p = ((R (p : ℂ × ℂ).1).map fun a ↦ (p : ℂ × ℂ).2 - a).prod :=
  (rfl)

/-- The root polynomial vanishes exactly on the root multigraph: `P_y(w) = 0` if and only if
`w ∈ R(y)`. -/
theorem rootPolynomialMap_eq_zero_iff {p : Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U} :
    rootPolynomialMap hb hR p = 0 ↔ (p : ℂ × ℂ).2 ∈ R (p : ℂ × ℂ).1 := by
  simp [Multiset.prod_eq_zero_iff, sub_eq_zero]

/-- The zero set of the root polynomial is the root multigraph `{(y, w) : y ∈ U, w ∈ R(y)}`. -/
theorem preimage_rootPolynomialMap_zero :
    rootPolynomialMap hb hR ⁻¹' {0} =
      {p : Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U | (p : ℂ × ℂ).2 ∈ R (p : ℂ × ℂ).1} :=
  Set.ext fun _ ↦ rootPolynomialMap_eq_zero_iff

/-! ### Vertical discs -/

/-- The polynomial `z ↦ ∏_{a ∈ S} (c + r z - a)` on the unit disc: the root polynomial of a
multiset `S` read along the disc of centre `c` and radius `r` in a fibre. -/
private def fibrePolynomial (c : ℂ) (r : ℝ) (S : Multiset ℂ) : C(𝔻, ℂ) where
  toFun z := (S.map fun a ↦ c + r * (z : ℂ) - a).prod
  continuous_toFun := continuous_multiset_prod _ fun _ _ ↦ by fun_prop

/-- The zeros of the fibre polynomial on the unit disc form a finite, hence compact, set. -/
private theorem isCompact_preimage_fibrePolynomial_zero (c : ℂ) {r : ℝ} (hr : 0 < r)
    (S : Multiset ℂ) :
    IsCompact (ContinuousMap.id 𝔻 ⁻¹' (fibrePolynomial c r S ⁻¹' {0})) := by
  refine Set.Finite.isCompact (((S.map fun a ↦ (a - c) / r).toFinset.finite_toSet.preimage
    Complex.UnitDisc.coe_injective.injOn).subset fun z hz ↦ ?_)
  obtain ⟨a, ha, hz⟩ : ∃ a ∈ S, c + r * (z : ℂ) - a = 0 := by
    simpa [fibrePolynomial, Multiset.prod_eq_zero_iff] using hz
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  simp only [mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨a, ha, by field_simp; linear_combination -hz⟩

/-- The zero charge of one factor `z ↦ c + r z - a` along the unit disc is `1` when `a` lies in
the open disc of centre `c` and radius `r`, and `0` otherwise. -/
private theorem zeroCharge_fibrePolynomial_singleton (c a : ℂ) {r : ℝ} (hr : 0 < r) :
    (fibrePolynomial c r {a}).zeroCharge (ContinuousMap.id 𝔻) = if ‖a - c‖ < r then 1 else 0 := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have happ (z : 𝔻) : fibrePolynomial c r {a} z = c + r * (z : ℂ) - a := by
    simp [fibrePolynomial]
  split_ifs with ha
  · -- The only zero is `z₀ = (a - c) / r`, a simple zero of the affine function.
    have hz₀ : ‖(a - c) / r‖ < 1 := by
      rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
    set z₀ : 𝔻 := Complex.UnitDisc.mk _ hz₀
    have hs (z : 𝔻) :
        fibrePolynomial c r {a} (ContinuousMap.id 𝔻 z) = 0 ↔ z ∈ ({z₀} : Finset 𝔻) := by
      rw [ContinuousMap.id_apply, happ, Finset.mem_singleton, ← Complex.UnitDisc.coe_inj,
        Complex.UnitDisc.coe_mk]
      constructor <;> intro h
      · field_simp
        linear_combination h
      · rw [h]
        field_simp
        ring
    rw [ContinuousMap.zeroCharge_eq_sum_analyticOrderNatAt (φ := fun w ↦ c + r * w - a)
      (fun z ↦ (happ z).symm) (by fun_prop) _ hs, Finset.sum_singleton]
    have h1 : analyticOrderAt (fun w : ℂ ↦ c + r * w - a) z₀ = 1 := by
      refine AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by fun_prop) ?_ ?_
      · rw [Complex.UnitDisc.coe_mk]
        field_simp
        ring
      · have hd : HasDerivAt (fun w : ℂ ↦ c + r * w - a) r (z₀ : ℂ) := by
          simpa using ((hasDerivAt_id (z₀ : ℂ)).const_mul (r : ℂ)).const_add c |>.sub_const a
        rwa [hd.deriv]
    simp [analyticOrderNatAt, h1]
  · refine ContinuousMap.zeroCharge_eq_zero_of_forall_ne_zero fun z hz ↦ ha ?_
    rw [ContinuousMap.id_apply, happ] at hz
    have hac : a - c = r * (z : ℂ) := by linear_combination -hz
    rw [hac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr z.norm_lt_one

/-- The zero charge of `z ↦ ∏_{a ∈ S} (c + r z - a)` along the unit disc is the number of points
of `S`, with multiplicity, in the open disc of centre `c` and radius `r`. -/
private theorem zeroCharge_fibrePolynomial (c : ℂ) {r : ℝ} (hr : 0 < r) (S : Multiset ℂ) :
    (fibrePolynomial c r S).zeroCharge (ContinuousMap.id 𝔻) =
      Multiset.card (S.filter fun a ↦ ‖a - c‖ < r) := by
  induction S using Multiset.induction_on with
  | empty =>
    have h0 : fibrePolynomial c r 0 = 1 := by
      ext
      simp [fibrePolynomial]
    simp [h0]
  | cons a S ih =>
    have hmul :
        fibrePolynomial c r (a ::ₘ S) = fibrePolynomial c r {a} * fibrePolynomial c r S := by
      ext z
      simp [fibrePolynomial]
    rw [hmul, ContinuousMap.zeroCharge_mul (isCompact_preimage_fibrePolynomial_zero c hr _)
      (isCompact_preimage_fibrePolynomial_zero c hr _), ih,
      zeroCharge_fibrePolynomial_singleton c a hr, Multiset.filter_cons]
    split_ifs <;> simp [add_comm]

/-- **The zero charges of vertical discs.** Let `σ` be the disc `z ↦ (y₀, c + r z)` of radius
`r > 0` in the fibre over `y₀ ∈ U`. Its zero charge for the root polynomial is the number of roots
`a ∈ R(y₀)`, counted with multiplicity, in the open disc of centre `c` and radius `r`. -/
theorem zeroCharge_rootPolynomialMap_eq_card_filter {y₀ c : ℂ} {r : ℝ} (hr : 0 < r)
    {σ : C(𝔻, Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U)}
    (hσ : ∀ z : 𝔻, (σ z : ℂ × ℂ) = (y₀, c + r * (z : ℂ))) :
    (rootPolynomialMap hb hR).zeroCharge σ = Multiset.card ((R y₀).filter fun a ↦ ‖a - c‖ < r) := by
  have hcomp : (rootPolynomialMap hb hR).comp σ =
      (fibrePolynomial c r (R y₀)).comp (ContinuousMap.id 𝔻) := by
    ext z
    simp [fibrePolynomial, hσ]
  rw [← ContinuousMap.id_zeroCharge_comp, hcomp, ContinuousMap.id_zeroCharge_comp,
    zeroCharge_fibrePolynomial c hr]

end RootPolynomial

variable {ν μ : ℂ → ℂ →L⋆[ℂ] ℂ}

/-- **Positivity of the integers of the root multigraph.** Under the hypotheses of
`TauCeti.PositiveCohomologyAssignment.rootMultigraph`, let `σ` be a disc in the points of
`ℂ × ℂ` over `U`, with compact preimage of the root multigraph and meeting it, which is the
restriction of a map `u` pseudoholomorphic on the unit disc for the restriction of `J_N`. Then
the zero charge of `σ` for the root polynomial is positive. -/
theorem zeroCharge_rootPolynomialMap_pos (hν : ContDiff ℝ ∞ fun y ↦ ν y 1)
    (hμ : ContDiff ℝ ∞ fun y ↦ μ y 1) (hb : ∀ j ∈ Finset.Icc 1 m, ContDiffOn ℝ 1 (b j) U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Finset.Icc 1 m, b j y = (R y).esymm j)
    (heq : ∀ y ∈ U, ∀ j ∈ Finset.Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    {σ : C(𝔻, Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U)}
    (h : IsCompact (σ ⁻¹' {p | (p : ℂ × ℂ).2 ∈ R (p : ℂ × ℂ).1}))
    {u : ℂ → Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U} (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
      ((smoothNormalModelStructure hν hμ).restrictOpen
        (Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U)) u (ball 0 1))
    (hZ : ∃ z, (σ z : ℂ × ℂ).2 ∈ R (σ z : ℂ × ℂ).1) :
    0 < (rootPolynomialMap (fun j hj ↦ (hb j hj).continuousOn) hR).zeroCharge σ := by
  -- Read the disc in `ℂ × ℂ`: it is `J_N`-holomorphic in the sense of `IsJHolomorphicOn`.
  have hhol' : IsJHolomorphicOn (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
      (normalModelStructure (ν · 1) (μ · 1)) (fun t ↦ (u t : ℂ × ℂ)) (ball 0 1) := by
    have h := (((smoothNormalModelStructure hν hμ).isPseudoholomorphic_subtype_val
      (Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U)).isPseudoholomorphicOn univ).comp hhol
      (mapsTo_univ _ _)
    rw [isPseudoholomorphicOn_iff_isJHolomorphicOn,
      funext (AlmostComplexStructure.constSmooth_almostComplexStructureAt _),
      funext (almostComplexStructureAt_smoothNormalModelStructure hν hμ)] at h
    exact h
  have huU : MapsTo (fun t ↦ (u t : ℂ × ℂ).1) (ball 0 1) U := fun t _ ↦ (u t).property
  -- Smooth coefficients are Lipschitz, hence Hölder, on compact sets, so the disc is `C¹`.
  have hhold {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (K : Set ℂ) (hK : IsCompact K) :
      ∃ C, HolderOnWith C 1 f K := by
    obtain ⟨C, hC⟩ := ((hf.of_le (by simp)).locallyLipschitz (𝕂 := ℝ)).locallyLipschitzOn
      |>.exists_lipschitzOnWith_of_compact hK
    exact ⟨C, hC.holderOnWith⟩
  have huC := hhol'.contDiffOn_one_of_normalModelStructure one_pos
    (fun K _ hK ↦ hhold hν K hK) (fun K _ hK ↦ hhold hμ K hK) isOpen_ball huU
  -- A conjugate-linear form `L` on `ℂ` is `L 1 • conj`, so the forms are continuous.
  have hform {L : ℂ → ℂ →L⋆[ℂ] ℂ} (hL : ContDiff ℝ ∞ fun y ↦ L y 1) : ContinuousOn L U := by
    have hL' : L = fun y ↦ L y 1 • ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ) := by
      funext y
      refine ContinuousLinearMap.ext fun ξ ↦ ?_
      conv_lhs => rw [← mul_one ξ, ← smul_eq_mul, ContinuousLinearMap.map_smulₛₗ]
      simp [mul_comm]
    rw [hL']
    exact hL.continuous.continuousOn.smul continuousOn_const
  refine zeroCharge_pos_of_isJHolomorphicOn_normalModelStructure U.isOpen hb hR (hform hν)
    (hform hμ) heq huU huC hhol' (fun z ↦ by rw [← hu z, rootPolynomialMap_apply])
    (by rwa [preimage_rootPolynomialMap_zero]) ?_
  obtain ⟨z, hz⟩ := hZ
  exact ⟨z, rootPolynomialMap_eq_zero_iff.2 hz⟩

/-- **The positive cohomology assignment of the root multigraph.** Let `b₁, …, b_m` be `C¹` on
the open set `U`, with `b_j(y) = e_j(R(y))` for multisets `R(y)` of `m` points, solving the
equation of the elementary symmetric functions of `m` solutions of
`D_C = \bar∂ + ν W + μ \bar W`, with `ν` and `μ` smooth. The zero charges of the root polynomial
`(y, w) ↦ P_y(w)` (`TauCeti.rootPolynomialMap`) form a positive cohomology assignment to the root
multigraph `{(y, w) : y ∈ U, w ∈ R(y)}` in the points of `ℂ × ℂ` over `U`, for the restriction of
the structure `J_N` of `D_C`. -/
def PositiveCohomologyAssignment.rootMultigraph (hν : ContDiff ℝ ∞ fun y ↦ ν y 1)
    (hμ : ContDiff ℝ ∞ fun y ↦ μ y 1) (hb : ∀ j ∈ Finset.Icc 1 m, ContDiffOn ℝ 1 (b j) U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Finset.Icc 1 m, b j y = (R y).esymm j)
    (heq : ∀ y ∈ U, ∀ j ∈ Finset.Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0) :
    PositiveCohomologyAssignment
      ((smoothNormalModelStructure hν hμ).restrictOpen
        (Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U))
      {p : Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U | (p : ℂ × ℂ).2 ∈ R (p : ℂ × ℂ).1} where
  charge σ _ := (rootPolynomialMap (fun j hj ↦ (hb j hj).continuousOn) hR).zeroCharge σ
  charge_eq_zero _ _ hZ := ContinuousMap.zeroCharge_eq_zero_of_forall_ne_zero fun z hz ↦
    hZ z (rootPolynomialMap_eq_zero_iff.1 hz)
  charge_eq_of_homotopy F hF _ _ :=
    ContinuousMap.zeroCharge_eq_of_homotopy _ F (by rwa [preimage_rootPolynomialMap_zero])
  charge_comp o _ h _ hθ _ :=
    ContinuousMap.zeroCharge_comp o (by rwa [preimage_rootPolynomialMap_zero]) hθ
  charge_eq_sum _ h c r hc hr hdisj hcov _ :=
    ContinuousMap.zeroCharge_eq_sum (by rwa [preimage_rootPolynomialMap_zero]) c r hc hr hdisj
      fun z hz ↦ hcov z (rootPolynomialMap_eq_zero_iff.1 hz)
  charge_pos _ h _ hu hhol _ hZ := zeroCharge_rootPolynomialMap_pos hν hμ hb hR heq h hu hhol hZ

section RootMultigraph

variable (hν : ContDiff ℝ ∞ fun y ↦ ν y 1) (hμ : ContDiff ℝ ∞ fun y ↦ μ y 1)
  (hb : ∀ j ∈ Finset.Icc 1 m, ContDiffOn ℝ 1 (b j) U)
  (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Finset.Icc 1 m, b j y = (R y).esymm j)
  (heq : ∀ y ∈ U, ∀ j ∈ Finset.Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
    ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)

/-- The integer of a disc for the root multigraph is its zero charge for the root polynomial. -/
@[simp]
theorem PositiveCohomologyAssignment.charge_rootMultigraph
    (σ : C(𝔻, Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U))
    (h : IsCompact (σ ⁻¹' {p | (p : ℂ × ℂ).2 ∈ R (p : ℂ × ℂ).1})) :
    (rootMultigraph hν hμ hb hR heq).charge σ h =
      (rootPolynomialMap (fun j hj ↦ (hb j hj).continuousOn) hR).zeroCharge σ :=
  (rfl)

/-- **The root multigraph has degree `m` over the base.** A vertical disc `z ↦ (y₀, c + r z)`,
`r > 0`, whose open disc of centre `c` and radius `r` contains every root `a ∈ R(y₀)`, has integer
`m` for the root multigraph: it meets the multigraph in the `m` roots over `y₀`, counted with
multiplicity. -/
theorem PositiveCohomologyAssignment.charge_rootMultigraph_eq_of_forall_norm_sub_lt
    {y₀ c : ℂ} {r : ℝ} (hr : 0 < r) {σ : C(𝔻, Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U)}
    (hσ : ∀ z : 𝔻, (σ z : ℂ × ℂ) = (y₀, c + r * (z : ℂ))) (hroots : ∀ a ∈ R y₀, ‖a - c‖ < r)
    (h : IsCompact (σ ⁻¹' {p | (p : ℂ × ℂ).2 ∈ R (p : ℂ × ℂ).1})) :
    (rootMultigraph hν hμ hb hR heq).charge σ h = m := by
  have hy₀ : y₀ ∈ U := by
    simpa [hσ] using (σ 0).property
  rw [charge_rootMultigraph, zeroCharge_rootPolynomialMap_eq_card_filter hr hσ,
    Multiset.filter_eq_self.2 hroots, (hR y₀ hy₀).1]

end RootMultigraph

end TauCeti
