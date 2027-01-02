/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.LinearAlgebra.Pi
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Broken polynomials in Lᵖ on a simplicial mesh

The map `TauCeti.SimplicialMesh.brokenPolyToLp` realizes a family of formal polynomials
as one function class on the open mesh domain. In positive dimension this is injective,
even though the values on shared facets need not agree.

In L² the image of the degree-bounded families is a finite-dimensional subspace.
Its orthogonal projection is characterized by the cell integrals in the pressure equation
of the mixed finite element method for diffusion. It is contractive on every cell. So every square
integrable function has the same polynomial moments as a broken polynomial whose norm is no larger
on any cell (`TauCeti.SimplicialMesh.exists_mem_brokenPoly_moments_eq`).
-/

public section

noncomputable section

open MeasureTheory MvPolynomial Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ

private theorem memLp_sum_indicator_polynomialEval (p : ℝ≥0∞) (q : Fin M.numCells → P) :
    MemLp (∑ i, (interior (M.cell i).closedInterior).indicator (polynomialEvalₗ (Fin d) (q i)))
      p (volume.restrict (M.domainOpens : Set E)) := by
  apply MemLp.restrict
  refine memLp_finsetSum' _ fun i _ ↦ ?_
  rw [memLp_indicator_iff_restrict isOpen_interior.measurableSet.nullMeasurableSet]
  have hc := ((q i).contDiff_polynomialEvalₗ (n := 0)).continuous
  exact hc.continuousOn.memLp_restrict_of_subset_isCompact
    (M.cell i).isCompact_closedInterior isOpen_interior.measurableSet interior_subset p

/-- Sum the polynomial evaluations restricted to the interiors of their cells. In positive
dimension this gives the prescribed polynomial almost everywhere on each cell. -/
def brokenPolyToLp (p : ℝ≥0∞) :
    (Fin M.numCells → P) →ₗ[ℝ] Lp ℝ p (volume.restrict (M.domainOpens : Set E)) where
  toFun q := (M.memLp_sum_indicator_polynomialEval p q).toLp _
  map_add' q r := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    simp [indicator_add', Finset.sum_add_distrib]
  map_smul' c q := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards with x
    simp [Finset.sum_apply, Set.indicator, Finset.mul_sum, mul_ite]

variable [NeZero d] {p : ℝ≥0∞}

/-- On each closed cell the assembled function agrees almost everywhere with that
cell's polynomial, irrespective of the traces from adjacent cells. -/
theorem coeFn_brokenPolyToLp (p : ℝ≥0∞) (q : Fin M.numCells → P)
    (i : Fin M.numCells) :
    ⇑(M.brokenPolyToLp p q) =ᵐ[volume.restrict (M.cell i).closedInterior]
      polynomialEvalₗ (Fin d) (q i) := by
  rw [brokenPolyToLp, LinearMap.coe_mk, AddHom.coe_mk]
  refine Filter.EventuallyEq.trans ((M.ae_restrict_domainOpens_iff.mp
    (M.memLp_sum_indicator_polynomialEval p q).coeFn_toLp) i) ?_
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_indicator_apply_of_mem (t := fun i ↦ interior (M.cell i).closedInterior)
    (fun _ _ _ _ h ↦ M.disjoint_interior_closedInterior h) (Finset.mem_univ i) hx _

/-- Equality in Lᵖ determines every polynomial, including its trace on the cell boundary. -/
theorem brokenPolyToLp_injective (p : ℝ≥0∞) :
    Function.Injective (M.brokenPolyToLp p) := by
  intro q r h
  funext i
  have he := M.coeFn_brokenPolyToLp p q i
  rw [h] at he
  have heq := he.symm.trans (M.coeFn_brokenPolyToLp p r i)
  have hne := (M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i)
  apply polynomialEvalₗ_injective (Fin d)
  exact eq_of_mem_polynomialsDegLE_of_ae_eq_isOpen (mu := volume)
    ((polynomialEvalₗ_mem_polynomialsDegLE_iff _ _ _).2 le_rfl)
    ((polynomialEvalₗ_mem_polynomialsDegLE_iff _ _ _).2 le_rfl)
    (M.cell i).cellOpen.isOpen hne (heq.filter_mono (ae_mono (Measure.restrict_mono
      (M.cell i).cellOpen_subset_closedInterior le_rfl)))

/-- The subspace of Lᵖ represented by broken polynomials of degree at most `k`. -/
def brokenPolyLp (p : ℝ≥0∞) (k : ℕ) :
    Submodule ℝ (Lp ℝ p (volume.restrict (M.domainOpens : Set E))) :=
  (M.brokenPoly k).map (M.brokenPolyToLp p)

omit [NeZero d] in
theorem brokenPolyLp_def (k : ℕ) :
    M.brokenPolyLp p k = (M.brokenPoly k).map (M.brokenPolyToLp p) := (rfl)

instance (k : ℕ) : Module.Finite ℝ (M.brokenPolyLp p k) := by
  rw [brokenPolyLp_def]
  infer_instance

/-- Membership in the broken polynomial subspace can be checked cell by cell. -/
theorem mem_brokenPolyLp_iff {k : ℕ} {f : Lp ℝ p (volume.restrict (M.domainOpens : Set E))} :
    f ∈ M.brokenPolyLp p k ↔ ∀ i, ∃ q : P, q.totalDegree ≤ k ∧
      ⇑f =ᵐ[volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin d) q := by
  rw [brokenPolyLp_def, Submodule.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩ i
    exact ⟨q i, M.mem_brokenPoly.mp hq i, M.coeFn_brokenPolyToLp p q i⟩
  · intro h
    choose q hq heq using h
    refine ⟨q, M.mem_brokenPoly.mpr hq, Lp.ext (M.ae_restrict_domainOpens_iff.mpr fun i ↦ ?_)⟩
    exact (M.coeFn_brokenPolyToLp p q i).trans (heq i).symm

/-- Assembly reflects the degree bound. -/
@[simp] theorem brokenPolyToLp_mem_brokenPolyLp {k : ℕ} {q : Fin M.numCells → P} :
    M.brokenPolyToLp p q ∈ M.brokenPolyLp p k ↔ q ∈ M.brokenPoly k := by
  simp [brokenPolyLp_def, Submodule.mem_map, (M.brokenPolyToLp_injective p).eq_iff]

/-- Extract the degree-bounded polynomial on each cell linearly from a broken Lᵖ
function. Each polynomial agrees with the function almost everywhere on its cell. -/
theorem exists_cell_polynomial_map (p : ℝ≥0∞) (k : ℕ) :
    ∃ F : M.brokenPolyLp p k →ₗ[ℝ] (Fin M.numCells → polynomialsDegLE (Fin d) k),
      ∀ (w : M.brokenPolyLp p k) i,
        ⇑w.val =ᵐ[volume.restrict (M.cell i).closedInterior] (F w i).val := by
  let V := Submodule.pi univ fun _ : Fin M.numCells ↦ restrictTotalDegree (Fin d) ℝ k
  have hV : M.brokenPoly k = V := by
    ext q
    simp [V, Submodule.mem_pi, mem_restrictTotalDegree]
  rw [brokenPolyLp_def, hV]
  let e := Submodule.equivMapOfInjective (M.brokenPolyToLp p) (M.brokenPolyToLp_injective p) V
  let F := (e.symm.trans (Submodule.piEquiv _)).trans
    (LinearEquiv.piCongrRight fun _ ↦ restrictTotalDegreeEquivPolynomialsDegLE (Fin d) k)
  refine ⟨F.toLinearMap, fun w i ↦ ?_⟩
  simp only [F, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.piCongrRight_apply, coe_restrictTotalDegreeEquivPolynomialsDegLE]
  rw [Submodule.coe_piEquiv_apply _ (e.symm w) i,
    ← Submodule.map_equivMapOfInjective_symm_apply _ (M.brokenPolyToLp_injective p) _ w]
  exact M.coeFn_brokenPolyToLp p (e.symm w).val i

local notation "μ" => volume.restrict (M.domainOpens : Set E)

/-- The squared L² norm of a broken polynomial is the sum of its squared cell norms. -/
theorem norm_brokenPolyToLp_sq (q : Fin M.numCells → P) :
    ‖M.brokenPolyToLp 2 q‖ ^ 2 =
      ∑ i, ∫ x in (M.cell i).closedInterior, (polynomialEvalₗ (Fin d) (q i) x) ^ 2 := by
  have h := M.coeFn_brokenPolyToLp 2 q
  rw [← real_inner_self_eq_norm_sq, M.inner_eq_sum_setIntegral_mul h h]
  simp only [sq]

/-- The squared L² error of a broken polynomial is the sum of the squared cell errors. -/
theorem norm_sub_brokenPolyToLp_sq {g : E → ℝ} (hg : MemLp g 2 μ) (q : Fin M.numCells → P) :
    ‖hg.toLp g - M.brokenPolyToLp 2 q‖ ^ 2 =
      ∑ i, ∫ x in (M.cell i).closedInterior, (g x - polynomialEvalₗ (Fin d) (q i) x) ^ 2 := by
  have h (i : Fin M.numCells) :
      ⇑(hg.toLp g - M.brokenPolyToLp 2 q) =ᵐ[volume.restrict (M.cell i).closedInterior]
        g - polynomialEvalₗ (Fin d) (q i) := by
    have hsub := Lp.coeFn_sub (hg.toLp g) (M.brokenPolyToLp 2 q)
    filter_upwards [M.ae_restrict_domainOpens_iff.mp hsub i,
      M.ae_restrict_domainOpens_iff.mp hg.coeFn_toLp i,
      M.coeFn_brokenPolyToLp 2 q i] with x hx hy hz
    simp only [hx, Pi.sub_apply, hy, hz]
  rw [← real_inner_self_eq_norm_sq, M.inner_eq_sum_setIntegral_mul h h]
  simp only [Pi.sub_apply, sq]

/-- The broken L² projection is characterized by equality of all broken polynomial
moments. This form allows a direct comparison with the discrete conservation equation. -/
theorem starProjection_brokenPolyLp_eq_iff {k : ℕ} {g : E → ℝ} (hg : MemLp g 2 μ)
    {r : Fin M.numCells → P} (hr : r ∈ M.brokenPoly k) :
    (M.brokenPolyLp 2 k).starProjection (hg.toLp g) = M.brokenPolyToLp 2 r ↔
      ∀ q ∈ M.brokenPoly k,
        ∑ i, ∫ x in (M.cell i).closedInterior,
          polynomialEvalₗ (Fin d) (r i) x * polynomialEvalₗ (Fin d) (q i) x =
        ∑ i, ∫ x in (M.cell i).closedInterior, g x * polynomialEvalₗ (Fin d) (q i) x := by
  have h (q : Fin M.numCells → P) :
      ⟪hg.toLp g - M.brokenPolyToLp 2 r, M.brokenPolyToLp 2 q⟫ = 0 ↔
        ∑ i, ∫ x in (M.cell i).closedInterior,
          polynomialEvalₗ (Fin d) (r i) x * polynomialEvalₗ (Fin d) (q i) x =
        ∑ i, ∫ x in (M.cell i).closedInterior, g x * polynomialEvalₗ (Fin d) (q i) x := by
    rw [inner_sub_left, sub_eq_zero, eq_comm,
      M.inner_eq_sum_setIntegral_mul (M.coeFn_brokenPolyToLp 2 r) (M.coeFn_brokenPolyToLp 2 q),
      M.inner_eq_sum_setIntegral_mul (u := fun _ ↦ g)
        (M.ae_restrict_domainOpens_iff.mp hg.coeFn_toLp) (M.coeFn_brokenPolyToLp 2 q)]
  constructor
  · intro heq q hq
    apply (h q).mp
    rw [← heq]
    exact Submodule.starProjection_inner_eq_zero _ _ (M.brokenPolyToLp_mem_brokenPolyLp.mpr hq)
  · intro heq
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (M.brokenPolyToLp_mem_brokenPolyLp.mpr hr)
    intro w hw
    rw [brokenPolyLp_def, Submodule.mem_map] at hw
    obtain ⟨q, hq, rfl⟩ := hw
    exact (h q).mpr (heq q hq)

/-- The broken L² projection reproduces any load represented cellwise by polynomials
of degree at most `k`, with equality as formal polynomials. -/
theorem eq_of_starProjection_brokenPolyLp_eq_of_ae_eq {k : ℕ} {g : E → ℝ} (hg : MemLp g 2 μ)
    {r q : Fin M.numCells → P}
    (hr : (M.brokenPolyLp 2 k).starProjection (hg.toLp g) = M.brokenPolyToLp 2 r)
    (hq : q ∈ M.brokenPoly k)
    (he : ∀ i, g =ᵐ[volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin d) (q i)) :
    r = q := by
  have heq : hg.toLp g = M.brokenPolyToLp 2 q := by
    refine Lp.ext (hg.coeFn_toLp.trans (M.ae_restrict_domainOpens_iff.mpr fun i ↦ ?_))
    exact (he i).trans (M.coeFn_brokenPolyToLp 2 q i).symm
  apply M.brokenPolyToLp_injective 2
  rw [← hr, heq]
  exact Submodule.starProjection_eq_self_iff.mpr (M.brokenPolyToLp_mem_brokenPolyLp.mpr hq)

/-- The broken L² projection minimizes the sum of squared cell errors. -/
theorem sum_setIntegral_sub_sq_le_of_starProjection_brokenPolyLp_eq {k : ℕ} {g : E → ℝ}
    (hg : MemLp g 2 μ) {r q : Fin M.numCells → P}
    (hr : (M.brokenPolyLp 2 k).starProjection (hg.toLp g) = M.brokenPolyToLp 2 r)
    (hq : q ∈ M.brokenPoly k) :
    ∑ i, ∫ x in (M.cell i).closedInterior, (g x - polynomialEvalₗ (Fin d) (r i) x) ^ 2 ≤
      ∑ i, ∫ x in (M.cell i).closedInterior, (g x - polynomialEvalₗ (Fin d) (q i) x) ^ 2 := by
  rw [← M.norm_sub_brokenPolyToLp_sq hg r, ← M.norm_sub_brokenPolyToLp_sq hg q, ← hr]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← dist_eq_norm, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
  exact Metric.infDist_le_dist_of_mem (M.brokenPolyToLp_mem_brokenPolyLp.mpr hq)

/-- The broken L² projection is contractive on each individual cell. This allows
weights that vary from cell to cell, such as the inverse cell diameter. -/
theorem lpNorm_starProjection_brokenPolyLp_le (k : ℕ) (w : Lp ℝ 2 μ) (i : Fin M.numCells) :
    lpNorm ((M.brokenPolyLp 2 k).starProjection w) 2 (volume.restrict (M.cell i).closedInterior) ≤
      lpNorm w 2 (volume.restrict (M.cell i).closedInterior) := by
  let v := (M.brokenPolyLp 2 k).starProjection w
  have hv : v ∈ M.brokenPolyLp 2 k := Submodule.starProjection_apply_mem _ _
  rw [brokenPolyLp_def, Submodule.mem_map] at hv
  obtain ⟨r, hr, hr'⟩ := hv
  have heq := M.coeFn_brokenPolyToLp 2 r i
  rw [hr'] at heq
  -- Test orthogonality with the polynomial on this cell and zero elsewhere.
  have hm := (M.starProjection_brokenPolyLp_eq_iff (Lp.memLp w) hr).mp
    (by rw [Lp.toLp_coeFn]; exact hr'.symm)
  have hi := (M.sum_setIntegral_mul_brokenPoly_eq_iff
    (u := fun j ↦ polynomialEvalₗ (Fin d) (r j)) (v := fun _ ↦ ⇑w)).mp hm i (r i)
      (M.mem_brokenPoly.mp hr i)
  have hle := (Measure.restrict_mono_set volume (M.closedInterior_subset_domain i)).trans_eq
    M.restrict_domainOpens.symm
  have hw := (Lp.memLp w).mono_measure hle
  have hv' := (Lp.memLp v).mono_measure hle
  have hinner : ⟪hw.toLp w, hv'.toLp v⟫ = ⟪hv'.toLp v, hv'.toLp v⟫ := by
    have hq := hv'.coeFn_toLp.trans heq
    rw [L2.inner_eq_integral_mul hq, L2.inner_eq_integral_mul hq]
    exact (integral_congr_ae (hw.coeFn_toLp.mul .rfl)).trans
      (hi.symm.trans (integral_congr_ae (hq.symm.mul .rfl)))
  have h : 1 * ‖hv'.toLp v‖ ≤ ‖hw.toLp w‖ := by
    apply mul_norm_le_norm_of_mul_norm_sq_le_re_inner (𝕜 := ℝ)
    rw [one_mul, RCLike.re_to_real, hinner, real_inner_self_eq_norm_sq]
  simpa only [one_mul, Lp.norm_toLp, toReal_eLpNorm] using h

/-- **The broken L² projection as a family of polynomials.** For every square integrable `g` there
is a broken polynomial of degree at most `k` with the same moments of degree at most `k` as `g` on
every cell. Its L² norm on every cell is at most that of `g`. -/
theorem exists_mem_brokenPoly_moments_eq (k : ℕ) (g : Lp ℝ 2 μ) :
    ∃ p ∈ M.brokenPoly k,
      (∀ i (r : P), r.totalDegree ≤ k →
        ∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin d) (p i) x *
            polynomialEvalₗ (Fin d) r x =
          ∫ x in (M.cell i).closedInterior, g x * polynomialEvalₗ (Fin d) r x) ∧
      ∀ i, ∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin d) (p i) x ^ 2 ≤
        ∫ x in (M.cell i).closedInterior, g x ^ 2 := by
  let v := (M.brokenPolyLp 2 k).starProjection g
  have hv : v ∈ M.brokenPolyLp 2 k := Submodule.starProjection_apply_mem _ _
  rw [brokenPolyLp_def, Submodule.mem_map] at hv
  obtain ⟨p, hp, hp'⟩ := hv
  have hm := (M.sum_setIntegral_mul_brokenPoly_eq_iff
    (u := fun j ↦ polynomialEvalₗ (Fin d) (p j)) (v := fun _ ↦ ⇑g)).mp
      ((M.starProjection_brokenPolyLp_eq_iff (Lp.memLp g) hp).mp
        (by rw [Lp.toLp_coeFn]; exact hp'.symm))
  refine ⟨p, hp, hm, fun i ↦ ?_⟩
  have hpi : ⇑v =ᵐ[volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin d) (p i) :=
    hp' ▸ M.coeFn_brokenPolyToLp 2 p i
  have h := pow_le_pow_left₀ lpNorm_nonneg (M.lpNorm_starProjection_brokenPolyLp_le k g i) 2
  have hle := M.restrict_closedInterior_le i
  rw [← toReal_eLpNorm, ← toReal_eLpNorm,
    ← integral_norm_sq_eq_toReal_eLpNorm_sq ((Lp.aestronglyMeasurable g).mono_measure hle),
    ← integral_norm_sq_eq_toReal_eLpNorm_sq ((Lp.aestronglyMeasurable v).mono_measure hle)] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact (integral_congr_ae (hpi.symm.pow_const 2)).trans_le h

end TauCeti.SimplicialMesh
