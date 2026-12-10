/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Boundary
public import TauCeti.Geometry.Convex.PolyhedralCochain.Pairing.Basic
import TauCeti.LinearAlgebra.Alternating.EdgeFrame
import TauCeti.Analysis.Convex.Exposed

/-!
# Signed intersection indices at a boundary facet

If an affine test simplex meets one facet of a polyhedral cell and leaves the cell through
one parameter face, the two signed intersection indices agree. The sign follows from the
outward contraction of the facet orientation and the omitted vertex's barycentric coordinate.

Adapted from `Mei/Geometry/Convex/PolyhedralCochain/Stokes/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright: Mei contributors.
-/

public section

open Set Module

namespace TauCeti.OrientedCell

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {k : ℕ}

private theorem evalSign_boundaryFacet_eq (σ : OrientedCell h k) {F : Set V}
    (hF : IsExposed ℝ σ.carrier F) (hne : F.Nonempty)
    (hd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier))
    {v : Fin (k + 2) → V} {b : Fin (k + 2) → ℝ} (hb : ∑ j, b j = 1)
    (hp : ∑ j, b j • v j ∈ F) {l : Fin (k + 2)} (hbl : 0 < b l) {q : V}
    (hq : q ∈ affineSpan ℝ (range (v ∘ l.succAbove))) (hqσ : q ∈ σ.carrier) (hqF : q ∉ F) :
    ((σ.boundaryFacet hF hne hd).orientation.evalSign (fun j => v j.succ - v 0) : ℤ) =
      (-1) ^ (l : ℕ) *
        (σ.orientation.evalSign (fun j => v (l.succAbove j.succ) - v (l.succAbove 0)) : ℤ) := by
  let p := ∑ j, b j • v j
  let τ := σ.boundaryFacet hF hne hd
  let e : Fin k → V := fun j => v (l.succAbove j.succ) - v (l.succAbove 0)
  obtain ⟨m, hm₀⟩ := hF hne
  have hm : F = m.toExposed σ.carrier := hm₀
  have hmpos : 0 < m (p - q) := m.apply_sub_pos_of_notMem_toExposed hqσ (hm ▸ hqF) (hm ▸ hp)
  have hv : p - q ∈ (affineSpan ℝ σ.carrier).direction :=
    (affineSpan ℝ σ.carrier).vsub_mem_direction (subset_affineSpan ℝ _ (hF.subset hp))
      (subset_affineSpan ℝ _ hqσ)
  have hcontract := σ.contract_boundaryFacet hF hne hd hm hv hmpos
  have hs := congrArg (fun o => o.evalSign e) hcontract
  rw [Module.Ray.evalSign_contract, Module.Ray.evalSign_neg] at hs
  have he := τ.orientation.someVector.map_vecCons_sub_faceEdgeFrame v l hb hq
  have he' : τ.orientation.someVector (Matrix.vecCons (p - q) e) =
      -(((-1) ^ (l : ℕ) * b l) • τ.orientation.someVector (fun j => v j.succ - v 0)) := by
    rw [← neg_sub q p, ← neg_one_smul ℝ (q - p), AlternatingMap.map_vecCons_smul, neg_one_smul]
    exact congrArg Neg.neg he
  have hsign (w : Fin (k + 1) → V) :
      SignType.sign (τ.orientation.someVector w) = τ.orientation.evalSign w := by
    simpa only [Module.Ray.someVector_ray] using
      (Module.Ray.evalSign_rayOfNeZero τ.orientation.someVector_ne_zero w).symm
  have hz := congrArg SignType.sign he'
  simp only [Left.sign_neg, smul_eq_mul, sign_mul, sign_pow, sign_one, sign_pos hbl, mul_one,
    hsign] at hz
  have hz' := congrArg (fun s : SignType => (s : ℤ)) (hs.symm.trans hz)
  simp only [SignType.coe_neg, neg_inj, SignType.coe_mul, SignType.coe_pow,
    SignType.coe_one] at hz'
  have hpow : ((-1 : ℤ) ^ (l : ℕ)) * (-1) ^ (l : ℕ) = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  have h := congrArg (fun z : ℤ => (-1) ^ (l : ℕ) * z) hz'
  simpa only [← mul_assoc, hpow, one_mul] using h.symm

/-- If the test meets the facet at an affine combination with positive weight at vertex
`l` and face `l` meets the cell away from the facet, their signed intersection indices agree. -/
theorem intersectionIndex_boundaryFacet_eq_signed_intersectionIndex (σ : OrientedCell h k)
    {F : Set V} (hF : IsExposed ℝ σ.carrier F) (hne : F.Nonempty)
    (hd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier))
    {v : Fin (k + 2) → V} {b : Fin (k + 2) → ℝ} (hb₀ : ∀ j, 0 ≤ b j) (hb₁ : ∑ j, b j = 1)
    (hp : ∑ j, b j • v j ∈ F) {l : Fin (k + 2)} (hbl : 0 < b l) {q : V}
    (hql : q ∈ convexHull ℝ (range (v ∘ l.succAbove))) (hqσ : q ∈ σ.carrier) (hqF : q ∉ F) :
    (σ.boundaryFacet hF hne hd).intersectionIndex v =
      (-1) ^ (l : ℕ) * σ.intersectionIndex (v ∘ l.succAbove) := by
  have hpv : ∑ j, b j • v j ∈ convexHull ℝ (range v) :=
    (convex_convexHull ℝ _).sum_mem (fun j _ => hb₀ j) hb₁
      fun j _ => subset_convexHull ℝ _ (mem_range_self j)
  rw [intersectionIndex_of_nonempty ⟨_, hpv, by simpa only [boundaryFacet_carrier] using hp⟩,
    intersectionIndex_of_nonempty ⟨q, hql, hqσ⟩]
  exact σ.evalSign_boundaryFacet_eq hF hne hd hb₁ hp hbl
    (convexHull_subset_affineSpan _ hql) hqσ hqF

/-- A missing test has zero signed boundary intersection and zero intersections with all
parameter faces. -/
theorem sum_intersectionIndex_boundaryFacets_eq_sum_succAbove_of_disjoint
    (σ : OrientedCell h k) {v : Fin (k + 2) → V}
    (hdisj : Disjoint (convexHull ℝ (range v)) σ.carrier) :
    ∑ τ ∈ σ.boundaryFacets, τ.intersectionIndex v =
      ∑ m : Fin (k + 2), (-1) ^ (m : ℕ) * σ.intersectionIndex (v ∘ m.succAbove) := by
  have hfacet (τ : OrientedCell h (k + 1)) (hτ : τ ∈ σ.boundaryFacets) :
      τ.intersectionIndex v = 0 := by
    obtain ⟨F, hF, -, -, rfl⟩ := (σ.mem_boundaryFacets τ).mp hτ
    exact intersectionIndex_of_disjoint (by
      simpa only [boundaryFacet_carrier] using hdisj.mono_right hF.subset)
  rw [Finset.sum_eq_zero hfacet, Finset.sum_eq_zero]
  intro m _
  rw [intersectionIndex_of_disjoint
    (hdisj.mono_left (convexHull_mono (range_comp_subset_range _ _))), mul_zero]

end TauCeti.OrientedCell
