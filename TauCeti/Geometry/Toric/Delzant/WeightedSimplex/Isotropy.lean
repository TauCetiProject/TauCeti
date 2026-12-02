/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.Isotropy
public import TauCeti.Geometry.Toric.Delzant.WeightedSimplex.Basic

/-!
# The weighted projective space `ℙ(1, w₁, …, wₙ)` from the weighted simplex

Delzant's construction (`TauCeti.Toric.delzantLevel`, `TauCeti.Toric.facetTorusHom`), applied to
the weighted simplex `{y | 0 ≤ y (e k), ∑ k, w k y (e k) ≤ a}` of
`TauCeti.Geometry.Toric.Delzant.WeightedSimplex.Basic`, presented by the normals `e k` and `-w`
of `ℤ^κ` with support constants `0` and `-a`, takes place in `ℂ^(Option κ)` with real coordinates
`z_o = q_o + i p_o`. This file identifies its ingredients with those of the weighted projective
space `ℙ(1, w₁, …, wₙ)`, the quotient of a weighted sphere by a weighted circle.

* **The level is a weighted sphere.** The zero level of the moment map of the kernel torus is
  `|z_none|² + ∑ k, w k |z_k|² = 2a` (`TauCeti.Toric.mem_delzantLevel_weightedSimplex_iff`).
  Indeed the real normals satisfy the single relation `-w + ∑ k, w k e k = 0`, so the moment map
  component along the relation `(1, w)` is `|z_none|² / 2 + ∑ k, w k |z_k|² / 2 - a`.
* **The kernel torus is the weighted circle.** An angle `θ ∈ (ℝ / 2πℤ)^(Option κ)` lies in the
  kernel of `facetTorusHom` exactly when `θ_(some k) = w k • θ_none` for every `k`
  (`TauCeti.Toric.mem_ker_facetTorusHom_weightedSimplex_iff`): the kernel torus is the circle
  acting on `ℂ^(Option κ)` with the weights `(1, w)`, by `z_none ↦ e^(-iφ) z_none` and
  `z_k ↦ e^(-i w k φ) z_k`.
* **Isotropy.** With positive labels `m` on the facets, a point of the level of the labeled
  normals over the vertex `(a / w p) e p*` of the weighted simplex has an isotropy group in the
  labeled kernel torus with `(∏ m) · w p` elements, the product over the labels of all facets but
  `some p`
  (`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_weightedSimplex_smul_proj`),
  and a point over the vertex `0` one with `∏ k, m (some k)` elements
  (`TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_weightedSimplex_zero`). With unit
  labels these are the orders `w p` of the orbifold points of `ℙ(1, w₁, …, wₙ)` and the smooth
  point over `0`: the isotropy groups are the structure groups that Lerman–Tolman attach to the
  vertices of a labeled polytope.

The convention is the one of `TauCeti.Toric.DelzantQuotient`: the torus acts by
`z_o ↦ e^(-iθ_o) z_o` and the moment map is `⟨μ(z), t⟩ = ∑ o, t_o (|z_o|² / 2 + c_o)`.

## Main results

* `TauCeti.Toric.mem_delzantLevel_weightedSimplex_iff`: the level is a weighted sphere.
* `TauCeti.Toric.mem_ker_facetTorusHom_weightedSimplex_iff`: the kernel torus is the circle with
  weights `(1, w)`.
* `TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_weightedSimplex_zero`,
  `TauCeti.Toric.natCard_ker_facetTorusHom_nsmul_inf_stabilizer_weightedSimplex_smul_proj`: the
  orders of the isotropy groups over the vertices.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Sections 1
  and 9 (weighted projective spaces as toric orbifolds).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 29 (Delzant's construction).
-/

public section

noncomputable section

open Real Set

namespace TauCeti.Toric

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {w : κ → ℕ} {a : ℝ}

/-! ### The real normals -/

/-- The combination `∑ o, t_o u_o` of the real normals of the weighted simplex is the vector
`(t_(some k) - w k t_none)_k`. -/
theorem linearCombination_weightedSimplexNormal (t : Option κ → ℝ) :
    Fintype.linearCombination ℝ
        (fun o ↦ (Int.castAddHom ℝ).compLeft κ (weightedSimplexNormal w o)) t =
      fun k ↦ t (some k) - w k * t none := by
  ext k
  simp [Fintype.linearCombination_apply, Fintype.sum_option, Pi.single_apply]
  ring

/-! ### The level and the kernel torus -/

/-- **The level of the weighted simplex is a weighted sphere.** A point `z = q + i p` of
`ℂ^(Option κ)` lies on the zero level of the moment map of the kernel torus of the weighted
simplex of size `a` exactly when `|z_none|² + ∑ k, w k |z_k|² = 2a`. -/
theorem mem_delzantLevel_weightedSimplex_iff
    {x : EuclideanSpace ℝ (Option κ) × EuclideanSpace ℝ (Option κ)} :
    x ∈ delzantLevel ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w)
        (simplexSupport a) ↔
      x.1 none ^ 2 + x.2 none ^ 2 + ∑ k, (w k : ℝ) * (x.1 (some k) ^ 2 + x.2 (some k) ^ 2) =
        2 * a := by
  constructor
  · -- The vector `(1, w)` spans the relation `-w + ∑ k, w k e k = 0` between the real normals.
    intro h
    have hrel : (fun o ↦ o.elim 1 fun k ↦ (w k : ℝ)) ∈
        LinearMap.ker (Fintype.linearCombination ℝ
          fun o ↦ (Int.castAddHom ℝ).compLeft κ (weightedSimplexNormal w o)) := by
      rw [LinearMap.mem_ker, linearCombination_weightedSimplexNormal]
      ext k
      simp
    have := mem_delzantLevel.1 h _ hrel
    simp only [delzantMomentMap_apply, Fintype.sum_option, Option.elim_none, Option.elim_some,
      simplexSupport_none, simplexSupport_some, one_mul, add_zero] at this
    have hsum : ∑ k, (w k : ℝ) * ((x.1 (some k) ^ 2 + x.2 (some k) ^ 2) / 2) =
        (∑ k, (w k : ℝ) * (x.1 (some k) ^ 2 + x.2 (some k) ^ 2)) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  · -- The moment value is `y = ∑ k, (|z_k|² / 2) e k*`.
    intro h
    refine mem_delzantLevel_of_forall_eq (y := ∑ k, ((x.1 (some k) ^ 2 + x.2 (some k) ^ 2) / 2) •
      ContinuousLinearMap.proj k) fun o ↦ ?_
    cases o with
    | none =>
      have hw : (Int.castAddHom ℝ).compLeft κ (fun k ↦ (w k : ℤ)) = fun k ↦ (w k : ℝ) := by
        ext
        simp
      simp only [simplexSupport_none, weightedSimplexNormal_none, map_neg, hw]
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      have hsum : ∑ k, (x.1 (some k) ^ 2 + x.2 (some k) ^ 2) / 2 * (w k : ℝ) =
          (∑ k, (w k : ℝ) * (x.1 (some k) ^ 2 + x.2 (some k) ^ 2)) / 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum]
      linarith
    | some k =>
      simp [Pi.single_apply]

/-- **The kernel torus of the weighted simplex is the weighted circle.** An angle
`θ ∈ (ℝ / 2πℤ)^(Option κ)` lies in the kernel of `facetTorusHom` for the weighted simplex exactly
when `θ_(some k) = w k • θ_none` for every `k`: it acts on `ℂ^(Option κ)` by the circle with
weights `(1, w)`. -/
theorem mem_ker_facetTorusHom_weightedSimplex_iff {θ : Option κ → AddCircle (2 * π)} :
    θ ∈ (facetTorusHom ((Int.castAddHom ℝ).compLeft κ) (weightedSimplexNormal w) (2 * π)).ker ↔
      ∀ k, θ (some k) = w k • θ none := by
  choose t ht using fun o ↦ QuotientAddGroup.mk_surjective (θ o)
  obtain rfl : (fun o ↦ (t o : AddCircle (2 * π))) = θ := funext ht
  rw [AddMonoidHom.mem_ker, facetTorusHom_coe, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range,
    linearCombination_weightedSimplexNormal]
  -- The class of `t` is in the kernel when `t_(some k) - w k t_none ∈ 2πℤ` for every `k`.
  have hcoe (k : κ) : ((t (some k) : AddCircle (2 * π)) = w k • (t none : AddCircle (2 * π))) ↔
      ∃ n : ℤ, (2 * π) * n = t (some k) - w k * t none := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
      AddCircle.coe_eq_zero_iff]
    exact exists_congr fun n ↦ by rw [zsmul_eq_mul, mul_comm]
  constructor
  · rintro ⟨n, hn⟩ k
    refine (hcoe k).2 ⟨n k, ?_⟩
    simpa using congrFun hn k
  · intro h
    choose n hn using fun k ↦ (hcoe k).1 (h k)
    exact ⟨n, funext fun k ↦ by simpa using hn k⟩

/-! ### Isotropy over the vertices -/

variable [Nonempty κ] (hi : IsIntegralLattice ((Int.castAddHom ℝ).compLeft κ)) (ha : 0 < a)
  (hw : ∀ k, w k ≠ 0) (hprim : IsPrimitive fun k ↦ (w k : ℤ)) {m : Option κ → ℕ}
  (hm : ∀ o, m o ≠ 0)
include hi ha hw hprim hm

/-- **Isotropy over the vertex `0`.** With positive labels `m` on the facets of the weighted
simplex, a point `x` of the level of the labeled normals lying over the vertex `0`, that is with
`|z_o|² / 2 + m o c o = 0` for every facet `o`, has an isotropy group in the labeled kernel torus
with `∏ k, m (some k)` elements; with unit labels its isotropy is trivial. -/
theorem natCard_ker_facetTorusHom_nsmul_inf_stabilizer_weightedSimplex_zero
    {x : delzantLevel ((Int.castAddHom ℝ).compLeft κ) (fun o ↦ m o • weightedSimplexNormal w o)
      (fun o ↦ m o * simplexSupport a o)}
    (hx : ∀ o, ((x : EuclideanSpace ℝ (Option κ) × EuclideanSpace ℝ (Option κ)).1 o ^ 2 +
      (x : EuclideanSpace ℝ (Option κ) × EuclideanSpace ℝ (Option κ)).2 o ^ 2) / 2 +
        m o * simplexSupport a o = 0) :
    Nat.card ((facetTorusHom ((Int.castAddHom ℝ).compLeft κ)
        (fun o ↦ m o • weightedSimplexNormal w o) (2 * π)).ker ⊓
          AddAction.stabilizer (Option κ → AddCircle (2 * π)) x :
        AddSubgroup (Option κ → AddCircle (2 * π))) = ∏ k, m (some k) := by
  rw [(isRationalSimple_weightedSimplex ha hw hprim).natCard_ker_facetTorusHom_nsmul_inf_stabilizer
      (y := 0) hi hm (fun o ↦ (hx o).trans (by simp))
      ((mem_extremePoints_facetPolyhedron_weightedSimplex_iff hw ha).2 (Or.inl rfl)),
    card_quotient_labeledActiveLattice_weightedSimplex_zero ha.ne']

/-- **Isotropy over the vertex `(a / w p) e p*`.** With positive labels `m` on the facets of the
weighted simplex, a point `x` of the level of the labeled normals lying over the vertex
`y = (a / w p) e p*`, that is with `|z_o|² / 2 + m o c o = y (m o u o)` for every facet `o`, has
an isotropy group in the labeled kernel torus with `(∏ m) · w p` elements,
the product over the labels of all facets but `some p`. With unit labels it has `w p` elements:
the orbifold points of `ℙ(1, w₁, …, wₙ)` over this vertex have isotropy of order `w p`. -/
theorem natCard_ker_facetTorusHom_nsmul_inf_stabilizer_weightedSimplex_smul_proj (p : κ)
    {x : delzantLevel ((Int.castAddHom ℝ).compLeft κ) (fun o ↦ m o • weightedSimplexNormal w o)
      (fun o ↦ m o * simplexSupport a o)}
    (hx : ∀ o, ((x : EuclideanSpace ℝ (Option κ) × EuclideanSpace ℝ (Option κ)).1 o ^ 2 +
      (x : EuclideanSpace ℝ (Option κ) × EuclideanSpace ℝ (Option κ)).2 o ^ 2) / 2 +
        m o * simplexSupport a o = ((a / w p) • ContinuousLinearMap.proj p : StrongDual ℝ (κ → ℝ))
          ((Int.castAddHom ℝ).compLeft κ (m o • weightedSimplexNormal w o))) :
    Nat.card ((facetTorusHom ((Int.castAddHom ℝ).compLeft κ)
        (fun o ↦ m o • weightedSimplexNormal w o) (2 * π)).ker ⊓
          AddAction.stabilizer (Option κ → AddCircle (2 * π)) x :
        AddSubgroup (Option κ → AddCircle (2 * π))) =
      (∏ o ∈ Finset.univ.erase (some p), m o) * w p := by
  rw [(isRationalSimple_weightedSimplex ha hw hprim).natCard_ker_facetTorusHom_nsmul_inf_stabilizer
      hi hm hx ((mem_extremePoints_facetPolyhedron_weightedSimplex_iff hw ha).2 (Or.inr ⟨p, rfl⟩)),
    card_quotient_labeledActiveLattice_weightedSimplex_smul_proj hi hw ha]

end TauCeti.Toric
