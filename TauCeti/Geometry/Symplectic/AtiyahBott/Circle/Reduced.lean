/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Symplectic.AtiyahBott.Circle.Basic
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Duality

/-!
# The reduced Atiyah–Bott form on the flat circle connections

Let `M` be a closed oriented surface and consider the connections `d + i a` on the trivial circle
bundle over `M`, with the Atiyah–Bott form `Ω(a, b) = ∫_M a ∧ b` (`TauCeti.atiyahBottForm`) and
the curvature moment map of the gauge action (`TauCeti.atiyahBottMoment`). The zero level of the
moment map is the space of flat connections, the closed `1`-forms, and its quotient by the gauge
group is the moduli space `H¹_dR(M) / 2π H¹(M; ℤ)` of flat `U(1)`-connections
(`TauCeti.flatCircleModuliEquiv`). Its tangent space at every point is `H¹_dR(M)`, and this file
constructs the alternating bilinear form that Ω induces on it, as symplectic reduction prescribes.

* **The gauge directions are Ω-orthogonal to the flat level.** The infinitesimal gauge
  transformations `ξ_a = -dξ` satisfy `Ω(ξ_a, b) = 0` for every flat direction `b`
  (`TauCeti.atiyahBottForm_circleGaugeGenerator_eq_zero`): by the moment map equation
  `Ω(ξ_a, b) = ∫_M ξ db`, which vanishes when `db = 0`. Among the flat directions they are
  exactly the exact forms (`TauCeti.exists_circleGaugeGenerator_eq_iff`).
* **The reduced form.** Ω restricted to the closed forms descends to the bilinear form

  `Ω_red([a], [b]) = ∫_M a ∧ b`

  on `H¹_dR(M)` (`TauCeti.deRhamCohomology.atiyahBottForm`), the cup product
  `H¹ × H¹ → H²` followed by integration. It is the unique bilinear form on `H¹_dR(M)` pulling
  back to Ω along the quotient map of the flat level
  (`TauCeti.deRhamCohomology.eq_atiyahBottForm_iff`), and it is alternating. In particular
  `Ω(a, b) = 0` whenever `a` is exact and `b` closed. Since Ω does not depend on the base
  connection, this one bilinear form is the reduced form at every point of the moduli space.
  Through the comparison map `H¹_c(M) → H¹_dR(M)` it is the Poincaré pairing
  (`TauCeti.deRhamCohomology.atiyahBottForm_toDeRhamCohomology`).
* **Nondegeneracy.** By Poincaré duality in degree one (`TauCeti.bijective_poincarePairing`), the
  reduced form is nondegenerate (`TauCeti.deRhamCohomology.atiyahBottForm_nondegenerate`), so it
  is a symplectic form on `H¹_dR(M)`.
* **The null directions.** Whenever the reduced form is nondegenerate, as it is on every closed
  oriented surface, the null directions of Ω on the flat level are exactly the gauge directions
  (`TauCeti.forall_atiyahBottForm_eq_zero_iff`), as in regular symplectic reduction.

For the torus the reduced form is computed explicitly in holonomy coordinates in
`TauCeti.Geometry.Symplectic.AtiyahBott.Circle.Torus`.

## Main definitions

* `TauCeti.deRhamCohomology.atiyahBottForm o`: the reduced Atiyah–Bott form on `H¹_dR(M)`.

## Main results

* `TauCeti.atiyahBottForm_circleGaugeGenerator_eq_zero`: gauge directions are Ω-orthogonal to the
  flat connections.
* `TauCeti.exists_circleGaugeGenerator_eq_iff`: a flat direction is a gauge direction exactly
  when its de Rham class vanishes.
* `TauCeti.deRhamCohomology.atiyahBottForm_mk`: `Ω_red([a], [b]) = Ω(a, b)` for flat `a`, `b`.
* `TauCeti.deRhamCohomology.eq_atiyahBottForm_iff`: the reduced form is the only bilinear form on
  `H¹_dR(M)` with this property.
* `TauCeti.deRhamCohomology.atiyahBottForm_isAlt`: the reduced form is alternating.
* `TauCeti.deRhamCohomology.atiyahBottForm_toDeRhamCohomology`: the reduced form is the Poincaré
  pairing.
* `TauCeti.deRhamCohomology.atiyahBottForm_nondegenerate`: the reduced form is nondegenerate.
* `TauCeti.forall_atiyahBottForm_eq_zero_iff`: if the reduced form is nondegenerate, the kernel of
  Ω on the flat level is the gauge directions.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the symplectic structure of the moduli space of
  flat connections, which for `U(1)` is a torus with the cup product form).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
  (o : Manifold.Orientation I M (Fin 2))

/-- **Gauge directions are Ω-orthogonal to the flat level.** For every function `ξ` in the Lie
algebra of the gauge group and every closed `1`-form `b`, a tangent vector of the flat level,
`Ω(ξ_a, b) = ∫_M ξ db = 0` for the infinitesimal generator `ξ_a = -dξ`. -/
theorem atiyahBottForm_circleGaugeGenerator_eq_zero (ξ : C^∞⟮I, M; ℝ⟯) {b : SmoothForm I M ℝ 1}
    (hb : b ∈ closedForms I M 1) :
    atiyahBottForm o ξ.circleGaugeGenerator b = 0 := by
  rw [atiyahBottForm_circleGaugeGenerator,
    (atiyahBottMoment_eq_zero_iff o).2 ((mem_closedForms_iff_mextDerivₗ_eq_zero I b).1 hb),
    LinearMap.zero_apply]

omit [FiniteDimensional ℝ E] [CompactSpace M] [BoundarylessManifold I M] [T2Space M] in
/-- **The gauge directions among the flat directions are the exact forms.** A closed `1`-form `a`
is an infinitesimal gauge transformation `ξ_a = -dξ` exactly when its de Rham class vanishes. -/
theorem exists_circleGaugeGenerator_eq_iff (a : closedForms I M 1) :
    (∃ ξ : C^∞⟮I, M; ℝ⟯, ξ.circleGaugeGenerator = a.val) ↔ deRhamCohomology.mk I 1 a = 0 := by
  rw [deRhamCohomology.mk_eq_zero_iff, exactForms_succ, LinearMap.mem_range]
  refine ⟨fun ⟨ξ, hξ⟩ ↦ ⟨-SmoothForm.ofFunction ξ, by
    rw [map_neg, ← hξ, ContMDiffMap.circleGaugeGenerator_def]⟩, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  -- `a = dψ` for a smooth function `ψ`, so `a = ξ_a` for `ξ = -ψ`.
  refine ⟨show C^∞⟮I, M; ℝ⟯ from ⟨_, (-ψ).contMDiff_apply_zero⟩, ?_⟩
  rw [ContMDiffMap.circleGaugeGenerator_def, ← SmoothForm.eq_ofFunction, map_neg, neg_neg, hψ]

namespace deRhamCohomology

/-- The **reduced Atiyah–Bott form** `Ω_red([a], [b]) = ∫_M a ∧ b` on the first de Rham
cohomology of a closed oriented surface: the cup product `H¹ × H¹ → H²` followed by
integration. It is the form that the Atiyah–Bott form induces on the tangent spaces `H¹_dR(M)` of
the moduli space of flat connections on the trivial circle bundle. -/
def atiyahBottForm : LinearMap.BilinForm ℝ (deRhamCohomology I M 1) :=
  (wedge I M 1 1).compr₂ (integral o)

theorem atiyahBottForm_apply (x y : deRhamCohomology I M 1) :
    atiyahBottForm o x y = integral o (wedge I M 1 1 x y) :=
  (rfl)

/-- **The reduced form pulls back to the Atiyah–Bott form along the flat level.** On the classes of
two flat connections, the reduced form is the Atiyah–Bott form `Ω(a, b) = ∫_M a ∧ b`. -/
@[simp]
theorem atiyahBottForm_mk (a b : closedForms I M 1) :
    atiyahBottForm o (mk I 1 a) (mk I 1 b) = TauCeti.atiyahBottForm o a.val b.val := by
  rw [atiyahBottForm_apply, wedge_mk, integral_mk, TauCeti.atiyahBottForm_apply,
    SmoothForm.coe_wedge]

/-- **Uniqueness of the reduced form.** A bilinear form on `H¹_dR(M)` is the reduced
Atiyah–Bott form exactly when it pulls back to the Atiyah–Bott form along the quotient map of the
flat level. -/
theorem eq_atiyahBottForm_iff {B : LinearMap.BilinForm ℝ (deRhamCohomology I M 1)} :
    B = atiyahBottForm o ↔
      ∀ a b : closedForms I M 1,
        B (mk I 1 a) (mk I 1 b) = TauCeti.atiyahBottForm o a.val b.val := by
  refine ⟨fun h a b ↦ by rw [h, atiyahBottForm_mk], fun h ↦ LinearMap.ext fun x ↦
    LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mk_surjective I 1 x
  obtain ⟨b, rfl⟩ := mk_surjective I 1 y
  rw [h, atiyahBottForm_mk]

/-- The reduced Atiyah–Bott form is alternating. -/
theorem atiyahBottForm_isAlt : (atiyahBottForm o).IsAlt := fun x ↦ by
  obtain ⟨a, rfl⟩ := mk_surjective I 1 x
  rw [atiyahBottForm_mk]
  exact TauCeti.atiyahBottForm_isAlt o a.val

/-- **The reduced form is the Poincaré pairing.** On a closed surface every closed form is
compactly supported, and the reduced Atiyah–Bott form of a class `x` and the image of a compactly
supported class `y` under the comparison map `H¹_c(M) → H¹_dR(M)`, which is bijective here
(`TauCeti.compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective`), is the Poincaré
pairing `TauCeti.poincarePairing` of `x` and `y`. -/
theorem atiyahBottForm_toDeRhamCohomology (x : deRhamCohomology I M 1)
    (y : compactlySupportedDeRhamCohomology I M 1) :
    atiyahBottForm o x (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M 1 y) =
      poincarePairing I M o x y := by
  obtain ⟨a, rfl⟩ := mk_surjective I 1 x
  obtain ⟨b, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I 1 y
  rw [compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk, atiyahBottForm_mk,
    poincarePairing_mk, TauCeti.atiyahBottForm_apply]

/-- **The reduced Atiyah–Bott form is nondegenerate**, so it is a symplectic form on `H¹_dR(M)`.
It is the Poincaré pairing in degree one (`atiyahBottForm_toDeRhamCohomology`), which is a
perfect pairing (`TauCeti.bijective_poincarePairing`), and it is alternating. -/
theorem atiyahBottForm_nondegenerate : (atiyahBottForm o).Nondegenerate := by
  refine (atiyahBottForm_isAlt o).isRefl.nondegenerate_iff_separatingLeft.mpr fun x hx ↦ ?_
  refine (bijective_poincarePairing (k := 1) (l := 1) o).1 (LinearMap.ext fun y ↦ ?_)
  rw [← atiyahBottForm_toDeRhamCohomology, hx, map_zero, LinearMap.zero_apply]

end deRhamCohomology

/-- **The kernel of Ω on the flat level is the gauge directions**, whenever the reduced form is
nondegenerate: a flat direction `a` is Ω-orthogonal to every flat direction exactly when it is an
infinitesimal gauge transformation `ξ_a = -dξ`, a tangent vector of the gauge orbit. -/
theorem forall_atiyahBottForm_eq_zero_iff (h : (deRhamCohomology.atiyahBottForm o).Nondegenerate)
    (a : closedForms I M 1) :
    (∀ b : closedForms I M 1, atiyahBottForm o a.val b.val = 0) ↔
      ∃ ξ : C^∞⟮I, M; ℝ⟯, ξ.circleGaugeGenerator = a.val := by
  rw [exists_circleGaugeGenerator_eq_iff]
  refine ⟨fun hb ↦ h.1 _ fun y ↦ ?_, fun ha b ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := deRhamCohomology.mk_surjective I 1 y
    rw [deRhamCohomology.atiyahBottForm_mk, hb b]
  · rw [← deRhamCohomology.atiyahBottForm_mk, ha, map_zero, LinearMap.zero_apply]

end TauCeti
