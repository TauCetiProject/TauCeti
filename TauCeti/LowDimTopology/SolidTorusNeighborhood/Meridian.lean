/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.LowDimTopology.SolidTorusNeighborhood.Basic
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Analysis.Convex.Contractible
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

/-!
# The meridian of a solid torus generates the kernel on first homology

Let `V = D² × S¹` be the solid torus (`TauCeti.SolidTorus`) and `∂V = S¹ × S¹` its boundary torus,
included by `TauCeti.SolidTorus.boundaryInclusion`. The **meridian** of `V` is the boundary
`t ↦ (exp (2πit), 1)` of the disc `D² × {1}`, whose class in `H₁(∂V; ℤ)` is the class
`TauCeti.torusClass 1 0` of the `(1, 0)` curve. This file proves that the kernel of the map
`H₁(∂V; ℤ) → H₁(V; ℤ)` induced by the inclusion is the cyclic group spanned by the meridian
(`TauCeti.SolidTorus.ker_singularHomologyMap_boundaryInclusion`). Indeed, the class of the
`(p, q)` curve vanishes in `V` exactly when `q = 0`
(`TauCeti.SolidTorus.singularHomologyMap_boundaryInclusion_torusClass_eq_zero_iff`): radially
contracting the disc factor deforms the inclusion of `∂V` into the map `(u, z) ↦ (0, z)`, which
kills the meridian, while the projection of `V` onto its core circle sends the `(p, q)` curve to a
curve winding `q` times.

The same holds for a solid torus `A` inside a `3`-manifold `M` without boundary, given by a
homeomorphism `φ : A ≃ₜ V`. By invariance of domain, a point of `A` lies in the frontier of `A` in
`M` exactly when `φ` sends it to the boundary torus
(`TauCeti.SolidTorus.coe_mem_frontier_iff_norm_eq_one`), so `φ⁻¹` restricts to a parametrization
`S¹ × S¹ ≃ₜ frontier A` (`TauCeti.SolidTorus.frontierHomeomorph`). The kernel of
`H₁(frontier A; ℤ) → H₁(A; ℤ)` is spanned by the class of the meridian `t ↦ φ⁻¹ (exp (2πit), 1)`
of `φ` (`TauCeti.SolidTorus.ker_singularHomologyMap_inclusion_frontier`), the boundary of the
meridian disc `φ⁻¹ (D² × {1})`. This is the input for computing the first homology of a manifold
from a genus-one Heegaard splitting, where the meridians of the two solid tori are the attaching
circles `α` and `β` of the Heegaard diagram.

## Main results

* `TauCeti.SolidTorus.eq_zero_of_singularHomologyMap_comp_boundaryInclusion_torusClass_eq_zero`:
  a map of the solid torus that retracts onto a longitude kills the `(p, q)` curve only when
  `q = 0`.
* `TauCeti.SolidTorus.singularHomologyMap_boundaryInclusion_torusClass_eq_zero_iff`: the
  `(p, q)` curve of the boundary torus is null-homologous in the solid torus exactly when `q = 0`.
* `TauCeti.SolidTorus.ker_singularHomologyMap_boundaryInclusion`: the kernel of
  `H₁(∂V) → H₁(V)` is spanned by the meridian.
* `TauCeti.SolidTorus.isZero_singularHomology_of_two_le`: the solid torus has no singular homology
  in degrees at least two.
* `TauCeti.SolidTorus.coe_mem_frontier_iff_norm_eq_one`: a homeomorphism from a subset of a
  `3`-manifold onto the solid torus matches the frontier with the boundary torus.
* `TauCeti.SolidTorus.frontierHomeomorph`: the resulting parametrization of the frontier by
  `S¹ × S¹`.
* `TauCeti.SolidTorus.ker_singularHomologyMap_inclusion_frontier`: the kernel of
  `H₁(frontier A) → H₁(A)` is spanned by the meridian of `φ`.

## References

* D. Rolfsen, *Knots and Links*, Publish or Perish (1976), Section 2E (meridians of a solid torus).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Section 2.1 (homotopy
  invariance of singular homology) and Theorem 2B.3 (invariance of domain).
-/

public section

noncomputable section

open Set Metric Module Topology
open ContinuousMap (singularHomologyMap singularHomologyMap_torusClass)
open TauCeti.HurewiczOne

namespace TauCeti

namespace SolidTorus

/-- The map `(u, z) ↦ (0, z)` of the boundary torus onto the core circle of the solid torus. -/
private def toCore : C(Circle × Circle, SolidTorus) :=
  ⟨fun q ↦ (⟨0, by simp⟩, q.2), by fun_prop⟩

/-- The map `(w, z) ↦ (1, z)` of the solid torus onto a longitude of the boundary torus. -/
private def toLongitude : C(SolidTorus, Circle × Circle) :=
  ⟨fun p ↦ (1, p.2), by fun_prop⟩

/-- Radially contracting the disc factor deforms the inclusion of the boundary torus into the map
onto the core circle. -/
private def contractHomotopy : boundaryInclusionContinuousMap.Homotopy toCore where
  toFun x := (⟨Complex.ofReal (1 - x.1) * (x.2.1 : ℂ), by
    simp only [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith [unitInterval.nonneg x.1, unitInterval.le_one x.1]⟩, x.2.2)
  continuous_toFun := by fun_prop
  map_zero_left q := Prod.ext (Subtype.ext (by simp)) (boundaryInclusion_snd q).symm
  map_one_left q := Prod.ext (Subtype.ext (by simp [toCore])) rfl

/-- **A map of the solid torus that retracts onto a longitude keeps the `(p, q)` curve with
`q ≠ 0`.** If a map `g` of the solid torus `D² × S¹` admits a map `r` with `r (g x) = (1, x₂)`,
then the class of the `(p, q)` curve of the boundary torus vanishes under `g` only when `q = 0`:
`r ∘ g` projects the `(p, q)` curve to the `(0, q)` curve of the torus. -/
theorem eq_zero_of_singularHomologyMap_comp_boundaryInclusion_torusClass_eq_zero {Y : Type}
    [TopologicalSpace Y] (g : C(SolidTorus, Y)) (r : C(Y, Circle × Circle))
    (hr : ∀ x, r (g x) = (1, x.2)) {p q : ℤ}
    (h : singularHomologyMap ℤ 1 (g.comp boundaryInclusionContinuousMap) (torusClass p q) = 0) :
    q = 0 := by
  have hq : singularHomologyMap ℤ 1 ((r.comp g).comp boundaryInclusionContinuousMap)
      (torusClass p q) = torusClass 0 q := by
    rw [singularHomologyMap_torusClass, torusClass_def]
    refine congrArg _ (loopClass_eq_of_apply_eq _ _ fun t ↦ ?_)
    rw [Path.map_coe, Function.comp_apply, torusCurve_apply, torusCurve_apply]
    simp [hr]
  rw [ContinuousMap.comp_assoc, ContinuousMap.singularHomologyMap_comp, h, map_zero, eq_comm,
    torusClass_eq_zero_iff] at hq
  exact hq.2

/-- The meridian of the solid torus is null-homologous in it. -/
private theorem singularHomologyMap_boundaryInclusion_torusClass_one_zero :
    singularHomologyMap ℤ 1 boundaryInclusionContinuousMap (torusClass 1 0) = 0 := by
  rw [ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 1 ⟨contractHomotopy⟩,
    singularHomologyMap_torusClass,
    loopClass_eq_of_apply_eq _ (Path.refl (toCore (1, 1))) fun t ↦ by
      rw [Path.map_coe, Function.comp_apply, Path.refl_apply, torusCurve_apply]
      simp [toCore],
    loopClass_refl, map_zero]

/-- **The `(p, q)` curve vanishes in the solid torus exactly when `q = 0`.** The class of the
curve `t ↦ (exp (2πipt), exp (2πiqt))` of the boundary torus `S¹ × S¹` is zero in the first
integral homology of the solid torus `D² × S¹` exactly when it does not wind around the core
circle. -/
theorem singularHomologyMap_boundaryInclusion_torusClass_eq_zero_iff (p q : ℤ) :
    singularHomologyMap ℤ 1 boundaryInclusionContinuousMap (torusClass p q) = 0 ↔ q = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · exact eq_zero_of_singularHomologyMap_comp_boundaryInclusion_torusClass_eq_zero
      (ContinuousMap.id _) toLongitude (fun _ ↦ rfl) (by rwa [ContinuousMap.id_comp])
  · rintro rfl
    rw [torusClass_eq, zero_smul, add_zero, map_zsmul,
      singularHomologyMap_boundaryInclusion_torusClass_one_zero, zsmul_zero]

/-- **The meridian generates the kernel of the solid torus on first homology.** The kernel of the
map `H₁(S¹ × S¹; ℤ) → H₁(D² × S¹; ℤ)` induced by the inclusion of the boundary torus is spanned by
the class `TauCeti.torusClass 1 0` of the meridian `t ↦ (exp (2πit), 1)`. -/
theorem ker_singularHomologyMap_boundaryInclusion :
    LinearMap.ker (singularHomologyMap ℤ 1 boundaryInclusionContinuousMap) =
      ℤ ∙ torusClass 1 0 := by
  ext x
  obtain ⟨p, q, rfl⟩ := exists_eq_torusClass x
  rw [LinearMap.mem_ker, singularHomologyMap_boundaryInclusion_torusClass_eq_zero_iff,
    Submodule.mem_span_singleton]
  -- The span multiplies by the `ℤ`-module structure of homology, which is not syntactically the
  -- `ℤ`-multiplication of its additive group in `TauCeti.zsmul_torusClass`, so neither `rw` nor
  -- `simp` can use that lemma directly; `int_smul_eq_zsmul` identifies the two.
  refine ⟨fun hq ↦ ⟨p, (int_smul_eq_zsmul _ p _).trans (by simp [hq])⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  have hk' := (int_smul_eq_zsmul _ k _).symm.trans hk
  rw [zsmul_torusClass, torusClass_inj] at hk'
  simpa using hk'.2.symm

open CategoryTheory Limits AlgebraicTopology in
/-- **The solid torus has no higher homology.** The solid torus `D² × S¹` has no singular homology
in degrees `k ≥ 2`, with coefficients in any object of an abelian category with coproducts: it is
homotopy equivalent to its core circle, since the disc factor is contractible. -/
theorem isZero_singularHomology_of_two_le {C : Type*} [Category C] [HasCoproducts.{0} C]
    [Abelian C] (R : C) {k : ℕ} (hk : 2 ≤ k) :
    IsZero (((singularHomologyFunctor C k).obj R).obj (TopCat.of SolidTorus)) :=
  (isZero_singularHomology_circle_of_two_le R hk).of_iso
    (((Homeomorph.prodComm _ _).toHomotopyEquiv.trans
      (ContinuousMap.HomotopyEquiv.prodContractible Circle _)).singularHomologyIso R k)

/-! ### Solid tori in a `3`-manifold -/

section Embedded

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] {A S : Set M}

/-- The solid torus as the subset `D² × S¹` of the `3`-manifold `ℂ × S¹`. -/
private def homeomorphProd : SolidTorus ≃ₜ ↥(closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle)) :=
  ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ Circle).symm).trans
    (Homeomorph.Set.prod _ _).symm

/-- **The frontier of a solid torus in a `3`-manifold is its boundary torus.** Let `A` be a subset
of a manifold without boundary charted on a three-dimensional real normed space, and
`φ : A ≃ₜ D² × S¹` a homeomorphism onto the solid torus. A point of `A` lies in the frontier of
`A` exactly when `φ` sends it to the boundary torus `∂D² × S¹`. -/
theorem coe_mem_frontier_iff_norm_eq_one (hE : finrank ℝ E = 3) (φ : A ≃ₜ SolidTorus) (x : A) :
    (x : M) ∈ frontier A ↔ ‖((φ x).1 : ℂ)‖ = 1 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  -- `ℂ × S¹` is a manifold without boundary charted on `ℂ × ℝ¹`, of dimension three, in which the
  -- solid torus is the closed subset `D² × S¹` with frontier `∂D² × S¹`.
  let : ChartedSpace (ℂ × EuclideanSpace ℝ (Fin 1)) (ℂ × Circle) :=
    prodChartedSpace ℂ ℂ (EuclideanSpace ℝ (Fin 1)) Circle
  have hEF : finrank ℝ E = finrank ℝ (ℂ × EuclideanSpace ℝ (Fin 1)) := by
    simp [hE, finrank_prod]
  rw [← (φ.trans homeomorphProd).coe_apply_mem_frontier_iff hEF, frontier_prod_univ_eq,
    frontier_closedBall (0 : ℂ) one_ne_zero]
  simp [homeomorphProd]

variable (hE : finrank ℝ E = 3) (φ : A ≃ₜ SolidTorus) (hSA : S ⊆ A) (hS : frontier A = S)
include hE hS

/-- The map `q ↦ φ⁻¹ q` from the boundary torus to the frontier of `A`. -/
private def frontierMap : Circle × Circle → S :=
  codRestrict (fun q ↦ (φ.symm (boundaryInclusion q) : M)) S fun q ↦
    hS ▸ (coe_mem_frontier_iff_norm_eq_one hE φ _).2 (by simp)

private theorem isEmbedding_frontierMap : IsEmbedding (frontierMap hE φ hS) :=
  (IsEmbedding.subtypeVal.comp (φ.symm.isEmbedding.comp isEmbedding_boundaryInclusion)).codRestrict
    _ _

include hSA in
private theorem surjective_frontierMap : Function.Surjective (frontierMap hE φ hS) := by
  rintro ⟨y, hy⟩
  obtain ⟨q, hq⟩ : φ ⟨y, hSA hy⟩ ∈ range boundaryInclusion := range_boundaryInclusion ▸
    (coe_mem_frontier_iff_norm_eq_one hE φ ⟨y, hSA hy⟩).1 (hS ▸ hy)
  exact ⟨q, Subtype.ext (by simp [frontierMap, hq])⟩

/-- **The frontier of a solid torus in a `3`-manifold is a torus.** For a homeomorphism
`φ : A ≃ₜ D² × S¹` from a subset `A` of a manifold without boundary charted on a
three-dimensional real normed space, the parametrization `q ↦ φ⁻¹ q` of the frontier `S` of `A`
by the boundary torus `S¹ × S¹` (`TauCeti.SolidTorus.coe_frontierHomeomorph_apply`). -/
def frontierHomeomorph : Circle × Circle ≃ₜ S :=
  (isEmbedding_frontierMap hE φ hS).toHomeomorphOfSurjective (surjective_frontierMap hE φ hSA hS)

@[simp]
theorem coe_frontierHomeomorph_apply (q : Circle × Circle) :
    (frontierHomeomorph hE φ hSA hS q : M) = φ.symm (boundaryInclusion q) :=
  (rfl)

/-- The inverse of the parametrization of the frontier reads off the torus coordinates of a point
of the frontier through `φ`. -/
@[simp]
theorem boundaryInclusion_frontierHomeomorph_symm_apply (y : S) :
    boundaryInclusion ((frontierHomeomorph hE φ hSA hS).symm y) = φ ⟨y, hSA y.property⟩ := by
  rw [← φ.symm_apply_eq]
  ext
  rw [← coe_frontierHomeomorph_apply hE φ hSA hS, Homeomorph.apply_symm_apply]

end Embedded

section EmbeddedHomology

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] {A S : Set M} (hE : finrank ℝ E = 3) (φ : A ≃ₜ SolidTorus) (hSA : S ⊆ A)
  (hS : frontier A = S)

/-- **The meridian of a solid torus in a `3`-manifold generates the kernel on first homology.**
For a homeomorphism `φ : A ≃ₜ D² × S¹` from a subset `A` of a manifold without boundary charted on
a three-dimensional real normed space, with frontier `S`, the kernel of the map
`H₁(S; ℤ) → H₁(A; ℤ)` induced by the inclusion is spanned by the class of the meridian
`t ↦ φ⁻¹ (exp (2πit), 1)` of `φ`, the image of the `(1, 0)` curve under the parametrization
`TauCeti.SolidTorus.frontierHomeomorph` of `S`. -/
theorem ker_singularHomologyMap_inclusion_frontier :
    LinearMap.ker (singularHomologyMap ℤ 1 (ContinuousMap.inclusion hSA)) =
      ℤ ∙ singularHomologyMap ℤ 1 (frontierHomeomorph hE φ hSA hS).toContinuousMap
        (torusClass 1 0) := by
  set e := frontierHomeomorph hE φ hSA hS
  -- On the boundary torus, the inclusion of `S` into `A` is `φ⁻¹` restricted to `∂D² × S¹`.
  have hcomp : (ContinuousMap.inclusion hSA).comp e.toContinuousMap =
      φ.symm.toContinuousMap.comp boundaryInclusionContinuousMap :=
    ContinuousMap.ext fun q ↦ Subtype.ext (coe_frontierHomeomorph_apply hE φ hSA hS q)
  have hmap (y) : singularHomologyMap ℤ 1 (ContinuousMap.inclusion hSA)
      (singularHomologyMap ℤ 1 e.toContinuousMap y) =
        singularHomologyMap ℤ 1 φ.symm.toContinuousMap
          (singularHomologyMap ℤ 1 boundaryInclusionContinuousMap y) := by
    rw [← ContinuousMap.singularHomologyMap_comp, hcomp, ContinuousMap.singularHomologyMap_comp]
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hx
    rw [← e.singularHomologyMap_apply_symm_apply x, hmap] at hx
    have hy : singularHomologyMap ℤ 1 e.symm.toContinuousMap x ∈
        LinearMap.ker (singularHomologyMap ℤ 1 boundaryInclusionContinuousMap) := by
      rw [LinearMap.mem_ker, ← φ.symm.singularHomologyMap_symm_apply_apply
        (singularHomologyMap ℤ 1 boundaryInclusionContinuousMap _), hx, map_zero]
    rw [ker_singularHomologyMap_boundaryInclusion, Submodule.mem_span_singleton] at hy
    obtain ⟨k, hk⟩ := hy
    refine ⟨k, ?_⟩
    rw [← LinearMap.map_smul, hk, e.singularHomologyMap_apply_symm_apply]
  · rintro ⟨k, rfl⟩
    rw [LinearMap.map_smul, hmap, singularHomologyMap_boundaryInclusion_torusClass_one_zero,
      map_zero, smul_zero]

end EmbeddedHomology

end SolidTorus

end TauCeti
