/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.CircleMappingTorus.Basic
public import TauCeti.AlgebraicTopology.Singular.Torus.ZLattice
public import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# The Bott model of `cos θ` on the torus and the homology of the torus

On the torus with angular coordinates `(θ, φ)`, the height function `f = cos θ` is Morse–Bott with
two critical circles: the minimum circle `C₀ = {θ = π}`, whose negative normal bundle has rank `0`,
and the maximum circle `C₁ = {θ = 0}`, whose negative normal bundle is the trivial line spanned by
`∂_θ`. For a symmetric metric `h(θ) dθ² + dφ²` the two trajectory families from `C₁` to `C₀`, one
through each open semicircle of `θ`, end at the same angle `φ` with opposite signs, so the
trajectory correspondence vanishes already on chains. The finite Bott model is therefore
`TauCeti.BottChainData.circleMappingTorus` for the trivial monodromy `u = 1`: on each circle one
vertex and one edge, with zero cellular boundary, and the Bott differential vanishes. Its homology
is computed in `TauCeti.Geometry.Manifold.Morse.Bott.Examples.CircleMappingTorus.Basic`: `H₀ = R`,
`H₁ = R²` and `H₂ = R`.

This file identifies these groups with the homology of the torus, generator by generator.

**The exterior algebra.** Let `M` be a module with an ordered basis `(b₀, b₁)`, where `b₀` stands
for the `θ` direction and `b₁` for the `φ` direction. Then the homology of the model in degree `k`
is `⋀ᵏ M` (`TauCeti.BottChainData.circleMappingTorusHomologyEquivExteriorPowerOne`):

* in degree `0`, the vertex of `C₀` goes to `1 ∈ ⋀⁰ M = R`;
* in degree `1`, the edge of `C₀`, which is the circle `C₀` itself, goes to `b₁`, and the vertex
  of `C₁`, whose unstable interval closes up to the `θ` circle through it, goes to `b₀`
  (`TauCeti.BottChainData.oneEquiv_circleMappingTorusHomologyEquivExteriorPowerOne_one`);
* in degree `2`, the edge of `C₁` goes to `b₀ ∧ b₁`
  (`TauCeti.BottChainData.circleMappingTorusHomologyEquivExteriorPowerOne_two`). The negative line
  is placed to the left of the chain on `C₁`, so the orientation is the product orientation
  `dθ ∧ dφ`;
* in degrees `k ≥ 3` both sides vanish.

**The torus.** A torus is a quotient `E ⧸ L` of a two-dimensional real vector space by a full
lattice, for instance `ℝ² ⧸ (2πℤ)²` with angular coordinates `(θ, φ)`. Its integral homology is
`⋀ᵏ L` (`Submodule.orbitRelQuotientHomologyEquiv`): `H₁(E ⧸ L; ℤ) = L`, with a lattice vector
corresponding to the class of the straight loop it spans, and `H₂(E ⧸ L; ℤ) = ⋀² L`, with
`l₀ ∧ l₁` the Pontryagin product of the two loop classes. For an ordered basis `(b₀, b₁)` of `L`
the two identifications give an isomorphism
(`TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivOne`)

`Hₖ(Bott model; ℤ) ≃ Hₖ(E ⧸ L; ℤ)` for every `k`.

It sends the vertex of `C₁` to the loop class of `b₀` and the edge of `C₀` to that of `b₁`
(`coe_orbitRelQuotientFirstHomologyEquiv_circleMappingTorusSingularHomologyEquivOne_one`),
and the edge of `C₁` to the Pontryagin product of the loop classes of `b₀` and `b₁`, the fundamental
class of the torus in the orientation of the basis
(`TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivOne_two`). Changing the basis
multiplies the comparison in degree `2` by the determinant of the change of basis, `±1`
(`TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivOne_two_eq_det_smul`): reversing the
orientation, for instance exchanging `θ` and `φ`, reverses the sign of the fundamental class.

These isomorphisms are defined through the computations of both sides; they are not induced by a
chain map from the Bott model to singular chains. The geometric description of the generators by
the unstable manifolds of the critical circles is the motivation for the choice of the bases.

## Main definitions

* `TauCeti.BottChainData.circleMappingTorusHomologyEquivExteriorPowerOne`: the homology of the
  torus model is the exterior algebra on a module with an ordered basis of two elements.
* `TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivOne`: its comparison with the
  integral singular homology of a two-dimensional torus `E ⧸ L`.

## Main results

* `TauCeti.BottChainData.zeroEquiv_circleMappingTorusHomologyEquivExteriorPowerOne_zero`,
  `TauCeti.BottChainData.oneEquiv_circleMappingTorusHomologyEquivExteriorPowerOne_one`,
  `TauCeti.BottChainData.circleMappingTorusHomologyEquivExteriorPowerOne_two`: the images of the
  classes of cycles in degrees `0`, `1` and `2`.
* `coe_orbitRelQuotientFirstHomologyEquiv_circleMappingTorusSingularHomologyEquivOne_one`,
  `TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivOne_two`: the images in the
  homology of the torus in degrees `1` and `2`.
* `TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivOne_two_eq_det_smul`: the
  dependence of the degree-`2` comparison on the orientation of the basis.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2.4 (the Morse–Bott complex with coefficients in the
  orientation lines of the negative normal bundles) and §6.2.5 (its homology).
* A. Hatcher, *Algebraic Topology*, Section 3.C (the Pontryagin ring of a torus).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace TauCeti

namespace BottChainData

/-! ### The exterior algebra -/

section ExteriorPower

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  (b : Module.Basis (Fin 2) R M)

/-- **The homology of the torus model is the exterior algebra.** For a module `M` with an ordered
basis `(b₀, b₁)`, the homology in degree `k` of the Bott model of `cos θ` on the torus, the model
`TauCeti.BottChainData.circleMappingTorus` with trivial monodromy, is `⋀ᵏ M`. In degree `0` the
vertex of `C₀` goes to `1`; in degree `1` the vertex of `C₁` goes to `b₀` and the edge of `C₀` to
`b₁`; in degree `2` the edge of `C₁` goes to `b₀ ∧ b₁`; above degree `2` both sides vanish. -/
noncomputable def circleMappingTorusHomologyEquivExteriorPowerOne :
    (k : ℕ) → (circleMappingTorusComplex R 1).homology k ≃ₗ[R] ⋀[R]^k M
  | 0 => circleMappingTorusHomologyZeroEquiv R 1 ≪≫ₗ (exteriorPower.zeroEquiv R M).symm
  | 1 => circleMappingTorusHomologyOneEquivOne R ≪≫ₗ LinearEquiv.prodComm R R R ≪≫ₗ
      (LinearEquiv.finTwoArrow R R).symm ≪≫ₗ b.equivFun.symm ≪≫ₗ
        (exteriorPower.oneEquiv R M).symm
  | 2 => circleMappingTorusHomologyTwoEquivOne R ≪≫ₗ b.exteriorPowerTopEquiv.symm
  | n + 3 =>
    have := ModuleCat.subsingleton_of_isZero (isZero_homology_circleMappingTorusComplex
      (R := R) (u := 1) (k := ((n + 3 : ℕ) : ℤ)) (by omega) (by omega) (by omega))
    have := exteriorPower.subsingleton_of_span_eq_top_of_card_lt ⇑b b.span_eq (n + 3)
      (by simp)
    LinearEquiv.ofSubsingleton _ _

/-- In degree `0`, the class of a cycle goes to its coefficient on the vertex of `C₀`, read in
`⋀⁰ M = R`. -/
theorem zeroEquiv_circleMappingTorusHomologyEquivExteriorPowerOne_zero
    (z : LinearMap.ker ((circleMappingTorusComplex R 1).d 0 (-1)).hom) :
    exteriorPower.zeroEquiv R M (circleMappingTorusHomologyEquivExteriorPowerOne b 0
        ((circleMappingTorusComplex R 1).moduleCatKerHomologyClass (by simp) z)) =
      circleMappingTorusDegreeZeroEquiv 1 z := by
  rw [circleMappingTorusHomologyEquivExteriorPowerOne, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  exact circleMappingTorusHomologyZeroEquiv_moduleCatKerHomologyClass 1 z

/-- In degree `1`, the class of a cycle goes to its coefficient on the vertex of `C₁` times `b₀`
plus its coefficient on the edge of `C₀` times `b₁`, read in `⋀¹ M = M`. -/
theorem oneEquiv_circleMappingTorusHomologyEquivExteriorPowerOne_one
    (z : LinearMap.ker ((circleMappingTorusComplex R 1).d 1 0).hom) :
    exteriorPower.oneEquiv R M (circleMappingTorusHomologyEquivExteriorPowerOne b 1
        ((circleMappingTorusComplex R 1).moduleCatKerHomologyClass (by simp) z)) =
      (circleMappingTorusDegreeOneEquiv 1 (z : (circleMappingTorusComplex R 1).X 1)).2 • b 0 +
        (circleMappingTorusDegreeOneEquiv 1 (z : (circleMappingTorusComplex R 1).X 1)).1 • b 1 := by
  rw [circleMappingTorusHomologyEquivExteriorPowerOne]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  simp [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, LinearEquiv.finTwoArrow]

/-- In degree `2`, the class of a cycle goes to its coefficient on the edge of `C₁` times
`b₀ ∧ b₁`. -/
theorem circleMappingTorusHomologyEquivExteriorPowerOne_two
    (z : LinearMap.ker ((circleMappingTorusComplex R 1).d 2 1).hom) :
    circleMappingTorusHomologyEquivExteriorPowerOne b 2
        ((circleMappingTorusComplex R 1).moduleCatKerHomologyClass (by simp) z) =
      circleMappingTorusDegreeTwoEquiv 1 (z : (circleMappingTorusComplex R 1).X 2) •
        exteriorPower.ιMulti R 2 ⇑b := by
  rw [circleMappingTorusHomologyEquivExteriorPowerOne, LinearEquiv.trans_apply,
    circleMappingTorusHomologyTwoEquivOne_moduleCatKerHomologyClass,
    Module.Basis.exteriorPowerTopEquiv_symm_apply]

/-- **The orientation of the basis.** The identifications in degree `2` for two ordered bases
`b` and `b'` differ by the determinant of `b'` against `b`. -/
theorem circleMappingTorusHomologyEquivExteriorPowerOne_two_eq_det_smul
    (b' : Module.Basis (Fin 2) R M) (x : (circleMappingTorusComplex R 1).homology 2) :
    circleMappingTorusHomologyEquivExteriorPowerOne b' 2 x =
      b.det b' • circleMappingTorusHomologyEquivExteriorPowerOne b 2 x := by
  simp only [circleMappingTorusHomologyEquivExteriorPowerOne, LinearEquiv.trans_apply,
    Module.Basis.exteriorPowerTopEquiv_symm_apply, b.exteriorPower_ιMulti_eq_det_smul ⇑b',
    smul_comm (b.det b')]

end ExteriorPower

/-! ### The singular homology of the torus -/

section Torus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] (b : Module.Basis (Fin 2) ℤ L)

/-- **The torus model has the integral homology of the torus.** For a full lattice `L` with an
ordered basis `(b₀, b₁)` in a real vector space `E`, necessarily of dimension two, the homology in
degree `k` of the Bott model of `cos θ` on the torus is isomorphic to the singular homology
`Hₖ(E ⧸ L; ℤ)`, through the exterior powers `⋀ᵏ L`
(`TauCeti.BottChainData.circleMappingTorusHomologyEquivExteriorPowerOne` and
`Submodule.orbitRelQuotientHomologyEquiv`). The vertex of `C₁` goes to the loop class of `b₀`, the
edge of `C₀` to that of `b₁`, and the edge of `C₁` to their Pontryagin product, the fundamental
class of the torus in the orientation of the basis. The isomorphisms are not induced by chain maps
between the model and singular chains. -/
noncomputable def circleMappingTorusSingularHomologyEquivOne (k : ℕ) :
    (circleMappingTorusComplex ℤ 1).homology k ≃ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient L E))).homology k :=
  circleMappingTorusHomologyEquivExteriorPowerOne b k ≪≫ₗ (L.orbitRelQuotientHomologyEquiv k).symm

/-- The comparison with the homology of the torus is the identification with the exterior algebra
on the lattice, followed by `Submodule.orbitRelQuotientHomologyEquiv`. -/
@[simp]
theorem orbitRelQuotientHomologyEquiv_circleMappingTorusSingularHomologyEquivOne (k : ℕ)
    (x : (circleMappingTorusComplex ℤ 1).homology k) :
    L.orbitRelQuotientHomologyEquiv k (circleMappingTorusSingularHomologyEquivOne b k x) =
      circleMappingTorusHomologyEquivExteriorPowerOne b k x := by
  rw [circleMappingTorusSingularHomologyEquivOne, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

/-- **The first homology.** Under the identification of `H₁(E ⧸ L; ℤ)` with the lattice, the class
of a cycle of the model goes to its coefficient on the vertex of `C₁` times `b₀` plus its
coefficient on the edge of `C₀` times `b₁`. -/
theorem coe_orbitRelQuotientFirstHomologyEquiv_circleMappingTorusSingularHomologyEquivOne_one
    (z : LinearMap.ker ((circleMappingTorusComplex ℤ 1).d 1 0).hom) :
    (L.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
        (circleMappingTorusSingularHomologyEquivOne b 1
          ((circleMappingTorusComplex ℤ 1).moduleCatKerHomologyClass (by simp) z)) : E) =
      (circleMappingTorusDegreeOneEquiv 1 (z : (circleMappingTorusComplex ℤ 1).X 1)).2 •
          (b 0 : E) +
        (circleMappingTorusDegreeOneEquiv 1 (z : (circleMappingTorusComplex ℤ 1).X 1)).1 •
          (b 1 : E) := by
  rw [← Submodule.coe_oneEquiv_orbitRelQuotientHomologyEquiv,
    orbitRelQuotientHomologyEquiv_circleMappingTorusSingularHomologyEquivOne,
    oneEquiv_circleMappingTorusHomologyEquivExteriorPowerOne_one]
  simp

/-- **The fundamental class.** The class of a cycle of total degree `2` of the model goes to its
coefficient on the edge of `C₁` times the class corresponding to `b₀ ∧ b₁`, which is the Pontryagin
product of the loop classes of `b₀` and `b₁`
(`Submodule.orbitRelQuotientHomologyEquiv_symm_ιMulti`). -/
theorem circleMappingTorusSingularHomologyEquivOne_two
    (z : LinearMap.ker ((circleMappingTorusComplex ℤ 1).d 2 1).hom) :
    circleMappingTorusSingularHomologyEquivOne b 2
        ((circleMappingTorusComplex ℤ 1).moduleCatKerHomologyClass (by simp) z) =
      circleMappingTorusDegreeTwoEquiv 1 (z : (circleMappingTorusComplex ℤ 1).X 2) •
        (L.orbitRelQuotientHomologyEquiv 2).symm (exteriorPower.ιMulti ℤ 2 ⇑b) := by
  rw [circleMappingTorusSingularHomologyEquivOne, LinearEquiv.trans_apply,
    circleMappingTorusHomologyEquivExteriorPowerOne_two, LinearEquiv.map_smul]
  -- the action of `ℤ` from the module structure of homology is the integer multiple
  exact Int.cast_smul_eq_zsmul ℤ _ _

/-- **The orientation of the fundamental class.** The comparisons in degree `2` for two ordered
bases `b` and `b'` of the lattice differ by the determinant of `b'` against `b`, which is `±1`:
reversing the orientation of the basis reverses the sign of the image of the edge of `C₁`. -/
theorem circleMappingTorusSingularHomologyEquivOne_two_eq_det_smul
    (b' : Module.Basis (Fin 2) ℤ L) (x : (circleMappingTorusComplex ℤ 1).homology 2) :
    circleMappingTorusSingularHomologyEquivOne b' 2 x =
      b.det b' • circleMappingTorusSingularHomologyEquivOne b 2 x := by
  rw [circleMappingTorusSingularHomologyEquivOne, LinearEquiv.trans_apply,
    circleMappingTorusHomologyEquivExteriorPowerOne_two_eq_det_smul b, LinearEquiv.map_smul]
  -- the action of `ℤ` from the module structure of homology is the integer multiple
  exact Int.cast_smul_eq_zsmul ℤ _ _

end Torus

end BottChainData

end TauCeti
