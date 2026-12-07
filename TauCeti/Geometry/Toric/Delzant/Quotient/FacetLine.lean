/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient
public import TauCeti.Geometry.Toric.Delzant.Quotient.Manifold
public import TauCeti.Topology.FiberBundle.Associated.Section
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character
import TauCeti.Algebra.AddCircle
import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import TauCeti.Topology.Algebra.MulAction.LeftToRight

/-!
# The facet lines and facet classes of a Delzant toric manifold

Let `i : N →+ V` be an integral lattice and `(u, c)` the facet presentation of a Delzant polytope
`Δ`, with level `Z ⊆ ℂ^ι` and Delzant quotient `M_Δ = Z / N_Δ`
(`TauCeti.Toric.DelzantQuotient i u c`). The torus `(ℝ / 2πℤ)^ι` acts on `ℂ^ι` by the rotations
`z_j ↦ exp(-i θ_j) z_j` (`TauCeti.torusRotation`), so it acts on the coordinate
`z_j = q_j + i p_j` (`TauCeti.Toric.complexCoordinate`) through the coordinate character
`θ ↦ exp(-i θ_j)` (`TauCeti.Toric.torusCoordinateCharacter`,
`TauCeti.Toric.complexCoordinate_torusRotation`). Restricted to the kernel torus `N_Δ`, these are
the **facet characters** `χ_j` (`TauCeti.Toric.facetCharacter`).

The kernel torus acts freely and properly on `Z`, so `Z → Z / N_Δ` is a principal `N_Δ`-bundle
(`TauCeti.Toric.IsDelzant.kernelTorusFiberBundle`,
`TauCeti.Toric.IsDelzant.principalBundle_kernelTorus`). The **facet line** `L_j = Z ×_{χ_j} ℂ` is
the complex line bundle associated to it by `χ_j`, and the **facet class** `D_j ∈ H²(M_Δ; ℤ)`
(`TauCeti.Toric.IsDelzant.facetClass`) is its first Chern class, read on `M_Δ` through the
homeomorphism `TauCeti.Toric.DelzantQuotient.homeomorphOrbitRelQuotient`.

* **Linear relations.** For an integral character `m : N →+ ℤ`, the character
  `∏_j χ_j ^ m(u_j)` is trivial on `N_Δ`: an element of `N_Δ` has angles `t ∈ ℝ^ι` with
  `∑_j t_j i(u_j) = 2π i(n)`, on which it takes the value `exp(-i ∑_j m(u_j) t_j) = exp(-2πi m(n))`
  (`TauCeti.Toric.prod_facetCharacter_zpow_eq_one`). As the first Chern class of the line of a
  character is additive in the character, `∑_j m(u_j) D_j = 0`
  (`TauCeti.Toric.IsDelzant.sum_zsmul_facetClass_eq_zero`). These are the linear relations of the
  facet presentation of the cohomology ring (`TauCeti.Toric.linearRelation`).
* **The coordinate sections.** Since `N_Δ` acts on `z_j` through `χ_j`, the coordinate `z_j` is a
  continuous section `[x] ↦ [x, z_j(x)]` of `L_j` (`TauCeti.Toric.IsDelzant.facetSection`,
  `TauCeti.Toric.IsDelzant.continuous_facetSection`). Since `⟨μ_Δ [x], u_j⟩ = ½ |z_j|² + c_j`, it
  vanishes exactly over the `j`-th facet `⟨y, u_j⟩ = c_j` of `Δ`
  (`TauCeti.Toric.IsDelzant.facetSection_eq_zero_iff`). So `z_j` cuts out exactly the facet
  divisor `μ_Δ⁻¹(F_j)` of `M_Δ`, which is why `D_j` is named after the facet; the comparison of
  `D_j` with the Poincaré dual of that divisor is not made here.

## Main definitions

* `TauCeti.Toric.facetCharacter i u j`: the facet character `χ_j` of the kernel torus.
* `TauCeti.Toric.IsDelzant.facetClass hΔ hi j`: the facet class `D_j ∈ H²(M_Δ; ℤ)`.
* `TauCeti.Toric.IsDelzant.facetSection hΔ hi j`: the coordinate section `z_j` of the facet line.

## Main results

* `TauCeti.Toric.IsDelzant.sum_zsmul_facetClass_eq_zero`: `∑_j m(u_j) D_j = 0` for every
  `m : N →+ ℤ`.
* `TauCeti.Toric.IsDelzant.facetSection_eq_zero_iff`: the coordinate section of the `j`-th facet
  line vanishes exactly over the `j`-th facet.

## References

* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1 and Appendix 2 (the line bundles of the facets and the
  cohomology ring of a toric manifold).
* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Section 5.2 (the linear relations among the divisor classes).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 29 (the Delzant construction).
-/

public section

noncomputable section

open Bundle MulOpposite Real
open scoped Manifold ContDiff

namespace TauCeti.Toric

-- The torus `(ℝ / 2πℤ)^ι` is a manifold through the charts of `AddCircle (2 * π)`.
local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

variable {ι N V : Type} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ}

/-! ### The coordinate characters of the rotation torus -/

/-- The complex coordinate `z_j = q_j + i p_j` of a point of `ℂ^ι`, written in the real
coordinates `(q, p)`. -/
def complexCoordinate (j : ι) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℂ :=
  ⟨x.1 j, x.2 j⟩

@[simp]
theorem re_complexCoordinate (j : ι) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (complexCoordinate j x).re = x.1 j :=
  (rfl)

@[simp]
theorem im_complexCoordinate (j : ι) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (complexCoordinate j x).im = x.2 j :=
  (rfl)

theorem complexCoordinate_eq_zero_iff {j : ι} {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    complexCoordinate j x = 0 ↔ x.1 j = 0 ∧ x.2 j = 0 := by
  simp [Complex.ext_iff]

theorem continuous_complexCoordinate (j : ι) :
    Continuous (complexCoordinate (ι := ι) j) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (((EuclideanSpace.proj j).continuous.comp continuous_fst).prodMk
      ((EuclideanSpace.proj j).continuous.comp continuous_snd))

/-- The **coordinate character** `θ ↦ exp(-i θ_j)` of the torus `(ℝ / 2πℤ)^ι`, in its
multiplicative copy: the character through which the rotation `z ↦ exp(-i θ) z` acts on the
coordinate `z_j` (`TauCeti.Toric.complexCoordinate_torusRotation`). -/
def torusCoordinateCharacter (j : ι) : Multiplicative (ι → AddCircle (2 * π)) →ₜ* Circle where
  toFun θ := (AddCircle.toCircle (θ.toAdd j))⁻¹
  map_one' := by simp
  map_mul' θ θ' := by simp [AddCircle.toCircle_add, mul_comm]
  continuous_toFun :=
    (AddCircle.continuous_toCircle.comp ((continuous_apply j).comp continuous_toAdd)).inv

theorem torusCoordinateCharacter_apply (j : ι) (θ : Multiplicative (ι → AddCircle (2 * π))) :
    torusCoordinateCharacter j θ = (AddCircle.toCircle (θ.toAdd j))⁻¹ :=
  (rfl)

/-- On representatives `t` of the angles, the coordinate character is `exp(-i t_j)`. -/
@[simp]
theorem torusCoordinateCharacter_ofAdd_coe (j : ι) (t : ι → ℝ) :
    torusCoordinateCharacter j (Multiplicative.ofAdd fun k ↦ (t k : AddCircle (2 * π))) =
      Circle.exp (-t j) := by
  rw [torusCoordinateCharacter_apply, toAdd_ofAdd, AddCircle.toCircle_apply_mk,
    div_self two_pi_pos.ne', one_mul, Circle.exp_neg]

/-! ### The facet characters of the kernel torus -/

variable [Fintype ι]

/-- **The rotation torus acts on `z_j` through the `j`-th coordinate character**:
`(exp(-i θ) z)_j = exp(-i θ_j) z_j`. -/
theorem complexCoordinate_torusRotation (j : ι) (θ : ι → AddCircle (2 * π))
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    complexCoordinate j (torusRotation θ x) =
      torusCoordinateCharacter j (Multiplicative.ofAdd θ) * complexCoordinate j x := by
  obtain ⟨t, rfl⟩ := AddCircle.exists_pi_coe_eq θ
  rw [torusCoordinateCharacter_ofAdd_coe, Circle.coe_exp]
  apply Complex.ext
  · simp only [re_complexCoordinate, torusRotation_apply_fst, Function.Periodic.lift_coe,
      Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      im_complexCoordinate, cos_neg, sin_neg]
    ring
  · simp only [im_complexCoordinate, torusRotation_apply_snd, Function.Periodic.lift_coe,
      Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      re_complexCoordinate, cos_neg, sin_neg]
    ring

variable (i u) in
/-- The **facet character** `χ_j` of the kernel torus `N_Δ`: the restriction of the `j`-th
coordinate character `θ ↦ exp(-i θ_j)`, through which `N_Δ` acts on the coordinate `z_j` of
the level. -/
def facetCharacter (j : ι) : kernelTorus i u →ₜ* Circle :=
  (torusCoordinateCharacter j).comp ⟨(kernelTorus i u).subtype, continuous_subtypeVal⟩

@[simp]
theorem facetCharacter_apply (j : ι) (θ : kernelTorus i u) :
    facetCharacter i u j θ = torusCoordinateCharacter j θ :=
  (rfl)

/-- The kernel torus acts on the coordinate `z_j` of the level through the facet character
`χ_j`. -/
theorem complexCoordinate_kernelTorus_smul (j : ι) (θ : kernelTorus i u)
    (x : delzantLevel i u c) :
    complexCoordinate j ((θ • x : delzantLevel i u c) : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) =
      facetCharacter i u j θ * complexCoordinate j x := by
  rw [coe_kernelTorus_smul, complexCoordinate_torusRotation, facetCharacter_apply, ofAdd_toAdd]

/-- **The linear relations among the facet characters.** For every integral character
`m : N →+ ℤ`, the product `∏_j χ_j ^ m(u_j)` of the facet characters is trivial on the kernel
torus: on `t ∈ ℝ^ι` with `∑_j t_j i(u_j) = 2π i(n)` it is `exp(-i ∑_j m(u_j) t_j)`
`= exp(-2πi m(n)) = 1`. -/
theorem prod_facetCharacter_zpow_eq_one (hi : IsIntegralLattice i) (m : N →+ ℤ) :
    ∏ j, facetCharacter i u j ^ m (u j) = 1 := by
  refine ContinuousMonoidHom.ext fun θ ↦ ?_
  obtain ⟨t, ht⟩ := AddCircle.exists_pi_coe_eq θ.val.toAdd
  have hθ := mem_kernelTorus.1 θ.property
  rw [← ht, AddMonoidHom.mem_ker, facetTorusHom_coe, QuotientAddGroup.eq_zero_iff,
    AddMonoidHom.mem_range] at hθ
  obtain ⟨n, hn⟩ := hθ
  -- Pairing `∑_j t_j i(u_j) = 2π i(n)` with the real extension of `m`.
  have hsum : ∑ j, (m (u j) : ℝ) * -t j = (-m n : ℤ) * (2 * π) := by
    have h := congrArg (hi.realCharacter m) hn
    simp only [AddMonoidHom.smul_apply, map_smul, Fintype.linearCombination_apply, map_sum,
      hi.realCharacter_apply, smul_eq_mul] at h
    simp only [mul_neg, Finset.sum_neg_distrib, Int.cast_neg, neg_mul, neg_inj]
    rw [mul_comm _ (2 * π), h]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hθ' : θ.val = Multiplicative.ofAdd fun k ↦ (t k : AddCircle (2 * π)) := by
    rw [ht, ofAdd_toAdd]
  -- Evaluation at `θ` is a homomorphism of character groups.
  let ev : (kernelTorus i u →ₜ* Circle) →* Circle :=
    { toFun := fun χ ↦ χ θ, map_one' := rfl, map_mul' := fun χ ψ ↦ χ.mul_apply ψ θ }
  have hev (χ : kernelTorus i u →ₜ* Circle) : ev χ = χ θ := rfl
  have hprod : ∀ s : Finset ι, ∏ j ∈ s, Circle.exp ((m (u j) : ℝ) * -t j) =
      Circle.exp (∑ j ∈ s, (m (u j) : ℝ) * -t j) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, Circle.exp_add, ih]
  change ev (∏ j, facetCharacter i u j ^ m (u j)) = 1
  rw [map_prod]
  simp_rw [map_zpow ev]
  simp only [hev, facetCharacter_apply, hθ',
    torusCoordinateCharacter_ofAdd_coe, ← Circle.exp_intCast_mul]
  rw [hprod, hsum, Circle.exp_int_mul_two_pi]

/-! ### The principal bundle of the level over the Delzant quotient -/

namespace IsDelzant

variable [FiniteDimensional ℝ V] (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)
include hΔ hi

/-- **The level is a principal bundle over the orbit space.** The kernel torus `N_Δ` acts freely
and properly on the level `Z`, so the orbits form a principal `N_Δ`-bundle over
`Z / N_Δ` (`TauCeti.ProperSMul.orbitRelFiberBundle`), for the right action `x · θ = θ⁻¹ • x`. -/
@[instance_reducible]
def kernelTorusFiberBundle :
    FiberBundle (kernelTorus i u) (orbitRelFiber (kernelTorus i u) (delzantLevel i u c)) := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.contMDiffSMul_kernelTorus hi
  have := properSMul_kernelTorus (u := u) (c := c) hi
  have := hΔ.isCancelSMul_kernelTorus hi
  exact ProperSMul.orbitRelFiberBundle 𝓘(ℝ, kernelTorusLieAlgebra i u) (kernelTorus i u)
    𝓘(ℝ, Fin (Fintype.card ι + Module.finrank ℝ V) → ℝ) (delzantLevel i u c)

/-- The bundle of orbits of the kernel torus on the level is a principal `N_Δ`-bundle. -/
theorem principalBundle_kernelTorus :
    letI := hΔ.kernelTorusFiberBundle hi
    PrincipalBundle (kernelTorus i u) (orbitRelFiber (kernelTorus i u) (delzantLevel i u c)) := by
  let _ := hΔ.delzantLevelChartedSpace hi
  let _ := (kernelTorusData i u hi).chartedSpace
  have := (kernelTorusData i u hi).lieGroup
  have := hΔ.isManifold_delzantLevel hi ∞
  have := hΔ.contMDiffSMul_kernelTorus hi
  have := properSMul_kernelTorus (u := u) (c := c) hi
  have := hΔ.isCancelSMul_kernelTorus hi
  exact ProperSMul.principalBundle_orbitRelFiber

/-! ### The facet classes -/

/-- The **facet class** `D_j ∈ H²(M_Δ; ℤ)`: the first Chern class of the facet line
`Z ×_{χ_j} ℂ`, associated to the principal bundle `Z → Z / N_Δ` by the facet character `χ_j`,
read on the Delzant quotient through `TauCeti.Toric.DelzantQuotient.homeomorphOrbitRelQuotient`. -/
def facetClass (j : ι) :
    (TopCat.of (DelzantQuotient i u c)).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  letI := hΔ.kernelTorusFiberBundle hi
  haveI := hΔ.principalBundle_kernelTorus hi
  TopCat.singularCohomologyMap
    (TopCat.ofHom (DelzantQuotient.homeomorphOrbitRelQuotient i u c).toContinuousMap) 2
    (PrincipalBundle.characterFirstChernClass
      (orbitRelFiber (kernelTorus i u) (delzantLevel i u c)) (facetCharacter i u j))

/-- The facet class `D_j` is the first Chern class of the facet line `Z ×_{χ_j} ℂ` over
`Z / N_Δ`, pulled back to the Delzant quotient. -/
theorem facetClass_def (j : ι) :
    letI := hΔ.kernelTorusFiberBundle hi
    haveI := hΔ.principalBundle_kernelTorus hi
    hΔ.facetClass hi j = TopCat.singularCohomologyMap
      (TopCat.ofHom (DelzantQuotient.homeomorphOrbitRelQuotient i u c).toContinuousMap) 2
      (PrincipalBundle.characterFirstChernClass
        (orbitRelFiber (kernelTorus i u) (delzantLevel i u c)) (facetCharacter i u j)) :=
  (rfl)

/-- **The linear relations among the facet classes.** For every integral character
`m : N →+ ℤ`, `∑_j m(u_j) D_j = 0` in `H²(M_Δ; ℤ)`: the line of the trivial character
`∏_j χ_j ^ m(u_j)` (`TauCeti.Toric.prod_facetCharacter_zpow_eq_one`) has first Chern class zero,
and the first Chern class of the line of a character is additive in the character. -/
theorem sum_zsmul_facetClass_eq_zero (m : N →+ ℤ) :
    ∑ j, m (u j) • hΔ.facetClass hi j = 0 := by
  let _ := hΔ.kernelTorusFiberBundle hi
  have := hΔ.principalBundle_kernelTorus hi
  have h := congrArg (fun χ : kernelTorus i u →ₜ* Circle ↦
    PrincipalBundle.characterFirstChernClassHom
      (orbitRelFiber (kernelTorus i u) (delzantLevel i u c)) (Additive.ofMul χ))
    (prod_facetCharacter_zpow_eq_one hi m)
  simp only [ofMul_prod, ofMul_zpow, map_sum, map_zsmul, ofMul_one, map_zero,
    PrincipalBundle.characterFirstChernClassHom_apply, toMul_ofMul] at h
  simp only [facetClass, ← map_zsmul, ← map_sum, h, map_zero]

/-! ### The coordinate sections of the facet lines -/

omit [FiniteDimensional ℝ V] hΔ hi in
variable (c) in
/-- The coordinate `z_j` of the point of the level underlying a point of the principal bundle
`Z → Z / N_Δ`, as a point of the line of the facet character `χ_j`. -/
private def facetCoordinate (j : ι) :
    C(TotalSpace (kernelTorus i u) (orbitRelFiber (kernelTorus i u) (delzantLevel i u c)),
      CharacterLine (facetCharacter i u j)) where
  toFun p := (CharacterLine.toComplex _).symm
    (complexCoordinate j ((LeftToRightAction.equiv _ _).symm p.snd.val).val)
  continuous_toFun := (CharacterLine.toComplex _).symm.continuous.comp
    ((continuous_complexCoordinate j).comp (continuous_subtypeVal.comp
      (LeftToRightAction.continuous_equiv_symm.comp
        ((MapFiber.totalSpaceHomeomorph (kernelTorus i u)
          (orbitRelFiber.proj (kernelTorus i u) (delzantLevel i u c))).continuous.congr
          fun _ ↦ MapFiber.totalSpaceHomeomorph_apply _))))

omit [FiniteDimensional ℝ V] hΔ hi in
/-- The coordinate `z_j` transforms through the facet character:
`z_j(x · θ) = χ_j(θ)⁻¹ z_j(x)`. -/
private theorem facetCoordinate_op_smul (j : ι)
    (q : MulAction.orbitRel.Quotient (kernelTorus i u) (delzantLevel i u c))
    (p : orbitRelFiber (kernelTorus i u) (delzantLevel i u c) q) (θ : kernelTorus i u) :
    facetCoordinate c j ⟨q, op θ • p⟩ = θ⁻¹ • facetCoordinate c j ⟨q, p⟩ := by
  simp only [facetCoordinate, ContinuousMap.coe_mk, CharacterLine.smul_def]
  rw [MapFiber.coe_smul, LeftToRightAction.equiv_symm_op_smul, complexCoordinate_kernelTorus_smul]
  exact map_smul (CharacterLine.toComplex _).symm _ _

/-- The **coordinate section** of the facet line `Z ×_{χ_j} ℂ`: the section `[x] ↦ [x, z_j(x)]`,
well defined because the kernel torus acts on `z_j` through `χ_j`
(`TauCeti.Toric.complexCoordinate_kernelTorus_smul`). It vanishes exactly over the `j`-th facet
(`TauCeti.Toric.IsDelzant.facetSection_eq_zero_iff`). -/
def facetSection (j : ι) :
    letI := hΔ.kernelTorusFiberBundle hi
    haveI := hΔ.principalBundle_kernelTorus hi
    ∀ q, AssociatedBundle (kernelTorus i u) (orbitRelFiber (kernelTorus i u) (delzantLevel i u c))
      (CharacterLine (facetCharacter i u j)) q :=
  letI := hΔ.kernelTorusFiberBundle hi
  haveI := hΔ.principalBundle_kernelTorus hi
  (AssociatedBundle.continuousSectionEquiv.symm
    ⟨facetCoordinate c j, fun q p θ ↦ facetCoordinate_op_smul j q p θ⟩).val

/-- At the class of a point `x` of the level, the coordinate section is `[x, z_j(x)]`. -/
theorem facetSection_mk (j : ι) (x : delzantLevel i u c) :
    letI := hΔ.kernelTorusFiberBundle hi
    haveI := hΔ.principalBundle_kernelTorus hi
    hΔ.facetSection hi j (Quotient.mk _ x) =
      AssociatedBundle.mk (P := orbitRelFiber (kernelTorus i u) (delzantLevel i u c))
        (kernelTorus i u) ⟨LeftToRightAction.equiv _ _ x, orbitRelFiber.proj_equiv x⟩
        ((CharacterLine.toComplex _).symm (complexCoordinate j x)) := by
  let _ := hΔ.kernelTorusFiberBundle hi
  have := hΔ.principalBundle_kernelTorus hi
  exact AssociatedBundle.continuousSectionEquiv_symm_apply _ _

/-- The coordinate section of a facet line is continuous. -/
theorem continuous_facetSection (j : ι) :
    letI := hΔ.kernelTorusFiberBundle hi
    haveI := hΔ.principalBundle_kernelTorus hi
    Continuous fun q ↦ (⟨q, hΔ.facetSection hi j q⟩ :
      TotalSpace (CharacterLine (facetCharacter i u j))
        (AssociatedBundle (kernelTorus i u) (orbitRelFiber (kernelTorus i u) (delzantLevel i u c))
          (CharacterLine (facetCharacter i u j)))) := by
  let _ := hΔ.kernelTorusFiberBundle hi
  have := hΔ.principalBundle_kernelTorus hi
  exact (AssociatedBundle.continuousSectionEquiv.symm
    ⟨facetCoordinate c j, fun q p θ ↦ facetCoordinate_op_smul j q p θ⟩).property

/-- The coordinate section of the `j`-th facet line vanishes at the class of `x` exactly when the
coordinate `z_j` of `x` vanishes. -/
theorem facetSection_mk_eq_zero_iff (j : ι) (x : delzantLevel i u c) :
    letI := hΔ.kernelTorusFiberBundle hi
    haveI := hΔ.principalBundle_kernelTorus hi
    hΔ.facetSection hi j (Quotient.mk _ x) = 0 ↔
      complexCoordinate j (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) = 0 := by
  let _ := hΔ.kernelTorusFiberBundle hi
  have := hΔ.principalBundle_kernelTorus hi
  rw [hΔ.facetSection_mk hi, ← AssociatedBundle.mk_zero (G := kernelTorus i u)
    (P := orbitRelFiber (kernelTorus i u) (delzantLevel i u c))
    ⟨LeftToRightAction.equiv _ _ x, orbitRelFiber.proj_equiv x⟩,
    (AssociatedBundle.mk_bijective _).1.eq_iff]
  exact (CharacterLine.toComplex _).symm.map_eq_zero_iff

/-- **The coordinate section vanishes exactly over the facet.** The section `z_j` of the `j`-th
facet line vanishes at a point `q` of `Z / N_Δ` exactly when the reduced moment map sends `q` into
the `j`-th facet `⟨y, u_j⟩ = c_j` of `Δ`. -/
theorem facetSection_eq_zero_iff
    (hβ : Function.Surjective (Fintype.linearCombination ℝ fun j ↦ i (u j))) (j : ι)
    (q : MulAction.orbitRel.Quotient (kernelTorus i u) (delzantLevel i u c)) :
    letI := hΔ.kernelTorusFiberBundle hi
    haveI := hΔ.principalBundle_kernelTorus hi
    hΔ.facetSection hi j q = 0 ↔
      DelzantQuotient.reducedMomentMap hβ
        ((DelzantQuotient.homeomorphOrbitRelQuotient i u c).symm q) (i (u j)) = c j := by
  let _ := hΔ.kernelTorusFiberBundle hi
  have := hΔ.principalBundle_kernelTorus hi
  induction q using Quotient.inductionOn with | h x => ?_
  rw [hΔ.facetSection_mk_eq_zero_iff hi, DelzantQuotient.homeomorphOrbitRelQuotient_symm_mk,
    DelzantQuotient.reducedMomentMap_mk_apply, complexCoordinate_eq_zero_iff, add_eq_right,
    div_eq_zero_iff, or_iff_left two_ne_zero,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

end IsDelzant

end TauCeti.Toric
