/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.MvPolynomial.Zariski.AffineMap
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Transvection.Basic
import TauCeti.Algebra.CharZero.IntCast
import TauCeti.LinearAlgebra.SymmetricAlgebra.AffineRestriction
public import TauCeti.LinearAlgebra.SymmetricAlgebra.RankOne
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Module

/-!
# Zariski closure of powers of a symplectic transvection

For an alternating form `ω`, the symplectic transvections `T_v(r)` along one vector
are affine in the parameter `r` as endomorphisms. Their linear part sends `r` to
`x ↦ r ω(v,x) v` (`symplecticTransvectionAffineMap_linear_apply`).
Off the radical the parameter can be
recovered by a linear functional, giving a closed embedding for the polynomial Zariski
topologies. The induced map on polynomial functions is surjective, the coordinate-ring
criterion for a closed immersion in finite dimension. In characteristic zero the powers
of any `T_v(r)` with `r ≠ 0` have closure the whole one-parameter subgroup. This closure
equality also holds on the radical, where the subgroup is trivial.

We use the polynomial Zariski topology on endomorphisms and its pullback to the
isometry group. No choice of coordinates or finite-dimensionality is needed.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, Invent. Math.
  221 (2020), §2.7, proof of Lemma 2.13.
-/

public section

open Module Topology TauCeti

namespace LinearMap.BilinForm.IsAlt

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {ω : LinearMap.BilinForm R M} (hω : ω.IsAlt)

/-- The affine line of transvections in the space of endomorphisms. -/
def symplecticTransvectionAffineMap (v : M) : R →ᵃ[R] Module.End R M where
  toFun r := (hω.symplecticTransvection v r : M ≃ₗ[R] M).toLinearMap
  linear := (LinearMap.id : R →ₗ[R] R).smulRight ((ω v).smulRight v)
  map_vadd' p r := by
    ext x
    simp only [vadd_eq_add, LinearEquiv.coe_toLinearMap, symplecticTransvection_apply,
      LinearMap.add_apply, smulRight_apply, id_apply, LinearMap.smul_apply]
    module

/-- At parameter `r` the affine map gives the underlying linear map of `T_v(r)`. -/
@[simp]
theorem symplecticTransvectionAffineMap_apply (v : M) (r : R) :
    hω.symplecticTransvectionAffineMap v r =
      (hω.symplecticTransvection v r : M ≃ₗ[R] M).toLinearMap := (rfl)

/-- The linear part at parameter `r` is `r` times the rank-at-most-one transvection generator. -/
@[simp]
theorem symplecticTransvectionAffineMap_linear_apply (v : M) (r : R) :
    (hω.symplecticTransvectionAffineMap v).linear r = r • (ω v).smulRight v :=
  (rfl)

/-- The constant term of the transvection line is the identity endomorphism. -/
-- Simplify the constant term before the general evaluation rule introduces an isometry.
@[simp↓]
theorem symplecticTransvectionAffineMap_zero (v : M) :
    hω.symplecticTransvectionAffineMap v 0 = (1 : Module.End R M) := by
  ext x
  simp only [symplecticTransvectionAffineMap_apply, LinearEquiv.coe_toLinearMap,
    symplecticTransvection_apply, zero_mul, zero_smul, add_zero, one_apply_eq_self]

/-- Pullback of polynomial functions on endomorphisms along the transvection line: the pullback
`SymmetricAlgebra.affineComap` along this affine map, followed by the identification of polynomial
functions on `R` with polynomials in the parameter. -/
noncomputable def symplecticTransvectionComap (v : M) :
    SymmetricAlgebra R (Module.Dual R (Module.End R M)) →ₐ[R] Polynomial R :=
  let f := hω.symplecticTransvectionAffineMap v
  (SymmetricAlgebra.equivPolynomial.toAlgHom.comp
    (SymmetricAlgebra.map R (Module.Dual.eval R R 1))).comp
      (SymmetricAlgebra.affineComap (f 0) f.linear)

/-- On a linear functional the constant coefficient is its value at the identity,
and the linear coefficient is its value at the transvection generator. -/
@[simp]
theorem symplecticTransvectionComap_ι (v : M) (ℓ : Module.Dual R (Module.End R M)) :
    hω.symplecticTransvectionComap v (SymmetricAlgebra.ι R _ ℓ) =
      Polynomial.C (ℓ ((ω v).smulRight v)) * Polynomial.X + Polynomial.C (ℓ 1) := by
  simp only [symplecticTransvectionComap, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    SymmetricAlgebra.affineComap_ι, map_add, SymmetricAlgebra.map_apply_ι, AlgHom.commutes,
    SymmetricAlgebra.equivPolynomial_ι, Module.Dual.eval_apply, LinearMap.comp_apply,
    symplecticTransvectionAffineMap_linear_apply,
    one_smul, symplecticTransvectionAffineMap_zero, ← Polynomial.C_eq_algebraMap]

/-- Pullback followed by specialization at `r` evaluates at the actual transvection. -/
theorem aeval_comp_symplecticTransvectionComap (v : M) (r : R) :
    (Polynomial.aeval r).comp (hω.symplecticTransvectionComap v) =
      SymmetricAlgebra.lift (Module.Dual.eval R (Module.End R M)
        (hω.symplecticTransvectionAffineMap v r)) := by
  have he : hω.symplecticTransvectionAffineMap v r =
      r • (ω v).smulRight v + (1 : Module.End R M) := by
    simpa only [Pi.add_apply, symplecticTransvectionAffineMap_linear_apply,
      symplecticTransvectionAffineMap_zero] using
        congrFun (hω.symplecticTransvectionAffineMap v).decomp r
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun ℓ ↦ ?_)
  -- Evaluating the equality of linear maps on generators exposes both compositions.
  simp only [LinearMap.comp_apply, ← AlgHom.toLinearMap_eq_coe,
    AlgHom.toLinearMap_apply, AlgHom.comp_apply, symplecticTransvectionComap_ι,
    map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    SymmetricAlgebra.lift_ι_apply, Module.Dual.eval_apply, Algebra.algebraMap_self_apply]
  simp only [he, map_add, map_smul, smul_eq_mul, mul_comm]

end CommRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {ω : LinearMap.BilinForm K V} (hω : ω.IsAlt)

/-- Off the radical a single matrix coefficient recovers the parameter. For
`ω(v,u) = 1`, take `A ↦ -ω(u, Au)`. -/
theorem exists_dual_leftInverse_symplecticTransvectionAffineMap {v : V} (hv : ω v ≠ 0) :
    ∃ ℓ : Module.Dual K (Module.End K V), Function.LeftInverse ℓ
      (hω.symplecticTransvectionAffineMap v) := by
  obtain ⟨u, hu⟩ := LinearMap.range_eq_top.mp (Module.Dual.range_eq_top_of_ne_zero hv) 1
  refine ⟨-((ω u).comp (LinearMap.applyₗ u)), fun r ↦ ?_⟩
  simp [symplecticTransvectionAffineMap_apply, symplecticTransvection_apply, hu,
    hω.self_eq_zero, ← hω.neg_eq v u]

/-- Transvections along a vector outside the radical form a Zariski closed embedded
affine line in the endomorphism space. -/
theorem isClosedEmbedding_symplecticTransvectionAffineMap {v : V} (hv : ω v ≠ 0) :
    @IsClosedEmbedding K (Module.End K V) (modulePolynomialTopology K K)
      (modulePolynomialTopology K (Module.End K V)) (hω.symplecticTransvectionAffineMap v) := by
  obtain ⟨_, h⟩ := hω.exists_dual_leftInverse_symplecticTransvectionAffineMap hv
  exact AffineMap.isClosedEmbedding_modulePolynomialTopology h.injective

/-- Away from the radical the pullback on coordinate rings is surjective. Thus every
polynomial in the parameter comes from a polynomial in the matrix coefficients. -/
theorem symplecticTransvectionComap_surjective {v : V} (hv : ω v ≠ 0) :
    Function.Surjective (hω.symplecticTransvectionComap v) := by
  obtain ⟨ℓ, hℓ⟩ := hω.exists_dual_leftInverse_symplecticTransvectionAffineMap hv
  let f := hω.symplecticTransvectionAffineMap v
  have he : ℓ (f.linear 1) = 1 := by
    rw [f.decomp', Pi.sub_apply, map_sub, hℓ 1, hℓ 0, sub_zero]
  have hf : Function.Surjective f.linear.dualMap := fun φ ↦
    ⟨φ 1 • ℓ, LinearMap.ext_ring (by simp [LinearMap.dualMap_apply', he])⟩
  have hs : Function.Surjective (Module.Dual.eval K K 1) := fun r ↦
    ⟨r • LinearMap.id, by simp⟩
  exact (SymmetricAlgebra.equivPolynomial.surjective.comp
    (SymmetricAlgebra.map_surjective K _ hs)).comp
      (SymmetricAlgebra.affineComap_surjective (f 0) hf)

/-- The cyclic subgroup generated by a transvection with a nonzero parameter is Zariski
dense in the full one-parameter subgroup along the same vector, in characteristic zero. -/
theorem closure_zpowers_symplecticTransvection [CharZero K] (v : V) {r : K} (hr : r ≠ 0) :
    closure[TopologicalSpace.induced (fun g : ω.isometryGroup ↦ (g : V ≃ₗ[K] V).toLinearMap)
      (modulePolynomialTopology K (Module.End K V))]
      (Subgroup.zpowers (hω.symplecticTransvection v r) : Set ω.isometryGroup) =
        Set.range (hω.symplecticTransvection v) := by
  let t := fun n : ℤ ↦ (n : K) * r
  have hi : (Set.range t).Infinite := TauCeti.infinite_range_intCast_mul hr
  let F := fun g : ω.isometryGroup ↦ (g : V ≃ₗ[K] V).toLinearMap
  have hf (s : K) : hω.symplecticTransvectionAffineMap v s = F (hω.symplecticTransvection v s) :=
    hω.symplecticTransvectionAffineMap_apply v s
  have hinj : Function.Injective F := fun _ _ h ↦
    Subtype.ext (LinearEquiv.ext fun x ↦ LinearMap.congr_fun h x)
  have he : F '' (Subgroup.zpowers (hω.symplecticTransvection v r) : Set ω.isometryGroup) =
      hω.symplecticTransvectionAffineMap v '' Set.range t := by
    rw [Subgroup.coe_zpowers, ← Set.range_comp, ← Set.range_comp]
    refine congrArg Set.range (funext fun n ↦ ?_)
    rw [Function.comp_apply, Function.comp_apply, hf, hω.symplecticTransvection_zpow]
  let := modulePolynomialTopology K (Module.End K V)
  ext g
  rw [closure_induced, he, AffineMap.closure_image_modulePolynomialTopology_of_infinite _ hi]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, hinj ((hf s).symm.trans hs)⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, (hf s).trans (congrArg F hs)⟩

end LinearMap.BilinForm.IsAlt
