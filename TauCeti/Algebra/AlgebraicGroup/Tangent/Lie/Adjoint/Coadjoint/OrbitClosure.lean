/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Coadjoint.Points
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.GeometricallyReductive.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Orbit
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.GeometricallyReductive.OrbitClosure

/-!
# The geometric points of the coadjoint nilpotent cone

Let `G = Spec H` be an affine group over a commutative ring `R` whose augmentation cotangent space
is finite projective, with Lie algebra `𝔤`. The coadjoint nilpotent cone
`TauCeti.coadjointNilpotentConeIdeal` is the scheme-theoretic zero fibre of the quotient map
`𝔤* → 𝔤* // G`. Let `K` be a field that is flat over `R`, for example an extension of a field `R`,
such that `G_K` is geometrically reductive. A covector `ψ` with values in `K` lies on the cone if
and only if the closure of its coadjoint orbit contains `0`. This file proves two forms of this
statement. The first uses the kernel of the orbit map, whose zero locus is the orbit closure by
`TauCeti.ComoduleAlgebra.orbitClosure_eq_zeroLocus_ker_orbitAlgHom`. The second is for an
algebraically closed field `K`, and uses the orbit of `ψ` under the group `G(K)`.

The cone is a closed subscheme of `𝔤*`, so it also has points with values in nonreduced algebras.
For a reduced algebra `A`, a covector with values in `A` lies on the cone if and only if all its
geometric points do. This is false if `A` is not reduced.
For example, if `G` is commutative, then the cone is the origin. So a covector whose values are
nilpotent and not all zero is not on the cone, although all its geometric points are `0`.

## Main results

* `TauCeti.mem_coadjointNilpotentConePoints_iff_ker_orbitAlgHom_le` and
  `TauCeti.mem_coadjointNilpotentConePoints_iff_forall_algHom`: a covector lies on the cone if and
  only if the closure of its orbit contains `0`.
* `TauCeti.liftBaseChange_mem_coadjointNilpotentConePoints_iff_forall_isAlgClosed`: over a reduced
  algebra, it suffices to test the geometric points.
* `TauCeti.liftBaseChange_comp_mem_coadjointNilpotentConePoints_of_isNilpotent` and
  `TauCeti.liftBaseChange_mem_coadjointNilpotentConePoints_iff_eq_zero_of_isCocomm`: over a
  nonreduced algebra, it does not suffice.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 1, §2 and Appendix 1.C.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Section VIII.2.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w

attribute [local instance] Derivation.adjointComodule ComoduleAlgebra.symmetricAlgebra

section Field

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {K : Type*} [Field K] [Algebra R K] [Module.Flat R K]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- **The coadjoint nilpotent cone and orbit closures.** Let `G_K` be geometrically reductive. A
covector `ψ` with values in the field `K` lies on the coadjoint nilpotent cone if and only if the
closure of its orbit contains `0`: every polynomial function in the kernel of the orbit map of `ψ`
vanishes at `0`. -/
theorem mem_coadjointNilpotentConePoints_iff_ker_orbitAlgHom_le
    (hH : Bialgebra.IsGeometricallyReductive K (K ⊗[R] H)) {ψ : Module.Dual K (K ⊗[R] 𝔤)} :
    letI := Comodule.baseChange (R := R) (H := H) (M := 𝔤) K
    ψ ∈ coadjointNilpotentConePoints R H K ↔
      RingHom.ker (ComoduleAlgebra.orbitAlgHom (K ⊗[R] H) (SymmetricAlgebra.lift ψ) :
          SymmetricAlgebra K (K ⊗[R] 𝔤) →+* K ⊗[R] H) ≤
        RingHom.ker ((SymmetricAlgebra.algebraMapInv : SymmetricAlgebra K (K ⊗[R] 𝔤) →ₐ[K] K) :
          SymmetricAlgebra K (K ⊗[R] 𝔤) →+* K) := by
  rw [mem_coadjointNilpotentConePoints_iff_le_ker, coadjointNilpotentConeIdeal_def,
    coadjointInvariantPolynomials_def, hH.symmetricAlgebraHilbertIdeal_le_ker_iff_baseChange]

end Field

section GeometricPoints

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Algebra.FiniteType R H] [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {K : Type*} [Field K] [Algebra R K] [Module.Flat R K] [IsAlgClosed K]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- **The geometric points of the coadjoint nilpotent cone.** Let `K` be an algebraically closed
field that is flat over `R`, and let `G = Spec H` be of finite type with `G_K` geometrically
reductive. A covector `ψ` with values in `K` lies on the coadjoint nilpotent cone if and only if `0`
lies in the Zariski closure of its orbit under `G(K)`: every polynomial function that vanishes at
`ψ ∘ Ad(g)` for all `g` in `G(K)` vanishes at `0`. -/
theorem mem_coadjointNilpotentConePoints_iff_forall_algHom
    (hH : Bialgebra.IsGeometricallyReductive K (K ⊗[R] H)) {ψ : Module.Dual K (K ⊗[R] 𝔤)} :
    ψ ∈ coadjointNilpotentConePoints R H K ↔
      ∀ p : SymmetricAlgebra K (K ⊗[R] 𝔤),
        (∀ g : H →ₐ[R] K, SymmetricAlgebra.lift (ψ ∘ₗ Comodule.endOfPoint 𝔤 g) p = 0) →
          SymmetricAlgebra.algebraMapInv p = 0 := by
  rw [mem_coadjointNilpotentConePoints_iff_le_ker, coadjointNilpotentConeIdeal_def,
    coadjointInvariantPolynomials_def, hH.symmetricAlgebraHilbertIdeal_le_ker_iff_forall]

end GeometricPoints

section Reduced

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] {A : Type w} [CommRing A] [Algebra R A]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- **Testing on geometric points.** A covector `ψ` with values in a reduced algebra `A` lies on the
coadjoint nilpotent cone if and only if its image under every homomorphism from `A` to an
algebraically closed field does. -/
theorem liftBaseChange_mem_coadjointNilpotentConePoints_iff_forall_isAlgClosed [IsReduced A]
    {ψ : 𝔤 →ₗ[R] A} :
    LinearMap.liftBaseChange A ψ ∈ coadjointNilpotentConePoints R H A ↔
      ∀ (K : Type w) [Field K] [IsAlgClosed K] [Algebra R K] (f : A →ₐ[R] K),
        LinearMap.liftBaseChange K (f.toLinearMap ∘ₗ ψ) ∈ coadjointNilpotentConePoints R H K := by
  refine ⟨fun h K _ _ _ f ↦ f.liftBaseChange_comp_mem_coadjointNilpotentConePoints h, fun h ↦ ?_⟩
  rw [liftBaseChange_mem_coadjointNilpotentConePoints_iff, coadjointNilpotentConeIdeal_le_iff]
  refine fun p hp hp₀ ↦ (nilpotent_iff_mem_prime.2 fun 𝔭 _ ↦ ?_).eq_zero
  let K := AlgebraicClosure 𝔭.ResidueField
  let f : A →ₐ[R] K := IsScalarTower.toAlgHom R A K
  have hf : SymmetricAlgebra.lift (f.toLinearMap ∘ₗ ψ) = f.comp (SymmetricAlgebra.lift ψ) := by
    ext
    simp
  have h₁ := h K f
  rw [liftBaseChange_mem_coadjointNilpotentConePoints_iff, coadjointNilpotentConeIdeal_le_iff,
    hf] at h₁
  have h₂ : algebraMap A K (SymmetricAlgebra.lift ψ p) = 0 := h₁ p hp hp₀
  rwa [IsScalarTower.algebraMap_apply A 𝔭.ResidueField K, map_eq_zero,
    Ideal.algebraMap_residueField_eq_zero] at h₂

/-- **Nilpotent covectors have trivial geometric points.** If every value of the covector `ψ` is
nilpotent, then the image of `ψ` in every reduced algebra lies on the coadjoint nilpotent cone,
because it is `0`. -/
theorem liftBaseChange_comp_mem_coadjointNilpotentConePoints_of_isNilpotent {ψ : 𝔤 →ₗ[R] A}
    (hψ : ∀ x, IsNilpotent (ψ x)) {B : Type*} [CommRing B] [IsReduced B] [Algebra R B]
    (f : A →ₐ[R] B) :
    LinearMap.liftBaseChange B (f.toLinearMap ∘ₗ ψ) ∈ coadjointNilpotentConePoints R H B := by
  have h : f.toLinearMap ∘ₗ ψ = 0 := LinearMap.ext fun x ↦ ((hψ x).map f).eq_zero
  have h₀ : LinearMap.liftBaseChange B (0 : 𝔤 →ₗ[R] B) = 0 := map_zero _
  exact h ▸ h₀ ▸ zero_mem_coadjointNilpotentConePoints R H B

/-- **The cone is not determined by its geometric points.** If `G` is commutative, then `0` is the
only covector on the coadjoint nilpotent cone, with values in any algebra. In particular, a nonzero
covector with nilpotent values does not lie on the cone, but its geometric points do by
`TauCeti.liftBaseChange_comp_mem_coadjointNilpotentConePoints_of_isNilpotent`. -/
theorem liftBaseChange_mem_coadjointNilpotentConePoints_iff_eq_zero_of_isCocomm
    [Coalgebra.IsCocomm R H] {ψ : 𝔤 →ₗ[R] A} :
    LinearMap.liftBaseChange A ψ ∈ coadjointNilpotentConePoints R H A ↔ ψ = 0 := by
  rw [coadjointNilpotentConePoints_eq_singleton_zero_of_isCocomm, Set.mem_singleton_iff,
    LinearEquiv.map_eq_zero_iff]

end Reduced

end TauCeti
