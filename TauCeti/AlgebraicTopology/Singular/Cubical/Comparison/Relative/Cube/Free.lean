/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Cube.Generator
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# The cubical homology of the cube pair is free on the fundamental cycle

Let `k` be a ring, not necessarily commutative, in any universe. The class of the identity cube
`[Iᵐ⁺¹]` (`TauCeti.cubeBoundaryPairCycle`) generates the relative normalized cubical homology of
the cube pair `(Iᵐ⁺¹, ∂Iᵐ⁺¹)` freely: `a ↦ a • [Iᵐ⁺¹]` is an isomorphism
`k ≃ₗ[k] Hₘ₊₁(Iᵐ⁺¹, ∂Iᵐ⁺¹; k)` (`TauCeti.cubicalHomologyCubeBoundaryPairEquiv`). This is what makes
the identity cube a fundamental chain of the cube relative to its boundary, for every choice of
coefficients. Indeed, read in relative singular homology `≅ k`, the class `[Iᵐ⁺¹]` is the sign
`(-1) ^ (m (m + 1) / 2)`
(`TauCeti.singularHomologyCubeBoundaryPairIso_hom_cubeBoundaryPairCycle`), a unit of `k`.

Since the cube is contractible, the connecting morphism `Hₙ₊₂(Iⁿ⁺², ∂Iⁿ⁺²) ⟶ Hₙ₊₁(∂Iⁿ⁺²)` is an
isomorphism, and it sends `[Iⁿ⁺²]` to the class of `TauCeti.cubeBoundaryCycle`. So the class of this
cycle generates `Hₙ₊₁(∂Iⁿ⁺²; k) ≅ k` freely (`TauCeti.cubicalHomologyCubeBoundaryEquiv`): the
boundary of the fundamental chain of the cube is a fundamental cycle of its boundary, the sphere
`∂Iⁿ⁺²`.

## Main declarations

* `TauCeti.bijective_smul_homologyπ_cubeBoundaryPairCycle`,
  `TauCeti.cubicalHomologyCubeBoundaryPairEquiv`: the isomorphism
  `k ≃ₗ[k] Hₘ₊₁(Iᵐ⁺¹, ∂Iᵐ⁺¹; k)`, `a ↦ a • [Iᵐ⁺¹]`, of relative cubical homology.
* `TauCeti.bijective_smul_homologyπ_cubeBoundaryCycle`,
  `TauCeti.cubicalHomologyCubeBoundaryEquiv`: the isomorphism `k ≃ₗ[k] Hₙ₊₁(∂Iⁿ⁺²; k)`,
  `a ↦ a • [∂Iⁿ⁺²]`, of cubical homology.
* `TauCeti.projective_cubicalHomology_cubeBoundaryPair`: the relative cubical homology of the cube
  pair is projective in every degree.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapters II and VII.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 2.1.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti

variable (k : Type u) [Ring k]

/-- **The fundamental cycle generates the relative cubical homology of the cube pair**, over every
ring `k` and in every dimension `m + 1 ≥ 1`: `a ↦ a • [Iᵐ⁺¹]` is bijective onto
`Hₘ₊₁(Iᵐ⁺¹, ∂Iᵐ⁺¹; k)`, where `[Iᵐ⁺¹]` is the class of the fundamental cycle
`TauCeti.cubeBoundaryPairCycle`. -/
theorem bijective_smul_homologyπ_cubeBoundaryPairCycle (m : ℕ) :
    Function.Bijective fun a : k ↦ a • ((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex
      k).homologyπ (m + 1) (cubeBoundaryPairCycle k m) := by
  let e : ((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex k).homology (m + 1) ≃ₗ[k] k :=
    ((TopPair.singularCubicalHomologyIso k _ (m + 1)).symm ≪≫
      singularHomologyCubeBoundaryPairIso (ModuleCat.of k k) (m + 1)).toLinearEquiv
  -- In relative singular homology `≅ k` the class is a sign.
  refine e.bijective_smul_of_isUnit_apply ?_
  have he : e (((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex k).homologyπ (m + 1)
      (cubeBoundaryPairCycle k m)) = (-1 : k) ^ (m * (m + 1) / 2) := by
    unfold e
    rw [Iso.toLinearEquiv_apply, Iso.trans_hom, Iso.symm_hom, ModuleCat.comp_apply]
    exact singularHomologyCubeBoundaryPairIso_hom_cubeBoundaryPairCycle k m
  rw [he]
  exact isUnit_one.neg.pow _

/-- The fundamental cycle generates the relative cubical homology of the cube pair, stated for the
linear map `a ↦ a • [Iᵐ⁺¹]`. -/
theorem bijective_toSpanSingleton_homologyπ_cubeBoundaryPairCycle (m : ℕ) :
    Function.Bijective (LinearMap.toSpanSingleton k _
      (((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex k).homologyπ (m + 1)
        (cubeBoundaryPairCycle k m))) := by
  convert bijective_smul_homologyπ_cubeBoundaryPairCycle k m using 1
  funext a
  exact LinearMap.toSpanSingleton_apply ..

/-- **The relative cubical homology of the cube pair is free on the fundamental cycle**: the
isomorphism `k ≃ₗ[k] Hₘ₊₁(Iᵐ⁺¹, ∂Iᵐ⁺¹; k)` of relative normalized cubical homology sending `a` to
`a • [Iᵐ⁺¹]` (`TauCeti.cubicalHomologyCubeBoundaryPairEquiv_apply`), for every ring `k`. -/
def cubicalHomologyCubeBoundaryPairEquiv (m : ℕ) :
    k ≃ₗ[k] ((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex k).homology (m + 1) :=
  LinearEquiv.ofBijective _ (bijective_toSpanSingleton_homologyπ_cubeBoundaryPairCycle k m)

@[simp]
theorem cubicalHomologyCubeBoundaryPairEquiv_apply (m : ℕ) (a : k) :
    cubicalHomologyCubeBoundaryPairEquiv k m a =
      a • ((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex k).homologyπ (m + 1)
        (cubeBoundaryPairCycle k m) := by
  rw [cubicalHomologyCubeBoundaryPairEquiv, LinearEquiv.ofBijective_apply,
    LinearMap.toSpanSingleton_apply]

/-! ### The fundamental cycle of the boundary generates -/

/-- **The fundamental cycle of the boundary of the cube generates its homology.** Over every ring
`k`, `a ↦ a • [∂Iⁿ⁺²]` is bijective onto `Hₙ₊₁(∂Iⁿ⁺²; k)`, where `[∂Iⁿ⁺²]` is the class of
`TauCeti.cubeBoundaryCycle`. -/
theorem bijective_smul_homologyπ_cubeBoundaryCycle (n : ℕ) :
    Function.Bijective fun a : k ↦ a • ((normalizedCubicalChainComplex k).obj
      (cubeBoundaryPair.{u} (n + 2)).snd).homologyπ (n + 1) (cubeBoundaryCycle k (n + 1)) := by
  -- The connecting morphism is an isomorphism, since the cube is contractible, and it carries
  -- `a • [Iⁿ⁺²]` to `a • [∂Iⁿ⁺²]`.
  let δ := (cubeBoundaryPair.{u} (n + 2)).cubicalHomologyδ k (n + 2) (n + 1)
  have key (a : k) : a • ((normalizedCubicalChainComplex k).obj
      (cubeBoundaryPair.{u} (n + 2)).snd).homologyπ (n + 1) (cubeBoundaryCycle k (n + 1)) =
      δ.hom (a • ((cubeBoundaryPair.{u} (n + 2)).cubicalChainComplex k).homologyπ (n + 2)
        (cubeBoundaryPairCycle k (n + 1))) := by
    rw [map_smul, cubicalHomologyδ_homologyπ_cubeBoundaryPairCycle]
  rw [funext key]
  exact (ConcreteCategory.bijective_of_isIso δ).comp
    (bijective_smul_homologyπ_cubeBoundaryPairCycle k (n + 1))

/-- **The homology of the boundary of the cube is free on its fundamental cycle**: the isomorphism
`k ≃ₗ[k] Hₙ₊₁(∂Iⁿ⁺²; k)` of normalized cubical homology sending `a` to `a • [∂Iⁿ⁺²]`
(`TauCeti.cubicalHomologyCubeBoundaryEquiv_apply`), for every ring `k`. -/
def cubicalHomologyCubeBoundaryEquiv (n : ℕ) :
    k ≃ₗ[k] ((normalizedCubicalChainComplex k).obj
      (_root_.TopCat.of ↥(ULift.down.{u} ⁻¹' Cube.boundary (Fin (n + 2))))).homology (n + 1) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _
    (((normalizedCubicalChainComplex k).obj (cubeBoundaryPair.{u} (n + 2)).snd).homologyπ (n + 1)
      (cubeBoundaryCycle k (n + 1))))
    (by
      convert bijective_smul_homologyπ_cubeBoundaryCycle k n using 1
      funext a
      exact LinearMap.toSpanSingleton_apply ..)

@[simp]
theorem cubicalHomologyCubeBoundaryEquiv_apply (n : ℕ) (a : k) :
    cubicalHomologyCubeBoundaryEquiv k n a =
      a • ((normalizedCubicalChainComplex k).obj (cubeBoundaryPair.{u} (n + 2)).snd).homologyπ
        (n + 1) (cubeBoundaryCycle k (n + 1)) := by
  rw [cubicalHomologyCubeBoundaryEquiv, LinearEquiv.ofBijective_apply,
    LinearMap.toSpanSingleton_apply]

/-- The relative cubical homology modules of the cube pair are projective in every degree: free of
rank one in the dimension of the cube (`TauCeti.cubicalHomologyCubeBoundaryPairEquiv`), and zero in
every other degree (`TauCeti.isZero_cubicalHomology_cubeBoundaryPair_of_ne`). -/
instance projective_cubicalHomology_cubeBoundaryPair (m j : ℕ) :
    Module.Projective k (((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex k).homology j) := by
  by_cases hj : j = m + 1
  · subst hj
    exact .of_equiv (cubicalHomologyCubeBoundaryPairEquiv k m)
  · have := ModuleCat.subsingleton_of_isZero (isZero_cubicalHomology_cubeBoundaryPair_of_ne k hj)
    exact .of_free

end TauCeti
