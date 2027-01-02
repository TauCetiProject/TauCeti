/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Differential
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Tangent vectors of diagonalizable subgroups

Let `D(X)` be the diagonalizable group with character group `X` over a commutative ring `R`, and let
`D(X) → G` be a homomorphism to an affine group, with coordinate map `π`. The tangent vectors of
`D(X)` at the identity are the additive maps `c : X → R`
(`TauCeti.DiagonalizableGroup.tangentLinearEquiv`), where `c x` is the derivative of the character
`x`. This file studies their images `tangentVector π c` in the Lie algebra of `G`, written as the
dual of the augmentation cotangent space.

These vectors commute, and `tangentVector π c` acts on the adjoint weight space of a character `x`
by the scalar `c x`. When `D(X)` is a closed subgroup, `c` is determined by its vector. If moreover
the spectrum of `R` is connected, a rational point normalizing `D(X)` acts on the characters, and
its adjoint action on the vectors `tangentVector π c` is given by this action. The statements about
adjoint weight spaces and the adjoint action assume that the cotangent space of `G` at the identity
is a finite projective `R`-module. The description of the weight spaces of a representation without
`ℤ`-torsion does not.

Over a domain in which `2 ≠ 0`, suppose that such a point `g` acts on the characters as a reflection
`x ↦ x - β x • α`, and that the weight spaces of `α` and `-α` are spanned by the vectors `x` and `y`
of an `sl₂`-triple `(tangentVector π c, x, y)`. The adjoint action of `g` exchanges the two weight
spaces, so it multiplies `⁅x, y⁆ = tangentVector π c` by a scalar. On the other hand it acts on `c`
through the reflection. Comparing the two at `α` gives the scalar `-1`, and then the comparison at a
character `χ` gives `c χ = β χ`.

## Main definitions

* `BialgHom.tangentVector`: the tangent vector of `G` given by an additive map on
  the characters.

## Main results

* `BialgHom.mem_range_tangentVector_iff`: these vectors form the image of the
  differential of `D(X) → G`.
* `BialgHom.tangentVector_injective`: for a closed subgroup, the vector
  determines the additive map.
* `BialgHom.dualCotangentMap_tangentVector` and
  `BialgHom.tangentVector_mapDomainBialgHom_comp`: naturality in `G` and in `X`.
* `BialgHom.lie_tangentVector` and `BialgHom.lie_cotangentLinearEquiv_tangentVector`: the bracket
  with a vector of an adjoint weight space, in the dual of the cotangent space and for derivations.
* `BialgHom.weightSpace_eq_iInf_eigenspace_differential`: if `X` is free, the weight spaces of
  `D(X)` in a representation without `ℤ`-torsion are the joint eigenspaces of these vectors.
* `BialgHom.mem_adjointWeightSpace_ofAdd_iff`: over a ring without `ℤ`-torsion, if `X` is free
  and the cotangent space of `G` is finite projective, these brackets characterize the adjoint
  weight spaces.
* `BialgHom.ConjugatesBy.basePointsRepresentation_tangentVector`: the adjoint action of a rational
  point that acts on `D(X)` through an endomorphism of the characters.
* `BialgHom.basePointsRepresentation_inv_tangentVector`: the adjoint action of
  the normalizer, over a base ring with connected spectrum.
* `BialgHom.eq_of_isSl2Triple_tangentVector`: a reflection in the normalizer
  determines the semisimple element of an `sl₂`-triple in the weight spaces of `α` and `-α`, over a
  domain in which `2 ≠ 0`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 12.
-/

public section

open Module

namespace BialgHom

open TauCeti TauCeti.DiagonalizableGroup

section Bialgebra

variable {R H X : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [AddCommGroup X]
  (π : H →ₐc[R] MonoidAlgebra R (Multiplicative X))

/-- **The tangent vector of a homomorphism `D(X) → G` with given derivatives of the characters**:
the image in `Lie G` of the tangent vector of `D(X)` that differentiates the character `x` to
`c x`. -/
noncomputable def tangentVector :
    (X →ₗ[ℤ] R) →ₗ[R] Dual R (Bialgebra.CotangentSpace R H) :=
  (Derivation.cotangentLinearEquiv.symm.toLinearMap ∘ₗ derivationComp (B := R) π) ∘ₗ
    (tangentLinearEquiv R X R).symm.toLinearMap

/-- As a derivation, `tangentVector π c` is the differential of `π` at the tangent vector of `D(X)`
given by `c`. -/
@[simp]
theorem cotangentLinearEquiv_tangentVector (c : X →ₗ[ℤ] R) :
    Derivation.cotangentLinearEquiv (B := R) (tangentVector π c) =
      derivationComp (B := R) π ((tangentLinearEquiv R X R).symm c) :=
  -- `tangentVector π c` is by definition `cotangentLinearEquiv.symm` applied to the right side.
  -- `LinearMap.comp_apply` cannot be rewritten here: `derivationComp` and `cotangentLinearEquiv`
  -- use module structures on the derivations that agree only after unfolding.
  LinearEquiv.apply_symm_apply _ _

/-- A vector of `Lie G` is of the form `tangentVector π c` exactly when it is in the image of the
differential of `π`. -/
theorem mem_range_tangentVector_iff {x : Dual R (Bialgebra.CotangentSpace R H)} :
    x ∈ LinearMap.range (tangentVector π) ↔
      ∃ d, derivationComp (B := R) π d = Derivation.cotangentLinearEquiv (B := R) x := by
  simp only [LinearMap.mem_range, (tangentLinearEquiv R X R).symm.surjective.exists,
    ← cotangentLinearEquiv_tangentVector, EmbeddingLike.apply_eq_iff_eq]

/-- For a closed subgroup `D(X)` of `G`, the vector `tangentVector π c` of `Lie G` determines the
additive map `c` of derivatives of the characters. -/
theorem tangentVector_injective (hπ : Function.Surjective π) :
    Function.Injective (tangentVector π) := fun c d h ↦
  (tangentLinearEquiv R X R).symm.injective <| derivationComp_injective_of_surjective π hπ <| by
    rw [← cotangentLinearEquiv_tangentVector, h, cotangentLinearEquiv_tangentVector]

/-- **Naturality in the group.** The differential of a homomorphism `Spec H → Spec H'` sends the
tangent vector of `D(X) → Spec H` given by `c` to that of the composite `D(X) → Spec H'`. -/
@[simp]
theorem dualCotangentMap_tangentVector {H' : Type*} [CommRing H'] [Bialgebra R H']
    (f : H' →ₐc[R] H) (c : X →ₗ[ℤ] R) :
    Derivation.dualCotangentMap f (tangentVector π c) = tangentVector (π.comp f) c := by
  apply (Derivation.cotangentLinearEquiv (R := R) (A := H') (B := R)).injective
  rw [Derivation.cotangentLinearEquiv_dualCotangentMap, cotangentLinearEquiv_tangentVector,
    cotangentLinearEquiv_tangentVector, derivationComp_comp, LinearMap.comp_apply]

/-- **Naturality in the character group.** The tangent vector of a composite `D(Y) → D(X) → G`,
whose first homomorphism is given by `f : X →+ Y`, is obtained by restricting the derivatives of the
characters along `f`. -/
@[simp]
theorem tangentVector_mapDomainBialgHom_comp {Y : Type*} [AddCommGroup Y] (f : X →+ Y)
    (c : Y →ₗ[ℤ] R) :
    tangentVector ((MonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.toMultiplicative f)).comp π) c =
      tangentVector π (c ∘ₗ f.toIntLinearMap) := by
  apply (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).injective
  rw [cotangentLinearEquiv_tangentVector, cotangentLinearEquiv_tangentVector, derivationComp_comp,
    LinearMap.comp_apply]
  congr 1
  rw [LinearEquiv.eq_symm_apply, tangentLinearEquiv_derivationComp_mapDomainBialgHom,
    LinearEquiv.apply_symm_apply]

/-- **Reindexing the characters** of `D(X)` along an isomorphism `e : X ≃+ Y` turns the tangent
vector given by `c` into the one given by `c ∘ e`. This is the case of an isomorphism in
`BialgHom.tangentVector_mapDomainBialgHom_comp`. -/
@[simp]
theorem tangentVector_domCongrBialgEquiv_comp {Y : Type*} [AddCommGroup Y] (e : X ≃+ Y)
    (c : Y →ₗ[ℤ] R) :
    tangentVector ((MonoidAlgebra.domCongrBialgEquiv R R
      (AddEquiv.toMultiplicative e)).toBialgHom.comp π) c =
        tangentVector π (c ∘ₗ e.toIntLinearEquiv.toLinearMap) := by
  have he : (AddEquiv.toMultiplicative e).toMonoidHom =
      AddMonoidHom.toMultiplicative e.toAddMonoidHom := by
    ext
    simp
  have hc : c ∘ₗ e.toAddMonoidHom.toIntLinearMap = c ∘ₗ e.toIntLinearEquiv.toLinearMap := by
    ext
    simp
  rw [MonoidAlgebra.domCongrBialgEquiv_toBialgHom, he, tangentVector_mapDomainBialgHom_comp, hc]

/-- The vectors `tangentVector π c` commute, since `D(X)` is commutative. -/
@[simp]
theorem lie_tangentVector_tangentVector (c d : X →ₗ[ℤ] R) :
    ⁅tangentVector π c, tangentVector π d⁆ = 0 := by
  apply (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).injective
  rw [Derivation.cotangentLinearEquiv_bracket, cotangentLinearEquiv_tangentVector,
    cotangentLinearEquiv_tangentVector, ← derivationComp_bracket, trivial_lie_zero, map_zero,
    map_zero]

/-- **Weight spaces are determined infinitesimally.** Let `D(X)` be a split torus, that is, let `X`
be free, and let `V` be a representation of `G` without `ℤ`-torsion. Then the weight space of a
character `x` of `D(X)` in `V` consists of the vectors on which every `tangentVector π c` acts by
the scalar `c x`. -/
theorem weightSpace_eq_iInf_eigenspace_differential {R H X : Type*} [CommRing R] [CommRing H]
    [Bialgebra R H] [AddCommGroup X] [Module.Free ℤ X] (V : Type*) [AddCommGroup V] [Module R V]
    [Module.IsTorsionFree ℤ V] [Comodule R H V]
    (π : H →ₐc[R] MonoidAlgebra R (Multiplicative X)) (x : X) :
    weightSpace V π.toCoalgHom (.ofAdd x) =
      ⨅ c : X →ₗ[ℤ] R, (Comodule.differential (R := R) (H := H) (M := V)
        (Derivation.cotangentLinearEquiv (B := R) (tangentVector π c))).eigenspace (c x) := by
  classical
  let D (c : X →ₗ[ℤ] R) : Module.End R V := Comodule.differential (R := R) (H := H) (M := V)
    (Derivation.cotangentLinearEquiv (B := R) (tangentVector π c))
  have hle (c : X →ₗ[ℤ] R) (y : Multiplicative X) :
      weightSpace V π.toCoalgHom y ≤ (D c).eigenspace (c y.toAdd) := by
    have hy := weightSpace_le_eigenspace_differential V π ((tangentLinearEquiv R X R).symm c) y
    rwa [← cotangentLinearEquiv_tangentVector, ← ofAdd_toAdd y,
      algEquivSelf_tangentLinearEquiv_symm_single] at hy
  refine le_antisymm (le_iInf fun c ↦ hle c (.ofAdd x)) fun v hv ↦ ?_
  -- The additive maps `X → ℤ` separate the characters, and over `ℤ` the joint eigenspaces of their
  -- tangent vectors are independent.
  have hinj : Function.Injective fun (y : Multiplicative X) (β : X →ₗ[ℤ] ℤ) ↦ β y.toAdd :=
    fun y z h ↦ Multiplicative.toAdd.injective (sub_eq_zero.mp
      ((Module.forall_dual_apply_eq_zero_iff ℤ _).mp fun β ↦ by
        rw [map_sub, sub_eq_zero]; exact congrFun h β))
  have h := iInf_eigenspace_eq_of_iSup_eq_top
    (fun β : X →ₗ[ℤ] ℤ ↦ (D (Algebra.linearMap ℤ R ∘ₗ β)).restrictScalars ℤ)
    (W := fun y ↦ (weightSpace V π.toCoalgHom y).restrictScalars ℤ)
    (fun y ↦ le_iInf fun β w hw ↦ Module.End.mem_eigenspace_iff.mpr <| by
      simpa [Int.cast_smul_eq_zsmul] using
        Module.End.mem_eigenspace_iff.mp (hle (Algebra.linearMap ℤ R ∘ₗ β) y hw))
    (by rw [← Submodule.restrictScalars_iSup,
      (isInternal_weightSpace V π.toCoalgHom).submodule_iSup_eq_top, Submodule.restrictScalars_top])
    hinj (.ofAdd x)
  refine (Submodule.restrictScalars_mem ℤ _ v).mp (h ▸ (Submodule.mem_iInf _).mpr fun β ↦ ?_)
  have hβ : D (Algebra.linearMap ℤ R ∘ₗ β) v = _ :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv _)
  exact Module.End.mem_eigenspace_iff.mpr (by simpa [Int.cast_smul_eq_zsmul] using hβ)

end Bialgebra

section Normalizer

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [AddCommGroup X]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  (π : H →ₐc[R] MonoidAlgebra R (Multiplicative X))

attribute [local instance] Derivation.adjointComodule in
/-- The adjoint action of a rational point `g` on the tangent vectors of `D(X) → G`: it gives the
tangent vectors of `D(X) → G` followed by conjugation by `g`. -/
theorem basePointsRepresentation_tangentVector (g : WithConv (H →ₐ[R] R)) (c : X →ₗ[ℤ] R) :
    Comodule.basePointsRepresentation (H := H) (Dual R (Bialgebra.CotangentSpace R H)) g
        (tangentVector π c) =
      tangentVector (π.comp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom) c := by
  rw [← Derivation.dualCotangentMap_pointConjugationBialgEquiv, dualCotangentMap_tangentVector]

attribute [local instance] Derivation.adjointComodule in
variable {π} in
/-- If a rational point `g` acts on the characters of `D(X)` through `w`, then `Ad(g)` sends the
tangent vector that differentiates `x` to `c x` to the one that differentiates `x` to `c (w x)`. -/
theorem ConjugatesBy.basePointsRepresentation_tangentVector {g : WithConv (H →ₐ[R] R)}
    {w : X →+ X} (h : π.ConjugatesBy g w.toMultiplicative) (c : X →ₗ[ℤ] R) :
    Comodule.basePointsRepresentation (H := H) (Dual R (Bialgebra.CotangentSpace R H)) g
        (tangentVector π c) = tangentVector π (c ∘ₗ w.toIntLinearMap) := by
  rw [BialgHom.basePointsRepresentation_tangentVector,
    conjugatesBy_iff_comp_pointConjugationBialgEquiv.mp h, tangentVector_mapDomainBialgHom_comp]

attribute [local instance] Derivation.adjointComodule in
/-- **The adjoint action of the normalizer of `D(X)` on its Lie algebra.** If `g` is a rational
point of the normalizer, then `g⁻¹` acts on the Lie algebra of `D(X)` through the action of `g` on
the characters. -/
theorem basePointsRepresentation_inv_tangentVector [ConnectedSpace (PrimeSpectrum R)]
    (hπ : Function.Surjective π) (g : normalizerPoints π hπ) (c : X →ₗ[ℤ] R) :
    Comodule.basePointsRepresentation (H := H) (Dual R (Bialgebra.CotangentSpace R H))
        (g : WithConv (H →ₐ[R] R))⁻¹ (tangentVector π c) =
      tangentVector π (c ∘ₗ (AddMonoidHom.toMultiplicative.symm
        (normalizerCharacterHom π hπ g).toMonoidHom).toIntLinearMap) := by
  refine ConjugatesBy.basePointsRepresentation_tangentVector ?_ c
  rw [Equiv.apply_symm_apply]
  simpa only [inv_inv, Subgroup.coe_inv] using conjugatesBy_normalizerCharacterHom hπ g⁻¹

end Normalizer

section Bracket

universe u

variable {R H : Type u} {X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [AddCommGroup X]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  (π : H →ₐc[R] MonoidAlgebra R (Multiplicative X))

/-- `tangentVector π c` acts on the adjoint weight space of the character `x` by the scalar
`c x`. -/
theorem lie_tangentVector (c : X →ₗ[ℤ] R) {x : X} {y : Dual R (Bialgebra.CotangentSpace R H)}
    (hy : y ∈ Derivation.adjointWeightSpace π (.ofAdd x)) :
    ⁅tangentVector π c, y⁆ = c x • y := by
  have h := Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace
    ((tangentLinearEquiv R X R).symm c) hy
  rwa [algEquivSelf_tangentLinearEquiv_symm_single, Derivation.cotangentDualLieEquiv_symm_apply,
    ← cotangentLinearEquiv_tangentVector, LinearEquiv.symm_apply_apply] at h

/-- The formula `lie_tangentVector` for the corresponding derivations: as a derivation,
`tangentVector π c` acts on the adjoint weight space of the character `x` by the scalar `c x`. -/
theorem lie_cotangentLinearEquiv_tangentVector (c : X →ₗ[ℤ] R) {x : X}
    {y : Dual R (Bialgebra.CotangentSpace R H)}
    (hy : y ∈ Derivation.adjointWeightSpace π (.ofAdd x)) :
    ⁅Derivation.cotangentLinearEquiv (B := R) (tangentVector π c),
      Derivation.cotangentLinearEquiv (B := R) y⁆ =
        c x • Derivation.cotangentLinearEquiv (B := R) y := by
  rw [← Derivation.cotangentLinearEquiv_bracket, lie_tangentVector π c hy, map_smul]

/-- **Adjoint weight spaces are determined infinitesimally.** Over a ring without `ℤ`-torsion, let
`D(X)` be a split torus, that is, let `X` be free, and let the cotangent space of `G` be finite and
projective. A vector `y` of `Lie G` has weight `x` under `D(X)` if and only if every
`tangentVector π c` acts on it by the scalar `c x`. -/
theorem mem_adjointWeightSpace_ofAdd_iff {k H X : Type*} [CommRing k]
    [Module.IsTorsionFree ℤ k] [CommRing H] [HopfAlgebra k H]
    [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Module.Projective k (Bialgebra.CotangentSpace k H)] [AddCommGroup X] [Module.Free ℤ X]
    (π : H →ₐc[k] MonoidAlgebra k (Multiplicative X)) {x : X}
    {y : Dual k (Bialgebra.CotangentSpace k H)} :
    y ∈ Derivation.adjointWeightSpace π (.ofAdd x) ↔
      ∀ c : X →ₗ[ℤ] k, ⁅tangentVector π c, y⁆ = c x • y := by
  let _ := Derivation.adjointComodule (R := k) (H := H)
  rw [Derivation.adjointWeightSpace_eq_weightSpace, weightSpace_eq_iInf_eigenspace_differential]
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    differential_adjointComodule_cotangentLinearEquiv, LieAlgebra.ad_apply]

attribute [local instance] Derivation.adjointComodule in
/-- Over a domain in which `2 ≠ 0`, let `D(X)` be a closed subgroup of `G` and let `g` be a rational
point of its normalizer that acts on the characters as the reflection `x ↦ x - β x • α`. Suppose
that `tangentVector π c`, `x` and `y` form an `sl₂`-triple, in which `x` and `y` span the weight
spaces of `α` and `-α`. Then `c χ` is the image of the integer `β χ` in the base ring, for every
character `χ`. -/
theorem eq_of_isSl2Triple_tangentVector {k H : Type u} {X : Type*} [CommRing k] [IsDomain k]
    [NeZero (2 : k)] [CommRing H] [HopfAlgebra k H] [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Module.Projective k (Bialgebra.CotangentSpace k H)]
    [AddCommGroup X] {π : H →ₐc[k] MonoidAlgebra k (Multiplicative X)}
    (hπ : Function.Surjective π) {α : X} {β : X →ₗ[ℤ] ℤ} (hβ : β α = 2)
    {g : normalizerPoints π hπ}
    (hg : ∀ χ : X, normalizerCharacterHom π hπ g (.ofAdd χ) = .ofAdd (χ - β χ • α))
    {c : X →ₗ[ℤ] k} {x y : Dual k (Bialgebra.CotangentSpace k H)}
    (t : IsSl2Triple (tangentVector π c) x y)
    (hx : Derivation.adjointWeightSpace π (.ofAdd α) = k ∙ x)
    (hy : Derivation.adjointWeightSpace π (.ofAdd (-α)) = k ∙ y) :
    c = Algebra.linearMap ℤ k ∘ₗ β := by
  have : NoZeroSMulDivisors k (Dual k (Bialgebra.CotangentSpace k H)) :=
    ⟨fun {a f} h ↦ or_iff_not_imp_left.mpr fun ha ↦ LinearMap.ext fun v ↦ by
      simpa [ha] using LinearMap.congr_fun h v⟩
  have hcα : c α = 2 := t.eq_two_of_lie_h_e_eq_smul
    (lie_tangentVector π c (hx ▸ Submodule.mem_span_singleton_self x))
  have hwα : normalizerCharacterHom π hπ g⁻¹ (.ofAdd α) = .ofAdd (-α) := by
    rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, hg]
    simp [hβ, two_smul]
  have hwα' : normalizerCharacterHom π hπ g⁻¹ (.ofAdd (-α)) = .ofAdd α := by
    rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, hg]
    simp [hβ, two_smul]
  let A := Comodule.basePointsRepresentation (H := H) (Dual k (Bialgebra.CotangentSpace k H))
    ((g⁻¹ : normalizerPoints π hπ) : WithConv (H →ₐ[k] k))
  have hA {χ : Multiplicative X} {z} (hz : z ∈ Derivation.adjointWeightSpace π χ) :
      A z ∈ Derivation.adjointWeightSpace π (normalizerCharacterHom π hπ g⁻¹ χ) := by
    rw [← coe_normalizerAdjointWeightSpaceEquiv_apply π hπ g⁻¹ χ ⟨z, hz⟩]
    exact Subtype.property _
  -- The adjoint action `A` of `g⁻¹` exchanges the spans of `x` and `y`, so it multiplies their
  -- bracket `tangentVector π c` by a scalar.
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (hy ▸ hwα ▸ hA (hx ▸ Submodule.mem_span_singleton_self x))
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp
    (hx ▸ hwα' ▸ hA (hy ▸ Submodule.mem_span_singleton_self y))
  have hAc : A (tangentVector π c) = (-(a * b)) • tangentVector π c := by
    rw [← t.lie_e_f, Derivation.basePointsRepresentation_adjointComodule_bracket, ← ha, ← hb,
      smul_lie, lie_smul, ← lie_skew]
    module
  have hc (χ : X) : c χ - β χ * 2 = -(a * b) * c χ := by
    rw [← map_smul] at hAc
    have h := LinearMap.congr_fun (tangentVector_injective π hπ
      ((basePointsRepresentation_inv_tangentVector π hπ g c).symm.trans hAc)) χ
    simpa [hg, hcα] using h
  have hab : a * b = 1 := by
    have := hc α
    rw [hβ, hcα] at this
    push_cast at this
    refine mul_right_cancel₀ (two_ne_zero (α := k)) ?_
    linear_combination this
  refine LinearMap.ext fun χ ↦ ?_
  have hχ : c χ = β χ := mul_right_cancel₀ (two_ne_zero (α := k)) <| by
    linear_combination hc χ - c χ * hab
  simpa using hχ

end Bracket

end BialgHom
