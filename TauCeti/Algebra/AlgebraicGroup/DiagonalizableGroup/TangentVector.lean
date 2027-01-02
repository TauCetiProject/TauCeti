/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Regular
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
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
weight spaces and the adjoint action assume that the cotangent space of `G` at the identity is a
finite projective `R`-module.

Over a domain in which `2 ≠ 0`, suppose that such a point `g` acts on the characters as a reflection
`x ↦ x - β x • α`, and that the weight spaces of `α` and `-α` are spanned by the vectors `x` and `y`
of an `sl₂`-triple `(tangentVector π c, x, y)`. The adjoint action of `g` exchanges the two weight
spaces, so it multiplies `⁅x, y⁆ = tangentVector π c` by a scalar. On the other hand it acts on `c`
through the reflection. Comparing the two at `α` gives the scalar `-1`, and then the comparison at a
character `χ` gives `c χ = β χ`.

Let `R` be a domain whose additive group is divisible, for example a field of characteristic zero,
and suppose that `X` is torsion-free; for finitely generated `X` this says that `D(X)` is a torus.
Then the additive maps `X → R` separate the elements of `X`, so the weight spaces of a torsion-free
representation are joint eigenspaces of the tangent vectors. If the coordinate ring of `G` is a
torsion-free `R`-module, it follows that a homomorphism `D(X) → G` is determined by its tangent
vectors. Hence a rational point of `G` acts on `D(X)` through an endomorphism `w` of `X` exactly
when its adjoint action carries `tangentVector π c` to `tangentVector π (c ∘ w)`. Here no point is
assumed to normalize `D(X)`.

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
* `BialgHom.lie_tangentVector`: the bracket with a vector of an adjoint weight
  space.
* `BialgHom.mem_adjointWeightSpace_ofAdd_iff`: over a domain of characteristic zero, if `X` is
  free and the cotangent space of `G` is finite projective, these brackets characterize the
  adjoint weight spaces.
* `BialgHom.ConjugatesBy.basePointsRepresentation_tangentVector`: the adjoint action of a rational
  point that acts on `D(X)` through an endomorphism of `X`.
* `BialgHom.basePointsRepresentation_inv_tangentVector`: the adjoint action of
  the normalizer, over a base ring with connected spectrum.
* `BialgHom.eq_of_isSl2Triple_tangentVector`: a reflection in the normalizer
  determines the semisimple element of an `sl₂`-triple in the weight spaces of `α` and `-α`, over a
  domain in which `2 ≠ 0`.
* `BialgHom.eq_of_tangentVector_eq`: a homomorphism from a torus is determined by its tangent
  vectors, over a domain with divisible additive group.
* `BialgHom.conjugatesBy_iff_basePointsRepresentation_tangentVector`: the action of a rational point
  on a torus in terms of its adjoint action on the tangent vectors, over such a domain.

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

end Bialgebra

section Normalizer

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [AddCommGroup X]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  (π : H →ₐc[R] MonoidAlgebra R (Multiplicative X))

attribute [local instance] Derivation.adjointComodule in
variable {π} in
/-- **The adjoint action of a point that acts on `D(X)`.** If a rational point `n` of `G` acts on
`D(X)` through the endomorphism `w` of `X`, then its adjoint action carries the tangent vector of
`c` to that of `c ∘ w`. -/
theorem ConjugatesBy.basePointsRepresentation_tangentVector {n : WithConv (H →ₐ[R] R)} {w : X →+ X}
    (h : π.ConjugatesBy n w.toMultiplicative) (c : X →ₗ[ℤ] R) :
    Comodule.basePointsRepresentation (H := H) (Dual R (Bialgebra.CotangentSpace R H)) n
      (tangentVector π c) = tangentVector π (c ∘ₗ w.toIntLinearMap) := by
  rw [← Derivation.dualCotangentMap_pointConjugationBialgEquiv, dualCotangentMap_tangentVector,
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
  have h := conjugatesBy_normalizerCharacterHom hπ g⁻¹
  rw [inv_inv, Subgroup.coe_inv] at h
  exact ConjugatesBy.basePointsRepresentation_tangentVector (by simpa using h) c

end Normalizer

section Torus

variable {k H X : Type*} [CommRing k] [IsDomain k] [IsDivisibleBy k ℤ] [CommRing H]
  [AddCommGroup X] [Module.IsTorsionFree ℤ X]

/-- **A homomorphism from a torus is determined by its tangent vectors**, over a domain `k` whose
additive group is divisible, for example a field of characteristic zero. The coordinate ring `H` of
the target is assumed to be a torsion-free `k`-module. The character group `X` has to be
torsion-free: a finite group `D(X)` has no nonzero tangent vectors. -/
theorem eq_of_tangentVector_eq [Bialgebra k H] [Module.IsTorsionFree k H]
    {π π' : H →ₐc[k] MonoidAlgebra k (Multiplicative X)}
    (h : tangentVector π = tangentVector π') : π = π' := by
  have hd (d) : derivationComp (B := k) π d = derivationComp π' d := by
    obtain ⟨c, rfl⟩ := (tangentLinearEquiv k X k).symm.surjective d
    simpa only [cotangentLinearEquiv_tangentVector] using
      congrArg (Derivation.cotangentLinearEquiv (B := k)) (LinearMap.congr_fun h c)
  have hX := injective_algEquivSelf_apply_single k X
  have hπ : π.toCoalgHom = π'.toCoalgHom := eq_of_forall_weightSpace_self_eq fun x ↦ by
    rw [weightSpace_eq_iInf_eigenspace_differential H π hX,
      weightSpace_eq_iInf_eigenspace_differential H π' hX]
    simp only [hd]
  exact BialgHom.ext fun h ↦ DFunLike.congr_fun hπ h

attribute [local instance] Derivation.adjointComodule in
/-- **The action of a rational point on a torus is determined by its adjoint action.** Let the base
be a domain whose additive group is divisible, for example a field of characteristic zero. A point
`n` of `G` acts on the torus `D(X)` through the endomorphism `w` of `X` exactly when the adjoint
action of `n` carries the tangent vector of `c` to that of `c ∘ w`, for every additive map `c`. -/
theorem conjugatesBy_iff_basePointsRepresentation_tangentVector [HopfAlgebra k H]
    [Module.IsTorsionFree k H] [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Module.Projective k (Bialgebra.CotangentSpace k H)]
    {π : H →ₐc[k] MonoidAlgebra k (Multiplicative X)} {n : WithConv (H →ₐ[k] k)} {w : X →+ X} :
    π.ConjugatesBy n w.toMultiplicative ↔ ∀ c : X →ₗ[ℤ] k,
      Comodule.basePointsRepresentation (H := H) (Dual k (Bialgebra.CotangentSpace k H)) n
        (tangentVector π c) = tangentVector π (c ∘ₗ w.toIntLinearMap) := by
  refine ⟨fun h c ↦ h.basePointsRepresentation_tangentVector c, fun h ↦ ?_⟩
  refine conjugatesBy_iff_comp_pointConjugationBialgEquiv.mpr <|
    eq_of_tangentVector_eq <| LinearMap.ext fun c ↦ ?_
  rw [← dualCotangentMap_tangentVector, tangentVector_mapDomainBialgHom_comp, ← h,
    Derivation.dualCotangentMap_pointConjugationBialgEquiv]

end Torus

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

/-- **Adjoint weight spaces are determined infinitesimally.** Over a domain of characteristic zero,
let `D(X)` be a split torus, that is, let `X` be free, and let the cotangent space of `G` be finite
and projective. A vector `y` of `Lie G` has weight `x` under `D(X)` if and only if every
`tangentVector π c` acts on it by the scalar `c x`. -/
theorem mem_adjointWeightSpace_ofAdd_iff {k H : Type u} {X : Type*} [CommRing k] [IsDomain k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Module.Projective k (Bialgebra.CotangentSpace k H)] [AddCommGroup X] [Module.Free ℤ X]
    (π : H →ₐc[k] MonoidAlgebra k (Multiplicative X)) {x : X}
    {y : Dual k (Bialgebra.CotangentSpace k H)} :
    y ∈ Derivation.adjointWeightSpace π (.ofAdd x) ↔
      ∀ c : X →ₗ[ℤ] k, ⁅tangentVector π c, y⁆ = c x • y := by
  classical
  have hinj : Function.Injective fun (x : X) (c : X →ₗ[ℤ] k) ↦ c x := fun x x' h ↦ by
    refine (Module.Free.chooseBasis ℤ X).ext_elem fun i ↦ ?_
    simpa using congrFun h
      (Algebra.linearMap ℤ k ∘ₗ (Module.Free.chooseBasis ℤ X).coord i)
  have h := iInf_eigenspace_eq_of_iSup_eq_top
    (fun c : X →ₗ[ℤ] k ↦ LieAlgebra.ad k _ (tangentVector π c))
    (W := fun x ↦ Derivation.adjointWeightSpace π (.ofAdd x)) (g := fun x c ↦ c x)
    (fun x y hy ↦ by simpa [Submodule.mem_iInf] using fun c ↦ lie_tangentVector π c hy)
    (Derivation.isInternal_adjointWeightSpace π).submodule_iSup_eq_top hinj x
  rw [← h]
  simp [Submodule.mem_iInf]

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
