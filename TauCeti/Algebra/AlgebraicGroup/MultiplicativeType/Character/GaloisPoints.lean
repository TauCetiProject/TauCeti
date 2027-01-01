/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Invariant.Defs
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Pairing
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.TwistedConj
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.ScalarConjugation

/-!
# The Galois action and the values of the cocharacters of a split group

Let `T = Spec H` be an affine group over `k`, let `L` be a `k`-algebra with connected spectrum and
let `X` be the group of characters of `T` over `L`. The map
`TauCeti.MultiplicativeType.cocharacterOfBialgHom` attaches to a cocharacter of `T_L`, that is, to a
morphism of bialgebras `ν : L ⊗[k] H → L[T, T⁻¹]`, a homomorphism `λ : X → ℤ`. This file proves that
the map is equivariant for the automorphisms of `L` over `k`.

Now let `L` be a domain such that `L ⊗[k] H` is torsion-free over `L` and `T` splits over `L`. Then
`ν ↦ λ` is a bijection (`TauCeti.MultiplicativeType.cocharacterOfBialgHomEquiv`), and `ν` and `λ`
give the same points `ν(u) = λ(u)` of `T(L)`, for `u ∈ Lˣ`.

## Main results

* `TauCeti.MultiplicativeType.cocharacterOfBialgHom_scalarConjCocharacter`: equivariance.
* `TauCeti.MultiplicativeType.forall_cocharacterAut_eq_self_iff_exists`: if moreover `k → L` is
  injective and its image is the ring of invariants of the automorphisms of `L` over `k`, then the
  homomorphisms `X → ℤ` fixed by these automorphisms are those attached to the cocharacters over
  `k`.
* `TauCeti.MultiplicativeType.ofCocharacter_eq_equiv_pointOfCocharacter`: the values.
* `TauCeti.MultiplicativeType.smul_equiv_pointOfCocharacter`: the Galois action on the values.
-/

public section

open LaurentPolynomial TauCeti.Cocharacter
open scoped TensorProduct

namespace TauCeti.MultiplicativeType

variable {k L H : Type*}

/-- **Equivariance for the Galois action.** The homomorphism `X → ℤ` attached
to the conjugate `σ ν` is the image under `σ` of the one attached to `ν`. -/
@[simp]
theorem cocharacterOfBialgHom_scalarConjCocharacter [CommSemiring k] [CommRing L]
    [ConnectedSpace (PrimeSpectrum L)] [Algebra k L] [CommSemiring H] [HopfAlgebra k H]
    (σ : L ≃ₐ[k] L) (ν : L ⊗[k] H →ₐc[L] L[T;T⁻¹]) :
    cocharacterOfBialgHom L (ν.scalarConjCocharacter σ) =
      cocharacterAut H σ (cocharacterOfBialgHom L ν) := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
  obtain ⟨χ, rfl⟩ := MulAction.surjective σ χ
  have h := apply_groupLikeScalarTowerHom L ν χ
  rw [GroupLike.groupLikeScalarTowerHom_self] at h
  rw [cocharacterOfBialgHom_apply_eq_iff, cocharacterAut_apply_ofMul, inv_smul_smul,
    GroupLike.groupLikeScalarTowerHom_self]
  rw [ScalarAut.val_smul, BialgHom.scalarConjCocharacter_smul, h]
  -- `T n` is by definition the monomial `single n 1`
  exact (AddMonoidAlgebra.mapRingEquiv_single ..).trans (congrArg _ (map_one σ))

/-- **Galois descent of cocharacters.** Let `L` be a domain which contains `k` as the ring of
invariants of its automorphisms over `k`, let `L ⊗[k] H` be torsion-free over `L`, and let `Spec H`
split over `L`. A homomorphism `c : X → ℤ` is attached to a cocharacter over `k` if and only if it
is fixed by all the automorphisms. -/
theorem forall_cocharacterAut_eq_self_iff_exists [CommSemiring k] [CommRing L] [IsDomain L]
    [Algebra k L] [Algebra.IsInvariant k L (L ≃ₐ[k] L)] [CommSemiring H] [HopfAlgebra k H]
    [Module.IsTorsionFree L (L ⊗[k] H)] (hk : Function.Injective (algebraMap k L))
    (hsplit : SplitsOver k L H) (c : CocharacterGroup k L H) :
    (∀ σ : L ≃ₐ[k] L, cocharacterAut H σ c = c) ↔
      ∃ ν : H →ₐc[k] k[T;T⁻¹], cocharacterOfBialgHom L (ν.baseChangeCocharacter L) = c := by
  obtain ⟨ν, rfl⟩ := cocharacterOfBialgHom_surjective (K := L) hsplit c
  simp only [← cocharacterOfBialgHom_scalarConjCocharacter,
    (cocharacterOfBialgHom_injective hsplit).eq_iff,
    BialgHom.forall_scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter hk]

/-- **The values of a cocharacter in the two descriptions.** If `Spec H` splits over `L`, the point
`ν(u)` of the cocharacter `ν` of `T_L` is the point `λ(u)` of the homomorphism `λ : X → ℤ` attached
to `ν`. -/
theorem ofCocharacter_eq_equiv_pointOfCocharacter [CommRing k] [CommRing L] [IsDomain L]
    [Algebra k L] [CommRing H] [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]
    (hsplit : SplitsOver k L H) (ν : L ⊗[k] H →ₐc[L] L[T;T⁻¹]) (u : Lˣ) :
    GaloisPoints.ofCocharacter ν u = GaloisPoints.equiv k H L
      (pointOfCocharacter hsplit u (.ofAdd (cocharacterOfBialgHom L ν))) := by
  apply (GaloisPoints.baseChangeEquiv k L H).injective
  refine WithConv.ofConv_injective (AlgHom.ext_of_span_groupLike hsplit fun χ ↦ ?_)
  have h := apply_groupLikeScalarTowerHom L ν χ
  rw [GroupLike.groupLikeScalarTowerHom_self] at h
  simp [GaloisPoints.ofCocharacter_apply, pointsHom_apply, h,
    AlgHom.baseChangePointsMulEquiv_apply_ofConv, GaloisPoints.baseChangeEquiv_apply]

/-- The Galois action on the point `λ(u)` of a cocharacter `λ : X → ℤ`: `σ(λ(u)) = (σ λ)(σ u)`. -/
@[simp]
theorem smul_equiv_pointOfCocharacter [CommRing k] [CommRing L] [IsDomain L]
    [Algebra k L] [CommRing H] [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]
    (hsplit : SplitsOver k L H) (σ : L ≃ₐ[k] L) (u : Lˣ) (l : CocharacterGroup k L H) :
    σ • GaloisPoints.equiv k H L (pointOfCocharacter hsplit u (.ofAdd l)) =
      GaloisPoints.equiv k H L (pointOfCocharacter hsplit (Units.map (σ : L →* L) u)
        (.ofAdd (cocharacterAut H σ l))) :=
  (GaloisPoints.smul_equiv σ _).trans (congrArg _ (mapValue_pointOfCocharacter hsplit σ u l))

end TauCeti.MultiplicativeType
