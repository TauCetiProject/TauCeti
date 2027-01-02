/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Invariant.Defs
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Pairing
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.FixedCocharacter
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.TwistedConj
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points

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
* `TauCeti.MultiplicativeType.forall_mem_cocharacterAut_eq_self_iff_exists`: if moreover `k → L` is
  injective and its image is the ring of invariants of a set `Γ` of automorphisms of `L` over `k`,
  then the homomorphisms `X → ℤ` fixed by `Γ` are those attached to the cocharacters over `k`.
  Special cases are `TauCeti.MultiplicativeType.forall_cocharacterAut_eq_self_iff_exists`, for all
  the automorphisms, and `TauCeti.MultiplicativeType.mem_fixedCocharacters_iff_exists`, for one.
* `TauCeti.MultiplicativeType.ofCocharacter_eq_equiv_pointOfCocharacter`: the values.
* `TauCeti.MultiplicativeType.smul_equiv_pointOfCocharacter`: the Galois action on the values.
* `TauCeti.MultiplicativeType.pointOfFixedCocharacter_eq_pointsHom`: the rational points of a
  cocharacter fixed by an automorphism with fixed ring `k` are the values of a cocharacter over `k`.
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

/-- **Descent of cocharacters.** Let `L` be a domain which contains `k`, let `L ⊗[k] H` be
torsion-free over `L`, and let `Spec H` split over `L`. Let `Γ` be a set of automorphisms of `L`
over `k` which fix only the elements of `k`. A homomorphism `c : X → ℤ` is attached to a cocharacter
over `k` if and only if it is fixed by all the automorphisms in `Γ`. -/
theorem forall_mem_cocharacterAut_eq_self_iff_exists [CommSemiring k] [CommRing L] [IsDomain L]
    [Algebra k L] [CommSemiring H] [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]
    {Γ : Set (L ≃ₐ[k] L)} (hk : Function.Injective (algebraMap k L))
    (hΓ : {x | ∀ σ ∈ Γ, σ x = x} ⊆ Set.range (algebraMap k L))
    (hsplit : SplitsOver k L H) (c : CocharacterGroup k L H) :
    (∀ σ ∈ Γ, cocharacterAut H σ c = c) ↔
      ∃ ν : H →ₐc[k] k[T;T⁻¹], cocharacterOfBialgHom L (ν.baseChangeCocharacter L) = c := by
  obtain ⟨ν, rfl⟩ := cocharacterOfBialgHom_surjective (K := L) hsplit c
  simp only [← cocharacterOfBialgHom_scalarConjCocharacter,
    (cocharacterOfBialgHom_injective hsplit).eq_iff,
    BialgHom.forall_mem_scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter' hk hΓ]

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
  simpa using forall_mem_cocharacterAut_eq_self_iff_exists (Γ := Set.univ) hk
    (fun x hx ↦ Algebra.IsInvariant.isInvariant (G := L ≃ₐ[k] L) x fun σ ↦
      (AlgEquiv.smul_def σ x).trans (hx σ trivial)) hsplit c

/-- **Descent of a cocharacter fixed by one automorphism.** Let `L` be a domain which contains `k`
as the fixed ring of an automorphism `σ` over `k`, let `L ⊗[k] H` be torsion-free over `L`, and let
`Spec H` split over `L`. A homomorphism `c : X → ℤ` is fixed by `σ` if and only if it is attached to
a cocharacter over `k`. -/
theorem mem_fixedCocharacters_iff_exists [CommSemiring k] [CommRing L] [IsDomain L]
    [Algebra k L] [CommSemiring H] [HopfAlgebra k H]
    [Module.IsTorsionFree L (L ⊗[k] H)] {σ : L ≃ₐ[k] L} (hk : Function.Injective (algebraMap k L))
    (hσ : {x | σ x = x} ⊆ Set.range (algebraMap k L))
    (hsplit : SplitsOver k L H) {c : Multiplicative (CocharacterGroup k L H)} :
    c ∈ fixedCocharacters H σ ↔
      ∃ ν : H →ₐc[k] k[T;T⁻¹], cocharacterOfBialgHom L (ν.baseChangeCocharacter L) = c.toAdd := by
  rw [mem_fixedCocharacters_iff]
  simpa using forall_mem_cocharacterAut_eq_self_iff_exists (Γ := {σ}) hk (by simpa using hσ) hsplit
    c.toAdd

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

/-- **The rational points of a fixed cocharacter are the values of a cocharacter over `k`.** Let `L`
be a domain which contains `k` as the fixed ring of an automorphism `σ` over `k`, let `L ⊗[k] H` be
torsion-free over `L`, and let `Spec H` split over `L`. If the cocharacter `ν` over `k` gives the
homomorphism `c : X → ℤ` fixed by `σ`, then the rational point `c(u)` is `ν(u)`, for every unit `u`
of `k`. -/
theorem pointOfFixedCocharacter_eq_pointsHom [CommRing k] [CommRing L] [IsDomain L]
    [Algebra k L] [FaithfulSMul k L] [CommRing H] [HopfAlgebra k H]
    [Module.IsTorsionFree L (L ⊗[k] H)] {σ : L ≃ₐ[k] L}
    (hσ : {x | σ x = x} = Set.range (algebraMap k L))
    (hsplit : SplitsOver k L H) {ν : H →ₐc[k] k[T;T⁻¹]} {c : fixedCocharacters H σ}
    (hν : cocharacterOfBialgHom L (ν.baseChangeCocharacter L) =
      (c : Multiplicative (CocharacterGroup k L H)).toAdd) (u : kˣ) :
    pointOfFixedCocharacter hsplit hσ u c = pointsHom k ν u := by
  refine AlgHom.mapValue_injective (φ := Algebra.ofId k L)
    (FaithfulSMul.algebraMap_injective k L) ?_
  have h := ofCocharacter_eq_equiv_pointOfCocharacter hsplit (ν.baseChangeCocharacter L)
    (Units.map (algebraMap k L : k →* L) u)
  rw [mapValue_pointOfFixedCocharacter, ← ofAdd_toAdd c.val, ← hν]
  refine (GaloisPoints.equiv k H L).injective (h.symm.trans ?_)
  rw [GaloisPoints.ofCocharacter_apply, GaloisPoints.baseChangeEquiv_symm_apply,
    ← baseChangePointsMulEquiv_pointsHom, MulEquiv.symm_apply_apply]
  exact congrArg _ (mapValue_pointsHom (Algebra.ofId k L) ν u).symm

end TauCeti.MultiplicativeType
