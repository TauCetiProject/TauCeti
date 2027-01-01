/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Coroot
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.CoweightCocharacter
public import TauCeti.LinearAlgebra.RootSystem.Base.CartanDifferential
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map

/-!
# Tangent vectors in the span of the simple coroots

Let `P` be a root pairing over `ℤ` with weight lattice `M` and base `b`, and let `T = D(M)` be the
diagonalizable group over `R` with character group `M`. The differential of the cocharacter `αᵢ^∨`
is a map from the Lie algebra of `𝔾ₘ`, with values in an `R`-algebra `B`, to the Lie algebra of `T`.
A family `c` of elements of `B`, indexed by the simple roots, gives the element
`H = ∑ᵢ cᵢ ⊗ αᵢ^∨` of `Lie(T) ⊗ B`. The differential of a character `χ` takes the value
`dχ(H) = ∑ᵢ ⟨χ, αᵢ^∨⟩ cᵢ` on it, which is `RootPairing.Base.cartanDifferential`.

## Main definitions

* `RootPairing.Base.corootTangent`: the tangent vector `H = ∑ᵢ cᵢ ⊗ αᵢ^∨` of `D(M)`, as a linear
  function of `c`.

## Main results

* `RootPairing.Base.algEquivSelf_corootTangent_single`: the value `dχ(H)`.
* `RootPairing.Base.algEquivSelf_corootTangent_smul_single`: the value `dχ(f H) = dχ(H) f` for `H`
  with coefficients in a ring acting on `B`.
* `RootPairing.Base.derivationComp_corootTangent`: the image of `H` under a homomorphism `D(M) → G`,
  as a sum of images of tangent vectors of `𝔾ₘ` under the coroots.
* `TauCeti.SplitMaximalTorus.derivationComp_corootTangent`: for a split maximal torus `T` of `G`
  this image is the combination `∑ᵢ cᵢ Hᵢ` of the coroot vectors `Hᵢ`.
-/

public section

open TauCeti Multiplicative

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  (R : Type*) [CommRing R] {B : Type*} [CommRing B] [Algebra R B]

/-- **The tangent vectors in the span of the simple coroots.** For a family `c` of elements of `B`,
the tangent vector `∑ᵢ cᵢ ⊗ αᵢ^∨` of the diagonalizable group `D(M)` over `R`, with values in `B`:
the sum of the images of the tangent vectors `cᵢ` of `𝔾ₘ` under the differentials of the simple
coroots `αᵢ^∨`. -/
noncomputable def corootTangent (b : P.Base) : (b.support → B) →ₗ[B]
    Derivation R (MonoidAlgebra R (Multiplicative M))
      (Bialgebra.CounitAlgebra R (MonoidAlgebra R (Multiplicative M)) B) :=
  ∑ i : b.support, (derivationCompLieHom ((BialgHom.id R _).cocharacter
    (P.coweightCocharacter (P.coroot i)))).toLinearMap ∘ₗ
      MultiplicativeGroup.tangentLinearEquiv.symm.toLinearMap ∘ₗ LinearMap.proj i

variable (b : P.Base) (c : b.support → B)

/-- The defining formula `H = ∑ᵢ cᵢ ⊗ αᵢ^∨`. -/
theorem corootTangent_apply :
    b.corootTangent R c = ∑ i : b.support, derivationComp ((BialgHom.id R _).cocharacter
      (P.coweightCocharacter (P.coroot i)))
        (MultiplicativeGroup.tangentLinearEquiv.symm (c i)) := by
  simp [corootTangent]

/-- **The differential of a character `χ` at `H`** is `dχ(H) = ∑ᵢ ⟨χ, αᵢ^∨⟩ cᵢ`. -/
@[simp↓]
theorem algEquivSelf_corootTangent_single (χ : Multiplicative M) :
    Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R (Multiplicative M)) B
      (b.corootTangent R c (MonoidAlgebra.single χ 1)) = b.cartanDifferential c χ.toAdd := by
  rw [corootTangent_apply, cartanDifferential_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_sum, algEquivSelf_derivationComp_apply,
    BialgHom.coe_toAlgHom, BialgHom.cocharacter_id_single, coweightCocharacter_apply, toAdd_ofAdd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← LaurentPolynomial.T, MultiplicativeGroup.tangentLinearEquiv_symm_apply_T]
  simp

/-- Let `H = ∑ᵢ cᵢ ⊗ αᵢ^∨` have coefficients in a ring `S` which acts on `B`, and let `f` be an
element of `B`. The tangent vector `f H = ∑ᵢ cᵢ f ⊗ αᵢ^∨` has values in `B`, and the differential of
a character `χ` at it is `dχ(f H) = dχ(H) f`. -/
theorem algEquivSelf_corootTangent_smul_single {S : Type*} [Ring S] [Module S B]
    (c : b.support → S) (f : B) (χ : Multiplicative M) :
    Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R (Multiplicative M)) B
      (b.corootTangent R (fun i ↦ c i • f) (MonoidAlgebra.single χ 1)) =
        b.cartanDifferential c χ.toAdd • f := by
  rw [algEquivSelf_corootTangent_single, cartanDifferential_smul_right]

/-- **The image of `H` under a homomorphism `D(M) → G`** presented by `π` is the sum of the images
of the tangent vectors `cᵢ` of `𝔾ₘ` under the coroots `𝔾ₘ → D(M) → G`. -/
theorem derivationComp_corootTangent {A : Type*} [CommRing A] [Bialgebra R A]
    (π : A →ₐc[R] MonoidAlgebra R (Multiplicative M)) :
    derivationComp π (b.corootTangent R c) = ∑ i : b.support, derivationComp
      (π.cocharacter (P.coweightCocharacter (P.coroot i)))
        (MultiplicativeGroup.tangentLinearEquiv.symm (c i)) := by
  rw [corootTangent_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← LinearMap.comp_apply, ← derivationComp_comp, BialgHom.cocharacter_id_comp]

end RootPairing.Base

/-- **The image of `H` in the Lie algebra of a group with split maximal torus `T`** is the
combination `∑ᵢ cᵢ Hᵢ` of the coroot vectors `Hᵢ` of the simple roots. -/
theorem TauCeti.SplitMaximalTorus.derivationComp_corootTangent {R : Type*} [CommRing R]
    {H : CommHopfAlgCat R} [Algebra.FiniteType R H] {r : ℕ} (T : SplitMaximalTorus R H r)
    {ι Y : Type*} [AddCommGroup Y] {P : RootDatum ι (ULift (Fin r) →₀ ℤ) Y} (b : P.Base)
    {B : Type*} [CommRing B] [Algebra R B] (c : b.support → B) :
    derivationComp T.coordinateMap.hom (b.corootTangent R c) = ∑ i : b.support,
      c i • Derivation.mapValue (Algebra.ofId R B) (T.corootVector P i) := by
  rw [RootPairing.Base.derivationComp_corootTangent]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [T.corootVector_def, T.cocharacter_def, P.coweightCocharacter_eq_toLinearMap,
    MultiplicativeGroup.mapValue_derivationComp_tangentLinearEquiv_symm_one,
    ← derivationCompLieHom_apply, ← derivationCompLieHom_apply, ← map_smul, ← map_smul,
    smul_eq_mul, mul_one]
