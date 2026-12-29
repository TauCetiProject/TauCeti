/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Commutative

/-!
# Weakly admissible pairs for commutative groups over a local field

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension and `K` an extension of `Breve E`. This file states the criteria of
`TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Commutative` for the Frobenius of `Breve E`, whose
fixed field is `E`.

Let `T` be a commutative affine group over `E`, for instance a torus which may be ramified. A pair
of `b ∈ T(Breve E)` and a cocharacter `l` of `T` over `K` is weakly admissible if and only if
`⟨χ, l⟩ = v(χ(b))` for the characters `χ` of `T` over `E`.

Let `T → G` be a homomorphism to an affine group `G` over `E` such that every character of `T` over
`E` has a nonzero power which comes from a character of `G`. Then `l` has a conjugate in `G` which
is weakly admissible for `b` if and only if `⟨ψ, l⟩ = v(ψ(b))` for the characters `ψ` of `G` over
`E`. The motivating example is an elliptic maximal torus `T` of a reductive group `G`. The
hypothesis on characters is assumed here; it is not proved for elliptic tori.

## Main results

The names are in the namespace `TauCeti.MaxUnramifiedCompletion`.

* `isWeaklyAdmissiblePair_iff_forall_groupLike`: the criterion for commutative groups.
* `exists_isWeaklyAdmissiblePair_conjCocharacter_iff`: the criterion for the existence of a weakly
  admissible conjugate.

## References

* M. Rapoport and Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141, Princeton University Press (1996), Chapter 1.
* M. Rapoport and E. Viehmann, *Towards a theory of local Shimura varieties*, Münster J. Math. 7
  (2014), Proposition 3.1.
-/

public section

open ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

variable {E H K : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Field K] [Algebra E K] [Algebra (Breve E) K]
  [IsScalarTower E (Breve E) K] [CommRing H] [HopfAlgebra E H] [Coalgebra.IsCocomm E H]
  {b : WithConv (H →ₐ[E] Breve E)} {l : K ⊗[E] H →ₐc[K] LaurentPolynomial K}

/-- **Weak admissibility for commutative groups over a local field.** The pair of `b ∈ T(Breve E)`
and a cocharacter `l` of the commutative affine group `T` over `K` is weakly admissible if and only
if, for every character `χ` of `T` over `E`, the pairing of `l` with `χ` is the additive valuation
of `χ(b)`. -/
theorem isWeaklyAdmissiblePair_iff_forall_groupLike :
    IsWeaklyAdmissiblePair (valuation (Breve E)).discreteNormalization
        (frobenius E : Breve E →ₐ[E] Breve E) b l ↔
      ∀ χ : GroupLike E H, l (1 ⊗ₜ χ.val) =
        .T (-WithZero.log ((valuation (Breve E)).discreteNormalization (b.ofConv χ.val))) :=
  TauCeti.isWeaklyAdmissiblePair_iff_forall_groupLike (discreteNormalization_frobenius E)
    fun _ ↦ frobenius_eq_self_iff.1

/-- **Nonemptiness of the weakly admissible locus.** Let `T → G` be a homomorphism from a
commutative affine group, given by the morphism `φ` of coordinate rings, such that every character
of `T` over `E` has a nonzero power which comes from a character of `G`. The motivating example is
an elliptic maximal torus of a reductive group; the hypothesis is not proved for it here.
Let `b ∈ T(Breve E)` and let `l` be a cocharacter of `T` over `K`. Some conjugate of `l` by a point
of `G` over `K` forms a weakly admissible pair with the image of `b` in `G` if and only if, for
every character `ψ` of `G` over `E`, the pairing of `l` with `ψ` is the additive valuation of
`ψ(b)`. -/
theorem exists_isWeaklyAdmissiblePair_conjCocharacter_iff {H' : Type*} [CommRing H']
    [HopfAlgebra E H'] (φ : H' →ₐc[E] H)
    (hφ : ∀ χ : GroupLike E H, ∃ n ≠ 0, ∃ ψ : GroupLike E H', φ ψ.val = (χ ^ n).val) :
    (∃ g : WithConv (K ⊗[E] H' →ₐ[K] K),
      IsWeaklyAdmissiblePair (valuation (Breve E)).discreteNormalization
        (frobenius E : Breve E →ₐ[E] Breve E) (BialgHom.mapDomain φ b)
        ((l.comp (Bialgebra.TensorProduct.map (.id K K) φ)).conjCocharacter g)) ↔
      ∀ ψ : GroupLike E H', l (1 ⊗ₜ φ ψ.val) =
        .T (-WithZero.log ((valuation (Breve E)).discreteNormalization (b.ofConv (φ ψ.val)))) :=
  TauCeti.exists_isWeaklyAdmissiblePair_conjCocharacter_iff (discreteNormalization_frobenius E)
    (fun _ ↦ frobenius_eq_self_iff.1) φ hφ

end TauCeti.MaxUnramifiedCompletion
