/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Restriction
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.FixedWeylGroup
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.OffDiagonal
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.Classification
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.TwoWeylCocharacter
import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.HighestWeight

/-!
# Surjectivity of the twisted Chevalley restriction map of `GLₙ`

Let `σ` be an endomorphism of `GL_{n+1}` over a field, injective on functions, that acts on the
diagonal torus through an automorphism `g` of the based root datum. Examples are the identity and
`x ↦ J x⁻ᵀ J⁻¹` for an antidiagonal matrix `J`. Every dominant weight of `GL_{n+1}` is the highest
weight of a representation, over every field. So the general theorem
`BialgHom.twistedClassFunctionsRestrict_surjective_of_rootDatum` has only one hypothesis left: the
permutations that commute with `g` must be induced by rational points of `GL_{n+1}` fixed by `σ`.

## Main results

* `TauCeti.GeneralLinear.twistedClassFunctionsRestrict_diagonalTorusCoordinateMap_surjective`: under
  this hypothesis the twisted Chevalley restriction map of `GL_{n+1}` is surjective.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.3.
-/

public section

open RootPairing

namespace TauCeti.GeneralLinear

universe u

variable {k : Type u} [Field k] {n : ℕ}

/-- **Surjectivity of the twisted Chevalley restriction map of `GL_{n+1}`** over a field of any
characteristic. Let `σ` be an endomorphism of `GL_{n+1}`, injective on functions, that acts on the
diagonal torus through an automorphism `g` of the root datum preserving the standard base. Suppose
that every element of the Weyl group that commutes with `g` is induced by a rational point fixed by
`σ`. Then every function on the `g`-coinvariants of the torus that is invariant under the Weyl group
of the fixed points of `σ` is the restriction of a twisted class function. -/
theorem twistedClassFunctionsRestrict_diagonalTorusCoordinateMap_surjective
    {σ : coordinateHopfAlgebra k (n + 1) →ₐc[k] coordinateHopfAlgebra k (n + 1)}
    {f : Multiplicative (ULift.{u} (Fin (n + 1)) →₀ ℤ) →*
      Multiplicative (ULift.{u} (Fin (n + 1)) →₀ ℤ)}
    (hσ : (diagonalTorusCoordinateMap (R := k) (N := n + 1)).hom.comp σ =
      (MonoidAlgebra.mapDomainBialgHom k f).comp diagonalTorusCoordinateMap.hom)
    (hσi : Function.Injective σ) {g : (diagonalRootDatum.{u} (n + 1)).Aut}
    (hg : g ∈ (diagonalRootBase n).basedAut) (hf : ∀ m, f (.ofAdd m) = .ofAdd (g • m))
    (hW : ∀ w ∈ (diagonalRootDatum.{u} (n + 1)).fixedWeylGroup g,
      MulDistribMulAction.toMulAut (diagonalRootDatum.{u} (n + 1)).Aut
        (Multiplicative (ULift.{u} (Fin (n + 1)) →₀ ℤ)) w ∈
          BialgHom.weylGroupOfFixedPoints σ diagonalTorusCoordinateMap.hom) :
    Function.Surjective
      (BialgHom.twistedClassFunctionsRestrict diagonalTorusCoordinateMap.hom hσ) := by
  -- The exponents of `2ρ^∨` are strictly decreasing.
  have hψ : StrictAnti fun a : Fin (n + 1) ↦ SplitTorus.cocharEquiv
      ((diagonalRootDatum.{u} (n + 1)).twoWeylCocharacter (diagonalRootBase n)) (ULift.up a) := by
    intro a b hab
    simp only [cocharEquiv_twoWeylCocharacter_diagonalRootBase_apply]
    omega
  refine BialgHom.twistedClassFunctionsRestrict_surjective_of_rootDatum (diagonalRootBase n) hg hσ
    hσi hf (fun h hh ↦ ?_) hW fun m hm _ ↦ ?_
  · rwa [leviDefiningHopfIdeal_cocharacter_diagonalTorusCoordinateMap k
      (hψ.injective.comp ULift.down_injective), mem_diagonalTorusDefiningIdeal]
  · let d : DominantWeight (n + 1) := ⟨_, mem_dominantChamber_diagonalRootBase_iff.mp hm⟩
    have hd : (SplitTorus.weightCharacter fun i : ULift.{u} (Fin (n + 1)) ↦ d.val i.down) =
        .ofAdd m := Multiplicative.toAdd.injective (Finsupp.ext fun i ↦ by simp [d])
    exact ⟨simpleSubcomodule k d, inferInstance, inferInstance, inferInstance,
      hd ▸ isHighestWeight_simpleSubcomodule k (n + 1) hψ.antitone d⟩

end TauCeti.GeneralLinear
