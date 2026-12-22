/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.Bialgebra.GroupLike
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
import TauCeti.Algebra.Bialgebra.GroupLike.Lift

/-!
# Descent of homomorphisms between bialgebras spanned by group-like elements

Let `A` and `B` be commutative bialgebras over a domain `R`, both spanned by their group-like
elements. For an extension `K` of `R` with connected spectrum, extending scalars creates no new
group-like elements, so a bialgebra homomorphism `K ⊗[R] A → K ⊗[R] B` is determined by a
homomorphism between the groups of group-like elements over `R`, and is therefore the base change of
a homomorphism `A → B`. For affine groups this says that homomorphisms between split groups of
multiplicative type are insensitive to extension of the base.

## Main results

* `TauCeti.exists_tensorProductMap_eq_of_span_groupLike_eq_top`: the descent of homomorphisms.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
-/

public section

open scoped TensorProduct

namespace TauCeti

/-- **Homomorphisms between bialgebras spanned by group-like elements descend**: over a domain `R`,
a homomorphism between their base changes to an extension with connected spectrum is the base change
of a homomorphism over `R`. -/
theorem exists_tensorProductMap_eq_of_span_groupLike_eq_top {R K A B : Type*} [CommRing R]
    [IsDomain R] [CommRing K] [Algebra R K] [ConnectedSpace (PrimeSpectrum K)]
    [CommRing A] [Bialgebra R A] [Module.IsTorsionFree R A]
    [CommRing B] [Bialgebra R B] [Module.IsTorsionFree R B]
    (hA : Submodule.span R (Set.range (GroupLike.val (R := R) (A := A))) = ⊤)
    (hB : Submodule.span R (Set.range (GroupLike.val (R := R) (A := B))) = ⊤)
    (f : K ⊗[R] A →ₐc[K] K ⊗[R] B) :
    ∃ g : A →ₐc[R] B, Bialgebra.TensorProduct.map (BialgHom.id K K) g = f := by
  let φ : GroupLike R A →* GroupLike R B :=
    (groupLikeBaseChangeEquiv (K := K) hB).symm.toMonoidHom.comp
      (f.mapGroupLike.comp groupLikeBaseChange)
  let g := φ.liftBialgHom linearIndep_groupLikeVal hA
  -- Both sides are linear in the element of `A`, so they are compared on group-like elements.
  have hg : (TensorProduct.mk R K B 1).comp (g : A →ₗ[R] B) =
      ((f : K ⊗[R] A →ₗ[K] K ⊗[R] B).restrictScalars R).comp (TensorProduct.mk R K A 1) :=
    LinearMap.ext_on_range hA fun χ ↦ by simp [g, φ]
  refine ⟨g, BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext (by ext) ?_)⟩
  exact AlgHom.ext fun x ↦ by simpa using LinearMap.congr_fun hg x

end TauCeti
