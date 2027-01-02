/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.Algebra.Bialgebra.Tensor.Product
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Map
public import TauCeti.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.Algebra.Bialgebra.Connected

/-!
# Reduction of commutative Hopf algebras

Let `H` be a commutative Hopf algebra over a reduced commutative ring. Its nilradical is
automatically stable under the counit and antipode. It is stable under comultiplication provided
the tensor square of the reduced algebra is reduced: the image of a nilpotent element under
comultiplication is nilpotent, hence vanishes in that tensor square. Thus reducedness of this
tensor square is a sufficient hypothesis for packaging the nilradical as a Hopf ideal.

The tensor-square hypothesis ensures that reduction commutes with the product used by the
comultiplication. It holds, in particular, for finite-type algebras over a perfect field by
geometric reducedness. Keeping it explicit here separates the Hopf-algebra argument from that
commutative-algebra input.

## Main declarations

* `TauCeti.HopfIdeal.reduction`: the nilradical, packaged as a Hopf ideal.
* `TauCeti.HopfIdeal.reduction_toIdeal`: its underlying ideal is the nilradical.
* `TauCeti.HopfIdeal.mem_reduction`: membership is nilpotence.
* `TauCeti.HopfIdeal.isReduced_quotient_reduction`: the quotient is reduced.
* `TauCeti.HopfIdeal.reduction_le_of_isReduced_quotient`: its minimality among Hopf ideals with
  reduced quotient.
* `BialgHom.map_reduction_le`: a morphism of Hopf algebras maps the reduction into the
  reduction.
* `AlgEquiv.reduction_toIdeal_eq_ker`: over a reduced ring of Krull dimension at most zero, for
  instance a field, in a product of a connected affine monoid with integral coordinate algebra, for
  instance a finite connected group, and a reduced affine monoid, the reduced factor is the
  reduction.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §11.4.
* J. S. Milne, *Algebraic Groups* (2017), §1.f.
-/

public section

open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v

variable (R : Type u) [CommRing R] [IsReduced R]
variable (H : Type v) [CommRing H] [HopfAlgebra R H]

/-- The nilradical of a commutative Hopf algebra, as a Hopf ideal.

Assuming the tensor square of the reduced algebra is reduced, the comultiplication descends: a
nilpotent element maps to a nilpotent element of that tensor square and therefore to zero. -/
noncomputable def reduction
    [IsReduced ((H ⧸ nilradical H) ⊗[R] (H ⧸ nilradical H))] : HopfIdeal R H :=
  ofIdeal (nilradical H)
    (fun {x} hx ↦ by
      let q : H →ₐ[R] H ⧸ nilradical H := Ideal.Quotient.mkₐ R (nilradical H)
      have hker := AlgHom.ker_tensorProduct_map_eq_leftTensorIdeal_sup_rightTensorIdeal q q
        (Ideal.Quotient.mkₐ_surjective R (nilradical H))
        (Ideal.Quotient.mkₐ_surjective R (nilradical H))
      simp only [q, Ideal.Quotient.mkₐ_ker] at hker
      rw [← hker, RingHom.mem_ker]
      exact (((mem_nilradical.mp hx).map (Bialgebra.comulAlgHom R H)).map
        (Algebra.TensorProduct.map q q)).eq_zero)
    (fun {_} hx ↦ ((mem_nilradical.mp hx).map (Bialgebra.counitAlgHom R H)).eq_zero)
    (fun {_} hx ↦ mem_nilradical.mpr
      ((mem_nilradical.mp hx).map (HopfAlgebra.antipodeAlgHom R H)))

/-- The underlying ideal of the reduction Hopf ideal is the nilradical. -/
@[simp]
theorem reduction_toIdeal
    [IsReduced ((H ⧸ nilradical H) ⊗[R] (H ⧸ nilradical H))] :
    (reduction R H).toIdeal = nilradical H :=
  (toIdeal_carrier _).trans (ofIdeal_carrier _ _ _ _)

/-- Membership in the reduction Hopf ideal is nilpotence. -/
@[simp]
theorem mem_reduction
    [IsReduced ((H ⧸ nilradical H) ⊗[R] (H ⧸ nilradical H))] {x : H} :
    x ∈ reduction R H ↔ IsNilpotent x := by
  rw [← mem_toIdeal, reduction_toIdeal, mem_nilradical]

/-- The quotient by the reduction Hopf ideal is reduced. -/
instance isReduced_quotient_reduction
    [IsReduced ((H ⧸ nilradical H) ⊗[R] (H ⧸ nilradical H))] :
    IsReduced (H ⧸ (reduction R H).toIdeal) := by
  rw [reduction_toIdeal]
  infer_instance

/-- The reduction is contained in every Hopf ideal whose quotient is reduced. -/
theorem reduction_le_of_isReduced_quotient
    [IsReduced ((H ⧸ nilradical H) ⊗[R] (H ⧸ nilradical H))]
    (I : HopfIdeal R H) [IsReduced (H ⧸ I.toIdeal)] :
    reduction R H ≤ I := by
  rw [← toIdeal_le_toIdeal, reduction_toIdeal, nilradical]
  exact ((Ideal.isRadical_iff_quotient_reduced I.toIdeal).mpr inferInstance).radical_le_iff.mpr
    bot_le

variable {R H} in
/-- A morphism of commutative Hopf algebras maps the reduction into the reduction: a homomorphism
of affine group schemes restricts to the reduced closed subgroups. -/
theorem _root_.BialgHom.map_reduction_le [IsReduced ((H ⧸ nilradical H) ⊗[R] (H ⧸ nilradical H))]
    {K : Type*} [CommRing K] [HopfAlgebra R K]
    [IsReduced ((K ⧸ nilradical K) ⊗[R] (K ⧸ nilradical K))] (f : H →ₐc[R] K) :
    (reduction R H).map f ≤ reduction R K :=
  map_le_iff.mpr fun _ hx ↦ (mem_reduction R K).mpr (((mem_reduction R H).mp hx).map f)

end TauCeti.HopfIdeal

/-- **Uniqueness of the reduced factor.** Let `G = Spec H` be an affine group over a reduced ring of
Krull dimension at most zero, for instance a field, such that the tensor square of
`H ⧸ nilradical H` is reduced, so that `HopfIdeal.reduction` is defined. If `G` is, as a scheme, the
product of a connected affine monoid with integral coordinate algebra, for instance a finite
connected group, and a reduced affine monoid, then the reduced factor is the reduction of `G`. The
isomorphism need not be compatible with multiplication. -/
theorem AlgEquiv.reduction_toIdeal_eq_ker {k H N E : Type*} [CommRing k] [IsReduced k]
    [Ring.KrullDimLE 0 k] [CommRing H] [HopfAlgebra k H]
    [IsReduced ((H ⧸ nilradical H) ⊗[k] (H ⧸ nilradical H))] [CommRing N] [Bialgebra k N]
    [Algebra.IsIntegral k N] [PreconnectedSpace (PrimeSpectrum N)] [CommRing E] [Bialgebra k E]
    [IsReduced E] (e : H ≃ₐ[k] N ⊗[k] E) :
    (TauCeti.HopfIdeal.reduction k H).toIdeal =
      RingHom.ker ((TauCeti.Bialgebra.TensorProduct.projectRight
        (R := k) (H₁ := N) (H₂ := E)).toAlgHom.comp e.toAlgHom).toRingHom :=
  (TauCeti.HopfIdeal.reduction_toIdeal k H).trans
    (e.toAlgHom.nilradical_eq_ker_projectRight_comp e.injective)
