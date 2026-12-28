/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Hom
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
public import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.BaseAlgebra
public import TauCeti.AlgebraicGeometry.TangentSpace.Basic
public import TauCeti.RingTheory.Ideal.Cotangent.LocalRing
public import TauCeti.RingTheory.Ideal.Cotangent.Localization
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic

/-!
# The Zariski cotangent space at an augmentation point

For an augmented commutative algebra `f : H →ₐ[k] k`, the augmentation determines a `k`-rational
point of `Spec H`. Its prime ideal is `ker f`. The stalk of `Spec H` at this point is the
localization of `H` at `ker f`, so localization of cotangent spaces gives a canonical equivalence

```text
ker(f) / ker(f)² ≃ₗ[k] 𝔪_f / 𝔪_f².
```

This file supplies the affine-scheme comparison used to identify the augmentation cotangent space
of a commutative bialgebra with the Zariski cotangent space at its augmentation point.

The stalk is an `H`-algebra because `Spec H` lies over itself. The comparisons over `k` are stated
for a `k`-algebra structure on the stalk that factors through `H`; there is only one, because its
algebra map is the composite `k → H → 𝒪`. When `k` and `H` lie in the same universe, it is the
structure coming from `Spec H ⟶ Spec k`, which instance search finds; otherwise `Spec H` is not a
scheme over `Spec k`, and `Algebra.restrictScalars k H _` can be used.

## Main declarations

* `AlgHom.isLocalization_atPrime_kernelStalk`: the stalk at the augmentation point is the
  localization of `H` at `ker f`.
* `AlgHom.toStalkAlgHom_kernelPoint_mem_maximalIdeal_iff`: a germ at the augmentation point lies in
  the maximal ideal exactly when the augmentation kills the function.
* `AlgHom.kernelResidueFieldAlgEquiv`: the canonical identification of the residue field at the
  augmentation point with `k`.
* `AlgHom.kernelCotangentLinearEquivZariski`: the kernel cotangent space is the Zariski cotangent
  space at the augmentation point.
* `AlgHom.finrank_kernelCotangent_eq_finrank_zariskiCotangentSpace`: the two cotangent spaces have
  the same dimension over `k`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.a.
-/

public section

open AlgebraicGeometry IsLocalRing TauCeti.AlgebraicGeometry

namespace AlgHom

universe u v

/-- The stalk at an augmentation point is the localization of `H` at the augmentation kernel. -/
instance isLocalization_atPrime_kernelStalk {k : Type u} [CommRing k] [IsDomain k] {H : Type v}
    [CommRing H] [Algebra k H] (f : H →ₐ[k] k) :
    haveI := RingHom.ker_isPrime (f : H →+* k)
    IsLocalization.AtPrime
      ((Spec (CommRingCat.of H)).presheaf.stalk (kernelPoint f))
      (RingHom.ker (f : H →+* k)) := by
  simpa only [IsLocalization.AtPrime, kernelPoint_asIdeal] using
    StructureSheaf.isLocalization_atPrime_stalk_Spec (.of H) (kernelPoint f)

/-- The germ of `a` at the rational point `ρ` lies in the maximal ideal exactly when `ρ a = 0`. -/
theorem toStalkAlgHom_kernelPoint_mem_maximalIdeal_iff {k A : Type u} [CommRing k] [IsDomain k]
    [CommRing A] [Algebra k A] (ρ : A →ₐ[k] k) (a : A) :
    StructureSheaf.toStalkAlgHom k (.of A) ρ.kernelPoint a ∈
      maximalIdeal ((Spec (.of A)).presheaf.stalk ρ.kernelPoint) ↔ ρ a = 0 := by
  rw [StructureSheaf.coe_toStalkAlgHom]
  refine (StructureSheaf.toStalk_mem_maximalIdeal_iff (R := .of A) ρ.kernelPoint a).trans ?_
  rw [kernelPoint_asIdeal]
  exact RingHom.mem_ker

variable {k : Type u} [Field k]
variable {H : Type v} [CommRing H] [Algebra k H]
variable (f : H →ₐ[k] k)
variable [Algebra k ((Spec (CommRingCat.of H)).presheaf.stalk (kernelPoint f))]
  [IsScalarTower k H ((Spec (CommRingCat.of H)).presheaf.stalk (kernelPoint f))]

/-- The ground field is canonically the residue field at an augmentation point, as a
`k`-algebra. -/
noncomputable def kernelResidueFieldAlgEquiv :
    k ≃ₐ[k] IsLocalRing.ResidueField
      ((Spec (CommRingCat.of H)).presheaf.stalk (kernelPoint f)) :=
  (Ideal.quotientKerAlgEquivOfRightInverse (f := f) (g := algebraMap k H)
    (fun r ↦ f.commutes r)).symm.trans
    ((IsLocalization.AtPrime.equivQuotMaximalIdeal (RingHom.ker (f : H →+* k))
      ((Spec (CommRingCat.of H)).presheaf.stalk (kernelPoint f))).restrictScalars k)

/-- The cotangent space of an augmentation kernel is canonically the Zariski cotangent space of
the affine spectrum at the corresponding point.

This is the cotangent form of the comparison between augmentation-valued derivations and the
scheme-theoretic tangent space at the augmentation point. -/
noncomputable def kernelCotangentLinearEquivZariski :
    (RingHom.ker (f : H →+* k)).Cotangent ≃ₗ[k]
      TauCeti.AlgebraicGeometry.ZariskiCotangentSpace
        (Spec (CommRingCat.of H)) (kernelPoint f) :=
  (Ideal.cotangentLocalizationEquiv (RingHom.ker (f : H →+* k))
    ((Spec (CommRingCat.of H)).presheaf.stalk (kernelPoint f))).restrictScalars k

/-- On an element of the augmentation kernel, the cotangent comparison is induced by the map from
the coordinate ring to its stalk. -/
@[simp]
theorem kernelCotangentLinearEquivZariski_toCotangent (a : RingHom.ker (f : H →+* k)) :
    kernelCotangentLinearEquivZariski f
        ((RingHom.ker (f : H →+* k)).toCotangent a) =
      (maximalIdeal
          ((Spec (CommRingCat.of H)).presheaf.stalk (kernelPoint f))).toCotangent
        ⟨algebraMap H
            ((Spec (CommRingCat.of H)).presheaf.stalk (kernelPoint f)) a,
          by
            rw [← Ideal.mem_under,
              IsLocalization.AtPrime.under_maximalIdeal
                ((Spec (CommRingCat.of H)).presheaf.stalk (kernelPoint f))
                (RingHom.ker (f : H →+* k))]
            exact a.property⟩ :=
  Ideal.cotangentLocalizationEquiv_toCotangent (RingHom.ker (f : H →+* k))
    ((Spec (CommRingCat.of H)).presheaf.stalk (kernelPoint f)) a

/-- The cotangent space of an augmentation kernel and the Zariski cotangent space at its point
have the same dimension over the ground field. -/
theorem finrank_kernelCotangent_eq_finrank_zariskiCotangentSpace :
    Module.finrank k (RingHom.ker (f : H →+* k)).Cotangent =
      Module.finrank k
        (TauCeti.AlgebraicGeometry.ZariskiCotangentSpace
          (Spec (CommRingCat.of H)) (kernelPoint f)) :=
  (kernelCotangentLinearEquivZariski f).finrank_eq

end AlgHom
