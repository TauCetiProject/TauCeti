/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.SpecialFiber.Horizontal
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Degrees of horizontal prime divisors on the fibres

Let `R` be a discrete valuation ring with residue field `κ`, and let `X` be a scheme proper over
`R` all of whose points have codimension at most two, such as a proper model of a curve over `R`.
Let `H = closure {η}` be a horizontal prime divisor, that is `η` is a codimension-one point not
lying over the closed point of `Spec R`, and suppose that `H` is an effective Cartier divisor, as
every prime divisor is on a regular scheme. By
`TauCeti.AlgebraicGeometry.SpecialFiber.Horizontal`, `H` is finite and flat over `R`, so it is a
relative effective Cartier divisor over `R` and its pullback to every fibre `X_K = X ×_R Spec K`
over a field `K` is an effective Cartier divisor of `X_K`. On a proper curve `X_K` the degree
`(H · X_K)` of `𝒪_X(H)` is the length of `H ∩ X_K = H ×_R Spec K`, that is the rank of the finite
flat scheme `H` over `R`, which is the same at every point of the connected base `Spec R`.

Hence the degree of `𝒪_X(H)` on the special fibre `X_s` equals its degree on the generic fibre, and
it is positive: a horizontal prime divisor always meets the special fibre. The degree
on the special fibre is also a sum of local intersection multiplicities: it is
`Σ_z [κ(z) : κ] · ℓ(𝒪_{X,z} ⧸ (I_{H,z} + 𝔪 𝒪_{X,z}))`.

These are the intersection numbers of horizontal prime divisors with the vertical divisor `X_s`
on an arithmetic surface; the intersection numbers of vertical divisors are in
`TauCeti.AlgebraicGeometry.IntersectionNumber.Matrix`. All declarations are in the namespace
`AlgebraicGeometry.Scheme.Hom`, for dot notation on the structure morphism `toBase : X ⟶ Spec R`.

The computation of the degree uses only that `H` is finite and flat over `R`, so it is first done
for an arbitrary effective Cartier divisor `D` that is finite and flat over `R`, such as `2H` or
a sum of horizontal prime divisors; the horizontal results are special cases.

## Main results

* `intersectionNumber_specialFiberι_inv_mk_toInvertibleSheaf_eq_finsum_of_flat`,
  `intersectionNumber_genericFiberι_inv_mk_toInvertibleSheaf_eq_finrank_of_isFinite`,
  `intersectionNumber_specialFiberι_inv_mk_toInvertibleSheaf_eq_genericFiberι_of_isFinite` and
  `intersectionNumber_genericFiberι_inv_mk_toInvertibleSheaf_pos_of_isFinite`: the results below
  for an effective Cartier divisor `D` that is flat, and finite where needed, over `R`.

* `intersectionNumber_specialFiberι_inv_mk_toInvertibleSheaf_eq_finsum`: the degree of `𝒪_X(H)`
  on the special fibre is a sum of local intersection multiplicities with the special fibre.
* `intersectionNumber_genericFiberι_inv_mk_toInvertibleSheaf_eq_finrank`: the degree of `𝒪_X(H)`
  on the fibre over any field over `R` is the rank of `H` over `R`.
* `intersectionNumber_specialFiberι_inv_mk_toInvertibleSheaf_eq_genericFiberι`: the
  degrees of `𝒪_X(H)` on the special fibre and on the generic fibre agree.
* `intersectionNumber_genericFiberι_inv_mk_toInvertibleSheaf_pos`: the degree of `𝒪_X(H)` on the
  fibre over any field over `R`, in particular on the special fibre, is positive.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.1, on intersection numbers of
  divisors with vertical divisors on arithmetic surfaces.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Order
open TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass (intersectionNumber)
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace AlgebraicGeometry.Scheme.Hom

section General

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))
  {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)

/-- **The degree of a flat divisor on the special fibre as a sum of local intersection
multiplicities.** Let `X` be a scheme over a local ring `R` with residue field `κ`, and let `D` be
an effective Cartier divisor of `X` with ideal sheaf `I` which is flat over `R`. Suppose that the
special fibre `X_s` is a proper curve over `κ` with finite-dimensional `H⁰` and `H¹` of its
structure sheaf. Then the degree of `𝒪_X(D)` on `X_s` is
`Σ_z [κ(z) : κ] · ℓ(𝒪_{X,z} ⧸ (I_z + 𝔪 𝒪_{X,z}))`, where `𝔪 𝒪_{X,z}` is the ideal of `X_s` at
`z`. Only the finitely many points of `D ∩ X_s` contribute to the sum over `X`. -/
theorem intersectionNumber_specialFiberι_inv_mk_toInvertibleSheaf_eq_finsum_of_flat
    [IsLocalRing R] [Flat (I.subschemeι ≫ toBase)]
    [IsProper ((specialFiber R toBase).left ↘ Spec (.of (ResidueField R)))]
    [RelativeDimensionLE 1 ((specialFiber R toBase).left ↘ Spec (.of (ResidueField R)))]
    [FiniteDimensional (ResidueField R)
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (specialFiber R toBase).left).obj 0)]
    [FiniteDimensional (ResidueField R)
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (specialFiber R toBase).left).obj 1)] :
    intersectionNumber (ResidueField R) (specialFiberι R toBase)
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = ∑ᶠ z : X,
      (toBase.residueDegree z : ℤ) * (Module.length (X.presheaf.stalk z)
        (X.presheaf.stalk z ⧸ (I.stalkIdeal z ⊔
          (specialFiberι R toBase).ker.stalkIdeal z))).toNat := by
  have := isClosedImmersion_specialFiberι R toBase
  have := isClosedImmersion_Spec_map_residue R
  have hs : (I.comap (specialFiberι R toBase)).IsEffectiveCartier :=
    ((Scheme.IdealSheafData.isRelativeEffectiveCartier_iff I toBase).mpr
      ⟨hI, inferInstance⟩).isEffectiveCartier_comap_of_field
        (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))))
  refine LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_eq_finsum_of_residueDegree_eq
    (ResidueField R) (specialFiberι R toBase) toBase (fun y ↦ ?_) hI hs
  rw [OverClass.fromOver_over, specialFiber_hom]
  exact Scheme.Hom.residueDegree_eq_of_comp_eq (specialFiberι_toBase R toBase).symm y

/-- **The degree of a finite flat divisor on a fibre is its rank.** Let `X` be proper over a ring
`R`, and let `D` be an effective Cartier divisor of `X` with ideal sheaf `I` which is finite and
flat over `R`. For every field `K` over `R` such that the fibre `X_K = X ×_R Spec K` is a curve
with finite-dimensional `H⁰(X_K, 𝒪)` and `H¹(X_K, 𝒪)`, the degree `(D · X_K)` of `𝒪_X(D)` on
`X_K` is the rank of the finite flat scheme `D` over `R` at the image of `Spec K`. -/
theorem intersectionNumber_genericFiberι_inv_mk_toInvertibleSheaf_eq_finrank_of_isFinite
    [IsProper toBase] [Flat (I.subschemeι ≫ toBase)] [IsFinite (I.subschemeι ≫ toBase)]
    (K : Type u) [Field K] [Algebra R K]
    [RelativeDimensionLE 1 ((genericFiber R K toBase).left ↘ Spec (.of K))]
    [FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (genericFiber R K toBase).left).obj 0)]
    [FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (genericFiber R K toBase).left).obj 1)]
    (s : Spec (.of K)) :
    intersectionNumber K (genericFiberι R K toBase) (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      (I.subschemeι ≫ toBase).finrank (Spec.map (CommRingCat.ofHom (algebraMap R K)) s) := by
  have : IsProper ((genericFiber R K toBase).left ↘ Spec (.of K)) := by
    rw [OverClass.fromOver_over, genericFiber_hom]
    infer_instance
  have hK : (I.comap (genericFiberι R K toBase)).IsEffectiveCartier :=
    ((Scheme.IdealSheafData.isRelativeEffectiveCartier_iff I toBase).mpr
      ⟨hI, inferInstance⟩).isEffectiveCartier_comap_of_field
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  rw [LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf K (genericFiberι R K toBase) hI
      hK s,
    OverClass.fromOver_over, genericFiber_hom,
    Scheme.IdealSheafData.finrank_comap_of_isPullback I toBase _ _ _
      (IsPullback.of_hasPullback _ _)]

/-- **A finite flat divisor has the same degree on the special fibre and on any other fibre.** Let
`X` be proper over a local ring `R` with residue field `κ`, and let `D` be an effective Cartier
divisor of `X` with ideal sheaf `I` which is finite, flat and of finite presentation over `R`.
Suppose that the special fibre `X_s` and the fibre `X_K` over a field `K` over `R` are curves with
finite-dimensional `H⁰` and `H¹` of their structure sheaves. Then the degree of `𝒪_X(D)` on
`X_s` over `κ` equals its degree on `X_K` over `K`. -/
theorem intersectionNumber_specialFiberι_inv_mk_toInvertibleSheaf_eq_genericFiberι_of_isFinite
    [IsLocalRing R] [IsProper toBase] [Flat (I.subschemeι ≫ toBase)]
    [IsFinite (I.subschemeι ≫ toBase)] [LocallyOfFinitePresentation (I.subschemeι ≫ toBase)]
    (K : Type u) [Field K] [Algebra R K]
    [RelativeDimensionLE 1 ((specialFiber R toBase).left ↘ Spec (.of (ResidueField R)))]
    [FiniteDimensional (ResidueField R)
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (specialFiber R toBase).left).obj 0)]
    [FiniteDimensional (ResidueField R)
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (specialFiber R toBase).left).obj 1)]
    [RelativeDimensionLE 1 ((genericFiber R K toBase).left ↘ Spec (.of K))]
    [FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (genericFiber R K toBase).left).obj 0)]
    [FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (genericFiber R K toBase).left).obj 1)] :
    intersectionNumber (ResidueField R) (specialFiberι R toBase)
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      intersectionNumber K (genericFiberι R K toBase)
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
  -- The rank is locally constant, and every open set of `Spec R` containing the closed point is
  -- all of `Spec R`, so the rank is the same at every point.
  have hrank (y : Spec (.of R)) : (I.subschemeι ≫ toBase).finrank y =
      (I.subschemeι ≫ toBase).finrank (closedPoint R) :=
    (specializes_closedPoint y).mem_open
      ((I.subschemeι ≫ toBase).isLocallyConstant_finrank.isOpen_fiber _) rfl
  -- `specialFiber R toBase` and `specialFiberι R toBase` are, by `abbrev`, `genericFiber` and
  -- `genericFiberι` at `K := ResidueField R`, so the generic-fibre lemma applies to both sides.
  rw [toBase.intersectionNumber_genericFiberι_inv_mk_toInvertibleSheaf_eq_finrank_of_isFinite hI
      (ResidueField R) default,
    toBase.intersectionNumber_genericFiberι_inv_mk_toInvertibleSheaf_eq_finrank_of_isFinite hI K
      default, hrank, hrank]

/-- **A nonempty finite flat divisor has positive degree on every fibre.** Let `X` be proper over a
ring `R` with connected spectrum, and let `D` be a nonempty effective Cartier divisor of `X` with
ideal sheaf `I` which is finite, flat and of finite presentation over `R`. For every field `K`
over `R` such that the fibre `X_K` is a curve with finite-dimensional `H⁰` and `H¹` of its
structure sheaf, the degree of `𝒪_X(D)` on `X_K` is positive. -/
theorem intersectionNumber_genericFiberι_inv_mk_toInvertibleSheaf_pos_of_isFinite
    [PreconnectedSpace (Spec (.of R))] [IsProper toBase] [Flat (I.subschemeι ≫ toBase)]
    [IsFinite (I.subschemeι ≫ toBase)] [LocallyOfFinitePresentation (I.subschemeι ≫ toBase)]
    [Nonempty I.subscheme] (K : Type u) [Field K] [Algebra R K]
    [RelativeDimensionLE 1 ((genericFiber R K toBase).left ↘ Spec (.of K))]
    [FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (genericFiber R K toBase).left).obj 0)]
    [FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (genericFiber R K toBase).left).obj 1)] :
    0 < intersectionNumber K (genericFiberι R K toBase)
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
  obtain ⟨z⟩ := ‹Nonempty I.subscheme›
  rw [toBase.intersectionNumber_genericFiberι_inv_mk_toInvertibleSheaf_eq_finrank_of_isFinite hI K
      default,
    (I.subschemeι ≫ toBase).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _
      ((I.subschemeι ≫ toBase) z)]
  exact_mod_cast (I.subschemeι ≫ toBase).one_le_finrank_map z

end General

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {X : Scheme.{u}}
  (toBase : X ⟶ Spec (.of R))

/-- **The degree on the special fibre as a sum of local intersection multiplicities.** Let `H` be
the reduced closure of a point `x` of a scheme `X` over a discrete valuation ring `R`, not lying
over the closed point, and suppose that `H` is an effective Cartier divisor and that the special
fibre `X_s` is a proper curve over the residue field `κ` with finite-dimensional `H⁰` and `H¹` of
its structure sheaf. Then the degree of `𝒪_X(H)` on `X_s` is
`Σ_z [κ(z) : κ] · ℓ(𝒪_{X,z} ⧸ (I_{H,z} + 𝔪 𝒪_{X,z}))`, where `𝔪 𝒪_{X,z}` is the ideal of `X_s`
at `z`. Only the finitely many points of `H ∩ X_s` contribute to the sum over `X`. -/
theorem intersectionNumber_specialFiberι_inv_mk_toInvertibleSheaf_eq_finsum {x : X}
    (hx : toBase x ≠ closedPoint R)
    (hI : (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).IsEffectiveCartier)
    [IsProper ((specialFiber R toBase).left ↘ Spec (.of (ResidueField R)))]
    [RelativeDimensionLE 1 ((specialFiber R toBase).left ↘ Spec (.of (ResidueField R)))]
    [FiniteDimensional (ResidueField R)
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (specialFiber R toBase).left).obj 0)]
    [FiniteDimensional (ResidueField R)
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (specialFiber R toBase).left).obj 1)] :
    intersectionNumber (ResidueField R) (specialFiberι R toBase)
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = ∑ᶠ z : X,
      (toBase.residueDegree z : ℤ) * (Module.length (X.presheaf.stalk z)
        (X.presheaf.stalk z ⧸ ((vanishingIdeal ⟨closure {x}, isClosed_closure⟩).stalkIdeal z ⊔
          (specialFiberι R toBase).ker.stalkIdeal z))).toNat := by
  have := toBase.flat_subschemeι_vanishingIdeal_closure_singleton_comp hx
  exact toBase.intersectionNumber_specialFiberι_inv_mk_toInvertibleSheaf_eq_finsum_of_flat hI

section Degree

variable [IsProper toBase] (hX : ∀ x : X, coheight x ≤ 2) (η : CodimensionOnePoint X)
  (hη : toBase η ≠ closedPoint R)
  (hI : (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).IsEffectiveCartier)

include hX hη hI

/-- **The degree of a horizontal prime divisor on any fibre is its rank.** Let `X` be proper over a
discrete valuation ring `R`, with all points of codimension at most two, and let `H = closure {η}`
be a horizontal prime divisor which is an effective Cartier divisor. For every field `K` over `R`
such that the fibre `X_K = X ×_R Spec K` is a curve with finite-dimensional `H⁰(X_K, 𝒪)` and
`H¹(X_K, 𝒪)`, the degree `(H · X_K)` of `𝒪_X(H)` on `X_K` is the rank of the finite flat scheme
`H` over `R` at any point `y` of `Spec R`. -/
theorem intersectionNumber_genericFiberι_inv_mk_toInvertibleSheaf_eq_finrank (K : Type u) [Field K]
    [Algebra R K]
    [RelativeDimensionLE 1 ((genericFiber R K toBase).left ↘ Spec (.of K))]
    [FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (genericFiber R K toBase).left).obj 0)]
    [FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (genericFiber R K toBase).left).obj 1)]
    (y : Spec (.of R)) :
    intersectionNumber K (genericFiberι R K toBase) (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subschemeι ≫ toBase).finrank y := by
  set H := vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩
  have := toBase.flat_subschemeι_vanishingIdeal_closure_singleton_comp hη
  have := toBase.isFinite_subschemeι_vanishingIdeal_closure_singleton_comp hX η hη
  rw [toBase.intersectionNumber_genericFiberι_inv_mk_toInvertibleSheaf_eq_finrank_of_isFinite hI K
    default]
  exact_mod_cast (H.subschemeι ≫ toBase).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace
    _ _

/-- **Horizontal prime divisors have the same degree on the special and generic fibres.** Let `X`
be proper over a discrete valuation ring `R` with residue field `κ`, with all points of codimension
at most two, and let `H = closure {η}` be a horizontal prime divisor which is an effective Cartier
divisor, as every prime divisor is on a regular scheme. Suppose that the special fibre `X_s` and
the fibre `X_K` over a field `K`, such as the fraction field of `R`, are curves with
finite-dimensional `H⁰` and `H¹` of their structure sheaves. Then the degree of `𝒪_X(H)` on `X_s`
over `κ` equals its degree on `X_K` over `K`. -/
theorem intersectionNumber_specialFiberι_inv_mk_toInvertibleSheaf_eq_genericFiberι
    (K : Type u) [Field K] [Algebra R K]
    [RelativeDimensionLE 1 ((specialFiber R toBase).left ↘ Spec (.of (ResidueField R)))]
    [FiniteDimensional (ResidueField R)
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (specialFiber R toBase).left).obj 0)]
    [FiniteDimensional (ResidueField R)
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (specialFiber R toBase).left).obj 1)]
    [RelativeDimensionLE 1 ((genericFiber R K toBase).left ↘ Spec (.of K))]
    [FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (genericFiber R K toBase).left).obj 0)]
    [FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (genericFiber R K toBase).left).obj 1)] :
    intersectionNumber (ResidueField R) (specialFiberι R toBase)
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      intersectionNumber K (genericFiberι R K toBase)
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
  have := toBase.flat_subschemeι_vanishingIdeal_closure_singleton_comp hη
  have := toBase.isFinite_subschemeι_vanishingIdeal_closure_singleton_comp hX η hη
  exact intersectionNumber_specialFiberι_inv_mk_toInvertibleSheaf_eq_genericFiberι_of_isFinite
    toBase hI K

/-- **Horizontal prime divisors have positive degree on every fibre.** Let `X` be proper over a
discrete valuation ring `R`, with all points of codimension at most two, and let `H = closure {η}`
be a horizontal prime divisor which is an effective Cartier divisor. For every field `K` over `R`
such that the fibre `X_K` is a curve with finite-dimensional `H⁰` and `H¹` of its structure sheaf,
the degree of `𝒪_X(H)` on `X_K` is positive. At `K := ResidueField R` this is the special fibre,
since `specialFiber R toBase` and `specialFiberι R toBase` are by definition `genericFiber` and
`genericFiberι` at the residue field: a horizontal prime divisor meets the special fibre. -/
theorem intersectionNumber_genericFiberι_inv_mk_toInvertibleSheaf_pos (K : Type u) [Field K]
    [Algebra R K]
    [RelativeDimensionLE 1 ((genericFiber R K toBase).left ↘ Spec (.of K))]
    [FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (genericFiber R K toBase).left).obj 0)]
    [FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (genericFiber R K toBase).left).obj 1)] :
    0 < intersectionNumber K (genericFiberι R K toBase)
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
  have := toBase.flat_subschemeι_vanishingIdeal_closure_singleton_comp hη
  have := toBase.isFinite_subschemeι_vanishingIdeal_closure_singleton_comp hX η hη
  have : Nonempty (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme :=
    ⟨genericPoint _⟩
  exact toBase.intersectionNumber_genericFiberι_inv_mk_toInvertibleSheaf_pos_of_isFinite hI K

end Degree

end AlgebraicGeometry.Scheme.Hom
