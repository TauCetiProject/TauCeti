/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Trace
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PrincipalParts.MayerVietoris
import TauCeti.AlgebraicGeometry.Scheme.Place.Repartition

/-!
# The residue trace of a Mayer–Vietoris class

Let `X` be an integral Noetherian separated curve over an exact constant field `k`, with discrete
valuation rings at its codimension-one points, invertible relative differentials, and all the
places of its function field, as for `relativeDifferentialsResidueTrace`. For two open subsets
`U` and `V` covering `X`, with nonempty intersection, and a differential `ω` on `U ∩ V`, the
residue trace of the Mayer–Vietoris class of `ω` in `H¹(X, Ω_{X/k})` is the sum of the residues of
`ω` at the points outside `V`.

The class of `ω` is the class of the repartition of differentials equal to `ω` at the points
outside `V` and to zero at the points of `V`: its principal parts lift to the rational
differential `ω` on `U` and to zero on `V`. The residue of `ω` at a point is the local component
at `1` of the Weil differential attached to `ω`, an element of `k` which needs no separability
assumption. At a point `y` with residue field separable over `k` where `ω = (a / f) df` for a
rational function `f` of order `1` at `y` and a germ `a` at `y`, it is `Tr_{κ(y)/k} a(y)`
(`repartitionDualComponent_toPlace_mul_inv_smul_D`).

Since the connecting class of a global section `p` of the cokernel of a short exact sequence is
the Mayer–Vietoris class of the difference of two local lifts of `p`, this computes the residue
trace of the image of the connecting class under a morphism from the kernel of the sequence to
`Ω_{X/k}`. For example, let `D` be an effective Cartier divisor on `X`, `M` a line bundle and
`φ : M(-D) ⟶ Ω_{X/k}` a morphism, and let `p` be a global section of `M|_D` with a lift to `M` on
a nonempty open neighbourhood `U` of `D`. For the sequence `0 ⟶ M(-D) ⟶ M ⟶ M|_D ⟶ 0`, take `V`
the complement of `D`, the given lift on `U` and the lift zero on `V`.

## Main results

* `mayerVietorisBoundaryLinear_eq_repartitionToRelativeDifferentialsCohomologyOne`: the
  Mayer–Vietoris class of `ω` is the class of every repartition with the principal parts of the
  coefficient of `ω` in the basis `dt` at the points outside `V`, and with zero principal parts at
  the points of `V`, for the divisor of `dt`.
* `relativeDifferentialsResidueTrace_mayerVietorisBoundaryLinear`: the residue trace of the
  Mayer–Vietoris class of `ω` is the sum over the points outside `V` of the local components at
  `1` of the Weil differential attached to `ω`.
* `relativeDifferentialsResidueTrace_cohomologyMap_cohomologyδ`: the same formula for the image
  in `H¹(X, Ω_{X/k})`, under a morphism to `Ω_{X/k}`, of a connecting class with given local lifts.
* `relativeDifferentialsResidueTrace_mayerVietorisBoundaryLinear_of_eq_mul_inv_smul_D`: if every
  point `y` outside `V` has residue field separable over `k`, and `ω = (a_y / f_y) d f_y` for a
  rational function `f_y` of order `1` at `y` and a germ `a_y` at `y`, then the residue trace of
  the Mayer–Vietoris class of `ω` is the sum over these points of `Tr_{κ(y)/k} a_y(y)`.

## References

* J.-P. Serre, *Algebraic Groups and Class Fields*, Chapter II, Section 5, for the
  classes of repartitions.
* J. Tate, *Residues of differentials on curves*, Ann. Sci. École Norm. Sup. (4) 1 (1968),
  Section 3, Definition, p. 154, for the `k`-valued residue at a point with arbitrary residue
  field, and Theorem 2, p. 155, for its value at a rational point.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Theorem 4.3.2(d) and
  Remark 4.3.7(d), for the residue at a place of arbitrary degree.
* The proof of the comparison of a Mayer–Vietoris class with a repartition class is adapted from
  the proof by A. Delaval, J. Xu and S. Xu of the case of `dt / t` on the two standard charts of
  the projective line, the theorem
  `repartitionToRelativeDifferentialsCohomologyOne_singleRepartition_coordinateZeroPlace` in the
  namespace `projectiveLine`, which is a special case of it.
-/

public section

open CategoryTheory AlgebraicGeometry Order
open scoped IntermediateField

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsIntegral X] [IsNoetherian X] [X.IsSeparated]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
  (hdim : ∀ y : X, coheight y ≤ 1)
  [SheafOfModules.isInvertible X (X.relativeDifferentials k)]
  {t : X.functionField} (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ X.functionField]
  (hF : IsFunctionField k X.functionField) (hk : IsIntegrallyClosedIn k X.functionField)

/-- **A Mayer–Vietoris class as a repartition class.** Let `U` and `V` be open subsets covering the
curve `X`, with nonempty intersection, `ω` a differential on `U ∩ V`, and `K` the divisor of `dt`
for a separating function `t`. The Mayer–Vietoris class of `ω` is the class of `(r_P dt)_P` for
every repartition `r` such that, at each codimension-one point `y`, the class in `k(X) / 𝒪_X(K)_y`
of the entry of `r` at the place of `y` is `0` if `y` is in `V`, and the class of the coefficient
`ω / dt` if `y` is outside `V`. -/
theorem mayerVietorisBoundaryLinear_eq_repartitionToRelativeDifferentialsCohomologyOne
    (K : SchemeWeilDivisor X)
    (hK : ∀ y : CodimensionOnePoint X, WeilDivisor.coeff K y =
      weilDifferentialOrder hF hk (weilDifferentialOfSeparating hF ht).property
        (coe_weilDifferentialOfSeparating_ne_zero hF ht) (X.toPlace (k := k) (y : X)))
    (U V : X.Opens) [hne : Nonempty (U ⊓ V : X.Opens)] (hUV : U ⊔ V = ⊤)
    (ω : Γ(X.relativeDifferentials k, U ⊓ V)) (r : repartitionSpace k X.functionField)
    (hr : ∀ y : CodimensionOnePoint X, (y : X) ∈ V →
      (Submodule.Quotient.mk ((r : Place k X.functionField → X.functionField)
        (X.toPlace (k := k) (y : X))) : SchemeWeilDivisor.PrincipalPart K y) = 0)
    (hr' : ∀ y : CodimensionOnePoint X, (y : X) ∉ V →
      (Submodule.Quotient.mk ((r : Place k X.functionField → X.functionField)
        (X.toPlace (k := k) (y : X))) : SchemeWeilDivisor.PrincipalPart K y) =
      Submodule.Quotient.mk
        ((kaehlerBasisOfSeparating ht).coord () (rationalDifferential k (U ⊓ V) ω))) :
    mayerVietorisBoundaryLinear (X.relativeDifferentials k) U V hUV ω =
      repartitionToRelativeDifferentialsCohomologyOne ht hF hk hex hdim K hK r := by
  have : Nonempty U := hne.map fun x ↦ ⟨x.val, x.property.left⟩
  have : Nonempty V := hne.map fun x ↦ ⟨x.val, x.property.right⟩
  set f := (kaehlerBasisOfSeparating ht).coord () (rationalDifferential k (U ⊓ V) ω)
  let e := relativeDifferentialsIsoDivisorSheaf ht hF hk hdim K hK
  have hclosed := fun x : CodimensionOnePoint X ↦
    isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hdim x.property
  have hs : Scheme.rationalFunctionsEquiv (U ⊓ V)
      ((SchemeWeilDivisor.sheafι K).app (U ⊓ V) (e.hom.app (U ⊓ V) ω)) = f :=
    relativeDifferentialsIsoDivisorSheaf_hom_app ht hF hk hdim K hK (U ⊓ V) ω
  have hpp := SchemeWeilDivisor.principalPartsBoundary_eq_mayerVietorisBoundaryLinear k hclosed K
    U V hUV (SchemeWeilDivisor.repartitionToPrincipalParts hex hdim K r)
    (e.hom.app (U ⊓ V) ω) ((Scheme.rationalFunctionsEquiv U).symm f) 0 ?_ ?_ ?_
  · apply (Scheme.Modules.cohomologyBaseLinearEquivOfIso k e 1).injective
    rw [Scheme.Modules.cohomologyBaseLinearEquivOfIso_apply,
      Scheme.Modules.cohomologyBaseLinearEquivOfIso_apply,
      Scheme.Modules.coe_cohomologyMapBaseLinear,
      cohomologyMap_repartitionToRelativeDifferentialsCohomologyOne,
      SchemeWeilDivisor.repartitionToCohomologyOne_apply, hpp,
      ← Scheme.Modules.coe_cohomologyMapLinear, mayerVietorisBoundaryLinear_naturality]
  · apply (SchemeWeilDivisor.principalPartsSectionsEquiv K U).injective
    apply DFinsupp.ext
    intro x
    rw [SchemeWeilDivisor.toPrincipalParts_app_apply, SchemeWeilDivisor.principalPartAt_eq,
      LinearEquiv.apply_symm_apply, SchemeWeilDivisor.principalParts_presheaf_map_apply,
      SchemeWeilDivisor.repartitionToPrincipalParts_apply]
    by_cases hx : (x.val : X) ∈ V
    · rw [hr x.val hx, Submodule.Quotient.mk_eq_zero, ← hs]
      exact SchemeWeilDivisor.mem_stalkSubmodule.mpr (SchemeWeilDivisor.mem_sections.mp
        (SchemeWeilDivisor.sheafι_app_mem K (U ⊓ V) _) x.val ⟨x.property, hx⟩)
    · rw [hr' x.val hx]
  · apply (SchemeWeilDivisor.principalPartsSectionsEquiv K V).injective
    apply DFinsupp.ext
    intro x
    rw [SchemeWeilDivisor.principalParts_presheaf_map_apply,
      SchemeWeilDivisor.repartitionToPrincipalParts_apply]
    simp [hr x.val x.property]
  · apply (Scheme.rationalFunctionsEquiv (U ⊓ V)).injective
    refine hs.trans (Eq.symm ?_)
    refine (congrArg _ (mayerVietorisSectionsDifference_apply _ U V _ 0)).trans ?_
    refine (map_sub (Scheme.rationalFunctionsEquiv (U ⊓ V)) _ _).trans ?_
    -- The restriction in `rationalFunctionsEquiv_map` is the underlying additive map of the
    -- restriction of the presheaf of modules, so the two applications agree by definition.
    exact (congrArg₂ (· - ·)
      ((Scheme.rationalFunctionsEquiv_map (homOfLE inf_le_left) _).trans
        (LinearEquiv.apply_symm_apply _ f))
      ((congrArg _ (map_zero _)).trans (map_zero _))).trans (sub_zero f)

/-- **The residue trace of a Mayer–Vietoris class.** Let `U` and `V` be open subsets covering the
curve `X`, with nonempty intersection, and `ω` a differential on `U ∩ V`. The residue trace of the
Mayer–Vietoris class of `ω` in `H¹(X, Ω_{X/k})` is the sum, over the codimension-one points `y`
outside `V`, of the local components at `1` of the Weil differential attached to `ω` at the place
of `y`. -/
theorem relativeDifferentialsResidueTrace_mayerVietorisBoundaryLinear
    (U V : X.Opens) [Nonempty (U ⊓ V : X.Opens)] (hUV : U ⊔ V = ⊤)
    (ω : Γ(X.relativeDifferentials k, U ⊓ V)) :
    relativeDifferentialsResidueTrace hF hk hex hdim
        (mayerVietorisBoundaryLinear (X.relativeDifferentials k) U V hUV ω) =
      ∑ᶠ (y : CodimensionOnePoint X) (_ : (y : X) ∉ V),
        repartitionDualComponent (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hk ht
          (rationalDifferential k (U ⊓ V) ω) : Module.Dual k ↥(repartitionSpace k X.functionField))
          (X.toPlace (k := k) (y : X)) 1 := by
  classical
  let := weilDifferentialSpaceModule hF
  set η := rationalDifferential k (U ⊓ V) ω
  have hcoord : (kaehlerBasisOfSeparating ht).coord () η •
      KaehlerDifferential.D k X.functionField t = η := by
    simpa only [Fintype.sum_unique, PUnit.default_eq_unit, kaehlerBasisOfSeparating_apply,
      Module.Basis.coord_apply] using (kaehlerBasisOfSeparating ht).sum_repr η
  rw [mayerVietorisBoundaryLinear_eq_repartitionToRelativeDifferentialsCohomologyOne hex hdim ht
      hF hk (canonicalDivisorOfSeparating ht hF hk hdim hex)
      (coeff_canonicalDivisorOfSeparating ht hF hk hdim hex) U V hUV ω
      (V.repartitionOutside ((kaehlerBasisOfSeparating ht).coord () η))
      (fun _ hy ↦ by rw [V.repartitionOutside_apply_toPlace_of_mem _ hy,
        Submodule.Quotient.mk_zero])
      (fun _ hy ↦ by rw [V.repartitionOutside_apply_toPlace_of_notMem _ hy]),
    relativeDifferentialsResidueTrace_eq_finsum_residue,
    ← finsum_comp_equiv (CodimensionOnePoint.equivPlace (k := k) hex hdim)]
  refine finsum_congr fun y ↦ ?_
  rw [CodimensionOnePoint.equivPlace_apply, finsum_eq_if]
  by_cases hy : (y : X) ∈ V
  · rw [V.repartitionOutside_apply_toPlace_of_mem _ hy]
    simp [hy, repartitionDualComponent_apply]
  · rw [V.repartitionOutside_apply_toPlace_of_notMem _ hy, hcoord, ite_eq_left hy]

/-- **The residue trace of a connecting class.** Let `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be a short exact
sequence of modules on the curve `X`, `φ : M₁ ⟶ Ω_{X/k}` a morphism, and `p` a global section of
`M₃` with lifts `qU` and `qV` to `M₂` over open subsets `U` and `V` covering `X`, with nonempty
intersection, whose difference on `U ∩ V` is the image of a section `s` of `M₁`. The residue trace
of the image under `φ` of the connecting class of `p` is the sum, over the codimension-one points
`y` outside `V`, of the local components at `1` of the Weil differential attached to `φ(s)` at the
place of `y`. -/
theorem relativeDifferentialsResidueTrace_cohomologyMap_cohomologyδ
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (φ : S.X₁ ⟶ X.relativeDifferentials k)
    (U V : X.Opens) [Nonempty (U ⊓ V : X.Opens)] (hUV : U ⊔ V = ⊤)
    (s : Γ(S.X₁, U ⊓ V)) (p : Γ(S.X₃, ⊤)) (qU : Γ(S.X₂, U)) (qV : Γ(S.X₂, V))
    (hU : S.g.app U qU = S.X₃.presheaf.map U.leTop.op p)
    (hV : S.g.app V qV = S.X₃.presheaf.map V.leTop.op p)
    (hs : S.f.app (U ⊓ V) s = mayerVietorisSectionsDifference S.X₂ U V (qU, qV)) :
    relativeDifferentialsResidueTrace hF hk hex hdim
        (Scheme.Modules.cohomologyMap φ 1 (Scheme.Modules.cohomologyδ hS 0 1 rfl
          ((Scheme.Modules.cohomologyZeroEquiv S.X₃).symm p))) =
      ∑ᶠ (y : CodimensionOnePoint X) (_ : (y : X) ∉ V),
        repartitionDualComponent (kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hk ht
          (rationalDifferential k (U ⊓ V) (φ.app (U ⊓ V) s)) :
            Module.Dual k ↥(repartitionSpace k X.functionField))
          (X.toPlace (k := k) (y : X)) 1 := by
  rw [← mayerVietorisBoundaryLinear_eq_cohomologyδ hS U V hUV s p qU qV hU hV hs,
    ← Scheme.Modules.coe_cohomologyMapLinear, mayerVietorisBoundaryLinear_naturality,
    relativeDifferentialsResidueTrace_mayerVietorisBoundaryLinear hex hdim ht hF hk]

/-- **The residue formula for simple poles.** Let `U` and `V` be open subsets covering the curve
`X`, with nonempty intersection, and `ω` a differential on `U ∩ V` with at most a simple pole at
each codimension-one point `y` outside `V`, in this sense: the residue field of `y` is separable
over `k`, and `ω = (a_y / f_y) d f_y` for a rational function `f_y` of order `1` at `y` and a germ
`a_y` of a function at `y`. The residue trace of the Mayer–Vietoris class of `ω` in
`H¹(X, Ω_{X/k})` is the sum over these points of the traces `Tr_{κ(y)/k} a_y(y)`. -/
theorem relativeDifferentialsResidueTrace_mayerVietorisBoundaryLinear_of_eq_mul_inv_smul_D
    (U V : X.Opens) [Nonempty (U ⊓ V : X.Opens)] (hUV : U ⊔ V = ⊤)
    (ω : Γ(X.relativeDifferentials k, U ⊓ V)) (f : CodimensionOnePoint X → X.functionField)
    (a : ∀ y : CodimensionOnePoint X, X.presheaf.stalk (y : X))
    (hsep : ∀ y : CodimensionOnePoint X, (y : X) ∉ V →
      Algebra.IsSeparable k (X.residueField (y : X)))
    (hf : ∀ y : CodimensionOnePoint X, (y : X) ∉ V → X.ord (f y) (y : X) = 1)
    (hω : ∀ y : CodimensionOnePoint X, (y : X) ∉ V → rationalDifferential k (U ⊓ V) ω =
      (algebraMap (X.presheaf.stalk (y : X)) X.functionField (a y) * (f y)⁻¹) •
        KaehlerDifferential.D k X.functionField (f y)) :
    relativeDifferentialsResidueTrace hF hk hex hdim
        (mayerVietorisBoundaryLinear (X.relativeDifferentials k) U V hUV ω) =
      ∑ᶠ (y : CodimensionOnePoint X) (_ : (y : X) ∉ V),
        Algebra.trace k (X.residueField (y : X)) (X.residue (y : X) (a y)) := by
  obtain ⟨t, ht, _⟩ := exists_transcendental_and_isSeparable_adjoin_of_isInvertible hF
  rw [relativeDifferentialsResidueTrace_mayerVietorisBoundaryLinear hex hdim ht hF hk]
  refine finsum_congr fun y ↦ finsum_congr fun hy ↦ ?_
  have := hsep y hy
  rw [hω y hy, repartitionDualComponent_toPlace_mul_inv_smul_D ht hF hk y (hf y hy)]

end

end TauCeti.AlgebraicGeometry
