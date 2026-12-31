/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Trace.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.ConnectedComponents.MayerVietoris
public import TauCeti.AlgebraicGeometry.Modules.Differentials.SimplePole.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Trace.MayerVietoris
import TauCeti.AlgebraicGeometry.Modules.Differentials.SimplePole.Rational
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.Topology.Sets.Opens

/-!
# The residue trace of a differential with simple poles

Let `X` be a smooth proper curve over a field `k`, not necessarily connected, and let `U` and `V` be
open subsets covering `X`. A differential `ω` on `U ∩ V` has a Mayer–Vietoris class in
`H¹(X, Ω_{X/k})`. Suppose that at each point `y` outside `V` the residue field `κ(y)` is separable
over `k` and `ω` has at most a simple pole, with residue `c_y ∈ κ(y)`. We show that the residue
trace `H¹(X, Ω_{X/k}) ⟶ k` sends the class of `ω` to `∑_y Tr_{κ(y)/k}(c_y)`, the sum over the points
`y` outside `V`.

For a connected curve the trace is the residue trace over the field of constants
`k' = Γ(X, 𝒪_X)` followed by `Tr_{k'/k}`, and the statement follows from the residue formula over
`k'` and the transitivity of traces. In general one sums over the connected components of `X`.

## Main results

* `relativeDifferentialsResidueTraceOverGroundField_mayerVietorisBoundaryLinear`: the residue trace
  of the Mayer–Vietoris class of a differential with simple poles is the sum of the traces of its
  residues.
* `relativeDifferentialsResidueTraceOverGroundFieldOfConnected_eq_finsum_trace_residue`: the same
  for the residue trace of a connected curve.

## References

* J.-P. Serre, *Algebraic Groups and Class Fields*, Chapter II, for the
  duality pairing given by residues, over an algebraically closed field.
* J. Tate, *Residues of differentials on curves*, Ann. Sci. École Norm. Sup. (4) 1 (1968), 149–159:
  Section 3, Theorem 2, p. 155, for the residue as a coefficient at a rational point, and Section 4,
  Theorem 5, pp. 158–159, for duality with the trace given by residues.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]

section Connected

variable [ConnectedSpace X]

/-- The trace formula on a connected curve, with a sum over the points of codimension one and
traces through the field of constants. -/
private theorem trace_mayerVietoris_eq_trace_finsum (U V : X.Opens) [Nonempty (U ⊓ V : X.Opens)]
    (hUV : U ⊔ V = ⊤) (ω : Γ(X.relativeDifferentials k, U ⊓ V)) (c : ∀ y : X, X.residueField y)
    (hsep : ∀ y ∉ V, Algebra.IsSeparable k (X.residueField y))
    (hc : ∀ y ∉ V, HasAtMostSimplePoleWithResidue k ω y (c y)) :
    letI := curveConstantsField k X
    letI := curveConstantsAlgebra k X
    letI := curveConstantsOver X
    relativeDifferentialsResidueTraceOverGroundFieldOfConnected
        (mayerVietorisBoundaryLinear (X.relativeDifferentials k) U V hUV ω) =
      Algebra.trace k Γ(X, ⊤) (∑ᶠ (y : CodimensionOnePoint X) (_ : (y : X) ∉ V),
        Algebra.trace Γ(X, ⊤) (X.residueField (y : X)) (c y)) := by
  have := Scheme.IsCurveOver.of_smooth_of_connected k X
  let _ := curveConstantsField k X
  let _ := curveConstantsAlgebra k X
  let _ := curveConstantsOver X
  have := isCurveOver_curveConstants k X
  have := finite_curveConstants k X
  have := Scheme.IsCurveOver.isNoetherian k X
  have hsep' (y : X) (hy : y ∉ V) : Algebra.IsSeparable Γ(X, ⊤) (X.residueField y) := by
    have := hsep y hy
    have := Scheme.isScalarTower_globalSections_residueField k y
    exact Algebra.isSeparable_tower_top_of_isSeparable k _ _
  have key (y : CodimensionOnePoint X) (hy : (y : X) ∉ V) :=
    have := hsep' y hy
    ((hc y hy).hom_app (relativeDifferentialsCurveConstantsIso k X).hom fun W g ↦
      relativeDifferentialsCurveConstantsIso_hom_app_d k X (.op W) g).exists_rationalDifferential_eq
  choose! f a hf _ hω hac using key
  rw [relativeDifferentialsResidueTraceOverGroundFieldOfConnected_mayerVietorisBoundaryLinear_of_eq
    U V hUV ω f a (fun y ↦ hsep' y) hf hω]
  exact congrArg _ (finsum_congr fun y ↦ finsum_congr_Prop rfl fun hy ↦
    congrArg (Algebra.trace Γ(X, ⊤) (X.residueField (y : X))) (hac y hy))

/-- **The residue trace of a differential with simple poles, connected case.** Let `X` be a
connected smooth proper curve over a field `k`, let `U` and `V` be open subsets covering `X`, and
`ω` a differential on `U ∩ V`. Suppose that at each point `y` outside `V` the residue field `κ(y)`
is separable over `k` and `ω` has at most a simple pole, with residue `c_y`. Then the residue trace
of the Mayer–Vietoris class of `ω` is `∑_y Tr_{κ(y)/k}(c_y)`, the sum over the points outside
`V`. -/
theorem relativeDifferentialsResidueTraceOverGroundFieldOfConnected_eq_finsum_trace_residue
    (U V : X.Opens) (hUV : U ⊔ V = ⊤) (ω : Γ(X.relativeDifferentials k, U ⊓ V))
    (c : ∀ y : X, X.residueField y)
    (hsep : ∀ y ∉ V, Algebra.IsSeparable k (X.residueField y))
    (hc : ∀ y ∉ V, HasAtMostSimplePoleWithResidue k ω y (c y)) :
    relativeDifferentialsResidueTraceOverGroundFieldOfConnected
        (mayerVietorisBoundaryLinear (X.relativeDifferentials k) U V hUV ω) =
      ∑ᶠ (y : X) (_ : y ∉ V), Algebra.trace k (X.residueField y) (c y) := by
  have := Scheme.IsCurveOver.of_smooth_of_connected k X
  by_cases hU : Nonempty U
  · have hgen := genericPoint_mem_of_hasAtMostSimplePoleWithResidue hc
    have : Nonempty (U ⊓ V : X.Opens) := ⟨⟨_, Scheme.genericPoint_mem U, hgen⟩⟩
    have := Scheme.IsCurveOver.isNoetherian k X
    have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one k (X := X)).le
    have hdim (y : X) (hy : y ∉ V) : Order.coheight y = 1 :=
      (Scheme.coheight_eq_one_iff_ne_genericPoint hX).mpr fun h ↦ hy (h ▸ hgen)
    have : Nonempty V := ⟨⟨_, hgen⟩⟩
    have hinj := Subtype.val_injective (p := fun x : X ↦ Order.coheight x = 1)
    let _ := curveConstantsField k X
    let _ := curveConstantsAlgebra k X
    let _ := curveConstantsOver X
    rw [trace_mayerVietoris_eq_trace_finsum U V hUV ω c hsep hc]
    refine ((Algebra.trace k Γ(X, ⊤)).toAddMonoidHom.map_finsum_mem _
      (CodimensionOnePoint.finite_setOfPred_notMem V)).trans ?_
    exact finsum_mem_eq_of_bijOn (t := {y : X | y ∉ V}) Subtype.val
      ⟨fun _ hy ↦ hy, hinj.injOn, fun y hy ↦ ⟨⟨y, hdim y hy⟩, hy, rfl⟩⟩
      fun y _ ↦
        have := Scheme.isScalarTower_globalSections_residueField k (y : X)
        TauCeti.Algebra.trace_trace_of_free (A := Γ(X, ⊤)) (c y)
  · -- If `U` is empty, then `ω = 0` and there is no point outside `V`.
    have hU' : U = ⊥ := TopologicalSpace.Opens.eq_bot_of_not_nonempty hU
    have hV : V = ⊤ := by rwa [hU', bot_sup_eq] at hUV
    have : IsEmpty (U ⊓ V : X.Opens) := by
      rw [hU', bot_inf_eq]
      exact TopologicalSpace.Opens.isEmpty_bot
    rw [section_ext_of_isEmpty ω 0, map_zero, map_zero]
    exact (finsum_mem_eq_zero_of_forall_eq_zero (s := {y : X | y ∉ V}) fun y hy ↦
      (hy (hV ▸ TopologicalSpace.Opens.mem_top y)).elim).symm

end Connected

/-- The component at `C` of the trace formula: the trace on `C` of the class of the restriction of
`ω` is the sum over the points of `C` outside `V`. -/
private theorem trace_component_eq_finsum (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (ω : Γ(X.relativeDifferentials k, U ⊓ V)) (c : ∀ y : X, X.residueField y)
    (hsep : ∀ y ∉ V, Algebra.IsSeparable k (X.residueField y))
    (hc : ∀ y ∉ V, HasAtMostSimplePoleWithResidue k ω y (c y)) (C : ConnectedComponents X) :
    haveI : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    relativeDifferentialsResidueTraceOverGroundFieldOfConnected
        (cohomologyDifferentialsConnectedComponentsLinearEquiv k 1
          (mayerVietorisBoundaryLinear (X.relativeDifferentials k) U V hUV ω) C) =
      ∑ᶠ y ∈ {y : X | y ∉ V} ∩ ConnectedComponents.mk ⁻¹' {C},
        Algebra.trace k (X.residueField y) (c y) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let j := Scheme.Opens.ι C.opens
  rw [cohomologyDifferentialsConnectedComponentsLinearEquiv_apply,
    cohomologyConnectedComponentsLinearEquiv_mayerVietorisBoundaryLinear,
    cohomologyBaseLinearEquivOfIso_apply, cohomologyMapBaseLinear_apply,
    ← cohomologyMapLinear_apply]
  refine (congrArg _ (mayerVietorisBoundaryLinear_naturality _ (j ⁻¹ᵁ U) (j ⁻¹ᵁ V)
    (j.preimage_sup_eq_top hUV) (relativeDifferentialsRestrictIso k j).hom _)).trans ?_
  refine (relativeDifferentialsResidueTraceOverGroundFieldOfConnected_eq_finsum_trace_residue
    (j ⁻¹ᵁ U) (j ⁻¹ᵁ V) (j.preimage_sup_eq_top hUV) _ (fun x ↦ j.residueFieldMap x (c (j x)))
    (fun x hx ↦ ?_) fun x hx ↦
      j.hasAtMostSimplePoleWithResidue_restrict k (hc (j x) hx)).trans ?_
  · have := hsep (j x) hx
    exact AlgEquiv.Algebra.isSeparable (j.residueFieldAlgEquivOfIsIsoResidueFieldMap k x)
  · rw [← ConnectedComponents.coe_opens, ← Scheme.Opens.range_ι,
      ← Set.image_preimage_eq_inter_range, finsum_mem_image j.isOpenEmbedding.injective.injOn]
    refine finsum_congr fun x ↦ finsum_congr_Prop rfl fun _ ↦ ?_
    rw [← j.residueFieldAlgEquivOfIsIsoResidueFieldMap_apply k x, Algebra.trace_eq_of_algEquiv]

/-- **The residue trace of a differential with simple poles.** Let `X` be a smooth proper curve over
a field `k`, not necessarily connected, let `U` and `V` be open subsets covering `X`, and `ω` a
differential on `U ∩ V`. Suppose that at each point `y` outside `V` the residue field `κ(y)` is
separable over `k` and `ω` has at most a simple pole, with residue `c_y`. Then the residue trace
`H¹(X, Ω_{X/k}) ⟶ k` sends the Mayer–Vietoris class of `ω` to `∑_y Tr_{κ(y)/k}(c_y)`, the sum over
the points `y` outside `V`. -/
theorem relativeDifferentialsResidueTraceOverGroundField_mayerVietorisBoundaryLinear
    (U V : X.Opens) (hUV : U ⊔ V = ⊤) (ω : Γ(X.relativeDifferentials k, U ⊓ V))
    (c : ∀ y : X, X.residueField y)
    (hsep : ∀ y ∉ V, Algebra.IsSeparable k (X.residueField y))
    (hc : ∀ y ∉ V, HasAtMostSimplePoleWithResidue k ω y (c y)) :
    relativeDifferentialsResidueTraceOverGroundField
        (mayerVietorisBoundaryLinear (X.relativeDifferentials k) U V hUV ω) =
      ∑ᶠ (y : X) (_ : y ∉ V), Algebra.trace k (X.residueField y) (c y) := by
  by_cases hX : ConnectedSpace X
  · rw [relativeDifferentialsResidueTraceOverGroundField_eq_of_connected,
      relativeDifferentialsResidueTraceOverGroundFieldOfConnected_eq_finsum_trace_residue
        U V hUV ω c hsep hc]
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have hdim : topologicalKrullDim X ≤ 1 :=
    (relativeDimensionLE_iff_of_field (d := 1) (X ↘ Spec (.of k))).mp inferInstance
  have hfin : {y : X | y ∉ V}.Finite :=
    V.isOpen.isClosed_compl.finite_of_subset_closedPoints fun y hy ↦
      isClosed_singleton_of_topologicalKrullDim_le_one_of_notMem_genericPoints hdim
        (hc y hy).notMem_genericPoints
  let := Fintype.ofFinite (ConnectedComponents X)
  rw [relativeDifferentialsResidueTraceOverGroundField_apply_of_not_connected hX]
  refine Eq.trans ?_ (TauCeti.finsum_mem_fiberwise_of_mapsTo (g := ConnectedComponents.mk)
    (t := Set.univ) (fun _ _ ↦ Set.mem_univ _) (hfin.inter_of_left _))
  rw [finsum_mem_univ, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun C _ ↦ trace_component_eq_finsum U V hUV ω c hsep hc C

end TauCeti.AlgebraicGeometry
