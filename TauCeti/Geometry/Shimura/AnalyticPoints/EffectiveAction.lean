/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.AnalyticPoints.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.CenterQuotient
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NeatLevel.Basic
public import TauCeti.Topology.Algebra.GroupAction.Effective
import TauCeti.Geometry.Shimura.AnalyticPoints.Map
import TauCeti.Geometry.Shimura.ShimuraData.ProperAction
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.ClassSet
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SArithmetic.RealPoints
import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree
import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# The effective action of the arithmetic groups of a Shimura datum

Let `(G, X)` be a pure Shimura datum, `K` a compact subgroup of `G(𝔸_f)` and `a ∈ G(𝔸_f)`. The
piece of `Sh_K(G, X)` over the double coset of `a` is `Γ_a\X`, for `Γ_a = G(ℚ) ∩ a K a⁻¹`. The group
`Γ_a` itself need not act properly discontinuously on `X`: the central elements act trivially, and
`Γ_a ∩ Z(ℚ)` can be infinite, for instance for a torus or for the restriction of scalars of `GL₂`
from a real quadratic field. This file shows that the image `Γ_a^eff` of `Γ_a` in the permutations
of `X` does act properly discontinuously. It is written as the quotient
`Γ_a ⧸ (MulAction.toPermHom Γ_a X).ker`.

The proof passes to the adjoint group. The image of `Γ_a` in `G^ad(ℚ)` lies in the arithmetic group
of a compact level, so it is discrete in `G^ad(ℝ)`, which acts properly on `X^ad`. The map
`X → X^ad` is continuous and equivariant, and an element of `Γ_a` with trivial image in `G^ad(ℚ)` is
central, so that it acts trivially on `X`.

If `K` is neat, then an element of `Γ_a` fixing a point of `X` has an image in `G^ad(ℚ)` which is
neat and of finite order. This image is trivial, and the element is central. Hence `Γ_a^eff` acts
freely, `X → Γ_a\X` is a covering map with group `Γ_a^eff`, and for open `K` the maps
`X → Sh_K(G, X)`, `x ↦ [x, a]_K`, are local homeomorphisms.

All statements concern the full conjugacy class `X`, which can be disconnected, and its topology.
No complex structure appears here.

## Main results

* `TauCeti.Shimura.PureDatum.properlyDiscontinuousSMul_levelArithmetic`: if `G` has trivial center,
  then `Γ_a` acts properly discontinuously on `X`.
* `TauCeti.Shimura.PureDatum.properlyDiscontinuousSMul_effective`: in general `Γ_a^eff` acts
  properly discontinuously on `X`. In particular its stabilizers are finite.
* `TauCeti.Shimura.PureDatum.smul_eq_iff_isCentralPoint`: if `K` is neat, an element of `Γ_a` fixing
  some point of `X` is central, and conversely.
* `TauCeti.Shimura.PureDatum.isCancelSMul_effective`: if `K` is neat, `Γ_a^eff` acts freely on `X`.
* `TauCeti.Shimura.PureDatum.isQuotientCoveringMap_quotientMk`: if `K` is neat, `X → Γ_a\X` is a
  covering map with group `Γ_a^eff`.
* `TauCeti.Shimura.AnalyticPoints.t2Space`: `Sh_K(G, X)` is Hausdorff for compact open `K`.
* `TauCeti.Shimura.AnalyticPoints.isLocalHomeomorph_mk`: if `K` is also neat, `x ↦ [x, a]_K` is a
  local homeomorphism.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Proposition 3.1,
  3.5 and 3.6, pp. 32–35, and Lemma 5.13, pp. 57–58.
-/

public section

open CategoryTheory MulAction Topology

open scoped TauCeti.PointTopology TensorProduct

namespace TauCeti.Shimura

open AdelicPoints

variable {D : PureDatum} {K : Subgroup D.FiniteAdelicPoints}

namespace PureDatum

/-! ### Groups with trivial center -/

/-- **Arithmetic groups in a group with trivial center act properly discontinuously.** If `G` has
trivial center and `K` is compact, then `Γ_a = G(ℚ) ∩ a K a⁻¹` acts properly discontinuously on
`X`. -/
theorem properlyDiscontinuousSMul_levelArithmetic [IsIso D.toAdjoint]
    (hK : IsCompact (K : Set D.FiniteAdelicPoints)) (a : D.FiniteAdelicPoints) :
    ProperlyDiscontinuousSMul (levelArithmetic a K) D.Point := by
  let r : D.RationalPoints →*
      WithConv (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj →ₐ[ℝ] ℝ) :=
    AlgHom.pointsBaseChange ℝ
  let Λ : Subgroup (WithConv (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj →ₐ[ℝ] ℝ)) :=
    (levelArithmetic a K).map r
  -- The image `Λ` of `Γ_a` in the real points is discrete, and the real points act properly.
  have : DiscreteTopology Λ := discreteTopology_map_pointsBaseChange_iff.2
    (discreteTopology_map_rationalToReal_levelArithmetic a hK)
  have : ProperlyDiscontinuousSMul Λ D.Point :=
    Λ.properlyDiscontinuousSMul_iff_discreteTopology.2 this
  exact Function.Injective.properlyDiscontinuousSMul
    (f := fun γ : levelArithmetic a K ↦ (⟨r γ.val, γ.val, γ.property, rfl⟩ : Λ))
    (fun γ γ' h ↦ Subtype.ext (AlgHom.pointsBaseChange_injective ℝ (congrArg Subtype.val h)))
    fun γ x ↦ by rw [Subgroup.mk_smul, Subgroup.smul_def, rational_smul_def]

/-- If `G` has trivial center and `K` is compact, then an element of `Γ_a` with a fixed point in `X`
has finite order. -/
theorem isOfFinOrder_of_smul_eq [IsIso D.toAdjoint]
    (hK : IsCompact (K : Set D.FiniteAdelicPoints)) {a : D.FiniteAdelicPoints}
    {γ : D.RationalPoints} (hγ : γ ∈ levelArithmetic a K) {x : D.Point} (hx : γ • x = x) :
    IsOfFinOrder γ :=
  have := properlyDiscontinuousSMul_levelArithmetic hK a
  (levelArithmetic a K).isOfFinOrder_of_mem_of_smul_eq hγ hx

/-! ### The effective image -/

/-- **The effective action is properly discontinuous.** For compact `K`, the image `Γ_a^eff` of
`Γ_a = G(ℚ) ∩ a K a⁻¹` in the permutations of `X` acts properly discontinuously on `X`. -/
theorem properlyDiscontinuousSMul_effective
    (hK : IsCompact (K : Set D.FiniteAdelicPoints)) (a : D.FiniteAdelicPoints) :
    ProperlyDiscontinuousSMul
      (levelArithmetic a K ⧸ (toPermHom (levelArithmetic a K) D.Point).ker) D.Point := by
  let π := D.toAdjoint
  let Δ := levelArithmetic (π.mapFiniteAdelicPoints a)
    (K.map (π.mapFiniteAdelicPoints : D.FiniteAdelicPoints →* D.adjoint.FiniteAdelicPoints))
  have : ProperlyDiscontinuousSMul Δ D.adjoint.Point :=
    properlyDiscontinuousSMul_levelArithmetic (hK.image π.mapFiniteAdelicPoints.continuous_toFun) _
  let φ : levelArithmetic a K →* Δ :=
    (π.mapRationalPoints.comp (levelArithmetic a K).subtype).codRestrict Δ fun γ ↦
      π.mapRationalPoints_mem_levelArithmetic γ.property
  refine properlyDiscontinuousSMul_quotientKerToPermHom φ
    ⟨π.mapPoint, fun γ x ↦ by simp only [φ, Subgroup.smul_def, π.mapPoint_smul,
      MonoidHom.codRestrict_apply, MonoidHom.comp_apply, Subgroup.subtype_apply]⟩
    π.continuous_mapPoint fun γ hγ ↦ ?_
  simp only [mem_ker_toPermHom_iff, Subgroup.smul_def]
  exact smul_of_isCentralPoint
    (D.toAdjoint_mapRationalPoints_eq_one_iff.1 (congrArg Subtype.val (MonoidHom.mem_ker.1 hγ)))

/-- For compact `K` the space `Γ_a\X` is Hausdorff. -/
theorem t2Space_orbitRelQuotient_levelArithmetic (hK : IsCompact (K : Set D.FiniteAdelicPoints))
    (a : D.FiniteAdelicPoints) : T2Space (orbitRel.Quotient (levelArithmetic a K) D.Point) :=
  have := properlyDiscontinuousSMul_effective hK a
  (effectiveOrbitHomeomorph (levelArithmetic a K) D.Point).symm.t2Space

/-! ### Neat levels -/

section Neat

variable {L : Type*} [Field L] [Algebra ℚ L] [IsAlgClosed L]

/-- **Point stabilizers at a neat level are central.** Let `K` be compact and neat. An element of
`Γ_a = G(ℚ) ∩ a K a⁻¹` fixes a given point of `X` exactly when it is central in `G`. -/
theorem smul_eq_iff_isCentralPoint (hK : IsCompact (K : Set D.FiniteAdelicPoints))
    (hL : IsNeatLevel L K) {a : D.FiniteAdelicPoints} {γ : D.RationalPoints}
    (hγ : γ ∈ levelArithmetic a K) {x : D.Point} :
    γ • x = x ↔ HopfAlgebra.IsCentralPoint γ := by
  refine ⟨fun hx ↦ ?_, fun h ↦ smul_of_isCentralPoint h x⟩
  have : CharZero L := algebraRat.charZero L
  -- The image of `γ` in the adjoint group fixes the image of `x`, so it has finite order. It is
  -- also neat, and therefore trivial.
  have hfin : IsOfFinOrder (D.toAdjoint.mapRationalPoints γ) :=
    isOfFinOrder_of_smul_eq (hK.image D.toAdjoint.mapFiniteAdelicPoints.continuous_toFun)
      (D.toAdjoint.mapRationalPoints_mem_levelArithmetic hγ) (x := D.toAdjoint.mapPoint x)
      (by rw [← Hom.mapPoint_smul, hx])
  rw [Hom.mapRationalPoints_apply] at hfin
  exact D.toAdjoint_mapRationalPoints_eq_one_iff.1 <| (Hom.mapRationalPoints_apply _ _).trans <|
    hL.mapDomain_eq_one_of_isOfFinOrder D.toAdjoint.comap.hom hγ hfin

/-- For compact neat `K`, the kernel of the action of `Γ_a` on `X` consists of its central
elements. -/
theorem mem_ker_toPermHom_levelArithmetic_iff (hK : IsCompact (K : Set D.FiniteAdelicPoints))
    (hL : IsNeatLevel L K) {a : D.FiniteAdelicPoints} {γ : levelArithmetic a K} :
    γ ∈ (toPermHom (levelArithmetic a K) D.Point).ker ↔ HopfAlgebra.IsCentralPoint γ.val := by
  simp only [mem_ker_toPermHom_iff, Subgroup.smul_def]
  obtain ⟨x⟩ := (inferInstance : Nonempty D.Point)
  exact ⟨fun h ↦ (smul_eq_iff_isCentralPoint hK hL γ.property).1 (h x), smul_of_isCentralPoint⟩

/-- **The effective action at a neat level is free.** For compact neat `K`, the image `Γ_a^eff` of
`Γ_a` in the permutations of `X` acts on `X` with trivial point stabilizers. -/
theorem isCancelSMul_effective (hK : IsCompact (K : Set D.FiniteAdelicPoints))
    (hL : IsNeatLevel L K) (a : D.FiniteAdelicPoints) :
    IsCancelSMul (levelArithmetic a K ⧸ (toPermHom (levelArithmetic a K) D.Point).ker) D.Point :=
  isCancelSMul_quotientKerToPermHom_iff.2 fun _ ↦ Subgroup.ext fun γ ↦ by
    rw [mem_stabilizer_iff, Subgroup.smul_def, smul_eq_iff_isCentralPoint hK hL γ.property,
      mem_ker_toPermHom_levelArithmetic_iff hK hL]

/-- **The uniformization at a neat level.** For compact neat `K`, the projection `X → Γ_a\X` is a
covering map with group `Γ_a^eff`. -/
theorem isQuotientCoveringMap_quotientMk (hK : IsCompact (K : Set D.FiniteAdelicPoints))
    (hL : IsNeatLevel L K) (a : D.FiniteAdelicPoints) :
    IsQuotientCoveringMap (Quotient.mk (orbitRel (levelArithmetic a K) D.Point))
      (levelArithmetic a K ⧸ (toPermHom (levelArithmetic a K) D.Point).ker) :=
  have := properlyDiscontinuousSMul_effective hK a
  have := isCancelSMul_effective hK hL a
  isQuotientMap_quotient_mk'.isQuotientCoveringMap_of_properlyDiscontinuousSMul
    (Quotient.eq''.trans (orbitRel_quotientKerToPermHom_iff _ _ _ _).symm)

end Neat

end PureDatum

/-! ### The analytic points -/

namespace AnalyticPoints

/-- **The space `Sh_K(G, X)` is Hausdorff** for every compact open level `K`. -/
theorem t2Space (hKc : IsCompact (K : Set D.FiniteAdelicPoints))
    (hKo : IsOpen (K : Set D.FiniteAdelicPoints)) : T2Space (AnalyticPoints D K) := by
  let rep : ClassSet K → D.FiniteAdelicPoints := Quotient.out
  have (c : ClassSet K) :
      T2Space (orbitRel.Quotient (levelArithmetic (rep c) K) D.Point) :=
    PureDatum.t2Space_orbitRelQuotient_levelArithmetic hKc (rep c)
  refine (LocallySymmetricSpace.sigmaFiberHomeomorph hKo rep ?_).t2Space
  convert Function.bijective_id with c
  exact Quotient.out_eq c

/-- **`X` is a local model of `Sh_K(G, X)` at a neat level.** For compact open neat `K` and
`a ∈ G(𝔸_f)`, the map `X → Sh_K(G, X)`, `x ↦ [x, a]_K`, is a local homeomorphism. -/
theorem isLocalHomeomorph_mk {L : Type*} [Field L] [Algebra ℚ L] [IsAlgClosed L]
    (hKc : IsCompact (K : Set D.FiniteAdelicPoints))
    (hKo : IsOpen (K : Set D.FiniteAdelicPoints)) (hL : IsNeatLevel L K)
    (a : D.FiniteAdelicPoints) :
    IsLocalHomeomorph fun x : D.Point ↦ LocallySymmetricSpace.mk K x a := by
  convert (LocallySymmetricSpace.isOpenEmbedding_fiberMap hKo a).isLocalHomeomorph.comp
    (PureDatum.isQuotientCoveringMap_quotientMk hKc hL a).isLocalHomeomorph using 1
  ext x
  exact (LocallySymmetricSpace.fiberMap_mk a x).symm

end AnalyticPoints

end TauCeti.Shimura
