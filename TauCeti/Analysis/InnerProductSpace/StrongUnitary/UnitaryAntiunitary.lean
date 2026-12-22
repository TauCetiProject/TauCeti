/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.StrongUnitary.Projective
public import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.UnitaryAntiunitary.Topology
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.MetricSpace.Polish.OpenCover

/-!
# The unitary–antiunitary group and its projective quotient as Polish groups

For a complex Hilbert space `H`, the unitary–antiunitary group `UA(H)`
(`TauCeti.unitaryAntiunitary H`) carries the strong operator topology. This file compares it with
the strong unitary group `U(H)_s` (`TauCeti.StrongUnitary ℂ H`) and proves that it is Polish when
`H` is separable. It then compares the projective unitary group `PU(H)` with the projective
unitary–antiunitary group `PUA(H)` (`TauCeti.ProjectiveUnitaryAntiunitary H`) and proves that
`PUA(H)` is Polish when `H` is separable.

The inclusion `U(H)_s → UA(H)` of the unitary operators is a homomorphism onto the even part, the
kernel of the grade, which is clopen; and both groups carry the topology of pointwise convergence.
Hence the inclusion is an open and closed embedding: `UA(H)` is topologically the union of two
open copies of `U(H)_s`, the even elements and, if `H ≠ 0`, the odd ones.

Forgetting the complex structure, `UA(H)` is a subgroup of the real-linear isometric
equivalences of `H`, that is of the strong unitary group of the underlying real Hilbert space
`H_ℝ`. In that group it is closed, being cut out by complex linearity or conjugate linearity,
both closed conditions under pointwise convergence. Since `U(H_ℝ)_s` is Polish for separable `H`,
so is `UA(H)`.

Passing to the quotients by the scalar circle, the inclusion descends to an injective homomorphism
`PU(H) → PUA(H)` from the projective unitary group onto the even part of the projective
unitary–antiunitary group, again an open and closed embedding. Translating its image, which is
Polish for separable `H`, gives every point of `PUA(H)` a completely metrizable open
neighbourhood, so `PUA(H)` is Polish too.

## Main definitions

* `TauCeti.unitaryAntiunitary.ofStrongUnitary`: the inclusion `U(H)_s →* UA(H)`.
* `TauCeti.ProjectiveUnitary.toProjectiveUnitaryAntiunitary`: the induced map `PU(H) →* PUA(H)`.

## Main statements

* `TauCeti.unitaryAntiunitary.range_ofStrongUnitary`: its range is the even part.
* `TauCeti.unitaryAntiunitary.grade_ofStrongUnitary`: its values are even.
* `TauCeti.unitaryAntiunitary.isOpenEmbedding_ofStrongUnitary`,
  `TauCeti.unitaryAntiunitary.isClosedEmbedding_ofStrongUnitary`: it is an open and closed
  embedding.
* The instance `PolishSpace (TauCeti.unitaryAntiunitary H)` for separable `H`.
* `TauCeti.ProjectiveUnitary.toProjectiveUnitaryAntiunitary_injective`,
  `TauCeti.ProjectiveUnitary.range_toProjectiveUnitaryAntiunitary`: `PU(H)` is isomorphic to the
  even part of `PUA(H)`.
* `TauCeti.ProjectiveUnitary.grade_toProjectiveUnitaryAntiunitary`: the image of `PU(H)` is even.
* `TauCeti.ProjectiveUnitary.isOpenEmbedding_toProjectiveUnitaryAntiunitary`,
  `TauCeti.ProjectiveUnitary.isClosedEmbedding_toProjectiveUnitaryAntiunitary`: it is an open and
  closed embedding.
* The instance `PolishSpace (TauCeti.ProjectiveUnitaryAntiunitary H)` for separable `H`.

## References

* D. S. Freed, *On Wigner's theorem*, Geometry & Topology Monographs 18 (2012), 83–89.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer,
  1995, Theorem 3.11.
-/

public section

noncomputable section

open Topology
open scoped ComplexConjugate

namespace TauCeti

namespace unitaryAntiunitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H) in
/-- The inclusion of the strong unitary group `U(H)_s` into `UA(H)` as its even part. -/
def ofStrongUnitary : StrongUnitary ℂ H →* unitaryAntiunitary H :=
  (ofLinearIsometryEquiv H).comp StrongUnitary.linearIsometryEquiv.toMonoidHom

@[simp]
theorem ofStrongUnitary_apply (u : StrongUnitary ℂ H) (x : H) :
    (ofStrongUnitary H u : H ≃ₗᵢ[ℝ] H) x = u x := by
  simp [ofStrongUnitary]

/-- Every element of `UA(H)` coming from `U(H)_s` is even. -/
@[simp]
theorem grade_ofStrongUnitary (u : StrongUnitary ℂ H) : grade H (ofStrongUnitary H u) = 1 := by
  simp [ofStrongUnitary]

/-- The image of `U(H)_s` in `UA(H)` is the even part. -/
theorem range_ofStrongUnitary : (ofStrongUnitary H).range = (grade H).ker := by
  rw [← range_ofLinearIsometryEquiv]
  ext g
  simp only [MonoidHom.mem_range, ofStrongUnitary, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
  exact (StrongUnitary.linearIsometryEquiv.surjective.exists
    (p := (ofLinearIsometryEquiv H · = g))).symm

/-- The strong topology on `U(H)_s` is the subspace topology induced from `UA(H)`. -/
theorem isEmbedding_ofStrongUnitary : IsEmbedding (ofStrongUnitary H) := by
  refine (isEmbedding_coe.of_comp_iff).1 ?_
  convert StrongUnitary.isEmbedding_coe (𝕜 := ℂ) (H := H) using 1
  ext u x
  exact ofStrongUnitary_apply u x

/-- The inclusion `U(H)_s → UA(H)` is an open embedding onto the even part. -/
theorem isOpenEmbedding_ofStrongUnitary : IsOpenEmbedding (ofStrongUnitary H) :=
  ⟨isEmbedding_ofStrongUnitary, by
    rw [← MonoidHom.coe_range, range_ofStrongUnitary]
    exact isClopen_ker_grade.isOpen⟩

/-- The inclusion `U(H)_s → UA(H)` is a closed embedding onto the even part. -/
theorem isClosedEmbedding_ofStrongUnitary : IsClosedEmbedding (ofStrongUnitary H) :=
  ⟨isEmbedding_ofStrongUnitary, by
    rw [← MonoidHom.coe_range, range_ofStrongUnitary]
    exact isClopen_ker_grade.isClosed⟩

/-- For a separable complex Hilbert space `H`, the unitary–antiunitary group `UA(H)` is Polish. -/
instance [TopologicalSpace.SeparableSpace H] : PolishSpace (unitaryAntiunitary H) := by
  -- Embed `UA(H)` in the strong unitary group of the underlying real Hilbert space.
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let ι : unitaryAntiunitary H → StrongUnitary ℝ H :=
    fun g ↦ StrongUnitary.linearIsometryEquiv.symm (g : H ≃ₗᵢ[ℝ] H)
  have hι : IsEmbedding ι := by
    refine (StrongUnitary.isEmbedding_coe.of_comp_iff).1 ?_
    convert isEmbedding_coe (H := H) using 1
    ext g x
    exact StrongUnitary.linearIsometryEquiv_symm_apply _ x
  refine IsClosedEmbedding.polishSpace ⟨hι, ?_⟩
  have hrange : Set.range ι = {u : StrongUnitary ℝ H | (∀ (c : ℂ) (x : H), u (c • x) = c • u x) ∨
      ∀ (c : ℂ) (x : H), u (c • x) = conj c • u x} := by
    refine Set.Subset.antisymm ?_ fun u hu ↦ ?_
    · rintro _ ⟨g, rfl⟩
      simpa [ι] using mem_unitaryAntiunitary_iff.1 g.property
    · exact ⟨⟨StrongUnitary.linearIsometryEquiv u,
        mem_unitaryAntiunitary_iff.2 (by simpa using hu)⟩, by simp [ι]⟩
  rw [hrange, Set.ofPred_or]
  exact .union
    ((isClosed_setOfPred_map_smul H H id).preimage StrongUnitary.isEmbedding_coe.continuous)
    ((isClosed_setOfPred_map_smul H H conj).preimage StrongUnitary.isEmbedding_coe.continuous)

/-- The inclusion `U(H)_s → UA(H)` sends the scalar unitary `z • 1` to the scalar `z`. -/
@[simp]
theorem ofStrongUnitary_scalarHom (z : Circle) :
    ofStrongUnitary H (StrongUnitary.scalarHom z) = scalar H z := by
  ext x
  simp [StrongUnitary.scalarHom_apply, scalar_apply]

/-- The inclusion `U(H)_s → UA(H)` is injective. -/
theorem ofStrongUnitary_injective : Function.Injective (ofStrongUnitary H) :=
  isEmbedding_ofStrongUnitary.injective

/-- A unitary is a scalar in `UA(H)` exactly when it is a scalar in `U(H)_s`. -/
theorem comap_ofStrongUnitary_range_scalar :
    (scalar H).range.comap (ofStrongUnitary H) = (StrongUnitary.scalarHom (H := H)).range := by
  ext u
  simp only [Subgroup.mem_comap, MonoidHom.mem_range]
  refine exists_congr fun z ↦ ?_
  rw [← ofStrongUnitary_scalarHom, ofStrongUnitary_injective.eq_iff]

end unitaryAntiunitary

/-! ### The projective groups -/

namespace ProjectiveUnitary

open unitaryAntiunitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H) in
/-- The homomorphism `PU(H) →* PUA(H)` induced by the inclusion `U(H)_s → UA(H)`. It is injective
with image the even part (`TauCeti.ProjectiveUnitary.range_toProjectiveUnitaryAntiunitary`). -/
def toProjectiveUnitaryAntiunitary : ProjectiveUnitary H →* ProjectiveUnitaryAntiunitary H :=
  QuotientGroup.map _ _ (ofStrongUnitary H) comap_ofStrongUnitary_range_scalar.ge

@[simp]
theorem toProjectiveUnitaryAntiunitary_mk (u : StrongUnitary ℂ H) :
    toProjectiveUnitaryAntiunitary H u =
      (ofStrongUnitary H u : ProjectiveUnitaryAntiunitary H) :=
  (rfl)

/-- The map `PU(H) → PUA(H)` is injective. -/
theorem toProjectiveUnitaryAntiunitary_injective :
    Function.Injective (toProjectiveUnitaryAntiunitary H) :=
  (QuotientGroup.map_injective_iff _ _ _ _).2 comap_ofStrongUnitary_range_scalar.le

/-- The image of `PU(H)` in `PUA(H)` is the even part. -/
theorem range_toProjectiveUnitaryAntiunitary :
    (toProjectiveUnitaryAntiunitary H).range = (ProjectiveUnitaryAntiunitary.grade H).ker := by
  -- Both sides are the image in `PUA(H)` of the even part of `UA(H)`.
  calc (toProjectiveUnitaryAntiunitary H).range
      = ((QuotientGroup.mk' _).comp (ofStrongUnitary H)).range := by
        rw [MonoidHom.range_eq_map (toProjectiveUnitaryAntiunitary H),
          ← MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective _), MonoidHom.map_range]
        exact congrArg MonoidHom.range (MonoidHom.ext toProjectiveUnitaryAntiunitary_mk)
    _ = (ProjectiveUnitaryAntiunitary.grade H).ker := by
        rw [ProjectiveUnitaryAntiunitary.ker_grade, MonoidHom.range_comp, MonoidHom.range_comp,
          range_ofStrongUnitary, range_ofLinearIsometryEquiv]

/-- Every element of `PUA(H)` coming from `PU(H)` is even. -/
@[simp]
theorem grade_toProjectiveUnitaryAntiunitary (p : ProjectiveUnitary H) :
    ProjectiveUnitaryAntiunitary.grade H (toProjectiveUnitaryAntiunitary H p) = 1 :=
  MonoidHom.mem_ker.1 <|
    range_toProjectiveUnitaryAntiunitary (H := H) ▸ MonoidHom.mem_range.2 ⟨p, rfl⟩

@[fun_prop]
theorem continuous_toProjectiveUnitaryAntiunitary :
    Continuous (toProjectiveUnitaryAntiunitary H) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 <|
    QuotientGroup.continuous_mk.comp isEmbedding_ofStrongUnitary.continuous

/-- The map `PU(H) → PUA(H)` is open. -/
theorem isOpenMap_toProjectiveUnitaryAntiunitary :
    IsOpenMap (toProjectiveUnitaryAntiunitary H) := by
  -- Its composite with the quotient map `U(H)_s → PU(H)` is the composite of two open maps
  -- `U(H)_s → UA(H) → PUA(H)`.
  have h : toProjectiveUnitaryAntiunitary H ∘ ((↑) : StrongUnitary ℂ H → ProjectiveUnitary H) =
      (↑) ∘ ofStrongUnitary H :=
    funext toProjectiveUnitaryAntiunitary_mk
  refine .of_comp QuotientGroup.continuous_mk QuotientGroup.mk_surjective ?_
  rw [h]
  exact QuotientGroup.isOpenMap_coe.comp isOpenEmbedding_ofStrongUnitary.isOpenMap

/-- The map `PU(H) → PUA(H)` is an open embedding onto the even part. -/
theorem isOpenEmbedding_toProjectiveUnitaryAntiunitary :
    IsOpenEmbedding (toProjectiveUnitaryAntiunitary H) :=
  .of_continuous_injective_isOpenMap continuous_toProjectiveUnitaryAntiunitary
    toProjectiveUnitaryAntiunitary_injective isOpenMap_toProjectiveUnitaryAntiunitary

/-- The map `PU(H) → PUA(H)` is a closed embedding onto the even part. -/
theorem isClosedEmbedding_toProjectiveUnitaryAntiunitary :
    IsClosedEmbedding (toProjectiveUnitaryAntiunitary H) :=
  ⟨isOpenEmbedding_toProjectiveUnitaryAntiunitary.isEmbedding, by
    rw [← MonoidHom.coe_range, range_toProjectiveUnitaryAntiunitary]
    exact isClosed_singleton.preimage (ProjectiveUnitaryAntiunitary.continuous_grade (H := H))⟩

end ProjectiveUnitary

namespace ProjectiveUnitaryAntiunitary

open ProjectiveUnitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a separable complex Hilbert space `H`, the projective unitary–antiunitary group `PUA(H)` is
a Polish space, hence, being a topological group, a Polish group. -/
instance [TopologicalSpace.SeparableSpace H] : PolishSpace (ProjectiveUnitaryAntiunitary H) := by
  -- Each point `p` has the open neighbourhood `p · PU(H)`, homeomorphic to the Polish `PU(H)`.
  refine TauCeti.polishSpace_of_forall_exists_isOpen fun p ↦ ?_
  let e : ProjectiveUnitary H → ProjectiveUnitaryAntiunitary H :=
    fun q ↦ p * toProjectiveUnitaryAntiunitary H q
  have he : IsOpenEmbedding e :=
    (Homeomorph.mulLeft p).isOpenEmbedding.comp isOpenEmbedding_toProjectiveUnitaryAntiunitary
  refine ⟨Set.range e, he.isOpen_range, ⟨1, by simp [e]⟩, ?_⟩
  exact he.isEmbedding.toHomeomorph.symm.isClosedEmbedding.IsCompletelyMetrizableSpace

end ProjectiveUnitaryAntiunitary

end TauCeti
