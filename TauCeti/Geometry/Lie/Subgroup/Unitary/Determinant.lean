/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Unitary.Special
public import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
public import TauCeti.Geometry.Lie.Subgroup.Unitary.UnitaryGroup
public import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The determinant of the unitary group: `U(n) ⧸ SU(n) ≅ U(1)`

The determinant of a complex unitary matrix is a point of the unit circle, which gives the
continuous homomorphism `det : U(n) → U(1)`, `Matrix.UnitaryGroup.detCircle`, with `U(1)` the
circle group `Circle`. This file shows that it presents `U(1)` as the quotient of the Lie group
`U(n)` by its closed normal subgroup `SU(n)`, at the level of Lie groups and of Lie algebras.

* **Groups.** The kernel of `det` is the special unitary group `SU(n)`
  (`Matrix.UnitaryGroup.mem_ker_detCircle_iff`), a closed normal subgroup
  (`Matrix.UnitaryGroup.isClosed_ker_detCircle`), and for a nonempty index type `det` is onto
  (`Matrix.UnitaryGroup.detCircle_surjective`). As `U(n)` is compact, `det` induces an isomorphism
  of topological groups `U(n) ⧸ SU(n) ≃ U(1)` (`Matrix.UnitaryGroup.quotientKerDetCircleEquiv`).
  With the quotient Lie group structure on `U(n) ⧸ SU(n)` (`Subgroup.lieGroup_quotientOfIsClosed`)
  it is a diffeomorphism (`Matrix.UnitaryGroup.quotientKerDetCircleDiffeomorph`), by automatic
  smoothness of continuous homomorphisms of Lie groups. So `U(n) ⧸ SU(n) ≅ U(1)` as Lie groups,
  through the determinant.
* **Lie algebras.** Under the identification `TauCeti.unitaryLieAlgebraEquiv` of the Lie algebra
  of `U(n)` with the skew-Hermitian matrices `𝔲(n)`, the differential of `det` at the identity is
  the trace: followed by the differential of the inclusion `U(1) ⊆ ℂ`, it sends `X ∈ 𝔲(n)` to
  `tr X ∈ iℝ = 𝔲(1)` (`Matrix.UnitaryGroup.mvfderiv_coe_groupLieAlgebraMap_detCircle`). Its kernel
  consists of the trace-free elements, the matrix Lie algebra `𝔰𝔲(n)`
  (`Matrix.UnitaryGroup.groupLieAlgebraMap_detCircle_eq_zero_iff`), and it is onto the
  one-dimensional Lie algebra of `U(1)`
  (`Matrix.UnitaryGroup.surjective_groupLieAlgebraMap_detCircle`). Its kernel is also the image of
  the differential of the inclusion of `SU(n)`, for any embedded-Lie-subgroup structure on `SU(n)`
  (`Matrix.UnitaryGroup.ker_groupLieAlgebraMap_detCircle`). So the trace induces
  `𝔲(n) ⧸ 𝔰𝔲(n) ≅ 𝔲(1)`.

The last two statements are the Lie-algebra hypotheses of reduction in stages by a normal subgroup
(`exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`) for the pair `SU(n) → U(n) → U(1)`, for instance
for the cotangent lift of the left action of `U(n)` on itself.

As for `U(n)` itself (`TauCeti.Geometry.Lie.Subgroup.Unitary.UnitaryGroup`), matrices carry the
`ℓ²` operator norm.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222 (2015),
  Sections 3.3 and 3.4 (the Lie algebras of `U(n)` and `SU(n)`), and Theorem 3.33 (the
  determinant of a matrix exponential is the exponential of the trace).
-/

public section

noncomputable section

open Function Manifold Module TauCeti
open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

namespace Matrix.UnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The kernel and the image of the determinant -/

/-- **The kernel of the determinant is `SU(n)`**: a unitary matrix has determinant one exactly
when it is special unitary. -/
theorem mem_ker_detCircle_iff {U : unitaryGroup n ℂ} :
    U ∈ (detCircle : unitaryGroup n ℂ →* Circle).ker ↔
      (U : Matrix n n ℂ) ∈ specialUnitaryGroup n ℂ := by
  rw [MonoidHom.mem_ker, mem_specialUnitaryGroup_iff, ← Circle.coe_eq_one, coe_detCircle]
  exact ⟨fun h ↦ ⟨U.property, h⟩, fun h ↦ h.2⟩

/-- The kernel `SU(n)` of the determinant is a closed subgroup of `U(n)`. -/
theorem isClosed_ker_detCircle :
    IsClosed ((detCircle : unitaryGroup n ℂ →* Circle).ker : Set (unitaryGroup n ℂ)) := by
  rw [MonoidHom.coe_ker]
  exact isClosed_singleton.preimage continuous_detCircle

/-- **The determinant of `U(n)` is onto the circle**, for a nonempty index type: the diagonal
matrix with one diagonal entry `ζ` and all others `1` has determinant `ζ`. -/
theorem detCircle_surjective [Nonempty n] :
    Surjective (detCircle : unitaryGroup n ℂ → Circle) := by
  obtain ⟨i⟩ := ‹Nonempty n›
  intro ζ
  let c : n → Circle := Pi.mulSingle i ζ
  let d : n → ℂ := fun j ↦ (c j : ℂ)
  have hd : diagonal d ∈ unitaryGroup n ℂ :=
    diagonal_mem_unitary.2 (Pi.mem_unitary_iff.2 fun j ↦ (c j).coe_mem_unitary)
  refine ⟨⟨diagonal d, hd⟩, Circle.ext ?_⟩
  rw [coe_detCircle, det_diagonal,
    Finset.prod_eq_single i (fun j _ hj ↦ by simp [d, c, hj]) (by simp)]
  simp [d, c]

variable (n) in
/-- **`U(n) ⧸ SU(n) ≃ U(1)` as topological groups.** For a nonempty index type, the determinant
induces an isomorphism of topological groups from the quotient of `U(n)` by the kernel `SU(n)`
of the determinant onto the circle. It is a homeomorphism because `U(n)` is compact. -/
def quotientKerDetCircleEquiv [Nonempty n] :
    unitaryGroup n ℂ ⧸ (detCircle : unitaryGroup n ℂ →* Circle).ker ≃ₜ* Circle :=
  let e := QuotientGroup.quotientKerEquivOfSurjective _ (detCircle_surjective (n := n))
  have he : Continuous e :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 continuous_detCircle
  { e with
    continuous_toFun := he
    continuous_invFun := (he.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous }

/-- The isomorphism `U(n) ⧸ SU(n) ≃ U(1)` sends the class of `U` to its determinant. -/
@[simp]
theorem quotientKerDetCircleEquiv_mk [Nonempty n] (U : unitaryGroup n ℂ) :
    quotientKerDetCircleEquiv n
        (U : unitaryGroup n ℂ ⧸ (detCircle : unitaryGroup n ℂ →* Circle).ker) = detCircle U :=
  (rfl)

/-! ### `U(n) ⧸ SU(n) ≅ U(1)` as Lie groups -/

/-- The determinant of `U(n)` is a smooth map into the circle. -/
theorem contMDiff_detCircle :
    ContMDiff (Unitary.model (Matrix n n ℂ)) (𝓡 1) ∞ (detCircle : unitaryGroup n ℂ → Circle) :=
  Lie.contMDiff_of_continuous_monoidHom detCircle continuous_detCircle

variable (n) in
/-- **`U(n) ⧸ SU(n) ≅ U(1)` as Lie groups.** For a nonempty index type, the isomorphism of groups
induced by the determinant (`Matrix.UnitaryGroup.quotientKerDetCircleEquiv`) is a diffeomorphism
from the quotient Lie group of `U(n)` by the closed normal subgroup `SU(n)`, with the charts
`Subgroup.quotientChartedSpaceOfIsClosed`, onto the circle. -/
def quotientKerDetCircleDiffeomorph [Nonempty n] :
    letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix n n ℂ))
      (isClosed_ker_detCircle (n := n))
    (unitaryGroup n ℂ ⧸ (detCircle : unitaryGroup n ℂ →* Circle).ker) ≃ₘ⟮𝓘(ℝ,
      Subgroup.QuotientModelSpace (Unitary.model (Matrix n n ℂ))
        (detCircle : unitaryGroup n ℂ →* Circle).ker), 𝓡 1⟯ Circle :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix n n ℂ))
    (isClosed_ker_detCircle (n := n))
  haveI := Subgroup.lieGroup_quotientOfIsClosed (I := Unitary.model (Matrix n n ℂ))
    (isClosed_ker_detCircle (n := n))
  (quotientKerDetCircleEquiv n).toDiffeomorph _ (𝓡 1)

/-- The diffeomorphism `U(n) ⧸ SU(n) ≃ U(1)` is the isomorphism induced by the determinant. -/
theorem coe_quotientKerDetCircleDiffeomorph [Nonempty n] :
    letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix n n ℂ))
      (isClosed_ker_detCircle (n := n))
    ⇑(quotientKerDetCircleDiffeomorph n) = quotientKerDetCircleEquiv n := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix n n ℂ))
    (isClosed_ker_detCircle (n := n))
  have := Subgroup.lieGroup_quotientOfIsClosed (I := Unitary.model (Matrix n n ℂ))
    (isClosed_ker_detCircle (n := n))
  rw [quotientKerDetCircleDiffeomorph, ContinuousMulEquiv.coe_toDiffeomorph]

/-! ### The differential of the determinant is the trace -/

/-- **The differential of the determinant at the identity is the trace.** For `ξ` in the Lie
algebra of `U(n)`, the differential of `det : U(n) → U(1)` at the identity, followed by the
differential of the inclusion of the circle into `ℂ`, is the trace of the skew-Hermitian matrix
`TauCeti.unitaryLieAlgebraEquiv n ξ ∈ 𝔲(n)` attached to `ξ`. -/
theorem mvfderiv_coe_groupLieAlgebraMap_detCircle
    (ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))) :
    mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1
        (detCircle.groupLieAlgebraMap (Unitary.model (Matrix n n ℂ)) (𝓡 1) ξ) =
      (unitaryLieAlgebraEquiv n ξ : Matrix n n ℂ).trace := by
  have := finrank_real_complex_fact'
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) 1 :=
    contMDiff_coe_sphere.mdifferentiableAt one_ne_zero
  have hdet : MDifferentiableAt (Unitary.model (Matrix n n ℂ)) (𝓡 1)
      (detCircle : unitaryGroup n ℂ → Circle) 1 :=
    contMDiff_detCircle.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (Unitary.model (Matrix n n ℂ)) 𝓘(ℝ, Matrix n n ℂ)
      (Subtype.val : unitary (Matrix n n ℂ) → Matrix n n ℂ) 1 :=
    Unitary.contMDiff_val.mdifferentiableAt (by simp)
  have hD : HasFDerivAt (det : Matrix n n ℂ → ℂ)
      ((⟨traceLinearMap n ℂ ℂ, continuous_id.matrix_trace⟩ :
        Matrix n n ℂ →L[ℂ] ℂ).restrictScalars ℝ) 1 :=
    hasFDerivAt_det_one.restrictScalars ℝ
  have hcomp : (fun z : Circle ↦ (z : ℂ)) ∘ (detCircle : unitaryGroup n ℂ → Circle) =
      (det : Matrix n n ℂ → ℂ) ∘ Subtype.val :=
    funext coe_detCircle
  rw [MonoidHom.groupLieAlgebraMap_apply, ← mvfderiv_comp_apply_of_eq 1 hcoe hdet (map_one _),
    hcomp, mvfderiv_comp_apply 1 hD.differentiableAt.mdifferentiableAt hval, mvfderiv_eq_fderiv,
    OneMemClass.coe_one, hD.fderiv, coe_unitaryLieAlgebraEquiv_apply]
  -- `NormedSpace.fromTangentSpace` and `tangentSpaceCastModel` both read a tangent vector of the
  -- normed space `Matrix n n ℂ` as a matrix, by the identity map.
  rfl

/-- **The differential of the determinant vanishes exactly on `𝔰𝔲(n)`**: the differential of
`det : U(n) → U(1)` at the identity vanishes on `ξ` exactly when the skew-Hermitian matrix
`TauCeti.unitaryLieAlgebraEquiv n ξ ∈ 𝔲(n)` attached to `ξ` is trace-free, that is, lies in
`𝔰𝔲(n)` (`TauCeti.mem_specialUnitaryLieAlgebra_iff`). -/
theorem groupLieAlgebraMap_detCircle_eq_zero_iff
    {ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))} :
    detCircle.groupLieAlgebraMap (Unitary.model (Matrix n n ℂ)) (𝓡 1) ξ = 0 ↔
      (unitaryLieAlgebraEquiv n ξ : Matrix n n ℂ).trace = 0 := by
  have := finrank_real_complex_fact'
  rw [← mvfderiv_coe_groupLieAlgebraMap_detCircle]
  exact ((injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) 1).eq_iff' (map_zero _)).symm

/-- **The differential of the determinant is onto the Lie algebra of `U(1)`**, for a nonempty
index type: it does not vanish on `i • 1 ∈ 𝔲(n)`, whose trace is `i n`, and the Lie algebra of
the circle is one-dimensional. -/
theorem surjective_groupLieAlgebraMap_detCircle [Nonempty n] :
    Surjective ((detCircle : unitaryGroup n ℂ →* Circle).groupLieAlgebraMap
      (Unitary.model (Matrix n n ℂ)) (𝓡 1)) := by
  have hX : Complex.I • (1 : Matrix n n ℂ) ∈ unitaryLieAlgebra n := by
    rw [mem_unitaryLieAlgebra_iff, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_I, neg_smul]
  set ξ₀ := (unitaryLieAlgebraEquiv n).symm ⟨_, hX⟩
  have hξ₀ : detCircle.groupLieAlgebraMap (Unitary.model (Matrix n n ℂ)) (𝓡 1) ξ₀ ≠ 0 := by
    rw [ne_eq, groupLieAlgebraMap_detCircle_eq_zero_iff, LieEquiv.apply_symm_apply, trace_smul,
      trace_one, smul_eq_mul, mul_eq_zero, not_or]
    exact ⟨Complex.I_ne_zero, Nat.cast_ne_zero.2 Fintype.card_ne_zero⟩
  intro v
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' _ hξ₀).1 finrank_euclideanSpace_fin v
  exact ⟨c • ξ₀, map_smul _ c ξ₀⟩

/-- **The kernel of the differential of the determinant is the Lie algebra of `SU(n)`**: for any
embedded-Lie-subgroup structure on the kernel `SU(n)` of `det : U(n) → U(1)`, such as the
closed-subgroup structure `TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`, the kernel of the
differential of `det` at the identity is the image of the differential of the inclusion of
`SU(n)`. With `Matrix.UnitaryGroup.surjective_groupLieAlgebraMap_detCircle`, this is the short exact
sequence of Lie algebras `0 → 𝔰𝔲(n) → 𝔲(n) → 𝔲(1) → 0`. -/
theorem ker_groupLieAlgebraMap_detCircle {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E']
    (d : Lie.EmbeddedLieSubgroupData (Unitary.model (Matrix n n ℂ))
      (detCircle : unitaryGroup n ℂ →* Circle).ker E') :
    letI := d.chartedSpace
    LinearMap.ker (detCircle.groupLieAlgebraMap (Unitary.model (Matrix n n ℂ)) (𝓡 1)).toLinearMap =
      LinearMap.range ((detCircle : unitaryGroup n ℂ →* Circle).ker.subtype.groupLieAlgebraMap
        𝓘(ℝ, E') (Unitary.model (Matrix n n ℂ))).toLinearMap := by
  rcases isEmpty_or_nonempty n with hn | hn
  · -- For the empty index type, the Lie algebra of `U(n)` is zero.
    have : Subsingleton (GroupLieAlgebra (Unitary.model (Matrix n n ℂ))
        (unitary (Matrix n n ℂ))) :=
      Module.finrank_zero_iff.1 (by
        rw [finrank_groupLieAlgebra_unitaryGroup, Fintype.card_eq_zero, zero_mul])
    exact Subsingleton.elim _ _
  let _ := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix n n ℂ))
    (isClosed_ker_detCircle (n := n))
  have := Subgroup.lieGroup_quotientOfIsClosed (I := Unitary.model (Matrix n n ℂ))
    (isClosed_ker_detCircle (n := n))
  rw [← Subgroup.ker_groupLieAlgebraMap_mk' isClosed_ker_detCircle d]
  have hfac : (detCircle : unitaryGroup n ℂ →* Circle) =
      (quotientKerDetCircleEquiv n).toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' _) :=
    MonoidHom.ext fun U ↦ (quotientKerDetCircleEquiv_mk U).symm
  have he := ((quotientKerDetCircleDiffeomorph n).contMDiff.mdifferentiableAt (by simp)
    (x := (1 : unitaryGroup n ℂ ⧸ (detCircle : unitaryGroup n ℂ →* Circle).ker)))
  have hinj := ((quotientKerDetCircleDiffeomorph n).isInvertible_mfderiv (by simp)
    (x := 1)).injective
  rw [coe_quotientKerDetCircleDiffeomorph] at he hinj
  have hmk := (Subgroup.contMDiff_quotientMk (I := Unitary.model (Matrix n n ℂ))
    (isClosed_ker_detCircle (n := n))).mdifferentiableAt (by simp) (x := (1 : unitaryGroup n ℂ))
  let J := 𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix n n ℂ))
    (detCircle : unitaryGroup n ℂ →* Circle).ker)
  have hcomp : (detCircle : unitaryGroup n ℂ →* Circle).groupLieAlgebraMap
      (Unitary.model (Matrix n n ℂ)) (𝓡 1) =
      ((quotientKerDetCircleEquiv n).toMulEquiv.toMonoidHom.groupLieAlgebraMap J (𝓡 1)).comp
        ((QuotientGroup.mk' _).groupLieAlgebraMap (Unitary.model (Matrix n n ℂ)) J) := by
    rw [← MonoidHom.groupLieAlgebraMap_comp (quotientKerDetCircleEquiv n).toMulEquiv.toMonoidHom
      (QuotientGroup.mk' _) he hmk]
    exact congrArg (fun f ↦ MonoidHom.groupLieAlgebraMap f _ _) hfac
  ext ξ
  rw [hcomp, LinearMap.mem_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    MonoidHom.groupLieAlgebraMap_apply (quotientKerDetCircleEquiv n).toMulEquiv.toMonoidHom]
  exact hinj.eq_iff' (map_zero _)

end Matrix.UnitaryGroup
