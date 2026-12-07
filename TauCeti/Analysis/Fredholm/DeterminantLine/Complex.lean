/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.DirectSum
public import TauCeti.Analysis.Fredholm.DeterminantLine.Transport
public import TauCeti.LinearAlgebra.Determinant.Complex.Prod
public import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import Mathlib.Analysis.LocallyConvex.HahnBanach
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Analysis.Normed.Operator.Splitting.Family
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Complex orientations of determinant lines of complex-linear Fredholm operators

The determinant line `det (ker T) ⊗ (det (coker T))^*` of a complex-linear operator `T` with
finite-dimensional kernel and cokernel carries a canonical orientation, its complex orientation
(`LinearMap.IsComplexPositiveDetLine`): kernel and cokernel are complex vector spaces, and each is
oriented by the real bases `b₀, I • b₀, b₁, I • b₁, …` underlying its complex bases. Moduli spaces
of pseudoholomorphic curves are oriented through these orientations: the linearized operator of
a holomorphic sphere is complex-linear up to a term of order zero, and the complex orientation of
the complex-linear operator is transported along the homotopy removing that term. For this to
orient a family of moduli spaces, the complex orientations themselves must vary continuously in a
family of complex-linear Fredholm operators, although kernel and cokernel jump. This file proves
that they do. The complex structures of the real Banach spaces involved need not come from complex
norms, and a complex-linear operator counts as Fredholm when its underlying real operator is.

Determinant lines of a family are compared through kernel charts (see
`TauCeti.Analysis.Fredholm.DeterminantLine.Chart`): a stabilization `D₂ : Λ →L F` by a
finite-dimensional space together with a kernel coordinate `q : E × Λ →L G` for which the pair
`((T.coprod D₂).prod q)` is invertible identifies the determinant line of `T` with the fixed line
`det G ⊗ (det Λ)^*` (`ContinuousLinearMap.detLineChartEquiv`). If `T`, `D₂` and `q` are
complex-linear, this identification of the real determinant lines reads the complex orientation
of `T` as the complex orientation of `det G ⊗ (det Λ)^*`
(`ContinuousLinearMap.isComplexPositiveTMulDual_detLineChartEquiv_iff`). Its proof passes through
the exact sequence `0 → ker T → ker (T.coprod D₂) → Λ → coker T → 0`: for complex-linear maps its
determinant isomorphism respects complex orientations
(`TauCeti.isComplexPositiveTMulDual_detLineFourTermEquiv`), and the sequence of the underlying real
operators is isomorphic to it through the identifications of the complex kernels and cokernels
with the real ones (`TauCeti.isComplexPositiveTMulDual_detLineFourTermEquiv_of_congr`). The Koszul
sign `(-1) ^ (dim (coker T) * dim Λ)` normalizing the stabilization isomorphism is `1`, because `Λ`
has even real dimension.

Complex kernel charts need no complex norm. Let `E` and `F` be real Banach spaces on which the
complex numbers act compatibly with the real scalars, `E` with continuous multiplication by `i`,
such as a real Banach space with a continuous almost complex structure; multiplication by `i` need
not be an isometry, as for Sobolev sections of a complex vector bundle, whose norms are built from
real components. At a complex-linear operator `S : E →L[ℂ] F` whose underlying real operator is
onto with finite-dimensional kernel, a continuous complex-linear projection `P` onto the kernel of
`S`, read in complex coordinates of that kernel, is a complex kernel coordinate with the trivial
stabilizer (`ContinuousLinearMap.exists_isInvertible_prod_restrictScalars_of_surjective`), and it
remains one throughout a neighbourhood of `S` in a continuous family
(`ContinuousLinearMap.exists_isOpen_isInvertible_prod_coprod_of_surjective`). At a complex-linear
operator `T₀` whose underlying real operator is Fredholm, finitely many vectors spanning `F` modulo
the range of `T₀` give a complex-linear stabilization `D₂ : ℂⁿ →L[ℂ] F` with `T₀.coprod D₂` onto,
and the coordinate of that onto operator gives a complex kernel chart of `T₀`, valid at every real
operator near `T₀` (`ContinuousLinearMap.IsFredholm.exists_isOpen_isInvertible_prod_coprod`).
Complex kernel charts are kernel charts of the underlying real operators. Since the transitions
between kernel charts are continuous and nowhere zero
(`ContinuousLinearMap.exists_continuous_detLineChartEquiv_symm_eq_smul`), over a preconnected
parameter space the complex orientations of a continuous family of complex-linear operators are
read in any real kernel chart as positive multiples of one fixed vector
(`ContinuousLinearMap.exists_forall_isComplexPositiveDetLine_detLineChartEquiv_eq_smul`): the
complex orientations form a continuous orientation of the determinant line bundle of the family.
Being complex, a complex kernel chart reads the complex orientations of all the operators near
`T₀` as the one complex orientation of the fixed line `det ℂᵐ ⊗ (det ℂⁿ)^*`
(`ContinuousLinearMap.isComplexPositiveTMulDual_detLineChartEquiv_iff`).

Over an arbitrary parameter space, a family of complex positive elements along a family of
complex-linear operators whose underlying real operators are continuous and Fredholm on `s` is
coherent on `s`
(`TauCeti.isDetLineCoherentOn_of_isComplexPositiveDetLine`): near each parameter, one complex
kernel chart reads any two complex positive elements as positive multiples of each other, and
coherence may be checked in that chart
(`TauCeti.isDetLineCoherentWithinAt_of_eventually_sameRay`). Hence orientation transport along a
path of complex-linear operators which are Fredholm as real operators carries the complex
orientation
(`ContinuousLinearMap.IsFredholm.complexDetLineOrientation`) at one end to the complex
orientation at the other (`TauCeti.detLineOrientationTransport_complexDetLineOrientation`).

At a bijective complex-linear operator the complex orientation is the orientation given by
bijectivity (`LinearMap.isComplexPositiveDetLine_detLineEquivOfBijective_symm_one`), and along a
path of invertible operators transport preserves the orientations given by invertibility. Hence,
along a path of invertible operators starting at a complex-linear one, transport carries the
complex orientation to the orientation given by invertibility at the other end
(`TauCeti.detLineOrientationTransport_rayOfNeZero_detLineCongrOfEq_of_isComplexPositiveDetLine`):
an operator joined to a complex-linear reference through invertible operators has positive
determinant sign. This holds for real Banach spaces with compatible complex structures that need
not come from complex norms.

Real isomorphisms anticommuting with multiplication by `i`, such as the charge conjugation of
spinors, carry complex orientations to complex orientations up to the sign `(-1)` to the complex
index: transport along a commuting square of conjugate-linear isomorphisms carries the complex
orientation of `A` to `(-1) ^ (dim_ℂ ker A + dim_ℂ coker A)` times that of the conjugated operator
(`ContinuousLinearMap.IsFredholm.map_detLineCongr_complexDetLineOrientation_eq_neg_one_pow_smul`).

Complex orientations split over direct sums
(`LinearMap.IsComplexPositiveDetLine.detLineCongrOfEq_detLineProdMapEquiv_symm_tmul`), and
orientation transport commutes with direct sums (`TauCeti.detLineOrientationTransport_prodMap`).
Together, along paths `T` and `T'` starting at complex-linear operators, transport along `T ⊕ T'`
carries the complex orientation at the start to the direct sum of the orientations transported
along `T` and `T'`, normalized by the sign `(-1) ^ (dim coker T b * dim coker T' b)` of
`TauCeti.detLineOrientationTransport_prodMap`
(`TauCeti.detLineOrientationTransport_prodMap_of_isComplexPositiveDetLine`): up to this sign at
the end of the paths, determinant signs relative to complex-linear references multiply over direct
sums.

## Main definitions

* `ContinuousLinearMap.IsFredholm.complexDetLineOrientation`: the complex orientation of the
  determinant line of a complex-linear operator which is Fredholm as a real operator.

## Main results

* `ContinuousLinearMap.isComplexPositiveTMulDual_detLineChartEquiv_iff`: complex kernel charts read
  complex orientations as complex orientations.
* `ContinuousLinearMap.exists_forall_isComplexPositiveDetLine_detLineChartEquiv_eq_smul`: the
  complex orientations of a continuous family of complex-linear operators are continuous.
* `ContinuousLinearMap.exists_isInvertible_prod_restrictScalars_of_surjective`,
  `ContinuousLinearMap.exists_isOpen_isInvertible_prod_coprod_of_surjective`: at an onto
  complex-linear operator with finite-dimensional kernel there is a complex kernel chart with
  trivial stabilizer, without a complex norm.
* `ContinuousLinearMap.IsFredholm.exists_isOpen_isInvertible_prod_coprod`: at a complex-linear
  operator which is Fredholm as a real operator there is a complex kernel chart, valid at all
  nearby real operators, without a complex norm.
* `TauCeti.isDetLineCoherentOn_of_isComplexPositiveDetLine`: complex orientations of a continuous
  family of complex-linear operators which are Fredholm as real operators are coherent.
* `TauCeti.detLineOrientationTransport_complexDetLineOrientation`: transport along complex-linear
  paths preserves complex orientations.
* `ContinuousLinearMap.IsFredholm.map_detLineCongr_complexDetLineOrientation_eq_neg_one_pow_smul`:
  conjugate-linear isomorphisms carry complex orientations to complex orientations up to the sign
  `(-1) ^ ind_ℂ`.
* `TauCeti.detLineOrientationTransport_rayOfNeZero_detLineCongrOfEq_of_isComplexPositiveDetLine`:
  transport from a complex-linear operator along invertible operators gives the orientation of
  invertibility.
* `TauCeti.detLineOrientationTransport_prodMap_of_isComplexPositiveDetLine`: transport of the
  complex orientation of a direct sum is the direct sum of the transports, normalized by the sign
  `(-1) ^ (dim coker T b * dim coker T' b)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (the canonical orientation of the
  determinant line bundle of a family of complex-linear Fredholm operators).
-/

public section

noncomputable section

open Module TensorProduct Complex TauCeti

namespace ContinuousLinearMap

section Real

/-! ### Complex kernels and cokernels as real ones -/

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace E] [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace F] (T : E →L[ℂ] F)

/-- The complex kernel of `T`, with its real structure, as the kernel of `T.restrictScalars ℝ`.
This is `LinearMap.kerRestrictScalarsEquiv`, whose target is the kernel of
`(T : E →ₗ[ℂ] F).restrictScalars ℝ`; that is the linear map underlying `T.restrictScalars ℝ` by
definition (`ContinuousLinearMap.coe_restrictScalars`). Restating its type matters: with the
kernel of `(T : E →ₗ[ℂ] F).restrictScalars ℝ` as target, instance search does not find the real
finite-dimensionality of the kernel of `T.restrictScalars ℝ`. -/
private def kerEquiv : T.ker ≃ₗ[ℝ] (T.restrictScalars ℝ).ker :=
  (T : E →ₗ[ℂ] F).kerRestrictScalarsEquiv ℝ

/-- The complex cokernel of `T`, with its real structure, as the cokernel of
`T.restrictScalars ℝ`, through `LinearMap.cokerRestrictScalarsEquiv` as for `kerEquiv`. -/
private def cokerEquiv : (F ⧸ (T.restrictScalars ℝ).range) ≃ₗ[ℝ] F ⧸ T.range :=
  (T : E →ₗ[ℂ] F).cokerRestrictScalarsEquiv ℝ

private theorem coe_kerEquiv_apply (x : T.ker) : (kerEquiv T x : E) = x :=
  LinearMap.coe_kerRestrictScalarsEquiv_apply ℝ (T : E →ₗ[ℂ] F) x

private theorem cokerEquiv_mk (y : F) :
    cokerEquiv T (Submodule.Quotient.mk y) = Submodule.Quotient.mk y :=
  LinearMap.cokerRestrictScalarsEquiv_mk ℝ (T : E →ₗ[ℂ] F) y

/-- Complex positivity of an element of the determinant line of `T.restrictScalars ℝ`, read in the
complex kernel and cokernel of `T`. This is `LinearMap.isComplexPositiveDetLine_iff`, with
`LinearMap.detLineRestrictScalarsEquiv` unfolded by `LinearMap.detLineRestrictScalarsEquiv_eq_congr`
and with the kernel and cokernel retyped through `kerEquiv` and `cokerEquiv`. -/
private theorem isComplexPositiveDetLine_iff_congr
    {z : (T.restrictScalars ℝ : E →ₗ[ℝ] F).detLine} :
    (T : E →ₗ[ℂ] F).IsComplexPositiveDetLine z ↔
      IsComplexPositiveTMulDual (TensorProduct.congr (kerEquiv T).symm.detLineCongr
        (cokerEquiv T).symm.detLineCongr.dualMap z) := by
  exact LinearMap.isComplexPositiveDetLine_iff.trans (Iff.of_eq (congrArg _
    (LinearEquiv.congr_fun (LinearMap.detLineRestrictScalarsEquiv_eq_congr (T : E →ₗ[ℂ] F)) z)))

end Real

section Stabilization

/-! ### Complex stabilizations -/

variable {E Λ F : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace E] [AddCommGroup Λ] [Module ℂ Λ] [Module ℝ Λ] [IsScalarTower ℝ ℂ Λ]
  [TopologicalSpace Λ] [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace F] [ContinuousAdd F] {D₁ : E →L[ℂ] F} {D₂ : Λ →L[ℂ] F}
  [FiniteDimensional ℝ (D₁.restrictScalars ℝ).ker] [FiniteDimensional ℝ Λ]

/-- Complex stabilizations respect complex orientations. Let `D₁ : E →L[ℂ] F` be
complex-linear and `D₂ : Λ →L[ℂ] F` a stabilization by a finite-dimensional complex space with
`D₁.coprod D₂` onto. The normalized identification `ContinuousLinearMap.detLineStabilizationEquiv`
of `det (ker (D₁.coprod D₂)) ⊗ (det Λ)^*` with the determinant line of `D₁`, formed for the
underlying real operators, sends complex positive elements to complex positive elements. Here
`eB` identifies the complex kernel of `D₁.coprod D₂` with the real one. -/
private theorem isComplexPositiveDetLine_detLineStabilizationEquiv
    (h : Function.Surjective ((D₁.restrictScalars ℝ).coprod (D₂.restrictScalars ℝ)))
    (eB : (D₁.coprod D₂).ker ≃ₗ[ℝ] ((D₁.restrictScalars ℝ).coprod (D₂.restrictScalars ℝ)).ker)
    (heB : ∀ x, (eB x : E × Λ) = x)
    {t : detLine ℝ (D₁.coprod D₂).ker ⊗[ℝ] Dual ℝ (detLine ℝ Λ)}
    (ht : IsComplexPositiveTMulDual t) :
    (D₁ : E →ₗ[ℂ] F).IsComplexPositiveDetLine
      (detLineStabilizationEquiv (D₁.restrictScalars ℝ) (D₂.restrictScalars ℝ) h
        (LinearEquiv.rTensor _ eB.detLineCongr t)) := by
  have : FiniteDimensional ℝ D₁.ker := (kerEquiv D₁).symm.finiteDimensional
  have heven : Even (finrank ℝ (F ⧸ (D₁.restrictScalars ℝ).range) * finrank ℝ Λ) := by
    rw [finrank_real_eq_two_mul_finrank_complex (V := Λ)]
    exact (even_two_mul _).mul_left _
  refine (isComplexPositiveDetLine_iff_congr D₁).2 ?_
  rw [detLineStabilizationEquiv_apply, heven.neg_one_pow, one_smul, detLineCoprodEquiv_def]
  -- The exact sequence of the complex operators, with real scalars, and that of the real ones
  -- are isomorphic through the identifications of complex and real kernels and cokernels.
  refine isComplexPositiveTMulDual_detLineFourTermEquiv_of_congr (kerCoprodHom_injective D₁ D₂)
    (exact_kerCoprodHom_parameterProj D₁ D₂) (exact_parameterProj_parameterToCoker D₁ D₂)
    ((parameterToCoker_surjective_iff_coprod_surjective D₁ D₂).2 h) _ _ _ _
    (f := (kerCoprodHom D₁ D₂ : D₁.ker →ₗ[ℂ] (D₁.coprod D₂).ker))
    (g := (parameterProj D₁ D₂ : (D₁.coprod D₂).ker →ₗ[ℂ] Λ)) (h := parameterToCoker D₁ D₂)
    (kerEquiv D₁) eB (cokerEquiv D₁).symm ?_ ?_ ?_ ht
  · exact LinearMap.ext fun x ↦ Subtype.ext (by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe,
        LinearMap.restrictScalars_apply, kerCoprodHom_apply, heB, coe_kerEquiv_apply])
  · exact LinearMap.ext fun x ↦ by simp [parameterProj_apply, heB]
  · refine LinearMap.ext fun l ↦ ?_
    rw [LinearMap.comp_apply, eq_comm, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq,
      LinearMap.restrictScalars_apply, parameterToCoker_apply, parameterToCoker_apply,
      Submodule.mkQ_apply, Submodule.mkQ_apply, cokerEquiv_mk, coe_restrictScalars']

end Stabilization

section Chart

/-! ### Complex kernel charts -/

variable {E Λ F G : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace E] [AddCommGroup Λ] [Module ℂ Λ] [Module ℝ Λ] [IsScalarTower ℝ ℂ Λ]
  [TopologicalSpace Λ] [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace F] [ContinuousAdd F] [AddCommGroup G] [Module ℂ G] [Module ℝ G]
  [IsScalarTower ℝ ℂ G] [TopologicalSpace G]
  {T : E →L[ℂ] F} {D₂ : Λ →L[ℂ] F} {q : E × Λ →L[ℂ] G}

-- Real finite-dimensionality follows from the complex one through the scalar tower, but
-- `ContinuousLinearMap.detLineChartEquiv` over `ℝ` takes it as an instance argument.
variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ G]

/-- **Complex kernel charts read complex orientations as complex orientations.** Let `(D₂, q)` be a
kernel chart of a complex-linear operator `T` with complex-linear stabilization `D₂ : Λ →L[ℂ] F`
and complex-linear kernel coordinate `q : E × Λ →L[ℂ] G`. Then the chart
`ContinuousLinearMap.detLineChartEquiv` of the underlying real operators sends an element of the
determinant line of `T` to a complex positive element of `det G ⊗ (det Λ)^*` exactly when the
element is complex positive. -/
theorem isComplexPositiveTMulDual_detLineChartEquiv_iff
    (h : (((T.restrictScalars ℝ).coprod (D₂.restrictScalars ℝ)).prod
      (q.restrictScalars ℝ)).IsInvertible)
    {z : (T.restrictScalars ℝ : E →ₗ[ℝ] F).detLine} :
    IsComplexPositiveTMulDual (detLineChartEquiv (T.restrictScalars ℝ) (D₂.restrictScalars ℝ)
      (q.restrictScalars ℝ) h z) ↔ (T : E →ₗ[ℂ] F).IsComplexPositiveDetLine z := by
  have : FiniteDimensional ℝ (T.restrictScalars ℝ).ker :=
    finiteDimensional_ker_of_isInvertible_prod_coprod h
  have hs := surjective_of_isInvertible_prod h
  have : FiniteDimensional ℂ Λ := Module.Finite.of_restrictScalars_finite ℝ ℂ Λ
  -- The complex cokernel of `T` is finite-dimensional, since `Λ` maps onto it.
  have : FiniteDimensional ℝ (F ⧸ (T.restrictScalars ℝ).range) :=
    Module.Finite.of_surjective _ ((parameterToCoker_surjective_iff_coprod_surjective _ _).2 hs)
  have : FiniteDimensional ℝ (F ⧸ T.range) := (cokerEquiv T).finiteDimensional
  have : FiniteDimensional ℂ (F ⧸ T.range) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ (F ⧸ T.range)
  -- The complex kernel of the stabilized operator, identified with the real one.
  let eB : (T.coprod D₂).ker ≃ₗ[ℝ] ((T.restrictScalars ℝ).coprod (D₂.restrictScalars ℝ)).ker :=
    ((T.coprod D₂).ker.restrictScalarsEquiv ℝ).symm.restrictScalars ℝ ≪≫ₗ
      LinearEquiv.ofEq _ _ (by ext; simp)
  have heB (x : (T.coprod D₂).ker) : (eB x : E × Λ) = x := rfl
  -- The kernel coordinate, read on the complex kernel, is a complex-linear isomorphism onto `G`.
  let eq : (T.coprod D₂).ker ≃ₗ[ℝ] G :=
    eB ≪≫ₗ (kerEquivOfProd _ _ h).toLinearEquiv.symm
  have heq (x : (T.coprod D₂).ker) : eq x = q x := by
    simp [eq, kerEquivOfProd_symm_apply, heB]
  have heqI (x : (T.coprod D₂).ker) : eq (I • x) = I • eq x := by
    rw [heq, heq, Submodule.coe_smul, map_smul]
  let eqC : (T.coprod D₂).ker ≃ₗ[ℂ] G :=
    .ofBijective (eq.toLinearMap.complexOfMapISmul heqI) (by simpa using eq.bijective)
  have heqC : eqC.restrictScalars ℝ = eq := LinearEquiv.ext fun _ ↦ by simp [eqC]
  -- Write `z` through the normalized stabilization isomorphism.
  obtain ⟨t, rfl⟩ : ∃ t, detLineStabilizationEquiv (T.restrictScalars ℝ) (D₂.restrictScalars ℝ)
      hs (LinearEquiv.rTensor _ eB.detLineCongr t) = z :=
    ⟨(LinearEquiv.rTensor _ eB.detLineCongr).symm
      ((detLineStabilizationEquiv _ _ hs).symm z), by
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]⟩
  have hchart : detLineChartEquiv (T.restrictScalars ℝ) (D₂.restrictScalars ℝ)
      (q.restrictScalars ℝ) h (detLineStabilizationEquiv (T.restrictScalars ℝ)
        (D₂.restrictScalars ℝ) hs (LinearEquiv.rTensor _ eB.detLineCongr t)) =
      TensorProduct.congr (LinearEquiv.detLineCongr (eqC.restrictScalars ℝ))
        (LinearEquiv.detLineCongr ((LinearEquiv.refl ℂ Λ).symm.restrictScalars ℝ)).dualMap t := by
    have hrefl : (LinearEquiv.refl ℂ Λ).symm.restrictScalars ℝ = LinearEquiv.refl ℝ Λ :=
      LinearEquiv.ext fun _ ↦ by simp
    rw [detLineChartEquiv_detLineStabilizationEquiv, heqC, hrefl, LinearEquiv.detLineCongr_refl,
      LinearEquiv.dualMap_refl, ← LinearEquiv.rTensor_trans_apply,
      ← LinearEquiv.detLineCongr_trans, LinearEquiv.rTensor]
  rw [hchart, isComplexPositiveTMulDual_congr_detLineCongr_iff]
  refine ⟨fun ht ↦ isComplexPositiveDetLine_detLineStabilizationEquiv hs eB heB ht,
    fun hz ↦ ?_⟩
  -- Conversely, compare `t` with a complex positive element `t₀`, whose image is complex
  -- positive too, so that the two images differ by a positive factor.
  have : FiniteDimensional ℂ G := Module.Finite.of_restrictScalars_finite ℝ ℂ G
  have : FiniteDimensional ℂ (T.coprod D₂).ker := LinearEquiv.finiteDimensional eqC.symm
  obtain ⟨t₀, ht₀⟩ := exists_isComplexPositiveTMulDual (E := (T.coprod D₂).ker) (F := Λ)
  obtain ⟨c, hc, hct⟩ :=
    (isComplexPositiveDetLine_detLineStabilizationEquiv hs eB heB ht₀).exists_pos_smul_eq hz
  let L := (LinearEquiv.rTensor _ eB.detLineCongr).trans
    (detLineStabilizationEquiv (T.restrictScalars ℝ) (D₂.restrictScalars ℝ) hs)
  have htt₀ : t = c • t₀ := L.injective (by rw [LinearEquiv.map_smul]; exact hct)
  exact htt₀ ▸ ht₀.smul hc

end Chart

section Continuity

/-! ### Continuity of complex orientations -/

variable {E Λ F G Λ₃ G₃ X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Module ℂ E] [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℂ F]
  [IsScalarTower ℝ ℂ F] [NormedAddCommGroup Λ] [NormedSpace ℂ Λ] [FiniteDimensional ℂ Λ]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup Λ₃] [NormedSpace ℝ Λ₃] [FiniteDimensional ℝ Λ₃]
  [NormedAddCommGroup G₃] [NormedSpace ℝ G₃] [FiniteDimensional ℝ G₃]
  [TopologicalSpace X] [PreconnectedSpace X] {T : X → E →L[ℂ] F}
  {D₂ : Λ →L[ℂ] F} {q : E × Λ →L[ℂ] G} {D₃ : Λ₃ →L[ℝ] F} {q₃ : E × Λ₃ →L[ℝ] G₃}

/-- **Complex orientations of a continuous family are continuous.** Let `T` be a family of
complex-linear operators over a preconnected space, continuous as a family of real operators,
with a complex kernel chart `(D₂, q)` valid at every parameter. Then in any real kernel chart
`(D₃, q₃)` of the underlying real operators valid at every parameter, the complex positive
elements of all the determinant lines of the family are read as positive multiples of one fixed
vector `w`. In other words, the complex orientations of the determinant lines form a continuous
orientation of the determinant line bundle of the family. Complex kernel charts exist near every
complex-linear operator whose underlying real operator is Fredholm
(`ContinuousLinearMap.IsFredholm.exists_isOpen_isInvertible_prod_coprod`). -/
theorem exists_forall_isComplexPositiveDetLine_detLineChartEquiv_eq_smul
    (hT : Continuous fun x ↦ (T x).restrictScalars ℝ)
    (h : ∀ x, (((T x).coprod D₂).prod q).IsInvertible)
    (h₃ : ∀ x, ((((T x).restrictScalars ℝ).coprod D₃).prod q₃).IsInvertible) :
    ∃ w, ∀ x (z : ((T x).restrictScalars ℝ : E →ₗ[ℝ] F).detLine),
      (T x : E →ₗ[ℂ] F).IsComplexPositiveDetLine z →
        ∃ c : ℝ, 0 < c ∧ detLineChartEquiv ((T x).restrictScalars ℝ) D₃ q₃ (h₃ x) z = c • w := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ isEmptyElim x⟩
  -- Complex kernel charts are kernel charts of the underlying real operators.
  have h' (x : X) : ((((T x).restrictScalars ℝ).coprod (D₂.restrictScalars ℝ)).prod
      (q.restrictScalars ℝ)).IsInvertible :=
    (h x).restrictScalars
  -- The elements read as a fixed complex positive `t₀` in the complex chart are complex positive.
  obtain ⟨t₀, ht₀⟩ := exists_isComplexPositiveTMulDual (E := G) (F := Λ)
  have hz₀ (x : X) : (T x : E →ₗ[ℂ] F).IsComplexPositiveDetLine
      ((detLineChartEquiv ((T x).restrictScalars ℝ) (D₂.restrictScalars ℝ)
        (q.restrictScalars ℝ) (h' x)).symm t₀) :=
    (isComplexPositiveTMulDual_detLineChartEquiv_iff (h' x)).1 (by
      rwa [LinearEquiv.apply_symm_apply])
  -- In the real chart they move by a continuous nowhere-vanishing factor, which is positive.
  obtain ⟨c, hc, hc0, hcx⟩ := exists_continuous_detLineChartEquiv_symm_eq_smul hT h₃ h' x₀
  set w := detLineChartEquiv ((T x₀).restrictScalars ℝ) D₃ q₃ (h₃ x₀)
    ((detLineChartEquiv ((T x₀).restrictScalars ℝ) (D₂.restrictScalars ℝ)
      (q.restrictScalars ℝ) (h' x₀)).symm t₀)
  have hw : w ≠ 0 := by
    simp only [w, ne_eq, LinearEquiv.map_eq_zero_iff]
    exact (IsComplexPositiveTMulDual.ne_zero ht₀)
  have hc₁ : c x₀ = 1 := by
    obtain ⟨ξ, hξ⟩ := Projective.exists_dual_eq_one ℝ hw
    have h₁ : ξ w = c x₀ • ξ w := (congrArg ξ (hcx x₀ t₀)).trans (ξ.map_smul _ _)
    rw [hξ, smul_eq_mul, mul_one] at h₁
    exact h₁.symm
  have hpos (x : X) : 0 < c x := by
    by_contra hle
    obtain ⟨y, hy⟩ := intermediate_value_univ x x₀ hc ⟨not_lt.1 hle, hc₁ ▸ zero_le_one⟩
    exact hc0 y hy
  refine ⟨w, fun x z hz ↦ ?_⟩
  -- The cokernel of `T x` is finite-dimensional, since `Λ` maps onto it.
  have : FiniteDimensional ℂ (F ⧸ (T x).range) := Module.Finite.of_surjective _
    ((parameterToCoker_surjective_iff_coprod_surjective _ _).2
      (surjective_of_isInvertible_prod (h x)))
  obtain ⟨s, hs, rfl⟩ := (hz₀ x).exists_pos_smul_eq hz
  exact ⟨s * c x, mul_pos hs (hpos x),
    ((detLineChartEquiv _ _ _ (h₃ x)).map_smul s _).trans (by rw [hcx, mul_smul])⟩

end Continuity

section KernelChart

/-! ### Complex kernel charts without complex norms -/

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Module ℂ E]
  [IsScalarTower ℝ ℂ E] [ContinuousConstSMul ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [Module ℂ F] [IsScalarTower ℝ ℂ F] [TopologicalSpace X]
  {T : X → E →L[ℂ] F} {x₀ : X}

/-- **A complex kernel coordinate at an onto operator.** Let `S` be a complex-linear operator
between real Banach spaces with compatible complex structures, `E` with continuous multiplication
by `i`, whose underlying real operator is onto with finite-dimensional kernel. Then there is a
complex-linear kernel coordinate `q : E →L[ℂ] ℂᵐ`, with `m` the complex dimension of the kernel,
for which the pair `(S, q)` of underlying real operators is invertible. The coordinate is a
continuous complex-linear projection onto the kernel of `S`
(`Submodule.ClosedComplemented.of_restrictScalars`), read in a complex basis of it; neither `E`
nor `F` needs a complex norm. -/
theorem exists_isInvertible_prod_restrictScalars_of_surjective {S : E →L[ℂ] F}
    (h₀ : Function.Surjective (S.restrictScalars ℝ))
    [FiniteDimensional ℝ (S.restrictScalars ℝ).ker] :
    ∃ q : E →L[ℂ] (Fin (finrank ℂ S.ker) → ℂ),
      ((S.restrictScalars ℝ).prod (q.restrictScalars ℝ)).IsInvertible := by
  have : FiniteDimensional ℝ S.ker := (kerEquiv S).symm.finiteDimensional
  have : FiniteDimensional ℂ S.ker := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have : FiniteDimensional ℝ (S.ker.restrictScalars ℝ) :=
    ((Submodule.restrictScalarsEquiv ℝ ℂ E S.ker).restrictScalars ℝ).symm.finiteDimensional
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_restrictScalars
    (Submodule.ClosedComplemented.of_finiteDimensional (S.ker.restrictScalars ℝ))
  -- Complex coordinates on the kernel, continuous since the kernel is finite-dimensional.
  let ε := (Module.finBasis ℂ S.ker).equivFun
  let εL : S.ker →L[ℂ] (Fin (finrank ℂ S.ker) → ℂ) :=
    ⟨ε.toLinearMap, LinearMap.continuous_of_finiteDimensional (ε.toLinearMap.restrictScalars ℝ)⟩
  have hεL (k : S.ker) : εL k = ε k := (rfl)
  refine ⟨εL ∘L P, ?_⟩
  -- The pair `e ↦ (S e, ε (P e))` is bijective, hence invertible.
  let B := (S.restrictScalars ℝ).prod ((εL ∘L P).restrictScalars ℝ)
  have hB (e : E) : B e = (S e, ε (P e)) := by simp [B, hεL]
  have hinj : B.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun e he ↦ ?_
    rw [coe_coe, hB, Prod.mk_eq_zero, LinearEquiv.map_eq_zero_iff] at he
    have hmem : e ∈ S.ker := he.1
    simpa [hP ⟨e, hmem⟩] using congrArg Subtype.val he.2
  have hsurj : B.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ⟨f, w⟩ ↦ ?_
    obtain ⟨e, rfl⟩ := h₀ f
    refine ⟨e - P e + ε.symm w, ?_⟩
    rw [coe_coe, hB]
    refine Prod.ext ?_ ?_
    · simp
    · simp [hP]
  exact ⟨ContinuousLinearEquiv.ofBijective B hinj hsurj, rfl⟩

/-- **Complex kernel charts at an onto operator.** Let `T` be a family of complex-linear operators
between real Banach spaces with compatible complex structures, continuous at `x₀` as a family of
real operators, with `T x₀` onto and with finite-dimensional kernel, of real dimension `2 m`. Then
there is a complex-linear kernel coordinate `q : E × ℂ⁰ →L[ℂ] ℂᵐ` such that, with the zero
stabilizer, the pair `(T x).coprod 0` and `q` of underlying real operators is invertible for every
`x` in an open neighbourhood of `x₀`. The coordinate is that of
`ContinuousLinearMap.exists_isInvertible_prod_restrictScalars_of_surjective` at `T x₀`; neither `E`
nor `F` needs a complex norm. Since the chart is complex,
`ContinuousLinearMap.isComplexPositiveTMulDual_detLineChartEquiv_iff` reads the complex
orientations of the determinant lines of all these `T x` as the complex orientation of
`det ℂᵐ ⊗ (det ℂ⁰)^*`. -/
theorem exists_isOpen_isInvertible_prod_coprod_of_surjective
    (hT : ContinuousAt (fun x ↦ (T x).restrictScalars ℝ) x₀)
    (h₀ : Function.Surjective ((T x₀).restrictScalars ℝ))
    [FiniteDimensional ℝ ((T x₀).restrictScalars ℝ).ker] :
    ∃ m : ℕ, finrank ℝ ((T x₀).restrictScalars ℝ).ker = 2 * m ∧
      ∃ q : E × (Fin 0 → ℂ) →L[ℂ] (Fin m → ℂ), ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
        ∀ x ∈ U, ((((T x).restrictScalars ℝ).coprod
          ((0 : (Fin 0 → ℂ) →L[ℂ] F).restrictScalars ℝ)).prod
            (q.restrictScalars ℝ)).IsInvertible := by
  obtain ⟨q, hq⟩ := exists_isInvertible_prod_restrictScalars_of_surjective h₀
  refine ⟨_, ?_, q ∘L fst ℂ E (Fin 0 → ℂ), ?_⟩
  · rw [← (kerEquiv (T x₀)).finrank_eq, finrank_real_eq_two_mul_finrank_complex]
  -- With the zero stabilizer by `ℂ⁰`, the pair at `x₀` is the invertible pair of `q` after the
  -- identification `E × ℂ⁰ ≃ E`.
  have h : (((T x₀).restrictScalars ℝ).coprod
      ((0 : (Fin 0 → ℂ) →L[ℂ] F).restrictScalars ℝ)).prod
        ((q ∘L fst ℂ E (Fin 0 → ℂ)).restrictScalars ℝ) =
      ((T x₀).restrictScalars ℝ).prod (q.restrictScalars ℝ) ∘L
        (ContinuousLinearEquiv.prodUnique ℝ E (Fin 0 → ℂ) : E × (Fin 0 → ℂ) →L[ℝ] E) := by
    refine ContinuousLinearMap.ext fun ⟨e, l⟩ ↦ ?_
    simp [Subsingleton.elim l 0]
  exact exists_isOpen_isInvertible_prod (hT.continuousLinearMapCoprod continuousAt_const)
    (h ▸ hq.comp isInvertible_equiv)

/-- **Complex kernel charts at a Fredholm operator.** Let `T₀` be a complex-linear operator between
real Banach spaces with compatible complex structures, `E` with continuous multiplication by `i`,
whose underlying real operator is Fredholm. Then `T₀` has a complex kernel chart: a complex-linear
stabilization `D₂ : ℂⁿ →L[ℂ] F` and a complex-linear kernel coordinate `q : E × ℂⁿ →L[ℂ] ℂᵐ` for
which the pair `(A.coprod D₂, q)` of real operators is invertible for every real operator `A` in an
open neighbourhood of `T₀`. The stabilization sends the standard basis of `ℂⁿ` to vectors spanning
`F` modulo the range of `T₀`, and the coordinate is that of
`ContinuousLinearMap.exists_isInvertible_prod_restrictScalars_of_surjective` at the onto operator
`T₀.coprod D₂`. This is `ContinuousLinearMap.IsFredholm.exists_isOpen_kernelChart` with a
complex chart, without a complex norm on `E` or `F`. -/
theorem IsFredholm.exists_isOpen_isInvertible_prod_coprod {T₀ : E →L[ℂ] F}
    (hF : IsFredholm (T₀.restrictScalars ℝ)) :
    ∃ (n m : ℕ) (D₂ : (Fin n → ℂ) →L[ℂ] F) (q : E × (Fin n → ℂ) →L[ℂ] (Fin m → ℂ))
      (U : Set (E →L[ℝ] F)), IsOpen U ∧ T₀.restrictScalars ℝ ∈ U ∧
      ∀ A ∈ U, ((A.coprod (D₂.restrictScalars ℝ)).prod (q.restrictScalars ℝ)).IsInvertible := by
  have : FiniteDimensional ℂ (F ⧸ LinearMap.range (T₀ : E →ₗ[ℂ] F)) :=
    hF.finiteDimensional_quotient_range_of_restrictScalars_eq (f := (T₀ : E →ₗ[ℂ] F)) rfl
  -- Finitely many vectors `v i` span `F` modulo the range of `T₀`; they give a stabilization
  -- `D₂`, continuous since `ℂⁿ` is finite-dimensional, with `T₀.coprod D₂` onto (as a function it
  -- is the onto map `hv`).
  obtain ⟨n, v, -, hv⟩ := LinearMap.exists_surjective_coprod_fintypeLinearCombination
    (f := (T₀ : E →ₗ[ℂ] F)) (S := Set.univ) (by simp)
  let D₂ : (Fin n → ℂ) →L[ℂ] F := ⟨Fintype.linearCombination ℂ v,
    LinearMap.continuous_of_finiteDimensional ((Fintype.linearCombination ℂ v).restrictScalars ℝ)⟩
  have hsurj : Function.Surjective ((T₀.coprod D₂).restrictScalars ℝ) := hv
  have hSℝ : (T₀.coprod D₂).restrictScalars ℝ =
      (T₀.restrictScalars ℝ).coprod (D₂.restrictScalars ℝ) := by
    ext <;> simp
  have : FiniteDimensional ℝ ((T₀.coprod D₂).restrictScalars ℝ).ker := by
    rw [hSℝ]
    exact (hF.coprod_of_finiteDimensional _).finite_ker
  obtain ⟨q, hq⟩ := exists_isInvertible_prod_restrictScalars_of_surjective hsurj
  rw [hSℝ] at hq
  obtain ⟨U, hU, hxU, hUinv⟩ := exists_isOpen_isInvertible_prod (q := q.restrictScalars ℝ)
    (continuous_id.continuousLinearMapCoprod
      (continuous_const (y := D₂.restrictScalars ℝ))).continuousAt hq
  exact ⟨_, _, D₂, q, U, hU, hxU, hUinv⟩

end KernelChart

end ContinuousLinearMap

/-! ### Complex orientations along families -/

open Filter Set Topology ContinuousLinearMap

namespace TauCeti

section Coherence

section Chart

variable {E Λ F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [Module ℂ Λ] [IsScalarTower ℝ ℂ Λ]
  [FiniteDimensional ℝ Λ] [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℂ F]
  [IsScalarTower ℝ ℂ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [Module ℂ G]
  [IsScalarTower ℝ ℂ G] [FiniteDimensional ℝ G] {D₂ : Λ →L[ℂ] F} {q : E × Λ →L[ℂ] G}
  {T T' : E →L[ℂ] F}

/-- A complex kernel chart reads complex positive elements of the determinant lines of two
complex-linear operators as positive multiples of each other. -/
private theorem sameRay_detLineChartEquiv_of_isComplexPositiveDetLine
    (h : (((T.restrictScalars ℝ).coprod (D₂.restrictScalars ℝ)).prod
      (q.restrictScalars ℝ)).IsInvertible)
    (h' : (((T'.restrictScalars ℝ).coprod (D₂.restrictScalars ℝ)).prod
      (q.restrictScalars ℝ)).IsInvertible)
    {z : (T.restrictScalars ℝ : E →ₗ[ℝ] F).detLine}
    {z' : (T'.restrictScalars ℝ : E →ₗ[ℝ] F).detLine}
    (hz : (T : E →ₗ[ℂ] F).IsComplexPositiveDetLine z)
    (hz' : (T' : E →ₗ[ℂ] F).IsComplexPositiveDetLine z') :
    SameRay ℝ (detLineChartEquiv (T'.restrictScalars ℝ) _ _ h' z')
      (detLineChartEquiv (T.restrictScalars ℝ) _ _ h z) := by
  have : FiniteDimensional ℂ Λ := Module.Finite.of_restrictScalars_finite ℝ ℂ Λ
  have : FiniteDimensional ℂ G := Module.Finite.of_restrictScalars_finite ℝ ℂ G
  obtain ⟨c, hc, hcz⟩ :=
    ((isComplexPositiveTMulDual_detLineChartEquiv_iff h).2 hz).exists_pos_smul_eq
      ((isComplexPositiveTMulDual_detLineChartEquiv_iff h').2 hz')
  rw [hcz]
  exact SameRay.sameRay_pos_smul_left _ hc

end Chart

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Module ℂ E]
  [IsScalarTower ℝ ℂ E] [ContinuousConstSMul ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [Module ℂ F] [IsScalarTower ℝ ℂ F] [TopologicalSpace X]
  {T : X → E →L[ℂ] F} {s : Set X}

/-- **Complex orientations are coherent.** Along a family of complex-linear operators between real
Banach spaces with compatible complex structures, `E` with continuous multiplication by `i`, whose
underlying real operators are continuous and Fredholm on `s`, a family of complex positive
elements of their determinant lines is coherent on `s`: the complex orientations form a
continuous orientation of the determinant line bundle over `s`. The complex structures need not
come from complex norms. -/
theorem isDetLineCoherentOn_of_isComplexPositiveDetLine
    (hT : ContinuousOn (fun x ↦ (T x).restrictScalars ℝ) s)
    (hF : ∀ x ∈ s, IsFredholm ((T x).restrictScalars ℝ))
    {v : ∀ x, ((T x).restrictScalars ℝ : E →ₗ[ℝ] F).detLine}
    (hv : ∀ x ∈ s, (T x : E →ₗ[ℂ] F).IsComplexPositiveDetLine (v x)) :
    IsDetLineCoherentOn (fun x ↦ (T x).restrictScalars ℝ) v s := by
  refine isDetLineCoherentOn_iff.2 fun x₀ hx₀ ↦ ?_
  -- A complex kernel chart of `T x₀`, valid near it, is a kernel chart of the real operators.
  obtain ⟨n, m, D₂, q, U, hU, hxU, hinv⟩ :=
    (hF x₀ hx₀).exists_isOpen_isInvertible_prod_coprod
  have := (hF x₀ hx₀).finiteDimensional_quotient_range_of_restrictScalars_eq
    (f := (T x₀ : E →ₗ[ℂ] F)) rfl
  refine isDetLineCoherentWithinAt_of_eventually_sameRay (hT x₀ hx₀) (hF x₀ hx₀)
    (hv x₀ hx₀).ne_zero (hinv _ hxU) ?_
  filter_upwards [(hT x₀ hx₀).tendsto.eventually (hU.mem_nhds hxU), self_mem_nhdsWithin]
    with x hxU' hx
  exact ⟨hinv _ hxU', sameRay_detLineChartEquiv_of_isComplexPositiveDetLine _ _ (hv x₀ hx₀)
    (hv x hx)⟩

end Coherence

end TauCeti

namespace ContinuousLinearMap.IsFredholm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℂ F] [IsScalarTower ℝ ℂ F] {A : E →L[ℂ] F}

/-- The determinant line of a complex-linear operator whose underlying real operator is Fredholm
has a complex positive element. -/
theorem exists_isComplexPositiveDetLine (hA : IsFredholm (A.restrictScalars ℝ)) :
    ∃ z : (A.restrictScalars ℝ : E →ₗ[ℝ] F).detLine,
      (A : E →ₗ[ℂ] F).IsComplexPositiveDetLine z ∧ z ≠ 0 := by
  have := hA.finiteDimensional_ker_of_restrictScalars_eq (f := (A : E →ₗ[ℂ] F)) rfl
  have := hA.finiteDimensional_quotient_range_of_restrictScalars_eq (f := (A : E →ₗ[ℂ] F)) rfl
  obtain ⟨z, hz⟩ := (A : E →ₗ[ℂ] F).exists_isComplexPositiveDetLine
  exact ⟨z, hz, hz.ne_zero⟩

/-- The **complex orientation** of the determinant line of the real operator underlying a
complex-linear operator `A` which is Fredholm as a real operator: the orientation given by its
complex positive elements (`LinearMap.IsComplexPositiveDetLine`), which orient the complex kernel
and cokernel of `A` by their complex structures. The complex structures of `E` and `F` need not
come from complex norms. -/
def complexDetLineOrientation (hA : IsFredholm (A.restrictScalars ℝ)) :
    Module.Ray ℝ (A.restrictScalars ℝ : E →ₗ[ℝ] F).detLine :=
  rayOfNeZero ℝ hA.exists_isComplexPositiveDetLine.choose
    hA.exists_isComplexPositiveDetLine.choose_spec.2

/-- The complex orientation is the orientation of any complex positive element of the
determinant line. -/
theorem complexDetLineOrientation_eq (hA : IsFredholm (A.restrictScalars ℝ))
    {z : (A.restrictScalars ℝ : E →ₗ[ℝ] F).detLine}
    (hz : (A : E →ₗ[ℂ] F).IsComplexPositiveDetLine z) (hz0 : z ≠ 0) :
    hA.complexDetLineOrientation = rayOfNeZero ℝ z hz0 := by
  have := hA.finiteDimensional_quotient_range_of_restrictScalars_eq (f := (A : E →ₗ[ℂ] F)) rfl
  obtain ⟨c, hc, rfl⟩ := hA.exists_isComplexPositiveDetLine.choose_spec.1.exists_pos_smul_eq hz
  exact (ray_pos_smul _ hc _).symm

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Module ℂ E']
  [IsScalarTower ℝ ℂ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [Module ℂ F']
  [IsScalarTower ℝ ℂ F'] {A' : E' →L[ℂ] F'}

/-- **Conjugate-linear transport of complex orientations.** Let real isomorphisms `e₁ : E ≃ E'` and
`e₂ : F ≃ F'` anticommute with multiplication by `i`, that is, be conjugate linear, and conjugate
the complex-linear operator `A` to `A'`: `A' ∘ e₁ = e₂ ∘ A`. Transport along this commuting square
(`LinearMap.detLineCongr`) carries the complex orientation of `A` to `(-1) ^ (k + c)` times the
complex orientation of `A'`, where `k` and `c` are the complex dimensions of the kernel and the
cokernel of `A`. The sign is `(-1)` to the complex index of `A`. -/
theorem map_detLineCongr_complexDetLineOrientation_eq_neg_one_pow_smul
    (hA : IsFredholm (A.restrictScalars ℝ)) (hA' : IsFredholm (A'.restrictScalars ℝ))
    (e₁ : E ≃ₗ[ℝ] E') (e₂ : F ≃ₗ[ℝ] F')
    (h : (A'.restrictScalars ℝ : E' →ₗ[ℝ] F') ∘ₗ e₁.toLinearMap =
      e₂.toLinearMap ∘ₗ (A.restrictScalars ℝ : E →ₗ[ℝ] F))
    (he₁ : ∀ x, e₁ (Complex.I • x) = -(Complex.I • e₁ x))
    (he₂ : ∀ y, e₂ (Complex.I • y) = -(Complex.I • e₂ y)) :
    Module.Ray.map ((A.restrictScalars ℝ : E →ₗ[ℝ] F).detLineCongr e₁ e₂ h)
        hA.complexDetLineOrientation =
      (-1 : ℝˣ) ^ (finrank ℂ (LinearMap.ker (A : E →ₗ[ℂ] F)) +
        finrank ℂ (F ⧸ LinearMap.range (A : E →ₗ[ℂ] F))) • hA'.complexDetLineOrientation := by
  have := hA.finiteDimensional_ker_of_restrictScalars_eq (f := (A : E →ₗ[ℂ] F)) rfl
  have := hA.finiteDimensional_quotient_range_of_restrictScalars_eq (f := (A : E →ₗ[ℂ] F)) rfl
  have := hA'.finiteDimensional_quotient_range_of_restrictScalars_eq (f := (A' : E' →ₗ[ℂ] F')) rfl
  obtain ⟨z, hz, hz0⟩ := hA.exists_isComplexPositiveDetLine
  -- The commuting square, read for the complex-linear maps underlying `A` and `A'`.
  have h' : (A' : E' →ₗ[ℂ] F').restrictScalars ℝ ∘ₗ e₁.toLinearMap =
      e₂.toLinearMap ∘ₗ (A : E →ₗ[ℂ] F).restrictScalars ℝ := by
    simpa only [ContinuousLinearMap.coe_restrictScalars] using h
  have hz' : (A' : E' →ₗ[ℂ] F').IsComplexPositiveDetLine
      ((-1 : ℝ) ^ (finrank ℂ (LinearMap.ker (A : E →ₗ[ℂ] F)) +
        finrank ℂ (F ⧸ LinearMap.range (A : E →ₗ[ℂ] F))) •
        (A.restrictScalars ℝ : E →ₗ[ℝ] F).detLineCongr e₁ e₂ h z) :=
    hz.neg_one_pow_smul_detLineCongr e₁ e₂ h' he₁ he₂
  rw [hA.complexDetLineOrientation_eq hz hz0, Module.Ray.map_apply,
    hA'.complexDetLineOrientation_eq hz' (smul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      ((LinearEquiv.map_ne_zero_iff _).2 hz0)), smul_rayOfNeZero]
  -- The two signs `(-1) ^ (k + c)` cancel.
  congr 1
  simp [Units.smul_def, smul_smul, ← mul_pow, -ContinuousLinearMap.coe_restrictScalars]

end ContinuousLinearMap.IsFredholm

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Module ℂ E]
  [IsScalarTower ℝ ℂ E] [ContinuousConstSMul ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [Module ℂ F] [IsScalarTower ℝ ℂ F]

/-- **Transport preserves complex orientations.** Along a path of complex-linear operators whose
underlying real operators are continuous and Fredholm between `a` and `b`, orientation transport
of the determinant lines of the underlying real operators carries the complex orientation at `a`
to the complex orientation at `b`. The complex structures need not come from complex norms. -/
theorem detLineOrientationTransport_complexDetLineOrientation {T : ℝ → E →L[ℂ] F} {a b : ℝ}
    (hT : ContinuousOn (fun t ↦ (T t).restrictScalars ℝ) (uIcc a b))
    (hF : ∀ t ∈ uIcc a b, IsFredholm ((T t).restrictScalars ℝ)) :
    detLineOrientationTransport (T := fun t ↦ (T t).restrictScalars ℝ) a b hT hF
        (hF a left_mem_uIcc).complexDetLineOrientation =
      (hF b right_mem_uIcc).complexDetLineOrientation := by
  classical
  -- A family of complex positive elements along the path.
  let v : ∀ t, ((T t).restrictScalars ℝ : E →ₗ[ℝ] F).detLine := fun t ↦
    if h : IsFredholm ((T t).restrictScalars ℝ) then h.exists_isComplexPositiveDetLine.choose
    else 0
  have hv (t : ℝ) (ht : t ∈ uIcc a b) :
      (T t : E →ₗ[ℂ] F).IsComplexPositiveDetLine (v t) ∧ v t ≠ 0 := by
    simp only [v, dite_eq_left (hF t ht)]
    exact (hF t ht).exists_isComplexPositiveDetLine.choose_spec
  have hcoh := isDetLineCoherentOn_of_isComplexPositiveDetLine hT hF fun t ht ↦ (hv t ht).1
  rw [(hF a left_mem_uIcc).complexDetLineOrientation_eq (hv a left_mem_uIcc).1
      (hv a left_mem_uIcc).2,
    (hF b right_mem_uIcc).complexDetLineOrientation_eq (hv b right_mem_uIcc).1
      (hv b right_mem_uIcc).2]
  exact detLineOrientationTransport_rayOfNeZero _ _ hcoh

section Invertible

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℂ F] [IsScalarTower ℝ ℂ F]

/-- A complex positive element `z` of the determinant line of a complex-linear map `f` whose
underlying real map is an onto operator `A` is nonzero, and so is its image in the determinant line
of `A`. -/
theorem _root_.LinearMap.IsComplexPositiveDetLine.detLineCongrOfEq_ne_zero {f : E →ₗ[ℂ] F}
    {z : (f.restrictScalars ℝ).detLine} (hz : f.IsComplexPositiveDetLine z) {A : E →L[ℝ] F}
    (hf : f.restrictScalars ℝ = A) (hA : Function.Surjective A) :
    LinearMap.detLineCongrOfEq hf z ≠ 0 := by
  rw [LinearEquiv.map_ne_zero_iff]
  refine hz.ne_zero_of_surjective ?_
  rw [← LinearMap.coe_restrictScalars ℝ f, hf, ContinuousLinearMap.coe_coe]
  exact hA

/-- A complex positive element `z` of the determinant line of a complex-linear map `f` whose
underlying real map is a Fredholm operator `A` is nonzero, and so is its image in the determinant
line of `A`. -/
theorem _root_.LinearMap.IsComplexPositiveDetLine.detLineCongrOfEq_ne_zero_of_isFredholm
    {f : E →ₗ[ℂ] F} {z : (f.restrictScalars ℝ).detLine} (hz : f.IsComplexPositiveDetLine z)
    {A : E →L[ℝ] F} (hf : f.restrictScalars ℝ = A) (hA : A.IsFredholm) :
    LinearMap.detLineCongrOfEq hf z ≠ 0 :=
  have := hA.finiteDimensional_quotient_range_of_restrictScalars_eq hf
  (LinearEquiv.map_ne_zero_iff _).2 hz.ne_zero

variable [CompleteSpace E] [CompleteSpace F]

/-- **Transport from a complex-linear operator along invertible operators.** Let `T` be a path of
invertible operators between real Banach spaces with compatible complex structures, continuous
between `a` and `b`, whose operator `T a` is complex linear: it is the real map underlying `f`.
Orientation transport carries the complex orientation of `T a`, that of any complex positive
element `z` of its determinant line (`LinearMap.IsComplexPositiveDetLine`), to the orientation of
the determinant line of `T b` given by invertibility, that of the element `1` under
`LinearMap.detLineEquivOfBijective`. So, relative to the complex orientation at `T a`, the
determinant sign of `T b` is positive. The complex structures need not come from complex norms. -/
theorem detLineOrientationTransport_rayOfNeZero_detLineCongrOfEq_of_isComplexPositiveDetLine
    {T : ℝ → E →L[ℝ] F} {a b : ℝ} (hT : ContinuousOn T (uIcc a b))
    (hinv : ∀ t ∈ uIcc a b, (T t).IsInvertible) {f : E →ₗ[ℂ] F}
    (hf : f.restrictScalars ℝ = T a) {z : (f.restrictScalars ℝ).detLine}
    (hz : f.IsComplexPositiveDetLine z) :
    detLineOrientationTransport a b hT (fun t ht ↦ (hinv t ht).isFredholm)
        (rayOfNeZero ℝ (LinearMap.detLineCongrOfEq hf z)
          (hz.detLineCongrOfEq_ne_zero hf (hinv a left_mem_uIcc).surjective)) =
      rayOfNeZero ℝ ((LinearMap.detLineEquivOfBijective
        (hinv b right_mem_uIcc).bijective).symm 1) (by simp) := by
  have hfb : Function.Bijective (f.restrictScalars ℝ) := by
    rw [hf, ContinuousLinearMap.coe_coe]
    exact (hinv a left_mem_uIcc).bijective
  have : Subsingleton (F ⧸ LinearMap.range f) :=
    Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 hfb.2)
  -- `z` is a positive multiple of the element `1` of invertibility, which is complex positive.
  obtain ⟨c, hc, rfl⟩ :=
    (f.isComplexPositiveDetLine_detLineEquivOfBijective_symm_one hfb).exists_pos_smul_eq hz
  simp_rw [LinearEquiv.map_smul]
  rw [ray_pos_smul ((LinearEquiv.map_ne_zero_iff _).2 ((LinearEquiv.map_ne_zero_iff _).2
      one_ne_zero)) hc,
    ← detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijective_symm_one hT hinv]
  congr 2
  apply (LinearMap.detLineEquivOfBijective (hinv a left_mem_uIcc).bijective).injective
  rw [LinearMap.detLineEquivOfBijective_detLineCongrOfEq, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

end Invertible

section DirectSum

/-! ### Complex orientations of direct sums along paths -/

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℂ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [Module ℂ E'] [IsScalarTower ℝ ℂ E'] [CompleteSpace E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [Module ℂ F'] [IsScalarTower ℝ ℂ F'] [CompleteSpace F']
  {T : ℝ → E →L[ℝ] F} {T' : ℝ → E' →L[ℝ] F'} {a b : ℝ}

/-- **Transport of the complex orientation of a direct sum.** Let `T` and `T'` be paths of
operators between real Banach spaces with compatible complex structures, continuous and Fredholm
between `a` and `b`, whose operators at `a` are complex linear: `T a` and `T' a` are the real maps
underlying `f` and `f'`, and their direct sum is the real map underlying `h`. If transport along
`T` and `T'` carries the complex orientations at `a`, those of complex positive elements `z₁` and
`z₁'`, to the orientations of `u` and `u'`, then transport along `T ⊕ T'` carries the complex
orientation of `h` to that of the direct sum of `u` and `u'`, normalized by the sign
`(-1) ^ (dim coker T b * dim coker T' b)` of `TauCeti.detLineOrientationTransport_prodMap`. So
determinant signs relative to complex-linear references multiply over direct sums. -/
theorem detLineOrientationTransport_prodMap_of_isComplexPositiveDetLine
    (hT : ContinuousOn T (uIcc a b)) (hT' : ContinuousOn T' (uIcc a b))
    (hF : ∀ t ∈ uIcc a b, IsFredholm (T t)) (hF' : ∀ t ∈ uIcc a b, IsFredholm (T' t))
    [FiniteDimensional ℝ (T b).ker] [FiniteDimensional ℝ (F ⧸ (T b).range)]
    [FiniteDimensional ℝ (T' b).ker] [FiniteDimensional ℝ (F' ⧸ (T' b).range)]
    {f : E →ₗ[ℂ] F} {f' : E' →ₗ[ℂ] F'} {h : E × E' →ₗ[ℂ] F × F'}
    (hf : f.restrictScalars ℝ = T a) (hf' : f'.restrictScalars ℝ = T' a)
    (hh : h.restrictScalars ℝ = ((T a).prodMap (T' a) : E × E' →ₗ[ℝ] F × F'))
    {z₁ : (f.restrictScalars ℝ).detLine} {z₁' : (f'.restrictScalars ℝ).detLine}
    {z : (h.restrictScalars ℝ).detLine} (hz₁ : f.IsComplexPositiveDetLine z₁)
    (hz₁' : f'.IsComplexPositiveDetLine z₁') (hz : h.IsComplexPositiveDetLine z)
    {u : (T b : E →ₗ[ℝ] F).detLine} {u' : (T' b : E' →ₗ[ℝ] F').detLine} (hu : u ≠ 0)
    (hu' : u' ≠ 0)
    (htr : detLineOrientationTransport a b hT hF (rayOfNeZero ℝ (LinearMap.detLineCongrOfEq hf z₁)
      (hz₁.detLineCongrOfEq_ne_zero_of_isFredholm hf (hF a left_mem_uIcc))) = rayOfNeZero ℝ u hu)
    (htr' : detLineOrientationTransport a b hT' hF' (rayOfNeZero ℝ
      (LinearMap.detLineCongrOfEq hf' z₁')
      (hz₁'.detLineCongrOfEq_ne_zero_of_isFredholm hf' (hF' a left_mem_uIcc))) =
        rayOfNeZero ℝ u' hu') :
    detLineOrientationTransport (T := fun t ↦ (T t).prodMap (T' t)) a b (hT.prod_mapL ℝ hT')
        (fun t ht ↦ (hF t ht).prodMap (hF' t ht))
        (rayOfNeZero ℝ (LinearMap.detLineCongrOfEq hh z)
          (hz.detLineCongrOfEq_ne_zero_of_isFredholm hh
            ((hF a left_mem_uIcc).prodMap (hF' a left_mem_uIcc)))) =
      rayOfNeZero ℝ ((-1 : ℝ) ^ (finrank ℝ (F ⧸ (T b).range) * finrank ℝ (F' ⧸ (T' b).range)) •
          ((LinearMap.detLineProdMapEquiv (T b : E →ₗ[ℝ] F) (T' b : E' →ₗ[ℝ] F')).symm (u ⊗ₜ u') :
            ((T b).prodMap (T' b) : E × E' →ₗ[ℝ] F × F').detLine))
        (LinearMap.neg_one_pow_smul_detLineProdMapEquiv_symm_tmul_ne_zero _ _ _ hu hu') := by
  have := (hF a left_mem_uIcc).finite_ker
  have := (hF a left_mem_uIcc).finite_coker
  have := (hF' a left_mem_uIcc).finite_ker
  have := (hF' a left_mem_uIcc).finite_coker
  have hh' : (f.restrictScalars ℝ).prodMap (f'.restrictScalars ℝ) = h.restrictScalars ℝ := by
    rw [hh, hf, hf', ContinuousLinearMap.coe_prodMap]
  -- The kernels and cokernels of `f` and `f'` are finite-dimensional over `ℂ`.
  have := (hF a left_mem_uIcc).finiteDimensional_ker_of_restrictScalars_eq hf
  have := (hF' a left_mem_uIcc).finiteDimensional_ker_of_restrictScalars_eq hf'
  have := (hF a left_mem_uIcc).finiteDimensional_quotient_range_of_restrictScalars_eq hf
  have := (hF' a left_mem_uIcc).finiteDimensional_quotient_range_of_restrictScalars_eq hf'
  have := ((hF a left_mem_uIcc).prodMap
    (hF' a left_mem_uIcc)).finiteDimensional_quotient_range_of_restrictScalars_eq hh
  -- `z` is a positive multiple of the direct sum of `z₁` and `z₁'`.
  obtain ⟨c, hc, rfl⟩ :=
    (hz₁.detLineCongrOfEq_detLineProdMapEquiv_symm_tmul hh' hz₁').exists_pos_smul_eq hz
  -- The normalizing sign at `a` is `1`, since the cokernel of `T a` is a complex vector space.
  have heven : Even (finrank ℝ (F ⧸ (T a).range)) := by
    rw [← hf]
    exact f.even_finrank_quotient_range_restrictScalars
  -- Read through `hh`, the direct sum of `z₁` and `z₁'` is the normalized direct sum of their
  -- images in the determinant lines of `T a` and `T' a`.
  have key : LinearMap.detLineCongrOfEq hh (LinearMap.detLineCongrOfEq hh'
      ((LinearMap.detLineProdMapEquiv _ _).symm (z₁ ⊗ₜ z₁'))) =
      ((-1 : ℝ) ^ (finrank ℝ (F ⧸ (T a).range) * finrank ℝ (F' ⧸ (T' a).range)) •
        (LinearMap.detLineProdMapEquiv (T a : E →ₗ[ℝ] F) (T' a : E' →ₗ[ℝ] F')).symm
          (LinearMap.detLineCongrOfEq hf z₁ ⊗ₜ LinearMap.detLineCongrOfEq hf' z₁') :
        ((T a).prodMap (T' a) : E × E' →ₗ[ℝ] F × F').detLine) := by
    rw [(heven.mul_right _).neg_one_pow, one_smul, ← LinearEquiv.trans_apply,
      LinearMap.detLineCongrOfEq_trans]
    refine (LinearMap.detLineProdMapEquiv (T a : E →ₗ[ℝ] F) (T' a : E' →ₗ[ℝ] F')).injective ?_
    rw [LinearEquiv.apply_symm_apply]
    refine (LinearMap.detLineProdMapEquiv_detLineCongrOfEq _ _ hf hf' _).trans ?_
    rw [LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul]
  have hv₀ := hz₁.detLineCongrOfEq_ne_zero_of_isFredholm hf (hF a left_mem_uIcc)
  have hv₀' := hz₁'.detLineCongrOfEq_ne_zero_of_isFredholm hf' (hF' a left_mem_uIcc)
  have hne := LinearMap.neg_one_pow_smul_detLineProdMapEquiv_symm_tmul_ne_zero
    (T a : E →ₗ[ℝ] F) (T' a : E' →ₗ[ℝ] F') (finrank ℝ (F ⧸ (T a).range) *
      finrank ℝ (F' ⧸ (T' a).range)) hv₀ hv₀'
  have hX : LinearMap.detLineCongrOfEq hh (LinearMap.detLineCongrOfEq hh'
      ((LinearMap.detLineProdMapEquiv _ _).symm (z₁ ⊗ₜ z₁'))) ≠ 0 := by
    rw [key]
    exact hne
  have hray : rayOfNeZero ℝ _ hX = rayOfNeZero ℝ _ hne :=
    (ray_eq_iff hX hne).2 (by rw [key]; exact .rfl)
  simp_rw [LinearEquiv.map_smul]
  rw [ray_pos_smul hX hc, hray]
  exact detLineOrientationTransport_prodMap hT hT' hF hF' hv₀ hv₀' hu hu' htr htr'

end DirectSum

end TauCeti
