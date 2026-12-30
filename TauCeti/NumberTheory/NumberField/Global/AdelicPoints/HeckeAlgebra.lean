/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.RestrictedProduct
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Pushforward
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ProductLevel
public import TauCeti.RepresentationTheory.Smooth.Hecke.RestrictedProduct
public import TauCeti.Topology.Algebra.PointTopology.Separation
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.RestrictedProduct.Congr.Basic

/-!
# The Hecke algebra of the finite adelic points of an affine group

Let `R` be a Dedekind domain with fraction field `K` and let `G = Spec H` be an affine group over
`K`. Choose compact open subgroups `U_v ≤ G(K_v)` at the finite places which are, at almost all
places, the integral points `𝓗(𝒪_v)` of an integral model `𝓗` of `G` away from a finite set of
places. Let `A` be a commutative semiring, `ν_v` an `A`-valued Haar measure on `G(K_v)` giving `U_v`
an invertible volume, and `μ` an `A`-valued Haar measure on `G(𝔸_{K,f})` giving `∏_v U_v` an
invertible volume. Then the Hecke algebra of `G(𝔸_{K,f})` is the restricted tensor product of the
local Hecke algebras with respect to the idempotents `e_{U_v}`
(`TauCeti.IntegralModel.SIntegerModel.heckeAlgebraEquiv`). A restricted pure tensor `⨂ₜ v, f_v`
corresponds to the function `x ↦ μ(∏_v U_v)⁻¹ ∏ᶠ v, ν_v(U_v) f_v(x_v)`, which is
`x ↦ ∏ᶠ v, f_v(x_v)` when `μ` is the product of the `ν_v`. The factorization does not depend on the
integral model.

Let `ρ_v` be smooth representations of the `G(K_v)` with reference vectors `w_v`, almost all of them
fixed by `U_v`. Then `G(𝔸_{K,f})` acts on the restricted tensor product of the `ρ_v`, and the
element of the Hecke algebra corresponding to `⨂ₜ v, f_v` sends `⨂ₜ v, x_v` to `⨂ₜ v, f_v · x_v`. So
the Hecke eigenvalues of a restricted tensor product at a place `v` are those of its factor `ρ_v`.

An integral model away from `S` has the integral points as restricting subgroup only outside `S`; at
the places of `S` the subgroup `IntegralModel.SIntegerModel.level` is all of `G(K_v)`, which need
not be compact. That is why the family `U_v` is chosen separately.

## Main definitions

* `TauCeti.IntegralModel.SIntegerModel.openProductLevel`: the product level `∏_v U_v` as an open
  subgroup.
* `TauCeti.IntegralModel.SIntegerModel.restrictedProductOfLevelsContinuousMulEquiv`: the
  isomorphism of topological groups `G(𝔸_{K,f}) ≃ₜ* Πʳ v, [G(K_v), U_v]`.
* `TauCeti.IntegralModel.SIntegerModel.heckeAlgebraEquiv`: the factorization of the Hecke algebra.

## Main results

* `TauCeti.IntegralModel.SIntegerModel.heckeAlgebraEquiv_tprod_apply`,
  `TauCeti.IntegralModel.SIntegerModel.heckeAlgebraEquiv_tprod_apply_of_eq_finprod`: the function of
  a restricted pure tensor.
* `TauCeti.IntegralModel.SIntegerModel.heckeAlgebraEquiv_tprod_normalizedIndicator`: the reference
  pure tensor corresponds to the idempotent of `∏_v U_v`.
* `TauCeti.IntegralModel.SIntegerModel.heckeAlgebraEquiv_eq`: independence of the integral model.
* `TauCeti.IntegralModel.SIntegerModel.integratedActionHom_heckeAlgebraEquiv_tprod`: restricted pure
  tensors act factorwise on restricted tensor products of smooth representations.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), §§2–3.
-/

public section

open Filter IsDedekindDomain LocallyConstant TopologicalSpace
open scoped RestrictedProduct

namespace TauCeti.IntegralModel.SIntegerModel

open AdelicPoints

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S)
  {U : ∀ v, OpenSubgroup (LocalPoints R K H v)}

/-- The product level `∏_v U_v` of a family of open subgroups `U_v ≤ G(K_v)` which are, at almost
all places, the integral points of an integral model, as an open subgroup of `G(𝔸_{K,f})`. The model
enters only through the proof of openness. -/
@[expose, simps! toSubgroup]
noncomputable def openProductLevel (U : ∀ v, OpenSubgroup (LocalPoints R K H v))
    (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v) :
    OpenSubgroup (FiniteAdelicPoints R K H) where
  toSubgroup := productLevel fun v ↦ (U v).toSubgroup
  isOpen' := M.isOpen_productLevel (fun v ↦ (U v).isOpen) (hUM.mono fun _ h ↦ h.ge)

/-- A finite adelic point lies in the open product level exactly when its component at every finite
place `v` lies in `U_v`. -/
@[simp]
theorem mem_openProductLevel (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v)
    {x : FiniteAdelicPoints R K H} :
    x ∈ M.openProductLevel U hUM ↔ ∀ v, finiteLocalProjection R K H v x ∈ U v :=
  mem_productLevel

/-- The open product level of a family of compact open subgroups is compact, for an integral model
away from a finite set of places. -/
theorem isCompact_openProductLevel (hS : S.Finite)
    (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v)
    (hU : ∀ v, IsCompact (U v : Set (LocalPoints R K H v))) :
    IsCompact (M.openProductLevel U hUM : Set (FiniteAdelicPoints R K H)) :=
  M.isCompact_productLevel hS hU (hUM.mono fun _ h ↦ h.le)

/-- **Finite adelic points as a restricted product for a family of levels.** If the open subgroups
`U_v ≤ G(K_v)` are, at almost all places, the integral points of an integral model of `G` away from
a finite set of places, then the local components are an isomorphism of topological groups
`G(𝔸_{K,f}) ≃ₜ* Πʳ v, [G(K_v), U_v]`. -/
noncomputable def restrictedProductOfLevelsContinuousMulEquiv (hS : S.Finite)
    (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v) :
    FiniteAdelicPoints R K H ≃ₜ* Πʳ v, [LocalPoints R K H v, U v] :=
  (M.restrictedProductContinuousMulEquiv hS).trans
    (restrictedProductCongrContinuousMulEquiv M.level (fun v ↦ (U v).toSubgroup)
      (hUM.mono fun _ h ↦ h.symm))

/-- The coordinates of the isomorphism are the local components. -/
@[simp]
theorem restrictedProductOfLevelsContinuousMulEquiv_apply (hS : S.Finite)
    (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v) (x : FiniteAdelicPoints R K H)
    (v : HeightOneSpectrum R) :
    M.restrictedProductOfLevelsContinuousMulEquiv hS hUM x v = finiteLocalProjection R K H v x :=
  (restrictedProductCongrContinuousMulEquiv_apply M.level (fun v ↦ (U v).toSubgroup) _ _ v).trans
    (M.restrictedProductContinuousMulEquiv_apply hS x v)

/-- The inverse isomorphism sends a family of local points `(g_v)` to the finite adelic point with
components `g_v`. -/
@[simp]
theorem finiteLocalProjection_restrictedProductOfLevelsContinuousMulEquiv_symm (hS : S.Finite)
    (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v)
    (y : Πʳ v, [LocalPoints R K H v, U v]) (v : HeightOneSpectrum R) :
    finiteLocalProjection R K H v
      ((M.restrictedProductOfLevelsContinuousMulEquiv hS hUM).symm y) = y v := by
  rw [← M.restrictedProductOfLevelsContinuousMulEquiv_apply hS hUM,
    ContinuousMulEquiv.apply_symm_apply]

/-- The product `∏_v U_v` in the restricted product corresponds to the product level. -/
theorem restrictedProductOfLevelsContinuousMulEquiv_mem_integralOpenSubgroup_iff (hS : S.Finite)
    (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v) (x : FiniteAdelicPoints R K H) :
    M.restrictedProductOfLevelsContinuousMulEquiv hS hUM x ∈ integralOpenSubgroup U ↔
      x ∈ M.openProductLevel U hUM := by
  simp

section HeckeAlgebra

variable {A : Type*} [CommSemiring A] {hU : ∀ v, IsCompact (U v : Set (LocalPoints R K H v))}
  {ν : ∀ v, HaarMeasureWithValues A (LocalPoints R K H v)}
  {μ : HaarMeasureWithValues A (FiniteAdelicPoints R K H)} (hS : S.Finite)
  (hUM : ∀ᶠ v in cofinite, (U v).toSubgroup = M.level v)

variable (hU) in
/-- The volume of `∏_v U_v` in the restricted product is that of the product level. -/
private theorem pushforward_apply_integralOpenSubgroup :
    μ.pushforward (M.restrictedProductOfLevelsContinuousMulEquiv hS hUM)
        ((integralOpenSubgroup U).toCompactOpens (isCompact_integralOpenSubgroup hU)) =
      μ ((M.openProductLevel U hUM).toCompactOpens (M.isCompact_openProductLevel hS hUM hU)) :=
  HaarMeasureWithValues.pushforward_apply_toCompactOpens _ μ _ _
    (M.restrictedProductOfLevelsContinuousMulEquiv_mem_integralOpenSubgroup_iff hS hUM)

variable [DecidableEq (HeightOneSpectrum R)]
  (hν : ∀ v, IsUnit (ν v ((U v).toCompactOpens (hU v))))
  (hμ : IsUnit (μ ((M.openProductLevel U hUM).toCompactOpens
    (M.isCompact_openProductLevel hS hUM hU))))

variable (hU) in
include hμ in
omit [DecidableEq (HeightOneSpectrum R)] in
private theorem isUnit_pushforward_apply_integralOpenSubgroup :
    IsUnit (μ.pushforward (M.restrictedProductOfLevelsContinuousMulEquiv hS hUM)
      ((integralOpenSubgroup U).toCompactOpens (isCompact_integralOpenSubgroup hU))) := by
  rwa [M.pushforward_apply_integralOpenSubgroup hU hS hUM]

/-- **The finite adelic Hecke algebra is the restricted tensor product of the local Hecke
algebras.** Let `U_v ≤ G(K_v)` be compact open subgroups which are, at almost all places, the
integral points of an integral model of `G` away from a finite set of places. For Haar measures
`ν_v` on the `G(K_v)` and `μ` on `G(𝔸_{K,f})` giving the `U_v` and `∏_v U_v` invertible volumes, the
Hecke algebra of `G(𝔸_{K,f})` is the restricted tensor product of the Hecke algebras of the
`G(K_v)` with respect to the idempotents `e_{U_v}`. A restricted pure tensor `⨂ₜ v, f_v` corresponds
to the function `x ↦ μ(∏_v U_v)⁻¹ ∏ᶠ v, ν_v(U_v) f_v(x_v)`. -/
noncomputable def heckeAlgebraEquiv :
    RestrictedTensorAlgebra A (fun v ↦ HeckeAlgebra (ν v))
      (fun v ↦ HeckeAlgebra.normalizedIndicator (ν v) (U v) (hU v) (hν v))
      (fun v ↦ HeckeAlgebra.isIdempotentElem_normalizedIndicator (hν v)) ≃ₐ[A] HeckeAlgebra μ :=
  (HeckeAlgebra.restrictedTensorEquiv hν
    (M.isUnit_pushforward_apply_integralOpenSubgroup hU hS hUM hμ)).trans
    (HeckeAlgebra.congr (M.restrictedProductOfLevelsContinuousMulEquiv hS hUM) μ).symm

/-- The factorization of the Hecke algebra of `G(𝔸_{K,f})` is that of the Hecke algebra of the
restricted product `Πʳ v, [G(K_v), U_v]`, transported along the isomorphism between the two
groups. -/
theorem congr_heckeAlgebraEquiv
    (hμ' : IsUnit (μ.pushforward (M.restrictedProductOfLevelsContinuousMulEquiv hS hUM)
      ((integralOpenSubgroup U).toCompactOpens (isCompact_integralOpenSubgroup hU))))
    (t : RestrictedTensorAlgebra A (fun v ↦ HeckeAlgebra (ν v))
      (fun v ↦ HeckeAlgebra.normalizedIndicator (ν v) (U v) (hU v) (hν v))
      (fun v ↦ HeckeAlgebra.isIdempotentElem_normalizedIndicator (hν v))) :
    HeckeAlgebra.congr (M.restrictedProductOfLevelsContinuousMulEquiv hS hUM) μ
        (M.heckeAlgebraEquiv hS hUM hν hμ t) =
      HeckeAlgebra.restrictedTensorEquiv hν hμ' t := by
  rw [heckeAlgebraEquiv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]

private theorem heckeAlgebraEquiv_apply
    (t : RestrictedTensorAlgebra A (fun v ↦ HeckeAlgebra (ν v))
      (fun v ↦ HeckeAlgebra.normalizedIndicator (ν v) (U v) (hU v) (hν v))
      (fun v ↦ HeckeAlgebra.isIdempotentElem_normalizedIndicator (hν v)))
    (x : FiniteAdelicPoints R K H) :
    (M.heckeAlgebraEquiv hS hUM hν hμ t).toCompactlySupported.val x =
      (HeckeAlgebra.restrictedTensorEquiv hν
        (M.isUnit_pushforward_apply_integralOpenSubgroup hU hS hUM hμ)
          t).toCompactlySupported.val (M.restrictedProductOfLevelsContinuousMulEquiv hS hUM x) :=
  HeckeAlgebra.congr_symm_apply ..

/-- The function on `G(𝔸_{K,f})` of a restricted pure tensor `⨂ₜ v, f_v` is
`x ↦ μ(∏_v U_v)⁻¹ ∏ᶠ v, ν_v(U_v) f_v(x_v)`. -/
@[simp]
theorem heckeAlgebraEquiv_tprod_apply (f : ∀ v, HeckeAlgebra (ν v))
    (hf : {v | f v ≠ HeckeAlgebra.normalizedIndicator (ν v) (U v) (hU v) (hν v)}.Finite)
    (x : FiniteAdelicPoints R K H) :
    (M.heckeAlgebraEquiv hS hUM hν hμ
      (RestrictedTensorAlgebra.tprod A _ f hf)).toCompactlySupported.val x =
      ↑hμ.unit⁻¹ * ∏ᶠ v, ν v ((U v).toCompactOpens (hU v)) *
        (f v).toCompactlySupported.val (finiteLocalProjection R K H v x) := by
  have hu : (M.isUnit_pushforward_apply_integralOpenSubgroup hU hS hUM hμ).unit = hμ.unit :=
    Units.ext (M.pushforward_apply_integralOpenSubgroup hU hS hUM)
  rw [heckeAlgebraEquiv_apply, HeckeAlgebra.restrictedTensorEquiv_tprod_apply, hu]
  simp only [restrictedProductOfLevelsContinuousMulEquiv_apply]

/-- If `μ` is the product of the `ν_v`, that is, almost all `ν_v(U_v)` are `1` and
`μ(∏_v U_v) = ∏ᶠ v, ν_v(U_v)`, then the function on `G(𝔸_{K,f})` of a restricted pure tensor
`⨂ₜ v, f_v` is `x ↦ ∏ᶠ v, f_v(x_v)`. -/
theorem heckeAlgebraEquiv_tprod_apply_of_eq_finprod
    (hν1 : ∀ᶠ v in cofinite, ν v ((U v).toCompactOpens (hU v)) = 1)
    (hμν : μ ((M.openProductLevel U hUM).toCompactOpens (M.isCompact_openProductLevel hS hUM hU)) =
      ∏ᶠ v, ν v ((U v).toCompactOpens (hU v))) (f : ∀ v, HeckeAlgebra (ν v))
    (hf : {v | f v ≠ HeckeAlgebra.normalizedIndicator (ν v) (U v) (hU v) (hν v)}.Finite)
    (x : FiniteAdelicPoints R K H) :
    (M.heckeAlgebraEquiv hS hUM hν hμ
      (RestrictedTensorAlgebra.tprod A _ f hf)).toCompactlySupported.val x =
      ∏ᶠ v, (f v).toCompactlySupported.val (finiteLocalProjection R K H v x) := by
  rw [heckeAlgebraEquiv_apply, HeckeAlgebra.restrictedTensorEquiv_tprod_apply_of_eq_finprod hν _ hν1
    ((M.pushforward_apply_integralOpenSubgroup hU hS hUM).trans hμν)]
  simp only [restrictedProductOfLevelsContinuousMulEquiv_apply]

/-- The reference pure tensor `⨂ₜ v, e_{U_v}` corresponds to the idempotent of the product level
`∏_v U_v`. -/
@[simp]
theorem heckeAlgebraEquiv_tprod_normalizedIndicator :
    M.heckeAlgebraEquiv hS hUM hν hμ (RestrictedTensorAlgebra.tprod A _
      (fun v ↦ HeckeAlgebra.normalizedIndicator (ν v) (U v) (hU v) (hν v)) (by simp)) =
      HeckeAlgebra.normalizedIndicator μ (M.openProductLevel U hUM)
        (M.isCompact_openProductLevel hS hUM hU) hμ := by
  have hμ' := M.isUnit_pushforward_apply_integralOpenSubgroup hU hS hUM hμ
  apply (HeckeAlgebra.congr (M.restrictedProductOfLevelsContinuousMulEquiv hS hUM) μ).injective
  rw [M.congr_heckeAlgebraEquiv hS hUM hν hμ hμ',
    HeckeAlgebra.restrictedTensorEquiv_tprod_normalizedIndicator,
    HeckeAlgebra.congr_normalizedIndicator _ μ
      (M.restrictedProductOfLevelsContinuousMulEquiv_mem_integralOpenSubgroup_iff hS hUM)]

/-- **Independence of the integral model.** The factorization of the Hecke algebra of `G(𝔸_{K,f})`
depends on the compact open subgroups `U_v` and on the Haar measures, but not on the integral model
used to compare the `U_v` with integral points at almost all places. -/
theorem heckeAlgebraEquiv_eq {S' : Set (HeightOneSpectrum R)} (N : SIntegerModel R K H S')
    (hS' : S'.Finite) (hUN : ∀ᶠ v in cofinite, (U v).toSubgroup = N.level v) :
    M.heckeAlgebraEquiv hS hUM hν hμ = N.heckeAlgebraEquiv hS' hUN hν hμ := by
  have h : M.restrictedProductOfLevelsContinuousMulEquiv hS hUM =
      N.restrictedProductOfLevelsContinuousMulEquiv hS' hUN := by
    ext x v : 2
    simp
  have key {e e' : FiniteAdelicPoints R K H ≃ₜ* Πʳ v, [LocalPoints R K H v, U v]} (h : e = e')
      (h₁ : IsUnit (μ.pushforward e ((integralOpenSubgroup U).toCompactOpens
        (isCompact_integralOpenSubgroup hU))))
      (h₂ : IsUnit (μ.pushforward e' ((integralOpenSubgroup U).toCompactOpens
        (isCompact_integralOpenSubgroup hU)))) :
      (HeckeAlgebra.restrictedTensorEquiv hν h₁).trans (HeckeAlgebra.congr e μ).symm =
        (HeckeAlgebra.restrictedTensorEquiv hν h₂).trans (HeckeAlgebra.congr e' μ).symm := by
    subst h
    rfl
  exact key h _ _

section Representation

variable {W : HeightOneSpectrum R → Type*} [∀ v, AddCommMonoid (W v)] [∀ v, Module A (W v)]
  {ρ : ∀ v, Representation A (LocalPoints R K H v) (W v)} [∀ v, (ρ v).IsSmooth] {w : ∀ v, W v}

/-- The representation of `G(𝔸_{K,f})` on a restricted tensor product of smooth representations of
the groups `G(K_v)` is smooth. -/
instance isSmooth_restrictedTensor_comp (hw : ∀ᶠ v in cofinite, ∀ g ∈ U v, ρ v g (w v) = w v) :
    Representation.IsSmooth ((Representation.restrictedTensor ρ w hw).comp
      (M.restrictedProductOfLevelsContinuousMulEquiv hS hUM).toMulEquiv.toMonoidHom) :=
  .comp (M.restrictedProductOfLevelsContinuousMulEquiv hS hUM).continuous

/-- **Factorizable elements of the finite adelic Hecke algebra act factorwise.** Let `ρ_v` be smooth
representations of the `G(K_v)` with reference vectors `w_v`, almost all of them fixed by `U_v`. On
the restricted tensor product of the `ρ_v`, a representation of `G(𝔸_{K,f})`, the element
corresponding to `⨂ₜ v, f_v` sends `⨂ₜ v, x_v` to `⨂ₜ v, f_v · x_v`. -/
theorem integratedActionHom_heckeAlgebraEquiv_tprod
    (hw : ∀ᶠ v in cofinite, ∀ g ∈ U v, ρ v g (w v) = w v) (f : ∀ v, HeckeAlgebra (ν v))
    (hf : {v | f v ≠ HeckeAlgebra.normalizedIndicator (ν v) (U v) (hU v) (hν v)}.Finite)
    (x : ∀ v, W v) (hx : {v | x v ≠ w v}.Finite) :
    HaarMeasureWithValues.integratedActionHom μ
        ((Representation.restrictedTensor ρ w hw).comp
          (M.restrictedProductOfLevelsContinuousMulEquiv hS hUM).toMulEquiv.toMonoidHom)
        (M.heckeAlgebraEquiv hS hUM hν hμ (RestrictedTensorAlgebra.tprod A _ f hf))
        (RestrictedTensor.tprod A w x hx) =
      RestrictedTensor.tprod A w
        (fun v ↦ HaarMeasureWithValues.integratedActionHom (ν v) (ρ v) (f v) (x v))
        (HaarMeasureWithValues.finite_setOf_integratedActionHom_ne hν hw hf hx) := by
  have hμ' := M.isUnit_pushforward_apply_integralOpenSubgroup hU hS hUM hμ
  rw [← HaarMeasureWithValues.integratedActionHom_pushforward_congr,
    M.congr_heckeAlgebraEquiv hS hUM hν hμ hμ',
    HaarMeasureWithValues.integratedActionHom_restrictedTensorEquiv_tprod hν hμ' hw f hf x hx]

end Representation

end HeckeAlgebra

end TauCeti.IntegralModel.SIntegerModel
