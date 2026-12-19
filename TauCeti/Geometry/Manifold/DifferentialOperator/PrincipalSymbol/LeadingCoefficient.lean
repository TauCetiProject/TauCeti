/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Jet
public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The leading coefficient of a differential operator of order `m`

Let `V` and `W` be smooth real vector bundles over a finite-dimensional Hausdorff manifold `M`,
with `V` of finite rank, and let `P : Γ(V) → Γ(W)` be a differential operator of order at most
`m` in Grothendieck's sense (`TauCeti.differentialOperators`). Its **leading coefficient** at an
interior point `x` is the linear map

`A_x : Mult^m(T_xM, V_x) → W_x`,
`A_x(T) = (1 / m!) ∑_k [⋯[P, e^{k₁}], …, e^{kₘ}] (T(e_{k₁}, …, e_{kₘ}))`

(`TauCeti.sectionLeadingCoefficient`), contracting a continuous multilinear map
`T : T_xM × ⋯ × T_xM → V_x` with the commutator symbol of `P`
(`TauCeti.sectionCommutatorSymbol`) along a basis `(eₖ)` of `T_xM` and its dual basis `(eᵏ)`; the
sum runs over all `k : Fin m → Fin (dim M)`. It does not depend on the basis: it is the unique
linear map with

`A_x(ξ₁ ⊗ ⋯ ⊗ ξₘ ⊗ v) = (1 / m!) [⋯[P, ξ₁], …, ξₘ] v`,

where `ξ₁ ⊗ ⋯ ⊗ ξₘ ⊗ v` is the multilinear map `(u₁, …, uₘ) ↦ ξ₁(u₁) ⋯ ξₘ(uₘ) v`
(`TauCeti.eq_sectionLeadingCoefficient_iff`). It is symmetric
(`TauCeti.sectionLeadingCoefficient_domDomCongr`), and on the symmetric tensors `ξ ⊗ ⋯ ⊗ ξ ⊗ v`
it is the principal symbol, `A_x(ξ ⊗ ⋯ ⊗ ξ ⊗ v) = σ(P)(ξ) v`
(`TauCeti.sectionLeadingCoefficient_mkPiRing_compContinuousLinearMap_const`). On a boundaryless
manifold it is the restriction of the factorization of `P` through `m`-jets to the jets of top
order (`TauCeti.sectionLeadingCoefficient_eq_jetFactorOfMemDifferentialOperators_comp_ofTop`).
It vanishes when `P` has order at most `m - 1`
(`TauCeti.sectionLeadingCoefficient_eq_zero_of_mem_differentialOperators`), and near each point it
is given by iterated commutators of `P` with cut-off coordinate functions, so it sends
smooth sections of `Mult^m(TM, V)` to smooth sections of `W`
(`TauCeti.contMDiff_sectionLeadingCoefficient`).

The leading coefficient is meant as the top coefficient `A_m` of the expansion
`P σ = ∑_{j ≤ m} A_j(∇ʲσ)` of `P` through a connection on `V` and one on `TM`, in which the
iterated covariant derivative `∇ʲσ` is a section of `Mult^j(TM, V)`. It is defined from the
commutator symbol alone, without connections. For `m = 1` and `m = 2` this expansion is
`CovariantDerivative.apply_eq_sectionPrincipalCoefficient_add_zerothCoefficient` and
`CovariantDerivative.apply_eq_sectionSecondOrderCoefficient_add`, whose leading coefficients
`TauCeti.sectionPrincipalCoefficient` and `TauCeti.sectionSecondOrderCoefficient` act on
`Hom(TM, V)` and `Hom(TM, Hom(TM, V))` rather than on `Mult^m(TM, V)`.

## Implementation notes

The leading coefficient is defined by the contraction with the commutator symbol rather than as
the jet factor composed with `TauCeti.JetBundle.ofTop`. The contraction makes sense at interior
points of manifolds with boundary, and its form for an arbitrary family with
`∑ⱼ ξ(eⱼ) cⱼ = ξ` (`TauCeti.sectionLeadingCoefficient_apply_eq_sum`), applied to the
differentials of cut-off coordinate functions and a coordinate frame, is the local formula that
proves smoothness.

## Main definitions

* `TauCeti.sectionLeadingCoefficient I hx P`: the leading coefficient `A_x` of an operator of
  order at most `m` at an interior point `x`, a linear map from
  `ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ T_xM) V_x` to `W_x`.

## Main results

* `TauCeti.sectionLeadingCoefficient_mkPiRing_compContinuousLinearMap`:
  `A_x(ξ₁ ⊗ ⋯ ⊗ ξₘ ⊗ v) = (1 / m!) [⋯[P, ξ₁], …, ξₘ] v`.
* `TauCeti.eq_sectionLeadingCoefficient_iff`: uniqueness.
* `TauCeti.sectionLeadingCoefficient_add`, `TauCeti.sectionLeadingCoefficient_smul`: linearity in
  the operator.
* `TauCeti.sectionLeadingCoefficient_apply_eq_sum`: the contraction formula for any finite family
  of covectors `cⱼ` and vectors `eⱼ` with `∑ⱼ ξ(eⱼ) cⱼ = ξ`.
* `TauCeti.sectionLeadingCoefficient_domDomCongr`: symmetry.
* `TauCeti.sectionLeadingCoefficient_mkPiRing_compContinuousLinearMap_const`: the principal symbol
  on the diagonal.
* `TauCeti.sectionLeadingCoefficient_eq_zero_of_mem_differentialOperators`: vanishing for operators
  of lower order.
* `TauCeti.sectionLeadingCoefficient_eq_jetFactorOfMemDifferentialOperators_comp_ofTop`:
  comparison with the jet factor.
* `TauCeti.contMDiff_sectionLeadingCoefficient`: smoothness.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §§12, 19 (jets and linear differential operators between vector bundles).
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §2 (differential operators and their symbols).
-/

public section

noncomputable section

open Bundle Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  {x : M} {m : ℕ}

/-! ### The contraction with the commutator symbol -/

/-- The linear map `T ↦ (1 / m!) ∑ₖ [⋯[P, c_{k₁}], …, c_{kₘ}] (T(e_{k₁}, …, e_{kₘ}))` attached
to a family of covectors `cⱼ` and vectors `eⱼ`. -/
private def sectionLeadingContraction (hx : I.IsInteriorPoint x)
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    {ι : Type*} [Fintype ι] (c : ι → TangentSpace I x →L[ℝ] ℝ) (e : ι → TangentSpace I x) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x where
  toFun T := (m.factorial : ℝ)⁻¹ •
    ∑ k : Fin m → ι, sectionCommutatorSymbol I hx P (fun i ↦ c (k i)) (T fun i ↦ e (k i))
  map_add' T T' := by simp [Finset.sum_add_distrib, smul_add]
  map_smul' a T := by simp [Finset.smul_sum, smul_comm _ a]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- For a family of covectors `cⱼ` and vectors `eⱼ` with `∑ⱼ ξ(eⱼ) cⱼ = ξ` for every covector `ξ`,
the contraction `∑ₖ [⋯[P, c_{k₁}], …, c_{kₘ}] (ξ₁(e_{k₁}) ⋯ ξₘ(e_{kₘ}) v)` is
`[⋯[P, ξ₁], …, ξₘ] v`. -/
private theorem sum_sectionCommutatorSymbol_prod_smul (hx : I.IsInteriorPoint x)
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    {ι : Type*} [Fintype ι] (c : ι → TangentSpace I x →L[ℝ] ℝ) (e : ι → TangentSpace I x)
    (hce : ∀ ξ : TangentSpace I x →L[ℝ] ℝ, ∑ j, ξ (e j) • c j = ξ)
    (ξ : Fin m → TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    ∑ k : Fin m → ι, sectionCommutatorSymbol I hx P (fun i ↦ c (k i))
        ((∏ i, ξ i (e (k i))) • v) =
      sectionCommutatorSymbol I hx P ξ v := by
  conv_rhs => rw [← funext fun i ↦ hce (ξ i), MultilinearMap.map_sum]
  simp only [MultilinearMap.map_smul_univ, LinearMap.sum_apply, LinearMap.smul_apply, map_smul,
    RingHom.id_apply]

/-- The contraction along a family with `∑ⱼ ξ(eⱼ) cⱼ = ξ` sends `ξ₁ ⊗ ⋯ ⊗ ξₘ ⊗ v` to
`(1 / m!) [⋯[P, ξ₁], …, ξₘ] v`. -/
private theorem sectionLeadingContraction_mkPiRing_compContinuousLinearMap
    (hx : I.IsInteriorPoint x)
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    {ι : Type*} [Fintype ι] (c : ι → TangentSpace I x →L[ℝ] ℝ) (e : ι → TangentSpace I x)
    (hce : ∀ ξ : TangentSpace I x →L[ℝ] ℝ, ∑ j, ξ (e j) • c j = ξ)
    (ξ : Fin m → TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    sectionLeadingContraction hx P c e
        ((ContinuousMultilinearMap.mkPiRing ℝ (Fin m) v).compContinuousLinearMap ξ) =
      (m.factorial : ℝ)⁻¹ • sectionCommutatorSymbol I hx P ξ v := by
  rw [← sum_sectionCommutatorSymbol_prod_smul hx P c e hce ξ v]
  simp [sectionLeadingContraction]

/-! ### The leading coefficient at a point -/

variable (I) in
/-- **The leading coefficient of an operator of order `m`** at an interior point `x`: the linear
map `A_x : Mult^m(T_xM, V_x) → W_x`,
`A_x(T) = (1 / m!) ∑ₖ [⋯[P, e^{k₁}], …, e^{kₘ}] (T(e_{k₁}, …, e_{kₘ}))`, contracting a
`V_x`-valued continuous multilinear map `T` on `T_xM` with the commutator symbol of an operator
`P : Γ(V) → Γ(W)` of order at most `m`, for a basis `(eₖ)` of `T_xM` with dual basis `(eᵏ)`. It
does not depend on the basis: it is the unique linear map with
`A_x(ξ₁ ⊗ ⋯ ⊗ ξₘ ⊗ v) = (1 / m!) [⋯[P, ξ₁], …, ξₘ] v`
(`TauCeti.eq_sectionLeadingCoefficient_iff`), and on `ξ ⊗ ⋯ ⊗ ξ ⊗ v` it is the principal symbol
(`TauCeti.sectionLeadingCoefficient_mkPiRing_compContinuousLinearMap_const`). -/
def sectionLeadingCoefficient (hx : I.IsInteriorPoint x)
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  sectionLeadingContraction hx P (fun k ↦ LinearMap.toContinuousLinearMap (b.coord k)) b

/-- **The leading coefficient on rank-one maps** is `1 / m!` times the commutator symbol:
`A_x(ξ₁ ⊗ ⋯ ⊗ ξₘ ⊗ v) = (1 / m!) [⋯[P, ξ₁], …, ξₘ] v`, where `ξ₁ ⊗ ⋯ ⊗ ξₘ ⊗ v` is the
multilinear map `(u₁, …, uₘ) ↦ ξ₁(u₁) ⋯ ξₘ(uₘ) v`. -/
@[simp]
theorem sectionLeadingCoefficient_mkPiRing_compContinuousLinearMap (hx : I.IsInteriorPoint x)
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (ξ : Fin m → TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    sectionLeadingCoefficient I hx P
        ((ContinuousMultilinearMap.mkPiRing ℝ (Fin m) v).compContinuousLinearMap ξ) =
      (m.factorial : ℝ)⁻¹ • sectionCommutatorSymbol I hx P ξ v :=
  sectionLeadingContraction_mkPiRing_compContinuousLinearMap hx P _ _
    (Module.finBasis ℝ _).sum_apply_smul_coord_toContinuousLinearMap ξ v

/-- **Characterization of the leading coefficient.** It is the unique linear map on
`Mult^m(T_xM, V_x)` sending each rank-one map `ξ₁ ⊗ ⋯ ⊗ ξₘ ⊗ v` to
`(1 / m!) [⋯[P, ξ₁], …, ξₘ] v`. -/
theorem eq_sectionLeadingCoefficient_iff (hx : I.IsInteriorPoint x)
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) (V x) →ₗ[ℝ] W x) :
    T = sectionLeadingCoefficient I hx P ↔
      ∀ (ξ : Fin m → TangentSpace I x →L[ℝ] ℝ) (v : V x),
        T ((ContinuousMultilinearMap.mkPiRing ℝ (Fin m) v).compContinuousLinearMap ξ) =
          (m.factorial : ℝ)⁻¹ • sectionCommutatorSymbol I hx P ξ v :=
  ⟨fun h ξ v ↦ h ▸ sectionLeadingCoefficient_mkPiRing_compContinuousLinearMap hx P ξ v,
    fun h ↦ LinearMap.ext_mkPiRing_compContinuousLinearMap fun ξ v ↦ by
      rw [h, sectionLeadingCoefficient_mkPiRing_compContinuousLinearMap]⟩

/-- For finitely many covectors `cⱼ` and vectors `eⱼ` at `x` with `∑ⱼ ξ(eⱼ) cⱼ = ξ` for every
covector `ξ`, for instance dual bases, the leading coefficient is
`A_x(T) = (1 / m!) ∑ₖ [⋯[P, c_{k₁}], …, c_{kₘ}] (T(e_{k₁}, …, e_{kₘ}))`. -/
theorem sectionLeadingCoefficient_apply_eq_sum (hx : I.IsInteriorPoint x)
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    {ι : Type*} [Fintype ι] (c : ι → TangentSpace I x →L[ℝ] ℝ) (e : ι → TangentSpace I x)
    (hce : ∀ ξ : TangentSpace I x →L[ℝ] ℝ, ∑ j, ξ (e j) • c j = ξ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) (V x)) :
    sectionLeadingCoefficient I hx P T = (m.factorial : ℝ)⁻¹ •
      ∑ k : Fin m → ι, sectionCommutatorSymbol I hx P (fun i ↦ c (k i)) (T fun i ↦ e (k i)) := by
  have h : sectionLeadingContraction hx P c e = sectionLeadingCoefficient I hx P :=
    (eq_sectionLeadingCoefficient_iff hx P _).2
      (sectionLeadingContraction_mkPiRing_compContinuousLinearMap hx P c e hce)
  simp only [← h, sectionLeadingContraction, LinearMap.coe_mk, AddHom.coe_mk]

/-- **The leading coefficient is symmetric**: permuting the arguments of a multilinear map `T`
does not change its value. So it only depends on the symmetrization of `T`. -/
theorem sectionLeadingCoefficient_domDomCongr (hx : I.IsInteriorPoint x)
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (σ : Equiv.Perm (Fin m))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) (V x)) :
    sectionLeadingCoefficient I hx P (T.domDomCongr σ) = sectionLeadingCoefficient I hx P T := by
  set b := Module.finBasis ℝ (TangentSpace I x)
  set c := fun k ↦ LinearMap.toContinuousLinearMap (b.coord k)
  have hc := b.sum_apply_smul_coord_toContinuousLinearMap
  rw [sectionLeadingCoefficient_apply_eq_sum hx P c b hc,
    sectionLeadingCoefficient_apply_eq_sum hx P c b hc]
  congr 1
  -- Reindex the sum by `k ↦ k ∘ σ` and use the symmetry of the commutator symbol.
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun k ↦ ?_
  simp only [ContinuousMultilinearMap.domDomCongr_apply, Equiv.arrowCongr_apply,
    Equiv.symm_symm, Equiv.coe_refl]
  rw [← sectionCommutatorSymbol_comp_perm hx P (fun i ↦ c (k i)) σ]
  rfl

/-- **On symmetric rank-one maps the leading coefficient is the principal symbol**:
`A_x(ξ ⊗ ⋯ ⊗ ξ ⊗ v) = σ(P)(ξ) v`. -/
theorem sectionLeadingCoefficient_mkPiRing_compContinuousLinearMap_const
    (hx : I.IsInteriorPoint x)
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    sectionLeadingCoefficient I hx P
        ((ContinuousMultilinearMap.mkPiRing ℝ (Fin m) v).compContinuousLinearMap fun _ ↦ ξ) =
      sectionPrincipalSymbol I hx P ξ v := by
  rw [sectionLeadingCoefficient_mkPiRing_compContinuousLinearMap, sectionPrincipalSymbol_def,
    LinearMap.smul_apply]

/-- **The leading coefficient vanishes in lower order**: for an operator of order at most `m`,
viewed as one of order at most `m + 1`, the leading coefficient of order `m + 1` is zero. -/
theorem sectionLeadingCoefficient_eq_zero_of_mem_differentialOperators (hx : I.IsInteriorPoint x)
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ (m + 1))
    (hP : (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    sectionLeadingCoefficient I hx P = 0 :=
  ((eq_sectionLeadingCoefficient_iff hx P 0).2 fun ξ v ↦ by
    simp [sectionCommutatorSymbol_eq_zero_of_mem_differentialOperators hx P hP]).symm

/-! ### Linearity in the operator -/

/-- The leading coefficient of the zero operator is zero. -/
@[simp]
theorem sectionLeadingCoefficient_zero (hx : I.IsInteriorPoint x) :
    sectionLeadingCoefficient I hx
      (0 : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) = 0 :=
  ((eq_sectionLeadingCoefficient_iff hx _ 0).2 fun ξ v ↦ by simp).symm

/-- The leading coefficient is additive in the operator. -/
@[simp]
theorem sectionLeadingCoefficient_add (hx : I.IsInteriorPoint x)
    (P₁ P₂ : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    sectionLeadingCoefficient I hx (P₁ + P₂) =
      sectionLeadingCoefficient I hx P₁ + sectionLeadingCoefficient I hx P₂ :=
  ((eq_sectionLeadingCoefficient_iff hx _ _).2 fun ξ v ↦ by simp [smul_add]).symm

/-- The leading coefficient commutes with scalar multiplication of the operator. -/
@[simp]
theorem sectionLeadingCoefficient_smul (hx : I.IsInteriorPoint x) (c : ℝ)
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    sectionLeadingCoefficient I hx (c • P) = c • sectionLeadingCoefficient I hx P :=
  ((eq_sectionLeadingCoefficient_iff hx _ _).2 fun ξ v ↦ by simp [smul_comm c]).symm

/-- The leading coefficient of `-P` is minus that of `P`. -/
@[simp]
theorem sectionLeadingCoefficient_neg (hx : I.IsInteriorPoint x)
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    sectionLeadingCoefficient I hx (-P) = -sectionLeadingCoefficient I hx P :=
  ((eq_sectionLeadingCoefficient_iff hx _ _).2 fun ξ v ↦ by simp).symm

/-- The leading coefficient of `P₁ - P₂` is the difference of the leading coefficients. -/
@[simp]
theorem sectionLeadingCoefficient_sub (hx : I.IsInteriorPoint x)
    (P₁ P₂ : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    sectionLeadingCoefficient I hx (P₁ - P₂) =
      sectionLeadingCoefficient I hx P₁ - sectionLeadingCoefficient I hx P₂ :=
  ((eq_sectionLeadingCoefficient_iff hx _ _).2 fun ξ v ↦ by simp [smul_sub]).symm

/-! ### Comparison with the jet factor -/

/-- **The leading coefficient through jets.** On a boundaryless manifold, the leading coefficient
of an operator `P` of order at most `m` at `x` is its jet factor at `x`
(`LinearMap.jetFactorOfMemDifferentialOperators`) restricted to the jets of top order, the image of
the inclusion `TauCeti.JetBundle.ofTop` of `Mult^m(T_xM, V_x)`. -/
theorem sectionLeadingCoefficient_eq_jetFactorOfMemDifferentialOperators_comp_ofTop
    [I.Boundaryless] (hx : I.IsInteriorPoint x)
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    sectionLeadingCoefficient I hx P =
      (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯).jetFactorOfMemDifferentialOperators P.property x
        ∘ₗ JetBundle.ofTop I F V m x := by
  refine LinearMap.ext_mkPiRing_compContinuousLinearMap fun ξ v ↦ ?_
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  rw [sectionLeadingCoefficient_mkPiRing_compContinuousLinearMap,
    sectionCommutatorSymbol_apply_eq_jetFactorOfMemDifferentialOperators]
  simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hm]

/-! ### Smoothness of the leading coefficient -/

/-- **The leading coefficient sends smooth sections to smooth sections.** On a boundaryless
manifold, the leading coefficient of an operator of order at most `m` sends a smooth section `θ`
of the bundle `Mult^m(TM, V)` of continuous multilinear maps `T_xM × ⋯ × T_xM → V_x` to the smooth
section `x ↦ A_x(θ x)` of `W`. -/
theorem contMDiff_sectionLeadingCoefficient [BoundarylessManifold I M]
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    {θ : Π x : M, ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I x) (V x)}
    (hθ : ContMDiff I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F)) ∞
      (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F)
        (E := fun y ↦ ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ TangentSpace I y) (V y)) x
        (θ x))) :
    ContMDiff I (I.prod 𝓘(ℝ, F')) ∞
      (fun x ↦ TotalSpace.mk' F' x
        (sectionLeadingCoefficient I BoundarylessManifold.isInteriorPoint P (θ x))) := by
  -- Near each point, `A(θ)` is `1 / m!` times the sum of the iterated commutators
  -- `[⋯[P, u_{k₁}], …, u_{kₘ}] (θ(X_{k₁}, …, X_{kₘ}))`, for cut-off coordinate functions `u_j`
  -- and the coordinate frame `X_j` of a chart.
  intro x₀
  obtain ⟨u, X, hu⟩ := Manifold.exists_eventually_sum_smul_mvfderiv_eq (I := I) x₀
  let τ (k : Fin m → Fin (Module.finrank ℝ E)) : Cₛ^∞⟮I; F, V⟯ :=
    ⟨fun y ↦ θ y fun i ↦ X (k i) y,
      hθ.continuousMultilinearMap_bundle_apply fun i ↦ (X (k i)).contMDiff⟩
  let S : Cₛ^∞⟮I; F', W⟯ := (m.factorial : ℝ)⁻¹ • ∑ k : Fin m → Fin (Module.finrank ℝ E),
    commutatorSymbol ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m P (fun i ↦ u (k i)) (τ k)
  refine (S.contMDiff x₀).congr_of_eventuallyEq ?_
  filter_upwards [hu] with y hy
  refine congrArg (TotalSpace.mk' F' y) ?_
  rw [sectionLeadingCoefficient_apply_eq_sum _ P (fun j ↦ mvfderiv I (u j) y)
    (fun j ↦ X j y) hy]
  simp only [S, ContMDiffSection.coe_smul, ContMDiffSection.coe_sum, Pi.smul_apply,
    Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  -- The section `τ k` is built from the values `θ y (X_{k₁} y, …, X_{kₘ} y)`.
  have hτ : τ k y = θ y fun i ↦ X (k i) y := rfl
  rw [← hτ, sectionCommutatorSymbol_mvfderiv]

end TauCeti
