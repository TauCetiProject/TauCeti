/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.ConstantLoop
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Subfunctor.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Weight
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Values
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Submodule.ISupMap

/-!
# Weights of the tangent space and the curve span of a subfunctor of the loop Grassmannian

Let `D(M) → G` be a homomorphism from a diagonalizable group, presented by
`π : H →ₐc[k] MonoidAlgebra k M`, for instance the inclusion of a split maximal torus. Assume that
the cotangent space of `H` at the counit is finite projective, so that the Lie algebra `𝔤` of `G` is
the direct sum of the weight spaces `𝔤_α` of `D(M)`. Then `Lie(G)(k⸨t⸩)` is the direct sum of the
submodules `k⸨t⸩ ⊗ 𝔤_α`. Let `Z` be a subfunctor of the loop Grassmannian `Gr_G` which is stable
under `D(M)`, regarded as a group of constant loops
(`TauCeti.HopfAlgebra.IsConstantLoopStable`), and let `z` be a point of `Z` over `k` which `D(M)`
fixes. This file shows that the submodule of the vectors tangent to `Z` at `z` and the span of the
derivatives of formal curves in `Z` through `z` are compatible with this decomposition.

The main case is the class `z` of the loop `t^λ`, for a cocharacter `λ` of `D(M)`. Every subfunctor
stable under the positive loop group is stable under `D(M)`
(`TauCeti.HopfAlgebra.isConstantLoopStable_of_forall_positiveLoopPerm_mem`). The tangent space of
`Gr_G` at `z` is the sum of the submodules `t^(⟨α, λ⟩ - 1) k[t⁻¹] ⊗ 𝔤_α`
(`TauCeti.Bialgebra.adTangentValuedIn_loopPoint_principalPartSubmodule_eq_iSup`). The tangent space
of `Z` at `z` consists of the vectors tangent to `Z` that lie in the tangent space of `Gr_G`, and it
is the sum of its intersections with these submodules. The same holds for the curve span of `Z` at
`z`, the part of the span of the derivatives of formal curves in the tangent space of `Gr_G`.

## The proofs

For tangent vectors, `Z` is closed and `k` is any commutative ring. Let `x = ∑ x_α` be tangent to
`Z`, with `x_α` of weight `α`. The universal point of `D(M)`, with values in the group algebra
`k[M]`, translates `(1 + ε x) z` to `(1 + ε ∑ [α] x_α) z`. This is a point of `Z` over `k[M][ε]`.
Since `Z` is closed, and the elements `[α]` are a basis of `k[M]`, a linear form on `k[M]` may be
applied to them (`TauCeti.HopfAlgebra.loopGrassmannianDeformation_sum_smul_mem`), and the
coefficient of `[α]` gives that `x_α` is tangent to `Z`.

The span of the derivatives of curves is not defined by a closed condition. It is stable under the
group `D(M)(k)`, and an invariant subspace contains the components of its elements for distinct
characters of this group. So here `k` is a field and the characters in `M` are assumed to be
distinct on `D(M)(k)`. This holds if `k` is infinite and `M` is free
(`TauCeti.DiagonalizableGroup.eq_one_of_forall_monoidHom_units_apply_eq_one`), and it fails for a
split torus over a finite field. The components of the derivative of a curve lie in the span, but
are not claimed to be derivatives of curves.

## Main results

* `TauCeti.HopfAlgebra.mem_loopGrassmannianTangentVectors_of_sum_mem`,
  `TauCeti.HopfAlgebra.mem_loopGrassmannianCurveTangentSpan_of_sum_mem`: the submodule of tangent
  vectors and the span of the derivatives of curves contain the weight components of their elements.
* `TauCeti.HopfAlgebra.iSup_loopGrassmannianTangentVectors_inf_tangentTensor`,
  `TauCeti.HopfAlgebra.iSup_loopGrassmannianCurveTangentSpan_inf_tangentTensor`: the weight
  decompositions of these two submodules.
* `TauCeti.HopfAlgebra.loopGrassmannianTangentVectors_loopPoint_inf_eq_iSup`,
  `TauCeti.HopfAlgebra.loopGrassmannianCurveTangentSpan_loopPoint_inf_eq_iSup`: the weight
  decompositions of the tangent space and the curve span of `Z` at `t^λ`.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, §4.1.4 for the curve span and §4.1.7 for the
  weights of the tangent space at `t^λ`, for `G` split over an algebraically closed field.
-/

public section

open CategoryTheory Opposite WithConv TrivSqZeroExt TauCeti.FunctorOfPoints
open scoped LaurentSeries DualNumber PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

open Derivation _root_.TauCeti.Bialgebra

universe u v

/-! ### Stability under the adjoint action of constant loops -/

section Stable

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  {K : Type*} [Semiring K] [_root_.Bialgebra k K] {π : H →ₐc[k] K}
  {Z : Subfunctor (loopGrassmannian k H).obj} {z : LoopGrassmannianPoints k H k}
  {p : WithConv (K →ₐ[k] k)} {x : Derivation k H (CounitAlgebra k H k⸨X⸩)}

/-- **The tangent vectors at a fixed point are stable under the adjoint action.** Let `Z` be stable
under constant loops with values in `T`, and let `p ∈ T(k)` fix `z`. Then `Ad(p)` preserves the
submodule of the vectors tangent to `Z` at `z`. -/
theorem IsConstantLoopStable.adDerivation_mem_loopGrassmannianTangentVectors
    (hT : IsConstantLoopStable π Z) {hZ : IsClosedSubfunctor Z}
    {hz : z ∈ Z.obj (op (op (.of k k)))}
    (hp : AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩) (BialgHom.mapDomain π p) • z = z)
    (hx : x ∈ loopGrassmannianTangentVectors hZ hz) :
    adDerivation k⸨X⸩ ((CounitAlgebra.pointsMulEquiv k H k⸨X⸩).symm
      (AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩) (BialgHom.mapDomain π p))) x ∈
        loopGrassmannianTangentVectors hZ hz := by
  have h := HopfAlgebra.adDerivation_mem_loopGrassmannianTangentVectors (fun y hy ↦ by
    rw [extendLoop_apply, mapValue_mapAlgHom_mapValue_toAlgHom,
      ← BialgHom.mapDomain_mapValue_apply]
    exact isConstantLoopStable_iff.1 hT _ y hy) (hp.symm ▸ hz) hx
  rw [mem_loopGrassmannianTangentVectors_iff] at h ⊢
  rwa [hp] at h

/-- **The derivatives of curves at a fixed point span a submodule stable under the adjoint action.**
Let `Z` be stable under constant loops with values in `T`, and let `p ∈ T(k)` fix `z`. Then `Ad(p)`
preserves the span of the derivatives of formal curves in `Z` through `z`. -/
theorem IsConstantLoopStable.adDerivation_mem_loopGrassmannianCurveTangentSpan
    (hT : IsConstantLoopStable π Z)
    (hp : AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩) (BialgHom.mapDomain π p) • z = z)
    (hx : x ∈ loopGrassmannianCurveTangentSpan Z z) :
    adDerivation k⸨X⸩ ((CounitAlgebra.pointsMulEquiv k H k⸨X⸩).symm
      (AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩) (BialgHom.mapDomain π p))) x ∈
        loopGrassmannianCurveTangentSpan Z z := by
  have h := HopfAlgebra.adDerivation_mem_loopGrassmannianCurveTangentSpan (g := AlgHom.mapValue
    (IsScalarTower.toAlgHom k k k⸨X⸩) (BialgHom.mapDomain π p)) (fun y hy ↦ by
    rw [extendLoop_apply, mapValue_mapAlgHom_mapValue_toAlgHom,
      ← BialgHom.mapDomain_mapValue_apply]
    exact isConstantLoopStable_iff.1 hT (AlgHom.mapValue (Algebra.ofId k k⟦X⟧) p) y hy) hx
  rwa [hp] at h

end Stable

/-! ### Weights of the tangent vectors -/

section Tangent

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  [Module.Finite k (CotangentSpace k H)] [Module.Projective k (CotangentSpace k H)]
  {M : Type u} [CommGroup M] {π : H →ₐc[k] MonoidAlgebra k M}
  {Z : Subfunctor (loopGrassmannian k H).obj} {z : LoopGrassmannianPoints k H k}

/-- **The weight components of tangent vectors are tangent vectors.** Let `Z` be a closed
subfunctor of `Gr_G` stable under `D(M)`, and let `z` be a point of `Z` over `k` which `D(M)` fixes.
If a finite sum of tangent vectors `x α` of weight `α`, for distinct `α`, is tangent to `Z` at `z`,
then every `x α` is tangent to `Z` at `z`. -/
theorem mem_loopGrassmannianTangentVectors_of_sum_mem (hZ : IsClosedSubfunctor Z)
    (hz : z ∈ Z.obj (op (op (.of k k)))) (hT : IsConstantLoopStable π Z)
    (hzT : ∀ {R : Type u} [CommRing R] [Algebra k R] (p : WithConv (MonoidAlgebra k M →ₐ[k] R)),
      AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) (BialgHom.mapDomain π p) •
        loopGrassmannianMapValue (Algebra.ofId k R) z =
          loopGrassmannianMapValue (Algebra.ofId k R) z)
    {s : Finset M} {x : M → Derivation k H (CounitAlgebra k H k⸨X⸩)}
    (hx : ∀ α ∈ s, x α ∈ tangentTensor ⊤ (adjointWeightSpace π α))
    (hs : ∑ α ∈ s, x α ∈ loopGrassmannianTangentVectors hZ hz) {α : M} (hα : α ∈ s) :
    x α ∈ loopGrassmannianTangentVectors hZ hz := by
  classical
  let f (β : M) : MonoidAlgebra k M := MonoidAlgebra.single β 1
  let φ : TrivSqZeroExt k (MonoidAlgebra k M) →ₐ[k] (MonoidAlgebra k M)[ε] :=
    TrivSqZeroExt.liftEquivOfComm
      ⟨(inrHom _ _).restrictScalars k, fun _ _ ↦ inr_mul_inr _ _ _⟩
  have hφ (a : MonoidAlgebra k M) : φ (inr a) = inr a := by
    simp [φ, TrivSqZeroExt.liftEquivOfComm_apply]
  -- It is enough that the deformation by `∑ [β] x_β` over `k[M][ε]` lies in `Z`.
  have h := loopGrassmannianDeformation_sum_smul_mem hZ hz s f x (κ := Unit)
    (R := fun _ ↦ MonoidAlgebra k M) (fun _ ↦ φ)
    (fun m hm ↦ inr_injective ((hφ m).symm.trans ((hm ()).trans (inr_zero _).symm)))
    (r := fun _ ↦ f) (fun _ β _ ↦ hφ (f β)) (fun _ ↦ ?_) (Comodule.monoidCoeff k M α)
  · simpa [f, MonoidAlgebra.coeff_single, Finsupp.single_apply, hα] using h
  -- It is the translate by the universal point `p` of `D(M)` of the deformation by `∑ x_β`.
  let p : WithConv (MonoidAlgebra k M →ₐ[k] MonoidAlgebra k M) := toConv (AlgHom.id k _)
  have h := isConstantLoopStable_iff.1 hT (AlgHom.mapValue (inlAlgHom k _ _) p) _
    (loopGrassmannianMapValue_mem (Algebra.ofId k (MonoidAlgebra k M)).dualNumberMap
      (mem_loopGrassmannianTangentVectors_iff.1 hs))
  rw [loopGrassmannianMapValue_dualNumberMap_loopGrassmannianDeformation,
    BialgHom.mapDomain_mapValue_apply, ← mapValue_mapAlgHom_mapValue_toAlgHom,
    smul_loopGrassmannianDeformation, hzT, map_sum, ← adRepresentation_apply, map_sum] at h
  -- Here `p` acts on the summand of weight `β` as multiplication by `[β]`.
  rw [Finset.sum_congr rfl fun β hβ ↦ (adRepresentation_apply _ _).trans <|
    adDerivation_mapValue_mapDomain_eq_smul_of_mem_tangentTensor (V := ⊤) π _ p <| by
      rw [← Derivation.mapValueLinear_toLinearMap]
      exact mapValueLinear_mem_tangentTensor (by simp) (hx β hβ)] at h
  simpa [p, f, HahnSeries.algebraMap_apply] using h

/-- **Tangent vectors are compatible with sums of submodules of distinct weights.** For submodules
`W α` of `k⸨t⸩ ⊗ 𝔤_α`, the vectors tangent to `Z` at `z` in the sum of the `W α` form the sum of the
submodules of those in the `W α`. -/
theorem loopGrassmannianTangentVectors_inf_iSup_eq (hZ : IsClosedSubfunctor Z)
    (hz : z ∈ Z.obj (op (op (.of k k)))) (hT : IsConstantLoopStable π Z)
    (hzT : ∀ {R : Type u} [CommRing R] [Algebra k R] (p : WithConv (MonoidAlgebra k M →ₐ[k] R)),
      AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) (BialgHom.mapDomain π p) •
        loopGrassmannianMapValue (Algebra.ofId k R) z =
          loopGrassmannianMapValue (Algebra.ofId k R) z)
    {W : M → Submodule k (Derivation k H (CounitAlgebra k H k⸨X⸩))}
    (hW : ∀ α, W α ≤ tangentTensor ⊤ (adjointWeightSpace π α)) :
    loopGrassmannianTangentVectors hZ hz ⊓ ⨆ α, W α =
      ⨆ α, loopGrassmannianTangentVectors hZ hz ⊓ W α :=
  Submodule.inf_iSup_eq_iSup_inf_of_forall_sum_mem fun _ _ hx hs _ hα ↦
    mem_loopGrassmannianTangentVectors_of_sum_mem hZ hz hT hzT (fun β hβ ↦ hW β (hx β hβ)) hs hα

/-- **Weight decomposition of the tangent vectors.** Let `Z` be a closed subfunctor of `Gr_G` stable
under `D(M)`, and let `z` be a point of `Z` over `k` which `D(M)` fixes. The submodule of the
vectors tangent to `Z` at `z` is the sum of its intersections with the submodules `k⸨t⸩ ⊗ 𝔤_α`. The
sum is direct by `TauCeti.Bialgebra.iSupIndep_tangentTensor`. -/
theorem iSup_loopGrassmannianTangentVectors_inf_tangentTensor (hZ : IsClosedSubfunctor Z)
    (hz : z ∈ Z.obj (op (op (.of k k)))) (hT : IsConstantLoopStable π Z)
    (hzT : ∀ {R : Type u} [CommRing R] [Algebra k R] (p : WithConv (MonoidAlgebra k M →ₐ[k] R)),
      AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) (BialgHom.mapDomain π p) •
        loopGrassmannianMapValue (Algebra.ofId k R) z =
          loopGrassmannianMapValue (Algebra.ofId k R) z) :
    ⨆ α, loopGrassmannianTangentVectors hZ hz ⊓ tangentTensor ⊤ (adjointWeightSpace π α) =
      loopGrassmannianTangentVectors hZ hz := by
  rw [← loopGrassmannianTangentVectors_inf_iSup_eq hZ hz hT hzT fun _ ↦ le_rfl,
    iSup_tangentTensor_adjointWeightSpace, tangentValuedIn_top, inf_top_eq]

end Tangent

/-! ### Weights of the derivatives of formal curves -/

section Curve

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  [Module.Finite k (CotangentSpace k H)]
  {M : Type*} [CommGroup M] {π : H →ₐc[k] MonoidAlgebra k M}
  {Z : Subfunctor (loopGrassmannian k H).obj} {z : LoopGrassmannianPoints k H k}

/-- **The span of the derivatives of curves contains the weight components of its elements.** Let
`k` be a field such that the characters in `M` are distinct on `D(M)(k) = Hom(M, kˣ)`. Let `Z` be a
subfunctor of `Gr_G` stable under `D(M)`, and let `z` be a point of `Gr_G(k)` which `D(M)(k)` fixes.
If a finite sum of tangent vectors `x α` of weight `α`, for distinct `α`, lies in the span of the
derivatives of formal curves in `Z` through `z`, then so does every `x α`. -/
theorem mem_loopGrassmannianCurveTangentSpan_of_sum_mem
    (hM : ∀ α : M, (∀ χ : M →* kˣ, χ α = 1) → α = 1) (hT : IsConstantLoopStable π Z)
    (hzT : ∀ p : WithConv (MonoidAlgebra k M →ₐ[k] k),
      AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩) (BialgHom.mapDomain π p) • z = z)
    {s : Finset M} {x : M → Derivation k H (CounitAlgebra k H k⸨X⸩)}
    (hx : ∀ α ∈ s, x α ∈ tangentTensor ⊤ (adjointWeightSpace π α))
    (hs : ∑ α ∈ s, x α ∈ loopGrassmannianCurveTangentSpan Z z) {α : M} (hα : α ∈ s) :
    x α ∈ loopGrassmannianCurveTangentSpan Z z := by
  let p (χ : M →* kˣ) : WithConv (MonoidAlgebra k M →ₐ[k] k) :=
    toConv (DiagonalizableGroup.point χ)
  -- The `x β` are joint eigenvectors of the operators `Ad(p χ)`, with eigenvalues `χ β`.
  refine (loopGrassmannianCurveTangentSpan Z z).mem_of_sum_mem_iInf_eigenspace
    (f := fun χ ↦ (adRepresentation k⸨X⸩ ((CounitAlgebra.pointsMulEquiv k H k⸨X⸩).symm
      (AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩)
        (BialgHom.mapDomain π (p χ))))).restrictScalars k)
    (g := fun β χ ↦ (χ β : k)) (fun χ d hd ↦ ?_) (fun β _ γ _ h ↦ ?_) (fun β hβ ↦ ?_) hs hα
  · rw [LinearMap.restrictScalars_apply, adRepresentation_apply]
    exact hT.adDerivation_mem_loopGrassmannianCurveTangentSpan (hzT (p χ)) hd
  · refine div_eq_one.1 (hM _ fun χ ↦ ?_)
    rw [map_div, Units.ext (congrFun h χ), div_self']
  · refine (Submodule.mem_iInf _).2 fun χ ↦ Module.End.mem_eigenspace_iff.2 ?_
    rw [LinearMap.restrictScalars_apply, adRepresentation_apply,
      adDerivation_mapValue_mapDomain_eq_smul_of_mem_tangentTensor π _ _ (hx β hβ),
      IsScalarTower.toAlgHom_apply, algebraMap_smul, ofConv_toConv,
      DiagonalizableGroup.point_single_one]

/-- **The span of the derivatives of curves is compatible with sums of submodules of distinct
weights.** For submodules `W α` of `k⸨t⸩ ⊗ 𝔤_α`, the part of the span in the sum of the `W α` is the
sum of its parts in the `W α`. -/
theorem loopGrassmannianCurveTangentSpan_inf_iSup_eq
    (hM : ∀ α : M, (∀ χ : M →* kˣ, χ α = 1) → α = 1) (hT : IsConstantLoopStable π Z)
    (hzT : ∀ p : WithConv (MonoidAlgebra k M →ₐ[k] k),
      AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩) (BialgHom.mapDomain π p) • z = z)
    {W : M → Submodule k (Derivation k H (CounitAlgebra k H k⸨X⸩))}
    (hW : ∀ α, W α ≤ tangentTensor ⊤ (adjointWeightSpace π α)) :
    loopGrassmannianCurveTangentSpan Z z ⊓ ⨆ α, W α =
      ⨆ α, loopGrassmannianCurveTangentSpan Z z ⊓ W α :=
  Submodule.inf_iSup_eq_iSup_inf_of_forall_sum_mem fun _ _ hx hs _ hα ↦
    mem_loopGrassmannianCurveTangentSpan_of_sum_mem hM hT hzT (fun β hβ ↦ hW β (hx β hβ)) hs hα

/-- **Weight decomposition of the derivatives of curves.** Let `k` be a field such that the
characters in `M` are distinct on `D(M)(k)`. Let `Z` be a subfunctor of `Gr_G` stable under `D(M)`,
and let `z` be a point of `Gr_G(k)` which `D(M)(k)` fixes. The span of the derivatives of formal
curves in `Z` through `z` is the sum of its intersections with the submodules `k⸨t⸩ ⊗ 𝔤_α`. The sum
is direct by `TauCeti.Bialgebra.iSupIndep_tangentTensor`. -/
theorem iSup_loopGrassmannianCurveTangentSpan_inf_tangentTensor
    (hM : ∀ α : M, (∀ χ : M →* kˣ, χ α = 1) → α = 1) (hT : IsConstantLoopStable π Z)
    (hzT : ∀ p : WithConv (MonoidAlgebra k M →ₐ[k] k),
      AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩) (BialgHom.mapDomain π p) • z = z) :
    ⨆ α, loopGrassmannianCurveTangentSpan Z z ⊓ tangentTensor ⊤ (adjointWeightSpace π α) =
      loopGrassmannianCurveTangentSpan Z z := by
  rw [← loopGrassmannianCurveTangentSpan_inf_iSup_eq hM hT hzT fun _ ↦ le_rfl,
    iSup_tangentTensor_adjointWeightSpace, tangentValuedIn_top, inf_top_eq]

end Curve

/-! ### Weights at `t^λ` -/

section LoopPoint

/-- **Weight decomposition of the tangent space at `t^λ`.** Let `Z` be a closed subfunctor of `Gr_G`
which is stable under `D(M)` and contains the class of `t^λ`. The tangent space of `Z` at this
class, the vectors tangent to `Z` in the tangent space `Ad(t^λ) Lie(G)(t⁻¹k[t⁻¹])` of `Gr_G`, is the
sum of its intersections with the submodules `t^(⟨α, λ⟩ - 1) k[t⁻¹] ⊗ 𝔤_α`. -/
theorem loopGrassmannianTangentVectors_loopPoint_inf_eq_iSup {k : Type u} [CommRing k] {H : Type v}
    [CommRing H] [_root_.HopfAlgebra k H] [Module.Finite k (CotangentSpace k H)]
    [Module.Projective k (CotangentSpace k H)] {M : Type u} [CommGroup M]
    {π : H →ₐc[k] MonoidAlgebra k M} {Z : Subfunctor (loopGrassmannian k H).obj}
    (ψ : M →* Multiplicative ℤ) (hZ : IsClosedSubfunctor Z)
    (hψ : loopGrassmannianClass (Cocharacter.loopPoint k (π.cocharacter ψ)) ∈
      Z.obj (op (op (.of k k)))) (hT : IsConstantLoopStable π Z) :
    loopGrassmannianTangentVectors hZ hψ ⊓
        adTangentValuedIn (Cocharacter.loopPoint k (π.cocharacter ψ))
          (LaurentSeries.principalPartSubmodule k k 0) =
      ⨆ α, loopGrassmannianTangentVectors hZ hψ ⊓
        tangentTensor (LaurentSeries.principalPartSubmodule k k (DiagonalizableGroup.pairing α ψ))
          (adjointWeightSpace π α) := by
  simp only [adTangentValuedIn_loopPoint_principalPartSubmodule_eq_iSup, zero_add]
  exact loopGrassmannianTangentVectors_inf_iSup_eq hZ hψ hT (fun p ↦ by
    rw [loopGrassmannianMapValue_loopGrassmannianClass, Cocharacter.mapValue_loopPoint,
      smul_loopGrassmannianClass_loopPoint]) fun _ ↦ tangentTensor_mono le_top le_rfl

/-- **Weight decomposition of the curve span at `t^λ`.** Let `k` be a field such that the characters
in `M` are distinct on `D(M)(k)`, and let `Z` be a subfunctor of `Gr_G` stable under `D(M)`. The
curve span of `Z` at the class of `t^λ`, the part of the span of the derivatives of formal curves in
the tangent space `Ad(t^λ) Lie(G)(t⁻¹k[t⁻¹])` of `Gr_G`, is the sum of its intersections with the
submodules `t^(⟨α, λ⟩ - 1) k[t⁻¹] ⊗ 𝔤_α`. -/
theorem loopGrassmannianCurveTangentSpan_loopPoint_inf_eq_iSup {k : Type u} [Field k] {H : Type v}
    [CommRing H] [_root_.HopfAlgebra k H] [Module.Finite k (CotangentSpace k H)] {M : Type*}
    [CommGroup M] {π : H →ₐc[k] MonoidAlgebra k M} {Z : Subfunctor (loopGrassmannian k H).obj}
    (hM : ∀ α : M, (∀ χ : M →* kˣ, χ α = 1) → α = 1) (ψ : M →* Multiplicative ℤ)
    (hT : IsConstantLoopStable π Z) :
    loopGrassmannianCurveTangentSpan Z
          (loopGrassmannianClass (Cocharacter.loopPoint k (π.cocharacter ψ))) ⊓
        adTangentValuedIn (Cocharacter.loopPoint k (π.cocharacter ψ))
          (LaurentSeries.principalPartSubmodule k k 0) =
      ⨆ α, loopGrassmannianCurveTangentSpan Z
          (loopGrassmannianClass (Cocharacter.loopPoint k (π.cocharacter ψ))) ⊓
        tangentTensor (LaurentSeries.principalPartSubmodule k k (DiagonalizableGroup.pairing α ψ))
          (adjointWeightSpace π α) := by
  simp only [adTangentValuedIn_loopPoint_principalPartSubmodule_eq_iSup, zero_add]
  exact loopGrassmannianCurveTangentSpan_inf_iSup_eq hM hT
    (smul_loopGrassmannianClass_loopPoint π ψ) fun _ ↦ tangentTensor_mono le_top le_rfl

end LoopPoint

end TauCeti.HopfAlgebra
