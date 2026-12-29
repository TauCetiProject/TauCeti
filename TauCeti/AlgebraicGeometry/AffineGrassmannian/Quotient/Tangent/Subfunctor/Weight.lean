/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Subfunctor.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Weight
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Values
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Submodule.Independent

/-!
# Weights of the tangent space and the curve span of a subfunctor of the loop Grassmannian

Let `D(M) → G` be a homomorphism from a diagonalizable group, presented by
`π : H →ₐc[k] MonoidAlgebra k M`, for instance the inclusion of a split maximal torus. Assume that
the cotangent space of `H` at the counit is finite projective, so that the Lie algebra `𝔤` of `G` is
the direct sum of the weight spaces `𝔤_α` of `D(M)`. Then `Lie(G)(k⸨t⸩)` is the direct sum of the
submodules `k⸨t⸩ ⊗ 𝔤_α`. Let `Z` be a subfunctor of the loop Grassmannian `Gr_G` which is stable
under `D(M)`, regarded as a group of constant loops, and let `z` be a point of `Z` over `k` which
`D(M)` fixes. This file shows that the tangent space of `Z` at `z` and the curve span of `Z` at `z`
are compatible with this decomposition.

The main case is the class `z` of the loop `t^λ`, for a cocharacter `λ` of `D(M)`. Every subfunctor
stable under the positive loop group is stable under `D(M)`. The tangent space of `Gr_G` at `z` is
the sum of the submodules `t^(⟨α, λ⟩ - 1) k[t⁻¹] ⊗ 𝔤_α`
(`TauCeti.Bialgebra.adTangentValuedIn_loopPoint_principalPartSubmodule_eq_iSup`), and the tangent
space of `Z` at `z` is the sum of its intersections with these submodules.

## The proofs

For the tangent space, `Z` is closed and `k` is any commutative ring. Let `x = ∑ x_α` be tangent to
`Z`, with `x_α` of weight `α`. The universal point of `D(M)`, with values in the group algebra
`k[M]`, translates `(1 + ε x) z` to `(1 + ε ∑ [α] x_α) z`. This is a point of `Z` over `k[M][ε]`.
Since `Z` is closed, and the elements `[α]` are a basis of `k[M]`, a linear form on `k[M]` may be
applied to them (`TauCeti.HopfAlgebra.loopGrassmannianDeformation_sum_smul_mem`), and the
coefficient of `[α]` gives that `x_α` is tangent to `Z`.

The curve span is not defined by a closed condition. It is stable under the group `D(M)(k)`, and an
invariant subspace contains the components of its elements for distinct characters of this group. So
here `k` is a field and the characters in `M` are assumed to be distinct on `D(M)(k)`. This holds if
`k` is infinite and `M` is free
(`TauCeti.DiagonalizableGroup.eq_one_of_forall_monoidHom_units_apply_eq_one`), and it fails for a
split torus over a finite field. The components of the derivative of a curve lie in the curve span,
but are not claimed to be derivatives of curves.

## Main definitions

* `TauCeti.HopfAlgebra.IsConstantLoopStable π Z`: `Z` is stable under the constant loops with values
  in the group presented by the target of `π`.

## Main results

* `TauCeti.HopfAlgebra.isConstantLoopStable_of_forall_positiveLoopPerm_mem`: subfunctors stable
  under the positive loop group are stable under constant loops.
* `TauCeti.HopfAlgebra.mem_loopGrassmannianTangentSpace_of_sum_mem`,
  `TauCeti.HopfAlgebra.mem_loopGrassmannianCurveSpan_of_sum_mem`: the tangent space and the curve
  span contain the weight components of their elements.
* `TauCeti.HopfAlgebra.iSup_loopGrassmannianTangentSpace_inf_tangentTensor`,
  `TauCeti.HopfAlgebra.iSup_loopGrassmannianCurveSpan_inf_tangentTensor`: the weight decompositions.
* `TauCeti.HopfAlgebra.loopGrassmannianTangentSpace_loopPoint_inf_eq_iSup`,
  `TauCeti.HopfAlgebra.loopGrassmannianCurveSpan_loopPoint_inf_eq_iSup`: the weight decompositions
  at `t^λ` inside the tangent space of `Gr_G`.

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

/-- A submodule `p` which contains the summands in the `W i` of each of its elements is compatible
with the sum of the `W i`. -/
private theorem inf_iSup_eq_of_forall_sum_mem {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (p : Submodule R V) (W : ι → Submodule R V)
    (h : ∀ (s : Finset ι) (x : ι → V), (∀ i ∈ s, x i ∈ W i) → ∑ i ∈ s, x i ∈ p →
      ∀ i ∈ s, x i ∈ p) : p ⊓ ⨆ i, W i = ⨆ i, p ⊓ W i := by
  have hind : iSupIndep fun i ↦ (W i).map p.mkQ := by
    refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s y hy hs i hi ↦ ?_
    choose! x hx hxy using hy
    have hs' : ∑ i ∈ s, x i ∈ p := by
      rw [← Submodule.ker_mkQ p, LinearMap.mem_ker, map_sum, Finset.sum_congr rfl hxy, hs]
    rw [← hxy i hi, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact h s x hx hs' i hi
  simpa only [Submodule.ker_mkQ] using p.mkQ.ker_inf_iSup_eq_iSup_inf_of_map_le hind fun _ ↦ le_rfl

/-! ### Stability under constant loops -/

section Stable

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  {K : Type*} [Semiring K] [_root_.Bialgebra k K] {π : H →ₐc[k] K}
  {Z Z' : Subfunctor (loopGrassmannian k H).obj}

/-- A subfunctor `Z` of `Gr_G` is stable under the group `T` with coordinate ring `K`, for a
homomorphism `T → G` presented by `π`, if translation by every point `p` of `T`, regarded as a
constant loop, preserves `Z`. -/
def IsConstantLoopStable (π : H →ₐc[k] K) (Z : Subfunctor (loopGrassmannian k H).obj) : Prop :=
  ∀ ⦃R : Type u⦄ [CommRing R] [Algebra k R] (p : WithConv (K →ₐ[k] R))
    (y : LoopGrassmannianPoints k H R), y ∈ Z.obj (op (op (.of k R))) →
      AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) (BialgHom.mapDomain π p) • y ∈
        Z.obj (op (op (.of k R)))

/-- Unfolds `TauCeti.HopfAlgebra.IsConstantLoopStable`. -/
theorem isConstantLoopStable_iff : IsConstantLoopStable π Z ↔
    ∀ ⦃R : Type u⦄ [CommRing R] [Algebra k R] (p : WithConv (K →ₐ[k] R))
      (y : LoopGrassmannianPoints k H R), y ∈ Z.obj (op (op (.of k R))) →
        AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) (BialgHom.mapDomain π p) • y ∈
          Z.obj (op (op (.of k R))) :=
  Iff.rfl

variable (π) in
/-- The loop Grassmannian is stable under constant loops. -/
theorem isConstantLoopStable_top :
    IsConstantLoopStable π (⊤ : Subfunctor (loopGrassmannian k H).obj) :=
  fun _ _ _ _ _ _ ↦ trivial

/-- Intersections of stable subfunctors are stable. -/
theorem IsConstantLoopStable.inf (hZ : IsConstantLoopStable π Z) (hZ' : IsConstantLoopStable π Z') :
    IsConstantLoopStable π (Z ⊓ Z') :=
  fun _ _ _ p y hy ↦ ⟨hZ p y hy.1, hZ' p y hy.2⟩

variable (π) in
/-- A subfunctor which is stable under the positive loop group is stable under constant loops. -/
theorem isConstantLoopStable_of_forall_positiveLoopPerm_mem
    (hZ : ∀ {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)),
      ∀ y ∈ Z.obj A, positiveLoopPerm k H A g y ∈ Z.obj A) : IsConstantLoopStable π Z := by
  intro R _ _ p y hy
  have h := hZ (A := op (op (.of k R)))
    (AlgHom.mapValue (IsScalarTower.toAlgHom k R R⟦X⟧) (BialgHom.mapDomain π p)) y hy
  rw [positiveLoopPerm_eq_mapValue_ofPowerSeriesAlg_smul, AlgHom.mapValue_mapValue] at h
  convert h using 4
  ext r : 1
  simp [HahnSeries.algebraMap_apply]

/-- Constant loops are natural in the coefficients. -/
private theorem mapValue_mapAlgHom_mapValue_toAlgHom_mapDomain {R S : Type*} [CommRing R]
    [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (p : WithConv (K →ₐ[k] R)) :
    AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) f)
        (AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) (BialgHom.mapDomain π p)) =
      AlgHom.mapValue (IsScalarTower.toAlgHom k S S⸨X⸩)
        (BialgHom.mapDomain π (AlgHom.mapValue f p)) := by
  have hf : (HahnSeries.mapAlgHom (Γ := ℤ) f).comp (IsScalarTower.toAlgHom k R R⸨X⸩) =
      (IsScalarTower.toAlgHom k S S⸨X⸩).comp f := by
    ext r : 1
    simp [HahnSeries.algebraMap_apply]
  rw [BialgHom.mapDomain_mapValue_apply, AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue, hf]

variable {z : LoopGrassmannianPoints k H k} {p : WithConv (K →ₐ[k] k)}
  {x : Derivation k H (CounitAlgebra k H k⸨X⸩)}

/-- **The tangent space at a fixed point is stable under the adjoint action.** Let `Z` be stable
under constant loops with values in `T`, and let `p ∈ T(k)` fix `z`. Then `Ad(p)` preserves the
tangent space of `Z` at `z`. -/
theorem IsConstantLoopStable.adDerivation_mem_loopGrassmannianTangentSpace
    (hT : IsConstantLoopStable π Z) {hZ : IsClosedSubfunctor Z}
    {hz : z ∈ Z.obj (op (op (.of k k)))}
    (hp : AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩) (BialgHom.mapDomain π p) • z = z)
    (hx : x ∈ loopGrassmannianTangentSpace hZ hz) :
    adDerivation k⸨X⸩ ((CounitAlgebra.pointsMulEquiv k H k⸨X⸩).symm
      (AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩) (BialgHom.mapDomain π p))) x ∈
        loopGrassmannianTangentSpace hZ hz := by
  have h := HopfAlgebra.adDerivation_mem_loopGrassmannianTangentSpace (fun y hy ↦ by
    rw [mapValue_mapAlgHom_mapValue_toAlgHom_mapDomain]
    exact hT _ y hy) (hp.symm ▸ hz) hx
  rw [mem_loopGrassmannianTangentSpace_iff] at h ⊢
  rwa [hp] at h

/-- **The curve span at a fixed point is stable under the adjoint action.** Let `Z` be stable under
constant loops with values in `T`, and let `p ∈ T(k)` fix `z`. Then `Ad(p)` preserves the curve span
of `Z` at `z`. -/
theorem IsConstantLoopStable.adDerivation_mem_loopGrassmannianCurveSpan
    (hT : IsConstantLoopStable π Z)
    (hp : AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩) (BialgHom.mapDomain π p) • z = z)
    (hx : x ∈ loopGrassmannianCurveSpan Z z) :
    adDerivation k⸨X⸩ ((CounitAlgebra.pointsMulEquiv k H k⸨X⸩).symm
      (AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩) (BialgHom.mapDomain π p))) x ∈
        loopGrassmannianCurveSpan Z z := by
  have h := HopfAlgebra.adDerivation_mem_loopGrassmannianCurveSpan (g := AlgHom.mapValue
    (IsScalarTower.toAlgHom k k k⸨X⸩) (BialgHom.mapDomain π p)) (fun y hy ↦ by
    rw [mapValue_mapAlgHom_mapValue_toAlgHom_mapDomain]
    exact hT (AlgHom.mapValue (Algebra.ofId k k⟦X⟧) p) y hy) hx
  rwa [hp] at h

end Stable

/-! ### Weights of the tangent space -/

section Tangent

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  [Module.Finite k (CotangentSpace k H)] [Module.Projective k (CotangentSpace k H)]
  {M : Type u} [CommGroup M] {π : H →ₐc[k] MonoidAlgebra k M}
  {Z : Subfunctor (loopGrassmannian k H).obj} {z : LoopGrassmannianPoints k H k}

/-- **The tangent space contains the weight components of its elements.** Let `Z` be a closed
subfunctor of `Gr_G` stable under `D(M)`, and let `z` be a point of `Z` over `k` which `D(M)` fixes.
If a finite sum of tangent vectors `x α` of weight `α`, for distinct `α`, is tangent to `Z` at `z`,
then every `x α` is tangent to `Z` at `z`. -/
theorem mem_loopGrassmannianTangentSpace_of_sum_mem (hZ : IsClosedSubfunctor Z)
    (hz : z ∈ Z.obj (op (op (.of k k)))) (hT : IsConstantLoopStable π Z)
    (hzT : ∀ {R : Type u} [CommRing R] [Algebra k R] (p : WithConv (MonoidAlgebra k M →ₐ[k] R)),
      AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) (BialgHom.mapDomain π p) •
        loopGrassmannianMapValue (Algebra.ofId k R) z =
          loopGrassmannianMapValue (Algebra.ofId k R) z)
    {s : Finset M} {x : M → Derivation k H (CounitAlgebra k H k⸨X⸩)}
    (hx : ∀ α ∈ s, x α ∈ tangentTensor ⊤ (adjointWeightSpace π α))
    (hs : ∑ α ∈ s, x α ∈ loopGrassmannianTangentSpace hZ hz) {α : M} (hα : α ∈ s) :
    x α ∈ loopGrassmannianTangentSpace hZ hz := by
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
  have h := hT (AlgHom.mapValue (inlAlgHom k _ _) p) _
    (loopGrassmannianMapValue_mem (Algebra.ofId k (MonoidAlgebra k M)).dualNumberMap
      (mem_loopGrassmannianTangentSpace_iff.1 hs))
  rw [loopGrassmannianMapValue_dualNumberMap_loopGrassmannianDeformation,
    ← mapValue_mapAlgHom_mapValue_toAlgHom_mapDomain, smul_loopGrassmannianDeformation, hzT,
    map_sum, ← adRepresentation_apply, map_sum] at h
  convert h using 3 with β hβ
  rw [adRepresentation_apply, ← BialgHom.mapDomain_mapValue_apply,
    adDerivation_mapDomain_eq_smul_of_mem_tangentTensor π _
      (mapValue_mem_tangentTensor (W := ⊤) (fun _ _ ↦ trivial) (hx β hβ))]
  exact congrArg (· • _) (by simp [p, f, AlgHom.mapValue_apply, HahnSeries.algebraMap_apply])

/-- **The tangent space is compatible with sums of submodules of distinct weights.** For submodules
`W α` of `k⸨t⸩ ⊗ 𝔤_α`, the part of the tangent space of `Z` at `z` in the sum of the `W α` is the
sum of its parts in the `W α`. -/
theorem loopGrassmannianTangentSpace_inf_iSup_eq (hZ : IsClosedSubfunctor Z)
    (hz : z ∈ Z.obj (op (op (.of k k)))) (hT : IsConstantLoopStable π Z)
    (hzT : ∀ {R : Type u} [CommRing R] [Algebra k R] (p : WithConv (MonoidAlgebra k M →ₐ[k] R)),
      AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) (BialgHom.mapDomain π p) •
        loopGrassmannianMapValue (Algebra.ofId k R) z =
          loopGrassmannianMapValue (Algebra.ofId k R) z)
    {W : M → Submodule k (Derivation k H (CounitAlgebra k H k⸨X⸩))}
    (hW : ∀ α, W α ≤ tangentTensor ⊤ (adjointWeightSpace π α)) :
    loopGrassmannianTangentSpace hZ hz ⊓ ⨆ α, W α =
      ⨆ α, loopGrassmannianTangentSpace hZ hz ⊓ W α :=
  inf_iSup_eq_of_forall_sum_mem _ _ fun _ _ hx hs _ hα ↦
    mem_loopGrassmannianTangentSpace_of_sum_mem hZ hz hT hzT (fun β hβ ↦ hW β (hx β hβ)) hs hα

/-- **Weight decomposition of the tangent space.** Let `Z` be a closed subfunctor of `Gr_G` stable
under `D(M)`, and let `z` be a point of `Z` over `k` which `D(M)` fixes. The tangent space of `Z` at
`z` is the sum of its intersections with the submodules `k⸨t⸩ ⊗ 𝔤_α`. The sum is direct by
`TauCeti.Bialgebra.iSupIndep_tangentTensor`. -/
theorem iSup_loopGrassmannianTangentSpace_inf_tangentTensor (hZ : IsClosedSubfunctor Z)
    (hz : z ∈ Z.obj (op (op (.of k k)))) (hT : IsConstantLoopStable π Z)
    (hzT : ∀ {R : Type u} [CommRing R] [Algebra k R] (p : WithConv (MonoidAlgebra k M →ₐ[k] R)),
      AlgHom.mapValue (IsScalarTower.toAlgHom k R R⸨X⸩) (BialgHom.mapDomain π p) •
        loopGrassmannianMapValue (Algebra.ofId k R) z =
          loopGrassmannianMapValue (Algebra.ofId k R) z) :
    ⨆ α, loopGrassmannianTangentSpace hZ hz ⊓ tangentTensor ⊤ (adjointWeightSpace π α) =
      loopGrassmannianTangentSpace hZ hz := by
  rw [← loopGrassmannianTangentSpace_inf_iSup_eq hZ hz hT hzT fun _ ↦ le_rfl,
    iSup_tangentTensor_adjointWeightSpace, tangentValuedIn_top, inf_top_eq]

end Tangent

/-! ### Weights of the curve span -/

section Curve

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  [Module.Finite k (CotangentSpace k H)]
  {M : Type*} [CommGroup M] {π : H →ₐc[k] MonoidAlgebra k M}
  {Z : Subfunctor (loopGrassmannian k H).obj} {z : LoopGrassmannianPoints k H k}

/-- **The curve span contains the weight components of its elements.** Let `k` be a field such that
the characters in `M` are distinct on `D(M)(k) = Hom(M, kˣ)`. Let `Z` be a subfunctor of `Gr_G`
stable under `D(M)`, and let `z` be a point of `Gr_G(k)` which `D(M)(k)` fixes. If a finite sum of
tangent vectors `x α` of weight `α`, for distinct `α`, lies in the curve span of `Z` at `z`, then so
does every `x α`. -/
theorem mem_loopGrassmannianCurveSpan_of_sum_mem
    (hM : ∀ α : M, (∀ χ : M →* kˣ, χ α = 1) → α = 1) (hT : IsConstantLoopStable π Z)
    (hzT : ∀ p : WithConv (MonoidAlgebra k M →ₐ[k] k),
      AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩) (BialgHom.mapDomain π p) • z = z)
    {s : Finset M} {x : M → Derivation k H (CounitAlgebra k H k⸨X⸩)}
    (hx : ∀ α ∈ s, x α ∈ tangentTensor ⊤ (adjointWeightSpace π α))
    (hs : ∑ α ∈ s, x α ∈ loopGrassmannianCurveSpan Z z) {α : M} (hα : α ∈ s) :
    x α ∈ loopGrassmannianCurveSpan Z z := by
  let p (χ : M →* kˣ) : WithConv (MonoidAlgebra k M →ₐ[k] k) :=
    toConv (DiagonalizableGroup.point χ)
  -- The `x β` are joint eigenvectors of the operators `Ad(p χ)`, with eigenvalues `χ β`.
  refine (loopGrassmannianCurveSpan Z z).mem_of_sum_mem_iInf_eigenspace
    (f := fun χ ↦ (adRepresentation k⸨X⸩ ((CounitAlgebra.pointsMulEquiv k H k⸨X⸩).symm
      (AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩)
        (BialgHom.mapDomain π (p χ))))).restrictScalars k)
    (g := fun β χ ↦ (χ β : k)) (fun χ d hd ↦ ?_) (fun β _ γ _ h ↦ ?_) (fun β hβ ↦ ?_) hs hα
  · rw [LinearMap.restrictScalars_apply, adRepresentation_apply]
    exact hT.adDerivation_mem_loopGrassmannianCurveSpan (hzT (p χ)) hd
  · refine div_eq_one.1 (hM _ fun χ ↦ ?_)
    rw [map_div, Units.ext (congrFun h χ), div_self']
  · refine (Submodule.mem_iInf _).2 fun χ ↦ Module.End.mem_eigenspace_iff.2 ?_
    rw [LinearMap.restrictScalars_apply, adRepresentation_apply,
      ← BialgHom.mapDomain_mapValue_apply,
      adDerivation_mapDomain_eq_smul_of_mem_tangentTensor π _ (hx β hβ), AlgHom.mapValue_apply,
      ofConv_toConv, AlgHom.comp_apply, DiagonalizableGroup.point_single_one,
      IsScalarTower.toAlgHom_apply, algebraMap_smul]

/-- **The curve span is compatible with sums of submodules of distinct weights.** For submodules
`W α` of `k⸨t⸩ ⊗ 𝔤_α`, the part of the curve span of `Z` at `z` in the sum of the `W α` is the sum
of its parts in the `W α`. -/
theorem loopGrassmannianCurveSpan_inf_iSup_eq
    (hM : ∀ α : M, (∀ χ : M →* kˣ, χ α = 1) → α = 1) (hT : IsConstantLoopStable π Z)
    (hzT : ∀ p : WithConv (MonoidAlgebra k M →ₐ[k] k),
      AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩) (BialgHom.mapDomain π p) • z = z)
    {W : M → Submodule k (Derivation k H (CounitAlgebra k H k⸨X⸩))}
    (hW : ∀ α, W α ≤ tangentTensor ⊤ (adjointWeightSpace π α)) :
    loopGrassmannianCurveSpan Z z ⊓ ⨆ α, W α = ⨆ α, loopGrassmannianCurveSpan Z z ⊓ W α :=
  inf_iSup_eq_of_forall_sum_mem _ _ fun _ _ hx hs _ hα ↦
    mem_loopGrassmannianCurveSpan_of_sum_mem hM hT hzT (fun β hβ ↦ hW β (hx β hβ)) hs hα

/-- **Weight decomposition of the curve span.** Let `k` be a field such that the characters in `M`
are distinct on `D(M)(k)`. Let `Z` be a subfunctor of `Gr_G` stable under `D(M)`, and let `z` be a
point of `Gr_G(k)` which `D(M)(k)` fixes. The curve span of `Z` at `z` is the sum of its
intersections with the submodules `k⸨t⸩ ⊗ 𝔤_α`. The sum is direct by
`TauCeti.Bialgebra.iSupIndep_tangentTensor`. -/
theorem iSup_loopGrassmannianCurveSpan_inf_tangentTensor
    (hM : ∀ α : M, (∀ χ : M →* kˣ, χ α = 1) → α = 1) (hT : IsConstantLoopStable π Z)
    (hzT : ∀ p : WithConv (MonoidAlgebra k M →ₐ[k] k),
      AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩) (BialgHom.mapDomain π p) • z = z) :
    ⨆ α, loopGrassmannianCurveSpan Z z ⊓ tangentTensor ⊤ (adjointWeightSpace π α) =
      loopGrassmannianCurveSpan Z z := by
  rw [← loopGrassmannianCurveSpan_inf_iSup_eq hM hT hzT fun _ ↦ le_rfl,
    iSup_tangentTensor_adjointWeightSpace, tangentValuedIn_top, inf_top_eq]

end Curve

/-! ### Weights at `t^λ` -/

section LoopPoint

/-- **Weight decomposition of the tangent space at `t^λ`.** Let `Z` be a closed subfunctor of `Gr_G`
which is stable under `D(M)` and contains the class of `t^λ`. Inside the tangent space
`Ad(t^λ) Lie(G)(t⁻¹k[t⁻¹])` of `Gr_G` at this class, the tangent space of `Z` is the sum of its
intersections with the submodules `t^(⟨α, λ⟩ - 1) k[t⁻¹] ⊗ 𝔤_α`. -/
theorem loopGrassmannianTangentSpace_loopPoint_inf_eq_iSup {k : Type u} [CommRing k] {H : Type v}
    [CommRing H] [_root_.HopfAlgebra k H] [Module.Finite k (CotangentSpace k H)]
    [Module.Projective k (CotangentSpace k H)] {M : Type u} [CommGroup M]
    {π : H →ₐc[k] MonoidAlgebra k M} {Z : Subfunctor (loopGrassmannian k H).obj}
    (ψ : M →* Multiplicative ℤ) (hZ : IsClosedSubfunctor Z)
    (hψ : loopGrassmannianClass (Cocharacter.loopPoint k (π.cocharacter ψ)) ∈
      Z.obj (op (op (.of k k)))) (hT : IsConstantLoopStable π Z) :
    loopGrassmannianTangentSpace hZ hψ ⊓
        adTangentValuedIn (Cocharacter.loopPoint k (π.cocharacter ψ))
          (LaurentSeries.principalPartSubmodule k k 0) =
      ⨆ α, loopGrassmannianTangentSpace hZ hψ ⊓
        tangentTensor (LaurentSeries.principalPartSubmodule k k (DiagonalizableGroup.pairing α ψ))
          (adjointWeightSpace π α) := by
  simp only [adTangentValuedIn_loopPoint_principalPartSubmodule_eq_iSup, zero_add]
  exact loopGrassmannianTangentSpace_inf_iSup_eq hZ hψ hT (fun p ↦ by
    rw [loopGrassmannianMapValue_loopGrassmannianClass, Cocharacter.mapValue_loopPoint,
      smul_loopGrassmannianClass_loopPoint]) fun _ ↦ tangentTensor_mono le_top le_rfl

/-- **Weight decomposition of the curve span at `t^λ`.** Let `k` be a field such that the characters
in `M` are distinct on `D(M)(k)`, and let `Z` be a subfunctor of `Gr_G` stable under `D(M)`. Inside
the tangent space `Ad(t^λ) Lie(G)(t⁻¹k[t⁻¹])` of `Gr_G` at the class of `t^λ`, the curve span of `Z`
is the sum of its intersections with the submodules `t^(⟨α, λ⟩ - 1) k[t⁻¹] ⊗ 𝔤_α`. -/
theorem loopGrassmannianCurveSpan_loopPoint_inf_eq_iSup {k : Type u} [Field k] {H : Type v}
    [CommRing H] [_root_.HopfAlgebra k H] [Module.Finite k (CotangentSpace k H)] {M : Type*}
    [CommGroup M] {π : H →ₐc[k] MonoidAlgebra k M} {Z : Subfunctor (loopGrassmannian k H).obj}
    (hM : ∀ α : M, (∀ χ : M →* kˣ, χ α = 1) → α = 1) (ψ : M →* Multiplicative ℤ)
    (hT : IsConstantLoopStable π Z) :
    loopGrassmannianCurveSpan Z
          (loopGrassmannianClass (Cocharacter.loopPoint k (π.cocharacter ψ))) ⊓
        adTangentValuedIn (Cocharacter.loopPoint k (π.cocharacter ψ))
          (LaurentSeries.principalPartSubmodule k k 0) =
      ⨆ α, loopGrassmannianCurveSpan Z
          (loopGrassmannianClass (Cocharacter.loopPoint k (π.cocharacter ψ))) ⊓
        tangentTensor (LaurentSeries.principalPartSubmodule k k (DiagonalizableGroup.pairing α ψ))
          (adjointWeightSpace π α) := by
  simp only [adTangentValuedIn_loopPoint_principalPartSubmodule_eq_iSup, zero_add]
  exact loopGrassmannianCurveSpan_inf_iSup_eq hM hT (smul_loopGrassmannianClass_loopPoint π ψ)
    fun _ ↦ tangentTensor_mono le_top le_rfl

end LoopPoint

end TauCeti.HopfAlgebra
