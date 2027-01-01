/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Congruence
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
import TauCeti.Algebra.Module.Submodule.RestrictScalars
import Mathlib.LinearAlgebra.TensorProduct.Decomposition

/-!
# Tangent vectors with values in a submodule

Let `H` be a commutative bialgebra over `k`, the coordinate ring of an affine monoid `G`, and let
`B` be a commutative `k`-algebra. The tangent vectors at the identity with values in `B` are the
derivations `Lie(G)(B)` of `H` at the counit. As `H` acts on their values through the counit, a
condition on the values that is linear over `k` defines a submodule of `Lie(G)(B)`: for a
`k`-submodule `V` of `B`, `TauCeti.Bialgebra.tangentValuedIn k H V` consists of the tangent vectors
with values in `V`. Complementary submodules of `B` give complementary submodules of tangent vectors
(`TauCeti.Bialgebra.isCompl_tangentValuedIn`), with no condition on `H`. For an ideal of `B` these
are the congruence tangent vectors `TauCeti.Bialgebra.congruenceTangent`.

If the cotangent space of `H` at the counit is finite projective, then `Lie(G)(B) = B ⊗ 𝔤` for the
dual `𝔤` of the cotangent space (`Derivation.tangentScalarExtensionEquiv`). For submodules `V` of
`B` and `U` of `𝔤`, `TauCeti.Bialgebra.tangentTensor V U` is the submodule of `Lie(G)(B)` spanned by
the tensors `b ⊗ ξ` with `b ∈ V` and `ξ ∈ U`. If `U` is spanned by one vector `ξ`, these tensors
are all of its elements (`TauCeti.Bialgebra.mem_tangentTensor_span_singleton`). The tangent vectors
with values in `V` are those of `V ⊗ 𝔤` (`TauCeti.Bialgebra.tangentTensor_top`), and an internal
direct sum decomposition of `𝔤` gives independent submodules `V i ⊗ U i`, for any `V i`
(`TauCeti.Bialgebra.iSupIndep_tangentTensor`). If `U` is the image of the differential of a
homomorphism `G' → G`, then `V ⊗ U` is the image of the tangent vectors of `G'` with values in `V`
(`TauCeti.Bialgebra.tangentTensor_range_dualCotangentMap`).

For a point `g` of `G(B)`, `TauCeti.Bialgebra.adTangentValuedIn g V` is the conjugate of the tangent
vectors with values in `V` by the adjoint action of `g`. Its weight decomposition, for a point `g`
of a diagonalizable group, is in `TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Values`.

## Main definitions

* `TauCeti.Bialgebra.tangentValuedIn k H V`: the tangent vectors with values in `V`.
* `TauCeti.Bialgebra.adTangentValuedIn g V`: the conjugate of `tangentValuedIn k H V` by `g`.
* `TauCeti.Bialgebra.tangentTensor V U`: the span of the tangent vectors `b ⊗ ξ` with `b ∈ V` and
  `ξ ∈ U`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.
-/

public section

open TensorProduct

namespace TauCeti

namespace Bialgebra

section Values

variable (k H : Type*) {B : Type*} [CommRing k] [CommRing H] [_root_.Bialgebra k H] [CommRing B]
  [Algebra k B]

/-- The **tangent vectors with values in `V`**, for a `k`-submodule `V` of the coefficient
algebra `B`. -/
def tangentValuedIn (V : Submodule k B) : Submodule k (Derivation k H (CounitAlgebra k H B)) where
  carrier := {d | ∀ h, CounitAlgebra.algEquivSelf k H B (d h) ∈ V}
  add_mem' {d d'} hd hd' h := by
    rw [add_apply, map_add]
    exact V.add_mem (hd h) (hd' h)
  zero_mem' h := by rw [zero_apply, map_zero]; exact V.zero_mem
  smul_mem' c d hd h := by
    rw [smul_apply, map_smul]
    exact V.smul_mem c (hd h)

variable {k H}

@[simp]
theorem mem_tangentValuedIn_iff {V : Submodule k B} {d : Derivation k H (CounitAlgebra k H B)} :
    d ∈ tangentValuedIn k H V ↔ ∀ h, CounitAlgebra.algEquivSelf k H B (d h) ∈ V :=
  Iff.rfl

/-- The tangent vectors with values in an ideal are the congruence tangent vectors of this
level. -/
theorem mem_tangentValuedIn_restrictScalars_iff {I : Ideal B}
    {d : Derivation k H (CounitAlgebra k H B)} :
    d ∈ tangentValuedIn k H (I.restrictScalars k) ↔ d ∈ congruenceTangent k H I := by
  simp only [mem_tangentValuedIn_iff, Submodule.restrictScalars_mem, mem_congruenceTangent_iff]

/-- The tangent vectors with values in `V` increase with `V`. -/
theorem tangentValuedIn_mono : Monotone (tangentValuedIn k H (B := B)) :=
  fun _ _ hVW _ hd h ↦ hVW (hd h)

/-- Every tangent vector has values in `⊤`. -/
@[simp]
theorem tangentValuedIn_top : tangentValuedIn k H (⊤ : Submodule k B) = ⊤ :=
  eq_top_iff.2 fun _ _ _ ↦ Submodule.mem_top

/-- Only the zero tangent vector has values in `⊥`. -/
@[simp]
theorem tangentValuedIn_bot : tangentValuedIn k H (⊥ : Submodule k B) = ⊥ :=
  eq_bot_iff.2 fun d hd ↦ (Submodule.mem_bot k).2 <| Derivation.ext fun h ↦
    (CounitAlgebra.algEquivSelf k H B).injective <| by
      rw [(Submodule.mem_bot k).1 (hd h), zero_apply, map_zero]

/-- The tangent vectors with values in an intersection. -/
@[simp]
theorem tangentValuedIn_inf (V W : Submodule k B) :
    tangentValuedIn k H (V ⊓ W) = tangentValuedIn k H V ⊓ tangentValuedIn k H W := by
  ext d
  simp only [Submodule.mem_inf, mem_tangentValuedIn_iff, forall_and]

/-- A `k`-linear map of coefficients carrying `V` into `W` carries tangent vectors with values in
`V` to tangent vectors with values in `W`. -/
theorem mapValueLinear_mem_tangentValuedIn {C : Type*} [CommRing C] [Algebra k C]
    {V : Submodule k B} {W : Submodule k C} {f : B →ₗ[k] C} (hf : V ≤ W.comap f)
    {d : Derivation k H (CounitAlgebra k H B)} (hd : d ∈ tangentValuedIn k H V) :
    Derivation.mapValueLinear f d ∈ tangentValuedIn k H W := fun h ↦ by
  rw [Derivation.algEquivSelf_mapValueLinear_apply]
  exact hf (hd h)

/-- **Complementary submodules of the coefficients give complementary submodules of tangent
vectors**: the two components of the values of a tangent vector are tangent vectors, because `H`
acts on the values through the counit. -/
theorem isCompl_tangentValuedIn {V W : Submodule k B} (h : IsCompl V W) :
    IsCompl (tangentValuedIn k H V) (tangentValuedIn k H W) := by
  refine ⟨?_, codisjoint_iff.2 (eq_top_iff.2 fun d _ ↦ Submodule.mem_sup.2 ?_)⟩
  · rw [disjoint_iff, ← tangentValuedIn_inf, h.inf_eq_bot, tangentValuedIn_bot]
  · refine ⟨Derivation.mapValueLinear (V.projection W h) d,
      mapValueLinear_mem_tangentValuedIn (V := ⊤) (fun b _ ↦ Submodule.projection_apply_mem h b)
        (by simp),
      Derivation.mapValueLinear (W.projection V h.symm) d,
      mapValueLinear_mem_tangentValuedIn (V := ⊤)
        (fun b _ ↦ Submodule.projection_apply_mem h.symm b) (by simp), ?_⟩
    refine Derivation.ext fun x ↦ (CounitAlgebra.algEquivSelf k H B).injective ?_
    rw [add_apply, map_add, Derivation.algEquivSelf_mapValueLinear_apply,
      Derivation.algEquivSelf_mapValueLinear_apply, Submodule.projection_add_projection_eq_self]

end Values

section Conjugate

open Derivation

variable {k H B : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] [CommRing B]
  [Algebra k B]

/-- The conjugate `Ad(g) Lie(G)(V)` by a point `g` of `G(B)` of the submodule of tangent vectors
with values in a `k`-submodule `V` of `B`. -/
noncomputable def adTangentValuedIn (g : WithConv (H →ₐ[k] B)) (V : Submodule k B) :
    Submodule k (Derivation k H (CounitAlgebra k H B)) :=
  (tangentValuedIn k H V).map
    ((adRepresentation B ((CounitAlgebra.pointsMulEquiv k H B).symm g)).restrictScalars k)

/-- The submodule `Ad(g) Lie(G)(V)` is the image of the tangent vectors with values in `V` under the
adjoint action of `g`. -/
theorem adTangentValuedIn_def (g : WithConv (H →ₐ[k] B)) (V : Submodule k B) :
    adTangentValuedIn g V = (tangentValuedIn k H V).map
      ((adRepresentation B ((CounitAlgebra.pointsMulEquiv k H B).symm g)).restrictScalars k) :=
  (rfl)

variable {g : WithConv (H →ₐ[k] B)} {V W : Submodule k B}

/-- The tangent vector `Ad(g) d` lies in `Ad(g) Lie(G)(V)` exactly when `d` has values in `V`. -/
@[simp]
theorem adDerivation_mem_adTangentValuedIn_iff {d : Derivation k H (CounitAlgebra k H B)} :
    adDerivation B ((CounitAlgebra.pointsMulEquiv k H B).symm g) d ∈ adTangentValuedIn g V ↔
      d ∈ tangentValuedIn k H V := by
  rw [← adRepresentation_apply, adTangentValuedIn_def, Submodule.mem_map]
  simp only [LinearMap.restrictScalars_apply,
    ((adRepresentation B).apply_bijective _).injective.eq_iff, exists_eq_right]

/-- A tangent vector `d` lies in `Ad(g) Lie(G)(V)` exactly when `Ad(g⁻¹) d` has values in `V`. -/
theorem mem_adTangentValuedIn_iff {d : Derivation k H (CounitAlgebra k H B)} :
    d ∈ adTangentValuedIn g V ↔
      adDerivation B ((CounitAlgebra.pointsMulEquiv k H B).symm g⁻¹) d ∈ tangentValuedIn k H V := by
  have h := (adRepresentation B).self_inv_apply ((CounitAlgebra.pointsMulEquiv k H B).symm g) d
  rw [adRepresentation_apply, adRepresentation_apply, ← map_inv] at h
  rw [← adDerivation_mem_adTangentValuedIn_iff (g := g), h]

/-- **Conjugates by products.** The tangent vector `Ad(g) d` lies in `Ad(g * h) Lie(G)(V)` exactly
when `d` lies in `Ad(h) Lie(G)(V)`. -/
@[simp]
theorem adDerivation_mem_adTangentValuedIn_mul_iff {h : WithConv (H →ₐ[k] B)}
    {d : Derivation k H (CounitAlgebra k H B)} :
    adDerivation B ((CounitAlgebra.pointsMulEquiv k H B).symm g) d ∈ adTangentValuedIn (g * h) V ↔
      d ∈ adTangentValuedIn h V := by
  rw [mem_adTangentValuedIn_iff, mem_adTangentValuedIn_iff, ← adRepresentation_apply,
    ← adRepresentation_apply, ← adRepresentation_apply, ← mul_apply_eq_comp, ← map_mul,
    ← map_mul, mul_inv_rev, inv_mul_cancel_right]

/-- Conjugation by the identity does nothing. -/
@[simp]
theorem adTangentValuedIn_one (V : Submodule k B) :
    adTangentValuedIn (1 : WithConv (H →ₐ[k] B)) V = tangentValuedIn k H V := by
  ext d
  rw [adTangentValuedIn, map_one, map_one]
  simp

/-- Complementary submodules of the coefficients give complementary conjugates by a point. -/
theorem isCompl_adTangentValuedIn (g : WithConv (H →ₐ[k] B)) (h : IsCompl V W) :
    IsCompl (adTangentValuedIn g V) (adTangentValuedIn g W) :=
  -- Both `adTangentValuedIn` and this order isomorphism are `Submodule.map` by definition.
  (Submodule.orderIsoMapComapOfBijective
    ((adRepresentation B ((CounitAlgebra.pointsMulEquiv k H B).symm g)).restrictScalars k)
      ((adRepresentation B).apply_bijective _)).isCompl (isCompl_tangentValuedIn h)

end Conjugate

section Tensor

open Derivation

variable {k H B : Type*} [CommRing k] [CommRing H] [_root_.Bialgebra k H] [CommRing B]
  [Algebra k B] [Module.Finite k (CotangentSpace k H)] [Module.Projective k (CotangentSpace k H)]

/-- The submodule `V ⊗ U` of `Lie(G)(B) = B ⊗ 𝔤`: the span of the tangent vectors `b ⊗ ξ` with
`b ∈ V` and `ξ ∈ U`, for submodules `V` of `B` and `U` of `𝔤`. -/
noncomputable def tangentTensor (V : Submodule k B)
    (U : Submodule k (Module.Dual k (CotangentSpace k H))) :
    Submodule k (Derivation k H (CounitAlgebra k H B)) :=
  Submodule.map₂ ((TensorProduct.mk k B _).compr₂
    ((tangentScalarExtensionEquiv (R := k) (A := H) (B := B)).toLinearMap.restrictScalars k)) V U

variable {V : Submodule k B} {U : Submodule k (Module.Dual k (CotangentSpace k H))}

/-- A submodule contains `V ⊗ U` exactly when it contains the tangent vectors `b ⊗ ξ` with
`b ∈ V` and `ξ ∈ U`. -/
theorem tangentTensor_le_iff {W : Submodule k (Derivation k H (CounitAlgebra k H B))} :
    tangentTensor V U ≤ W ↔ ∀ b ∈ V, ∀ ξ ∈ U, tangentScalarExtensionEquiv (b ⊗ₜ[k] ξ) ∈ W :=
  Submodule.map₂_le

/-- The tangent vector `b ⊗ ξ` lies in `V ⊗ U` for `b ∈ V` and `ξ ∈ U`. -/
theorem tangentScalarExtensionEquiv_tmul_mem_tangentTensor {b : B} (hb : b ∈ V)
    {ξ : Module.Dual k (CotangentSpace k H)} (hξ : ξ ∈ U) :
    tangentScalarExtensionEquiv (b ⊗ₜ[k] ξ) ∈ tangentTensor V U :=
  tangentTensor_le_iff.1 le_rfl b hb ξ hξ

/-- The submodule `V ⊗ U` increases with `V` and `U`. -/
@[gcongr]
theorem tangentTensor_mono {V' : Submodule k B}
    {U' : Submodule k (Module.Dual k (CotangentSpace k H))} (hV : V ≤ V') (hU : U ≤ U') :
    tangentTensor V U ≤ tangentTensor V' U' :=
  Submodule.map₂_le_map₂ hV hU

/-- The elements of `V ⊗ k ξ` are the tangent vectors `b ⊗ ξ` with `b ∈ V`. -/
theorem mem_tangentTensor_span_singleton {ξ : Module.Dual k (CotangentSpace k H)}
    {d : Derivation k H (CounitAlgebra k H B)} :
    d ∈ tangentTensor V (Submodule.span k {ξ}) ↔
      ∃ b ∈ V, tangentScalarExtensionEquiv (b ⊗ₜ[k] ξ) = d := by
  rw [tangentTensor, Submodule.map₂_span_singleton_eq_map_flip, Submodule.mem_map]
  simp

/-- A `k`-linear map of coefficients carrying `V` into `W` carries `V ⊗ U` into `W ⊗ U`. -/
theorem mapValueLinear_mem_tangentTensor {C : Type*} [CommRing C] [Algebra k C] {W : Submodule k C}
    {f : B →ₗ[k] C} (hf : V ≤ W.comap f) {d : Derivation k H (CounitAlgebra k H B)}
    (hd : d ∈ tangentTensor V U) : Derivation.mapValueLinear f d ∈ tangentTensor W U := by
  have h : tangentTensor V U ≤ (tangentTensor W U).comap (Derivation.mapValueLinear f) :=
    tangentTensor_le_iff.2 fun b hb ξ hξ ↦ by
      have hbξ : Derivation.mapValueLinear f (tangentScalarExtensionEquiv (b ⊗ₜ[k] ξ)) =
          tangentScalarExtensionEquiv (f b ⊗ₜ[k] ξ) :=
        Derivation.ext fun a ↦ (CounitAlgebra.algEquivSelf k H C).injective <| by
          rw [Derivation.algEquivSelf_mapValueLinear_apply,
            algEquivSelf_tangentScalarExtensionEquiv_tmul_apply,
            algEquivSelf_tangentScalarExtensionEquiv_tmul_apply, mul_comm, ← Algebra.smul_def,
            f.map_smul, Algebra.smul_def, mul_comm]
      rw [Submodule.mem_comap, hbξ]
      exact tangentScalarExtensionEquiv_tmul_mem_tangentTensor (Submodule.mem_comap.1 (hf hb)) hξ
  exact h hd

/-- The submodule `V ⊗ ⨆ U i` is the supremum of the submodules `V ⊗ U i`. -/
theorem tangentTensor_iSup {ι : Sort*} (V : Submodule k B)
    (U : ι → Submodule k (Module.Dual k (CotangentSpace k H))) :
    tangentTensor V (⨆ i, U i) = ⨆ i, tangentTensor V (U i) :=
  Submodule.map₂_iSup_right _ _ _

/-- **The tangent vectors with values in `V` are `V ⊗ 𝔤`.** -/
@[simp]
theorem tangentTensor_top (V : Submodule k B) : tangentTensor V ⊤ = tangentValuedIn k H V := by
  refine le_antisymm (tangentTensor_le_iff.2 fun b hb ξ _ h ↦ ?_) fun d hd ↦ ?_
  · rw [algEquivSelf_tangentScalarExtensionEquiv_tmul_apply, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ hb
  · -- `d` is a linear map from the cotangent space to `V`, a sum of tensors since the cotangent
    -- space is finite projective.
    obtain ⟨f, rfl⟩ := cotangentLinearEquiv.surjective d
    have hf (c : CotangentSpace k H) : f c ∈ V := by
      obtain ⟨h, rfl⟩ := cotangentMap_surjective k H c
      simpa using hd h
    obtain ⟨z, hz⟩ := (dualTensorHomEquiv k (CotangentSpace k H) V).surjective (f.codRestrict V hf)
    suffices h : ∀ z : Module.Dual k (CotangentSpace k H) ⊗[k] V,
        cotangentLinearEquiv (V.subtype ∘ₗ dualTensorHomEquiv k (CotangentSpace k H) V z) ∈
          tangentTensor V ⊤ by
      simpa only [hz, LinearMap.subtype_comp_codRestrict] using h z
    intro z
    induction z with
    | add x y hx hy => simpa only [map_add, LinearMap.comp_add] using add_mem hx hy
    | tmul ξ b =>
      convert tangentScalarExtensionEquiv_tmul_mem_tangentTensor b.property (U := ⊤) (ξ := ξ)
        Submodule.mem_top using 1
      rw [tangentScalarExtensionEquiv_eq_dualTensorHom, TensorProduct.comm_tmul]
      exact congrArg cotangentLinearEquiv (LinearMap.ext fun c ↦ by simp)

/-- **The tangent vectors in the image of a differential.** For a homomorphism `φ : H → H'` of
bialgebras, which gives `f : G' → G`, the tangent vectors in `V ⊗ df(𝔤')` are the images under the
differential `df` of the tangent vectors of `G'` with values in `V`. -/
theorem tangentTensor_range_dualCotangentMap {H' : Type*} [CommRing H'] [_root_.Bialgebra k H']
    [Module.Finite k (CotangentSpace k H')] [Module.Projective k (CotangentSpace k H')]
    (φ : H →ₐc[k] H') (V : Submodule k B) :
    tangentTensor V (LinearMap.range (dualCotangentMap φ)) =
      (tangentValuedIn k H' V).map ((derivationComp (B := B) φ).restrictScalars k) := by
  have h (b : B) (ξ : Module.Dual k (CotangentSpace k H')) :
      tangentScalarExtensionEquiv (b ⊗ₜ[k] dualCotangentMap φ ξ) =
        derivationComp (B := B) φ (tangentScalarExtensionEquiv (b ⊗ₜ[k] ξ)) := by
    rw [← tangentScalarExtensionEquiv_lTensor_dualCotangentMap, LinearMap.lTensor_tmul]
  rw [← tangentTensor_top]
  refine le_antisymm (tangentTensor_le_iff.2 ?_)
    (Submodule.map_le_iff_le_comap.2 <| tangentTensor_le_iff.2 fun b hb ξ _ ↦ ?_)
  · rintro b hb _ ⟨ξ, rfl⟩
    rw [h]
    exact Submodule.mem_map_of_mem
      (f := (derivationComp (B := B) φ).restrictScalars k)
      (tangentScalarExtensionEquiv_tmul_mem_tangentTensor hb Submodule.mem_top)
  · rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, ← h]
    exact tangentScalarExtensionEquiv_tmul_mem_tangentTensor hb (LinearMap.mem_range_self _ ξ)

/-- **Independence.** If `𝔤` is the internal direct sum of the submodules `U i`, then the submodules
`V i ⊗ U i` of `Lie(G)(B)` are independent, for all submodules `V i` of `B`. -/
theorem iSupIndep_tangentTensor {ι : Type*} [DecidableEq ι]
    {U : ι → Submodule k (Module.Dual k (CotangentSpace k H))} (hU : DirectSum.IsInternal U)
    (V : ι → Submodule k B) : iSupIndep fun i ↦ tangentTensor (V i) (U i) := by
  have h := (Submodule.iSupIndep_restrictScalars_iff k).2 <|
    (hU.baseChange (S := B)).submodule_iSupIndep.map_orderIso (Submodule.orderIsoMapComap
      (tangentScalarExtensionEquiv (R := k) (A := H) (B := B)))
  refine h.mono fun i ↦ tangentTensor_le_iff.2 fun b _ ξ hξ ↦ ?_
  simp only [Function.comp_apply, Submodule.restrictScalars_mem, Submodule.orderIsoMapComap_apply]
  exact Submodule.mem_map_of_mem (Submodule.tmul_mem_baseChange_of_mem b hξ)

end Tensor

end Bialgebra

end TauCeti
