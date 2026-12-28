/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Congruence
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.Module.Submodule.RestrictScalars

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
the tensors `b ⊗ ξ` with `b ∈ V` and `ξ ∈ U`. The tangent vectors with values in `V` are those of
`V ⊗ 𝔤` (`TauCeti.Bialgebra.tangentTensor_top`), and an internal direct sum decomposition of `𝔤`
gives independent submodules `V i ⊗ U i`, for any `V i`
(`TauCeti.Bialgebra.iSupIndep_tangentTensor`).

For a point `g` of `G(B)`, `TauCeti.Bialgebra.adTangentValuedIn g V` is the conjugate of the tangent
vectors with values in `V` by the adjoint action of `g`. If `g` comes from a point `p` of a
diagonalizable group `D(M)`, it is the sum of the submodules `p(α) V ⊗ 𝔤_α` over the weights `α` of
`D(M)` on `𝔤` (`TauCeti.Bialgebra.adTangentValuedIn_mapDomain_eq_iSup`).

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

variable {g : WithConv (H →ₐ[k] B)} {V W : Submodule k B}

/-- The tangent vector `Ad(g) d` lies in `Ad(g) Lie(G)(V)` exactly when `d` has values in `V`. -/
@[simp]
theorem adDerivation_mem_adTangentValuedIn_iff {d : Derivation k H (CounitAlgebra k H B)} :
    adDerivation B ((CounitAlgebra.pointsMulEquiv k H B).symm g) d ∈ adTangentValuedIn g V ↔
      d ∈ tangentValuedIn k H V := by
  rw [← adRepresentation_apply]
  exact ((adRepresentation B).apply_bijective _).1.mem_set_image

/-- A tangent vector `d` lies in `Ad(g) Lie(G)(V)` exactly when `Ad(g⁻¹) d` has values in `V`. -/
theorem mem_adTangentValuedIn_iff {d : Derivation k H (CounitAlgebra k H B)} :
    d ∈ adTangentValuedIn g V ↔
      adDerivation B ((CounitAlgebra.pointsMulEquiv k H B).symm g⁻¹) d ∈ tangentValuedIn k H V := by
  have h := (adRepresentation B).self_inv_apply ((CounitAlgebra.pointsMulEquiv k H B).symm g) d
  rw [adRepresentation_apply, adRepresentation_apply, ← map_inv] at h
  rw [← adDerivation_mem_adTangentValuedIn_iff (g := g), h]

/-- Conjugation by the identity does nothing. -/
@[simp]
theorem adTangentValuedIn_one (V : Submodule k B) :
    adTangentValuedIn (1 : WithConv (H →ₐ[k] B)) V = tangentValuedIn k H V := by
  ext d
  rw [adTangentValuedIn, map_one, map_one]
  exact ⟨fun ⟨_, hd, h⟩ ↦ h ▸ hd, fun hd ↦ ⟨d, hd, rfl⟩⟩

/-- Complementary submodules of the coefficients give complementary conjugates by a point. -/
theorem isCompl_adTangentValuedIn (g : WithConv (H →ₐ[k] B)) (h : IsCompl V W) :
    IsCompl (adTangentValuedIn g V) (adTangentValuedIn g W) :=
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

/-- The submodule `V ⊗ ⨆ U i` is the supremum of the submodules `V ⊗ U i`. -/
theorem tangentTensor_iSup {ι : Sort*} (V : Submodule k B)
    (U : ι → Submodule k (Module.Dual k (CotangentSpace k H))) :
    tangentTensor V (⨆ i, U i) = ⨆ i, tangentTensor V (U i) :=
  Submodule.map₂_iSup_right _ _ _

/-- **The tangent vectors with values in `V` are `V ⊗ 𝔤`.** -/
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
      rw [tangentScalarExtensionEquiv_eq_dualTensorHom]
      congr 1

/-- **Independence.** If `𝔤` is the internal direct sum of the submodules `U i`, then the submodules
`V i ⊗ U i` of `Lie(G)(B)` are independent, for all submodules `V i` of `B`. -/
theorem iSupIndep_tangentTensor {ι : Type*} [DecidableEq ι]
    {U : ι → Submodule k (Module.Dual k (CotangentSpace k H))} (hU : DirectSum.IsInternal U)
    (V : ι → Submodule k B) : iSupIndep fun i ↦ tangentTensor (V i) (U i) := by
  have h := (Submodule.iSupIndep_restrictScalars_iff k).2 <|
    (hU.baseChange (S := B)).submodule_iSupIndep.map_orderIso (Submodule.orderIsoMapComap
      (tangentScalarExtensionEquiv (R := k) (A := H) (B := B)))
  exact h.mono fun i ↦ tangentTensor_le_iff.2 fun b _ ξ hξ ↦
    Submodule.mem_map_of_mem (Submodule.tmul_mem_baseChange_of_mem b hξ)

end Tensor

section Weight

open Derivation

/-- **Weight decomposition of the conjugate by a point of `D(M)`.** For a homomorphism `D(M) → G`
presented by `π` and a point `p` of `D(M)` with values in `B`, the submodule `Ad(p) Lie(G)(V)` is
the sum of the submodules `p(α) V ⊗ 𝔤_α` over the characters `α`. -/
theorem adTangentValuedIn_mapDomain_eq_iSup {k H B M : Type*} [CommRing k] [CommRing H]
    [_root_.HopfAlgebra k H] [Module.Finite k (CotangentSpace k H)]
    [Module.Projective k (CotangentSpace k H)] [CommRing B] [Algebra k B] [CommGroup M]
    (π : H →ₐc[k] MonoidAlgebra k M) (p : WithConv (MonoidAlgebra k M →ₐ[k] B))
    (V : Submodule k B) :
    adTangentValuedIn (BialgHom.mapDomain π p) V = ⨆ α, tangentTensor
      (V.map (LinearMap.mulRight k (p.ofConv (MonoidAlgebra.single α 1))))
      (adjointWeightSpace π α) := by
  classical
  rw [adTangentValuedIn, ← tangentTensor_top,
    ← (isInternal_adjointWeightSpace π).submodule_iSup_eq_top, tangentTensor_iSup,
    Submodule.map_iSup]
  have h {α : M} (b : B) {ξ : Module.Dual k (CotangentSpace k H)}
      (hξ : ξ ∈ adjointWeightSpace π α) :
      (adRepresentation B ((CounitAlgebra.pointsMulEquiv k H B).symm
          (BialgHom.mapDomain π p))).restrictScalars k (tangentScalarExtensionEquiv (b ⊗ₜ[k] ξ)) =
        tangentScalarExtensionEquiv ((b * p.ofConv (MonoidAlgebra.single α 1)) ⊗ₜ[k] ξ) := by
    rw [LinearMap.restrictScalars_apply, adRepresentation_apply]
    exact adDerivation_tmul_of_mem_adjointWeightSpace π p b hξ
  refine iSup_congr fun α ↦ le_antisymm (Submodule.map_le_iff_le_comap.2 <|
    tangentTensor_le_iff.2 fun b hb ξ hξ ↦ ?_) (tangentTensor_le_iff.2 ?_)
  · rw [Submodule.mem_comap, h b hξ]
    exact tangentScalarExtensionEquiv_tmul_mem_tangentTensor (Submodule.mem_map_of_mem hb) hξ
  · rintro _ ⟨b, hb, rfl⟩ ξ hξ
    exact ⟨_, tangentScalarExtensionEquiv_tmul_mem_tangentTensor hb hξ, h b hξ⟩

end Weight

end Bialgebra

end TauCeti
