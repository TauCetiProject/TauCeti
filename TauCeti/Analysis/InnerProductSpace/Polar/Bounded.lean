/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Modulus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.InnerProductSpace.RelativeNormBound
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The polar decomposition of a bounded operator

Every bounded operator `T : E →L[𝕜] F` between Hilbert spaces over `RCLike 𝕜` factors as
`T = U |T|`, where `|T| = T.modulus` is its modulus and `U` is a partial isometry. The canonical
polar factor `T.polarFactor` is the continuous extension of the isometric rule `|T| x ↦ T x` from
the range of `|T|` to its closure, extended by zero on the orthogonal complement. It is the
canonical factor `T.factorThru T.modulus` of `T` through its modulus. No finite dimension is
assumed; for linear maps between finite-dimensional spaces the corresponding factor is
`LinearMap.polarFactor`.

The initial space of `U` is the closure of the range of `|T|`, which is `(ker T)ᗮ`, and its final
space is the closure of the range of `T`; its initial and final projections `U† U` and `U U†` are
the orthogonal projections onto these spaces. The polar factor is the unique bounded operator `V`
with `V |T| = T` that vanishes on `ker T`.

The adjoint of the polar factor inverts it on the modulus, `U† T = |T|`, and conjugates the two
moduli into each other, `|T†| = T U† = U |T| U†`. Consequently the polar factor of `T†` is `U†`,
and `T = |T†| U` is the left polar decomposition. When `T` is injective the polar factor is an
isometry, and when `|T|` is invertible it is `T |T|⁻¹`, so that it then depends continuously
on `T`.

## Main declarations

* `ContinuousLinearMap.polarFactor`: the canonical polar partial isometry of a bounded operator.
* `ContinuousLinearMap.polarFactor_comp_modulus`: the polar decomposition `U |T| = T`.
* `ContinuousLinearMap.isPartialIsometry_polarFactor`: `U` is a partial isometry.
* `ContinuousLinearMap.polarIsometry`: for injective `T`, `U` bundled as a linear isometry.
* `ContinuousLinearMap.polarFactorEquiv`: the restriction of `U` to a linear isometry equivalence
  from `(ker T)ᗮ` onto the closure of the range of `T`.
* `ContinuousLinearMap.polarIsometryEquiv`: for injective `T` with dense range, `U` bundled as a
  linear isometry equivalence with inverse `U†`.
* `ContinuousLinearMap.ker_polarFactor`, `ContinuousLinearMap.range_polarFactor`: `ker U = ker T`
  and the range of `U` is the closure of the range of `T`.
* `ContinuousLinearMap.adjoint_polarFactor_comp_polarFactor`,
  `ContinuousLinearMap.polarFactor_comp_adjoint_polarFactor`: the initial and final projections.
* `ContinuousLinearMap.one_sub_adjoint_polarFactor_comp_polarFactor`,
  `ContinuousLinearMap.one_sub_polarFactor_comp_adjoint_polarFactor`: the defects `1 - U† U` and
  `1 - U U†` are the orthogonal projections onto `ker T` and `ker T†`.
* `ContinuousLinearMap.adjoint_polarFactor_comp_polarFactor_of_injective`,
  `ContinuousLinearMap.polarFactor_comp_adjoint_polarFactor_of_denseRange`: `U` is an isometry
  when `T` is injective, and a coisometry when `T` has dense range.
* `ContinuousLinearMap.eq_polarFactor_iff`, `ContinuousLinearMap.eq_polarIsometryEquiv_iff`:
  uniqueness of the polar factor and of the associated isometry equivalence;
  `ContinuousLinearMap.eq_polarIsometryEquiv_symm_iff`: the inverse of the latter is the only
  isometry equivalence `e` for which `e T` is positive.
* `ContinuousLinearMap.polarFactor_unitary_conj`,
  `ContinuousLinearMap.commute_polarFactor_of_mem_unitary`: unitary conjugation and commutation for
  the polar factor of an endomorphism.
* `ContinuousLinearMap.polarFactor_comp_eq_comp_polarFactor_of_mem_unitary`: unitaries carrying
  `T` to `T'` carry the polar factor of `T` to that of `T'`.
* `ContinuousLinearMap.polarFactor_smul`: the polar factor of `c T` is `(c / ‖c‖) U`.
* `ContinuousLinearMap.modulus_adjoint`: `|T†| = T U†`.
* `ContinuousLinearMap.polarFactor_adjoint`: the polar factor of `T†` is `U†`.
* `ContinuousLinearMap.modulus_adjoint_comp_polarFactor`: the left polar decomposition
  `|T†| U = T`.
* `ContinuousLinearMap.polarFactor_eq_comp_inverse`: `U = T |T|⁻¹` when `|T|` is invertible.
* `ContinuousLinearMap.IsInvertible.isInvertible_smul_add_smul_polarFactor`: for invertible `T`
  and `c > 0`, the operators `(1 - τ) T + τ c U`, `0 ≤ τ ≤ 1`, are invertible.
* `ContinuousLinearMap.norm_sub_polarFactor_le`: `‖T - U‖ ≤ ‖|T| - 1‖` for an endomorphism `T`.
* `ContinuousLinearMap.norm_inner_le_mul_re_inner_modulus`: a bound for the coefficient
  `⟪T x, S x⟫` when `U† S` commutes with `|T|`.
* `ContinuousLinearMap.continuousOn_polarFactor`: `U` depends continuously on `T` where `|T|` is
  invertible.
* `ContinuousLinearEquiv.polarIsometryEquiv_symm_apply`: for an invertible operator `e`, the inverse
  of the polar isometry is `|e| e⁻¹`.

## References

* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer (1990), §VIII.3.
* M. Reed, B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  ed., Academic Press (1980), Theorem VI.10.
-/

public section

noncomputable section

open scoped InnerProduct

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The **polar factor** of a bounded operator `T`: the canonical polar partial isometry, which
sends `|T| x` to `T x` and vanishes on `ker T`. It is the canonical factor of `T` through its
modulus. -/
def polarFactor (T : E →L[𝕜] F) : E →L[𝕜] F :=
  T.factorThru T.modulus

variable (T : E →L[𝕜] F)

/-- The polar factor is the canonical factor of `T` through its modulus. -/
theorem polarFactor_eq_factorThru : T.polarFactor = T.factorThru T.modulus :=
  (rfl)

/-- The polar factor carries the modulus of a vector to its image under `T`:
`U (|T| x) = T x`. -/
@[simp]
theorem polarFactor_modulus_apply (x : E) : T.polarFactor (T.modulus x) = T x :=
  factorThru_apply_apply ⟨1, fun x ↦ by rw [one_mul, norm_modulus_apply]⟩ x

/-- **Polar decomposition** of a bounded operator: `U |T| = T`. -/
@[simp]
theorem polarFactor_comp_modulus : T.polarFactor ∘L T.modulus = T :=
  ext T.polarFactor_modulus_apply

/-- The polar factor vanishes on the kernel of `T`. -/
@[simp]
theorem polarFactor_apply_of_mem_ker {x : E} (hx : x ∈ T.ker) : T.polarFactor x = 0 :=
  factorThru_apply_of_mem_orthogonal (by rwa [orthogonal_range_modulus])

/-- The polar factor has the same kernel as `T`. -/
@[simp]
theorem ker_polarFactor : T.polarFactor.ker = T.ker :=
  ker_factorThru_of_isStarNormal (fun x ↦ (T.norm_modulus_apply x).symm)
    T.isSelfAdjoint_modulus.isStarNormal

/-- The polar factor preserves norms on its initial space `(ker T)ᗮ`. -/
theorem norm_polarFactor_apply {x : E} (hx : x ∈ T.kerᗮ) : ‖T.polarFactor x‖ = ‖x‖ :=
  norm_factorThru_apply (fun x ↦ (T.norm_modulus_apply x).symm)
    (T.topologicalClosure_range_modulus ▸ hx)

/-- The polar factor of an injective operator is an isometry. -/
theorem norm_polarFactor_apply_of_injective (hT : Function.Injective T) (x : E) :
    ‖T.polarFactor x‖ = ‖x‖ :=
  T.norm_polarFactor_apply <| by
    rw [LinearMap.ker_eq_bot.2 (by exact hT), Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top

/-- The polar factor of an injective operator, bundled as a linear isometry. This is the
bounded-operator counterpart of `LinearMap.polarIsometry`. -/
def polarIsometry (hT : Function.Injective T) : E →ₗᵢ[𝕜] F where
  toLinearMap := T.polarFactor.toLinearMap
  norm_map' := T.norm_polarFactor_apply_of_injective hT

@[simp]
theorem polarIsometry_toLinearMap (hT : Function.Injective T) :
    (T.polarIsometry hT).toLinearMap = T.polarFactor.toLinearMap :=
  (rfl)

@[simp]
theorem coe_polarIsometry (hT : Function.Injective T) :
    ⇑(T.polarIsometry hT) = T.polarFactor :=
  (rfl)

/-- The polar factor is a partial isometry. -/
@[simp]
theorem isPartialIsometry_polarFactor : T.polarFactor.IsPartialIsometry :=
  isPartialIsometry_factorThru (fun x ↦ (T.norm_modulus_apply x).symm)

/-- The initial projection `U† U` of the polar factor is the orthogonal projection onto
`(ker T)ᗮ`. -/
theorem adjoint_polarFactor_comp_polarFactor :
    T.polarFactor† ∘L T.polarFactor = T.kerᗮ.starProjection :=
  adjoint_factorThru_comp_factorThru_of_isStarNormal (fun x ↦ (T.norm_modulus_apply x).symm)
    T.isSelfAdjoint_modulus.isStarNormal

/-- The initial defect `1 - U† U` of the polar factor is the orthogonal projection onto `ker T`. -/
theorem one_sub_adjoint_polarFactor_comp_polarFactor :
    1 - T.polarFactor† ∘L T.polarFactor = T.ker.starProjection := by
  rw [adjoint_polarFactor_comp_polarFactor, Submodule.starProjection_orthogonal', sub_sub_cancel]

/-- The range of the polar factor is the closure of the range of `T`. -/
@[simp]
theorem range_polarFactor : T.polarFactor.range = T.range.topologicalClosure :=
  range_factorThru (fun x ↦ (T.norm_modulus_apply x).symm)

/-- The final projection `U U†` of the polar factor is the orthogonal projection onto the closure
of the range of `T`. -/
theorem polarFactor_comp_adjoint_polarFactor :
    T.polarFactor ∘L T.polarFactor† = T.range.topologicalClosure.starProjection :=
  factorThru_comp_adjoint_factorThru (fun x ↦ (T.norm_modulus_apply x).symm)

/-- The initial projection `star U * U` of the polar factor of an endomorphism is the orthogonal
projection onto `(ker T)ᗮ`. -/
theorem star_polarFactor_mul_polarFactor (T : E →L[𝕜] E) :
    star T.polarFactor * T.polarFactor = T.kerᗮ.starProjection := by
  rw [star_eq_adjoint, mul_def, adjoint_polarFactor_comp_polarFactor]

/-- The final projection `U * star U` of the polar factor of an endomorphism is the orthogonal
projection onto the closure of the range of `T`. -/
theorem polarFactor_mul_star_polarFactor (T : E →L[𝕜] E) :
    T.polarFactor * star T.polarFactor = T.range.topologicalClosure.starProjection := by
  rw [star_eq_adjoint, mul_def, polarFactor_comp_adjoint_polarFactor]

variable {T} in
/-- The polar factor of an injective operator is an isometry: `U† U = 1`. -/
theorem adjoint_polarFactor_comp_polarFactor_of_injective (hT : Function.Injective T) :
    T.polarFactor† ∘L T.polarFactor = 1 := by
  simp [adjoint_polarFactor_comp_polarFactor, LinearMap.ker_eq_bot.2 hT,
    Submodule.starProjection_top']

variable {T} in
/-- The polar factor of an operator with dense range is a coisometry: `U U† = 1`. -/
theorem polarFactor_comp_adjoint_polarFactor_of_denseRange (hT : DenseRange T) :
    T.polarFactor ∘L T.polarFactor† = 1 := by
  have h : (T.range : Submodule 𝕜 F).topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp (by rw [LinearMap.coe_range]; exact hT)
  simp [polarFactor_comp_adjoint_polarFactor, h, Submodule.starProjection_top']

/-- The polar factor identifies the orthogonal complement of the kernel with the closure
of the range, even when the operator is neither injective nor of dense range. -/
def polarFactorEquiv : T.kerᗮ ≃ₗᵢ[𝕜] T.range.topologicalClosure :=
  let i : T.kerᗮ →ₗᵢ[𝕜] F :=
    ⟨T.polarFactor.toLinearMap.domRestrict T.kerᗮ, fun x ↦ by
      rw [LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe, ← Submodule.norm_coe x]
      exact T.norm_polarFactor_apply x.property⟩
  have h : i.toLinearMap.range = T.range.topologicalClosure := by
    rw [← T.range_polarFactor]
    simp only [i, LinearMap.range_domRestrict, Submodule.map_eq_range_iff, ker_polarFactor]
    exact T.ker.isCompl_orthogonal.symm.codisjoint
  i.equivRange.trans (LinearIsometryEquiv.ofEq _ _ h)

/-- On the initial space the restricted equivalence acts by the polar factor. -/
@[simp]
theorem coe_polarFactorEquiv_apply (x : T.kerᗮ) :
    (T.polarFactorEquiv x : F) = T.polarFactor x := by
  simp only [polarFactorEquiv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.coe_ofEq_apply]
  rw [LinearIsometry.equivRange_apply_coe]
  simp only [LinearIsometry.coe_mk, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe]

/-- On the final space the inverse acts by the adjoint of the polar factor. -/
@[simp]
theorem coe_polarFactorEquiv_symm_apply (y : T.range.topologicalClosure) :
    (T.polarFactorEquiv.symm y : E) = (T.polarFactor†) y := by
  obtain ⟨x, rfl⟩ := T.polarFactorEquiv.surjective y
  rw [LinearIsometryEquiv.symm_apply_apply, coe_polarFactorEquiv_apply]
  exact (T.isPartialIsometry_polarFactor.adjoint_apply_apply
    (by rw [ker_polarFactor]; exact x.property)).symm

/-- The polar factor of an injective operator with dense range, bundled as a linear
isometry equivalence. Its inverse is the adjoint of the polar factor. -/
def polarIsometryEquiv (hi : Function.Injective T) (hd : DenseRange T) : E ≃ₗᵢ[𝕜] F :=
  let e := LinearIsometryEquiv.ofTop _ T.kerᗮ (by
    rw [LinearMap.ker_eq_bot.2 hi, Submodule.bot_orthogonal_eq_top])
  let f := LinearIsometryEquiv.ofTop _ T.range.topologicalClosure
    (Submodule.dense_iff_topologicalClosure_eq_top.mp (by rw [LinearMap.coe_range]; exact hd))
  (e.symm.trans T.polarFactorEquiv).trans f

-- Keep the casts explicit so that simp can cancel inverse pairs and simplify norms before
-- forgetting the equivalence or its isometry structure.
/-- The polar isometry equivalence acts by the polar factor. -/
theorem coe_polarIsometryEquiv (hi : Function.Injective T) (hd : DenseRange T) :
    ⇑(T.polarIsometryEquiv hi hd) = T.polarFactor := by
  funext x
  simp [polarIsometryEquiv]

/-- Forgetting surjectivity gives the polar isometry. -/
theorem polarIsometryEquiv_toLinearIsometry (hi : Function.Injective T) (hd : DenseRange T) :
    (T.polarIsometryEquiv hi hd).toLinearIsometry = T.polarIsometry hi := by
  ext x
  rw [LinearIsometryEquiv.coe_toLinearIsometry, coe_polarIsometryEquiv, coe_polarIsometry]

/-- As a bounded operator, the polar isometry equivalence is the polar factor. -/
theorem polarIsometryEquiv_toContinuousLinearMap (hi : Function.Injective T) (hd : DenseRange T) :
    (T.polarIsometryEquiv hi hd : E →L[𝕜] F) = T.polarFactor := by
  ext x
  rw [LinearIsometryEquiv.coe_coe'', coe_polarIsometryEquiv]

/-- The inverse equivalence, as a bounded operator, is the adjoint of the polar factor. -/
theorem polarIsometryEquiv_symm_toContinuousLinearMap (hi : Function.Injective T)
    (hd : DenseRange T) :
    ((T.polarIsometryEquiv hi hd).symm : F →L[𝕜] E) = T.polarFactor† := by
  rw [← LinearIsometryEquiv.adjoint_eq_symm, polarIsometryEquiv_toContinuousLinearMap]

/-- The inverse polar isometry acts by the adjoint of the polar factor. -/
theorem coe_polarIsometryEquiv_symm (hi : Function.Injective T) (hd : DenseRange T) :
    ⇑(T.polarIsometryEquiv hi hd).symm = T.polarFactor† := by
  rw [← LinearIsometryEquiv.coe_coe'', polarIsometryEquiv_symm_toContinuousLinearMap]

variable {T} in
/-- **Uniqueness of the polar factor.** A bounded operator `V` with `V |T| = T` that vanishes on
`ker T` is the polar factor of `T`. It is not assumed to be a partial isometry. -/
theorem eq_polarFactor {V : E →L[𝕜] F} (hV : V ∘L T.modulus = T) (hV₀ : ∀ x ∈ T.ker, V x = 0) :
    V = T.polarFactor :=
  eq_factorThru_of_isStarNormal T.isSelfAdjoint_modulus.isStarNormal hV hV₀

/-- A bounded operator is the polar factor of `T` exactly when it factors `T` through its modulus
and vanishes on `ker T`. -/
theorem eq_polarFactor_iff {V : E →L[𝕜] F} :
    V = T.polarFactor ↔ V ∘L T.modulus = T ∧ ∀ x ∈ T.ker, V x = 0 := by
  refine ⟨?_, fun ⟨hV, hV₀⟩ ↦ eq_polarFactor hV hV₀⟩
  rintro rfl
  exact ⟨T.polarFactor_comp_modulus, fun _ ↦ T.polarFactor_apply_of_mem_ker⟩

/-- For an injective operator with dense range, the modulus identity alone characterizes
the polar isometry equivalence. -/
theorem eq_polarIsometryEquiv_iff (hi : Function.Injective T) (hd : DenseRange T)
    {e : E ≃ₗᵢ[𝕜] F} :
    e = T.polarIsometryEquiv hi hd ↔ (e : E →L[𝕜] F) ∘L T.modulus = T := by
  constructor
  · rintro rfl
    rw [polarIsometryEquiv_toContinuousLinearMap, polarFactor_comp_modulus]
  · intro h
    have he := eq_polarFactor h (by simp [LinearMap.ker_eq_bot.2 hi])
    ext x
    rw [coe_polarIsometryEquiv, ← he, LinearIsometryEquiv.coe_coe'']

/-- The polar factor is natural under linear isometric equivalences of the source and target:
the polar factor of `e₁ T e₂⁻¹` is `e₁ U e₂⁻¹`. In particular the polar factor commutes with
conjugation by a linear isometric equivalence. -/
theorem polarFactor_conj {E' F' : Type*} [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
    [CompleteSpace E'] [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
    (e₁ : F ≃ₗᵢ[𝕜] F') (e₂ : E ≃ₗᵢ[𝕜] E') (T : E →L[𝕜] F) :
    ((e₁ : F →L[𝕜] F') ∘L T ∘L (e₂.symm : E' →L[𝕜] E)).polarFactor =
      (e₁ : F →L[𝕜] F') ∘L T.polarFactor ∘L (e₂.symm : E' →L[𝕜] E) := by
  refine (eq_polarFactor ?_ fun x hx ↦ ?_).symm
  · rw [modulus_conj]
    ext x
    simp
  · simp only [LinearMap.mem_ker, coe_coe, comp_apply] at hx ⊢
    rw [T.polarFactor_apply_of_mem_ker (LinearMap.mem_ker.2 ((e₁ : F →L[𝕜] F').map_eq_zero_iff
      e₁.injective |>.1 hx)), map_zero]

/-- Precomposing with a linear isometric equivalence precomposes the polar factor: the polar
factor of `T e` is `U e`. -/
@[simp]
theorem polarFactor_comp_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] [CompleteSpace E'] (e : E' ≃ₗᵢ[𝕜] E) :
    (T ∘L (e : E' →L[𝕜] E)).polarFactor = T.polarFactor ∘L (e : E' →L[𝕜] E) := by
  simpa using polarFactor_conj (LinearIsometryEquiv.refl 𝕜 F) e.symm T

/-- Conjugating an endomorphism by a unitary conjugates its polar factor by the same unitary. -/
theorem polarFactor_unitary_conj {u : E →L[𝕜] E} (hu : u ∈ unitary (E →L[𝕜] E))
    (T : E →L[𝕜] E) :
    (u * T * star u).polarFactor = u * T.polarFactor * star u := by
  let e : E ≃ₗᵢ[𝕜] E := Unitary.linearIsometryEquiv ⟨u, hu⟩
  have he : (e : E →L[𝕜] E) = u := Unitary.coe_linearIsometryEquiv_apply ⟨u, hu⟩
  have he_symm : (e.symm : E →L[𝕜] E) = star u := by
    rw [← e.adjoint_eq_symm, he, star_eq_adjoint]
  simpa only [he, he_symm, mul_def, comp_assoc] using polarFactor_conj e e T

/-- A unitary endomorphism commuting with `T` also commutes with its polar factor. -/
theorem commute_polarFactor_of_mem_unitary {u T : E →L[𝕜] E} (hu : u ∈ unitary (E →L[𝕜] E))
    (h : Commute u T) : Commute u T.polarFactor := by
  rw [commute_unitary_iff_star_right_conjugate hu, ← polarFactor_unitary_conj hu T,
    (commute_unitary_iff_star_right_conjugate hu).1 h]

/-- **Polar factors of intertwined operators.** If unitaries `u` of `E` and `v` of `F` carry `T`
to `T'`, `T' ∘ u = v ∘ T`, then they carry the polar factor of `T` to that of `T'`. -/
theorem polarFactor_comp_eq_comp_polarFactor_of_mem_unitary {T T' : E →L[𝕜] F}
    {u : E →L[𝕜] E} {v : F →L[𝕜] F} (hu : u ∈ unitary (E →L[𝕜] E))
    (hv : v ∈ unitary (F →L[𝕜] F)) (h : T' ∘L u = v ∘L T) :
    T'.polarFactor ∘L u = v ∘L T.polarFactor := by
  let e₁ : F ≃ₗᵢ[𝕜] F := Unitary.linearIsometryEquiv ⟨v, hv⟩
  let e₂ : E ≃ₗᵢ[𝕜] E := Unitary.linearIsometryEquiv ⟨u, hu⟩
  have he₁ : (e₁ : F →L[𝕜] F) = v := Unitary.coe_linearIsometryEquiv_apply ⟨v, hv⟩
  have he₂ : (e₂ : E →L[𝕜] E) = u := Unitary.coe_linearIsometryEquiv_apply ⟨u, hu⟩
  have hT' : T' = (e₁ : F →L[𝕜] F) ∘L T ∘L (e₂.symm : E →L[𝕜] E) := by
    ext x
    simpa [← he₁, ← he₂] using congr($h (e₂.symm x))
  rw [hT', polarFactor_conj, ← he₁, ← he₂]
  ext x
  simp

/-- The polar factor of the zero operator is zero. -/
@[simp]
theorem polarFactor_zero : (0 : E →L[𝕜] F).polarFactor = 0 :=
  (eq_polarFactor (by simp) fun _ _ ↦ rfl).symm

/-- The polar factor of the identity is the identity. -/
@[simp]
theorem polarFactor_one : (1 : E →L[𝕜] E).polarFactor = 1 :=
  (eq_polarFactor (by rw [isPositive_one.modulus_eq, ← mul_def, mul_one]) fun x hx ↦ by
    simpa using hx).symm

/-- Scaling an operator by `c` scales its polar factor by the phase `c / ‖c‖`, which is `0` when
`c = 0`. -/
@[simp]
theorem polarFactor_smul (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).polarFactor = (c / ‖c‖ : 𝕜) • T.polarFactor := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine (eq_polarFactor ?_ fun x hx ↦ ?_).symm
  · rw [modulus_smul, smul_comp, comp_smul, polarFactor_comp_modulus, smul_smul,
      div_mul_cancel₀ _ (by simpa using hc)]
  · have hx' : x ∈ T.ker := by simpa [hc] using hx
    simp [polarFactor_apply_of_mem_ker _ hx']

/-! ### The adjoint of the polar factor -/

/-- The adjoint of the polar factor carries the image of a vector back to its modulus:
`U† (T x) = |T| x`. -/
@[simp]
theorem adjoint_polarFactor_apply_apply (x : E) : (T.polarFactor†) (T x) = T.modulus x :=
  congr($(adjoint_factorThru_comp (fun x ↦ (T.norm_modulus_apply x).symm)) x)

/-- The adjoint of the polar factor carries `T` back to its modulus: `U† T = |T|`. -/
@[simp]
theorem adjoint_polarFactor_comp : T.polarFactor† ∘L T = T.modulus :=
  ext T.adjoint_polarFactor_apply_apply

/-- **Uniqueness of the inverse polar isometry.** For an injective operator `T` with dense range,
the inverse of its polar isometry equivalence is the only linear isometric equivalence `e` for
which `e T` is a positive operator. -/
theorem eq_polarIsometryEquiv_symm_iff (hi : Function.Injective T) (hd : DenseRange T)
    {e : F ≃ₗᵢ[𝕜] E} :
    e = (T.polarIsometryEquiv hi hd).symm ↔ ((e : F →L[𝕜] E) ∘L T).IsPositive := by
  constructor
  · rintro rfl
    rw [polarIsometryEquiv_symm_toContinuousLinearMap, adjoint_polarFactor_comp]
    exact T.isPositive_modulus
  · intro he
    -- `e T` is a positive square root of `T† T`, hence the modulus of `T`.
    have h : (e : F →L[𝕜] E) ∘L T = T.modulus := by
      have hn := (adjoint_comp_self_eq_adjoint_comp_self_iff
        (A := (e : F →L[𝕜] E) ∘L T) (T := T)).2 fun x ↦ e.norm_map (T x)
      rw [he.isSelfAdjoint.adjoint_eq] at hn
      exact eq_modulus_iff.2 ⟨he, hn⟩
    have hs : e.symm = T.polarIsometryEquiv hi hd := (T.eq_polarIsometryEquiv_iff hi hd).2 <| by
      rw [← h]
      exact ext fun x ↦ e.symm_apply_apply (T x)
    rw [← hs, LinearIsometryEquiv.symm_symm]

/-- The adjoint of the polar decomposition: `|T| U† = T†`. -/
@[simp]
theorem modulus_comp_adjoint_polarFactor : T.modulus ∘L T.polarFactor† = T† := by
  conv_rhs => rw [← T.polarFactor_comp_modulus]
  rw [adjoint_comp, adjoint_modulus]

/-- The adjoint of the polar decomposition, applied to a vector: `|T| (U† y) = T† y`. -/
@[simp]
theorem modulus_apply_adjoint_polarFactor_apply (y : F) :
    T.modulus ((T.polarFactor†) y) = (T†) y :=
  congr($(T.modulus_comp_adjoint_polarFactor) y)

/-- The modulus of the adjoint is `T` composed with the adjoint of its polar factor:
`|T†| = T U†`, equivalently `|T†| = U |T| U†`. -/
theorem modulus_adjoint : (T†).modulus = T ∘L T.polarFactor† := by
  refine (eq_modulus_iff.2 ⟨?_, ?_⟩).symm
  · have h : T ∘L T.polarFactor† = T.polarFactor ∘L T.modulus ∘L T.polarFactor† := by
      rw [← comp_assoc, polarFactor_comp_modulus]
    rw [h]
    exact T.isPositive_modulus.conj_adjoint T.polarFactor
  · rw [adjoint_adjoint, comp_assoc, ← comp_assoc (T.polarFactor†), adjoint_polarFactor_comp,
      modulus_comp_adjoint_polarFactor]

/-- The polar factor of the adjoint is the adjoint of the polar factor. -/
@[simp]
theorem polarFactor_adjoint : (T†).polarFactor = T.polarFactor† := by
  refine (eq_polarFactor ?_ fun y hy ↦ ?_).symm
  · rw [modulus_adjoint, ← comp_assoc, adjoint_polarFactor_comp, modulus_comp_adjoint_polarFactor]
  · -- `ker U† = (range U)ᗮ = (closure (range T))ᗮ = (range T)ᗮ = ker T†`.
    have hy' : y ∈ (T.polarFactor†).ker := by
      rwa [← orthogonal_range, range_polarFactor, Submodule.orthogonal_closure, orthogonal_range]
    exact hy'

/-- The final defect `1 - U U†` of the polar factor is the orthogonal projection onto `ker T†`. -/
theorem one_sub_polarFactor_comp_adjoint_polarFactor :
    1 - T.polarFactor ∘L T.polarFactor† = (T†).ker.starProjection := by
  simpa using (T†).one_sub_adjoint_polarFactor_comp_polarFactor

/-- **Left polar decomposition:** `|T†| U = T`. -/
@[simp]
theorem modulus_adjoint_comp_polarFactor : (T†).modulus ∘L T.polarFactor = T := by
  have h := congrArg adjoint (T†).polarFactor_comp_modulus
  rwa [polarFactor_adjoint, adjoint_comp, adjoint_adjoint, adjoint_adjoint, adjoint_modulus] at h

/-- The left polar decomposition, applied to a vector: `|T†| (U x) = T x`. -/
@[simp]
theorem modulus_adjoint_apply_polarFactor_apply (x : E) :
    (T†).modulus (T.polarFactor x) = T x :=
  congr($(T.modulus_adjoint_comp_polarFactor) x)

/-! ### Self-adjoint operators -/

section SelfAdjoint

variable {A : E →L[𝕜] E}

/-- The polar factor of a self-adjoint operator is self-adjoint. -/
theorem _root_.IsSelfAdjoint.polarFactor (h : IsSelfAdjoint A) :
    IsSelfAdjoint A.polarFactor := by
  rw [isSelfAdjoint_iff', ← polarFactor_adjoint, h.adjoint_eq]

/-- The polar factor of an injective self-adjoint operator is an involution. -/
theorem _root_.IsSelfAdjoint.involutive_polarFactor (h : IsSelfAdjoint A)
    (hi : Function.Injective A) :
    Function.Involutive A.polarFactor := by
  have e := adjoint_polarFactor_comp_polarFactor_of_injective hi
  rw [h.polarFactor.adjoint_eq] at e
  intro x
  simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun e x

end SelfAdjoint

/-! ### Comparison with the modulus -/

/-- If the modulus of `T` is invertible, the polar factor is `T |T|⁻¹`. -/
theorem polarFactor_eq_comp_inverse (hT : IsUnit T.modulus) :
    T.polarFactor = T ∘L Ring.inverse T.modulus :=
  factorThru_eq_comp_inverse hT

/-- The polar factor of an invertible operator is invertible. -/
@[simp]
theorem isUnit_polarFactor (T : E →L[𝕜] E) (hT : IsUnit T) : IsUnit T.polarFactor := by
  have hP := (isStrictlyPositive_modulus_of_isInvertible (isInvertible_iff_isUnit.mpr hT)).isUnit
  exact hP.mul_right_iff.mp (by simpa only [mul_def, polarFactor_comp_modulus] using hT)

/-- **The straight line from an invertible operator to a multiple of its polar factor.** For an
invertible operator `T : E →L[ℂ] F` with polar factor `U` and `c > 0`, every operator
`(1 - τ) T + τ c U` with `0 ≤ τ ≤ 1` is invertible: it is `U ((1 - τ) |T| + τ c)`, where `U` is
unitary and the second factor is strictly positive. -/
theorem IsInvertible.isInvertible_smul_add_smul_polarFactor {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {T : E →L[ℂ] F} (hT : T.IsInvertible) {c : ℝ} (hc : 0 < c) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (((1 - τ : ℝ) : ℂ) • T + ((τ * c : ℝ) : ℂ) • T.polarFactor).IsInvertible := by
  have hU : T.polarFactor.IsInvertible := IsInvertible.of_inverse
    (polarFactor_comp_adjoint_polarFactor_of_denseRange hT.surjective.denseRange)
    (adjoint_polarFactor_comp_polarFactor_of_injective hT.injective)
  -- The positive factor `(1 - τ) |T| + τ c` is strictly positive.
  have hP : IsStrictlyPositive ((1 - τ) • T.modulus + (τ * c) • (1 : E →L[ℂ] E)) := by
    rcases hτ.2.lt_or_eq with hτ1 | rfl
    · exact _root_.IsStrictlyPositive.add_nonneg
        ((isStrictlyPositive_modulus_of_isInvertible hT).smul (sub_pos.mpr hτ1))
        (smul_nonneg (mul_nonneg hτ.1 hc.le) zero_le_one)
    · simpa using isStrictlyPositive_one.smul hc
  have hdecomp : ((1 - τ : ℝ) : ℂ) • T + ((τ * c : ℝ) : ℂ) • T.polarFactor =
      T.polarFactor ∘L ((1 - τ) • T.modulus + (τ * c) • (1 : E →L[ℂ] E)) := by
    ext x
    simp [← Complex.coe_smul]
  rw [hdecomp]
  exact hU.comp (isInvertible_iff_isUnit.mpr hP.isUnit)

/-- The polar factor `U` of an endomorphism `T` satisfies `‖T - U‖ ≤ ‖|T| - 1‖`. -/
theorem norm_sub_polarFactor_le (T : E →L[𝕜] E) : ‖T - T.polarFactor‖ ≤ ‖T.modulus - 1‖ :=
  norm_sub_factorThru_le fun x ↦ (T.norm_modulus_apply x).ge

section Coefficient

open scoped InnerProductSpace
attribute [local instance] realAlgebra realIsScalarTower

/-- If `U† S` commutes with `|T|`, where `U` is the polar factor of `T`, then the diagonal
coefficient of `|T|` controls the mixed coefficient of `T` and `S`. This is the estimate used
in the separation argument of Rieffel and van Daele, *A bounded operator approach to
Tomita–Takesaki theory* (1977), Lemma 4.3. -/
theorem norm_inner_le_mul_re_inner_modulus (S : E →L[𝕜] F) (x : E)
    (h : Commute T.modulus (T.polarFactor† ∘L S)) :
    ‖⟪T x, S x⟫_𝕜‖ ≤ ‖S‖ * RCLike.re ⟪T.modulus x, x⟫_𝕜 := by
  let b := CFC.sqrt T.modulus
  have hb : b† = b := (CFC.sqrt_nonneg T.modulus).isSelfAdjoint.adjoint_eq
  have hbb : b (b x) = T.modulus x :=
    DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self T.modulus T.modulus_nonneg) x
  have e : b ((T.polarFactor†) (S x)) = (T.polarFactor†) (S (b x)) :=
    DFunLike.congr_fun h.cfcSqrt.eq x
  have eq : ⟪T x, S x⟫_𝕜 = ⟪b x, (T.polarFactor†) (S (b x))⟫_𝕜 := by
    rw [← T.polarFactor_modulus_apply x, ← hbb, ← adjoint_inner_right,
      ← adjoint_inner_right b, hb, e]
  have hnorm : ‖(T.polarFactor†) (S (b x))‖ ≤ ‖S‖ * ‖b x‖ := by
    rw [← polarFactor_adjoint]
    exact ((T†).isPartialIsometry_polarFactor.norm_apply_le _).trans (S.le_opNorm _)
  rw [← hbb, ← adjoint_inner_right b, hb, inner_self_eq_norm_sq, eq]
  rw [norm_inner_symm]
  exact TauCeti.norm_inner_le_mul_norm_sq_of_norm_le hnorm

end Coefficient

section Continuity

/-- The polar factor of an operator between Hilbert spaces depends continuously on the operator, in
operator norm, wherever the modulus is invertible: there it is `T |T|⁻¹`. -/
theorem continuousOn_polarFactor :
    ContinuousOn (polarFactor : (E →L[𝕜] F) → E →L[𝕜] F) {T | IsUnit T.modulus} := by
  have hinv : ContinuousOn (fun T : E →L[𝕜] F ↦ Ring.inverse T.modulus) {T | IsUnit T.modulus} :=
    fun T hT ↦ by
      obtain ⟨u, hu⟩ := id hT
      exact ((hu ▸ NormedRing.inverse_continuousAt u).comp
        continuous_modulus.continuousAt).continuousWithinAt
  exact (continuousOn_id.clm_comp hinv).congr fun T hT ↦ polarFactor_eq_comp_inverse T hT

end Continuity

end ContinuousLinearMap

namespace ContinuousLinearEquiv

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The inverse of the polar isometry of an invertible operator `e` is `|e| e⁻¹`. -/
theorem polarIsometryEquiv_symm_apply (e : E ≃L[𝕜] F)
    (hi : Function.Injective (e : E →L[𝕜] F)) (hd : DenseRange (e : E →L[𝕜] F)) (y : F) :
    ((e : E →L[𝕜] F).polarIsometryEquiv hi hd).symm y =
      (e : E →L[𝕜] F).modulus (e.symm y) := by
  rw [ContinuousLinearMap.coe_polarIsometryEquiv_symm,
    ← ContinuousLinearMap.adjoint_polarFactor_apply_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

end ContinuousLinearEquiv
