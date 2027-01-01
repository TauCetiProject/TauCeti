/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Trace.GNS.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertAlgebra
import TauCeti.Analysis.CStarAlgebra.Trace.GNS.LowerSemicontinuous
import TauCeti.Analysis.InnerProductSpace.Isometry

/-!
# The Hilbert algebra of a lower semicontinuous trace

Let `τ` be a lower semicontinuous trace on a C⋆-algebra `B` (`TauCeti.IsTrace`), with GNS map
`Λ_τ : 𝔫_τ → H_τ` and left representation `π_τ`. Dixmier's Hilbert algebra of `τ` is the quotient
`𝔄_τ` of the `⋆`-algebra `𝔫_τ` by the null space `N_τ = {x ∈ 𝔫_τ : τ(x⋆x) = 0}` of `Λ_τ`, with the
inner product `⟪x, y⟫ = τ(x⋆y)`. We realize it as the algebra of operators `π_τ(𝔫_τ)`
(`TauCeti.IsTrace.gnsSubalgebra`): for `x ∈ 𝔫_τ`, `π_τ(x) = 0` iff `Λ_τ(x) = 0`
(`TauCeti.IsTrace.gnsNonUnitalStarAlgHom_eq_zero_iff`), so `π_τ(x) ↦ Λ_τ(x)` is a well-defined
injective linear map `𝔄_τ → H_τ` (`TauCeti.IsTrace.gnsVector`), and it makes `𝔄_τ` a Hilbert algebra
(`TauCeti.IsTrace.isHilbertAlgebra_gnsVector`; Dixmier 1963, Lemme 5, pp. 230–231). Its left
multiplications are the operators in `𝔄_τ` themselves, and its conjugation is `J_τ`.

## Main definitions

* `TauCeti.IsTrace.gnsSubalgebra`: the star algebra of operators `𝔄_τ = π_τ(𝔫_τ)`.
* `TauCeti.IsTrace.gnsVector`: the map `𝔄_τ → H_τ`, `π_τ(x) ↦ Λ_τ(x)`.

## Main results

* `TauCeti.IsTrace.isHilbertAlgebra_gnsVector`: `𝔄_τ` is a Hilbert algebra.
* `TauCeti.IsTrace.leftMul_isHilbertAlgebra_gnsVector`,
  `TauCeti.IsTrace.conj_isHilbertAlgebra_gnsVector`: its left multiplications and its conjugation.

## References

* Jacques Dixmier, *Traces sur les C*-algèbres*, Ann. Inst. Fourier (Grenoble) 13 (1963),
  219–262. Chapitre I: Définition 3, p. 229, and Lemme 5, pp. 230–231.
-/

public section

open scoped ENNReal InnerProductSpace
open MulOpposite

namespace TauCeti.IsTrace

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : B → ℝ≥0∞}

/-- The star algebra of operators `𝔄_τ = π_τ(𝔫_τ)` on the GNS space of a trace. For a lower
semicontinuous trace it is the Hilbert algebra of the trace. -/
noncomputable def gnsSubalgebra (hτ : IsTrace τ) :
    NonUnitalStarSubalgebra ℂ (hτ.GNS →L[ℂ] hτ.GNS) :=
  hτ.sqIntegrableStarSubalgebra.map hτ.gnsNonUnitalStarAlgHom

/-- The star algebra `𝔄_τ` is the image of `𝔫_τ` under `π_τ`. -/
theorem gnsSubalgebra_def (hτ : IsTrace τ) :
    hτ.gnsSubalgebra = hτ.sqIntegrableStarSubalgebra.map hτ.gnsNonUnitalStarAlgHom :=
  (rfl)

/-- An operator lies in `𝔄_τ` iff it is `π_τ(x)` for some `x ∈ 𝔫_τ`. -/
theorem mem_gnsSubalgebra (hτ : IsTrace τ) {T : hτ.GNS →L[ℂ] hτ.GNS} :
    T ∈ hτ.gnsSubalgebra ↔ ∃ x : hτ.sqIntegrableSubmodule, hτ.gnsNonUnitalStarAlgHom x = T := by
  simp [gnsSubalgebra, NonUnitalStarSubalgebra.mem_map]

/-- For `x ∈ 𝔫_τ`, `π_τ(x)` lies in `𝔄_τ`. -/
@[simp]
theorem gnsNonUnitalStarAlgHom_mem_gnsSubalgebra (hτ : IsTrace τ) (x : hτ.sqIntegrableSubmodule) :
    hτ.gnsNonUnitalStarAlgHom x ∈ hτ.gnsSubalgebra :=
  hτ.mem_gnsSubalgebra.2 ⟨x, rfl⟩

/-- `x ↦ π_τ(x)`, as a linear map `𝔫_τ → 𝔄_τ`. -/
private noncomputable def toGNSSubalgebra (hτ : IsTrace τ) :
    hτ.sqIntegrableSubmodule →ₗ[ℂ] hτ.gnsSubalgebra :=
  ((hτ.gnsNonUnitalStarAlgHom : B →ₗ[ℂ] hτ.GNS →L[ℂ] hτ.GNS).domRestrict
    hτ.sqIntegrableSubmodule).codRestrict hτ.gnsSubalgebra.toSubmodule
      hτ.gnsNonUnitalStarAlgHom_mem_gnsSubalgebra

private theorem toGNSSubalgebra_apply (hτ : IsTrace τ) (x : hτ.sqIntegrableSubmodule) :
    hτ.toGNSSubalgebra x =
      ⟨hτ.gnsNonUnitalStarAlgHom x, hτ.gnsNonUnitalStarAlgHom_mem_gnsSubalgebra x⟩ :=
  rfl

private theorem toGNSSubalgebra_surjective (hτ : IsTrace τ) :
    Function.Surjective hτ.toGNSSubalgebra := fun ⟨_, hT⟩ ↦
  (hτ.mem_gnsSubalgebra.1 hT).imp fun x hx ↦ by
    rw [toGNSSubalgebra_apply]
    exact Subtype.ext hx

private theorem ker_toGNSSubalgebra_le (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) :
    LinearMap.ker hτ.toGNSSubalgebra ≤ LinearMap.ker hτ.toGNS := fun x hx ↦ by
  rw [LinearMap.mem_ker, toGNSSubalgebra_apply] at hx
  exact (hτ.gnsNonUnitalStarAlgHom_eq_zero_iff hlsc x).1 (congrArg Subtype.val hx)

/-- For a lower semicontinuous trace, the injective linear map `𝔄_τ → H_τ`, `π_τ(x) ↦ Λ_τ(x)`. -/
noncomputable def gnsVector (hτ : IsTrace τ) (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) :
    hτ.gnsSubalgebra →ₗ[ℂ] hτ.GNS :=
  LinearMap.liftOfSurjective hτ.toGNSSubalgebra_surjective
    ⟨hτ.toGNS, hτ.ker_toGNSSubalgebra_le hlsc⟩

/-- The vector of `π_τ(x)` is `Λ_τ(x)`, for `x ∈ 𝔫_τ`. -/
@[simp]
theorem gnsVector_mk (hτ : IsTrace τ) (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x})
    (x : hτ.sqIntegrableSubmodule) (hx : hτ.gnsNonUnitalStarAlgHom (x : B) ∈ hτ.gnsSubalgebra) :
    hτ.gnsVector hlsc ⟨hτ.gnsNonUnitalStarAlgHom (x : B), hx⟩ = hτ.toGNS x := by
  rw [← toGNSSubalgebra_apply, gnsVector]
  exact LinearMap.equivOfSurjective_apply hτ.toGNSSubalgebra_surjective
    (hτ.ker_toGNSSubalgebra_le hlsc)

/-- The vector of a product: `T Λ(S) = Λ(T S)` for `T, S ∈ 𝔄_τ`, where `Λ` is
`hτ.gnsVector hlsc`. -/
@[simp]
theorem gnsVector_mul (hτ : IsTrace τ) (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x})
    (T S : hτ.gnsSubalgebra) :
    hτ.gnsVector hlsc (T * S) = (T : hτ.GNS →L[ℂ] hτ.GNS) (hτ.gnsVector hlsc S) := by
  obtain ⟨_, hT⟩ := T
  obtain ⟨_, hS⟩ := S
  obtain ⟨x, rfl⟩ := hτ.mem_gnsSubalgebra.1 hT
  obtain ⟨y, rfl⟩ := hτ.mem_gnsSubalgebra.1 hS
  rw [gnsVector_mk, gnsNonUnitalStarAlgHom_apply_toGNS, ← gnsVector_mk hτ hlsc]
  · exact congrArg _ (Subtype.ext (map_mul _ _ _).symm)
  · exact hτ.gnsNonUnitalStarAlgHom_mem_gnsSubalgebra _

/-- The vector of an adjoint: `J_τ Λ(T) = Λ(T⋆)` for `T ∈ 𝔄_τ`, where `Λ` is
`hτ.gnsVector hlsc`. -/
@[simp]
theorem gnsVector_star (hτ : IsTrace τ) (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x})
    (T : hτ.gnsSubalgebra) :
    hτ.gnsVector hlsc (star T) = hτ.gnsConj (hτ.gnsVector hlsc T) := by
  obtain ⟨_, hT⟩ := T
  obtain ⟨x, rfl⟩ := hτ.mem_gnsSubalgebra.1 hT
  rw [gnsVector_mk, gnsConj_apply_toGNS, ← gnsVector_mk hτ hlsc]
  · exact congrArg _ (Subtype.ext (map_star _ _).symm)
  · exact hτ.gnsNonUnitalStarAlgHom_mem_gnsSubalgebra _

/-- **The Hilbert algebra of a trace** (Dixmier 1963, Lemme 5, pp. 230–231). For a lower
semicontinuous trace `τ`, the star algebra `𝔄_τ = π_τ(𝔫_τ)` with the inner product
`⟪π_τ(x), π_τ(y)⟫ = τ(x⋆y)` is a Hilbert algebra with completion `H_τ`. -/
theorem isHilbertAlgebra_gnsVector (hτ : IsTrace τ) (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) :
    (hτ.gnsVector hlsc).IsHilbertAlgebra where
  injective := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨_, hT⟩ h ↦ Subtype.ext ?_
    obtain ⟨x, rfl⟩ := hτ.mem_gnsSubalgebra.1 hT
    exact (hτ.gnsNonUnitalStarAlgHom_eq_zero_iff hlsc x).2 (by rwa [gnsVector_mk] at h)
  inner_star_star T S := by
    rw [gnsVector_star, gnsVector_star, LinearIsometryEquiv.inner_map_map_comm]
  inner_mul_left T S R := by
    rw [gnsVector_mul, gnsVector_mul, StarMemClass.coe_star,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exists_norm_mul_le T := ⟨‖(T : hτ.GNS →L[ℂ] hτ.GNS)‖, fun S ↦ by
    rw [gnsVector_mul]
    exact ContinuousLinearMap.le_opNorm _ _⟩
  dense_span_mul := by
    refine (hτ.denseRange_gnsNonUnitalStarAlgHom_apply_toGNS hlsc).mono
      (Set.Subset.trans ?_ Submodule.subset_span)
    rintro _ ⟨⟨x, y⟩, rfl⟩
    refine ⟨(⟨_, hτ.gnsNonUnitalStarAlgHom_mem_gnsSubalgebra x⟩,
      ⟨_, hτ.gnsNonUnitalStarAlgHom_mem_gnsSubalgebra y⟩), ?_⟩
    simp only [gnsVector_mul, gnsVector_mk]

/-- The left multiplications of the Hilbert algebra `𝔄_τ` of a trace are the operators in `𝔄_τ`. -/
@[simp]
theorem leftMul_isHilbertAlgebra_gnsVector (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) (T : hτ.gnsSubalgebra) :
    (hτ.isHilbertAlgebra_gnsVector hlsc).leftMul T = T :=
  (hτ.isHilbertAlgebra_gnsVector hlsc).continuousLinearMap_ext fun S ↦ by
    rw [LinearMap.IsHilbertAlgebra.leftMul_apply, gnsVector_mul]

/-- The conjugation of the Hilbert algebra `𝔄_τ` of a trace is `J_τ`. -/
@[simp]
theorem conj_isHilbertAlgebra_gnsVector (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) :
    (hτ.isHilbertAlgebra_gnsVector hlsc).conj = hτ.gnsConj := by
  refine LinearIsometryEquiv.ext fun ξ ↦ ?_
  induction ξ using (hτ.isHilbertAlgebra_gnsVector hlsc).denseRange.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih T => rw [LinearMap.IsHilbertAlgebra.conj_apply, gnsVector_star]

end TauCeti.IsTrace
