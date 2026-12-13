/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.Normed.Operator.Compact.Decomposition
import TauCeti.LinearAlgebra.SesquilinearForm.Separating

/-!
# The Fredholm alternative in dual systems

A *dual system* is a nondegenerate bilinear pairing `P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜` between two normed
spaces, and operators `A` on `X` and `B` on `Y` are *adjoint* for it when
`P (A x) y = P x (B y)` for all `x` and `y`. The pairing need not be continuous. For compact
adjoint operators, Riesz's theory of `1 - A` and `1 - B` combines with the pairing into Fredholm's
three theorems:

* the nullspaces of `1 - A` and `1 - B` are finite dimensional of the same dimension;
* `φ - A φ = f` is solvable exactly when `P f ψ = 0` for every solution of `ψ = B ψ`, and
  symmetrically;
* injectivity and surjectivity of `1 - A` and of `1 - B` are four equivalent properties.

The spaces need not be complete. Over a complete nontrivially normed field, the stable Riesz
splitting identifies the dimensions of the kernel and cokernel of `1 - A`. Its induced map on
the cokernel gives the decomposition `x - A x + ρ (ι φ) = b`
(`IsCompactOperator.exists_sub_add_eq`). Pairing this decomposition against the fixed points of
`B` gives the dimension comparison and the solvability criterion. No continuity of the pairing
is needed. The four equivalent conditions need no completeness of the scalar field either.

## Main results

* `LinearMap.SeparatingRight.finiteDimensional_ker_one_sub_of_adjoint`: the nullspace of `1 - B` is
  finite dimensional when `B` is adjoint to a compact `A`, even if `B` is not compact.
* `LinearMap.SeparatingRight.finrank_ker_one_sub_le`: the nullspace of `1 - B` has at most the
  dimension of that of `1 - A`.
* `LinearMap.finrank_ker_one_sub_eq`: Fredholm's first theorem.
* `LinearMap.Nondegenerate.exists_sub_eq_iff_pairing`,
  `LinearMap.exists_fredholm_solution_iff_pairing`: Fredholm's second theorem.
* `LinearMap.tfae_injective_surjective_one_sub`: the Fredholm alternative.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Definitions 4.1, 4.2 and 4.5,
  pp. 45–46, Lemma 4.14, p. 52, and Theorems 4.15–4.17, pp. 53–55.

The solvability criterion is adapted from `exists_fredholm_solution_iff_pairing` in
`NASC/IntegralEquations/Fredholm.lean` of the lean-NASC project
(https://github.com/bjbraams/lean-NASC), which proves it on Banach spaces from the index-zero
theorem; here the stable Riesz splitting removes completeness of the spaces.
-/

public section

open Module

namespace LinearMap

/-- **The nullspace of `1 - B` is finite dimensional** for `B` adjoint to a compact `A` with
respect to a pairing that separates the points of `Y`; `Y` needs no topology and `B` is algebraic.
The pairing embeds the nullspace of `1 - B` into the annihilator of the range of `1 - A`, which is
the dual of the finite-dimensional quotient by that range. -/
theorem SeparatingRight.finiteDimensional_ker_one_sub_of_adjoint {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y]
    [Module 𝕜 Y] {P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜} {A : X →L[𝕜] X}
    {B : Y →ₗ[𝕜] Y} (hP : P.SeparatingRight) (hA : IsCompactOperator A)
    (hAB : ∀ x y, P (A x) y = P x (B y)) :
    FiniteDimensional 𝕜 (LinearMap.ker (1 - B)) := by
  set Q := LinearMap.range ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)
  have : FiniteDimensional 𝕜 (X ⧸ Q) := hA.finiteDimensional_quotient_range_one_sub
  let g : LinearMap.ker (1 - B) →ₗ[𝕜] Dual 𝕜 X :=
    P.flip ∘ₗ (LinearMap.ker (1 - B)).subtype
  -- `g v` is the functional `x ↦ P x v`, by the definitions of `flip`, `comp` and `subtype`.
  have hg v x : g v x = P x v := rfl
  let f : LinearMap.ker (1 - B) →ₗ[𝕜] Q.dualAnnihilator :=
    g.codRestrict Q.dualAnnihilator fun v ↦ by
      rw [Submodule.mem_dualAnnihilator]
      rintro _ ⟨x, rfl⟩
      rw [hg, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self]
      exact pairing_sub_apply_eq_zero hAB x (sub_eq_zero.mp v.property).symm
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun v hv ↦
    -- `(f v : Dual 𝕜 X) x` is `g v x = P x v` by the definition of `codRestrict`.
    Subtype.ext <| hP _ fun x ↦
      (hg v x).symm.trans (LinearMap.congr_fun (congrArg Subtype.val hv) x)
  -- `Dual 𝕜 (X ⧸ Q)` is finite dimensional and isomorphic to the annihilator of `Q`.
  exact Module.Finite.of_injective (Q.dualQuotEquivDualAnnihilator.symm.toLinearMap ∘ₗ f)
    (Q.dualQuotEquivDualAnnihilator.symm.injective.comp hf)

section OneSided

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]

variable {P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜} {A : X →L[𝕜] X} {B : Y →ₗ[𝕜] Y}

/-- **Pairing the finite-rank modification against the fixed points of `B`.** Let `A` be compact,
`B` adjoint to `A` for a pairing that separates the points of `Y`, and `ι` an injective linear map
from the nullspace of `1 - A` to the dual of the nullspace of `1 - B`. Then there is a linear map
`ρ` realising each functional on the nullspace of `1 - B` as a pairing, and every `b` is
`x - A x + ρ (ι φ)` for some `x` and some fixed point `φ` of `A`, where `ι φ` is the pairing of `b`
against the nullspace of `1 - B`. -/
private theorem exists_sub_add_eq_of_injective (hP : P.SeparatingRight)
    (hA : IsCompactOperator A)
    (hAB : ∀ x y, P (A x) y = P x (B y))
    {ι : LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X) →ₗ[𝕜]
      Dual 𝕜 (LinearMap.ker (1 - B))} (hι : Function.Injective ι) :
    ∃ ρ : Dual 𝕜 (LinearMap.ker (1 - B)) →ₗ[𝕜] X,
      (∀ ℓ (v : LinearMap.ker (1 - B)), P (ρ ℓ) v = ℓ v) ∧
      ∀ b : X, ∃ (x : X) (φ : LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)),
        x - A x + ρ (ι φ) = b ∧ ∀ v, ι φ v = P b v := by
  have := hP.finiteDimensional_ker_one_sub_of_adjoint hA hAB
  let β := P.compl₂ (LinearMap.ker (1 - B)).subtype
  have hβsep : β.SeparatingRight := fun v hv ↦ Subtype.ext (hP v fun x ↦ hv x)
  obtain ⟨ρ, hρ⟩ := hβsep.exists_linearMap_apply_eq
  have hβ (x : X) : β (x - A x) = 0 := LinearMap.ext fun v ↦
    pairing_sub_apply_eq_zero hAB x (sub_eq_zero.mp v.property).symm
  have hβρ ℓ : β (ρ ℓ) = ℓ := LinearMap.ext (hρ ℓ)
  refine ⟨ρ, hρ, fun b ↦ ?_⟩
  obtain ⟨x, φ, hx⟩ := hA.exists_sub_add_eq β hβ ρ hβρ ι hι b
  refine ⟨x, φ, hx, fun v ↦ ?_⟩
  have h := LinearMap.congr_fun (congrArg β hx) v
  rwa [map_add, hβ, zero_add, hβρ] at h

/-- **The nullspace of `1 - B` is no larger than that of `1 - A`**, for `A` compact, `B` adjoint
to `A`, and a pairing that separates the points of `Y`. -/
theorem SeparatingRight.finrank_ker_one_sub_le (hP : P.SeparatingRight) (hA : IsCompactOperator A)
    (hAB : ∀ x y, P (A x) y = P x (B y)) :
    finrank 𝕜 (LinearMap.ker (1 - B)) ≤
      finrank 𝕜 (LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) := by
  set V := LinearMap.ker (1 - B)
  set N := LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)
  have : FiniteDimensional 𝕜 V := hP.finiteDimensional_ker_one_sub_of_adjoint hA hAB
  have : FiniteDimensional 𝕜 N := hA.finiteDimensional_ker_one_sub
  by_contra! hlt
  obtain ⟨ι, hι⟩ := (finrank_le_iff_exists_linearMap (R := 𝕜) (M := N)
    (M' := Dual 𝕜 V)).mp (by rw [Subspace.dual_finrank_eq]; exact hlt.le)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ ∉ LinearMap.range ι := by
    by_contra! h
    have hrange := LinearMap.finrank_range_le ι
    have hrange_top : LinearMap.range ι = ⊤ := eq_top_iff.mpr fun ℓ _ ↦ h ℓ
    rw [hrange_top, finrank_top, Subspace.dual_finrank_eq] at hrange
    exact hlt.not_ge hrange
  obtain ⟨ρ, hρ, h⟩ := exists_sub_add_eq_of_injective hP hA hAB hι
  obtain ⟨-, φ, -, hφ⟩ := h (ρ ℓ)
  exact hℓ ⟨φ, LinearMap.ext fun v ↦ (hφ v).trans (hρ ℓ v)⟩

end OneSided

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

variable {P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜} {A : X →L[𝕜] X} {B : Y →L[𝕜] Y}

/-- **Fredholm's first theorem.** For compact operators `A` and `B` adjoint in a nondegenerate
dual system, the nullspaces of `1 - A` and `1 - B` are finite dimensional of the same
dimension. The spaces need not be complete and the pairing need not be continuous. -/
theorem finrank_ker_one_sub_eq (P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜) (hP : P.Nondegenerate)
    {A : X →L[𝕜] X} {B : Y →L[𝕜] Y} (hA : IsCompactOperator A) (hB : IsCompactOperator B)
    (hAB : ∀ x y, P (A x) y = P x (B y)) :
    FiniteDimensional 𝕜 (LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) ∧
      FiniteDimensional 𝕜 (LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)) ∧
      finrank 𝕜 (LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) =
        finrank 𝕜 (LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)) := by
  refine ⟨hA.finiteDimensional_ker_one_sub, hB.finiteDimensional_ker_one_sub,
    le_antisymm ?_ (hP.2.finrank_ker_one_sub_le (B := (B : Y →ₗ[𝕜] Y)) hA hAB)⟩
  exact SeparatingRight.finrank_ker_one_sub_le (P := P.flip) (B := (A : X →ₗ[𝕜] X))
    (LinearMap.flip_separatingRight.mpr hP.1) hB fun y x ↦ (hAB x y).symm

/-- **Fredholm's second theorem**, one half: for compact operators `A` and `B` adjoint in a
nondegenerate dual system, `φ - A φ = f` is solvable exactly when `P f ψ = 0` for every fixed
point `ψ` of `B`. -/
theorem Nondegenerate.exists_sub_eq_iff_pairing (hP : P.Nondegenerate) (hA : IsCompactOperator A)
    (hB : IsCompactOperator B) (hAB : ∀ x y, P (A x) y = P x (B y)) (f : X) :
    (∃ φ, φ - A φ = f) ↔ ∀ ψ, B ψ = ψ → P f ψ = 0 := by
  refine ⟨fun ⟨φ, hφ⟩ ψ hψ ↦ hφ ▸ pairing_sub_apply_eq_zero hAB φ hψ, fun hf ↦ ?_⟩
  set V := LinearMap.ker (1 - (B : Y →ₗ[𝕜] Y))
  have : FiniteDimensional 𝕜 V := hB.finiteDimensional_ker_one_sub
  have : FiniteDimensional 𝕜 (LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) :=
    hA.finiteDimensional_ker_one_sub
  obtain ⟨ι, hι⟩ := (finrank_le_iff_exists_linearMap (R := 𝕜)
      (M := LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) (M' := Dual 𝕜 V)).mp <| by
    rw [Subspace.dual_finrank_eq]
    exact ((finrank_ker_one_sub_eq P hP hA hB hAB).2.2).le
  obtain ⟨ρ, -, h⟩ := exists_sub_add_eq_of_injective (B := (B : Y →ₗ[𝕜] Y)) hP.2 hA hAB hι
  obtain ⟨x, φ, hx, hφ⟩ := h f
  have hφ0 : φ = 0 := hι <| LinearMap.ext fun v ↦ by
    rw [hφ, map_zero, LinearMap.zero_apply]
    exact hf v (sub_eq_zero.mp v.property).symm
  refine ⟨x, ?_⟩
  simpa only [hφ0, map_zero, add_zero] using hx

/-- **Fredholm's second theorem.** For compact operators `A` and `B` adjoint in a nondegenerate
dual system, the range of `1 - A` is the annihilator of the nullspace of `1 - B`, and the range
of `1 - B` is the annihilator of the nullspace of `1 - A`. -/
theorem exists_fredholm_solution_iff_pairing (P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜) (hP : P.Nondegenerate)
    {A : X →L[𝕜] X} {B : Y →L[𝕜] Y} (hA : IsCompactOperator A) (hB : IsCompactOperator B)
    (hAB : ∀ x y, P (A x) y = P x (B y)) :
    (∀ f : X, (∃ φ, φ - A φ = f) ↔ ∀ ψ, B ψ = ψ → P f ψ = 0) ∧
      ∀ g : Y, (∃ ψ, ψ - B ψ = g) ↔ ∀ φ, A φ = φ → P φ g = 0 :=
  ⟨hP.exists_sub_eq_iff_pairing hA hB hAB,
    Nondegenerate.exists_sub_eq_iff_pairing (P := P.flip) ⟨LinearMap.flip_separatingLeft.mpr hP.2,
      LinearMap.flip_separatingRight.mpr hP.1⟩ hB hA fun y x ↦ (hAB x y).symm⟩

omit [CompleteSpace 𝕜] in
/-- **The Fredholm alternative.** For compact operators `A` and `B` adjoint in a nondegenerate
dual system, injectivity of `1 - A`, surjectivity of `1 - A`, injectivity of `1 - B` and
surjectivity of `1 - B` are equivalent. -/
theorem tfae_injective_surjective_one_sub (P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜) (hP : P.Nondegenerate)
    {A : X →L[𝕜] X} {B : Y →L[𝕜] Y} (hA : IsCompactOperator A) (hB : IsCompactOperator B)
    (hAB : ∀ x y, P (A x) y = P x (B y)) :
    List.TFAE [Function.Injective (1 - A : X →L[𝕜] X), Function.Surjective (1 - A : X →L[𝕜] X),
      Function.Injective (1 - B : Y →L[𝕜] Y), Function.Surjective (1 - B : Y →L[𝕜] Y)] := by
  tfae_have 1 → 2 := hA.surjective_one_sub_of_injective
  tfae_have 2 → 3 := hP.2.injective_of_surjective_of_adjoint
    (T := 1 - (A : X →ₗ[𝕜] X)) (S := 1 - (B : Y →ₗ[𝕜] Y))
    (fun x y ↦ by simp [hAB])
  tfae_have 3 → 4 := hB.surjective_one_sub_of_injective
  tfae_have 4 → 1 := SeparatingRight.injective_of_surjective_of_adjoint (P := P.flip)
    (T := 1 - (B : Y →ₗ[𝕜] Y)) (S := 1 - (A : X →ₗ[𝕜] X))
    (LinearMap.flip_separatingRight.mpr hP.1) (fun y x ↦ by simp [← hAB])
  tfae_finish

end LinearMap
