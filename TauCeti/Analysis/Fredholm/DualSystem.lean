/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory
import TauCeti.LinearAlgebra.SesquilinearForm.Separating
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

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

The spaces need not be complete. The proofs follow Kress: a finite-rank modification
`1 - A + T` of `1 - A` is injective, hence surjective by Riesz's theorem
(`IsCompactOperator.surjective_one_sub_of_injective`), and pairing its solutions against the
fixed points of `B` gives the dimension count and the solvability criterion
(`IsCompactOperator.exists_sub_add_eq`,
`LinearMap.SeparatingRight.exists_sub_add_eq_of_injective`). Since the pairing need not be
continuous, `T` factors through a continuous projection onto the finite-dimensional
nullspace of `1 - A`, supplied by the Hahn–Banach theorem.

## Main results

* `TauCeti.pairing_sub_apply_eq_zero`: the range of `1 - A` annihilates the fixed points of `B`.
* `LinearMap.SeparatingRight.finiteDimensional_ker_one_sub_of_adjoint`: the nullspace of `1 - B` is
  finite dimensional when `B` is adjoint to a compact `A`, even if `B` is not compact.
* `LinearMap.SeparatingRight.exists_sub_add_eq_of_injective`: an injective map `ι` from the
  nullspace of `1 - A` to the dual of the nullspace of `1 - B` modifies `1 - A` into a surjection,
  and the pairing of every `b` against the nullspace of `1 - B` is a value of `ι`.
* `LinearMap.SeparatingRight.finrank_ker_one_sub_le`: the nullspace of `1 - B` has at most the
  dimension of that of `1 - A`.
* `LinearMap.finrank_ker_one_sub_eq`: Fredholm's first theorem.
* `LinearMap.Nondegenerate.exists_sub_eq_iff_pairing`,
  `LinearMap.exists_fredholm_solution_iff_pairing`: Fredholm's second theorem.
* `LinearMap.SeparatingRight.injective_one_sub_of_surjective_one_sub`: surjectivity of `1 - A` gives
  injectivity of `1 - B`.
* `LinearMap.tfae_injective_surjective_one_sub`: the Fredholm alternative.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Definitions 4.1, 4.2 and 4.5,
  pp. 45–46, Lemma 4.14, p. 52, and Theorems 4.15–4.17, pp. 53–55.

The solvability criterion is adapted from `exists_fredholm_solution_iff_pairing` in
`NASC/IntegralEquations/Fredholm.lean` of the lean-NASC project
(https://github.com/bjbraams/lean-NASC), which proves it on Banach spaces from the index-zero
theorem; here the finite-rank modification removes completeness.
-/

public section

open Module

namespace TauCeti

section General

variable {R M N : Type*}

/-- For adjoint maps, the range of `1 - A` annihilates the fixed points of `B`. -/
theorem pairing_sub_apply_eq_zero [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {P : M →ₗ[R] N →ₗ[R] R} {A : M → M} {B : N → N}
    (hAB : ∀ x y, P (A x) y = P x (B y)) (x : M) {y : N} (hy : B y = y) :
    P (x - A x) y = 0 := by
  rw [map_sub, LinearMap.sub_apply, hAB, hy, sub_self]

end General

end TauCeti

namespace LinearMap

open TauCeti (pairing_sub_apply_eq_zero)

section General

variable {R M N : Type*}

/-- If `1 - A` is surjective, then `1 - B` is injective, for `B` adjoint to `A` and a pairing
that separates the points of the space of `B`. No compactness is needed. -/
theorem SeparatingRight.injective_one_sub_of_surjective_one_sub [CommRing R] [TopologicalSpace M]
    [AddCommGroup M] [IsTopologicalAddGroup M] [Module R M] [TopologicalSpace N] [AddCommGroup N]
    [IsTopologicalAddGroup N] [Module R N] {P : M →ₗ[R] N →ₗ[R] R} {A : M →L[R] M}
    {B : N →L[R] N} (hP : P.SeparatingRight) (hAB : ∀ x y, P (A x) y = P x (B y))
    (hA : Function.Surjective (1 - A : M →L[R] M)) : Function.Injective (1 - B : N →L[R] N) := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ hP y fun x ↦ ?_
  obtain ⟨φ, rfl⟩ := hA x
  have hBy : B y = y := ContinuousLinearMap.mem_ker_one_sub_iff.mp hy
  simpa using pairing_sub_apply_eq_zero hAB φ hBy

end General

/-- **The nullspace of `1 - B` is finite dimensional** for `B` adjoint to a compact `A` with
respect to a pairing that separates the points of `Y`; `B` need not be compact. The pairing
embeds the nullspace of `1 - B` into the annihilator of the range of `1 - A`, which is the dual of
the finite-dimensional quotient by that range. -/
theorem SeparatingRight.finiteDimensional_ker_one_sub_of_adjoint {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [Module 𝕜 Y] {P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜} {A : X →L[𝕜] X}
    {B : Y →L[𝕜] Y} (hP : P.SeparatingRight) (hA : IsCompactOperator A)
    (hAB : ∀ x y, P (A x) y = P x (B y)) :
    FiniteDimensional 𝕜 (LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)) := by
  set Q := LinearMap.range ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)
  have : FiniteDimensional 𝕜 (X ⧸ Q) := hA.finiteDimensional_quotient_range_one_sub
  let g : LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) →ₗ[𝕜] Dual 𝕜 X :=
    P.flip ∘ₗ (LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)).subtype
  -- `g v` is the functional `x ↦ P x v`, by the definitions of `flip`, `comp` and `subtype`.
  have hg v x : g v x = P x v := rfl
  let f : LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) →ₗ[𝕜] Q.dualAnnihilator :=
    g.codRestrict Q.dualAnnihilator fun v ↦ by
      rw [Submodule.mem_dualAnnihilator]
      rintro _ ⟨x, rfl⟩
      rw [hg, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self]
      exact pairing_sub_apply_eq_zero hAB x (ContinuousLinearMap.mem_ker_one_sub_iff.mp v.property)
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun v hv ↦
    -- `(f v : Dual 𝕜 X) x` is `g v x = P x v` by the definition of `codRestrict`.
    Subtype.ext <| hP _ fun x ↦
      (hg v x).symm.trans (LinearMap.congr_fun (congrArg Subtype.val hv) x)
  -- `Dual 𝕜 (X ⧸ Q)` is finite dimensional and isomorphic to the annihilator of `Q`.
  exact Module.Finite.of_injective (Q.dualQuotEquivDualAnnihilator.symm.toLinearMap ∘ₗ f)
    (Q.dualQuotEquivDualAnnihilator.symm.injective.comp hf)

section OneSided

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [Module 𝕜 Y]

variable {P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜} {A : X →L[𝕜] X} {B : Y →L[𝕜] Y}

/-- **Pairing the finite-rank modification against the fixed points of `B`.** Let `A` be compact,
`B` adjoint to `A` for a pairing that separates the points of `Y`, and `ι` an injective linear map
from the nullspace of `1 - A` to the dual of the nullspace of `1 - B`. Then there is a linear map
`ρ` realising each functional on the nullspace of `1 - B` as a pairing, and every `b` is
`x - A x + ρ (ι φ)` for some `x` and some fixed point `φ` of `A`, where `ι φ` is the pairing of `b`
against the nullspace of `1 - B`. -/
theorem SeparatingRight.exists_sub_add_eq_of_injective (hP : P.SeparatingRight)
    (hA : IsCompactOperator A)
    (hAB : ∀ x y, P (A x) y = P x (B y))
    {ι : LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X) →ₗ[𝕜]
      Dual 𝕜 (LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y))} (hι : Function.Injective ι) :
    ∃ ρ : Dual 𝕜 (LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)) →ₗ[𝕜] X,
      (∀ ℓ (v : LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)), P (ρ ℓ) v = ℓ v) ∧
      ∀ b : X, ∃ (x : X) (φ : LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)),
        x - A x + ρ (ι φ) = b ∧ ∀ v, ι φ v = P b v := by
  have := hP.finiteDimensional_ker_one_sub_of_adjoint hA hAB
  obtain ⟨ρ, hρ⟩ := hP.exists_linearMap_apply_eq (LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y))
  let β := P.compl₂ (LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)).subtype
  have hβ (x : X) : β (x - A x) = 0 := LinearMap.ext fun v ↦
    pairing_sub_apply_eq_zero hAB x (ContinuousLinearMap.mem_ker_one_sub_iff.mp v.property)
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
    finrank 𝕜 (LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)) ≤
      finrank 𝕜 (LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) := by
  set V := LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)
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
  obtain ⟨ρ, hρ, h⟩ := hP.exists_sub_add_eq_of_injective hA hAB hι
  obtain ⟨-, φ, -, hφ⟩ := h (ρ ℓ)
  exact hℓ ⟨φ, LinearMap.ext fun v ↦ (hφ v).trans (hρ ℓ v)⟩

end OneSided

variable {𝕜 X Y : Type*} [RCLike 𝕜]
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
    le_antisymm ?_ (hP.2.finrank_ker_one_sub_le hA hAB)⟩
  exact SeparatingRight.finrank_ker_one_sub_le (P := P.flip)
    (LinearMap.flip_separatingRight.mpr hP.1) hB fun y x ↦ (hAB x y).symm

/-- **Fredholm's second theorem**, one half: for compact operators `A` and `B` adjoint in a
nondegenerate dual system, `φ - A φ = f` is solvable exactly when `P f ψ = 0` for every fixed
point `ψ` of `B`. -/
theorem Nondegenerate.exists_sub_eq_iff_pairing (hP : P.Nondegenerate) (hA : IsCompactOperator A)
    (hB : IsCompactOperator B) (hAB : ∀ x y, P (A x) y = P x (B y)) (f : X) :
    (∃ φ, φ - A φ = f) ↔ ∀ ψ, B ψ = ψ → P f ψ = 0 := by
  refine ⟨fun ⟨φ, hφ⟩ ψ hψ ↦ hφ ▸ pairing_sub_apply_eq_zero hAB φ hψ, fun hf ↦ ?_⟩
  set V := LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)
  have : FiniteDimensional 𝕜 V := hB.finiteDimensional_ker_one_sub
  have : FiniteDimensional 𝕜 (LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) :=
    hA.finiteDimensional_ker_one_sub
  obtain ⟨ι, hι⟩ := (finrank_le_iff_exists_linearMap (R := 𝕜)
      (M := LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) (M' := Dual 𝕜 V)).mp <| by
    rw [Subspace.dual_finrank_eq]
    exact ((finrank_ker_one_sub_eq P hP hA hB hAB).2.2).le
  obtain ⟨ρ, -, h⟩ := hP.2.exists_sub_add_eq_of_injective hA hAB hι
  obtain ⟨x, φ, hx, hφ⟩ := h f
  have hφ0 : φ = 0 := hι <| LinearMap.ext fun v ↦ by
    rw [hφ, map_zero, LinearMap.zero_apply]
    exact hf v (ContinuousLinearMap.mem_ker_one_sub_iff.mp v.property)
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

/-- **The Fredholm alternative.** For compact operators `A` and `B` adjoint in a nondegenerate
dual system, injectivity of `1 - A`, surjectivity of `1 - A`, injectivity of `1 - B` and
surjectivity of `1 - B` are equivalent. -/
theorem tfae_injective_surjective_one_sub (P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜) (hP : P.Nondegenerate)
    {A : X →L[𝕜] X} {B : Y →L[𝕜] Y} (hA : IsCompactOperator A) (hB : IsCompactOperator B)
    (hAB : ∀ x y, P (A x) y = P x (B y)) :
    List.TFAE [Function.Injective (1 - A : X →L[𝕜] X), Function.Surjective (1 - A : X →L[𝕜] X),
      Function.Injective (1 - B : Y →L[𝕜] Y), Function.Surjective (1 - B : Y →L[𝕜] Y)] := by
  tfae_have 1 → 2 := hA.surjective_one_sub_of_injective
  tfae_have 2 → 3 := hP.2.injective_one_sub_of_surjective_one_sub hAB
  tfae_have 3 → 4 := hB.surjective_one_sub_of_injective
  tfae_have 4 → 1 := SeparatingRight.injective_one_sub_of_surjective_one_sub (P := P.flip)
    (LinearMap.flip_separatingRight.mpr hP.1) fun y x ↦ (hAB x y).symm
  tfae_finish

end LinearMap
