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
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Decomposition
import TauCeti.LinearAlgebra.SesquilinearForm.NumericalQuotient.Basic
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
* `LinearMap.finrank_ker_one_sub_eq_of_ker_le`, `LinearMap.exists_sub_eq_iff_pairing_of_ker_le`:
  Fredholm's first and second theorems for a degenerate pairing with closed radicals, when `A`
  and `B` vanish on the radicals. The proof passes to the nondegenerate pairing
  `TauCeti.numericalPairing` induced on the quotients by the radicals.
* `LinearMap.finrank_ker_smul_one_sub_eq_of_ker_le`,
  `LinearMap.exists_smul_sub_eq_iff_pairing_of_ker_le`: the same for `c - A` and `c - B`, for any
  scalar `c ≠ 0`, by applying them to `c⁻¹ A` and `c⁻¹ B`.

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

section Degenerate

/-! ### Degenerate pairings

A degenerate pairing `P` induces a nondegenerate pairing between the quotients of `X` and `Y` by
its left and right radicals `ker P` and `ker P.flip`. When `A` and `B` vanish on these radicals,
they descend to compact adjoint operators of the quotient dual system, and the fixed points of
`A` and of its descent correspond through the quotient map. So Fredholm's first and second
theorems hold for the degenerate pairing as well. This is the case of the pairing
`∫ φ ψ dμ` of continuous functions, which is degenerate when `μ` does not charge every open set,
and of integral operators, which only see the values of a function `μ`-almost everywhere. -/

section Quotient

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {N : Submodule 𝕜 X} {A : X →L[𝕜] X} {A' : X ⧸ N →L[𝕜] X ⧸ N}

/-- The fixed points of `T` are the nullspace of `1 - T`. -/
private theorem mem_ker_one_sub_iff {M : Type*} [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] {T : M →L[𝕜] M} {x : M} :
    x ∈ ker ((1 - T : M →L[𝕜] M) : M →ₗ[𝕜] M) ↔ T x = x := by
  simpa [sub_eq_zero] using eq_comm

/-- A fixed point of `A` in a submodule on which `A` vanishes is `0`. -/
private theorem eq_zero_of_mem_of_apply_eq (hN : ∀ x ∈ N, A x = 0) {x : X} (hx : A x = x)
    (hxN : x ∈ N) : x = 0 :=
  hx ▸ hN x hxN

/-- Every fixed point of the operator `A'` induced by `A` on `X ⧸ N` is the class of a fixed point
of `A`, when `A` vanishes on `N`. -/
private theorem exists_apply_eq_mk_eq (hN : ∀ x ∈ N, A x = 0)
    (hA' : ∀ x, A' (Submodule.Quotient.mk x) = Submodule.Quotient.mk (A x)) {ξ : X ⧸ N}
    (hξ : A' ξ = ξ) : ∃ x, A x = x ∧ Submodule.Quotient.mk x = ξ := by
  induction ξ using Submodule.Quotient.induction_on with | H y => ?_
  rw [hA'] at hξ
  -- `A y` is a fixed point: `A y - y ∈ N`, so `A (A y) = A y`.
  have hy := hN _ ((Submodule.Quotient.eq N).1 hξ)
  rw [map_sub, sub_eq_zero] at hy
  exact ⟨A y, hy, hξ⟩

/-- The nullspaces of `1 - A` and of `1 - A'`, for the operator `A'` induced by `A` on `X ⧸ N`,
have the same dimension when `A` vanishes on `N`: the quotient map is a bijection between the
fixed points. -/
private theorem finrank_ker_one_sub_eq_quotient (hN : ∀ x ∈ N, A x = 0)
    (hA' : ∀ x, A' (Submodule.Quotient.mk x) = Submodule.Quotient.mk (A x)) :
    finrank 𝕜 (ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) =
      finrank 𝕜 (ker ((1 - A' : X ⧸ N →L[𝕜] X ⧸ N) : X ⧸ N →ₗ[𝕜] X ⧸ N)) := by
  let f := N.mkQ.restrict (p := ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X))
    (q := ker ((1 - A' : X ⧸ N →L[𝕜] X ⧸ N) : X ⧸ N →ₗ[𝕜] X ⧸ N)) fun x hx ↦ by
      rw [mem_ker_one_sub_iff] at hx ⊢
      rw [Submodule.mkQ_apply, hA', hx]
  refine (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun x hx ↦ ?_,
    fun ξ ↦ ?_⟩).finrank_eq
  · refine Subtype.ext (eq_zero_of_mem_of_apply_eq hN (mem_ker_one_sub_iff.1 x.property) ?_)
    exact (Submodule.Quotient.mk_eq_zero N).1 (congrArg Subtype.val hx)
  · obtain ⟨x, hx, hxξ⟩ := exists_apply_eq_mk_eq hN hA' (mem_ker_one_sub_iff.1 ξ.property)
    exact ⟨⟨x, mem_ker_one_sub_iff.2 hx⟩, Subtype.ext ((LinearMap.coe_restrict_apply _ _).trans
      hxξ)⟩

/-- `φ - A φ = f` is solvable exactly when `ξ - A' ξ = [f]` is solvable in `X ⧸ N`, for the
operator `A'` induced by `A`, when `A` vanishes on `N`. -/
private theorem exists_sub_eq_iff_quotient (hN : ∀ x ∈ N, A x = 0)
    (hA' : ∀ x, A' (Submodule.Quotient.mk x) = Submodule.Quotient.mk (A x)) (f : X) :
    (∃ φ, φ - A φ = f) ↔ ∃ ξ, ξ - A' ξ = Submodule.Quotient.mk f := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨Submodule.Quotient.mk φ, by rw [hA', ← Submodule.Quotient.mk_sub, hφ]⟩,
    fun ⟨ξ, hξ⟩ ↦ ?_⟩
  induction ξ using Submodule.Quotient.induction_on with | H y => ?_
  rw [hA', ← Submodule.Quotient.mk_sub, eq_comm, Submodule.Quotient.eq] at hξ
  -- Correct `y` by the element `f - (y - A y)` of `N`, on which `A` vanishes.
  refine ⟨y + (f - (y - A y)), ?_⟩
  rw [map_add, hN _ hξ]
  abel

/-- The operator induced by `A` on the quotient by a submodule on which `A` vanishes. -/
private noncomputable def quotientOp {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    [TopologicalSpace M]
    (N : Submodule 𝕜 M) (T : M →L[𝕜] M) (h : N ≤ ker (T : M →ₗ[𝕜] M)) : M ⧸ N →L[𝕜] M ⧸ N :=
  N.liftQL (N.mkQL ∘L T) fun x hx ↦ by
    have h0 : T x = 0 := h hx
    simp [h0]

private theorem quotientOp_mk {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    [TopologicalSpace M]
    {N : Submodule 𝕜 M} {T : M →L[𝕜] M} (h : N ≤ ker (T : M →ₗ[𝕜] M)) (x : M) :
    quotientOp N T h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x) :=
  rfl

end Quotient

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

variable {P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜} {A : X →L[𝕜] X} {B : Y →L[𝕜] Y}

omit [CompleteSpace 𝕜] in
/-- **The quotient dual system.** Operators `A` and `B` adjoint for `P` and vanishing on its
radicals descend to operators adjoint for the numerical pairing `TauCeti.numericalPairing P`
induced on the quotients by the radicals, compact when `A` and `B` are. -/
private theorem quotient_dualSystem (hA : IsCompactOperator A) (hB : IsCompactOperator B)
    (hAP : TauCeti.leftRadical P ≤ ker (A : X →ₗ[𝕜] X))
    (hBP : TauCeti.rightRadical P ≤ ker (B : Y →ₗ[𝕜] Y))
    (hAB : ∀ x y, P (A x) y = P x (B y)) :
    IsCompactOperator (quotientOp _ A hAP) ∧ IsCompactOperator (quotientOp _ B hBP) ∧
      ∀ ξ η, TauCeti.numericalPairing P (quotientOp _ A hAP ξ) η =
        TauCeti.numericalPairing P ξ (quotientOp _ B hBP η) := by
  refine ⟨IsCompactOperator.liftQL (f := (TauCeti.leftRadical P).mkQL ∘L A)
    (by simpa only [ContinuousLinearMap.coe_comp] using hA.clm_comp _) _,
    IsCompactOperator.liftQL (f := (TauCeti.rightRadical P).mkQL ∘L B)
    (by simpa only [ContinuousLinearMap.coe_comp] using hB.clm_comp _) _, fun ξ η ↦ ?_⟩
  induction ξ using Submodule.Quotient.induction_on with | H x => ?_
  induction η using Submodule.Quotient.induction_on with | H y => ?_
  simp only [quotientOp_mk, TauCeti.numericalPairing_quotient_mk, hAB]

/-- **Fredholm's first theorem for a degenerate pairing.** Let `A` and `B` be compact operators
adjoint for a pairing `P` with closed left and right radicals, and let `A` and `B` vanish on these
radicals. Then the nullspaces of `1 - A` and `1 - B` have the same dimension. -/
theorem finrank_ker_one_sub_eq_of_ker_le (hPX : IsClosed (ker P : Set X))
    (hPY : IsClosed (ker P.flip : Set Y)) (hA : IsCompactOperator A) (hB : IsCompactOperator B)
    (hAP : ker P ≤ ker (A : X →ₗ[𝕜] X)) (hBP : ker P.flip ≤ ker (B : Y →ₗ[𝕜] Y))
    (hAB : ∀ x y, P (A x) y = P x (B y)) :
    finrank 𝕜 (ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) =
      finrank 𝕜 (ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)) := by
  rw [← TauCeti.leftRadical_eq_ker] at hPX hAP
  rw [← TauCeti.rightRadical_eq_ker_flip] at hPY hBP
  -- The radicals are closed, so the quotients by them are normed spaces.
  have := hPX
  have := hPY
  obtain ⟨hA', hB', hAB'⟩ := quotient_dualSystem hA hB hAP hBP hAB
  rw [finrank_ker_one_sub_eq_quotient (fun x hx ↦ hAP hx) (quotientOp_mk hAP),
    finrank_ker_one_sub_eq_quotient (fun y hy ↦ hBP hy) (quotientOp_mk hBP)]
  exact (finrank_ker_one_sub_eq _ (TauCeti.numericalPairing_nondegenerate P) hA' hB' hAB').2.2

/-- **Fredholm's second theorem for a degenerate pairing.** Let `A` and `B` be compact operators
adjoint for a pairing `P` with closed left and right radicals, and let `A` and `B` vanish on these
radicals. Then `φ - A φ = f` is solvable exactly when `P f ψ = 0` for every fixed point `ψ` of
`B`. -/
theorem exists_sub_eq_iff_pairing_of_ker_le (hPX : IsClosed (ker P : Set X))
    (hPY : IsClosed (ker P.flip : Set Y)) (hA : IsCompactOperator A) (hB : IsCompactOperator B)
    (hAP : ker P ≤ ker (A : X →ₗ[𝕜] X)) (hBP : ker P.flip ≤ ker (B : Y →ₗ[𝕜] Y))
    (hAB : ∀ x y, P (A x) y = P x (B y)) (f : X) :
    (∃ φ, φ - A φ = f) ↔ ∀ ψ, B ψ = ψ → P f ψ = 0 := by
  rw [← TauCeti.leftRadical_eq_ker] at hPX hAP
  rw [← TauCeti.rightRadical_eq_ker_flip] at hPY hBP
  -- The radicals are closed, so the quotients by them are normed spaces.
  have := hPX
  have := hPY
  obtain ⟨hA', hB', hAB'⟩ := quotient_dualSystem hA hB hAP hBP hAB
  rw [exists_sub_eq_iff_quotient (fun x hx ↦ hAP hx) (quotientOp_mk hAP),
    (TauCeti.numericalPairing_nondegenerate P).exists_sub_eq_iff_pairing hA' hB' hAB']
  refine ⟨fun h ψ hψ ↦ ?_, fun h η hη ↦ ?_⟩
  · simpa using
      h (Submodule.Quotient.mk ψ) (by rw [quotientOp_mk, hψ])
  · obtain ⟨ψ, hψ, rfl⟩ := exists_apply_eq_mk_eq (fun y hy ↦ hBP hy) (quotientOp_mk hBP) hη
    simpa using h ψ hψ

omit [CompleteSpace 𝕜] in
/-- Rescaling a degenerate dual system by `c⁻¹`: the operators `c⁻¹ A` and `c⁻¹ B` are again
compact, vanish on the radicals, and are adjoint for `P`. -/
private theorem inv_smul_dualSystem (hA : IsCompactOperator A) (hB : IsCompactOperator B)
    (hAP : ker P ≤ ker (A : X →ₗ[𝕜] X)) (hBP : ker P.flip ≤ ker (B : Y →ₗ[𝕜] Y))
    (hAB : ∀ x y, P (A x) y = P x (B y)) (c : 𝕜) :
    IsCompactOperator (c⁻¹ • A) ∧ IsCompactOperator (c⁻¹ • B) ∧
      ker P ≤ ker ((c⁻¹ • A : X →L[𝕜] X) : X →ₗ[𝕜] X) ∧
      ker P.flip ≤ ker ((c⁻¹ • B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) ∧
      ∀ x y, P ((c⁻¹ • A) x) y = P x ((c⁻¹ • B) y) := by
  refine ⟨hA.smul c⁻¹, hB.smul c⁻¹, ?_, ?_, fun x y ↦ ?_⟩
  · rw [ContinuousLinearMap.toLinearMap_smul]
    exact hAP.trans (LinearMap.ker_le_ker_smul _ c⁻¹)
  · rw [ContinuousLinearMap.toLinearMap_smul]
    exact hBP.trans (LinearMap.ker_le_ker_smul _ c⁻¹)
  · simp only [_root_.smul_apply, map_smul, LinearMap.smul_apply, hAB]

/-- **Fredholm's first theorem for a degenerate pairing, at a nonzero scalar.** Let `A` and `B` be
compact operators adjoint for a pairing `P` with closed left and right radicals, and let `A` and
`B` vanish on these radicals. Then for every `c ≠ 0` the nullspaces of `c - A` and `c - B` have
the same dimension. -/
theorem finrank_ker_smul_one_sub_eq_of_ker_le (hPX : IsClosed (ker P : Set X))
    (hPY : IsClosed (ker P.flip : Set Y)) (hA : IsCompactOperator A) (hB : IsCompactOperator B)
    (hAP : ker P ≤ ker (A : X →ₗ[𝕜] X)) (hBP : ker P.flip ≤ ker (B : Y →ₗ[𝕜] Y))
    (hAB : ∀ x y, P (A x) y = P x (B y)) {c : 𝕜} (hc : c ≠ 0) :
    finrank 𝕜 (ker ((c • 1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) =
      finrank 𝕜 (ker ((c • 1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)) := by
  obtain ⟨hA', hB', hAP', hBP', hAB'⟩ := inv_smul_dualSystem hA hB hAP hBP hAB c
  rw [ContinuousLinearMap.ker_smul_one_sub hc, ContinuousLinearMap.ker_smul_one_sub hc]
  exact finrank_ker_one_sub_eq_of_ker_le hPX hPY hA' hB' hAP' hBP' hAB'

/-- **Fredholm's second theorem for a degenerate pairing, at a nonzero scalar.** Let `A` and `B`
be compact operators adjoint for a pairing `P` with closed left and right radicals, and let `A`
and `B` vanish on these radicals. Then for every `c ≠ 0`, `c φ - A φ = f` is solvable exactly
when `P f ψ = 0` for every solution of `B ψ = c ψ`. -/
theorem exists_smul_sub_eq_iff_pairing_of_ker_le (hPX : IsClosed (ker P : Set X))
    (hPY : IsClosed (ker P.flip : Set Y)) (hA : IsCompactOperator A) (hB : IsCompactOperator B)
    (hAP : ker P ≤ ker (A : X →ₗ[𝕜] X)) (hBP : ker P.flip ≤ ker (B : Y →ₗ[𝕜] Y))
    (hAB : ∀ x y, P (A x) y = P x (B y)) {c : 𝕜} (hc : c ≠ 0) (f : X) :
    (∃ φ, c • φ - A φ = f) ↔ ∀ ψ, B ψ = c • ψ → P f ψ = 0 := by
  obtain ⟨hA', hB', hAP', hBP', hAB'⟩ := inv_smul_dualSystem hA hB hAP hBP hAB c
  have hφ (φ : X) : c • φ - A φ = f ↔ φ - (c⁻¹ • A) φ = c⁻¹ • f := by
    rw [eq_inv_smul_iff₀ hc, _root_.smul_apply, smul_sub, smul_inv_smul₀ hc]
  have hψ (ψ : Y) : (c⁻¹ • B) ψ = ψ ↔ B ψ = c • ψ := by
    rw [_root_.smul_apply, inv_smul_eq_iff₀ hc]
  refine (exists_congr hφ).trans ((exists_sub_eq_iff_pairing_of_ker_le hPX hPY hA' hB' hAP' hBP'
    hAB' (c⁻¹ • f)).trans (forall_congr' fun ψ ↦ ?_))
  rw [hψ, map_smul, LinearMap.smul_apply, smul_eq_zero_iff_right (inv_ne_zero hc)]

end Degenerate

end LinearMap
