/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DualSystem
import Mathlib.LinearAlgebra.Quotient.Bilinear
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory

/-!
# The Fredholm alternative for a degenerate pairing

Fredholm's theorems for compact operators `A` on `X` and `B` on `Y` that are adjoint for a
bilinear pairing `P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜` (`P (A x) y = P x (B y)`) need the pairing to be
nondegenerate. They survive a degenerate pairing when `A` vanishes on the left kernel of `P`
(the `x` with `P x = 0`) and `B` on the right kernel, and these kernels are closed: then `A` and
`B` descend to compact operators on the quotients by the kernels, where `P` induces a
nondegenerate pairing, and the nullspaces, the solvability of `φ - A φ = f` and the injectivity
of `1 - A` and `1 - B` are the same upstairs and on the quotients. This is the situation of
integral operators against a measure that does not charge every open set.

## Main results

* `LinearMap.fredholm_alternative_of_ker_le_ker`: for such a degenerate pairing, `1 - A` is
  bijective iff `1 - B` is, the nullspaces of `1 - A` and `1 - B` are finite dimensional of the
  same dimension, and `φ - A φ = f` is solvable iff `P f ψ = 0` for every fixed point `ψ` of
  `B`.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Theorems 4.15–4.17,
  pp. 53–55, for a nondegenerate pairing; the reduction to the quotients is written for Tau Ceti.
-/

public section

open Module Function

namespace LinearMap

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

section Descend

variable {N : Submodule 𝕜 X} {A : X →L[𝕜] X} {A' : X ⧸ N →L[𝕜] X ⧸ N}

/-- A vector lies in the nullspace of `1 - T` iff it is a fixed point of `T`. -/
private theorem mem_ker_one_sub_iff {R Z : Type*} [Ring R] [AddCommGroup Z] [Module R Z]
    [TopologicalSpace Z] [IsTopologicalAddGroup Z] {T : Z →L[R] Z} {z : Z} :
    z ∈ LinearMap.ker ((1 - T : Z →L[R] Z) : Z →ₗ[R] Z) ↔ T z = z := by
  rw [mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, sub_eq_zero,
    eq_comm]

/-- If `A x - x ∈ N` and `A` vanishes on `N`, then `A x` is a fixed point of `A`. -/
private theorem apply_apply_eq (hN : N ≤ LinearMap.ker (A : X →ₗ[𝕜] X)) {x : X}
    (hx : A x - x ∈ N) : A (A x) = A x := by
  have h := hN hx
  rwa [mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at h

variable (hA' : ∀ x, A' (Submodule.Quotient.mk x) = Submodule.Quotient.mk (A x))
include hA'

/-- The class of `x` is a fixed point of the descended operator iff `A x - x ∈ N`. -/
private theorem mk_mem_ker_one_sub_iff {x : X} :
    (Submodule.Quotient.mk x : X ⧸ N) ∈
        LinearMap.ker ((1 - A' : X ⧸ N →L[𝕜] X ⧸ N) : X ⧸ N →ₗ[𝕜] X ⧸ N) ↔ A x - x ∈ N := by
  rw [mem_ker_one_sub_iff, hA', Submodule.Quotient.eq]

variable (hN : N ≤ LinearMap.ker (A : X →ₗ[𝕜] X))
include hN

/-- Passing to the quotient is a bijection between the nullspaces of `1 - A` and `1 - A'`. -/
private theorem finrank_ker_one_sub_eq_descend :
    finrank 𝕜 (LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) =
      finrank 𝕜 (LinearMap.ker ((1 - A' : X ⧸ N →L[𝕜] X ⧸ N) : X ⧸ N →ₗ[𝕜] X ⧸ N)) := by
  let g := (N.mkQ ∘ₗ (LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)).subtype).codRestrict
    (LinearMap.ker ((1 - A' : X ⧸ N →L[𝕜] X ⧸ N) : X ⧸ N →ₗ[𝕜] X ⧸ N)) fun x =>
      (mk_mem_ker_one_sub_iff hA').2 (by
        rw [Submodule.subtype_apply, mem_ker_one_sub_iff.1 x.property, sub_self]
        exact N.zero_mem)
  have hg : ∀ x, (g x : X ⧸ N) = Submodule.Quotient.mk (x : X) := fun _ => rfl
  refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective g ⟨?_, ?_⟩)
  · refine (injective_iff_map_eq_zero g).2 fun x hx => Subtype.ext ?_
    have hxN : (x : X) ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero N, ← hg, hx, Submodule.coe_zero]
    rw [← mem_ker_one_sub_iff.1 x.property]
    exact hN hxN
  · rintro ⟨x', hx'⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N x'
    have hx := (mk_mem_ker_one_sub_iff hA').1 hx'
    exact ⟨⟨A x, mem_ker_one_sub_iff.2 (apply_apply_eq hN hx)⟩,
      Subtype.ext ((Submodule.Quotient.eq N).2 hx)⟩

/-- `φ - A φ = f` is solvable iff its class is solvable on the quotient. -/
private theorem exists_sub_eq_iff_descend (f : X) :
    (∃ φ, φ - A φ = f) ↔ ∃ φ', φ' - A' φ' = Submodule.Quotient.mk f := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨Submodule.Quotient.mk φ, by rw [hA', Submodule.Quotient.mk_sub]⟩
  · rintro ⟨φ', hφ'⟩
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective N φ'
    rw [hA', ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq] at hφ'
    have h := hN hφ'
    rw [mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_sub] at h
    refine ⟨f + A φ, ?_⟩
    rw [map_add, ← sub_eq_zero, ← h]
    abel

/-- `1 - A` is injective iff the descended `1 - A'` is. -/
private theorem injective_one_sub_iff_descend :
    Injective (1 - A : X →L[𝕜] X) ↔ Injective (1 - A' : X ⧸ N →L[𝕜] X ⧸ N) := by
  rw [← ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.coe_coe (1 - A'), ← ker_eq_bot,
    ← ker_eq_bot, Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  refine ⟨fun h x' hx' => ?_, fun h x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N x'
    have hx := (mk_mem_ker_one_sub_iff hA').1 hx'
    have h0 : A x = 0 := h _ (mem_ker_one_sub_iff.2 (apply_apply_eq hN hx))
    rw [h0, zero_sub, neg_mem_iff] at hx
    exact (Submodule.Quotient.mk_eq_zero N).2 hx
  · have hx' := mem_ker_one_sub_iff.1 hx
    have hmem : A x - x ∈ N := by
      rw [hx', sub_self]
      exact N.zero_mem
    have h0 := h _ ((mk_mem_ker_one_sub_iff hA').2 hmem)
    rw [← hx']
    exact hN ((Submodule.Quotient.mk_eq_zero N).1 h0)

end Descend

variable [CompleteSpace 𝕜]

/-- **The Fredholm alternative for a degenerate pairing.** Let `A` on `X` and `B` on `Y` be
compact operators adjoint for a bilinear pairing `P`, with `P (A x) y = P x (B y)`. Suppose the
left kernel `{x | P x = 0}` and the right kernel `{y | ∀ x, P x y = 0}` of `P` are closed, and
that `A` vanishes on the left kernel and `B` on the right kernel. Then `1 - A` is bijective iff
`1 - B` is, the nullspaces of `1 - A` and `1 - B` are finite dimensional of the same dimension,
and `φ - A φ = f` is solvable iff `P f ψ = 0` for every fixed point `ψ` of `B`. -/
theorem fredholm_alternative_of_ker_le_ker (P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜)
    (hX : IsClosed (LinearMap.ker P : Set X)) (hY : IsClosed (LinearMap.ker P.flip : Set Y))
    {A : X →L[𝕜] X} {B : Y →L[𝕜] Y} (hA : IsCompactOperator A) (hB : IsCompactOperator B)
    (hAB : ∀ x y, P (A x) y = P x (B y)) (hAk : LinearMap.ker P ≤ LinearMap.ker (A : X →ₗ[𝕜] X))
    (hBk : LinearMap.ker P.flip ≤ LinearMap.ker (B : Y →ₗ[𝕜] Y)) :
    (Bijective (1 - A : X →L[𝕜] X) ↔ Bijective (1 - B : Y →L[𝕜] Y)) ∧
      FiniteDimensional 𝕜 (LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) ∧
      FiniteDimensional 𝕜 (LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)) ∧
      finrank 𝕜 (LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) =
        finrank 𝕜 (LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)) ∧
      ∀ f : X, (∃ φ, φ - A φ = f) ↔ ∀ ψ, B ψ = ψ → P f ψ = 0 := by
  set N := LinearMap.ker P
  set M := LinearMap.ker P.flip
  set A' := N.liftQL (N.mkQL ∘L A) fun x hx => by simp [show A x = 0 from hAk hx]
  set B' := M.liftQL (M.mkQL ∘L B) fun y hy => by simp [show B y = 0 from hBk hy]
  have hA' : ∀ x, A' (Submodule.Quotient.mk x) = Submodule.Quotient.mk (A x) := fun _ => rfl
  have hB' : ∀ y, B' (Submodule.Quotient.mk y) = Submodule.Quotient.mk (B y) := fun _ => rfl
  have hA'c : IsCompactOperator A' := (hA.clm_comp N.mkQL).liftQL _
  have hB'c : IsCompactOperator B' := (hB.clm_comp M.mkQL).liftQL _
  set P' := P.liftQ₂ N M le_rfl le_rfl
  have hP'mk : ∀ x y, P' (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = P x y :=
    fun _ _ => rfl
  have hP' : P'.Nondegenerate := by
    refine ⟨fun x' hx' => ?_, fun y' hy' => ?_⟩
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N x'
      refine (Submodule.Quotient.mk_eq_zero N).2 (LinearMap.ext fun y => ?_)
      simpa [hP'mk] using hx' (Submodule.Quotient.mk y)
    · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective M y'
      refine (Submodule.Quotient.mk_eq_zero M).2 (LinearMap.ext fun x => ?_)
      simpa [hP'mk] using hy' (Submodule.Quotient.mk x)
  have hAB' : ∀ x' y', P' (A' x') y' = P' x' (B' y') := by
    intro x' y'
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N x'
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective M y'
    rw [hA', hB', hP'mk, hP'mk, hAB]
  obtain ⟨-, -, hrank⟩ := finrank_ker_one_sub_eq P' hP' hA'c hB'c hAB'
  have htfae := tfae_injective_surjective_one_sub P' hP' hA'c hB'c hAB'
  refine ⟨?_, hA.finiteDimensional_ker_one_sub, hB.finiteDimensional_ker_one_sub, ?_, fun f => ?_⟩
  · rw [Bijective, Bijective, and_iff_left_of_imp hA.surjective_one_sub_of_injective,
      and_iff_left_of_imp hB.surjective_one_sub_of_injective,
      injective_one_sub_iff_descend hA' hAk, injective_one_sub_iff_descend hB' hBk]
    exact htfae _ (by simp) _ (by simp)
  · rw [finrank_ker_one_sub_eq_descend hA' hAk, finrank_ker_one_sub_eq_descend hB' hBk, hrank]
  · rw [exists_sub_eq_iff_descend hA' hAk, (exists_fredholm_solution_iff_pairing P' hP' hA'c hB'c
      hAB').1]
    refine ⟨fun h ψ hψ => ?_, fun h ψ' hψ' => ?_⟩
    · simpa [hP'mk] using h (Submodule.Quotient.mk ψ) (by rw [hB', hψ])
    · obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective M ψ'
      rw [hB', Submodule.Quotient.eq] at hψ'
      have hψ : B ψ - ψ ∈ M := hψ'
      have h0 : P f (B ψ - ψ) = 0 := by
        simpa using LinearMap.congr_fun (LinearMap.mem_ker.1 hψ) f
      have h1 : P f ψ = P f (B ψ) - P f (B ψ - ψ) := by
        rw [map_sub]
        abel
      rw [hP'mk, h1, h0, h (B ψ) (apply_apply_eq hBk hψ), sub_zero]

end LinearMap
