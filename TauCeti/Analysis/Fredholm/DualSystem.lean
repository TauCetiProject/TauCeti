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
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory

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
fixed points of `B` gives the dimension count and the solvability criterion. Since the pairing
need not be continuous, `T` factors through a continuous projection onto the finite-dimensional
nullspace of `1 - A`, supplied by the Hahn–Banach theorem.

## Main results

* `TauCeti.exists_sub_add_eq_of_isCompactOperator`: the finite-rank modification of `1 - A`.
* `LinearMap.SeparatingRight.exists_linearMap_apply_eq`: for a pairing separating the points of
  `Y`, the functionals on a finite-dimensional subspace of `Y` are pairings, chosen linearly.
* `TauCeti.pairing_sub_apply_eq_zero`: the range of `1 - A` annihilates the fixed points of `B`.
* `TauCeti.finrank_ker_one_sub_le`: the nullspace of `1 - B` has at most the dimension of that
  of `1 - A`.
* `TauCeti.finrank_ker_one_sub_eq`: Fredholm's first theorem.
* `TauCeti.exists_sub_eq_iff_pairing`, `TauCeti.exists_fredholm_solution_iff_pairing`: Fredholm's
  second theorem.
* `TauCeti.injective_one_sub_of_surjective_one_sub`: surjectivity of `1 - A` gives injectivity
  of `1 - B`.
* `TauCeti.tfae_injective_surjective_one_sub`: the Fredholm alternative.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Definitions 4.1, 4.2 and 4.5,
  pp. 45–46, Lemma 4.14, p. 52, and Theorems 4.15–4.17, pp. 53–55.

The solvability criterion is adapted from `exists_fredholm_solution_iff_pairing` in
`NASC/IntegralEquations/Fredholm.lean` of the lean-NASC project
(https://github.com/bjbraams/lean-NASC), which proves it on Banach spaces from the index-zero
theorem; here the finite-rank modification removes completeness.
-/

public section

namespace TauCeti

open Module

section General

variable {R M N : Type*}

/-- For adjoint maps, the range of `1 - A` annihilates the fixed points of `B`. -/
theorem pairing_sub_apply_eq_zero [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {P : M →ₗ[R] N →ₗ[R] R} {A : M → M} {B : N → N}
    (hAB : ∀ x y, P (A x) y = P x (B y)) (x : M) {y : N} (hy : B y = y) :
    P (x - A x) y = 0 := by
  rw [map_sub, LinearMap.sub_apply, hAB, hy, sub_self]

/-- A vector lies in the nullspace of `1 - B` exactly when it is a fixed point of `B`. -/
theorem mem_ker_one_sub_iff [Ring R] [TopologicalSpace N] [AddCommGroup N]
    [IsTopologicalAddGroup N] [Module R N] {B : N →L[R] N} {y : N} :
    y ∈ LinearMap.ker ((1 - B : N →L[R] N) : N →ₗ[R] N) ↔ B y = y := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, sub_eq_zero,
    eq_comm]

/-- If `1 - A` is surjective, then `1 - B` is injective, for `B` adjoint to `A` and a pairing
that separates the points of the space of `B`. No compactness is needed. -/
theorem injective_one_sub_of_surjective_one_sub [CommRing R] [TopologicalSpace M]
    [AddCommGroup M] [IsTopologicalAddGroup M] [Module R M] [TopologicalSpace N] [AddCommGroup N]
    [IsTopologicalAddGroup N] [Module R N] {P : M →ₗ[R] N →ₗ[R] R} {A : M →L[R] M}
    {B : N →L[R] N} (hP : P.SeparatingRight) (hAB : ∀ x y, P (A x) y = P x (B y))
    (hA : Function.Surjective (1 - A : M →L[R] M)) : Function.Injective (1 - B : N →L[R] N) := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ hP y fun x ↦ ?_
  obtain ⟨φ, rfl⟩ := hA x
  have hBy : B y = y := mem_ker_one_sub_iff.mp hy
  simpa using pairing_sub_apply_eq_zero hAB φ hBy

/-- If a pairing separates the points of `N`, every linear functional on a finite-dimensional
subspace `V` of `N` is a pairing `P x`, with `x` depending linearly on the functional. -/
theorem _root_.LinearMap.SeparatingRight.exists_linearMap_apply_eq {K : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {P : M →ₗ[K] N →ₗ[K] K}
    (hP : P.SeparatingRight) (V : Submodule K N) [FiniteDimensional K V] :
    ∃ ρ : Dual K V →ₗ[K] M, ∀ ℓ (v : V), P (ρ ℓ) v = ℓ v := by
  let β : M →ₗ[K] Dual K V := P.compl₂ V.subtype
  have hβ : Function.Surjective β := LinearMap.flip_injective_iff₂.mp <|
    (injective_iff_map_eq_zero _).mpr fun v hv ↦ Subtype.ext <| hP _ fun x ↦ by
      simpa [β] using LinearMap.congr_fun hv x
  obtain ⟨ρ, hρ⟩ := β.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hβ)
  exact ⟨ρ, fun ℓ v ↦ LinearMap.congr_fun (LinearMap.congr_fun hρ ℓ) v⟩

end General

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **Kress's finite-rank modification.** Let `A` be compact, let `β` be a linear map vanishing on
the range of `1 - A` with a linear right inverse `ρ`, and let `ι` be injective on the nullspace
of `1 - A`. Then every `b` is `x - A x + ρ (ι φ)` for some `x` and some fixed point `φ` of `A`;
applying `β` shows `β b = ι φ`. -/
theorem exists_sub_add_eq_of_isCompactOperator {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    {A : X →L[𝕜] X} (hA : IsCompactOperator A) (β : X →ₗ[𝕜] W) (hβ : ∀ x, β (x - A x) = 0)
    (ρ : W →ₗ[𝕜] X) (hρ : ∀ w, β (ρ w) = w)
    (ι : LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X) →ₗ[𝕜] W) (hι : Function.Injective ι)
    (b : X) :
    ∃ (x : X) (φ : LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)), x - A x + ρ (ι φ) = b := by
  have : FiniteDimensional 𝕜 (LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) :=
    hA.finiteDimensional_ker_one_sub
  obtain ⟨Q, hQ⟩ := Submodule.ClosedComplemented.of_finiteDimensional
    (LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X))
  have : ProperSpace (LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) :=
    FiniteDimensional.proper_rclike 𝕜 _
  let T : X →L[𝕜] X := LinearMap.toContinuousLinearMap (ρ ∘ₗ ι) ∘L Q
  have hT : IsCompactOperator T :=
    (isCompactOperator_of_locallyCompactSpace_dom Q).clm_comp
      (LinearMap.toContinuousLinearMap (ρ ∘ₗ ι))
  have hTx (x : X) : T x = ρ (ι (Q x)) := rfl
  have happly (x : X) : (1 - (A - T) : X →L[𝕜] X) x = x - A x + ρ (ι (Q x)) := by
    rw [sub_apply, one_apply_eq_self, sub_apply, hTx, sub_sub_eq_add_sub, sub_add_eq_add_sub]
  have hinj : Function.Injective (1 - (A - T) : X →L[𝕜] X) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    rw [happly] at hx
    have hβx : β (x - A x + ρ (ι (Q x))) = 0 := by rw [hx, map_zero]
    rw [map_add, hβ, zero_add, hρ] at hβx
    have hQx : Q x = 0 := hι (hβx.trans (map_zero ι).symm)
    rw [hQx, map_zero, map_zero, add_zero] at hx
    have hxN : x ∈ LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X) := by
      rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self]
    have h := congrArg Subtype.val (hQ ⟨x, hxN⟩)
    rw [hQx] at h
    exact h.symm
  obtain ⟨x, hx⟩ := (hA.sub hT).surjective_one_sub_of_injective hinj b
  exact ⟨x, Q x, by rw [← happly, hx]⟩

variable {P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜} {A : X →L[𝕜] X} {B : Y →L[𝕜] Y}

/-- **The nullspace of `1 - B` is no larger than that of `1 - A`**, for `A` compact, `B` adjoint
to `A`, and a pairing that separates the points of `Y`. When the nullspace of `1 - B` is infinite
dimensional the inequality holds by the convention `finrank = 0`. -/
theorem finrank_ker_one_sub_le (hP : P.SeparatingRight) (hA : IsCompactOperator A)
    (hAB : ∀ x y, P (A x) y = P x (B y)) :
    finrank 𝕜 (LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)) ≤
      finrank 𝕜 (LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)) := by
  set V := LinearMap.ker ((1 - B : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)
  set N := LinearMap.ker ((1 - A : X →L[𝕜] X) : X →ₗ[𝕜] X)
  by_cases hV : FiniteDimensional 𝕜 V
  swap
  · rw [finrank_of_infinite_dimensional hV]
    exact Nat.zero_le _
  have : FiniteDimensional 𝕜 N := hA.finiteDimensional_ker_one_sub
  by_contra! hlt
  obtain ⟨ι, hι⟩ := (finrank_le_iff_exists_linearMap (R := 𝕜) (M := N)
    (M' := Dual 𝕜 V)).mp (by rw [Subspace.dual_finrank_eq]; exact hlt.le)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ ∉ LinearMap.range ι := by
    by_contra! h
    have hrange := LinearMap.finrank_range_le ι
    rw [show LinearMap.range ι = ⊤ from eq_top_iff.mpr fun ℓ _ ↦ h ℓ, finrank_top,
      Subspace.dual_finrank_eq] at hrange
    exact hlt.not_ge hrange
  obtain ⟨ρ, hρ⟩ := hP.exists_linearMap_apply_eq V
  let β : X →ₗ[𝕜] Dual 𝕜 V := P.compl₂ V.subtype
  have hβ (x : X) : β (x - A x) = 0 := LinearMap.ext fun v ↦
    pairing_sub_apply_eq_zero hAB x (mem_ker_one_sub_iff.mp v.property)
  obtain ⟨x, φ, hx⟩ := exists_sub_add_eq_of_isCompactOperator hA β hβ ρ
    (fun w ↦ LinearMap.ext (hρ w)) ι hι (ρ ℓ)
  refine hℓ ⟨φ, LinearMap.ext fun v ↦ ?_⟩
  have h := congrArg (fun z ↦ P z v) hx
  simpa only [map_add, LinearMap.add_apply, hρ, pairing_sub_apply_eq_zero hAB x
    (mem_ker_one_sub_iff.mp v.property), zero_add] using h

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
    le_antisymm ?_ (finrank_ker_one_sub_le hP.2 hA hAB)⟩
  exact finrank_ker_one_sub_le (P := P.flip) (LinearMap.flip_separatingRight.mpr hP.1) hB
    fun y x ↦ (hAB x y).symm

/-- **Fredholm's second theorem**, one half: for compact operators `A` and `B` adjoint in a
nondegenerate dual system, `φ - A φ = f` is solvable exactly when `P f ψ = 0` for every fixed
point `ψ` of `B`. -/
theorem exists_sub_eq_iff_pairing (hP : P.Nondegenerate) (hA : IsCompactOperator A)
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
  obtain ⟨ρ, hρ⟩ := hP.2.exists_linearMap_apply_eq V
  let β : X →ₗ[𝕜] Dual 𝕜 V := P.compl₂ V.subtype
  have hβ (x : X) : β (x - A x) = 0 := LinearMap.ext fun v ↦
    pairing_sub_apply_eq_zero hAB x (mem_ker_one_sub_iff.mp v.property)
  obtain ⟨x, φ, hx⟩ := exists_sub_add_eq_of_isCompactOperator hA β hβ ρ
    (fun w ↦ LinearMap.ext (hρ w)) ι hι f
  have hφ : φ = 0 := hι <| LinearMap.ext fun v ↦ by
    have h := congrArg (fun z ↦ P z v) hx
    simp only [map_add, LinearMap.add_apply, hρ, pairing_sub_apply_eq_zero hAB x
      (mem_ker_one_sub_iff.mp v.property), zero_add, hf v (mem_ker_one_sub_iff.mp v.property)] at h
    rw [map_zero, LinearMap.zero_apply]
    simpa using h
  refine ⟨x, ?_⟩
  rwa [hφ, map_zero, map_zero, add_zero] at hx

/-- **Fredholm's second theorem.** For compact operators `A` and `B` adjoint in a nondegenerate
dual system, the range of `1 - A` is the annihilator of the nullspace of `1 - B`, and the range
of `1 - B` is the annihilator of the nullspace of `1 - A`. -/
theorem exists_fredholm_solution_iff_pairing (P : X →ₗ[𝕜] Y →ₗ[𝕜] 𝕜) (hP : P.Nondegenerate)
    {A : X →L[𝕜] X} {B : Y →L[𝕜] Y} (hA : IsCompactOperator A) (hB : IsCompactOperator B)
    (hAB : ∀ x y, P (A x) y = P x (B y)) :
    (∀ f : X, (∃ φ, φ - A φ = f) ↔ ∀ ψ, B ψ = ψ → P f ψ = 0) ∧
      ∀ g : Y, (∃ ψ, ψ - B ψ = g) ↔ ∀ φ, A φ = φ → P φ g = 0 :=
  ⟨exists_sub_eq_iff_pairing hP hA hB hAB,
    exists_sub_eq_iff_pairing (P := P.flip) ⟨LinearMap.flip_separatingLeft.mpr hP.2,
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
  tfae_have 2 → 3 := injective_one_sub_of_surjective_one_sub hP.2 hAB
  tfae_have 3 → 4 := hB.surjective_one_sub_of_injective
  tfae_have 4 → 1 := injective_one_sub_of_surjective_one_sub (P := P.flip)
    (LinearMap.flip_separatingRight.mpr hP.1) fun y x ↦ (hAB x y).symm
  tfae_finish

end TauCeti
