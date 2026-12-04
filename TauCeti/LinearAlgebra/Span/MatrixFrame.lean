/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.Algebra.Module.Submodule.Saturation
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Spans of matrix-framed families

Module-theoretic properties of a finite family `n : ι → X` framed relative to `L : (ι → A) →ₗ[A] X`
by `τ • n i = L (Qᵀ i)`, together with saturation comparison, semilinear stability, coefficient and
divisibility detection via `M * Z = algebraMap A B c • 1`, and descent of spans from `A` to `S`
along an additive map `f : A →+ S` with `f 1 = 1` that transfers linear relations.

These results support frame-type comparisons between a framed lattice and the image of a coordinate
map up to bounded torsion, as in frame theorems for Kisin modules.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/FrameTheorem.lean`.
-/

public section
namespace TauCeti
open Matrix Pointwise

section MatrixFrame
variable {A X ι : Type*} [CommSemiring A] [AddCommMonoid X] [Module A X]

/-- If `τ • n i = L (Qᵀ i)` for every `i`, then `τ • ∑ i, t i • n i = L (Q *ᵥ t)`. -/
theorem smul_sum_eq_map_mulVec [Fintype ι] {L : (ι → A) →ₗ[A] X} {Q : Matrix ι ι A} {τ : A}
    {n : ι → X} (hn : ∀ i, τ • n i = L (Qᵀ i)) (t : ι → A) : τ • ∑ i, t i • n i = L (Q *ᵥ t) := by
  rw [Finset.smul_sum, Matrix.mulVec_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm, hn i, ← map_smul]; congr 1; ext j
  simp [mul_comm]

/-- If `τ • n i = L (Qᵀ i)`, then `τ` maps `Submodule.span A (Set.range n)` into `range L`. -/
theorem smul_mem_range_of_mem_span [Finite ι] {L : (ι → A) →ₗ[A] X} {Q : Matrix ι ι A} {τ : A}
    {n : ι → X} (hn : ∀ i, τ • n i = L (Qᵀ i)) {x : X} (hx : x ∈ Submodule.span A (Set.range n)) :
    τ • x ∈ LinearMap.range L := by
  have := Fintype.ofFinite ι
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hx
  exact ⟨Q *ᵥ t, (smul_sum_eq_map_mulVec hn t).symm⟩

/-- If `τ • n i = L (Qᵀ i)`, `Q * Q' = (τ * τ') • 1`, and `τ` is regular on `X`, then `τ'` maps
`LinearMap.range L` into `Submodule.span A (Set.range n)`. -/
theorem smul_mem_span_of_mem_range [Fintype ι] [DecidableEq ι] {L : (ι → A) →ₗ[A] X}
    {Q Q' : Matrix ι ι A} {τ τ' : A} {n : ι → X} (hn : ∀ i, τ • n i = L (Qᵀ i))
    (hQ : Q * Q' = (τ * τ') • 1) (hreg : IsSMulRegular X τ) {x : X} (hx : x ∈ LinearMap.range L) :
    τ' • x ∈ Submodule.span A (Set.range n) := by
  obtain ⟨α, rfl⟩ := hx
  refine (Submodule.mem_span_range_iff_exists_fun A).mpr ⟨Q' *ᵥ α, hreg ?_⟩; dsimp only
  rw [smul_sum_eq_map_mulVec hn, Matrix.mulVec_mulVec, hQ, Matrix.smul_mulVec, Matrix.one_mulVec,
    map_smul, mul_smul]

/-- Under `Q * Q' = (τ * τ') • 1` with `τ, τ' ∈ M` and `τ` regular on `X`, `span A (range n)` and
`LinearMap.range L` have the same `M`-saturation. -/
theorem saturation_span_eq_saturation_range [Fintype ι] [DecidableEq ι] {L : (ι → A) →ₗ[A] X}
    {Q Q' : Matrix ι ι A} {τ τ' : A} {n : ι → X} {M : Submonoid A} (hτ : τ ∈ M) (hτ' : τ' ∈ M)
    (hn : ∀ i, τ • n i = L (Qᵀ i)) (hQ : Q * Q' = (τ * τ') • 1) (hreg : IsSMulRegular X τ) :
    Submodule.saturation M (Submodule.span A (Set.range n)) =
      Submodule.saturation M (LinearMap.range L) :=
  Submodule.saturation_eq_of_smul_le hτ hτ' (fun _ ↦ smul_mem_range_of_mem_span hn)
    (fun _ ↦ smul_mem_span_of_mem_range hn hQ hreg)

/-- Semilinear stability of `Submodule.span S (Set.range n)` under `E • φX`. -/
theorem smul_apply_mem_span_range [Fintype ι] {S : Type*} [CommSemiring S] [Algebra S A]
    [Module S X] [IsScalarTower S A X] {φS : S →+* S} {φA : A →+* A}
    (hφ : ∀ s, φA (algebraMap S A s) = algebraMap S A (φS s)) {φX : X →ₛₗ[φA] X}
    {L : (ι → A) →ₗ[A] X} (hφL : ∀ u, φX (L u) = L (φA ∘ u)) {Q : Matrix ι ι A}
    {B : Matrix ι ι S} {τ v E : A} {n : ι → X} (hn : ∀ i, τ • n i = L (Qᵀ i))
    (hφQ : Q.map φA = v • (Q * B.map (algebraMap S A))) (hφτ : φA τ = E * τ * v)
    (hreg : IsSMulRegular X (τ * v)) {x : X} (hx : x ∈ Submodule.span S (Set.range n)) :
    E • φX x ∈ Submodule.span S (Set.range n) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hx
  refine (Submodule.mem_span_range_iff_exists_fun S).mpr ⟨B *ᵥ (φS ∘ c), hreg ?_⟩; dsimp only
  have h1 : (τ * v) • ∑ i, (B *ᵥ (φS ∘ c)) i • n i =
      v • L (Q *ᵥ (algebraMap S A ∘ (B *ᵥ (φS ∘ c)))) := by
    rw [mul_comm, mul_smul, ← smul_sum_eq_map_mulVec hn]; simp [algebraMap_smul]
  have h2 : (τ * v) • (E • φX (∑ i, c i • n i)) = φX (L (Q *ᵥ (algebraMap S A ∘ c))) := by
    have hsum : ∑ i, c i • n i = ∑ i, (algebraMap S A ∘ c) i • n i := by simp [algebraMap_smul]
    rw [← smul_sum_eq_map_mulVec hn, map_smulₛₗ, hφτ, smul_smul, ← hsum]
    congr 1; ring
  rw [h1, h2, hφL, ← map_smul, ← Matrix.smul_mulVec]; congr 1; ext j
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, hφ]
  have hQ_entry (k : ι) : φA (Q j k) = v * ∑ l, Q j l * algebraMap S A (B l k) := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hφQ j) k
  simp_rw [hQ_entry, Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
end MatrixFrame

section CoefficientDetection
variable {A B Y X ι : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring Y]
  [Algebra A B] [Algebra B Y] [Algebra A Y] [IsScalarTower A B Y]
  [AddCommMonoid X] [Module A X] [Fintype ι] [DecidableEq ι]

/-- Coefficient detection into a `B`-submodule `W` via `M * Z = algebraMap A B c • 1`. -/
theorem algebraMap_mul_mem_of_forall_apply_mem {M Z : Matrix ι ι B} {c : A} {d : B}
    (hMZ : M * Z = algebraMap A B c • 1) {F : Set (X →ₗ[A] Y)} {W : Submodule B Y}
    {n : ι → X} {t : ι → A}
    (hσ : ∀ ν, ∃ σ ∈ F, d • σ (∑ j, t j • n j) = algebraMap B Y ((Z *ᵥ (algebraMap A B ∘ t)) ν))
    (hW : ∀ μ ∈ F, μ (∑ j, t j • n j) ∈ W) (i : ι) : algebraMap A Y (c * t i) ∈ W := by
  choose σ hσF hσeq using hσ
  have hmem : ∑ ν, M i ν • (d • σ ν (∑ j, t j • n j)) ∈ W :=
    W.sum_mem fun ν _ ↦ W.smul_mem (M i ν) (W.smul_mem d (hW (σ ν) (hσF ν)))
  have heq : ∑ ν, M i ν • (d • σ ν (∑ j, t j • n j)) = algebraMap A Y (c * t i) := by
    simp_rw [hσeq, Algebra.smul_def, ← map_mul, ← map_sum]
    have hmul : (M *ᵥ (Z *ᵥ (algebraMap A B ∘ t))) i = algebraMap A B (c * t i) := by
      rw [Matrix.mulVec_mulVec, hMZ, Matrix.smul_mulVec, Matrix.one_mulVec]; simp [map_mul]
    rw [IsScalarTower.algebraMap_apply A B Y, ← hmul, Matrix.mulVec, dotProduct]
  exact heq ▸ hmem

/-- `A'`-linear independence of `n : ι → X'` from the testing-functional pairing. -/
theorem linearIndependent_of_forall_exists_apply_eq {A' X' : Type*} [CommRing A'] [Algebra A' B]
    [Algebra A' Y] [IsScalarTower A' B Y] [AddCommGroup X'] [Module A' X']
    {M Z : Matrix ι ι B} {c : A'} {d : B} (hMZ : M * Z = algebraMap A' B c • 1)
    (hc : ∀ a : A', algebraMap A' Y (c * a) = 0 → a = 0) {n : ι → X'}
    (hσ : ∀ ν, ∃ σ : X' →ₗ[A'] Y, ∀ t : ι → A',
      d • σ (∑ j, t j • n j) = algebraMap B Y ((Z *ᵥ (algebraMap A' B ∘ t)) ν)) :
    LinearIndependent A' n := by
  refine Fintype.linearIndependent_iff.mpr fun t ht i ↦ hc (t i) ?_
  simpa using algebraMap_mul_mem_of_forall_apply_mem (F := Set.univ) (W := ⊥) hMZ
    (fun ν ↦ (hσ ν).imp fun σ h ↦ ⟨trivial, h t⟩) (fun μ _ ↦ by simp [ht]) i

/-- Divisibility detection `x ∈ δ • Submodule.span A (Set.range n)` via testing functionals. -/
theorem mem_smul_span_of_forall_apply_mem_span_singleton {M Z : Matrix ι ι B} {c δ e : A} {d : B}
    (hMZ : M * Z = algebraMap A B c • 1) (hBY : Function.Injective (algebraMap B Y))
    (h_cancel : ∀ r : A, algebraMap A B δ ∣ algebraMap A B (c * (e * r)) → δ ∣ r)
    {F : Set (X →ₗ[A] Y)} {n : ι → X}
    (hσ : ∀ ν, ∃ σ ∈ F, ∀ t : ι → A,
      d • σ (∑ j, t j • n j) = algebraMap B Y ((Z *ᵥ (algebraMap A B ∘ t)) ν))
    {x : X} (hx : x ∈ Submodule.span A (Set.range n))
    (hF : ∀ μ ∈ F, e • μ x ∈ Submodule.span B {algebraMap A Y δ}) :
    x ∈ δ • Submodule.span A (Set.range n) := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hx
  have hdvd (i : ι) : δ ∣ t i := by
    have hmem := algebraMap_mul_mem_of_forall_apply_mem (t := fun j ↦ e * t j)
      (W := Submodule.span B {algebraMap A Y δ}) hMZ
      (fun ν ↦ (hσ ν).imp fun σ ⟨h1, h2⟩ ↦ ⟨h1, h2 _⟩)
      (fun μ hμ ↦ by simpa [Finset.smul_sum, mul_smul, map_smul] using hF μ hμ) i
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hmem
    refine h_cancel (t i) ⟨y, hBY ?_⟩
    rw [← IsScalarTower.algebraMap_apply A B Y, ← hy, Algebra.smul_def, map_mul, mul_comm,
      ← IsScalarTower.algebraMap_apply A B Y]
  choose u hu using hdvd
  refine ⟨∑ i, u i • n i, Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [DistribSMul.toLinearMap_apply, smul_smul, ← hu i]
end CoefficientDetection

/-- Descending membership from `Submodule.span A (Set.range n)` to the `S`-span
`Submodule.span S (Set.range n)` when an additive map `f : A →+ S` with `f 1 = 1` turns
`A`-linear relations among elements of `V` into `S`-linear relations. -/
theorem mem_span_range_of_mem_span_range_of_relation_transfer {S A X ι : Type*} [Ring S] [Ring A]
    [AddCommGroup X] [Module S X] [Module A X] [Fintype ι]
    {V : Set X} {n : ι → X} (hn : ∀ i, n i ∈ V) {f : A →+ S} (hf1 : f 1 = 1)
    (htransfer : ∀ (w : Option ι → X) (c : Option ι → A),
      (∀ o, w o ∈ V) → ∑ o, c o • w o = 0 → ∑ o, f (c o) • w o = 0)
    {x : X} (hxV : x ∈ V) (hx : x ∈ Submodule.span A (Set.range n)) :
    x ∈ Submodule.span S (Set.range n) := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hx
  have hrel := htransfer (Option.elim · (∑ i, t i • n i) n) (Option.elim · (-1) t)
    (fun o ↦ match o with | none => hxV | some i => hn i) (by simp [Fintype.sum_option])
  refine (Submodule.mem_span_range_iff_exists_fun S).mpr ⟨fun i ↦ f (t i), ?_⟩
  rw [Fintype.sum_option] at hrel; simpa [map_neg, hf1, add_eq_zero_iff_eq_neg'] using hrel

end TauCeti
