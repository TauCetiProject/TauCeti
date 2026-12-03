/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.Algebra.Module.Submodule.Saturation
import Mathlib.LinearAlgebra.Finsupp.Span

/-!
# Saturation comparison and functional descent for submodules

This file extends `TauCeti.Algebra.Module.Submodule.Saturation` with comparison, semilinear
invariance, and functional-descent criteria for saturated submodules and subring spans.

## Main results

* `Submodule.saturation_le_of_smul_le` and `Submodule.saturation_eq_of_smul_le`: if an element of
  `M` multiplies `P` into `Q`, then `P.saturation M ≤ Q.saturation M` (and symmetrically for
  equality).
* `Submodule.map_mem_saturation_of_dvd`: a `σ`-semilinear endomorphism preserving `P` preserves
  `P.saturation M` whenever every `σ r` (`r ∈ M`) divides some element of `M`.
* `Submodule.mem_of_mem_saturation_of_functional_dvd`: membership in `P` for an element of
  `P.saturation M` whose scaled functional values lie in a subring `B`, provided `M` acts regularly
  and the functional family detects `M`-divisibility in `P`.
* `Submodule.apply_sum_sub_retract_smul_eq_zero` and
  `Submodule.mem_span_subring_of_functional_descent`: descent from an `A`-span to an `S`-span via
  an additive retraction fixing a subalgebra `SB` and a separating family of `A`-linear functionals.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/FrameTheorem.lean` (`saturateBy_tau_span_kisinModule`,
`mem_kisinAinf_of_crysForms`, `apply_sum_sub_coord₀_smul_eq_zero_of_mem_crysForms`,
`mem_kisinModule_iff_crysForms`, and `smul_mem_kisinAinf`).
-/

public section

namespace Submodule

section CommSemiring

variable {R X : Type*} [CommSemiring R] [AddCommMonoid X] [Module R X]

/-- If `r ∈ M` multiplies every vector of `P` into `Q`, then `P.saturation M ≤ Q.saturation M`. -/
theorem saturation_le_of_smul_le {P Q : Submodule R X} {M : Submonoid R} {r : R} (hr : r ∈ M)
    (h : ∀ x ∈ P, r • x ∈ Q) : P.saturation M ≤ Q.saturation M := by
  intro x hx
  obtain ⟨a, ha, hax⟩ := mem_saturation_iff.mp hx
  exact mem_saturation_iff.mpr ⟨r * a, M.mul_mem hr ha, by rw [mul_smul]; exact h _ hax⟩

/-- If `r, s ∈ M` multiply `P` into `Q` and `Q` into `P` respectively, then `P` and `Q` have the
same `M`-saturation. -/
theorem saturation_eq_of_smul_le {P Q : Submodule R X} {M : Submonoid R} {r s : R}
    (hr : r ∈ M) (hs : s ∈ M) (hPQ : ∀ x ∈ P, r • x ∈ Q) (hQP : ∀ x ∈ Q, s • x ∈ P) :
    P.saturation M = Q.saturation M :=
  le_antisymm (saturation_le_of_smul_le hr hPQ) (saturation_le_of_smul_le hs hQP)

/-- A `σ`-semilinear endomorphism preserving `P` also preserves `P.saturation M`, provided every
`σ r` with `r ∈ M` divides some element of `M`. -/
theorem map_mem_saturation_of_dvd {P : Submodule R X} {M : Submonoid R} {σ : R →+* R}
    (f : X →ₛₗ[σ] X) (hf : ∀ x ∈ P, f x ∈ P)
    (hM : ∀ r ∈ M, ∃ s ∈ M, σ r ∣ s) {x : X} (hx : x ∈ P.saturation M) :
    f x ∈ P.saturation M := by
  obtain ⟨r, hr, hrx⟩ := mem_saturation_iff.mp hx
  obtain ⟨s, hs, hdvd⟩ := hM r hr
  refine mem_saturation_of_smul_mem hdvd hs (mem_saturation_of_mem ?_)
  rw [← map_smulₛₗ]
  exact hf _ hrx

/-- If `x ∈ P.saturation M`, every element of `M` acts regularly on `X`, a family `F` of `R`-linear
functionals detects `M`-divisibility in `P` after scaling by `c`, and `c • μ x` lies in the image
of `B` for all `μ ∈ F`, then `x ∈ P`. -/
theorem mem_of_mem_saturation_of_functional_dvd {B Y : Type*} [CommSemiring B]
    [CommSemiring Y] [Algebra R Y] [Algebra B Y] {P : Submodule R X} {M : Submonoid R}
    {F : Set (X →ₗ[R] Y)} {c : R} {x : X} (hx : x ∈ P.saturation M)
    (hreg : ∀ r ∈ M, IsSMulRegular X r)
    (hdiv : ∀ r ∈ M, ∀ y ∈ P,
      (∀ μ ∈ F, c • μ y ∈ Submodule.span B {algebraMap R Y r}) → ∃ w ∈ P, r • w = y)
    (hval : ∀ μ ∈ F, ∃ s : B, c • μ x = algebraMap B Y s) :
    x ∈ P := by
  obtain ⟨r, hr, hrx⟩ := mem_saturation_iff.mp hx
  obtain ⟨w, hw, hw_eq⟩ := hdiv r hr (r • x) hrx fun μ hμ ↦ by
    obtain ⟨s, hs⟩ := hval μ hμ
    refine Submodule.mem_span_singleton.mpr ⟨s, ?_⟩
    rw [map_smul, smul_comm c r, hs, Algebra.smul_def, Algebra.smul_def, mul_comm]
  exact hreg r hr hw_eq ▸ hw

end CommSemiring

section FunctionalDescent

variable {S A B Y X : Type*} [CommSemiring S] [CommRing A] [CommRing B] [CommRing Y]
  [Algebra S A] [Algebra A B] [Algebra B Y] [Algebra S B] [Algebra A Y]
  [IsScalarTower S A B] [IsScalarTower A B Y] [AddCommGroup X] [Module A X]

/-- If `ext : B →+ B` fixes a subalgebra `SB` and sends `algebraMap A B a * w` (`w ∈ SB`) to
`algebraMap S B (coord a) * w`, and if `μ : X →ₗ[A] Y` maps `c₁ • v i` and
`c₂ • ∑ i ∈ s, u i • v i` into `SB`, then `μ` annihilates
`∑ i ∈ s, (u i - algebraMap S A (coord (u i))) • v i`. -/
theorem apply_sum_sub_retract_smul_eq_zero {ι : Type*} {SB : Subalgebra S B} {coord : A → S}
    {ext : B →+ B}
    (hext_mul : ∀ (a : A), ∀ w ∈ SB, ext (algebraMap A B a * w) = algebraMap S B (coord a) * w)
    (hext_fix : ∀ y ∈ SB, ext y = y) (hBY : Function.Injective (algebraMap B Y))
    {c₁ c₂ : A} (hc₁ : algebraMap A B c₁ ∈ SB) (hc₂ : algebraMap A B c₂ ∈ SB)
    (hreg : IsSMulRegular Y (c₁ * c₂)) {μ : X →ₗ[A] Y} {s : Finset ι} {v : ι → X} {u : ι → A}
    (hv : ∀ i ∈ s, ∃ q ∈ SB, c₁ • μ (v i) = algebraMap B Y q)
    (hu : ∃ t ∈ SB, c₂ • μ (∑ i ∈ s, u i • v i) = algebraMap B Y t) :
    μ (∑ i ∈ s, (u i - algebraMap S A (coord (u i))) • v i) = 0 := by
  have hq' (i : ι) : ∃ q : B, i ∈ s → q ∈ SB ∧ c₁ • μ (v i) = algebraMap B Y q := by
    by_cases hi : i ∈ s
    · exact (hv i hi).imp fun _ h _ ↦ h
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose q hq using hq'
  obtain ⟨t, ht_mem, ht⟩ := hu
  let w : ι → B := fun i ↦ algebraMap A B c₂ * q i
  have hw_mem (i : ι) (hi : i ∈ s) : w i ∈ SB := SB.mul_mem hc₂ (hq i hi).left
  have h_val (r : ι → A) : (c₁ * c₂) • μ (∑ i ∈ s, r i • v i) =
      algebraMap B Y (∑ i ∈ s, algebraMap A B (r i) * w i) := by
    rw [map_sum, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_smul, mul_smul, smul_comm c₂ (r i), smul_comm c₁ (r i), smul_comm c₁ c₂,
      (hq i hi).right, map_mul, map_mul, ← IsScalarTower.algebraMap_apply A B Y, Algebra.smul_def,
      Algebra.smul_def, ← IsScalarTower.algebraMap_apply A B Y]
  have h_eq : ∑ i ∈ s, algebraMap A B (u i) * w i = algebraMap A B c₁ * t := by
    apply hBY
    rw [← h_val, mul_smul, ht, map_mul, ← IsScalarTower.algebraMap_apply A B Y, Algebra.smul_def]
  have h_fix : ∑ i ∈ s, algebraMap S B (coord (u i)) * w i =
      ∑ i ∈ s, algebraMap A B (u i) * w i := by
    calc ∑ i ∈ s, algebraMap S B (coord (u i)) * w i
        = ∑ i ∈ s, ext (algebraMap A B (u i) * w i) :=
          Finset.sum_congr rfl fun i hi ↦ (hext_mul (u i) (w i) (hw_mem i hi)).symm
      _ = ext (∑ i ∈ s, algebraMap A B (u i) * w i) := (map_sum ext _ s).symm
      _ = ∑ i ∈ s, algebraMap A B (u i) * w i := by rw [h_eq, hext_fix _ (SB.mul_mem hc₁ ht_mem)]
  apply hreg
  dsimp only
  rw [smul_zero, h_val]
  simp only [map_sub, ← IsScalarTower.algebraMap_apply S A B, sub_mul, Finset.sum_sub_distrib,
    h_fix, sub_self, map_zero]

/-- Functional descent from an `A`-span to an `S`-span: if `x ∈ span A (range v)` and a separating
family `F` of `A`-linear functionals maps `c₁ • v i` and `c₂ • x` into a subalgebra `SB` fixed by
an additive retraction `ext`, then `x ∈ span S (range v)`. -/
theorem mem_span_subring_of_functional_descent {ι : Type*} [Module S X] [IsScalarTower S A X]
    {SB : Subalgebra S B} {coord : A → S} {ext : B →+ B}
    (hext_mul : ∀ (a : A), ∀ w ∈ SB, ext (algebraMap A B a * w) = algebraMap S B (coord a) * w)
    (hext_fix : ∀ y ∈ SB, ext y = y) (hBY : Function.Injective (algebraMap B Y))
    {c₁ c₂ : A} (hc₁ : algebraMap A B c₁ ∈ SB) (hc₂ : algebraMap A B c₂ ∈ SB)
    (hreg : IsSMulRegular Y (c₁ * c₂)) {F : Set (X →ₗ[A] Y)} {v : ι → X} {x : X}
    (hx : x ∈ Submodule.span A (Set.range v))
    (hsep : ∀ y ∈ Submodule.span A (Set.range v), (∀ μ ∈ F, μ y = 0) → y = 0)
    (hv : ∀ μ ∈ F, ∀ i : ι, ∃ q ∈ SB, c₁ • μ (v i) = algebraMap B Y q)
    (hval : ∀ μ ∈ F, ∃ t ∈ SB, c₂ • μ x = algebraMap B Y t) :
    x ∈ Submodule.span S (Set.range v) := by
  obtain ⟨u, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := A)).mp hx
  have h_mem : ∑ i ∈ u.support, (u i - algebraMap S A (coord (u i))) • v i ∈
      Submodule.span A (Set.range v) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_diff : ∑ i ∈ u.support, (u i - algebraMap S A (coord (u i))) • v i = 0 :=
    hsep _ h_mem fun μ hμ ↦ apply_sum_sub_retract_smul_eq_zero hext_mul hext_fix hBY hc₁ hc₂ hreg
      (fun i _ ↦ hv μ hμ i) (hval μ hμ)
  have h_eq : ∑ i ∈ u.support, u i • v i = ∑ i ∈ u.support, coord (u i) • v i := by
    simpa only [sub_smul, Finset.sum_sub_distrib, algebraMap_smul, sub_eq_zero] using h_diff
  rw [Finsupp.sum, h_eq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end FunctionalDescent

end Submodule

end
