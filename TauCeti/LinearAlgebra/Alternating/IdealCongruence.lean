/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Multilinear.Quotient

/-!
# Ideal congruences for multilinear and alternating maps

This file establishes congruence theorems modulo an ideal `I : Ideal R` for multilinear and
alternating maps over a commutative ring `R`.

## Main results

* `MultilinearMap.apply_update_mem_smul_span_range`: updating one coordinate of a multilinear map
  `f` by an element of `I • ⊤` lands in `I • Submodule.span R (Set.range f)`.
* `MultilinearMap.sub_mem_smul_span_range_of_sub_mem`: coordinatewise congruence modulo `I • ⊤`
  implies `f a - f b ∈ I • Submodule.span R (Set.range f)`.
* `AlternatingMap.map_eq_zero_of_mem_smul_span_range`: an additive map `φ` annihilating `r • ω m`
  for `r ∈ I` vanishes on `I • Submodule.span R (Set.range ω)`.
* `AlternatingMap.sub_det_smul_mem_smul_span_range` and
  `AlternatingMap.sub_smul_mem_smul_span_range_of_det_sub_mem`: if `f ≡ N g (mod I • ⊤)` and
  `N.det ≡ c (mod I)`, then `ω f - c • ω g ∈ I • Submodule.span R (Set.range ω)`.
* `AlternatingMap.map_apply_eq_map_smul_of_sub_mem`: under the same congruences, any additive map
  `φ` annihilating `r • ω m` for `r ∈ I` satisfies `φ (ω f) = φ (c • ω g)`.
* `AlternatingMap.sub_smul_mem_smul_span_range_pi` and
  `AlternatingMap.map_apply_eq_map_smul_pi_of_sub_mem`: specializations to coordinate spaces
  `κ → R` for finite `κ`.

## Provenance

Adapted and generalized from `New.Variety.grothendieckSymbol_transformation` in `grh-lean`
(https://github.com/lsernau/grh-lean at commit `e4a38e1fd292c45690e455458c58cca52d646a87`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean`.
-/

public section

namespace MultilinearMap

/-- Updating one coordinate of `f` by an element of `I • ⊤` lands in
`I • Submodule.span R (Set.range f)`. -/
theorem apply_update_mem_smul_span_range {R ι : Type*} [CommSemiring R] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {P : Type*} [AddCommMonoid P] [Module R P]
    (f : MultilinearMap (RingHom.id R) M P) (I : Ideal R) (m : ∀ i, M i) (i : ι) {x : M i}
    (hx : x ∈ I • (⊤ : Submodule R (M i))) :
    f (Function.update m i x) ∈ I • Submodule.span R (Set.range f) := by
  refine Submodule.smul_induction_on hx (fun r hr y _ ↦ ?_) (fun y z hy hz ↦ ?_)
  · rw [f.map_update_smul]
    exact Submodule.smul_mem_smul hr (Submodule.subset_span ⟨_, rfl⟩)
  · rw [f.map_update_add]
    exact Submodule.add_mem _ hy hz

/-- If `a i - b i ∈ I • ⊤` for every `i`, then `f a - f b ∈ I • Submodule.span R (Set.range f)`. -/
theorem sub_mem_smul_span_range_of_sub_mem {R ι : Type*} [CommRing R] [Finite ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {P : Type*} [AddCommGroup P] [Module R P]
    (f : MultilinearMap (RingHom.id R) M P) (I : Ideal R) {a b : ∀ i, M i}
    (h : ∀ i, a i - b i ∈ I • (⊤ : Submodule R (M i))) :
    f a - f b ∈ I • Submodule.span R (Set.range f) := by
  set S : Submodule R P := I • Submodule.span R (Set.range f)
  have hq : S.mkQ (f a) = S.mkQ (f b) := by
    refine MultilinearMap.apply_eq_of_mkQ_eq (S.mkQ.compMultilinearMap f)
      (fun i ↦ I • (⊤ : Submodule R (M i))) ?_ fun i ↦ (Submodule.Quotient.eq _).mpr (h i)
    intro _ m i x hx
    exact (Submodule.Quotient.mk_eq_zero S).mpr (f.apply_update_mem_smul_span_range I m i hx)
  exact (Submodule.Quotient.eq S).mp hq

end MultilinearMap

namespace AlternatingMap

/-- An additive map `φ : P →+ Q` annihilating `r • ω m` for `r ∈ I` vanishes on
`I • Submodule.span R (Set.range ω)`. -/
theorem map_eq_zero_of_mem_smul_span_range {R ι M P Q : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P] [AddCommMonoid Q]
    (ω : M [⋀^ι]→ₗ[R] P) (I : Ideal R) (φ : P →+ Q)
    (hφ : ∀ r ∈ I, ∀ m : ι → M, φ (r • ω m) = 0) {x : P}
    (hx : x ∈ I • Submodule.span R (Set.range ω)) :
    φ x = 0 := by
  refine Submodule.smul_induction_on hx (fun r hr y hy ↦ ?_)
    (fun u v hu hv ↦ by rw [map_add, hu, hv, add_zero])
  revert r
  refine Submodule.span_induction (fun _ ⟨m, hm⟩ r hr ↦ hm ▸ hφ r hr m)
    (fun _ _ ↦ by simp) (fun u v _ _ hu hv r hr ↦ by rw [smul_add, map_add, hu r hr, hv r hr,
      add_zero]) (fun s u _ hu r hr ↦ by rw [← mul_smul]; exact hu (r * s) (I.mul_mem_right s hr))
    hy

section CommRing

variable {R ι P : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [AddCommGroup P] [Module R P]

section Module

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- If `f i - ∑ j, N i j • g j ∈ I • ⊤` for all `i`, then
`ω f - N.det • ω g ∈ I • Submodule.span R (Set.range ω)`. -/
theorem sub_det_smul_mem_smul_span_range (ω : M [⋀^ι]→ₗ[R] P) (I : Ideal R) (N : Matrix ι ι R)
    {f g : ι → M} (h : ∀ i, f i - ∑ j, N i j • g j ∈ I • (⊤ : Submodule R M)) :
    ω f - N.det • ω g ∈ I • Submodule.span R (Set.range ω) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hdet : ω (fun i ↦ ∑ j, N i j • g j) = N.det • ω g := by
    have hmap := (ω.domDomCongr e).map_sum_smul (N.submatrix e.symm e.symm) (g ∘ e.symm)
    have hrew : (fun j : Fin (Fintype.card ι) ↦
          ∑ i, N.submatrix e.symm e.symm j i • (g ∘ e.symm) i) =
        (fun i ↦ ∑ j, N i j • g j) ∘ e.symm := by
      ext i
      exact e.symm.sum_comp (fun j ↦ N (e.symm i) j • g j)
    rw [hrew, domDomCongr_apply, domDomCongr_apply, Matrix.det_submatrix_equiv_self] at hmap
    simpa [Function.comp_assoc, e.symm_comp_self] using hmap
  rw [← hdet]
  exact ω.toMultilinearMap.sub_mem_smul_span_range_of_sub_mem I h

/-- If `f i - ∑ j, N i j • g j ∈ I • ⊤` for all `i` and `N.det - c ∈ I`, then
`ω f - c • ω g ∈ I • Submodule.span R (Set.range ω)`. -/
theorem sub_smul_mem_smul_span_range_of_det_sub_mem (ω : M [⋀^ι]→ₗ[R] P) (I : Ideal R)
    (N : Matrix ι ι R) {c : R} {f g : ι → M}
    (h : ∀ i, f i - ∑ j, N i j • g j ∈ I • (⊤ : Submodule R M)) (hc : N.det - c ∈ I) :
    ω f - c • ω g ∈ I • Submodule.span R (Set.range ω) := by
  have hsplit : ω f - c • ω g = (ω f - N.det • ω g) + (N.det - c) • ω g := by
    rw [sub_smul, sub_add_sub_cancel]
  exact hsplit ▸ Submodule.add_mem _ (ω.sub_det_smul_mem_smul_span_range I N h)
    (Submodule.smul_mem_smul hc (Submodule.subset_span ⟨g, rfl⟩))

/-- If `φ : P →+ Q` annihilates `r • ω m` for `r ∈ I`, then `f ≡ N g (mod I • ⊤)` and
`N.det ≡ c (mod I)` imply `φ (ω f) = φ (c • ω g)`. -/
theorem map_apply_eq_map_smul_of_sub_mem {Q : Type*} [AddCommGroup Q]
    (ω : M [⋀^ι]→ₗ[R] P) (I : Ideal R) (φ : P →+ Q)
    (hφ : ∀ r ∈ I, ∀ m : ι → M, φ (r • ω m) = 0)
    (N : Matrix ι ι R) {c : R} {f g : ι → M}
    (h : ∀ i, f i - ∑ j, N i j • g j ∈ I • (⊤ : Submodule R M)) (hc : N.det - c ∈ I) :
    φ (ω f) = φ (c • ω g) := by
  rw [← sub_eq_zero, ← map_sub]
  exact ω.map_eq_zero_of_mem_smul_span_range I φ hφ
    (ω.sub_smul_mem_smul_span_range_of_det_sub_mem I N h hc)

end Module

/-- Coordinate-space specialization of `sub_smul_mem_smul_span_range_of_det_sub_mem` for finite `κ`:
if `f i k - ∑ j, N i j * g j k ∈ I` and `N.det - c ∈ I`, then
`ω f - c • ω g ∈ I • Submodule.span R (Set.range ω)`. -/
theorem sub_smul_mem_smul_span_range_pi {κ : Type*} [Finite κ]
    (ω : (κ → R) [⋀^ι]→ₗ[R] P) (I : Ideal R) (N : Matrix ι ι R) {c : R} {f g : ι → κ → R}
    (h : ∀ i k, f i k - ∑ j, N i j * g j k ∈ I) (hc : N.det - c ∈ I) :
    ω f - c • ω g ∈ I • Submodule.span R (Set.range ω) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  refine ω.sub_smul_mem_smul_span_range_of_det_sub_mem I N (fun i ↦ ?_) hc
  have hdecomp : f i - ∑ j, N i j • g j =
      ∑ k : κ, (f i k - ∑ j, N i j * g j k) • Pi.single k (1 : R) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hdecomp]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem_smul (h i k) Submodule.mem_top

/-- Coordinate-space specialization of `map_apply_eq_map_smul_of_sub_mem` for finite `κ`: if
`φ : P →+ Q` annihilates `r • ω m` for `r ∈ I`, then `f i k ≡ ∑ j, N i j * g j k (mod I)` and
`N.det ≡ c (mod I)` imply `φ (ω f) = φ (c • ω g)`. -/
theorem map_apply_eq_map_smul_pi_of_sub_mem {κ Q : Type*} [Finite κ] [AddCommGroup Q]
    (ω : (κ → R) [⋀^ι]→ₗ[R] P) (I : Ideal R) (φ : P →+ Q)
    (hφ : ∀ r ∈ I, ∀ m : ι → κ → R, φ (r • ω m) = 0)
    (N : Matrix ι ι R) {c : R} {f g : ι → κ → R}
    (h : ∀ i k, f i k - ∑ j, N i j * g j k ∈ I) (hc : N.det - c ∈ I) :
    φ (ω f) = φ (c • ω g) := by
  rw [← sub_eq_zero, ← map_sub]
  exact ω.map_eq_zero_of_mem_smul_span_range I φ hφ
    (ω.sub_smul_mem_smul_span_range_pi I N h hc)

end CommRing

end AlternatingMap
