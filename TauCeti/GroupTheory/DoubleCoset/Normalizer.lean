/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset

import Mathlib.Tactic.Group

/-!
# Double cosets at a normalizing element

A double coset `ΓgΓ` is in general a union of several cosets on either side. When `g`
normalizes `Γ` it is a *single* coset, and the two sides agree:

`ΓgΓ = Γ(gΓg⁻¹)g = ΓΓg = Γg`.

The same computation applies to two subgroups: if `gKg⁻¹ ⊆ H`, then `HgK = H(gKg⁻¹)g = Hg`. In
`GL₂(ℚ)`, for `dM ∣ N` the matrix `diag(d, 1)` conjugates `Γ₀(N)` into `Γ₀(M)`, so the double
coset `Γ₀(M) diag(d, 1) Γ₀(N)` of a degeneracy map between the levels `N` and `M` is the single
right coset `Γ₀(M) diag(d, 1)`.

This file records that collapse, together with the observation that a double coset at a
normalizing element consists of normalizing elements. Both are used wherever a Hecke double
coset attached to an element of the normalizer has to be recognised as a single coset — for
`Γ₁(N) ⊴ Γ₀(N)`, this is what makes the diamond operators double-coset operators.

## Main results

* `DoubleCoset.doubleCoset_eq_rightCoset_of_conj_mem`: `HgK = Hg` when `gKg⁻¹ ⊆ H`.
* `DoubleCoset.doubleCoset_eq_rightCoset_of_mem_normalizer`: `ΓgΓ = Γg` for `g` normalizing `Γ`.
* `DoubleCoset.mem_normalizer_of_mem_doubleCoset`: every element of such a `ΓgΓ` again
  normalizes `Γ`, so the collapse propagates to any representative of the double coset.
* `DoubleCoset.mem_rightCoset_conj_iff_of_mem_normalizer`,
  `DoubleCoset.conj_mem_doubleCoset_conj_iff_of_mem_normalizer`: conjugation by `g` in the
  normalizer carries the right cosets `Γa` and the double cosets `HaK` (`g` normalizing `H` and
  `K`) to the right and double cosets of the conjugate `g⁻¹ag`.
* `DoubleCoset.mul_mem_doubleCoset_mul_iff_of_mem_normalizer`: right multiplication by `g` in the
  normalizer of `K` carries `HaK` to `H(ag)K`.
* `DoubleCoset.doubleCoset_conj_eq_iUnion_rightCosets_conj_iff` and
  `DoubleCoset.injective_rightCoset_conj_iff`: conjugation by a normalizing element preserves
  and reflects right-coset decompositions and distinctness of their cosets.
-/

public section

open MulOpposite

open scoped Pointwise

namespace DoubleCoset

variable {G : Type*} [Group G] {Γ : Subgroup G} {g : G}

/-- **A double coset `HgK` with `gKg⁻¹ ⊆ H` is the single right coset `Hg`.** The right-hand
factor `b` of `a * g * b` is absorbed into `H` by rewriting `g * b = (g * b * g⁻¹) * g`. -/
theorem doubleCoset_eq_rightCoset_of_conj_mem {H K : Subgroup G}
    (hg : ∀ k ∈ K, g * k * g⁻¹ ∈ H) : doubleCoset g H K = op g • (H : Set G) := by
  ext x
  rw [mem_doubleCoset, mem_rightCoset_iff]
  refine ⟨?_, fun hx ↦ ⟨x * g⁻¹, hx, 1, K.one_mem, by simp⟩⟩
  rintro ⟨a, ha, b, hb, rfl⟩
  have hrw : a * (g * b * g⁻¹) = a * g * b * g⁻¹ := by group
  exact hrw ▸ H.mul_mem ha (hg b hb)

/-- **A double coset at a normalizing element is a single right coset**: the case `H = K = Γ`
of `doubleCoset_eq_rightCoset_of_conj_mem`.

The left-coset form is the same statement, `Γ g Γ = g Γ`, read through `gΓ = Γg`; only the
right-coset form is stated, because that is the handedness in which Hecke operators decompose
a double coset. -/
theorem doubleCoset_eq_rightCoset_of_mem_normalizer (hg : g ∈ Subgroup.normalizer (Γ : Set G)) :
    doubleCoset g Γ Γ = op g • (Γ : Set G) :=
  doubleCoset_eq_rightCoset_of_conj_mem fun k ↦ (Subgroup.mem_normalizer_iff.mp hg k).mp

/-- **A double coset at a normalizing element consists of normalizing elements.** Every
`a * g * b` with `a, b ∈ Γ` lies in the normalizer of `Γ`, which contains both `Γ` and `g`.
Consequently `doubleCoset_eq_rightCoset_of_mem_normalizer` applies to *any* representative of
the double coset, not only to the chosen `g`. -/
theorem mem_normalizer_of_mem_doubleCoset (hg : g ∈ Subgroup.normalizer (Γ : Set G)) {x : G}
    (hx : x ∈ doubleCoset g Γ Γ) : x ∈ Subgroup.normalizer (Γ : Set G) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hx
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.le_normalizer ha) hg)
    (Subgroup.le_normalizer hb)

/-- **Conjugation by a normalizing element carries right cosets to right cosets**:
`x ∈ Γ(g⁻¹ag)` exactly when `gxg⁻¹ ∈ Γa`. -/
theorem mem_rightCoset_conj_iff_of_mem_normalizer (hg : g ∈ Subgroup.normalizer (Γ : Set G))
    (a x : G) : x ∈ op (g⁻¹ * a * g) • (Γ : Set G) ↔ g * x * g⁻¹ ∈ op a • (Γ : Set G) := by
  rw [mem_rightCoset_iff, mem_rightCoset_iff, SetLike.mem_coe, SetLike.mem_coe,
    Subgroup.mem_normalizer_iff.mp hg]
  exact iff_of_eq (congrArg (· ∈ Γ) (by group))

/-- **Conjugation by an element normalizing both flanks carries double cosets to double
cosets**: `g⁻¹xg ∈ H(g⁻¹ag)K` exactly when `x ∈ HaK`. -/
theorem conj_mem_doubleCoset_conj_iff_of_mem_normalizer {H K : Subgroup G}
    (hH : g ∈ Subgroup.normalizer (H : Set G)) (hK : g ∈ Subgroup.normalizer (K : Set G))
    (a x : G) : g⁻¹ * x * g ∈ doubleCoset (g⁻¹ * a * g) H K ↔ x ∈ doubleCoset a H K := by
  simp only [mem_doubleCoset, SetLike.mem_coe]
  constructor
  · rintro ⟨h, hh, h', hh', he⟩
    refine ⟨g * h * g⁻¹, (Subgroup.mem_normalizer_iff.mp hH h).mp hh,
      g * h' * g⁻¹, (Subgroup.mem_normalizer_iff.mp hK h').mp hh', ?_⟩
    calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
      _ = g * h * g⁻¹ * a * (g * h' * g⁻¹) := by rw [he]; group
  · rintro ⟨h, hh, h', hh', rfl⟩
    exact ⟨g⁻¹ * h * g, (Subgroup.mem_normalizer_iff''.mp hH h).mp hh,
      g⁻¹ * h' * g, (Subgroup.mem_normalizer_iff''.mp hK h').mp hh', by group⟩

/-- **Right multiplication by an element normalizing the right flank carries double cosets to
double cosets**: `xg ∈ H(ag)K` exactly when `x ∈ HaK`. -/
theorem mul_mem_doubleCoset_mul_iff_of_mem_normalizer {H : Set G} {K : Subgroup G}
    (hK : g ∈ Subgroup.normalizer (K : Set G)) (a x : G) :
    x * g ∈ doubleCoset (a * g) H K ↔ x ∈ doubleCoset a H K := by
  simp only [mem_doubleCoset, SetLike.mem_coe]
  constructor
  · rintro ⟨h, hh, k, hk, he⟩
    refine ⟨h, hh, g * k * g⁻¹, (Subgroup.mem_normalizer_iff.mp hK k).mp hk, ?_⟩
    rw [eq_mul_inv_of_mul_eq he]
    group
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact ⟨h, hh, g⁻¹ * k * g, (Subgroup.mem_normalizer_iff''.mp hK k).mp hk, by group⟩

/-- **Conjugation by an element normalizing both flanks preserves right-coset
decompositions**: `H(g⁻¹ag)K = ⋃ᵢ H(g⁻¹rᵢg)` exactly when `HaK = ⋃ᵢ Hrᵢ`. -/
theorem doubleCoset_conj_eq_iUnion_rightCosets_conj_iff {H K : Subgroup G} {a : G}
    (hH : g ∈ Subgroup.normalizer (H : Set G))
    (hK : g ∈ Subgroup.normalizer (K : Set G)) {ι : Sort*} (r : ι → G) :
    doubleCoset (g⁻¹ * a * g) H K = ⋃ i, op (g⁻¹ * r i * g) • (H : Set G) ↔
      doubleCoset a H K = ⋃ i, op (r i) • (H : Set G) := by
  -- both conjugated sets are preimages under conjugation `x ↦ gxg⁻¹`, a bijection
  have hdc : doubleCoset (g⁻¹ * a * g) H K = MulAut.conj g ⁻¹' doubleCoset a H K := by
    ext x
    have hx : g⁻¹ * (g * x * g⁻¹) * g = x := by group
    rw [Set.mem_preimage, MulAut.conj_apply,
      ← conj_mem_doubleCoset_conj_iff_of_mem_normalizer hH hK a, hx]
  have hcosets : ⋃ i, op (g⁻¹ * r i * g) • (H : Set G) =
      MulAut.conj g ⁻¹' ⋃ i, op (r i) • (H : Set G) := by
    rw [Set.preimage_iUnion]
    refine Set.iUnion_congr fun i ↦ Set.ext fun x ↦ ?_
    rw [Set.mem_preimage, MulAut.conj_apply, mem_rightCoset_conj_iff_of_mem_normalizer hH]
  rw [hdc, hcosets]
  exact (Set.preimage_injective.mpr (MulAut.conj g).surjective).eq_iff

/-- **Conjugation by a normalizing element preserves distinctness of right cosets**: the cosets
`Γ(g⁻¹rᵢg)` are pairwise distinct exactly when the cosets `Γrᵢ` are. -/
theorem injective_rightCoset_conj_iff {ι : Sort*} (r : ι → G)
    (hg : g ∈ Subgroup.normalizer (Γ : Set G)) :
    (Function.Injective fun i ↦ op (g⁻¹ * r i * g) • (Γ : Set G)) ↔
      Function.Injective fun i ↦ op (r i) • (Γ : Set G) := by
  -- each conjugated coset is the preimage of `Γrᵢ` under conjugation `x ↦ gxg⁻¹`, a bijection
  have hcoset : (fun i ↦ op (g⁻¹ * r i * g) • (Γ : Set G)) =
      Set.preimage (MulAut.conj g) ∘ fun i ↦ op (r i) • (Γ : Set G) := by
    ext i x
    rw [Function.comp_apply, Set.mem_preimage, MulAut.conj_apply,
      mem_rightCoset_conj_iff_of_mem_normalizer hg]
  rw [hcoset]
  exact (Set.preimage_injective.mpr (MulAut.conj g).surjective).of_comp_iff _

end DoubleCoset
