/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.DirectSum.Internal

/-!
# Degree tails in an internal direct sum

An integer-valued function on the indices defines a decreasing family of
submodules, formed by summing components above each natural cutoff. Membership
means that all components below the cutoff vanish, so these tails are separated.
The degree function need not be additive and the module need not be free. An injective linear
map preserving homogeneous components reflects degree tails, so tails can be compared through
homogeneous embeddings.

## Attribution

Adapted from `Mei/Algebra/DirectSum/Degree/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca` (Apache 2.0). The comparison of degree tails along an
injective homogeneous map, `LinearMap.comap_degreeTail_eq_of_injective`, is adapted from
`Mei/Algebra/DirectSum/Degree/Map.lean` in the same repository, commit
`9cf969cdee9748087aae45dbf4888a130890655c` (Apache 2.0). Original copyright and author credit
are retained.
-/

public section

namespace TauCeti.DirectSum

open _root_.DirectSum

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (ℳ : ι → Submodule R M) (d : ι → ℤ)

/-- The submodule supported in degrees at least `n`. -/
def degreeTail (n : ℕ) : Submodule R M := ⨆ i, ⨆ (_ : (n : ℤ) ≤ d i), ℳ i

/-- The degree tail is the sum of its homogeneous components. -/
theorem degreeTail_def (n : ℕ) :
    degreeTail ℳ d n = ⨆ i, ⨆ (_ : (n : ℤ) ≤ d i), ℳ i := (rfl)

/-- A component above the cutoff lies in the degree tail. -/
theorem le_degreeTail {n : ℕ} {i : ι} (hi : (n : ℤ) ≤ d i) : ℳ i ≤ degreeTail ℳ d n :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

/-- Increasing the degree of every component enlarges the tail at each fixed cutoff. -/
theorem degreeTail_mono_degree {d d' : ι → ℤ} {n : ℕ} (h : ∀ i, d i ≤ d' i) :
    degreeTail ℳ d n ≤ degreeTail ℳ d' n := by
  rw [degreeTail_def]
  exact iSup_le fun i ↦ iSup_le fun hi ↦ le_degreeTail ℳ d' (hi.trans (h i))

/-- Higher degree tails are smaller. -/
theorem degreeTail_antitone : Antitone (degreeTail ℳ d) := by
  intro m n hmn
  simp only [degreeTail_def, iSup_le_iff]
  intro i hi
  exact le_degreeTail ℳ d ((Int.ofNat_le.mpr hmn).trans hi)

variable [DecidableEq ι] [Decomposition ℳ]

/-- The degree-zero tail is the whole module if all negative components vanish. -/
@[simp]
theorem degreeTail_zero (hneg : ∀ i, d i < 0 → ℳ i = ⊥) : degreeTail ℳ d 0 = ⊤ := by
  apply top_unique
  rw [← (Decomposition.isInternal ℳ).submodule_iSup_eq_top]
  apply iSup_le
  intro i
  by_cases hi : 0 ≤ d i
  · exact le_degreeTail ℳ d (by exact_mod_cast hi)
  · rw [hneg i (lt_of_not_ge hi)]
    exact bot_le

/-- An element is in a degree tail exactly when its lower components vanish. -/
theorem mem_degreeTail_iff {n : ℕ} {x : M} :
    x ∈ degreeTail ℳ d n ↔ ∀ i, d i < n → (decompose ℳ x i : M) = 0 := by
  constructor
  · intro hx i hi
    rw [degreeTail_def] at hx
    refine Submodule.iSup_induction _ (motive := fun x => (decompose ℳ x i : M) = 0) hx
      (fun j x hx => ?_) (by simp) (fun x y hx hy => by simp [hx, hy])
    refine Submodule.iSup_induction _ (motive := fun x => (decompose ℳ x i : M) = 0) hx
      (fun hj x hx => ?_) (by simp) (fun x y hx hy => by simp [hx, hy])
    exact decompose_of_mem_ne ℳ hx (by intro h; subst j; omega)
  · intro hx
    classical
    rw [← sum_support_decompose ℳ x]
    apply Submodule.sum_mem
    intro i _
    by_cases hd : (n : ℤ) ≤ d i
    · exact le_degreeTail ℳ d hd (decompose ℳ x i).property
    · rw [hx i (lt_of_not_ge hd)]
      exact Submodule.zero_mem _

/-- Degree tails are saturated: a scalar that acts injectively can be cancelled in them. -/
theorem smul_mem_degreeTail_iff {r : R} (hr : IsSMulRegular M r) {n : ℕ} {x : M} :
    r • x ∈ degreeTail ℳ d n ↔ x ∈ degreeTail ℳ d n := by
  simp only [mem_degreeTail_iff, decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
  exact forall₂_congr fun i _ => ⟨fun h => hr (by simpa using h), fun h => by rw [h, smul_zero]⟩

/-- Degree tails of an internal direct sum are separated. -/
theorem iInf_degreeTail_eq_bot : (⨅ n : ℕ, degreeTail ℳ d n) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  apply (decomposeLinearEquiv ℳ).injective
  apply _root_.DirectSum.ext
  intro i
  apply Subtype.ext
  have hxi : x ∈ degreeTail ℳ d ((d i).toNat + 1) :=
    (iInf_le (fun n => degreeTail ℳ d n) ((d i).toNat + 1)) hx
  have hi := (mem_degreeTail_iff ℳ d).mp hxi i (by omega)
  simpa only [decomposeLinearEquiv_apply, decompose_zero,
    _root_.DirectSum.zero_apply, ZeroMemClass.coe_zero] using hi

/-- In an external direct sum `⨁ i, N i`, graded by its summands, an element lies in the degree
tail of cutoff `n` exactly when its coordinates `x i` of degree `d i < n` vanish. -/
theorem mem_degreeTail_summand_iff {N : ι → Type*} [∀ i, AddCommMonoid (N i)]
    [∀ i, Module R (N i)] {n : ℕ} {x : ⨁ i, N i} :
    x ∈ degreeTail (summand R N) d n ↔ ∀ i, d i < n → x i = 0 := by
  simp only [mem_degreeTail_iff, coe_decompose_summand, map_eq_zero_iff _ (of_injective _)]

end TauCeti.DirectSum

namespace LinearMap

variable {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [DecidableEq ι]

/-- The preimage of a degree tail under an injective linear map preserving homogeneous components
is the corresponding degree tail of the source. -/
theorem comap_degreeTail_eq_of_injective (f : M →ₗ[R] N)
    (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (𝓝 : ι → Submodule R N) [DirectSum.Decomposition 𝓝]
    (hf : Function.Injective f) (hhom : ∀ i x, x ∈ ℳ i → f x ∈ 𝓝 i) (d : ι → ℤ) (k : ℕ) :
    (TauCeti.DirectSum.degreeTail 𝓝 d k).comap f = TauCeti.DirectSum.degreeTail ℳ d k := by
  ext x
  simp only [Submodule.mem_comap, TauCeti.DirectSum.mem_degreeTail_iff]
  have hproj (i : ι) : f (DirectSum.decompose ℳ x i : M) =
      (DirectSum.decompose 𝓝 (f x) i : N) :=
    DirectSum.map_decompose_shift ℳ 𝓝 f.toAddMonoidHom _root_.id Function.injective_id hhom i x
  refine ⟨fun hx i hi => hf ?_, fun hx i hi => ?_⟩
  · rw [hproj, hx i hi, map_zero]
  · rw [← hproj, hx i hi, map_zero]

end LinearMap
