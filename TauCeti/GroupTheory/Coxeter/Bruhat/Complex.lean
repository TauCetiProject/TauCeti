/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.BigOperators
public import TauCeti.GroupTheory.Coxeter.Bruhat.Sign

/-!
# The complex of a family of modules along the Bruhat order

Let `cs : CoxeterSystem M W` be a Coxeter system, and let `C w` be modules indexed by the elements
of `W`, with maps `f u w : C w → C u`. For signs `ε u w`, the map
`CoxeterSystem.bruhatDifferential` goes from the direct sum of the `C w` over the elements of
length `i + 1` to the direct sum over the elements of length `i`. Its component `C w → C u` is
`ε u w • f u w` when `u ≤ w` in the Bruhat order, and zero otherwise. If the maps compose along the
chains `u ≤ v ≤ w` of consecutive lengths and the signs are balanced
(`CoxeterSystem.IsBalancedSign`), two consecutive differentials compose to zero: the two elements
between `u` and `w` with `ℓ w = ℓ u + 2` contribute with opposite signs
(`CoxeterSystem.IsBalancedSign.sum_mul_eq_zero`).

This is the shape of the Bernstein–Gelfand–Gelfand resolution, where `C w` is the Verma module of
highest weight `w·lam`.

## Main definitions

* `CoxeterSystem.bruhatLevel`: the elements of a given length below a given element.
* `CoxeterSystem.bruhatDifferential`: the differential.

## Main results

* `CoxeterSystem.component_bruhatDifferential_lof`: the components of the differential.
* `CoxeterSystem.bruhatDifferential_comp_bruhatDifferential`: the differential squares to zero.

## References

* J. Bernstein, I. M. Gelfand and S. I. Gelfand, *Differential operators on the base affine space
  and a study of 𝔤-modules*, in *Lie Groups and their Representations* (Budapest, 1971), Halsted
  (1975), 21–64, §10.
* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §§6.1–6.3.
-/

public section

open scoped DirectSum

namespace CoxeterSystem

variable {B W A : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Semiring A]
  {C : W → Type*} [∀ w, AddCommGroup (C w)] [∀ w, Module A (C w)]

local prefix:100 "ℓ" => cs.length

/-- The elements of length `i` below `w` in the Bruhat order. -/
noncomputable def bruhatLevel (w : W) (i : ℕ) : Finset {u : W // ℓ u = i} :=
  (cs.finite_setOf_bruhatLE w).toFinset.subtype (ℓ · = i)

/-- An element of length `i` lies in `CoxeterSystem.bruhatLevel cs w i` exactly when it lies below
`w` in the Bruhat order. -/
@[simp]
theorem mem_bruhatLevel {w : W} {i : ℕ} {u : {u : W // ℓ u = i}} :
    u ∈ cs.bruhatLevel w i ↔ cs.BruhatLE u w := by
  simp [bruhatLevel]

/-- The identity is the only element of length zero below `w`. -/
@[simp]
theorem bruhatLevel_zero (w : W) : cs.bruhatLevel w 0 = {⟨1, cs.length_one⟩} := by
  ext ⟨u, hu⟩
  obtain rfl := cs.length_eq_zero_iff.mp hu
  exact iff_of_true (cs.mem_bruhatLevel.mpr (cs.one_bruhatLE w)) (Finset.mem_singleton_self _)

/-- **The differential of the Bruhat complex**, from the direct sum of the `C w` over the elements
of length `i + 1` to the direct sum over the elements of length `i`. Its component `C w → C u` is
`ε u w • f u w` when `u ≤ w` in the Bruhat order, and zero otherwise. -/
noncomputable def bruhatDifferential (f : ∀ u w, C w →ₗ[A] C u) (ε : W → W → ℤˣ) (i : ℕ) :
    (⨁ w : {w : W // ℓ w = i + 1}, C w) →ₗ[A] ⨁ u : {u : W // ℓ u = i}, C u :=
  letI := Classical.decEq {w : W // ℓ w = i + 1}
  letI := Classical.decEq {u : W // ℓ u = i}
  DirectSum.toModule A _ _ fun w ↦ ∑ u ∈ cs.bruhatLevel w i,
    (ε u w : ℤ) • DirectSum.lof A _ (fun u : {u : W // ℓ u = i} ↦ C u) u ∘ₗ f u w

variable {f : ∀ u w, C w →ₗ[A] C u} {ε : W → W → ℤˣ} {i : ℕ}

/-- The differential on the summand `C w`: the sum, over the elements `u ≤ w` of length `i`, of
`ε u w • f u w`. -/
@[simp]
theorem bruhatDifferential_lof [h₁ : DecidableEq {w : W // ℓ w = i + 1}]
    [h₂ : DecidableEq {u : W // ℓ u = i}] (w : {w : W // ℓ w = i + 1}) (x : C w) :
    cs.bruhatDifferential f ε i (DirectSum.lof A _ (fun w : {w : W // ℓ w = i + 1} ↦ C w) w x) =
      ∑ u ∈ cs.bruhatLevel w i,
        (ε u w : ℤ) • DirectSum.lof A _ (fun u : {u : W // ℓ u = i} ↦ C u) u (f u w x) := by
  obtain rfl : h₁ = Classical.decEq _ := Subsingleton.elim _ _
  obtain rfl : h₂ = Classical.decEq _ := Subsingleton.elim _ _
  rw [bruhatDifferential, DirectSum.toModule_lof]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

/-- The component `C w → C u` of the differential is `ε u w • f u w` if `u ≤ w` in the Bruhat
order, and zero otherwise. -/
theorem component_bruhatDifferential_lof [DecidableEq {w : W // ℓ w = i + 1}]
    (w : {w : W // ℓ w = i + 1}) (u : {u : W // ℓ u = i}) [Decidable (cs.BruhatLE u w)]
    (x : C w) :
    DirectSum.component A _ (fun u : {u : W // ℓ u = i} ↦ C u) u (cs.bruhatDifferential f ε i
      (DirectSum.lof A _ (fun w : {w : W // ℓ w = i + 1} ↦ C w) w x)) =
      if cs.BruhatLE u w then (ε u w : ℤ) • f u w x else 0 := by
  classical
  rw [bruhatDifferential_lof, map_sum]
  simp only [map_zsmul, DirectSum.component.of, smul_dite, smul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem u (cs.mem_bruhatLevel.mpr h) fun v _ hv ↦
      dite_eq_right hv]
    simp
  · refine Finset.sum_eq_zero fun v hv ↦ dite_eq_right ?_
    rintro rfl
    exact h (cs.mem_bruhatLevel.mp hv)

/-- **The Bruhat complex is a complex.** If the maps compose along the chains `u ≤ v ≤ w` of
consecutive lengths and the signs are balanced, two consecutive differentials compose to zero. -/
theorem bruhatDifferential_comp_bruhatDifferential (hε : cs.IsBalancedSign ε)
    (hf : ∀ ⦃u v w⦄, cs.BruhatLE u v → cs.BruhatLE v w → ℓ v = ℓ u + 1 → ℓ w = ℓ v + 1 →
      f u v ∘ₗ f v w = f u w) (i : ℕ) :
    cs.bruhatDifferential f ε i ∘ₗ cs.bruhatDifferential f ε (i + 1) = 0 := by
  classical
  refine DirectSum.linearMap_ext A fun w ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, bruhatDifferential_lof, map_sum, map_zsmul, Finset.smul_sum,
    smul_smul, LinearMap.zero_comp, LinearMap.zero_apply]
  -- Exchange the sums: the coefficient of the `u`-component is a sum of products of two signs.
  rw [Finset.sum_comm' (t' := cs.bruhatLevel w i)
    (s' := fun u ↦ (cs.bruhatLevel w (i + 1)).filter (cs.BruhatLE u.val ·.val)) fun v u ↦ ?_]
  · refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hsum : ∑ v ∈ (cs.bruhatLevel w (i + 1)).filter (cs.BruhatLE u.val ·.val),
        (ε v w * ε u v : ℤ) = 0 := by
      have hw : ℓ w.val = ℓ u.val + 2 := by rw [w.property, u.property]
      rw [← hε.sum_mul_eq_zero hw]
      refine Finset.sum_nbij (·.val) (fun v hv ↦ ?_) Subtype.val_injective.injOn (fun v hv ↦ ?_)
        fun v _ ↦ mul_comm _ _
      · rw [Finset.mem_filter, mem_bruhatLevel] at hv
        simpa [v.property, u.property] using hv.symm
      · simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
        exact ⟨⟨v, hv.2.trans (by rw [u.property])⟩, by simpa using hv.1.symm, rfl⟩
    rw [← zero_smul ℤ (DirectSum.lof A _ (fun u : {u : W // ℓ u = i} ↦ C u) u (f u w x)), ← hsum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mem_filter, mem_bruhatLevel] at hv
    rw [← hf hv.2 hv.1 (by rw [v.property, u.property]) (by rw [w.property, v.property]),
      LinearMap.comp_apply]
  · simp only [mem_bruhatLevel, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h ↦ h.1⟩

end CoxeterSystem
