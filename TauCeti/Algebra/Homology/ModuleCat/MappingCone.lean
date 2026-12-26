/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Scalars killing the cohomology of a mapping cone of modules

Let `φ : C ⟶ D` be a map of `ℤ`-graded cochain complexes of `R`-modules. A cocycle of degree `m`
of the mapping cone of `φ` is a cocycle `z` of `C` of degree `m + 1` together with an element `w`
of `Dᵐ` such that `φ z = d w`, up to the sign of `z`. This file expresses in terms of such pairs
that a scalar kills the cohomology of the mapping cone.

## Main results

* `CochainComplex.forall_smul_homology_mappingCone_eq_zero_iff`: a scalar `r` kills
  `Hᵐ(mappingCone φ)` exactly when for all pairs `(z, w)` with `d z = 0` and `φ z = d w` there are
  `c` and `v` with `d c = r • z` and `φ c = r • w + d v`.

## References

* K. Česnavičius, T. Koshikawa, *The `A_inf`-cohomology in the semistable case*, Compositio Math.
  155 (2019), arXiv:1710.06145, Lemma 3.18.
-/

public section

open CategoryTheory HomologicalComplex

namespace CochainComplex

universe v u

variable {R : Type u} [CommRing R] {C D : CochainComplex (ModuleCat.{v} R) ℤ}

/-- The component in `C` of the differential of the mapping cone. -/
private lemma fst_d_mappingCone (φ : C ⟶ D) {i j k : ℤ} (hij : i + 1 = j) (hjk : j + 1 = k)
    (x : (mappingCone φ).X i) :
    (mappingCone.fst φ).val.v j k hjk ((mappingCone φ).d i j x) =
      -C.d j k ((mappingCone.fst φ).val.v i j hij x) := by
  simpa using ConcreteCategory.congr_hom (mappingCone.d_fst_v φ i j k hij hjk) x

/-- The component in `D` of the differential of the mapping cone. -/
private lemma snd_d_mappingCone (φ : C ⟶ D) {i j : ℤ} (hij : i + 1 = j)
    (x : (mappingCone φ).X i) :
    (mappingCone.snd φ).v j j (add_zero j) ((mappingCone φ).d i j x) =
      φ.f j ((mappingCone.fst φ).val.v i j hij x) +
        D.d i j ((mappingCone.snd φ).v i i (add_zero i) x) := by
  simpa using ConcreteCategory.congr_hom (mappingCone.d_snd_v φ i j hij) x

/-- The component in `C` of the element of the mapping cone with components `a` and `b`. -/
private lemma fst_inl_add_inr (φ : C ⟶ D) {i j : ℤ} (hij : i + 1 = j) (a : C.X j) (b : D.X i) :
    (mappingCone.fst φ).val.v i j hij
      ((mappingCone.inl φ).v j i (by lia) a + (mappingCone.inr φ).f i b) = a := by
  rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, mappingCone.inl_v_fst_v,
    mappingCone.inr_f_fst_v]
  simp

/-- The component in `D` of the element of the mapping cone with components `a` and `b`. -/
private lemma snd_inl_add_inr (φ : C ⟶ D) {i j : ℤ} (hij : i + 1 = j) (a : C.X j) (b : D.X i) :
    (mappingCone.snd φ).v i i (add_zero i)
      ((mappingCone.inl φ).v j i (by lia) a + (mappingCone.inr φ).f i b) = b := by
  rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, mappingCone.inl_v_snd_v,
    mappingCone.inr_f_snd_v]
  simp

/-- An element of the mapping cone is determined by its two components. -/
private lemma mappingCone_ext (φ : C ⟶ D) {i j : ℤ} (hij : i + 1 = j) {x y : (mappingCone φ).X i}
    (h₁ : (mappingCone.fst φ).val.v i j hij x = (mappingCone.fst φ).val.v i j hij y)
    (h₂ : (mappingCone.snd φ).v i i (add_zero i) x =
      (mappingCone.snd φ).v i i (add_zero i) y) : x = y := by
  have h (x : (mappingCone φ).X i) := ConcreteCategory.congr_hom (mappingCone.id_X φ i j hij) x
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
    ModuleCat.id_apply] at h
  rw [← h x, ← h y, h₁, h₂]

/-- A scalar `r` kills the degree-`m` cohomology of the mapping cone of `φ : C ⟶ D` exactly when,
for every cocycle `z` of `C` of degree `m + 1` whose image is the coboundary `d w`, there are `c`
with `d c = r • z` and `v` with `φ c = r • w + d v`. -/
lemma forall_smul_homology_mappingCone_eq_zero_iff (φ : C ⟶ D) (r : R) {l m n : ℤ}
    (hlm : l + 1 = m) (hmn : m + 1 = n) :
    (∀ x : (mappingCone φ).homology m, r • x = 0) ↔
      ∀ (z : C.X n) (w : D.X m), C.d n (n + 1) z = 0 → φ.f n z = D.d m n w →
        ∃ (c : C.X m) (v : D.X l), C.d m n c = r • z ∧ φ.f m c = r • w + D.d l m v := by
  have hl : (ComplexShape.up ℤ).prev m = l := by simp [← hlm]
  have hn : (ComplexShape.up ℤ).next m = n := by simp [hmn]
  rw [forall_smul_homology_eq_zero_iff _ hl hn]
  refine ⟨fun h z w hz hw ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h ((mappingCone.inl φ).v n m (by lia) (-z) + (mappingCone.inr φ).f m w)
      (mappingCone_ext φ (Eq.refl (n + 1))
        (by rw [fst_d_mappingCone φ hmn rfl, fst_inl_add_inr, map_neg, hz, neg_neg, map_zero])
        (by rw [snd_d_mappingCone φ hmn, fst_inl_add_inr, snd_inl_add_inr φ hmn, map_neg, hw,
          neg_add_cancel, map_zero]))
    have h₁ := congrArg ((mappingCone.fst φ).val.v m n hmn) hy
    have h₂ := congrArg ((mappingCone.snd φ).v m m (add_zero m)) hy
    rw [fst_d_mappingCone φ hlm hmn, map_smul, fst_inl_add_inr, smul_neg, neg_inj] at h₁
    rw [snd_d_mappingCone φ hlm, map_smul, snd_inl_add_inr φ hmn] at h₂
    exact ⟨(mappingCone.fst φ).val.v l m hlm y, -(mappingCone.snd φ).v l l (add_zero l) y,
      h₁, by rw [map_neg, eq_add_neg_iff_add_eq, h₂]⟩
  · have h₁ := congrArg ((mappingCone.fst φ).val.v n (n + 1) rfl) hx
    have h₂ := congrArg ((mappingCone.snd φ).v n n (add_zero n)) hx
    rw [fst_d_mappingCone φ hmn rfl, map_zero, neg_eq_zero] at h₁
    rw [snd_d_mappingCone φ hmn, map_zero] at h₂
    obtain ⟨c, v, hc, hv⟩ := h (-(mappingCone.fst φ).val.v m n hmn x)
      ((mappingCone.snd φ).v m m (add_zero m) x) (by rw [map_neg, h₁, neg_zero])
      (by rw [map_neg, neg_eq_iff_add_eq_zero, h₂])
    exact ⟨(mappingCone.inl φ).v m l (by lia) c + (mappingCone.inr φ).f l (-v),
      mappingCone_ext φ hmn
        (by rw [fst_d_mappingCone φ hlm hmn, fst_inl_add_inr, hc, map_smul, smul_neg, neg_neg])
        (by rw [snd_d_mappingCone φ hlm, fst_inl_add_inr, snd_inl_add_inr φ hlm, hv, map_neg,
          add_neg_cancel_right, map_smul])⟩

end CochainComplex
