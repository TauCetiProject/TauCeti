/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonSplitTorus.Basic
import Mathlib.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Finite.PowNeOne
import TauCeti.GroupTheory.Index.Two
import TauCeti.GroupTheory.Subgroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.KleinFour

/-!
# Cartan subgroups inside normalizers in GL₂

A self-centralizing subgroup of index two in its normalizer contains every abelian
subgroup with a normalizing element of nonscalar square. Indeed, that square
lies in the subgroup, and the centralizer of a nonscalar matrix in dimension two
is abelian. In particular the other coset consists of traceless matrices with
scalar square.

We apply the criterion to the diagonal torus and the units of a separable quadratic
extension.
This is the normalizer argument of J.-P. Serre, *Propriétés galoisiennes des points
d'ordre fini des courbes elliptiques* (1972), §2, Proposition 14.
-/

public section

open Matrix Subgroup
open scoped Pointwise

namespace TauCeti

variable {R : Type*} [CommRing R] [NoZeroDivisors R]
  {C H : Subgroup (GL (Fin 2) R)} {x : GL (Fin 2) R}

/-- A nonscalar square of a normalizing element determines the self-centralizing
subgroup of index two in its normalizer. -/
theorem centralizer_sq_eq_of_mem_normalizer_of_sq_notMem_center_GL_fin_two
    (hC : centralizer (C : Set (GL (Fin 2) R)) = C)
    (hi : C.relIndex (normalizer C) = 2) (hxN : x ∈ normalizer C)
    (hne : x ^ 2 ∉ center (GL (Fin 2) R)) : centralizer {x ^ 2} = C := by
  apply centralizer_singleton_eq_of_mem_of_notMem_center_GL_fin_two hC _ hne
  rw [pow_two]
  exact (mul_mem_iff_of_relIndex_eq_two hi hxN hxN).2 Iff.rfl

/-- An abelian subgroup lies in a self-centralizing subgroup of index two in its
normalizer if even one element of the abelian subgroup normalizes it and has
nonscalar square. -/
theorem le_of_mem_normalizer_of_sq_notMem_center_GL_fin_two [IsMulCommutative H]
    (hC : centralizer (C : Set (GL (Fin 2) R)) = C)
    (hi : C.relIndex (normalizer C) = 2) (hxN : x ∈ normalizer C)
    (hx : x ∈ H) (hne : x ^ 2 ∉ center (GL (Fin 2) R)) : H ≤ C := by
  exact ((le_centralizer H).trans
    (centralizer_le (Set.singleton_subset_iff.mpr (H.pow_mem hx 2)))).trans
      (centralizer_sq_eq_of_mem_normalizer_of_sq_notMem_center_GL_fin_two hC hi hxN hne).le

/-- Outside a self-centralizing subgroup of index two in its normalizer, every
normalizing element has scalar square. -/
theorem sq_mem_center_GL_fin_two_of_mem_normalizer_of_notMem
    (hC : centralizer (C : Set (GL (Fin 2) R)) = C)
    (hi : C.relIndex (normalizer C) = 2) (hx : x ∈ normalizer C) (hn : x ∉ C) :
    x ^ 2 ∈ center (GL (Fin 2) R) := by
  by_contra hne
  exact hn (le_of_mem_normalizer_of_sq_notMem_center_GL_fin_two hC hi hx
    (mem_zpowers x) hne (mem_zpowers x))

/-- The nonidentity coset of an index-two Cartan normalizer is traceless,
including in characteristic two. -/
theorem trace_eq_zero_GL_fin_two_of_mem_normalizer_of_notMem
    (hC : centralizer (C : Set (GL (Fin 2) R)) = C)
    (hi : C.relIndex (normalizer C) = 2) (hx : x ∈ normalizer C) (hn : x ∉ C) :
    (x : Matrix (Fin 2) (Fin 2) R).trace = 0 := by
  apply ProjGenLinGroup.trace_eq_zero_of_mk_sq_eq_one
  · rw [← map_pow, ProjGenLinGroup.mk_eq_one]
    exact sq_mem_center_GL_fin_two_of_mem_normalizer_of_notMem hC hi hx hn
  · rw [Ne, ProjGenLinGroup.mk_eq_one]
    exact fun h ↦ hn (hC.le (center_le_centralizer _ h))

/-- Two self-centralizing subgroups of GL₂ agree if one contains an element
with nonscalar square normalizing the other, which has index two in its normalizer. -/
theorem eq_of_mem_normalizer_of_sq_notMem_center_GL_fin_two
    (hC : centralizer (C : Set (GL (Fin 2) R)) = C)
    (hi : C.relIndex (normalizer C) = 2)
    (hH : centralizer (H : Set (GL (Fin 2) R)) = H)
    (hx : x ∈ H) (hxN : x ∈ normalizer C) (hne : x ^ 2 ∉ center (GL (Fin 2) R)) :
    H = C := by
  exact (centralizer_singleton_eq_of_mem_of_notMem_center_GL_fin_two hH
    (H.pow_mem hx 2) hne).symm.trans
      (centralizer_sq_eq_of_mem_normalizer_of_sq_notMem_center_GL_fin_two hC hi hxN hne)

end TauCeti

namespace MulAut

variable {R : Type*} [CommRing R] [NoZeroDivisors R]
  {C H : Subgroup (GL (Fin 2) R)} {x : GL (Fin 2) R}

/-- **Cartan rigidity.** If an automorphism sends even one element of a
self-centralizing subgroup with nonscalar square into a Cartan normalizer,
it sends the whole subgroup onto the Cartan. -/
theorem smul_eq_of_smul_mem_normalizer_of_sq_notMem_center
    (e : MulAut (GL (Fin 2) R))
    (hC : centralizer (C : Set (GL (Fin 2) R)) = C)
    (hi : C.relIndex (normalizer C) = 2)
    (hH : centralizer (H : Set (GL (Fin 2) R)) = H)
    (hx : x ∈ H) (hne : x ^ 2 ∉ center (GL (Fin 2) R))
    (h : e • x ∈ normalizer C) : e • H = C := by
  have hc : centralizer (↑(e • H) : Set (GL (Fin 2) R)) = e • H := by
    rw [coe_pointwise_smul, centralizer_pointwise_smul, hH]
  apply TauCeti.eq_of_mem_normalizer_of_sq_notMem_center_GL_fin_two hC hi hc
    (smul_mem_pointwise_smul _ _ _ hx) h
  rw [← smul_pow']
  exact fun h ↦ hne (characteristic_iff_comap_le.mp centerCharacteristic e h)

end MulAut

namespace TauCeti

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  [Algebra.IsQuadraticExtension K E]

/-- A split Cartan over a field of order at least four contains an
element with nonscalar square, already in the first coordinate half-Cartan. -/
theorem exists_diagGL_sq_notMem_center (hq : 4 ≤ ENat.card K) :
    ∃ a : Kˣ, GeneralLinearGroup.diagonal ![a, 1] ^ 2 ∉ center (GL (Fin 2) K) := by
  classical
  obtain ⟨a, ha0, ha⟩ : ∃ a : K, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
    cases finite_or_infinite K with
    | inl h =>
      rw [ENat.card_eq_coe_natCard] at hq
      exact FiniteField.exists_ne_zero_pow_ne_one two_ne_zero (by exact_mod_cast hq)
    | inr h =>
      obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact ⟨a, ha.1, fun e ↦ (sq_eq_one_iff.mp e).elim ha.2.1 ha.2.2⟩
  refine ⟨Units.mk0 a ha0, ?_⟩
  rw [← map_pow, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  apply notMem_range_scalar_diagGL (i := 0) (j := 1)
  simpa [Units.ext_iff] using ha

/-- A separable quadratic extension gives a non-split Cartan containing an element
with nonscalar square, even over the field of two elements. -/
theorem GL2NonSplitTorus.exists_sq_notMem_center [Algebra.IsSeparable K E] :
    ∃ x ∈ GL2NonSplitTorus K E, x ^ 2 ∉ center (GL (Fin 2) K) := by
  have : Nontrivial (E ≃ₐ[K] E) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
    decide)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : E ≃ₐ[K] E)
  -- An automorphism fixing all squares fixes both x² and (x + 1)², hence x.
  obtain ⟨x, hx⟩ : ∃ x : E, σ (x ^ 2) ≠ x ^ 2 := by
    by_contra! h
    apply hσ
    ext x
    have h₁ := h x
    have h₂ := h (x + 1)
    rw [map_pow, sq_eq_sq_iff_eq_or_eq_neg] at h₁
    rw [map_pow, map_add, map_one, sq_eq_sq_iff_eq_or_eq_neg] at h₂
    change σ x = x
    grind
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  let u := Units.mk0 x hx0
  refine ⟨GL2NonSplitTorusHom K E u, GL2NonSplitTorus.mem_iff.mpr ⟨u, rfl⟩, ?_⟩
  rw [← map_pow, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  apply GL2NonSplitTorus.notMem_range_scalar_gl2NonSplitTorusHom
  rw [Units.val_pow_eq_pow_val, Units.val_mk0]
  rintro ⟨a, ha⟩
  exact hx (ha ▸ σ.commutes a)

end TauCeti

namespace MulAut

open TauCeti

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  [Algebra.IsQuadraticExtension K E] {C : Subgroup (GL (Fin 2) K)}

/-- **Serre's Proposition 14, split case.** Over a field of order at least
four, if a conjugate of the coordinate half-Cartan lies in a Cartan normalizer,
the corresponding full split Cartan equals the Cartan being normalized. -/
theorem smul_diagonalTorus_eq_of_forall_mem_normalizer
    (e : MulAut (GL (Fin 2) K)) (hq : 4 ≤ ENat.card K)
    (hC : centralizer (C : Set (GL (Fin 2) K)) = C)
    (hi : C.relIndex (normalizer C) = 2)
    (h : ∀ a : Kˣ, e • GeneralLinearGroup.diagonal ![a, 1] ∈ normalizer C) :
    e • diagonalTorus K 2 = C := by
  obtain ⟨a, ha⟩ := exists_diagGL_sq_notMem_center hq
  have : Nontrivial Kˣ := ⟨a, 1, by
    rintro rfl
    have h : (![1, 1] : Fin 2 → Kˣ) = 1 := by ext i; fin_cases i <;> rfl
    simp [h] at ha⟩
  exact e.smul_eq_of_smul_mem_normalizer_of_sq_notMem_center hC hi centralizer_diagonalTorus
    (mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩) ha (h a)

/-- **Serre's Proposition 14, non-split case.** A conjugate of the non-split
torus of a separable quadratic extension inside a Cartan normalizer is the Cartan. -/
theorem smul_gl2NonSplitTorus_eq_of_le_normalizer [Algebra.IsSeparable K E]
    (e : MulAut (GL (Fin 2) K))
    (hC : centralizer (C : Set (GL (Fin 2) K)) = C)
    (hi : C.relIndex (normalizer C) = 2)
    (h : e • GL2NonSplitTorus K E ≤ normalizer C) : e • GL2NonSplitTorus K E = C := by
  obtain ⟨x, hx, hn⟩ := GL2NonSplitTorus.exists_sq_notMem_center (K := K) (E := E)
  exact e.smul_eq_of_smul_mem_normalizer_of_sq_notMem_center hC hi GL2NonSplitTorus.centralizer_eq
    hx hn (h (smul_mem_pointwise_smul _ _ _ hx))

end MulAut
