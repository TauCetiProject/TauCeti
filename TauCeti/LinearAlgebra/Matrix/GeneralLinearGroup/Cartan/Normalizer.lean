/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Monomial
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonSplitTorus.Normalizer
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.GroupTheory.Subgroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.KleinFour

/-!
# Cartan subgroups inside normalizers in GL₂

A self-centralizing subgroup of index two in its normalizer contains every abelian
subgroup of the normalizer with an element of nonscalar square. Indeed, that square
lies in the subgroup, and the centralizer of a nonscalar matrix in dimension two
is abelian. In particular the other coset consists of traceless matrices with
scalar square.

We apply the criterion to the diagonal torus and the units of a quadratic extension.
This is the normalizer argument of J.-P. Serre, *Propriétés galoisiennes des points
d'ordre fini des courbes elliptiques* (1972), §2, Proposition 14.
-/

public section

open Matrix Subgroup
open scoped Pointwise

namespace Subgroup

variable {R : Type*} [CommRing R] [NoZeroDivisors R]
  {C H : Subgroup (GL (Fin 2) R)} {x : GL (Fin 2) R}

/-- In a self-centralizing subgroup of GL₂, each nonscalar element has the
whole subgroup as its centralizer. -/
theorem centralizer_singleton_eq_of_mem_of_notMem_center
    (hC : centralizer (C : Set (GL (Fin 2) R)) = C) (hx : x ∈ C)
    (hne : x ∉ center (GL (Fin 2) R)) : centralizer {x} = C := by
  have := TauCeti.isMulCommutative_centralizer_of_notMem_range_scalar
    (g := x) (mt GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr hne)
  apply eq_of_centralizer_eq_self_of_le_of_isMulCommutative hC
  exact hC.ge.trans (centralizer_le (Set.singleton_subset_iff.mpr hx))

/-- An abelian subgroup of an index-two normalizer lies in the self-centralizing
subgroup if one of its elements has nonscalar square. This applies in particular
to a split half-Cartan containing a diagonal element with eigenvalue ratio of
order greater than two. -/
theorem le_of_le_normalizer_of_sq_notMem_center [IsMulCommutative H]
    (hC : centralizer (C : Set (GL (Fin 2) R)) = C)
    (hi : C.relIndex (normalizer C) = 2) (h : H ≤ normalizer C)
    (hx : x ∈ H) (hne : x ^ 2 ∉ center (GL (Fin 2) R)) : H ≤ C := by
  have hs : x ^ 2 ∈ C := sq_mem_of_index_two (H := C.subgroupOf (normalizer C))
    hi ⟨x, h hx⟩
  exact ((le_centralizer H).trans
    (centralizer_le (Set.singleton_subset_iff.mpr (H.pow_mem hx 2)))).trans
      (centralizer_singleton_eq_of_mem_of_notMem_center hC hs hne).le

/-- Outside a self-centralizing subgroup of index two in its normalizer, every
normalizing element has scalar square. -/
theorem sq_mem_center_of_mem_normalizer_of_notMem
    (hC : centralizer (C : Set (GL (Fin 2) R)) = C)
    (hi : C.relIndex (normalizer C) = 2) (hx : x ∈ normalizer C) (hn : x ∉ C) :
    x ^ 2 ∈ center (GL (Fin 2) R) := by
  by_contra hne
  exact hn (le_of_le_normalizer_of_sq_notMem_center hC hi (zpowers_le.mpr hx)
    (mem_zpowers x) hne (mem_zpowers x))

/-- The nonidentity coset of an index-two Cartan normalizer is traceless,
including in characteristic two. -/
theorem trace_eq_zero_of_mem_normalizer_of_notMem {K : Type*} [Field K]
    {D : Subgroup (GL (Fin 2) K)} {g : GL (Fin 2) K}
    (hD : centralizer (D : Set (GL (Fin 2) K)) = D)
    (hi : D.relIndex (normalizer D) = 2) (hg : g ∈ normalizer D) (hn : g ∉ D) :
    (g : Matrix (Fin 2) (Fin 2) K).trace = 0 := by
  apply ProjGenLinGroup.trace_eq_zero_of_mk_sq_eq_one
  · rw [← map_pow, ProjGenLinGroup.mk_eq_one]
    exact sq_mem_center_of_mem_normalizer_of_notMem hD hi hg hn
  · rw [Ne, ProjGenLinGroup.mk_eq_one]
    exact fun h ↦ hn (hD.le (center_le_centralizer _ h))

end Subgroup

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
  have hn : (e • x) ^ 2 ∉ center (GL (Fin 2) R) := by
    have he : e • center (GL (Fin 2) R) = center (GL (Fin 2) R) := by
      rw [← centralizer_univ, ← centralizer_pointwise_smul, Set.smul_set_univ]
    rw [← smul_pow', ← he, smul_mem_pointwise_smul_iff]
    exact hne
  have hs : (e • x) ^ 2 ∈ C := sq_mem_of_index_two (H := C.subgroupOf (normalizer C))
    hi ⟨e • x, h⟩
  exact (centralizer_singleton_eq_of_mem_of_notMem_center hc
    ((e • H).pow_mem (smul_mem_pointwise_smul _ _ _ hx) 2) hn).symm.trans
      (centralizer_singleton_eq_of_mem_of_notMem_center hC hs hn)

end MulAut

namespace TauCeti

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  [Algebra.IsQuadraticExtension K E]

/-- The non-split Cartan is self-centralizing, even for an inseparable quadratic
extension. -/
theorem GL2NonSplitTorus.centralizer_eq :
    centralizer (GL2NonSplitTorus K E : Set (GL (Fin 2) K)) = GL2NonSplitTorus K E := by
  obtain ⟨x, hx⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap K E
  have hx0 : x ≠ 0 := fun h ↦ hx ⟨0, by rw [map_zero, h]⟩
  let u := Units.mk0 x hx0
  refine le_antisymm ?_ (le_centralizer _)
  exact (centralizer_le (Set.singleton_subset_iff.mpr
    (GL2NonSplitTorus.mem_iff.mpr ⟨u, rfl⟩))).trans
      (GL2NonSplitTorus.centralizer_gl2NonSplitTorusHom (x := u) hx).le

/-- Over a finite field with more than two elements the split Cartan has
index two in its normalizer. -/
theorem relIndex_diagonalTorus_normalizer_two [Finite K] [Nontrivial Kˣ] :
    (diagonalTorus K 2).relIndex (normalizer (diagonalTorus K 2)) = 2 := by
  rw [normalizer_diagonalTorus_eq_monomialGL, relIndex_diagonalTorus_monomialGL,
    Nat.factorial_two]

/-- A finite split Cartan over a field of order at least four contains an
element with nonscalar square, already in the first coordinate half-Cartan. -/
theorem exists_diagGL_sq_notMem_center (hq : 4 ≤ Nat.card K) :
    ∃ a : Kˣ, GeneralLinearGroup.diagonal ![a, 1] ^ 2 ∉ center (GL (Fin 2) K) := by
  have := Nat.finite_of_card_ne_zero (α := K) (by omega)
  obtain ⟨a, ha⟩ := exists_pow_ne_one_of_isCyclic (G := Kˣ) (k := 2)
    (by decide) (by rw [Nat.card_units]; omega)
  refine ⟨a, ?_⟩
  rw [← map_pow, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  apply notMem_range_scalar_diagGL (i := 0) (j := 1)
  simpa using ha

/-- Every non-split Cartan over a finite field contains an element with
nonscalar square, even over the field of two elements. -/
theorem GL2NonSplitTorus.exists_sq_notMem_center [Finite K] :
    ∃ x ∈ GL2NonSplitTorus K E, x ^ 2 ∉ center (GL (Fin 2) K) := by
  have := Module.finite_of_finite K (M := E)
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hlt : 2 * Nat.card Kˣ < Nat.card Eˣ := by
    rw [Nat.card_units, Nat.card_units, Module.natCard_eq_pow_finrank (K := K) (V := E),
      Algebra.IsQuadraticExtension.finrank_eq_two K E]
    have : 2 * Nat.card K ≤ Nat.card K ^ 2 := by nlinarith
    omega
  obtain ⟨u, hu⟩ := exists_pow_ne_one_of_isCyclic (G := Eˣ)
    (k := 2 * Nat.card Kˣ) (by rw [Nat.card_units]; omega) hlt
  refine ⟨GL2NonSplitTorusHom K E u, GL2NonSplitTorus.mem_iff.mpr ⟨u, rfl⟩, ?_⟩
  rw [← map_pow, GeneralLinearGroup.center_eq_range_scalar]
  rintro ⟨a, ha⟩
  rw [← GL2NonSplitTorus.gl2NonSplitTorusHom_map_algebraMap (E := E)] at ha
  have he := GL2NonSplitTorus.gl2NonSplitTorusHom_injective ha
  apply hu
  rw [pow_mul, ← he, ← map_pow, pow_card_eq_one', map_one]

end TauCeti

namespace MulAut

open TauCeti

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  [Algebra.IsQuadraticExtension K E] {C : Subgroup (GL (Fin 2) K)}

/-- **Serre's Proposition 14, split case.** Over a finite field of order at least
four, if a conjugate of the coordinate half-Cartan lies in a Cartan normalizer,
the corresponding full split Cartan equals the Cartan being normalized. -/
theorem smul_diagonalTorus_eq_of_forall_mem_normalizer
    (e : MulAut (GL (Fin 2) K)) (hq : 4 ≤ Nat.card K)
    (hC : centralizer (C : Set (GL (Fin 2) K)) = C)
    (hi : C.relIndex (normalizer C) = 2)
    (h : ∀ a : Kˣ, e • GeneralLinearGroup.diagonal ![a, 1] ∈ normalizer C) :
    e • diagonalTorus K 2 = C := by
  have := Nat.finite_of_card_ne_zero (α := K) (by omega)
  have : Nontrivial Kˣ := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_units]; omega)
  obtain ⟨a, ha⟩ := exists_diagGL_sq_notMem_center hq
  exact e.smul_eq_of_smul_mem_normalizer_of_sq_notMem_center hC hi centralizer_diagonalTorus
    (mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩) ha (h a)

/-- **Serre's Proposition 14, non-split case.** A conjugate of the non-split
torus over a finite field inside a Cartan normalizer is the Cartan. -/
theorem smul_gl2NonSplitTorus_eq_of_le_normalizer [Finite K]
    (e : MulAut (GL (Fin 2) K))
    (hC : centralizer (C : Set (GL (Fin 2) K)) = C)
    (hi : C.relIndex (normalizer C) = 2)
    (h : e • GL2NonSplitTorus K E ≤ normalizer C) : e • GL2NonSplitTorus K E = C := by
  obtain ⟨x, hx, hn⟩ := GL2NonSplitTorus.exists_sq_notMem_center (K := K) (E := E)
  exact e.smul_eq_of_smul_mem_normalizer_of_sq_notMem_center hC hi GL2NonSplitTorus.centralizer_eq
    hx hn (h (smul_mem_pointwise_smul _ _ _ hx))

end MulAut
