/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Units.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Embedding
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.BaseChange

/-!
# Jucys–Murphy elements in the finite Hecke tower

The elements `jucysMurphy q i` and `additiveJucysMurphy q i`, for `i : Fin n`, live in the
finite presentation on `n` strands. They are the preimages of the corresponding infinite
Jucys–Murphy elements under the proved stage isomorphism. Their recursion, pairwise
commutation and compatibility with adding a last strand are consequently independent of any
choice of reduced words or basis.

With `Q = q²`, the additive elements satisfy `J_i = 1 + (Q - 1) L_i`. They are defined even
at `Q = 1`, without dividing by `Q - 1`. The last element centralizes the preceding stage;
these are the commuting elements used to distinguish successive branches of finite Hecke
modules. Self-adjointness for the real-parameter involution is proved in
`TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Star`; for any representation and any bilinear
form for which the generators act self-adjointly, so do the additive elements
(`TauCeti.TypeAHeckeAlgebra.isSelfAdjoint_additiveJucysMurphy_of_forall_isSelfAdjoint_T`).

## References

* G. E. Murphy, *On the representation theory of the symmetric groups and associated Hecke
  algebras*, J. Algebra 152 (1992), 492–513.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999).
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

variable (q) in
/-- The normalized Jucys–Murphy element attached to strand `i`, counted from zero, in the
finite Hecke algebra. Its image in the infinite algebra is `J_i`. -/
noncomputable def jucysMurphy (i : Fin n) : TypeAHeckeAlgebra R q n :=
  (stageEquiv R q n).symm ⟨InfiniteTypeAHeckeAlgebra.jucysMurphy q i,
    InfiniteTypeAHeckeAlgebra.stage_mono (Nat.succ_le_of_lt i.isLt)
      (InfiniteTypeAHeckeAlgebra.jucysMurphy_mem_stage i)⟩

variable (q) in
/-- The additive Jucys–Murphy element attached to strand `i`, counted from zero. Unlike the
expression `(J_i - 1) / (q² - 1)`, this definition is valid also at `q² = 1`. -/
noncomputable def additiveJucysMurphy (i : Fin n) : TypeAHeckeAlgebra R q n :=
  (stageEquiv R q n).symm ⟨InfiniteTypeAHeckeAlgebra.additiveJucysMurphy q i,
    InfiniteTypeAHeckeAlgebra.stage_mono (Nat.succ_le_of_lt i.isLt)
      (InfiniteTypeAHeckeAlgebra.additiveJucysMurphy_mem_stage i)⟩

/-- Transporting the additive Jucys–Murphy element to an equal strand count casts its index. -/
theorem cast_additiveJucysMurphy {m : ℕ} (h : m = n) (i : Fin m) :
    (AlgEquiv.cast h : TypeAHeckeAlgebra R q m ≃ₐ[R] TypeAHeckeAlgebra R q n)
      (additiveJucysMurphy q i) = additiveJucysMurphy q (Fin.cast h i) := by
  subst n
  rfl

/-- The embedding in the infinite algebra preserves the normalized Jucys–Murphy elements. -/
@[simp]
theorem toInfinite_jucysMurphy (i : Fin n) :
    toInfinite R q n (jucysMurphy q i) = InfiniteTypeAHeckeAlgebra.jucysMurphy q i := by
  simp [jucysMurphy]

/-- The embedding in the infinite algebra preserves the additive Jucys–Murphy elements. -/
@[simp]
theorem toInfinite_additiveJucysMurphy (i : Fin n) :
    toInfinite R q n (additiveJucysMurphy q i) =
      InfiniteTypeAHeckeAlgebra.additiveJucysMurphy q i := by
  simp [additiveJucysMurphy]

/-- The normalized Jucys–Murphy element of the first strand is `1`. -/
@[simp]
theorem jucysMurphy_zero [NeZero n] : jucysMurphy q (0 : Fin n) = 1 := by
  apply toInfinite_injective R q n
  simp

/-- The additive Jucys–Murphy element of the first strand is `0`. -/
@[simp]
theorem additiveJucysMurphy_zero [NeZero n] : additiveJucysMurphy q (0 : Fin n) = 0 := by
  apply toInfinite_injective R q n
  simp

/-- The finite normalized recursion `J_(k+1) = T_k J_k T_k`. -/
theorem jucysMurphy_succ (k : ℕ) (hk : k + 1 < n) :
    jucysMurphy q ⟨k + 1, hk⟩ =
      T q ⟨k, by omega⟩ * jucysMurphy q ⟨k, by omega⟩ * T q ⟨k, by omega⟩ := by
  apply toInfinite_injective R q n
  simp only [map_mul, toInfinite_jucysMurphy, toInfinite_T,
    InfiniteTypeAHeckeAlgebra.jucysMurphy_succ]

/-- Coefficient change preserves the normalized Jucys–Murphy elements, including at
singular parameters. -/
@[simp]
theorem map_jucysMurphy {S : Type*} [CommRing S] [Algebra R S] {q' : Sˣ}
    (h : algebraMap R S q = q') (i : Fin n) :
    map n h (jucysMurphy q i) = jucysMurphy q' i := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero =>
    let : NeZero n := ⟨by omega⟩
    simp
  | succ i ih => simp only [jucysMurphy_succ i hi, map_mul, map_T, ih]

/-- Every finite normalized Jucys–Murphy element is a unit. -/
theorem isUnit_jucysMurphy (i : Fin n) : IsUnit (jucysMurphy q i) := by
  have hunit : ∀ k (hk : k < n), IsUnit (jucysMurphy q ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      let : NeZero n := ⟨by omega⟩
      simp
    | succ k ih =>
      intro hk
      rw [jucysMurphy_succ k hk]
      exact ((isUnit_T _).mul (ih (by omega))).mul (isUnit_T _)
  exact hunit i i.isLt

/-- The finite additive recursion, with no denominator `q² - 1`. -/
theorem additiveJucysMurphy_succ (k : ℕ) (hk : k + 1 < n) :
    additiveJucysMurphy q ⟨k + 1, hk⟩ =
      T q ⟨k, by omega⟩ * additiveJucysMurphy q ⟨k, by omega⟩ * T q ⟨k, by omega⟩ +
        (↑q⁻¹ : R) • T q ⟨k, by omega⟩ := by
  apply toInfinite_injective R q n
  simp only [map_add, map_mul, map_smul, toInfinite_additiveJucysMurphy, toInfinite_T,
    InfiniteTypeAHeckeAlgebra.additiveJucysMurphy_succ]

/-- Coefficient change preserves the additive Jucys–Murphy elements, including at `q² = 1`. -/
@[simp]
theorem map_additiveJucysMurphy {S : Type*} [CommRing S] [Algebra R S] {q' : Sˣ}
    (h : algebraMap R S q = q') (i : Fin n) :
    map n h (additiveJucysMurphy q i) = additiveJucysMurphy q' i := by
  have hinv : algebraMap R S ↑q⁻¹ = ↑q'⁻¹ := by
    rw [← Units.map_eq_of_val_eq h, Units.coe_map_inv, MonoidHom.coe_ofClass]
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero =>
    let : NeZero n := ⟨by omega⟩
    simp
  | succ i ih =>
    simp only [additiveJucysMurphy_succ i hi, map_add, map_mul, map_smul, map_T, ih]
    rw [← algebraMap_smul S, hinv]

/-- The finite additive recursion in the normalization `g_k = q • T k`, `Q = q²`. -/
theorem additiveJucysMurphy_succ_eq_smul (k : ℕ) (hk : k + 1 < n) :
    additiveJucysMurphy q ⟨k + 1, hk⟩ =
      ((↑q⁻¹ : R) ^ 2) •
        (((q : R) • T q ⟨k, by omega⟩) * additiveJucysMurphy q ⟨k, by omega⟩ *
          ((q : R) • T q ⟨k, by omega⟩) + (q : R) • T q ⟨k, by omega⟩) := by
  apply toInfinite_injective R q n
  simpa only [map_smul, map_add, map_mul, toInfinite_additiveJucysMurphy, toInfinite_T,
    smul_add] using InfiniteTypeAHeckeAlgebra.additiveJucysMurphy_succ_eq_smul k

/-- The normalized and additive finite elements satisfy `J_i = 1 + (q² - 1) L_i`. -/
theorem jucysMurphy_eq_one_add_smul_additiveJucysMurphy (i : Fin n) :
    jucysMurphy q i = 1 + ((q : R) ^ 2 - 1) • additiveJucysMurphy q i := by
  apply toInfinite_injective R q n
  simpa only [map_add, map_one, map_smul, toInfinite_jucysMurphy,
    toInfinite_additiveJucysMurphy] using
    InfiniteTypeAHeckeAlgebra.jucysMurphy_eq_one_add_smul_additiveJucysMurphy i.val

/-- At `q² = 1` the normalized elements collapse to `1`, while the additive family remains
defined without division. -/
@[simp]
theorem jucysMurphy_eq_one_of_sq_eq_one (h : (q : R) ^ 2 = 1) (i : Fin n) :
    jucysMurphy q i = 1 := by
  rw [jucysMurphy_eq_one_add_smul_additiveJucysMurphy, h, sub_self, zero_smul, add_zero]

/-- Adding a last strand preserves the normalized Jucys–Murphy elements. -/
@[simp]
theorem strandIncl_jucysMurphy (i : Fin n) :
    strandIncl R q n (jucysMurphy q i) = jucysMurphy q i.castSucc := by
  apply toInfinite_injective R q (n + 1)
  simp

/-- Adding a last strand preserves the additive Jucys–Murphy elements. -/
@[simp]
theorem strandIncl_additiveJucysMurphy (i : Fin n) :
    strandIncl R q n (additiveJucysMurphy q i) = additiveJucysMurphy q i.castSucc := by
  apply toInfinite_injective R q (n + 1)
  simp

/-- The finite normalized Jucys–Murphy elements commute pairwise. -/
theorem commute_jucysMurphy (i j : Fin n) :
    Commute (jucysMurphy q i) (jucysMurphy q j) := by
  rw [commute_iff_eq]
  apply toInfinite_injective R q n
  simpa only [map_mul, toInfinite_jucysMurphy] using
    (InfiniteTypeAHeckeAlgebra.commute_jucysMurphy (q := q) i j).eq

/-- The finite additive Jucys–Murphy elements commute pairwise. -/
theorem commute_additiveJucysMurphy (i j : Fin n) :
    Commute (additiveJucysMurphy q i) (additiveJucysMurphy q j) := by
  rw [commute_iff_eq]
  apply toInfinite_injective R q n
  simpa only [map_mul, toInfinite_additiveJucysMurphy] using
    (InfiniteTypeAHeckeAlgebra.commute_additiveJucysMurphy (q := q) i j).eq

/-- The last additive Jucys–Murphy element centralizes the preceding finite stage. -/
theorem commute_additiveJucysMurphy_last_strandIncl (x : TypeAHeckeAlgebra R q n) :
    Commute (additiveJucysMurphy q (Fin.last n)) (strandIncl R q n x) := by
  rw [commute_iff_eq]
  apply toInfinite_injective R q (n + 1)
  have hx : toInfinite R q n x ∈ InfiniteTypeAHeckeAlgebra.stage R q n := by
    rw [← range_toInfinite]
    exact ⟨x, rfl⟩
  simpa only [map_mul, toInfinite_additiveJucysMurphy, toInfinite_strandIncl, Fin.val_last] using
    (InfiniteTypeAHeckeAlgebra.commute_additiveJucysMurphy_of_mem_stage hx).eq

/-- The last normalized Jucys–Murphy element centralizes the preceding finite stage. -/
theorem commute_jucysMurphy_last_strandIncl (x : TypeAHeckeAlgebra R q n) :
    Commute (jucysMurphy q (Fin.last n)) (strandIncl R q n x) := by
  rw [jucysMurphy_eq_one_add_smul_additiveJucysMurphy]
  exact (Commute.one_left _).add_left
    ((commute_additiveJucysMurphy_last_strandIncl x).smul_left _)

/-- A simple generator commutes with an additive element unless it crosses its strand. -/
theorem commute_T_additiveJucysMurphy {i : Fin (n - 1)} {k : Fin n}
    (h : (i : ℕ) + 1 < k ∨ (k : ℕ) < i) :
    Commute (T q i) (additiveJucysMurphy q k) := by
  apply (toInfinite_injective R q n)
  simpa only [map_mul, toInfinite_T, toInfinite_additiveJucysMurphy] using
    (InfiniteTypeAHeckeAlgebra.commute_T_additiveJucysMurphy (q := q) h).eq

/-- A simple generator commutes with the sum of the additive elements of the two strands
it crosses. -/
theorem commute_T_additiveJucysMurphy_add (i : Fin n) :
    Commute (T (n := n + 1) q i)
      (additiveJucysMurphy q i.castSucc + additiveJucysMurphy q i.succ) := by
  apply toInfinite_injective R q (n + 1)
  simpa only [map_mul, map_add, toInfinite_T, toInfinite_additiveJucysMurphy,
    Fin.val_castSucc, Fin.val_succ] using
    (InfiniteTypeAHeckeAlgebra.commute_T_additiveJucysMurphy_add (q := q) i).eq

private theorem commute_T_sum_additiveJucysMurphy (i : Fin n) :
    Commute (T (n := n + 1) q i) (∑ k : Fin (n + 1), additiveJucysMurphy q k) := by
  classical
  let s := (Finset.univ.erase i.castSucc).erase i.succ
  have hne : i.castSucc ≠ i.succ := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    omega
  have hsum : (∑ k ∈ s, additiveJucysMurphy q k) +
      (additiveJucysMurphy q i.castSucc + additiveJucysMurphy q i.succ) =
        ∑ k : Fin (n + 1), additiveJucysMurphy q k := by
    have h₁ := Finset.sum_erase_add Finset.univ (additiveJucysMurphy (R := R) q)
      (Finset.mem_univ i.castSucc)
    have h₂ := Finset.sum_erase_add (Finset.univ.erase i.castSucc)
      (additiveJucysMurphy (R := R) q) (by simp [hne.symm] :
        i.succ ∈ Finset.univ.erase i.castSucc)
    dsimp [s]
    rw [← h₁, ← h₂]
    abel
  rw [← hsum]
  refine (Commute.sum_right s _ _ fun k hk => ?_).add_right
    (commute_T_additiveJucysMurphy_add i)
  have hk := Finset.mem_erase.mp hk
  have hk' := Finset.mem_erase.mp hk.2
  exact commute_T_additiveJucysMurphy (by
    have hka : (k : ℕ) ≠ i := fun h => hk'.1 (Fin.ext h)
    have hkb : (k : ℕ) ≠ (i : ℕ) + 1 := fun h => hk.1 (Fin.ext h)
    omega)

/-- The sum of the additive Jucys–Murphy elements is central over every commutative
coefficient ring, including singular parameters. -/
theorem commute_sum_additiveJucysMurphy (x : TypeAHeckeAlgebra R q n) :
    Commute (∑ k : Fin n, additiveJucysMurphy q k) x := by
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute
    (s := Set.range (T (n := n) q)) (by rw [adjoin_range_T]; trivial)
  rintro _ ⟨i, rfl⟩
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact (commute_T_sum_additiveJucysMurphy i).symm

section Representation

variable {M : Type*} [AddCommGroup M] [Module R M]
  {ρ : TypeAHeckeAlgebra R q n →ₐ[R] Module.End R M} {B : LinearMap.BilinForm R M}

/-- If the generators of `H_n(q)` act self-adjointly for a bilinear form, so do the additive
Jucys–Murphy elements. -/
theorem isSelfAdjoint_additiveJucysMurphy_of_forall_isSelfAdjoint_T
    (hB : ∀ i, B.IsSelfAdjoint (ρ (T q i))) (i : Fin n) :
    B.IsSelfAdjoint (ρ (additiveJucysMurphy q i)) := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
    have : NeZero n := ⟨by omega⟩
    rw [show (⟨0, hk⟩ : Fin n) = 0 from Fin.ext (Fin.val_zero n).symm, additiveJucysMurphy_zero,
      map_zero]
    exact LinearMap.isAdjointPair_zero
  | succ k ih =>
    have hT := hB ⟨k, by omega⟩
    have h := ((hT.mul (ih (by omega))).mul hT).add (hT.smul (↑q⁻¹ : R))
    rw [← mul_assoc] at h
    rw [additiveJucysMurphy_succ, map_add, map_mul, map_mul, map_smul]
    exact h

end Representation

end TauCeti.TypeAHeckeAlgebra
