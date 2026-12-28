/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.KComplex.Grading
public import TauCeti.GroupTheory.BranchTuple.ComponentRing.KComplex
public import TauCeti.GroupTheory.BranchTuple.ComponentRing.Stability

/-!
# Linear support of the regular K-homology of a Hurwitz component ring

For a nonsplitting class of a finite group, the internal degrees supporting `H_q K(R)` lie
between `q` and `q + B`, with `B` independent of the coefficient ring as long as the group
order is invertible. The internal degree of a chain counts both the tuple entries and the
length of the braid orbit in its coefficient.

In high coefficient degrees, divide a cycle by the central stabilization sum `U` using
surjectivity on the coefficients. Injectivity one degree higher ensures that the resulting
chain is still a cycle. Thus the class comes from right multiplication by `U`, which acts
by zero on homology. This gives the regular-module bound needed for the K-complex with
general coefficients.

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and
  the Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), Proposition 4.12.
-/

public section

noncomputable section

universe v

namespace TauCeti.ComponentRing

open HomologicalComplex

variable {k : Type*} {G : Type*} [Group G] {c : ConjClasses G}

/-- Each Hurwitz generator raises the length grading of the regular module by one. -/
theorem gen_smul_mem_lengthGrade [CommSemiring k] (g : c.carrier) {p : ℕ}
    {x : ComponentRing k c.carrier}
    (hx : x ∈ (InternalGrading.ofDecomposition (lengthGrade k c.carrier)).piece p) :
    gen k g • x ∈ (InternalGrading.ofDecomposition (lengthGrade k c.carrier)).piece (p + 1) := by
  rw [InternalGrading.ofDecomposition_piece] at hx ⊢
  rw [smul_eq_mul, add_comm]
  exact SetLike.mul_mem_graded (gen_mem_lengthGrade g) hx

variable [CommRing k]

variable (k c) in
/-- Internal grading by total number of branch points on the homology of the regular
K-complex of the component ring. -/
def kHomologyGrading (q : ℕ) :
    InternalGrading k ((kComplex k (gen k) (isHurwitzFamily_gen c)
      (ComponentRing k c.carrier)).homology q) ℕ :=
  (kComplex k (gen k) (isHurwitzFamily_gen c) (ComponentRing k c.carrier)).homologyGrading
    (KComplex.grading c (InternalGrading.ofDecomposition (lengthGrade k c.carrier)) 1)
    (KComplex.isHomogeneous_kComplex_d gen_smul_mem_lengthGrade (isHurwitzFamily_gen c)) q

/-- The regular K-homology grading is induced by the length grading with tuple shift one. -/
theorem kHomologyGrading_def (q : ℕ) :
    kHomologyGrading k c q =
      (kComplex k (gen k) (isHurwitzFamily_gen c) (ComponentRing k c.carrier)).homologyGrading
        (KComplex.grading c (InternalGrading.ofDecomposition (lengthGrade k c.carrier)) 1)
        (KComplex.isHomogeneous_kComplex_d gen_smul_mem_lengthGrade (isHurwitzFamily_gen c)) q :=
  (rfl)

/-- A class has internal degree `p + q` precisely when it has a cycle representative with
coefficients homogeneous of length `p`. -/
theorem mem_kHomologyGrading_piece_add_iff {q p : ℕ}
    {x : (kComplex k (gen k) (isHurwitzFamily_gen c) (ComponentRing k c.carrier)).homology q} :
    x ∈ (kHomologyGrading k c q).piece (p + q) ↔
      ∃ z : LinearMap.ker ((kComplex k (gen k) (isHurwitzFamily_gen c)
          (ComponentRing k c.carrier)).d q ((ComplexShape.down ℕ).next q)).hom,
        (let y : (Fin q → c.carrier) →₀ ComponentRing k c.carrier := z.val
         ∀ w, y w ∈ lengthGrade k c.carrier p) ∧
          (kComplex k (gen k) (isHurwitzFamily_gen c)
            (ComponentRing k c.carrier)).moduleCatKerHomologyClass rfl z = x := by
  rw [kHomologyGrading_def]
  simpa only [Nat.nsmul_eq_mul, mul_one, InternalGrading.ofDecomposition_piece] using
    KComplex.mem_homologyGrading_piece_add_iff gen_smul_mem_lengthGrade
      (isHurwitzFamily_gen c) (p := p) (x := x)

/-- There are no classes below the chain degree. -/
theorem kHomologyGrading_piece_eq_bot_of_lt (k : Type*) [CommRing k] (c : ConjClasses G)
    {q n : ℕ} (hn : n < q) : (kHomologyGrading k c q).piece n = ⊥ := by
  rw [kHomologyGrading_def]
  exact KComplex.homologyGrading_piece_eq_bot gen_smul_mem_lengthGrade (isHurwitzFamily_gen c)
    (fun p ↦ by simp; omega)

/-- If right multiplication by an element of the augmentation ideal covers coefficient
degree `n` from degree `p` and is injective in degree `p + 1`, then internal degree `n + q`
of `H_q K(R)` vanishes. -/
theorem kHomologyGrading_piece_eq_bot_of_surjOn_mul {u : ComponentRing k c.carrier}
    (hu : augmentation k c.carrier u = 0) {p n : ℕ} (q : ℕ)
    (hs : Set.SurjOn (· * u) (lengthGrade k c.carrier p) (lengthGrade k c.carrier n))
    (hi : q ≠ 0 → Set.InjOn (· * u) (lengthGrade k c.carrier (p + 1))) :
    (kHomologyGrading k c q).piece (n + q) = ⊥ := by
  let 𝓡 := InternalGrading.ofDecomposition (lengthGrade k c.carrier)
  have hf : ⇑(LinearMap.toSpanSingleton (ComponentRing k c.carrier) _ u) = (· * u) := by
    funext x
    rw [LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have h := KComplex.homologyGrading_piece_le_range_homologyMap_kComplexMap
    (𝓥 := 𝓡) (𝓦 := 𝓡) (δ := 1) (n := n) (p := p) (isHurwitzFamily_gen c)
    (LinearMap.toSpanSingleton _ _ u) gen_smul_mem_lengthGrade gen_smul_mem_lengthGrade q
    (by simpa only [𝓡, InternalGrading.ofDecomposition_piece, hf] using hs)
    (by simpa only [𝓡, InternalGrading.ofDecomposition_piece, hf] using hi)
  have hz := homologyMap_kComplexMulRight_eq_zero hu q
  have he : kComplexMulRight k (gen k) (isHurwitzFamily_gen c) u =
      kComplexMap (LinearMap.toSpanSingleton _ _ u) := by
    ext i : 1
    rw [kComplexMulRight_f, kComplexMap_f]
  rw [he] at hz
  rw [hz, ModuleCat.hom_zero, LinearMap.range_zero, Nat.nsmul_eq_mul, mul_one] at h
  rw [kHomologyGrading_def, eq_bot_iff]
  exact h

/-- **Linear support of regular K-homology** (Ellenberg–Venkatesh–Westerland, Proposition 4.12).
Let `m` be a positive block length with `a ^ m = 1` for every `a ∈ c`. If multiplication by the
stabilization sum of block length `m` is bijective in source degrees above `A₁`, then `H_q K(R)`
vanishes in internal degrees above `A₁ + m + q`. -/
theorem kHomologyGrading_piece_eq_bot_of_bijOn_stabilizationSum_mul
    [Fintype c.carrier] {m A₁ : ℕ} (hm : m ≠ 0) (hp : ∀ a ∈ c.carrier, a ^ m = 1)
    (hU : ∀ p > A₁, Set.BijOn (stabilizationSum k c.carrier m * ·)
      (lengthGrade k c.carrier p) (lengthGrade k c.carrier (p + m)))
    {q n : ℕ} (hn : A₁ + m + q < n) : (kHomologyGrading k c q).piece n = ⊥ := by
  have hc (x : ComponentRing k c.carrier) :
      stabilizationSum k c.carrier m * x = x * stabilizationSum k c.carrier m :=
    (commute_stabilizationSum (fun g _ ha ↦ c.conj_mem_carrier ha g) hp x).eq
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (show m + q ≤ n by omega)
  rw [← add_assoc]
  refine kHomologyGrading_piece_eq_bot_of_surjOn_mul (augmentation_stabilizationSum hm) q
    (p := p) ?_ ?_
  · exact (hU p (by omega)).surjOn.congr fun x _ ↦ hc x
  · exact fun _ ↦ (hU (p + 1) (by omega)).injOn.congr fun x _ ↦ hc x

/-- For a finite group and a nonsplitting class `c`, there is a single `A₁` such that
`H_q K(R)` vanishes in internal degrees above `A₁ + m + q` for every chain degree `q`,
every positive block length `m` satisfying `a ^ m = 1` for all `a ∈ c`, and every commutative
coefficient ring in which the group order is a unit. -/
theorem exists_kHomologyGrading_piece_eq_bot [Finite G] (hc : c.IsNonsplitting) :
    ∃ A₁ : ℕ, ∀ m : ℕ, m ≠ 0 → (∀ a ∈ c.carrier, a ^ m = 1) →
      ∀ (k : Type v) [CommRing k], IsUnit (Nat.card G : k) →
        ∀ q n : ℕ, A₁ + m + q < n → (kHomologyGrading k c q).piece n = ⊥ := by
  let := Fintype.ofFinite c.carrier
  obtain ⟨N, hN⟩ := exists_bijOn_stabilizationSum_mul.{v} hc
  refine ⟨N, fun m hm hp k _ hk q n hn ↦ ?_⟩
  exact kHomologyGrading_piece_eq_bot_of_bijOn_stabilizationSum_mul hm hp
    (fun p h ↦ hN p h.le m hm hp k hk) hn

end TauCeti.ComponentRing
