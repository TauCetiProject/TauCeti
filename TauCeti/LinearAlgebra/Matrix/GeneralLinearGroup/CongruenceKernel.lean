/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.ZMod
import TauCeti.GroupTheory.Torsion.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.RootsOfUnity.Congruence

/-!
# Finite subgroups of `GL n` inject modulo an odd prime

Let `ℓ` be an odd prime and `R` a commutative ring in which `ℓ` is a non-zero-divisor and which is
`ℓ`-adically separated, such as `ℤ` or `ℤ_[ℓ]`. An invertible matrix over `R` that is congruent
to `1` modulo `ℓ` and is not `1` has infinite order. Equivalently, the kernel of reduction modulo
`ℓ` on `GL n R` is torsion-free, so reduction modulo `ℓ` is injective on every finite subgroup of
`GL n R`. For `R = ℤ` and `ℓ = 3`, every finite subgroup of `GL n ℤ` embeds into `GL n (ZMod 3)`.
This bounds, for instance, the finite image of a Galois group acting on a lattice of rank `n` by
`|GL n (ZMod 3)|`.

The prime `2` is excluded: `-1 ∈ GL 1 ℤ` reduces to `1` modulo `2` and has order `2`
(`Matrix.GeneralLinearGroup.not_isMulTorsionFree_ker_map_intCast_two`).

## Main results

* `Matrix.isLeftRegular_scalar`, `Matrix.eq_zero_of_forall_scalar_pow_dvd`: regularity and
  `r`-adic separatedness of `R` pass to the scalar matrix `r` in `Matrix n n R`.
* `Matrix.GeneralLinearGroup.isMulTorsionFree_ker_map`: if `φ : R →+* S` has kernel contained in
  `ℓ R`, the kernel of `GL n R → GL n S` is torsion-free.
* `Matrix.GeneralLinearGroup.injective_domRestrict_map`,
  `Matrix.GeneralLinearGroup.natCard_le_natCard_map`: under the same hypotheses,
  `GL n R → GL n S` is injective on every finite subgroup, which therefore has at most
  `|GL n S|` elements.
* `Matrix.GeneralLinearGroup.isMulTorsionFree_ker_map_toZMod`,
  `Matrix.GeneralLinearGroup.injective_domRestrict_map_toZMod`: the first congruence subgroup of
  `GL n ℤ_[ℓ]` is torsion-free, and reduction `GL n ℤ_[ℓ] → GL n (ZMod ℓ)` is injective on every
  finite subgroup.
* `Matrix.GeneralLinearGroup.map_intCast_eq_one_iff_natCast_dvd_sub_one`: reduction to the
  identity modulo any `m` is equivalent to divisibility of `g - 1` by `m` in the matrix ring.
* `Matrix.GeneralLinearGroup.eq_one_of_isOfFinOrder_of_map_intCast_eq_one`: Minkowski’s lemma
  gives torsion-freeness of the integer congruence kernel for every `3 ≤ m`, including even `m`.
* `Matrix.GeneralLinearGroup.isMulTorsionFree_ker_map_intCast`,
  `Matrix.GeneralLinearGroup.injective_domRestrict_map_intCast`: for an odd prime `p`, the kernel
  of reduction `GL n ℤ → GL n (ZMod p)` is torsion-free, and the reduction is injective on every
  finite subgroup.
* `Matrix.GeneralLinearGroup.natCard_le_natCard_zmod_three`: a finite subgroup of `GL n ℤ` has at
  most `|GL n (ZMod 3)|` elements.

## Implementation notes

Torsion-freeness of the congruence kernel is Serre's lemma
`TauCeti.eq_one_of_isOfFinOrder_of_pow_dvd_sub_one`, applied in the matrix ring `Matrix n n R`
with `k = 1`; this is where `ℓ ≥ 3` is used. For arbitrary integer moduli `m ≥ 3`, apply the
same lemma to a prime power `p ^ k ≥ 3` dividing `m`.

## References

* H. Minkowski, *Zur Theorie der positiven quadratischen Formen*, J. Reine Angew. Math. 101 (1887),
  196–202.
* D. Huybrechts, *Lectures on K3 surfaces*, Cambridge Stud. Adv. Math. 158, Chapter 17, proof of
  Lemma 2.6.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Left multiplication by the scalar matrix `r` is injective when multiplication by `r` is
injective on `R`. -/
theorem isLeftRegular_scalar {r : R} (h : IsSMulRegular R r) : IsLeftRegular (scalar n r) :=
  fun x y hxy ↦ h.matrix (by simpa only [scalar_apply, ← smul_eq_diagonal_mul] using hxy)

/-- If `R` is `r`-adically separated, the only matrix over `R` divisible by every power of the
scalar matrix `r` is `0`. -/
theorem eq_zero_of_forall_scalar_pow_dvd {r : R} (h : IsHausdorff (Ideal.span {r}) R)
    {x : Matrix n n R} (hx : ∀ k : ℕ, scalar n r ^ k ∣ x) : x = 0 := by
  have := h
  refine Matrix.ext fun i j ↦ congrFun (TauCeti.eq_zero_of_forall_pow_dvd r fun k j ↦ ?_) j
  obtain ⟨z, rfl⟩ := hx k
  rw [← map_pow, scalar_apply, ← smul_eq_diagonal_mul]
  exact Dvd.intro _ rfl

end Matrix

namespace Matrix.GeneralLinearGroup

variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]

/-- **The congruence kernel is torsion-free.** Let `ℓ` be an odd prime and `R` a commutative ring
in which `ℓ` is a non-zero-divisor and which is `ℓ`-adically separated. For a ring hom `φ : R →+* S`
whose kernel lies in `ℓ R`, the kernel of `GL n R → GL n S` is torsion-free: an invertible matrix
congruent to `1` modulo `ker φ` and of finite order is `1`. -/
theorem isMulTorsionFree_ker_map {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : Odd ℓ)
    (hreg : IsSMulRegular R (ℓ : R)) (hsep : IsHausdorff (Ideal.span {(ℓ : R)}) R) (φ : R →+* S)
    (hφ : RingHom.ker φ ≤ Ideal.span {(ℓ : R)}) :
    IsMulTorsionFree (map (n := n) φ).ker := by
  refine IsMulTorsionFree.of_not_isOfFinOrder ?_
  rintro ⟨g, hg⟩ hne hfin
  refine hne ?_
  -- the entries of `g - 1` are multiples of `ℓ`
  have hgφ : (g : Matrix n n R).map φ = 1 := by
    simpa [Units.ext_iff] using MonoidHom.mem_ker.mp hg
  have hdvd (i j : n) : ∃ r : R, r * ℓ = (g - 1 : Matrix n n R) i j := by
    refine Ideal.mem_span_singleton'.mp (hφ (RingHom.mem_ker.mpr ?_))
    have h0 : φ.mapMatrix ((g : Matrix n n R) - 1) = 0 := by
      rw [map_sub, map_one, RingHom.mapMatrix_apply, hgφ, sub_self]
    simpa using congrFun (congrFun h0 i) j
  choose Y hY using hdvd
  -- apply Serre's lemma in the matrix ring, where multiplication by `ℓ` is scalar multiplication
  have hregM : IsLeftRegular (ℓ : Matrix n n R) := by
    simpa using Matrix.isLeftRegular_scalar (n := n) hreg
  have hsepM (x : Matrix n n R) (hx : ∀ k : ℕ, (ℓ : Matrix n n R) ^ k ∣ x) : x = 0 :=
    Matrix.eq_zero_of_forall_scalar_pow_dvd hsep (by simpa using hx)
  have hk : 3 ≤ ℓ ^ 1 := by
    obtain ⟨m, hm⟩ := hodd
    have := hℓ.two_le
    rw [pow_one]
    omega
  have hg1 : (ℓ : Matrix n n R) ^ 1 ∣ (g : Matrix n n R) - 1 := by
    refine ⟨Matrix.of Y, ?_⟩
    rw [pow_one, ← nsmul_eq_mul]
    ext i j
    simp [← hY, mul_comm]
  have := TauCeti.eq_one_of_isOfFinOrder_of_pow_dvd_sub_one hℓ hregM hsepM hk
    (Units.isOfFinOrder_val.mpr ((Subgroup.subtype _).isOfFinOrder hfin)) hg1
  exact Subtype.ext (Units.ext this)

/-- **Reduction is injective on finite subgroups.** Under the hypotheses of
`Matrix.GeneralLinearGroup.isMulTorsionFree_ker_map`, the map `GL n R → GL n S` induced by `φ` is
injective on every finite subgroup of `GL n R`. -/
theorem injective_domRestrict_map {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : Odd ℓ)
    (hreg : IsSMulRegular R (ℓ : R)) (hsep : IsHausdorff (Ideal.span {(ℓ : R)}) R) (φ : R →+* S)
    (hφ : RingHom.ker φ ≤ Ideal.span {(ℓ : R)}) (G : Subgroup (GL n R)) [Finite G] :
    Function.Injective ((map φ).domRestrict G) :=
  have := isMulTorsionFree_ker_map (n := n) hℓ hodd hreg hsep φ hφ
  (map φ).injective_domRestrict_of_isMulTorsion isMulTorsion_of_finite

/-- Under the hypotheses of `Matrix.GeneralLinearGroup.isMulTorsionFree_ker_map`, a finite subgroup
of `GL n R` has at most `|GL n S|` elements, since it embeds into `GL n S`. -/
theorem natCard_le_natCard_map {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : Odd ℓ)
    (hreg : IsSMulRegular R (ℓ : R)) (hsep : IsHausdorff (Ideal.span {(ℓ : R)}) R) (φ : R →+* S)
    (hφ : RingHom.ker φ ≤ Ideal.span {(ℓ : R)}) [Finite S] (G : Subgroup (GL n R)) [Finite G] :
    Nat.card G ≤ Nat.card (GL n S) :=
  Nat.card_le_card_of_injective _ (injective_domRestrict_map hℓ hodd hreg hsep φ hφ G)

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- **The first congruence subgroup of `GL n ℤ_[p]` is torsion-free** for an odd prime `p`: the
kernel of reduction `GL n ℤ_[p] → GL n (ZMod p)` has no nontrivial element of finite order. -/
theorem isMulTorsionFree_ker_map_toZMod (hp : Odd p) :
    IsMulTorsionFree (map (n := n) (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).ker := by
  exact isMulTorsionFree_ker_map Fact.out hp (IsSMulRegular.of_ne_zero (by exact_mod_cast
    (Fact.out : p.Prime).ne_zero)) inferInstance _
    (by rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p])

/-- **Finite subgroups of `GL n ℤ_[p]` inject modulo `p`** for an odd prime `p`: reduction
`GL n ℤ_[p] → GL n (ZMod p)` is injective on every finite subgroup. -/
theorem injective_domRestrict_map_toZMod (hp : Odd p) (G : Subgroup (GL n ℤ_[p])) [Finite G] :
    Function.Injective ((map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).domRestrict G) :=
  have := isMulTorsionFree_ker_map_toZMod (n := n) hp
  (map _).injective_domRestrict_of_isMulTorsion isMulTorsion_of_finite

end Padic

section Int

/-- Reduction of `g : GL n ℤ` modulo `m` is the identity exactly when `g - 1` is divisible by
the scalar matrix `m` in the ring of integer matrices. -/
theorem map_intCast_eq_one_iff_natCast_dvd_sub_one (g : GL n ℤ) (m : ℕ) :
    map (Int.castRingHom (ZMod m)) g = 1 ↔ (m : Matrix n n ℤ) ∣ (g : Matrix n n ℤ) - 1 := by
  have hmatrix : map (Int.castRingHom (ZMod m)) g = 1 ↔
      (Int.castRingHom (ZMod m)).mapMatrix ((g : Matrix n n ℤ) - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact Units.ext_iff
  rw [hmatrix]
  constructor
  · intro hzero
    have hentry (i j : n) : (m : ℤ) ∣ ((g : Matrix n n ℤ) - 1) i j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (congrFun hzero i) j)
    choose Y hY using hentry
    refine ⟨Matrix.of Y, ?_⟩
    rw [← nsmul_eq_mul]
    ext i j
    simpa only [Matrix.smul_apply, Matrix.of_apply, nsmul_eq_mul] using hY i j
  · rintro ⟨Y, hY⟩
    have hcast : (m : Matrix n n (ZMod m)) = 0 := by
      rw [← Matrix.diagonal_natCast, ZMod.natCast_self, Matrix.diagonal_zero]
    rw [hY, map_mul, map_natCast, hcast, zero_mul]

/-- **Minkowski’s lemma.** An element of finite order in `GL n ℤ` that reduces to the identity
in `GL n (ZMod m)` for `3 ≤ m` is the identity. See H. Minkowski,
*Zur Theorie der positiven quadratischen Formen*, J. Reine Angew. Math. 101 (1887), 196–202. -/
theorem eq_one_of_isOfFinOrder_of_map_intCast_eq_one (g : GL n ℤ) {m : ℕ} (hm : 3 ≤ m)
    (hg : IsOfFinOrder g)
    (hmap : map (Int.castRingHom (ZMod m)) g = 1) : g = 1 := by
  obtain ⟨p, k, hp, hk, hpm⟩ : ∃ p k : ℕ, p.Prime ∧ 3 ≤ p ^ k ∧ p ^ k ∣ m := by
    rcases m.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨k, rfl⟩ | ⟨p, hp, hd, ho⟩
    · exact ⟨2, k, Nat.prime_two, hm, dvd_rfl⟩
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        obtain ⟨a, ha⟩ := ho
        omega
      exact ⟨p, 1, hp, by simpa only [pow_one] using hp3, by simpa only [pow_one] using hd⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hreg : IsLeftRegular (p : Matrix n n ℤ) := by
    simpa only [Matrix.scalar_apply, Matrix.diagonal_natCast] using
      Matrix.isLeftRegular_scalar (n := n) (IsSMulRegular.of_ne_zero hp0)
  have hsep : IsHausdorff (Ideal.span {(p : ℤ)}) ℤ := by
    apply IsHausdorff.of_isDomain
    rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
    have := hp.two_le
    omega
  have hsepM (x : Matrix n n ℤ) (hx : ∀ j : ℕ, (p : Matrix n n ℤ) ^ j ∣ x) : x = 0 :=
    Matrix.eq_zero_of_forall_scalar_pow_dvd hsep
      (by simpa only [Matrix.scalar_apply, Matrix.diagonal_natCast] using hx)
  have hdvd : (p : Matrix n n ℤ) ^ k ∣ (g : Matrix n n ℤ) - 1 := by
    rw [← Nat.cast_pow]
    exact (Nat.cast_dvd_cast hpm).trans ((map_intCast_eq_one_iff_natCast_dvd_sub_one g m).mp hmap)
  exact Units.ext (TauCeti.eq_one_of_isOfFinOrder_of_pow_dvd_sub_one hp hreg hsepM hk
    (Units.isOfFinOrder_val.mpr hg) hdvd)

/-- **The kernel of `GL n ℤ → GL n (ZMod p)` is torsion-free** for an odd prime `p`: an integer
matrix of finite order congruent to `1` modulo `p` is `1`. -/
theorem isMulTorsionFree_ker_map_intCast {p : ℕ} [hp : Fact p.Prime] (hodd : Odd p) :
    IsMulTorsionFree (map (n := n) (Int.castRingHom (ZMod p))).ker :=
  isMulTorsionFree_ker_map hp.out hodd (.of_ne_zero (by exact_mod_cast hp.out.ne_zero))
    (.of_isDomain _ (by
      rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
      have := hp.out.two_le
      omega)) _
    (ZMod.ker_intCastRingHom p).le

/-- **Finite subgroups of `GL n ℤ` inject modulo an odd prime `p`**: reduction
`GL n ℤ → GL n (ZMod p)` is injective on every finite subgroup. -/
theorem injective_domRestrict_map_intCast {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    (G : Subgroup (GL n ℤ)) [Finite G] :
    Function.Injective ((map (Int.castRingHom (ZMod p))).domRestrict G) :=
  have := isMulTorsionFree_ker_map_intCast (n := n) hodd
  (map _).injective_domRestrict_of_isMulTorsion isMulTorsion_of_finite

/-- A finite subgroup of `GL n ℤ` has at most `|GL n (ZMod 3)|` elements, since it embeds into
`GL n (ZMod 3)` by reduction. -/
theorem natCard_le_natCard_zmod_three {G : Subgroup (GL n ℤ)} [Finite G] :
    Nat.card G ≤ Nat.card (GL n (ZMod 3)) :=
  Nat.card_le_card_of_injective _ (injective_domRestrict_map_intCast (p := 3) (by decide) G)

/-- Oddness is needed: the kernel of `GL n ℤ → GL n (ZMod 2)` contains `-1`, of order `2`, as soon
as `n` is nonempty. -/
theorem not_isMulTorsionFree_ker_map_intCast_two [Nonempty n] :
    ¬IsMulTorsionFree (map (n := n) (Int.castRingHom (ZMod 2))).ker := by
  rw [not_isMulTorsionFree_iff_isOfFinOrder]
  refine ⟨⟨-1, ?_⟩, ?_, isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by ext1; simp⟩⟩
  · rw [MonoidHom.mem_ker]
    ext i j
    by_cases h : i = j <;> simp [h]
  · intro h
    have := congrArg (fun g : (map (n := n) (Int.castRingHom (ZMod 2))).ker ↦
      ((g : GL n ℤ) : Matrix n n ℤ) (Classical.arbitrary n) (Classical.arbitrary n)) h
    simp at this

end Int

end Matrix.GeneralLinearGroup
