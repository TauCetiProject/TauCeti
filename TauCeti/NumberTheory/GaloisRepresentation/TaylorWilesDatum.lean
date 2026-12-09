/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic

/-!
# Taylor–Wiles data for a rank-two residual Galois representation

Let `F` be a number field with absolute Galois group `G_F`, let `k` be a field, in practice finite
of characteristic `p`, and let `ρbar : G_F →* GL (Fin 2) k` be a residual representation. Let `S`
be a set of finite places of `F`, in practice containing the places above `p` and those at which
`ρbar` is ramified. A *Taylor–Wiles datum of level `N`* is a finite set `Q` of finite places of
`F`, disjoint from `S`, with an element `α_v` of `k` for each `v ∈ Q`, such that for every
`v ∈ Q`

* the residue field of `v` has `Nv ≡ 1 (mod p ^ N)` elements;
* `ρbar` is unramified at `v`: the inertia group at every prime of `F^alg` above `v` acts
  trivially;
* the image under `ρbar` of an arithmetic Frobenius at `v` has two distinct eigenvalues in `k`, one
  of which is `α_v`.

The places of `Q` are the auxiliary primes of the Taylor–Wiles method, at which lifts of `ρbar`
are allowed to ramify. A lift of `ρbar` decomposes at `v ∈ Q` into two characters, lifting the
two eigenvalues, and their restrictions to inertia factor through the maximal `p`-power quotient
of the residue field units `k(v)ˣ`, a cyclic group of order divisible by `p ^ N`. The eigenvalue
`α_v` selects one of the two characters, and with it the action of that quotient on the
deformation ring; a congruence condition alone does not select it.

For `N ≠ 0` the congruence forces `v ∤ p` (`TaylorWilesDatum.natCast_notMem`). For `N = 0` it is
vacuous, and the remaining conditions say that `Q` consists of places outside `S`, unramified in
`ρbar`, with a chosen one of two distinct Frobenius eigenvalues in `k`.

The Frobenius condition is imposed at every arithmetic Frobenius lift at every prime above `v`.
The characteristic polynomial of `ρbar σ` is the same for all of them, since `ρbar` is unramified
at `v`; that reduction to a single lift is not proved here.

## Main definitions

* `TauCeti.GaloisRep.TaylorWilesDatum ρbar S p N`: Taylor–Wiles data of level `N` for `ρbar`, with
  places outside `S`.
* `TauCeti.GaloisRep.TaylorWilesDatum.empty`: the datum with no places, of every level.
* `TauCeti.GaloisRep.TaylorWilesDatum.ofLE`: a datum of level `N` as a datum of a lower level.
* `TauCeti.GaloisRep.TaylorWilesDatum.map`: extension of the coefficient field.

## Main results

* `TauCeti.GaloisRep.TaylorWilesDatum.natCast_notMem`: for `N ≠ 0`, the places of a datum do not
  lie above `p`.
* `TauCeti.GaloisRep.TaylorWilesDatum.pow_dvd_natCard_units`: `p ^ N` divides the order of
  `k(v)ˣ` at each place `v` of a datum.
* `TauCeti.GaloisRep.TaylorWilesDatum.charpoly_apply`: at a Frobenius lift `σ` at `v`, the
  characteristic polynomial of `ρbar σ` is `(X - α_v) (X - (tr (ρbar σ) - α_v))`, and
  `tr (ρbar σ) - α_v ≠ α_v` (`TaylorWilesDatum.trace_apply_sub_eigenvalue_ne`).
* `TauCeti.GaloisRep.TaylorWilesDatum.separable_charpoly_apply`: that characteristic polynomial is
  separable.
* `TauCeti.GaloisRep.TaylorWilesDatum.apply_ne_scalar`: the image of a Frobenius lift at a place
  of a datum is not a scalar matrix.
* `TauCeti.GaloisRep.TaylorWilesDatum.mem_places_iff`: over a number field, the places of a datum
  are the places where its eigenvalue function is nonzero.

## References

* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math.
  141 (1995), 553–572.
* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §5.6.
* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*, Invent. Math. 178 (2009),
  §5.
-/

public section

open IsDedekindDomain Matrix NumberField Polynomial

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F] {k : Type*} [Field k]

/-- A *Taylor–Wiles datum of level `N`* for a rank-two residual representation
`ρbar : G_F →* GL (Fin 2) k`, relative to a set `S` of finite places of `F` and a natural number
`p` (in practice the residue characteristic): a finite set `places` of finite places of `F`
outside `S`, and for each `v ∈ places` an element `eigenvalue v` of `k`, such that for every
`v ∈ places`

* the residue ring of `v` has `Nv ≡ 1 (mod p ^ N)` elements;
* `ρbar` is unramified at `v`;
* for every arithmetic Frobenius `σ ∈ G_F` at a prime above `v`, the matrix `ρbar σ` has two
  distinct eigenvalues in `k`, one of which is `eigenvalue v`.

The function `eigenvalue` is defined at every finite place and is `0` outside `places`, so that
two data with the same places and the same selected eigenvalues are equal. -/
@[ext]
structure TaylorWilesDatum (ρbar : Field.absoluteGaloisGroup F →* GL (Fin 2) k)
    (S : Set (HeightOneSpectrum (𝓞 F))) (p N : ℕ) where
  /-- The finite set `Q` of Taylor–Wiles places. -/
  places : Finset (HeightOneSpectrum (𝓞 F))
  /-- The selected eigenvalue `α_v` of `ρbar` at an arithmetic Frobenius at `v`; it is `0` when
  `v` is not a Taylor–Wiles place. -/
  eigenvalue : HeightOneSpectrum (𝓞 F) → k
  /-- The selected eigenvalue is `0` outside the Taylor–Wiles places. -/
  eigenvalue_of_notMem {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ places) : eigenvalue v = 0
  /-- The Taylor–Wiles places lie outside `S`. -/
  notMem_of_mem {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ places) : v ∉ S
  /-- The residue ring of a Taylor–Wiles place has `Nv ≡ 1 (mod p ^ N)` elements. -/
  natCard_modEq {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ places) :
    Nat.card (𝓞 F ⧸ v.asIdeal) ≡ 1 [MOD p ^ N]
  /-- `ρbar` is unramified at a Taylor–Wiles place `v`: the inertia group at each maximal ideal of
  the integral closure of `𝓞 F` in `F^alg` above `v` acts trivially. -/
  inertiaGroup_le_ker {v : HeightOneSpectrum (𝓞 F)}
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} (hv : v ∈ places)
    (hQ : Q.IsMaximal) (hQv : Q.under (𝓞 F) = v.asIdeal) : inertiaGroup F Q ≤ ρbar.ker
  /-- At an arithmetic Frobenius `σ` at a prime above a Taylor–Wiles place `v`, the matrix
  `ρbar σ` has two distinct eigenvalues in `k`, one of which is the selected one. -/
  exists_charpoly_apply_eq {v : HeightOneSpectrum (𝓞 F)}
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} {σ : Field.absoluteGaloisGroup F}
    (hv : v ∈ places) (hQ : Q.IsMaximal) (hQv : Q.under (𝓞 F) = v.asIdeal)
    (hσ : IsArithFrobAtIntegralPrime σ Q) :
    ∃ β, β ≠ eigenvalue v ∧
      (ρbar σ : Matrix (Fin 2) (Fin 2) k).charpoly = (X - C (eigenvalue v)) * (X - C β)

namespace TaylorWilesDatum

variable {ρbar : Field.absoluteGaloisGroup F →* GL (Fin 2) k} {S : Set (HeightOneSpectrum (𝓞 F))}
  {p N : ℕ}

/-! ### The empty datum and change of level -/

/-- The Taylor–Wiles datum with no places. It is a datum of every level. -/
protected def empty : TaylorWilesDatum ρbar S p N where
  places := ∅
  eigenvalue := 0
  eigenvalue_of_notMem _ := rfl
  notMem_of_mem hv := absurd hv (Finset.notMem_empty _)
  natCard_modEq hv := absurd hv (Finset.notMem_empty _)
  inertiaGroup_le_ker hv := absurd hv (Finset.notMem_empty _)
  exists_charpoly_apply_eq hv := absurd hv (Finset.notMem_empty _)

instance : Inhabited (TaylorWilesDatum ρbar S p N) :=
  ⟨.empty⟩

@[simp]
theorem places_empty : (.empty : TaylorWilesDatum ρbar S p N).places = ∅ :=
  (rfl)

@[simp]
theorem eigenvalue_empty (v : HeightOneSpectrum (𝓞 F)) :
    (.empty : TaylorWilesDatum ρbar S p N).eigenvalue v = 0 :=
  (rfl)

/-- A Taylor–Wiles datum has no places exactly when it is the empty datum. -/
@[simp]
theorem places_eq_empty_iff {D : TaylorWilesDatum ρbar S p N} : D.places = ∅ ↔ D = .empty := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ places_empty⟩
  ext v
  · rw [h, places_empty]
  · rw [eigenvalue_empty, D.eigenvalue_of_notMem (h ▸ Finset.notMem_empty v)]

/-- A Taylor–Wiles datum of level `N` is a Taylor–Wiles datum of every level `M ≤ N`. -/
def ofLE (D : TaylorWilesDatum ρbar S p N) {M : ℕ} (h : M ≤ N) : TaylorWilesDatum ρbar S p M where
  places := D.places
  eigenvalue := D.eigenvalue
  eigenvalue_of_notMem := D.eigenvalue_of_notMem
  notMem_of_mem := D.notMem_of_mem
  natCard_modEq hv := (D.natCard_modEq hv).of_dvd (pow_dvd_pow p h)
  inertiaGroup_le_ker := D.inertiaGroup_le_ker
  exists_charpoly_apply_eq := D.exists_charpoly_apply_eq

@[simp]
theorem places_ofLE (D : TaylorWilesDatum ρbar S p N) {M : ℕ} (h : M ≤ N) :
    (D.ofLE h).places = D.places :=
  (rfl)

@[simp]
theorem eigenvalue_ofLE (D : TaylorWilesDatum ρbar S p N) {M : ℕ} (h : M ≤ N) :
    (D.ofLE h).eigenvalue = D.eigenvalue :=
  (rfl)

@[simp]
theorem ofLE_refl (D : TaylorWilesDatum ρbar S p N) : D.ofLE le_rfl = D :=
  (rfl)

@[simp]
theorem ofLE_ofLE (D : TaylorWilesDatum ρbar S p N) {M L : ℕ} (h : M ≤ N) (h' : L ≤ M) :
    (D.ofLE h).ofLE h' = D.ofLE (h'.trans h) :=
  (rfl)

@[simp]
theorem ofLE_empty {M : ℕ} (h : M ≤ N) :
    (.empty : TaylorWilesDatum ρbar S p N).ofLE h = .empty :=
  (rfl)

variable (D : TaylorWilesDatum ρbar S p N) {v : HeightOneSpectrum (𝓞 F)}

/-- The Taylor–Wiles places are disjoint from `S`. -/
theorem disjoint_places : Disjoint (D.places : Set (HeightOneSpectrum (𝓞 F))) S :=
  Set.disjoint_left.2 fun _ ↦ D.notMem_of_mem

/-! ### The congruence condition -/

/-- At a positive level, a Taylor–Wiles place does not lie above `p`. -/
theorem natCast_notMem (hN : N ≠ 0) (hv : v ∈ D.places) : (p : 𝓞 F) ∉ v.asIdeal := by
  intro hp
  -- The order `d` of `1` in the residue ring divides both `p` and `Nv ≡ 1 (mod p)`, so `d = 1`.
  have hd : addOrderOf (1 : 𝓞 F ⧸ v.asIdeal) ∣ p :=
    addOrderOf_dvd_of_nsmul_eq_zero <| by
      rw [nsmul_one, ← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
      exact hp
  have h1 : addOrderOf (1 : 𝓞 F ⧸ v.asIdeal) ∣ 1 :=
    (Nat.modEq_zero_iff_dvd.1 <| ((D.natCard_modEq hv).of_dvd
      (hd.trans (dvd_pow_self p hN))).symm.trans
        (Nat.modEq_zero_iff_dvd.2 (addOrderOf_dvd_natCard _)))
  have h0 : (1 : 𝓞 F ⧸ v.asIdeal) = 0 := AddMonoid.addOrderOf_eq_one_iff.1 (Nat.dvd_one.1 h1)
  rw [← map_one (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem] at h0
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h0)

/-- `p ^ N` divides `Nv - 1` at a Taylor–Wiles place `v` of level `N`. -/
theorem pow_dvd_natCard_sub_one (hv : v ∈ D.places) :
    p ^ N ∣ Nat.card (𝓞 F ⧸ v.asIdeal) - 1 := by
  rcases Nat.eq_zero_or_pos (Nat.card (𝓞 F ⧸ v.asIdeal)) with h | h
  · simp [h]
  · exact (Nat.modEq_iff_dvd' h).1 (D.natCard_modEq hv).symm

/-- The norm of a Taylor–Wiles place of level `N` is `≡ 1 (mod p ^ N)`. -/
theorem absNorm_modEq [NumberField F] (hv : v ∈ D.places) :
    Ideal.absNorm v.asIdeal ≡ 1 [MOD p ^ N] := by
  rw [Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
  exact D.natCard_modEq hv

/-- `p ^ N` divides the order of the unit group `k(v)ˣ` of the residue ring at a Taylor–Wiles
place `v` of level `N`. -/
theorem pow_dvd_natCard_units (hv : v ∈ D.places) : p ^ N ∣ Nat.card (𝓞 F ⧸ v.asIdeal)ˣ := by
  rcases Nat.eq_zero_or_pos (Nat.card (𝓞 F ⧸ v.asIdeal)) with h | h
  · -- An infinite residue ring forces `p ^ N = 1`.
    have h1 := D.natCard_modEq hv
    rw [h] at h1
    rw [Nat.dvd_one.1 (Nat.modEq_zero_iff_dvd.1 h1.symm)]
    exact one_dvd _
  · -- A finite residue ring is a field, with `Nv - 1` units.
    have := v.isPrime
    have : Finite (𝓞 F ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero h.ne'
    let _ : Field (𝓞 F ⧸ v.asIdeal) := (Finite.isField_of_domain _).toField
    rw [Nat.card_units]
    exact D.pow_dvd_natCard_sub_one hv

/-! ### The Frobenius eigenvalues -/

section Frobenius

variable {D} {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))}
  {σ : Field.absoluteGaloisGroup F}

/-- At an arithmetic Frobenius `σ` at a prime above a Taylor–Wiles place `v`, the second
eigenvalue of `ρbar σ` is `tr (ρbar σ) - α_v`. -/
theorem charpoly_apply (hv : v ∈ D.places) (hQ : Q.IsMaximal) (hQv : Q.under (𝓞 F) = v.asIdeal)
    (hσ : IsArithFrobAtIntegralPrime σ Q) :
    (ρbar σ : Matrix (Fin 2) (Fin 2) k).charpoly =
      (X - C (D.eigenvalue v)) *
        (X - C ((ρbar σ : Matrix (Fin 2) (Fin 2) k).trace - D.eigenvalue v)) := by
  obtain ⟨β, -, h⟩ := D.exists_charpoly_apply_eq hv hQ hQv hσ
  have htr : (ρbar σ : Matrix (Fin 2) (Fin 2) k).trace = D.eigenvalue v + β := by
    rw [trace_eq_neg_charpoly_nextCoeff, h, (monic_X_sub_C _).nextCoeff_mul (monic_X_sub_C _),
      nextCoeff_X_sub_C, nextCoeff_X_sub_C]
    ring
  rw [h, htr, add_sub_cancel_left]

/-- At an arithmetic Frobenius `σ` at a prime above a Taylor–Wiles place `v`, the two eigenvalues
`α_v` and `tr (ρbar σ) - α_v` of `ρbar σ` are distinct. -/
theorem trace_apply_sub_eigenvalue_ne (hv : v ∈ D.places) (hQ : Q.IsMaximal)
    (hQv : Q.under (𝓞 F) = v.asIdeal) (hσ : IsArithFrobAtIntegralPrime σ Q) :
    (ρbar σ : Matrix (Fin 2) (Fin 2) k).trace - D.eigenvalue v ≠ D.eigenvalue v := by
  obtain ⟨β, hβ, h⟩ := D.exists_charpoly_apply_eq hv hQ hQv hσ
  rw [charpoly_apply hv hQ hQv hσ] at h
  rwa [C_injective (sub_right_injective (mul_left_cancel₀ (X_sub_C_ne_zero _) h))]

/-- The selected eigenvalue at a Taylor–Wiles place `v` is a root of the characteristic polynomial
of `ρbar σ` for every arithmetic Frobenius `σ` at a prime above `v`. -/
theorem isRoot_charpoly_apply_eigenvalue (hv : v ∈ D.places) (hQ : Q.IsMaximal)
    (hQv : Q.under (𝓞 F) = v.asIdeal) (hσ : IsArithFrobAtIntegralPrime σ Q) :
    (ρbar σ : Matrix (Fin 2) (Fin 2) k).charpoly.IsRoot (D.eigenvalue v) := by
  rw [charpoly_apply hv hQ hQv hσ]
  simp

/-- The characteristic polynomial of `ρbar σ` is separable for every arithmetic Frobenius `σ` at a
prime above a Taylor–Wiles place. -/
theorem separable_charpoly_apply (hv : v ∈ D.places) (hQ : Q.IsMaximal)
    (hQv : Q.under (𝓞 F) = v.asIdeal) (hσ : IsArithFrobAtIntegralPrime σ Q) :
    (ρbar σ : Matrix (Fin 2) (Fin 2) k).charpoly.Separable := by
  rw [charpoly_apply hv hQ hQv hσ]
  exact separable_X_sub_C.mul separable_X_sub_C <| isCoprime_X_sub_C_of_isUnit_sub <|
    (sub_ne_zero.2 (trace_apply_sub_eigenvalue_ne hv hQ hQv hσ).symm).isUnit

/-- The image of an arithmetic Frobenius at a prime above a Taylor–Wiles place is not a scalar
matrix. -/
theorem apply_ne_scalar (hv : v ∈ D.places) (hQ : Q.IsMaximal) (hQv : Q.under (𝓞 F) = v.asIdeal)
    (hσ : IsArithFrobAtIntegralPrime σ Q) (c : k) :
    (ρbar σ : Matrix (Fin 2) (Fin 2) k) ≠ scalar (Fin 2) c := by
  intro h
  have hroot := isRoot_charpoly_apply_eigenvalue hv hQ hQv hσ
  have hne := trace_apply_sub_eigenvalue_ne hv hQ hQv hσ
  rw [h] at hroot hne
  have hα : D.eigenvalue v = c := by
    simpa [scalar_apply, charpoly_diagonal, sub_eq_zero] using hroot
  exact hne (by simp [hα, scalar_apply, trace_diagonal, two_mul])

/-- The selected eigenvalue at a Taylor–Wiles place `v` is nonzero, given an arithmetic Frobenius
at a prime above `v`. -/
theorem eigenvalue_ne_zero_of_isArithFrobAtIntegralPrime (hv : v ∈ D.places) (hQ : Q.IsMaximal)
    (hQv : Q.under (𝓞 F) = v.asIdeal) (hσ : IsArithFrobAtIntegralPrime σ Q) :
    D.eigenvalue v ≠ 0 := by
  intro h0
  have hroot := isRoot_charpoly_apply_eigenvalue hv hQ hQv hσ
  rw [h0, IsRoot.def, ← coeff_zero_eq_eval_zero] at hroot
  have hdet := det_eq_sign_charpoly_coeff (ρbar σ : Matrix (Fin 2) (Fin 2) k)
  rw [hroot, mul_zero] at hdet
  exact ((isUnit_iff_isUnit_det _).1 (ρbar σ).isUnit).ne_zero hdet

/-- Over a number field, the selected eigenvalue at a Taylor–Wiles place is nonzero. -/
theorem eigenvalue_ne_zero [NumberField F] (hv : v ∈ D.places) : D.eigenvalue v ≠ 0 := by
  have := v.isMaximal
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := integralClosure (𝓞 F) (AlgebraicClosure F)) v.asIdeal
  have hQv : Q.under (𝓞 F) = v.asIdeal := ((Ideal.liesOver_iff _ _).1 hQv).symm
  have := hQ.isPrime
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAtIntegralPrime_of_ne_bot Q
    fun h ↦ v.ne_bot (by rw [← hQv, h, Ideal.under_bot])
  exact eigenvalue_ne_zero_of_isArithFrobAtIntegralPrime hv hQ hQv hσ

/-- Over a number field, the Taylor–Wiles places are the places at which the selected eigenvalue
is nonzero. -/
theorem mem_places_iff [NumberField F] : v ∈ D.places ↔ D.eigenvalue v ≠ 0 :=
  ⟨eigenvalue_ne_zero, fun h ↦ by_contra fun hv ↦ h (D.eigenvalue_of_notMem hv)⟩

end Frobenius

/-! ### Extension of the coefficient field -/

/-- Extension of the coefficient field: a Taylor–Wiles datum for `ρbar` gives one for the
composite of `ρbar` with `GL (Fin 2) k → GL (Fin 2) K`, with the same places and the images of the
selected eigenvalues. -/
def map (D : TaylorWilesDatum ρbar S p N) {K : Type*} [Field K] (f : k →+* K) :
    TaylorWilesDatum ((GeneralLinearGroup.map f).comp ρbar) S p N where
  places := D.places
  eigenvalue v := f (D.eigenvalue v)
  eigenvalue_of_notMem hv := by rw [D.eigenvalue_of_notMem hv, map_zero]
  notMem_of_mem := D.notMem_of_mem
  natCard_modEq := D.natCard_modEq
  inertiaGroup_le_ker hv hQ hQv :=
    (D.inertiaGroup_le_ker hv hQ hQv).trans
      ((ρbar.ker_le_comap _).trans_eq (MonoidHom.comap_ker _ ρbar))
  exists_charpoly_apply_eq {_ _ σ} hv hQ hQv hσ := by
    obtain ⟨β, hβ, h⟩ := D.exists_charpoly_apply_eq hv hQ hQv hσ
    refine ⟨f β, fun e ↦ hβ (f.injective e), ?_⟩
    have hmap : ((GeneralLinearGroup.map f) (ρbar σ) : Matrix (Fin 2) (Fin 2) K) =
        (ρbar σ : Matrix (Fin 2) (Fin 2) k).map f := by
      ext i j
      exact GeneralLinearGroup.map_apply f i j (ρbar σ)
    rw [MonoidHom.comp_apply, hmap, charpoly_map, h]
    simp

@[simp]
theorem places_map {K : Type*} [Field K] (f : k →+* K) : (D.map f).places = D.places :=
  (rfl)

@[simp]
theorem eigenvalue_map {K : Type*} [Field K] (f : k →+* K) (v : HeightOneSpectrum (𝓞 F)) :
    (D.map f).eigenvalue v = f (D.eigenvalue v) :=
  (rfl)

@[simp]
theorem map_empty {K : Type*} [Field K] (f : k →+* K) :
    (.empty : TaylorWilesDatum ρbar S p N).map f = .empty := by
  ext <;> simp

/-- Extension of the coefficient field commutes with lowering the level. -/
theorem map_ofLE {K : Type*} [Field K] (f : k →+* K) {M : ℕ} (h : M ≤ N) :
    (D.ofLE h).map f = (D.map f).ofLE h :=
  (rfl)

end TaylorWilesDatum

end TauCeti.GaloisRep
