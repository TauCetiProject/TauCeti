/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.GroupTheory.PGroup.MaximalQuotient
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Transitivity
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Separable
import TauCeti.FieldTheory.Finite.Card
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Quotient.Basic
import TauCeti.RingTheory.Ideal.FiniteQuotient

/-!
# Taylor–Wiles data for a rank-two residual Galois representation

Let `F` be a number field with absolute Galois group `G_F`, let `k` be a field, in practice finite
of characteristic `p`, and let `ρbar : G_F →* GL (Fin 2) k` be a residual representation. Let `S`
be a set of finite places of `F`, in practice containing the places above `p` and those at which
`ρbar` is ramified. A *Taylor–Wiles datum of level `N`* is a finite set `Q` of finite places of
`F`, disjoint from `S`, with an element `α_v` of `k` for each `v ∈ Q`, such that for every
`v ∈ Q`

* the residue ring of `v` has `Nat.card ≡ 1 (mod p ^ N)` (`Nat.card` is `0` for an infinite type, so
  an infinite residue ring satisfies this only when `p ^ N = 1`; for a number field it is the
  finite norm `Nv`);
* `ρbar` is unramified at `v`: the inertia group at every prime of `F^alg` above `v` acts
  trivially;
* the image under `ρbar` of an arithmetic Frobenius at `v` has two distinct eigenvalues in `k`, one
  of which is `α_v`.

The places of `Q` are the auxiliary primes of the Taylor–Wiles method, at which lifts of `ρbar`
are allowed to ramify. In the positive-level setting of the method (residue characteristic `p`,
`N ≠ 0`, so that `v ∤ p` and `Nv ≡ 1 (mod p)`), a continuous deformation of `ρbar` decomposes at
`v ∈ Q` into two characters, lifting the two eigenvalues, and their restrictions to inertia factor
through the maximal `p`-power quotient `Δ_v` of the residue field units `k(v)ˣ`, a cyclic group of
order divisible by `p ^ N`. The eigenvalue `α_v` selects one of the two characters, and with it the
action of `Δ_v` on the deformation ring; a congruence condition alone does not select it. The
characters and the action are not formalised here.

The group `Δ_Q = ∏_{v ∈ Q} Δ_v` is formalised (`TaylorWilesDatum.delta`). Here `Δ_v` is the
quotient of `k(v)ˣ` by its `ordProj[p] #k(v)ˣ`-th powers: for prime `p` it is the maximal
`p`-quotient of `k(v)ˣ`, of order the `p`-part of `Nv - 1`. Since `p ^ N` divides that order, each
`Δ_v` reduces modulo `p ^ N` to `ZMod (p ^ N)`, and `Δ_Q ⧸ Δ_Q^(p^N) ≃* (ZMod (p ^ N))^Q`.

For `N ≠ 0` the congruence forces `v ∤ p` (`TaylorWilesDatum.natCast_notMem`). For `N = 0` it is
vacuous, and the remaining conditions say that `Q` consists of places outside `S`, unramified in
`ρbar`, with a chosen one of two distinct Frobenius eigenvalues in `k`.

The Frobenius condition is imposed at every arithmetic Frobenius lift at every prime above `v`,
that is, at every element of `TauCeti.GaloisRep.frobeniusSet {v}`. The characteristic polynomial
of `ρbar σ` is the same for all of them, since `ρbar` is unramified at `v`
(`TauCeti.GaloisRep.charpoly_apply_eq_of_mem_frobeniusSet`): two lifts at the same prime differ
by inertia, and lifts at different primes above `v` are conjugate. A datum with a prescribed
finite set of places therefore exists as soon as each place satisfies the conditions
(`TauCeti.GaloisRep.TaylorWilesDatum.exists_places_eq`).

## Main definitions

* `TauCeti.GaloisRep.TaylorWilesDatum ρbar S p N`: Taylor–Wiles data of level `N` for `ρbar`, with
  places outside `S`.
* `TauCeti.GaloisRep.TaylorWilesDatum.empty`: the datum with no places, of every level.
* `TauCeti.GaloisRep.TaylorWilesDatum.ofLE`: a datum of level `N` as a datum of a lower level.
* `TauCeti.GaloisRep.TaylorWilesDatum.map`: extension of the coefficient field.
* `TauCeti.GaloisRep.TaylorWilesDatum.delta`: the group `Δ_Q`, the product over `v ∈ Q` of the
  maximal `p`-power quotients `Δ_v` of `k(v)ˣ`.
* `TauCeti.GaloisRep.TaylorWilesDatum.deltaModPowMulEquiv`: for prime `p`, an isomorphism
  `Δ_Q ⧸ Δ_Q^(p^N) ≃* (Q → ZMod (p ^ N))`.

## Main results

* `TauCeti.GaloisRep.charpoly_apply_eq_of_mem_frobeniusSet`: a representation unramified at `v`
  has the same characteristic polynomial at all Frobenius lifts at primes above `v`.
* `TauCeti.GaloisRep.TaylorWilesDatum.exists_places_eq`: a finite set of places outside `S`
  satisfying the conditions above is the set of places of a datum.
* `TauCeti.GaloisRep.TaylorWilesDatum.natCast_notMem`: for `N ≠ 0`, the places of a datum do not
  lie above `p`.
* `TauCeti.GaloisRep.TaylorWilesDatum.pow_dvd_natCard_units`: `p ^ N` divides `Nat.card k(v)ˣ`
  at each place `v ∈ D.places` of a datum.
* `TauCeti.GaloisRep.TaylorWilesDatum.charpoly_apply`: at a Frobenius lift `σ` at a place
  `v ∈ D.places`, the characteristic polynomial of `ρbar σ` is
  `(X - α_v) (X - (tr (ρbar σ) - α_v))`, and `tr (ρbar σ) - α_v ≠ α_v`
  (`TaylorWilesDatum.trace_apply_sub_eigenvalue_ne`).
* `TauCeti.GaloisRep.TaylorWilesDatum.separable_charpoly_apply`: for `v ∈ D.places`, that
  characteristic polynomial is separable.
* `TauCeti.GaloisRep.TaylorWilesDatum.apply_ne_scalar`: for `v ∈ D.places`, the image of a
  Frobenius lift at `v` is not a scalar matrix.
* `TauCeti.GaloisRep.TaylorWilesDatum.eigenvalue_ne_zero_of_finite` and
  `TauCeti.GaloisRep.TaylorWilesDatum.mem_places_iff_of_finite`: at a place `v` with finite residue
  ring, the selected eigenvalue is nonzero if `v ∈ D.places`, and `v` is a place of the datum
  exactly when its eigenvalue at `v` is nonzero;
  `TaylorWilesDatum.eigenvalue_ne_zero` and `TaylorWilesDatum.mem_places_iff` are the number-field
  forms.
* `TauCeti.GaloisRep.TaylorWilesDatum.pow_dvd_ordProj_natCard_units`: for prime `p`, `p ^ N`
  divides the `p`-part of `#k(v)ˣ` at each place `v ∈ D.places` of a datum.
* `TauCeti.GaloisRep.TaylorWilesDatum.natCard_delta` and
  `TauCeti.GaloisRep.TaylorWilesDatum.isPGroup_delta`: `Δ_Q` has order
  `∏_{v ∈ Q} ordProj[p] #k(v)ˣ`, so it is a `p`-group.
* `TauCeti.GaloisRep.TaylorWilesDatum.natCard_delta_modPow`: for prime `p`, `Δ_Q ⧸ Δ_Q^(p^N)` has
  order `p ^ (N * #Q)`.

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

open scoped Pointwise in
/-- **Frobenius characteristic polynomials at an unramified place.** If the inertia group at every
maximal ideal of `O` above `v` lies in the kernel of `ρ : G_F →* GL_n(R)`, then `ρ σ` and `ρ τ`
have the same characteristic polynomial for any two arithmetic Frobenius lifts `σ, τ` at primes
above `v`. -/
theorem charpoly_apply_eq_of_mem_frobeniusSet [PerfectField F] {n R : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] {ρ : Field.absoluteGaloisGroup F →* GL n R}
    {v : HeightOneSpectrum (𝓞 F)}
    (hin : ∀ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal →
      Q.under (𝓞 F) = v.asIdeal → inertiaGroup F Q ≤ ρ.ker)
    {σ τ : Field.absoluteGaloisGroup F} (hσ : σ ∈ frobeniusSet {v}) (hτ : τ ∈ frobeniusSet {v}) :
    (ρ σ : Matrix n n R).charpoly = (ρ τ : Matrix n n R).charpoly := by
  obtain ⟨w, hw, Q, hQ, hQw, hσQ⟩ := mem_frobeniusSet.1 hσ
  obtain ⟨w', hw', Q', hQ', hQ'w', hτQ'⟩ := mem_frobeniusSet.1 hτ
  rw [Set.mem_singleton_iff] at hw hw'
  subst hw hw'
  have := hQ.isPrime
  have := hQ'.isPrime
  -- `Q' = g • Q`, and `g⁻¹ τ g` is a Frobenius lift at `Q`, differing from `σ` by inertia.
  obtain ⟨g, rfl⟩ := exists_smul_eq_of_under_eq Q Q' (hQw.trans hQ'w'.symm)
  have h := hτQ'.conj g⁻¹
  rw [inv_smul_smul, inv_inv] at h
  have hker : σ * (g⁻¹ * τ * g)⁻¹ ∈ ρ.ker := hin Q hQ hQw (hσQ.mul_inv_mem_inertia h)
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hker
  simp [hker, coe_units_inv]

/-- A *Taylor–Wiles datum of level `N`* for a rank-two residual representation
`ρbar : G_F →* GL (Fin 2) k`, relative to a set `S` of finite places of `F` and a natural number
`p` (in practice the residue characteristic): a finite set `places` of finite places of `F`
outside `S`, and for each `v ∈ places` an element `eigenvalue v` of `k`, such that for every
`v ∈ places`

* the residue ring of `v` has `Nat.card ≡ 1 (mod p ^ N)` (the norm `Nv` over a number field);
* `ρbar` is unramified at `v`;
* for every arithmetic Frobenius `σ ∈ G_F` at a prime above `v`, that is, every
  `σ ∈ frobeniusSet {v}`, the matrix `ρbar σ` has two distinct eigenvalues in `k`, one of which is
  `eigenvalue v`.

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
  /-- The residue ring of a Taylor–Wiles place has `Nat.card ≡ 1 (mod p ^ N)`. -/
  natCard_modEq {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ places) :
    Nat.card (𝓞 F ⧸ v.asIdeal) ≡ 1 [MOD p ^ N]
  /-- `ρbar` is unramified at a Taylor–Wiles place `v`: the inertia group at each maximal ideal of
  the integral closure of `𝓞 F` in `F^alg` above `v` acts trivially. -/
  inertiaGroup_le_ker {v : HeightOneSpectrum (𝓞 F)}
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} (hv : v ∈ places)
    (hQ : Q.IsMaximal) (hQv : Q.under (𝓞 F) = v.asIdeal) : inertiaGroup F Q ≤ ρbar.ker
  /-- At an arithmetic Frobenius `σ` at a prime above a Taylor–Wiles place `v`, the matrix
  `ρbar σ` has two distinct eigenvalues in `k`, one of which is the selected one. -/
  exists_charpoly_apply_eq {v : HeightOneSpectrum (𝓞 F)} {σ : Field.absoluteGaloisGroup F}
    (hv : v ∈ places) (hσ : σ ∈ frobeniusSet {v}) :
    ∃ β, β ≠ eigenvalue v ∧
      (ρbar σ : Matrix (Fin 2) (Fin 2) k).charpoly = (X - C (eigenvalue v)) * (X - C β)

namespace TaylorWilesDatum

variable {ρbar : Field.absoluteGaloisGroup F →* GL (Fin 2) k} {S : Set (HeightOneSpectrum (𝓞 F))}
  {p N : ℕ}

/-- **A datum with prescribed places.** A finite set `T` of places outside `S` is the set of places
of a Taylor–Wiles datum of level `N` once every `v ∈ T` has residue ring of order `≡ 1` modulo
`p ^ N`, `ρbar` is unramified at `v`, and `ρbar` has at the Frobenius lifts above `v` a
characteristic polynomial with two distinct roots in `k`. -/
theorem exists_places_eq (T : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ v ∈ T, v ∉ S)
    (hcard : ∀ v ∈ T, Nat.card (𝓞 F ⧸ v.asIdeal) ≡ 1 [MOD p ^ N])
    (hin : ∀ v ∈ T, ∀ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal →
      Q.under (𝓞 F) = v.asIdeal → inertiaGroup F Q ≤ ρbar.ker)
    (hchar : ∀ v ∈ T, ∃ α β : k, β ≠ α ∧ ∀ σ ∈ frobeniusSet {v},
      (ρbar σ : Matrix (Fin 2) (Fin 2) k).charpoly = (X - C α) * (X - C β)) :
    ∃ D : TaylorWilesDatum ρbar S p N, D.places = T := by
  classical
  choose! α β hαβ hσ using hchar
  exact ⟨{ places := T
           eigenvalue := fun v ↦ if v ∈ T then α v else 0
           eigenvalue_of_notMem := fun hv ↦ ite_eq_right_iff.2 fun h ↦ absurd h hv
           notMem_of_mem := fun hv ↦ hS _ hv
           natCard_modEq := fun hv ↦ hcard _ hv
           inertiaGroup_le_ker := fun hv ↦ hin _ hv _
           exists_charpoly_apply_eq := fun {v σ} hv h ↦
             ⟨β v, by simpa [hv] using hαβ v hv, by simpa [hv] using hσ v hv σ h⟩ }, rfl⟩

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
theorem natCast_notMem (hN : N ≠ 0) (hv : v ∈ D.places) : (p : 𝓞 F) ∉ v.asIdeal := fun hp ↦
  v.isPrime.ne_top <|
    Ideal.eq_top_of_natCast_mem_of_natCard_modEq hp (dvd_pow_self p hN) (D.natCard_modEq hv)

/-- `p ^ N` divides `Nat.card (𝓞 F ⧸ v.asIdeal) - 1` at a Taylor–Wiles place `v` of level `N`. -/
theorem pow_dvd_natCard_sub_one (hv : v ∈ D.places) :
    p ^ N ∣ Nat.card (𝓞 F ⧸ v.asIdeal) - 1 :=
  (D.natCard_modEq hv).symm.dvd'

/-- The norm of a Taylor–Wiles place of level `N` is `≡ 1 (mod p ^ N)`. -/
theorem absNorm_modEq [NumberField F] (hv : v ∈ D.places) :
    Ideal.absNorm v.asIdeal ≡ 1 [MOD p ^ N] := by
  rw [Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
  exact D.natCard_modEq hv

/-- `p ^ N` divides `Nat.card` of the unit group `k(v)ˣ` of the residue ring at a Taylor–Wiles
place `v` of level `N`. -/
theorem pow_dvd_natCard_units (hv : v ∈ D.places) : p ^ N ∣ Nat.card (𝓞 F ⧸ v.asIdeal)ˣ :=
  have := v.isPrime
  FiniteField.dvd_natCard_units_of_natCard_modEq (A := 𝓞 F ⧸ v.asIdeal) (D.natCard_modEq hv)

/-! ### The Frobenius eigenvalues -/

section Frobenius

variable {D} {σ : Field.absoluteGaloisGroup F}

/-- At an arithmetic Frobenius `σ` at a prime above a Taylor–Wiles place `v`, the second
eigenvalue of `ρbar σ` is `tr (ρbar σ) - α_v`. -/
theorem charpoly_apply (hv : v ∈ D.places) (hσ : σ ∈ frobeniusSet {v}) :
    (ρbar σ : Matrix (Fin 2) (Fin 2) k).charpoly =
      (X - C (D.eigenvalue v)) *
        (X - C ((ρbar σ : Matrix (Fin 2) (Fin 2) k).trace - D.eigenvalue v)) := by
  obtain ⟨β, -, h⟩ := D.exists_charpoly_apply_eq hv hσ
  rw [h, trace_eq_add_of_charpoly_eq_mul h, add_sub_cancel_left]

/-- At an arithmetic Frobenius `σ` at a prime above a Taylor–Wiles place `v`, the two eigenvalues
`α_v` and `tr (ρbar σ) - α_v` of `ρbar σ` are distinct. -/
theorem trace_apply_sub_eigenvalue_ne (hv : v ∈ D.places) (hσ : σ ∈ frobeniusSet {v}) :
    (ρbar σ : Matrix (Fin 2) (Fin 2) k).trace - D.eigenvalue v ≠ D.eigenvalue v := by
  obtain ⟨β, hβ, h⟩ := D.exists_charpoly_apply_eq hv hσ
  rwa [trace_eq_add_of_charpoly_eq_mul h, add_sub_cancel_left]

/-- The selected eigenvalue at a Taylor–Wiles place `v` is a root of the characteristic polynomial
of `ρbar σ` for every arithmetic Frobenius `σ` at a prime above `v`. -/
theorem isRoot_charpoly_apply_eigenvalue (hv : v ∈ D.places) (hσ : σ ∈ frobeniusSet {v}) :
    (ρbar σ : Matrix (Fin 2) (Fin 2) k).charpoly.IsRoot (D.eigenvalue v) := by
  rw [charpoly_apply hv hσ]
  simp

/-- The characteristic polynomial of `ρbar σ` is separable for every arithmetic Frobenius `σ` at a
prime above a Taylor–Wiles place. -/
theorem separable_charpoly_apply (hv : v ∈ D.places) (hσ : σ ∈ frobeniusSet {v}) :
    (ρbar σ : Matrix (Fin 2) (Fin 2) k).charpoly.Separable :=
  let ⟨_, hβ, h⟩ := D.exists_charpoly_apply_eq hv hσ
  h ▸ separable_X_sub_C.mul separable_X_sub_C
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hβ.symm).isUnit)

/-- The image of an arithmetic Frobenius at a prime above a Taylor–Wiles place is not a scalar
matrix. -/
theorem apply_ne_scalar (hv : v ∈ D.places) (hσ : σ ∈ frobeniusSet {v}) (c : k) :
    (ρbar σ : Matrix (Fin 2) (Fin 2) k) ≠ scalar (Fin 2) c :=
  ne_scalar_of_separable_charpoly (separable_charpoly_apply hv hσ) c

/-- The selected eigenvalue at a Taylor–Wiles place `v` is nonzero, given an arithmetic Frobenius
at a prime above `v`. Such a Frobenius exists when the residue ring of `v` is finite: see
`eigenvalue_ne_zero_of_finite`. -/
theorem eigenvalue_ne_zero_of_mem_frobeniusSet (hv : v ∈ D.places) (hσ : σ ∈ frobeniusSet {v}) :
    D.eigenvalue v ≠ 0 := by
  intro h0
  have hroot := isRoot_charpoly_apply_eigenvalue hv hσ
  rw [h0] at hroot
  exact Units.zero_notMem_spectrum k (ρbar σ) (mem_spectrum_of_isRoot_charpoly hroot)

/-- The selected eigenvalue at a Taylor–Wiles place with finite residue ring is nonzero. -/
theorem eigenvalue_ne_zero_of_finite [Finite (𝓞 F ⧸ v.asIdeal)]
    (hv : v ∈ D.places) : D.eigenvalue v ≠ 0 :=
  let ⟨_, hσ⟩ := exists_mem_frobeniusSet_singleton v
  eigenvalue_ne_zero_of_mem_frobeniusSet hv hσ

/-- Over a number field, the selected eigenvalue at a Taylor–Wiles place is nonzero. -/
theorem eigenvalue_ne_zero [NumberField F] (hv : v ∈ D.places) : D.eigenvalue v ≠ 0 :=
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  eigenvalue_ne_zero_of_finite hv

/-- A place `v` with finite residue ring is a Taylor–Wiles place exactly when the selected
eigenvalue at `v` is nonzero. -/
theorem mem_places_iff_of_finite [Finite (𝓞 F ⧸ v.asIdeal)] :
    v ∈ D.places ↔ D.eigenvalue v ≠ 0 :=
  ⟨eigenvalue_ne_zero_of_finite, fun h ↦ by_contra fun hv ↦ h (D.eigenvalue_of_notMem hv)⟩

/-- Over a number field, the Taylor–Wiles places are the places at which the selected eigenvalue
is nonzero. -/
theorem mem_places_iff [NumberField F] : v ∈ D.places ↔ D.eigenvalue v ≠ 0 :=
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  mem_places_iff_of_finite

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
  exists_charpoly_apply_eq {_ σ} hv hσ := by
    obtain ⟨β, hβ, h⟩ := D.exists_charpoly_apply_eq hv hσ
    refine ⟨f β, fun e ↦ hβ (f.injective e), ?_⟩
    simp [charpoly_map, h]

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

/-! ### The group `Δ_Q` -/

/-- At a Taylor–Wiles place `v` of level `N`, for prime `p`, `p ^ N` divides the `p`-part
`ordProj[p] #k(v)ˣ` of the order of the unit group of the residue ring. -/
theorem pow_dvd_ordProj_natCard_units [hp : Fact p.Prime] (hv : v ∈ D.places) :
    p ^ N ∣ ordProj[p] (Nat.card (𝓞 F ⧸ v.asIdeal)ˣ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [pow_zero]
    exact one_dvd _
  -- At positive level the residue ring is finite, since `Nat.card ≡ 1 (mod p ^ N)` and `p ^ N > 1`.
  have hcard : Nat.card (𝓞 F ⧸ v.asIdeal) ≠ 0 := fun h0 ↦ by
    have h1 := Nat.modEq_zero_iff_dvd.1 (h0 ▸ D.natCard_modEq hv).symm
    exact (Nat.one_lt_pow hN hp.out.one_lt).ne' (Nat.dvd_one.1 h1)
  have := Nat.finite_of_card_ne_zero hcard
  exact (hp.out.pow_dvd_iff_dvd_ordProj Nat.card_pos.ne').1 (D.pow_dvd_natCard_units hv)

/-- **The group `Δ_Q` of a Taylor–Wiles datum**: the product over the places `v ∈ Q` of the maximal
`p`-quotients `Δ_v` of the residue units `k(v)ˣ`. For prime `p` and finite `k(v)`, `Δ_v` is cyclic
of order the `p`-part of `Nv - 1`, and `p ^ N` divides that order. -/
abbrev delta (D : TaylorWilesDatum ρbar S p N) : Type _ :=
  ∀ v : D.places, MaximalPQuotient (𝓞 F ⧸ v.val.asIdeal)ˣ p

/-- The group `Δ_∅` of the empty datum is trivial. -/
instance : Unique (TaylorWilesDatum.empty : TaylorWilesDatum ρbar S p N).delta :=
  have := Finset.isEmpty_coe_sort.2 (places_empty (ρbar := ρbar) (S := S) (p := p) (N := N))
  Pi.uniqueOfIsEmpty _

/-- `Δ_Q` has order `∏_{v ∈ Q} ordProj[p] #k(v)ˣ`, the product of the `p`-parts of the orders of
the residue unit groups. -/
theorem natCard_delta :
    Nat.card D.delta = ∏ v ∈ D.places, ordProj[p] (Nat.card (𝓞 F ⧸ v.asIdeal)ˣ) := by
  rw [Nat.card_pi, ← D.places.prod_coe_sort]
  exact Finset.prod_congr rfl fun v _ ↦ MaximalPQuotient.natCard_eq _ p

/-- `Δ_Q` is a `p`-group. -/
theorem isPGroup_delta : IsPGroup p D.delta :=
  .of_card <| D.natCard_delta.trans (Finset.prod_pow_eq_pow_sum _ _ _)

/-- **`Δ_Q` modulo `p ^ N`.** For prime `p`, the quotient of `Δ_Q` by its `p ^ N`-th powers is
isomorphic to `(ZMod (p ^ N))^Q`. Each `Δ_v` is cyclic of order divisible by `p ^ N`
(`pow_dvd_ordProj_natCard_units`), so `Δ_v ⧸ Δ_v^(p^N) ≃* ZMod (p ^ N)`. The isomorphism depends on
a choice of generator of each `Δ_v`. -/
noncomputable def deltaModPowMulEquiv [Fact p.Prime] :
    D.delta ⧸ (powMonoidHom (α := D.delta) (p ^ N)).range ≃*
      (D.places → Multiplicative (ZMod (p ^ N))) :=
  (QuotientGroup.mulEquivPiModRangePowMonoidHom _ (p ^ N)).trans <|
    MulEquiv.piCongrRight fun v ↦
      have := v.val.isPrime
      IsCyclic.modRangePowMonoidHomMulEquiv <| Nat.gcd_eq_left <| by
        rw [MaximalPQuotient.natCard_eq]
        exact D.pow_dvd_ordProj_natCard_units v.property

/-- For prime `p`, the quotient of `Δ_Q` by its `p ^ N`-th powers has order `p ^ (N * #Q)`. -/
theorem natCard_delta_modPow [Fact p.Prime] :
    Nat.card (D.delta ⧸ (powMonoidHom (α := D.delta) (p ^ N)).range) =
      p ^ (N * D.places.card) := by
  rw [Nat.card_congr D.deltaModPowMulEquiv.toEquiv, Nat.card_pi]
  simp [pow_mul]

end TaylorWilesDatum

end TauCeti.GaloisRep
