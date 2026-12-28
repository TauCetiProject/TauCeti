/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Base
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.RootOfUnity
public import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl.Basic
public import TauCeti.QuantumGroups.RootOfUnity.QuantumDimension
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
import TauCeti.LinearAlgebra.RootSystem.Positive.Reduction
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.BaseChange

/-!
# The quantum Weyl product at a root of unity

Let `P` be a finite reduced crystallographic root pairing with a base `b`, weights `M` and a
symmetrizer `d`, such as the half square lengths `d_β = (β, β)/2`, and let `q` be a unit of a
commutative ring. For a weight `x` that is integral on every coroot, the **quantum Weyl product** is

`N_q(x) = ∏_{β > 0} [d_β ⟨x, β^∨⟩]_q`

(`RootPairing.quantumWeylProduct`), where `[n]_q` is the value at `q` of the Laurent polynomial
`[n]_v`.
Here `d_β ⟨x, β^∨⟩ = (x, β)`, and `N_v(λ + ρ)` is the numerator of the quantum Weyl dimension
`N_v(λ + ρ) / N_v(ρ)`. For a root datum over `ℤ` that numerator is the Laurent polynomial
`RootPairing.qWeylNumerator`, and its value at `q` is `N_q(λ + ρ)`. When `ρ` is not a weight, the
product is taken after extending scalars to a ring in which `2` is invertible
(`RootPairing.Base.laurentEval_qWeylNumerator_baseChange`).

The product is alternating under the Weyl group for every `q`. Let now `q` lie in a domain, and let
`ℓ ≥ 1` be an integer with `(q²)^ℓ = 1` and `q² ≠ 1`. Then the product is alternating under the
level-`ℓ` affine Weyl group `W_ℓ`. If moreover `q²` is a primitive `ℓ`-th root of unity, so that
`ℓ ≥ 2`, then the product vanishes exactly on the walls `⟨x, β^∨⟩ ∈ ℓ_β ℤ` of `W_ℓ`, where
`ℓ_β = ℓ / gcd(ℓ, d_β)`. The description of the zeros also holds when `q²` is not a root of unity,
with `ℓ = 0`: then every `ℓ_β` is `0`, and the walls are `⟨x, β^∨⟩ = 0`.

With `q_β = q ^ d_β`, the product is `∏_{β > 0} [d_β]_q` times `∏_{β > 0} [⟨x, β^∨⟩]_{q_β}`
(`RootPairing.Base.quantumWeylProduct_eq_mul_prod`). The second product has the same zeros when
every `ℓ_β` is at least `2`, but not in general. For the root system `B₂` at `ℓ = 2` the
long roots have `d_β = 2` and `ℓ_β = 1`, so every integral weight lies on a wall, while `q_β = -1`
and `[n]_{q_β} = ±n`, which is nonzero whenever the image of `n` in the domain is nonzero.

These statements are about the product `N_q` only, and need no lower bound on `ℓ` beyond `ℓ ≥ 2`.
The corresponding statements for the value at `q` of the quantum Weyl dimension, which is a
quotient, can fail when `N_q(ρ) = 0`. When `N_q(ρ) ≠ 0` they are proved in
`TauCeti/QuantumGroups/RootOfUnity/QuantumDimension/AffineWeyl.lean`.

## Main definitions

* `RootPairing.quantumWeylProduct`: the product `N_q(x)`.

## Main results

* `RootPairing.Base.quantumWeylProduct_eq_mul_prod`: the factor `∏_{β > 0} [d_β]_q`.
* `RootPairing.Base.laurentEval_qWeylNumerator` and
  `RootPairing.Base.laurentEval_qWeylNumerator_baseChange`: the value at `q` of the numerator of the
  quantum Weyl dimension formula is `N_q(λ + ρ)`.
* `RootPairing.Base.quantumWeylProduct_smul`: `N_q(w x) = ε(w) N_q(x)` for `w` in the Weyl group.
* `RootPairing.Base.quantumWeylProduct_add_of_mem_span`: `N_q(x + t) = N_q(x)` for `t` in the
  lattice spanned by the `ℓ_β β`.
* `RootPairing.Base.quantumWeylProduct_apply_of_mem_affineWeylGroup_levelPairing`:
  `N_q(f x) = ε(w) N_q(x)` for `f ∈ W_ℓ` with linear part `w`.
* `RootPairing.Base.quantumWeylProduct_eq_zero_iff`: `N_q(x) = 0` if and only if `x` lies on a wall
  of `W_ℓ`.
* `RootPairing.Base.laurentEval_qWeylNumerator_eq_zero_iff`: the same for the numerator of the
  quantum Weyl dimension formula, where `x = λ + ρ` need not be a weight. Both follow from
  `RootPairing.Base.prod_laurentEval_laurentQuantumInteger_eq_zero_iff`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), Lemma 9.
* `RootPairing.qWeylNumerator`, in `TauCeti/QuantumGroups/RootOfUnity/QuantumDimension.lean`, for
  the normalization of the numerator.
-/

public section

open Set LaurentPolynomial TauCeti

namespace RootPairing

/-! ### The product and the Weyl group -/

section Product

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (b : P.Base) (d : ι → ℕ)
  {A : Type*} [CommRing A]

/-- The **quantum Weyl product** `N_u(x) = ∏_{β > 0} [d_β ⟨x, β^∨⟩]_u` of a weight `x` that is
integral on every coroot. The integer `⟨x, β^∨⟩` is chosen among the preimages
of `P.coroot' β x`; use `RootPairing.Base.quantumWeylProduct_eq` for its value. -/
noncomputable def quantumWeylProduct (u : Aˣ) (x : M) : A :=
  ∏ i ∈ posRootsFinset P b, laurentEval (R := ℤ) u
    (laurentQuantumInteger (d i * Function.invFun (Int.cast : ℤ → R) (P.coroot' i x)))

/-- The definition of the quantum Weyl product, for a weight `x` that need not be integral. For an
integral weight use `RootPairing.Base.quantumWeylProduct_eq`. -/
theorem quantumWeylProduct_def (u : Aˣ) (x : M) :
    quantumWeylProduct P b d u x = ∏ i ∈ posRootsFinset P b, laurentEval (R := ℤ) u
      (laurentQuantumInteger (d i * Function.invFun (Int.cast : ℤ → R) (P.coroot' i x))) :=
  (rfl)

/-- Ring homomorphisms commute with the quantum Weyl product. -/
@[simp]
theorem map_quantumWeylProduct {B : Type*} [CommRing B] (f : A →+* B) (u : Aˣ) (x : M) :
    f (quantumWeylProduct P b d u x) = quantumWeylProduct P b d (Units.map (f : A →* B) u) x := by
  rw [quantumWeylProduct_def, quantumWeylProduct_def, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ f.map_laurentEval u _

variable {P}

namespace Base

/-- The quantum Weyl product of a weight `x`, given integers `n β` with `⟨x, β^∨⟩ = n β` for every
root `β`. -/
theorem quantumWeylProduct_eq (u : Aˣ) {x : M} {n : ι → ℤ} (hn : ∀ i, P.coroot' i x = n i) :
    quantumWeylProduct P b d u x = ∏ i ∈ posRootsFinset P b,
      laurentEval (R := ℤ) u (laurentQuantumInteger (d i * n i)) := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hn i, Function.leftInverse_invFun Int.cast_injective]

/-- The factor `∏_{β > 0} [d_β]_u` of the quantum Weyl product: the remaining factor is
`∏_{β > 0} [⟨x, β^∨⟩]_{u_β}` with `u_β = u ^ d_β`. -/
theorem quantumWeylProduct_eq_mul_prod (u : Aˣ) {x : M} {n : ι → ℤ}
    (hn : ∀ i, P.coroot' i x = n i) :
    quantumWeylProduct P b d u x =
      (∏ i ∈ posRootsFinset P b, laurentEval (R := ℤ) u (laurentQuantumInteger (d i))) *
        ∏ i ∈ posRootsFinset P b, laurentEval (R := ℤ) (u ^ d i) (laurentQuantumInteger (n i)) := by
  rw [quantumWeylProduct_eq b d u hn, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [u.laurentEval_laurentQuantumInteger_mul, zpow_natCast]

variable {d} [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- **The quantum Weyl product is alternating**: `N_u(w x) = ε(w) N_u(x)` for `w` in the Weyl
group and a weight `x` that is integral on every coroot. The integers `d_β` need only be invariant
under the Weyl group, as those of a symmetrizer are
(`RootPairing.IsSymmetrizer.apply_reflectionPerm`). -/
theorem quantumWeylProduct_smul (hd : ∀ i j, d (P.reflectionPerm i j) = d j) (u : Aˣ)
    (w : P.weylGroup) {x : M} (hx : ∀ i, ∃ n : ℤ, P.coroot' i x = n) :
    quantumWeylProduct P b d u (w • x) =
      ((weylSign P b w : ℤ) : A) * quantumWeylProduct P b d u x := by
  classical
  choose n hn using hx
  -- `F i` is the factor of `x` at the root `i`; it is odd in the root.
  set F : ι → A := fun i ↦ laurentEval (R := ℤ) u (laurentQuantumInteger (d i * n i)) with hF
  have hperm {g : Equiv.Perm ι} (hg : g ∈ P.weylGroupToPerm.range) : ∀ i, d (g i) = d i := by
    induction hg using range_weylGroupToPerm_induction with
    | one => simp
    | mul_left j g _ ih => intro i; rw [Equiv.Perm.mul_apply, hd, ih]
  have hd' (v : P.weylGroup) (i : ι) : d (P.weylGroupToPerm v i) = d i :=
    hperm (MonoidHom.mem_range.mpr ⟨v, rfl⟩) i
  let := P.indexNeg
  have hneg (i : ι) : F (-i) = -F i := by
    have h1 : n (-i) = -n i := Int.cast_injective (α := R) (by
      rw [← hn, Int.cast_neg, ← hn, indexNeg_neg, coroot'_reflectionPerm_self,
        LinearMap.neg_apply])
    have h2 : d (-i) = d i := by rw [indexNeg_neg, hd]
    simp only [hF, h1, h2, mul_neg, laurentQuantumInteger_neg, map_neg]
  have hwx (i : ι) : P.coroot' i (w • x) = n (P.weylGroupToPerm w⁻¹ i) := by
    simpa [hn] using coroot'_weylGroupToPerm_smul P w (P.weylGroupToPerm w⁻¹ i) x
  rw [quantumWeylProduct_eq b d u hwx, quantumWeylProduct_eq b d u hn,
    ← Finset.prod_sdiff (inversionsFinset_subset_posRootsFinset P b w⁻¹),
    ← Finset.prod_sdiff (inversionsFinset_subset_posRootsFinset P b w)]
  have h1 := prod_posRootsFinset_sdiff_inversionsFinset_comp_weylGroupToPerm P b w⁻¹ F
  have h2 := prod_inversionsFinset_comp_neg_weylGroupToPerm P b w⁻¹ F
  rw [inv_inv] at h1 h2
  simp only [hneg, Finset.prod_neg, card_inversionsFinset] at h2
  simp only [hF, hd'] at h1 h2
  have hs : ((weylSign P b w : ℤ) : A) = (-1) ^ (inversions P b w⁻¹).ncard := by
    rw [← Int.units_inv_eq_self (weylSign P b w), ← map_inv, weylSign_apply]
    simp
  rw [h1, ← h2, hs]
  -- The two signs `(-1) ^ m` cancel.
  have hsign (m : ℕ) (a c : A) : a * c = (-1) ^ m * (a * ((-1) ^ m * c)) := by
    rw [mul_left_comm a, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact hsign _ _ _

end Base

end Product

/-! ### The numerator of the quantum Weyl dimension formula -/

section Numerator

open TensorProduct

namespace Base

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  (b : P.Base) (d : ι → ℕ) {A : Type*} [CommRing A]

/-- **The value at `u` of the numerator of the quantum Weyl dimension formula** is the quantum Weyl
product `N_u(x)` of any weight `x` with the pairings `⟨x, β^∨⟩ = ⟨λ, β^∨⟩ + ht β^∨` of `λ + ρ`. If
there is no such weight, because `ρ` is not one, use
`RootPairing.Base.laurentEval_qWeylNumerator_baseChange`. -/
theorem laurentEval_qWeylNumerator (u : Aˣ) {lam x : M}
    (hx : ∀ i, P.coroot' i x = P.coroot' i lam + b.flip.height i) :
    laurentEval (R := ℤ) u (P.qWeylNumerator b d lam) = quantumWeylProduct P b d u x := by
  rw [quantumWeylProduct_eq b d u (n := fun i ↦ P.coroot' i lam + b.flip.height i)
    fun i ↦ (hx i).trans Int.cast_id.symm, qWeylNumerator_def, map_prod]
  simp only [shiftedPairing_def]

variable (S : Type*) [CommRing S] [CharZero S] [Module.Flat ℤ S] [Invertible (2 : S)]
  [Module.Free ℤ N] [Module.Finite ℤ N] [P.IsReduced]

/-- **The value at `u` of the numerator of the quantum Weyl dimension formula** is the quantum Weyl
product `N_u(λ + ρ)`, for the extension of scalars of the root datum to a flat ring `S` of
characteristic zero in which `2` is invertible, such as a field. The weight `λ + ρ` always exists
there, also when `ρ` is not a weight of the root datum. -/
theorem laurentEval_qWeylNumerator_baseChange (u : Aˣ) (lam : M) :
    laurentEval (R := ℤ) u (P.qWeylNumerator b d lam) =
      quantumWeylProduct (P.baseChange S) (b.baseChange S) d u
        ((1 : S) ⊗ₜ[ℤ] lam + weylVector (P.baseChange S) (b.baseChange S)) := by
  have hn (i : ι) : (P.baseChange S).coroot' i
      ((1 : S) ⊗ₜ[ℤ] lam + weylVector (P.baseChange S) (b.baseChange S)) =
        ((P.coroot' i lam + b.flip.height i : ℤ) : S) := by
    rw [P.coroot'_baseChange_one_tmul_add_weylVector S b i lam, eq_intCast, Int.cast_id]
  rw [quantumWeylProduct_eq _ d u hn, posRootsFinset_baseChange, qWeylNumerator_def, map_prod]
  simp only [shiftedPairing_def]

end Base

end Numerator

/-! ### Vanishing at a root of unity -/

section Walls

namespace Base

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base) {d : ι → ℕ} {ℓ : ℕ}
  {A : Type*} [CommRing A] [IsDomain A] {u : Aˣ}

/-- **The zeros of a product of quantum integers over the positive roots**: let `u²` be a primitive
`ℓ`-th root of unity with `ℓ ≠ 1`, let `d_β ≠ 0` and `d_(-β) = d_β`, and let `n` be a family of
integers with `n_(-β) = -n_β`. Then `∏_{β > 0} [d_β n_β]_u = 0` if and only if `ℓ_β ∣ n_β` for some
root `β`. For `ℓ = 0`, that is when `u²` is not a root of unity, the condition is `n_β = 0`. -/
theorem prod_laurentEval_laurentQuantumInteger_eq_zero_iff (hd0 : ∀ i, d i ≠ 0)
    (hd : ∀ i, d (P.reflectionPerm i i) = d i) (hu : IsPrimitiveRoot (u ^ 2) ℓ) (hl : ℓ ≠ 1)
    {n : ι → ℤ} (hn : ∀ i, n (P.reflectionPerm i i) = -n i) :
    ∏ i ∈ posRootsFinset P b, laurentEval (R := ℤ) u (laurentQuantumInteger (d i * n i)) = 0 ↔
      ∃ i, (rootLevel d ℓ i : ℤ) ∣ n i := by
  have hu1 : u ^ 2 ≠ 1 := fun h ↦ hl (hu.eq_orderOf.trans (by rw [h, orderOf_one]))
  rw [Finset.prod_eq_zero_iff, ← exists_mem_posRootsFinset_iff P b
      (p := fun i ↦ (rootLevel d ℓ i : ℤ) ∣ n i) fun i h ↦ by
    rw [hn, rootLevel_def, hd, ← rootLevel_def]
    exact h.neg_right]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  rw [laurentEval_laurentQuantumInteger_eq_zero_iff hu1, hu.zpow_eq_one_iff_dvd,
    natCast_rootLevel_dvd_iff_of_ne_zero (hd0 i)]

/-- **The quantum Weyl product vanishes exactly on the walls of the level-`ℓ` affine Weyl group**:
if `u²` is a primitive `ℓ`-th root of unity with `ℓ ≠ 1`, then `N_u(x) = 0` if and only if
`⟨x, β^∨⟩ ∈ ℓ_β ℤ` for some root `β`. The integers `d_β` need only satisfy `d_β ≠ 0` and
`d_(-β) = d_β`. For `ℓ = 0`, that is when `u²` is not a root of unity, the condition is
`⟨x, β^∨⟩ = 0`. -/
theorem quantumWeylProduct_eq_zero_iff (hd0 : ∀ i, d i ≠ 0)
    (hd : ∀ i, d (P.reflectionPerm i i) = d i) (hu : IsPrimitiveRoot (u ^ 2) ℓ) (hl : ℓ ≠ 1)
    {x : M} (hx : ∀ i, ∃ n : ℤ, P.coroot' i x = n) :
    quantumWeylProduct P b d u x = 0 ↔ ∃ (i : ι) (n : ℤ), P.coroot' i x = n * rootLevel d ℓ i := by
  choose n hn using hx
  rw [quantumWeylProduct_eq b d u hn,
    b.prod_laurentEval_laurentQuantumInteger_eq_zero_iff hd0 hd hu hl fun i ↦
      Int.cast_injective (α := R) (by
        rw [← hn, Int.cast_neg, ← hn, coroot'_reflectionPerm_self, LinearMap.neg_apply])]
  refine exists_congr fun i ↦ (dvd_iff_exists_eq_mul_left).trans (exists_congr fun m ↦ ?_)
  rw [hn]
  exact_mod_cast Iff.rfl

/-- **The numerator of the quantum Weyl dimension formula vanishes exactly on the walls**: for a
root datum over `ℤ`, if `u²` is a primitive `ℓ`-th root of unity with `ℓ ≠ 1`, then
`∏_{β > 0} [(λ + ρ, β)]_u = 0` if and only if `⟨λ + ρ, β^∨⟩ ∈ ℓ_β ℤ` for some root `β`, where
`⟨λ + ρ, β^∨⟩ = ⟨λ, β^∨⟩ + ht β^∨`. The integers `d_β` need only satisfy `d_β ≠ 0` and
`d_(-β) = d_β`. For `ℓ = 0`, that is when `u²` is not a root of unity, the condition is
`⟨λ + ρ, β^∨⟩ = 0`. -/
theorem laurentEval_qWeylNumerator_eq_zero_iff {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (hd0 : ∀ i, d i ≠ 0)
    (hd : ∀ i, d (P.reflectionPerm i i) = d i) (hu : IsPrimitiveRoot (u ^ 2) ℓ) (hl : ℓ ≠ 1)
    (lam : M) :
    laurentEval (R := ℤ) u (P.qWeylNumerator b d lam) = 0 ↔
      ∃ i, (rootLevel d ℓ i : ℤ) ∣ P.coroot' i lam + b.flip.height i := by
  simp only [qWeylNumerator_def, map_prod, shiftedPairing_def]
  exact b.prod_laurentEval_laurentQuantumInteger_eq_zero_iff hd0 hd hu hl
    fun i ↦ by simpa only [Int.cast_id] using b.coroot'_add_height_flip_reflectionPerm_self lam i

end Base

end Walls

/-! ### The level-`ℓ` affine Weyl group -/

section Level

namespace Base

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Finite ι] {P : RootPairing ι R M N} [P.IsCrystallographic]
  [P.IsReduced] (b : P.Base) {d : ι → ℕ} {ℓ : ℕ} [NeZero ℓ]
  {A : Type*} [CommRing A] [IsDomain A] {u : Aˣ}

omit [Finite ι] [IsDomain A] in
private theorem sq_zpow_mul_eq_one (hu : (u ^ 2) ^ ℓ = 1) (i : ι) {n : ℤ}
    (hn : (rootLevel d ℓ i : ℤ) ∣ n) : (u ^ 2) ^ (d i * n) = 1 := by
  obtain ⟨m, hm⟩ := (natCast_rootLevel_dvd_iff i n).mp hn
  rw [hm, zpow_mul, zpow_natCast, hu, one_zpow]

/-- The quantum Weyl product is invariant under the translation by `ℓ_β β`. -/
private theorem quantumWeylProduct_add_rootLevel_smul_root (hd : P.IsSymmetrizer d)
    (hu : (u ^ 2) ^ ℓ = 1) (hu1 : u ^ 2 ≠ 1) {x : M}
    (hx : ∀ i, ∃ n : ℤ, P.coroot' i x = n) (j : ι) :
    quantumWeylProduct P b d u (x + (rootLevel d ℓ j : R) • P.root j) =
      quantumWeylProduct P b d u x := by
  choose n hn using hx
  have hn' (i : ι) : P.coroot' i (x + (rootLevel d ℓ j : R) • P.root j) =
      ((n i + rootLevel d ℓ j * P.pairingIn ℤ j i : ℤ) : R) := by
    rw [map_add, map_smul, hn, root_coroot'_eq_pairing, smul_eq_mul, ← P.algebraMap_pairingIn ℤ,
      algebraMap_int_eq, eq_intCast]
    push_cast
    ring
  -- The factor at `β'` is multiplied by `e ^ ⟨β', β^∨⟩` for the sign `e = u ^ (ℓ_β d_β)`.
  set e : Aˣ := u ^ ((d j : ℤ) * rootLevel d ℓ j) with he
  have he2 : e ^ 2 = 1 := by
    rw [he, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    exact sq_zpow_mul_eq_one hu j dvd_rfl
  have hexp (i : ι) : u ^ ((d i : ℤ) * (rootLevel d ℓ j * P.pairingIn ℤ j i)) =
      e ^ P.pairingIn ℤ i j := by
    rw [he, ← zpow_mul]
    congr 1
    linear_combination (rootLevel d ℓ j : ℤ) * hd.mul_pairingIn i j
  have hfac (i : ι) : laurentEval (R := ℤ) u
      (laurentQuantumInteger (d i * (n i + rootLevel d ℓ j * P.pairingIn ℤ j i))) =
        ((e ^ P.pairingIn ℤ i j : Aˣ) : A) *
          laurentEval (R := ℤ) u (laurentQuantumInteger (d i * n i)) := by
    -- `(u²) ^ (d_β' ℓ_β ⟨β, β'^∨⟩) = (e²) ^ ⟨β', β^∨⟩ = 1`, so the shift is by a period.
    have hper : (u ^ 2) ^ ((d i : ℤ) * (rootLevel d ℓ j * P.pairingIn ℤ j i)) = 1 := by
      rw [← zpow_natCast u 2, zpow_comm u, hexp, zpow_comm e, zpow_natCast, he2, one_zpow]
    rw [mul_add, laurentEval_laurentQuantumInteger_add_of_sq_zpow_eq_one hu1 _ hper, hexp]
  -- The signs multiply to `e ^ ⟨2ρ, β^∨⟩`, and `⟨2ρ, β^∨⟩` is even.
  have hsum : ∑ i ∈ posRootsFinset P b, P.pairingIn ℤ i j = 2 * b.flip.height j := by
    have h := coroot'_twoWeylVector_eq_two_mul_height_flip P b j
    simp only [twoWeylVector_def, map_sum, root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ,
      algebraMap_int_eq, eq_intCast] at h
    exact_mod_cast h
  have hone : ∏ i ∈ posRootsFinset P b, ((e ^ P.pairingIn ℤ i j : Aˣ) : A) = 1 := by
    rw [← Units.coe_prod, Finset.prod_zpow_eq_zpow_sum, hsum, zpow_mul, zpow_ofNat, he2,
      one_zpow, Units.val_one]
  rw [quantumWeylProduct_eq b d u hn', quantumWeylProduct_eq b d u hn]
  simp only [hfac, Finset.prod_mul_distrib, hone, one_mul]

/-- **The quantum Weyl product is invariant under the translations of `W_ℓ`**, the lattice spanned
by the `ℓ_β β`: if `(u²)^ℓ = 1` with `ℓ ≥ 1`, and `u² ≠ 1`, then `N_u(x + t) = N_u(x)`. -/
theorem quantumWeylProduct_add_of_mem_span (hd : P.IsSymmetrizer d) (hu : (u ^ 2) ^ ℓ = 1)
    (hu1 : u ^ 2 ≠ 1) {x t : M} (hx : ∀ i, ∃ n : ℤ, P.coroot' i x = n)
    (ht : t ∈ Submodule.span ℤ (range fun i ↦ (rootLevel d ℓ i : R) • P.root i)) :
    quantumWeylProduct P b d u (x + t) = quantumWeylProduct P b d u x := by
  have hle : Submodule.span ℤ (range fun i ↦ (rootLevel d ℓ i : R) • P.root i) ≤
      P.flip.coweightLattice :=
    (Submodule.span_le.mpr <| range_subset_iff.mpr fun i ↦ by
      rw [SetLike.mem_coe, Nat.cast_smul_eq_nsmul]
      exact nsmul_mem (Submodule.subset_span (mem_range_self i)) _).trans
        P.flip.corootSpan_le_coweightLattice
  replace hx := P.flip.mem_coweightLattice.mpr hx
  induction ht using Submodule.span_induction generalizing x with
  | mem t ht =>
    obtain ⟨i, rfl⟩ := ht
    exact quantumWeylProduct_add_rootLevel_smul_root b hd hu hu1
      (P.flip.mem_coweightLattice.mp hx) i
  | zero => rw [add_zero]
  | add t t' ht _ h h' => rw [← add_assoc, h' (add_mem hx (hle ht)), h hx]
  | smul n t ht h =>
    have hper : Function.Periodic (fun k : ℤ ↦ quantumWeylProduct P b d u (x + k • t)) 1 :=
      fun k ↦ by
        have hk := h (add_mem hx (zsmul_mem (hle ht) k))
        simpa only [add_smul, one_smul, add_assoc] using hk
    simpa using hper.int_mul_eq n

end Base

end Level

section AffineWeylGroup

namespace Base

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] {P : RootPairing ι K M N} [P.IsCrystallographic]
  [P.IsReduced] (b : P.Base) {d : ι → ℕ} (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ]
  {A : Type*} [CommRing A] [IsDomain A] {u : Aˣ}

/-- **The quantum Weyl product is alternating under the level-`ℓ` affine Weyl group**: if
`(u²)^ℓ = 1` with `ℓ ≥ 1`, and `u² ≠ 1`, then `N_u(f x) = ε(w) N_u(x)` for `f ∈ W_ℓ` with linear
part `w ∈ W`. -/
theorem quantumWeylProduct_apply_of_mem_affineWeylGroup_levelPairing
    (hu : (u ^ 2) ^ ℓ = 1) (hu1 : u ^ 2 ≠ 1) {f : M ≃ᵃ[K] M}
    (hf : f ∈ (P.levelPairing hd ℓ).affineWeylGroup) {w : P.weylGroup}
    (hw : f.linear = Equiv.weightHom P w) {x : M} (hx : ∀ i, ∃ n : ℤ, P.coroot' i x = n) :
    quantumWeylProduct P b d u (f x) =
      ((weylSign P b w : ℤ) : A) * quantumWeylProduct P b d u x := by
  have hlin : f.linear x = w • x := by
    rw [hw, Equiv.weightHom_apply_eq_smul, Subgroup.smul_def]
  have hwx (i : ι) : ∃ n : ℤ, P.coroot' i (w • x) = n := by
    rw [Subgroup.smul_def, coroot'_smul]
    exact hx _
  rw [AffineEquiv.apply_eq_linear_add f x, hlin, quantumWeylProduct_add_of_mem_span b hd hu hu1 hwx
    ((P.mem_affineWeylGroup_levelPairing_iff hd ℓ).mp hf).2, quantumWeylProduct_smul b
      hd.apply_reflectionPerm u w hx]

end Base

end AffineWeylGroup

end RootPairing
