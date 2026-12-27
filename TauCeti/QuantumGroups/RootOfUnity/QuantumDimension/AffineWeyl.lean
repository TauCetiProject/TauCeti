/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.QuantumGroups.RootOfUnity.WeylProduct
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Symmetrizer
import TauCeti.LinearAlgebra.RootSystem.Positive.Reduction
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.BaseChange

/-!
# The quantum Weyl dimension at a root of unity and at `±1`

Let `P` be a reduced root datum of finite type with weight lattice `M`, a base `b` and a symmetrizer
`d`, let `d_λ(v) ∈ ℤ[v, v⁻¹]` be the quantum Weyl dimension of a weight `λ`
(`RootPairing.qWeylDimension`), dominant or not, and let `u` be a unit of a domain. This file proves
that the value `d_λ(u)` is alternating for the dot action of an affine Weyl group, and that it
vanishes exactly when `λ + ρ` lies on a wall of that group, when `ρ` lies on no wall. The Weyl
vector `ρ` need not be a weight, so `⟨λ + ρ, β^∨⟩` is written `⟨λ, β^∨⟩ + ht β^∨`.

* **`u²` a primitive `ℓ`-th root of unity.** If there is a root, the assumption on `ρ` below
  excludes `ℓ = 1`. The value `ℓ = 0` is allowed and means that `u²` is not a root of unity. The
  walls are `⟨λ + ρ, β^∨⟩ ∈ ℓ_β ℤ` with `ℓ_β = ℓ / gcd(ℓ, d_β)` (`TauCeti.rootLevel`), and the group
  is the level-`ℓ` affine Weyl group `W_ℓ = W ⋉ M_ℓ`, with `M_ℓ` spanned by the `ℓ_β β`.
* **`u² = 1`.** Let `p` be the characteristic of the domain, zero or a prime. The walls are
  `⟨λ + ρ, β^∨⟩ ∈ p ℤ`, and the group is `W ⋉ p ℤΦ`. If `p` is a prime that divides no `d_β`, this
  is `W_ℓ` for `ℓ = p`.

The assumption that `ρ` lies on no wall is `ℓ_β ∤ ht β^∨`, respectively `p ∤ ht β^∨`, for every
positive root `β`. It holds under Sawin's bound `ht β^∨ < ℓ_β` for every positive root `β`, that is
when the level-`ℓ` alcove contains `0` (`RootPairing.Base.zero_mem_rootLevelAlcove_iff`), and for a
prime `p` when `ht β^∨ < p` for every positive root `β`, that is when `p` is at least the Coxeter
number of every simple factor (`RootPairing.Base.IsPos.not_dvd_height_flip_of_lt`). It cannot be
dropped: `d_0(u) = 1` always, also when `ρ` lies on a wall. For `SL₃` at `ℓ = 2` the values at `0`
and at its translate `(4, -2)` differ as well; see
`TauCeti/Examples/QuantumGroups/QuantumWeylDimension.lean`.

Sawin's Lemma 9(a) states the sign rule and the criterion for the zeros at a root of unity, for
dominant weights. It uses the group `W†` of `W` and the translations by `(l/2) β^∨`, with `l` the
order of `u`, which contains `W_ℓ`: the sign rule holds for `W†`, and `d_λ(u) = 0` if and only if
`λ` has a nontrivial stabilizer in `W†`. Its proof divides by the values `[(ρ, β)]_u`, so the
assumption on `ρ` is needed there too, although the lemma does not state it. Here the assumption is
explicit, the weights need not be dominant, and the zeros are described by the walls of `W_ℓ`; the
larger group `W†` is not treated.

The finite Weyl group needs no assumption: `d_{w ⬝ λ}(v) = ε(w) d_λ(v)` in `ℤ[v, v⁻¹]`
(`RootPairing.qWeylDimension_latticeDotAction`, in
`TauCeti/QuantumGroups/RootOfUnity/QuantumDimension.lean`). The rest follows from the quantum Weyl
dimension formula
`d_λ(v) ∏_{β > 0} [(ρ, β)]_v = ∏_{β > 0} [(λ + ρ, β)]_v`. In the first case its value at `u` is
used, with the properties of `RootPairing.quantumWeylProduct`. For `u² = 1` the factors `[d_β]_v`,
whose values at `u` may vanish, are cancelled first.

## Main results

* `RootPairing.laurentEval_one_qWeylDimension`: `d_λ(1)` is the sum of the coefficients of the Weyl
  character of `λ`.
* `RootPairing.IsSymmetrizer.laurentEval_qWeylDimension_mul_prod`: the quantum Weyl dimension
  formula at a unit of a commutative ring, with the factors `[d_β]` cancelled.
* `RootPairing.IsSymmetrizer.laurentEval_qWeylDimension_of_mem_affineWeylGroup_levelPairing`:
  `d_{f ⬝ λ}(u) = ε(w) d_λ(u)` for `ℓ ≠ 0` and `f ∈ W_ℓ` with linear part `w`, and
  `RootPairing.IsSymmetrizer.laurentEval_qWeylDimension_latticeDotAction_add` is the same statement
  on `M`, for `w ⬝ λ + t` with `w ∈ W` and `t ∈ M_ℓ`. It allows `ℓ = 0`, where `M_ℓ = 0`.
* `RootPairing.IsSymmetrizer.laurentEval_qWeylDimension_eq_zero_iff`: `d_λ(u) = 0` if and only if
  `λ + ρ` lies on a wall of `W_ℓ`.
* `RootPairing.IsSymmetrizer.laurentEval_qWeylDimension_mul_prod_of_sq_eq_one`,
  `RootPairing.laurentEval_one_qWeylDimension_mul_prod` and
  `RootPairing.IsSymmetrizer.laurentEval_neg_one_qWeylDimension`: Weyl's dimension formula for
  `d_λ(1)`, and `d_λ(-1) = (-1) ^ (2ρ, λ) d_λ(1)`.
* `RootPairing.IsSymmetrizer.laurentEval_qWeylDimension_eq_zero_iff_of_sq_eq_one` and
  `RootPairing.IsSymmetrizer.laurentEval_qWeylDimension_latticeDotAction_add_of_sq_eq_one`: the
  walls and the translations for `u² = 1`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), Lemma 9 (numbered as in arXiv:math/0308281v2).
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §24.3, for
  Weyl's dimension formula.
-/

public section

open Set LaurentPolynomial TauCeti TensorProduct

namespace RootPairing

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [P.IsReduced] (b : P.Base) {d : ι → ℕ}

/-! ### The value at `1` and the dimension formula at a unit -/

/-- The value at `v = 1` of the quantum Weyl dimension of `λ` is the sum of the coefficients of the
Weyl character `χ(λ)`, so it is the dimension of every module with character `χ(λ)`. -/
theorem laurentEval_one_qWeylDimension {A : Type*} [Ring A] (lam : M) :
    laurentEval (R := ℤ) (1 : Aˣ) (P.qWeylDimension b d lam) =
      ((weylCharacter P b lam).coeff.sum fun _ c ↦ c : ℤ) := by
  have h : (1 : Aˣ) = Units.map (Int.castRingHom A : ℤ →* A) 1 := (map_one _).symm
  rw [h, ← RingHom.map_laurentEval, laurentEval_one_eq_sum, qWeylDimension_def,
    AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.sum_mapDomain_index (fun _ ↦ rfl) fun _ _ _ ↦ rfl, eq_intCast]

namespace IsSymmetrizer

variable [Module.Free ℤ N] [Module.Finite ℤ N] (hd : P.IsSymmetrizer d)
include hd

/-- **The quantum Weyl dimension formula at `u`, with the factors `[d_β]` cancelled**:
`d_λ(u) ∏_{β > 0} [⟨ρ, β^∨⟩]_{u_β} = ∏_{β > 0} [⟨λ + ρ, β^∨⟩]_{u_β}` with `u_β = u ^ d_β`, for every
unit `u` of a commutative ring. The factors are cancelled in `ℤ[v, v⁻¹]`, so the values `[d_β]_u`
may vanish. -/
theorem laurentEval_qWeylDimension_mul_prod {A : Type*} [CommRing A] (u : Aˣ) (lam : M) :
    laurentEval (R := ℤ) u (P.qWeylDimension b d lam) * ∏ i ∈ posRootsFinset P b,
        laurentEval (R := ℤ) (u ^ d i) (laurentQuantumInteger (b.flip.height i)) =
      ∏ i ∈ posRootsFinset P b, laurentEval (R := ℤ) (u ^ d i)
        (laurentQuantumInteger (P.coroot' i lam + b.flip.height i)) := by
  have hfac (x : M) : P.qWeylNumerator b d x =
      (∏ i ∈ posRootsFinset P b, laurentQuantumInteger (d i)) *
        ∏ i ∈ posRootsFinset P b, laurentEval (R := ℤ) (genericUnit ℤ ^ d i)
          (laurentQuantumInteger (P.coroot' i x + b.flip.height i)) := by
    rw [qWeylNumerator_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h := (genericUnit ℤ).laurentEval_laurentQuantumInteger_mul (d i)
      (P.coroot' i x + b.flip.height i)
    rw [zpow_natCast, ← shiftedPairing_def] at h
    rw [← laurentEval_genericUnit_apply (laurentQuantumInteger (P.shiftedPairing b d x i)),
      ← laurentEval_genericUnit_apply (laurentQuantumInteger (d i))]
    -- the two sides differ in the `ℤ`-algebra structure of `ℤ[v, v⁻¹]`, which is unique
    convert h <;> exact Subsingleton.elim _ _
  have h := hd.qWeylDimension_mul_qWeylNumerator_zero b lam
  rw [hfac, hfac, mul_left_comm] at h
  have h0 : ∏ i ∈ posRootsFinset P b, laurentQuantumInteger (d i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      laurentQuantumInteger_ne_zero (by exact_mod_cast (hd.pos i).ne')
  simpa only [map_mul, map_prod, Units.laurentEval_laurentEval_genericUnit_pow, map_zero, zero_add]
    using congrArg (laurentEval (R := ℤ) u) (mul_left_cancel₀ h0 h)

end IsSymmetrizer

/-! ### Walls -/

section RootOfUnity

variable {ℓ : ℕ} {A : Type*} [CommRing A] [IsDomain A] {u : Aˣ}

variable (hd : P.IsSymmetrizer d) (hu : IsPrimitiveRoot (u ^ 2) ℓ)
  (hρ : ∀ i, b.IsPos i → ¬(rootLevel d ℓ i : ℤ) ∣ b.flip.height i)

omit [Finite ι] [P.IsReduced] in
include hρ in
/-- If there is a root and `ρ` lies on no wall, then `ℓ ≠ 1`: for `ℓ = 1` every `ℓ_β` is `1`. -/
private theorem ne_one_of_not_dvd_height_flip [Nonempty ι] : ℓ ≠ 1 := by
  rintro rfl
  obtain ⟨i, hi⟩ := b.support_nonempty
  exact hρ i (b.isPos_of_mem_support hi) (by simp [rootLevel_def])

omit [Finite ι] [P.IsReduced] [IsDomain A] in
include hu hρ in
private theorem sq_ne_one_of_not_dvd_height_flip [Nonempty ι] : u ^ 2 ≠ 1 := fun h ↦
  ne_one_of_not_dvd_height_flip b hρ (hu.eq_orderOf.trans (by rw [h, orderOf_one]))

omit [P.IsReduced] in
include hd hu hρ in
/-- The denominator of the quantum Weyl dimension formula does not vanish at `u` when `ρ` lies on no
wall. -/
private theorem laurentEval_qWeylNumerator_zero_ne_zero :
    laurentEval (R := ℤ) u (P.qWeylNumerator b d 0) ≠ 0 := by
  cases isEmpty_or_nonempty ι
  · simp [qWeylNumerator_def, Finset.eq_empty_of_isEmpty]
  rw [Ne, b.laurentEval_qWeylNumerator_eq_zero_iff (fun i ↦ (hd.pos i).ne')
    (fun i ↦ hd.apply_reflectionPerm i i) hu (ne_one_of_not_dvd_height_flip b hρ),
    ← exists_mem_posRootsFinset_iff P b fun i h ↦ by
      have hneg := b.coroot'_add_height_flip_reflectionPerm_self 0 i
      rw [Int.cast_id, Int.cast_id] at hneg
      rw [hd.rootLevel_reflectionPerm, hneg]
      exact h.neg_right]
  rintro ⟨i, hi, h⟩
  rw [map_zero, zero_add] at h
  exact hρ i ((mem_posRoots P b i).mp ((mem_posRootsFinset P b _).mp hi)) h

variable [Module.Free ℤ N] [Module.Finite ℤ N]

omit [IsDomain A] in
include hd in
/-- The value at `u` of the quantum Weyl dimension formula. -/
private theorem laurentEval_qWeylDimension_mul (lam : M) :
    laurentEval (R := ℤ) u (P.qWeylDimension b d lam) *
        laurentEval (R := ℤ) u (P.qWeylNumerator b d 0) =
      laurentEval (R := ℤ) u (P.qWeylNumerator b d lam) := by
  rw [← map_mul, hd.qWeylDimension_mul_qWeylNumerator_zero]

omit [IsDomain A] in
include hd in
/-- Without roots, for a torus, every quantum Weyl dimension is `1`. -/
private theorem laurentEval_qWeylDimension_of_isEmpty [IsEmpty ι] (lam : M) :
    laurentEval (R := ℤ) u (P.qWeylDimension b d lam) = 1 := by
  simpa [qWeylNumerator_def, Finset.eq_empty_of_isEmpty] using
    laurentEval_qWeylDimension_mul b hd (u := u) lam

include hd hu hρ in
/-- **The quantum Weyl dimension vanishes at a root of unity exactly on the walls**: let `u` be a
unit of a domain such that `u²` is a primitive `ℓ`-th root of unity, and suppose that `ρ` lies on no
wall, `ℓ_β ∤ ht β^∨` for every positive root `β`. Then `d_λ(u) = 0` if and only if
`⟨λ + ρ, β^∨⟩ ∈ ℓ_β ℤ` for some root `β`. The hypothesis on `ρ` holds when `ht β^∨ < ℓ_β` for every
positive root `β` (`RootPairing.Base.IsPos.not_dvd_height_flip_of_lt`). For `ℓ = 0`, that is when
`u²` is not a root of unity, the condition is `⟨λ + ρ, β^∨⟩ = 0`.

For dominant `λ` and `ℓ ≥ 2`, compare Sawin, Lemma 9(a), which describes the zeros by the
stabilizer of `λ` in a larger group and does not state the hypothesis on `ρ`. -/
theorem IsSymmetrizer.laurentEval_qWeylDimension_eq_zero_iff (lam : M) :
    laurentEval (R := ℤ) u (P.qWeylDimension b d lam) = 0 ↔
      ∃ i, (rootLevel d ℓ i : ℤ) ∣ P.coroot' i lam + b.flip.height i := by
  cases isEmpty_or_nonempty ι
  · simp [laurentEval_qWeylDimension_of_isEmpty b hd]
  rw [← b.laurentEval_qWeylNumerator_eq_zero_iff (fun i ↦ (hd.pos i).ne')
      (fun i ↦ hd.apply_reflectionPerm i i) hu (ne_one_of_not_dvd_height_flip b hρ),
    ← laurentEval_qWeylDimension_mul b hd, mul_eq_zero, or_iff_left
      (laurentEval_qWeylNumerator_zero_ne_zero b hd hu hρ)]

include hu hρ in
/-- **The quantum Weyl dimension at a root of unity is alternating for the dot action of the
level-`ℓ` affine Weyl group** (compare Sawin, Lemma 9(a)): `d_{f ⬝ λ}(u) = ε(w) d_λ(u)` for
`f ∈ W_ℓ` with linear part `w ∈ W`, where `u²` is a primitive `ℓ`-th root of unity in a domain with
`ℓ ≠ 0`, and `ρ` lies on no wall, `ℓ_β ∤ ht β^∨` for every positive root `β`. For `ℓ = 0` see
`RootPairing.IsSymmetrizer.laurentEval_qWeylDimension_latticeDotAction_add`. The group `W_ℓ` acts on
the weights after extending scalars to a field `K` of characteristic zero, where `ρ` exists; it
preserves the lattice of weights, and `μ` is the weight `f ⬝ λ`. -/
theorem IsSymmetrizer.laurentEval_qWeylDimension_of_mem_affineWeylGroup_levelPairing
    [NeZero ℓ] {K : Type*} [Field K] [CharZero K] (hdK : (P.baseChange K).IsSymmetrizer d)
    {f : (K ⊗[ℤ] M) ≃ᵃ[K] (K ⊗[ℤ] M)}
    (hf : f ∈ ((P.baseChange K).levelPairing hdK ℓ).affineWeylGroup)
    {w : (P.baseChange K).weylGroup} (hw : f.linear = Equiv.weightHom (P.baseChange K) w)
    {lam μ : M} (hμ : AffineEquiv.dotAction (weylVector (P.baseChange K) (b.baseChange K)) f
      (1 ⊗ₜ lam) = 1 ⊗ₜ μ) :
    laurentEval (R := ℤ) u (P.qWeylDimension b d μ) =
      ((weylSign (P.baseChange K) (b.baseChange K) w : ℤ) : A) *
        laurentEval (R := ℤ) u (P.qWeylDimension b d lam) := by
  have hd := (isSymmetrizer_baseChange_iff P K).mp hdK
  cases isEmpty_or_nonempty ι
  · simp [laurentEval_qWeylDimension_of_isEmpty b hd, weylSign_apply, Set.eq_empty_of_isEmpty]
  refine mul_right_cancel₀ (laurentEval_qWeylNumerator_zero_ne_zero b hd hu hρ) ?_
  rw [mul_assoc, laurentEval_qWeylDimension_mul b hd, laurentEval_qWeylDimension_mul b hd,
    b.laurentEval_qWeylNumerator_baseChange d K, b.laurentEval_qWeylNumerator_baseChange d K, ← hμ,
    AffineEquiv.dotAction_apply, sub_add_cancel]
  refine (b.baseChange K).quantumWeylProduct_apply_of_mem_affineWeylGroup_levelPairing hdK
    hu.pow_eq_one (sq_ne_one_of_not_dvd_height_flip b hu hρ) hf hw fun i ↦
      ⟨_, (P.coroot'_baseChange_one_tmul_add_weylVector K b i lam).trans (eq_intCast _ _)⟩

include hd hu hρ in
/-- **The quantum Weyl dimension at a root of unity on the weight lattice**:
`d_{w ⬝ λ + t}(u) = ε(w) d_λ(u)` for `w ∈ W` and `t` in the lattice `M_ℓ` spanned by the `ℓ_β β`,
where `u²` is a primitive `ℓ`-th root of unity in a domain and `ρ` lies on no wall,
`ℓ_β ∤ ht β^∨` for every positive root `β`. The case `ℓ = 0`, where `u²` is not a root of unity and
`M_ℓ = 0`, is allowed. -/
theorem IsSymmetrizer.laurentEval_qWeylDimension_latticeDotAction_add (w : P.weylGroup) (lam : M)
    {t : M} (ht : t ∈ Submodule.span ℤ (range fun i ↦ (rootLevel d ℓ i : ℤ) • P.root i)) :
    laurentEval (R := ℤ) u (P.qWeylDimension b d (latticeDotAction P b w lam + t)) =
      ((weylSign P b w : ℤ) : A) * laurentEval (R := ℤ) u (P.qWeylDimension b d lam) := by
  suffices h : ∀ x : M, laurentEval (R := ℤ) u (P.qWeylDimension b d (x + t)) =
      laurentEval (R := ℤ) u (P.qWeylDimension b d x) by
    rw [h, qWeylDimension_latticeDotAction, map_zsmul, zsmul_eq_mul]
  intro x
  -- `M_ℓ = 0` if there are no roots, or if `ℓ = 0`
  rcases isEmpty_or_nonempty ι with _ | _
  · obtain rfl : t = 0 := by simpa [Set.range_eq_empty] using ht
    rw [add_zero]
  rcases eq_or_ne ℓ 0 with rfl | hl
  · obtain rfl : t = 0 := by simpa [rootLevel_def] using ht
    rw [add_zero]
  have : NeZero ℓ := ⟨hl⟩
  have ht' : (1 : ℚ) ⊗ₜ[ℤ] t ∈ Submodule.span ℤ
      (range fun i ↦ (rootLevel d ℓ i : ℚ) • (P.baseChange ℚ).root i) := by
    have h := Submodule.mem_map_of_mem (f := TensorProduct.mk ℤ ℚ M 1) ht
    rw [Submodule.map_span, ← range_comp] at h
    refine (congrArg (fun v ↦ (1 : ℚ) ⊗ₜ[ℤ] t ∈ Submodule.span ℤ (range v)) ?_).mp h
    ext i
    simp [Nat.cast_smul_eq_nsmul]
  refine mul_right_cancel₀ (laurentEval_qWeylNumerator_zero_ne_zero b hd hu hρ) ?_
  rw [laurentEval_qWeylDimension_mul b hd, laurentEval_qWeylDimension_mul b hd,
    b.laurentEval_qWeylNumerator_baseChange d ℚ, b.laurentEval_qWeylNumerator_baseChange d ℚ,
    tmul_add, add_right_comm]
  exact (b.baseChange ℚ).quantumWeylProduct_add_of_mem_span
    ((isSymmetrizer_baseChange_iff P ℚ).mpr hd) hu.pow_eq_one
    (sq_ne_one_of_not_dvd_height_flip b hu hρ)
    (fun i ↦ ⟨_, (P.coroot'_baseChange_one_tmul_add_weylVector ℚ b i x).trans (eq_intCast _ _)⟩) ht'

end RootOfUnity

/-! ### The values at `q = ±1` -/

namespace IsSymmetrizer

variable [Module.Free ℤ N] [Module.Finite ℤ N] (hd : P.IsSymmetrizer d)
  {A : Type*} [CommRing A] {u : Aˣ}
include hd

/-- **The quantum Weyl dimension formula at a unit `u` with `u² = 1`**:
`d_λ(u) ∏_{β > 0} ⟨ρ, β^∨⟩ = u ^ (2ρ, λ) ∏_{β > 0} ⟨λ + ρ, β^∨⟩` in every commutative ring. -/
theorem laurentEval_qWeylDimension_mul_prod_of_sq_eq_one (hu : u ^ 2 = 1) (lam : M) :
    laurentEval (R := ℤ) u (P.qWeylDimension b d lam) *
        ∏ i ∈ posRootsFinset P b, ((b.flip.height i : ℤ) : A) =
      ((u ^ P.twoRhoPairing b d lam : Aˣ) : A) *
        ∏ i ∈ posRootsFinset P b, ((P.coroot' i lam + b.flip.height i : ℤ) : A) := by
  have hw (i : ι) : (u ^ d i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]
  have h := hd.laurentEval_qWeylDimension_mul_prod b u lam
  simp only [laurentEval_laurentQuantumInteger_of_sq_eq_one (hw _), Finset.prod_mul_distrib] at h
  -- both products of signs agree up to `u ^ (2ρ, λ)`
  have hsign (i : ι) : (u ^ d i) ^ (1 - (P.coroot' i lam + b.flip.height i)) =
      u ^ ((d i : ℤ) * P.coroot' i lam) * (u ^ d i) ^ (1 - b.flip.height i) := by
    have hneg : (u ^ d i) ^ (-P.coroot' i lam) = (u ^ d i) ^ P.coroot' i lam := by
      rw [zpow_neg, ← inv_zpow, inv_eq_of_mul_eq_one_left (by rw [← sq, hw])]
    rw [zpow_mul, zpow_natCast, ← hneg, ← zpow_add]
    congr 1
    ring
  simp only [hsign, ← Units.coe_prod, Finset.prod_mul_distrib, Finset.prod_zpow_eq_zpow_sum,
    ← twoRhoPairing_apply, Units.val_mul] at h
  refine (∏ i ∈ posRootsFinset P b, (u ^ d i) ^ (1 - b.flip.height i)).isUnit.mul_left_cancel ?_
  linear_combination h

omit hd in
/-- **Weyl's dimension formula for `d_λ(1)`**:
`d_λ(1) ∏_{β > 0} ⟨ρ, β^∨⟩ = ∏_{β > 0} ⟨λ + ρ, β^∨⟩` in every commutative ring. The value `d_λ(1)`
does not depend on `d`, so `d` need not be a symmetrizer. -/
theorem _root_.RootPairing.laurentEval_one_qWeylDimension_mul_prod (lam : M) :
    laurentEval (R := ℤ) (1 : Aˣ) (P.qWeylDimension b d lam) *
        ∏ i ∈ posRootsFinset P b, ((b.flip.height i : ℤ) : A) =
      ∏ i ∈ posRootsFinset P b, ((P.coroot' i lam + b.flip.height i : ℤ) : A) := by
  have := Fintype.ofFinite ι
  rw [laurentEval_one_qWeylDimension,
    ← laurentEval_one_qWeylDimension b (d := fun i ↦ ((P.posRootForm ℤ).rootLength i).toNat)]
  simpa using (P.posRootForm ℤ).isSymmetrizer.laurentEval_qWeylDimension_mul_prod_of_sq_eq_one b
    (one_pow 2 : (1 : Aˣ) ^ 2 = 1) lam

/-- **The value of the quantum Weyl dimension at `-1`**: `d_λ(-1) = (-1) ^ (2ρ, λ) d_λ(1)` in every
commutative ring. -/
theorem laurentEval_neg_one_qWeylDimension (lam : M) :
    laurentEval (R := ℤ) (-1 : Aˣ) (P.qWeylDimension b d lam) =
      (((-1) ^ P.twoRhoPairing b d lam : Aˣ) : A) *
        laurentEval (R := ℤ) (1 : Aˣ) (P.qWeylDimension b d lam) := by
  -- first over `ℤ`, where the heights can be cancelled
  have h1 := laurentEval_one_qWeylDimension_mul_prod (d := d) (A := ℤ) b lam
  have h2 := hd.laurentEval_qWeylDimension_mul_prod_of_sq_eq_one (A := ℤ) (u := -1) b (by simp) lam
  simp only [Int.cast_id] at h1 h2
  have h0 : ∏ i ∈ posRootsFinset P b, b.flip.height i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ b.flip.height_ne_zero i
  have h : laurentEval (R := ℤ) (-1 : ℤˣ) (P.qWeylDimension b d lam) =
      (((-1) ^ P.twoRhoPairing b d lam : ℤˣ) : ℤ) *
        laurentEval (R := ℤ) (1 : ℤˣ) (P.qWeylDimension b d lam) :=
    mul_right_cancel₀ h0 <| by rw [mul_assoc, h1, h2]
  have hm : Units.map (Int.castRingHom A : ℤ →* A) (-1) = -1 := Units.ext (by simp)
  have h' := congrArg (Int.castRingHom A) h
  rw [map_mul, RingHom.map_laurentEval, RingHom.map_laurentEval, map_one, hm] at h'
  rw [h', ← hm, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]

variable [IsDomain A] (p : ℕ) [CharP A p] (hu : u ^ 2 = 1)
  (hρ : ∀ i, b.IsPos i → ¬(p : ℤ) ∣ b.flip.height i)
include hu hρ

omit hd hu [P.IsReduced] [Module.Free ℤ N] [Module.Finite ℤ N] in
/-- The denominator of the dimension formula does not vanish when `ρ` lies on no wall. -/
private theorem prod_height_flip_ne_zero :
    ∏ i ∈ posRootsFinset P b, ((b.flip.height i : ℤ) : A) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
    rw [Ne, CharP.intCast_eq_zero_iff A p]
    exact hρ i ((mem_posRoots P b i).mp ((mem_posRootsFinset P b _).mp hi))

/-- **The quantum Weyl dimension at `u` with `u² = 1` vanishes exactly on the walls**: in a domain
of characteristic `p`, zero or a prime, suppose that `p ∤ ht β^∨` for every positive root `β`. Then
`d_λ(u) = 0` if and only if `⟨λ + ρ, β^∨⟩ ∈ p ℤ` for some root `β`. For a prime `p` the hypothesis
holds when `ht β^∨ < p` for every positive root `β`
(`RootPairing.Base.IsPos.not_dvd_height_flip_of_lt`). -/
theorem laurentEval_qWeylDimension_eq_zero_iff_of_sq_eq_one (lam : M) :
    laurentEval (R := ℤ) u (P.qWeylDimension b d lam) = 0 ↔
      ∃ i, (p : ℤ) ∣ P.coroot' i lam + b.flip.height i := by
  rw [← exists_mem_posRootsFinset_iff P b fun i h ↦ by
      have hneg := b.coroot'_add_height_flip_reflectionPerm_self lam i
      rw [Int.cast_id, Int.cast_id] at hneg
      rw [hneg]
      exact h.neg_right,
    ← mul_eq_zero_iff_right (prod_height_flip_ne_zero (A := A) b p hρ),
    hd.laurentEval_qWeylDimension_mul_prod_of_sq_eq_one b hu, Units.mul_right_eq_zero,
    Finset.prod_eq_zero_iff]
  simp only [CharP.intCast_eq_zero_iff A p]

/-- **The quantum Weyl dimension at `u` with `u² = 1` is alternating for the dot action of
`W ⋉ p ℤΦ`**: `d_{w ⬝ λ + p t}(u) = ε(w) d_λ(u)` for `w ∈ W` and `t` in the root lattice, in a
domain of characteristic `p`, zero or a prime, such that `p ∤ ht β^∨` for every positive root
`β`. -/
theorem laurentEval_qWeylDimension_latticeDotAction_add_of_sq_eq_one (w : P.weylGroup) (lam : M)
    {t : M} (ht : t ∈ P.rootSpan ℤ) :
    laurentEval (R := ℤ) u (P.qWeylDimension b d (latticeDotAction P b w lam + p • t)) =
      ((weylSign P b w : ℤ) : A) * laurentEval (R := ℤ) u (P.qWeylDimension b d lam) := by
  suffices h : ∀ x : M, laurentEval (R := ℤ) u (P.qWeylDimension b d (x + p • t)) =
      laurentEval (R := ℤ) u (P.qWeylDimension b d x) by
    rw [h, qWeylDimension_latticeDotAction, map_zsmul, zsmul_eq_mul]
  intro x
  have h2 : (2 : ℤ) ∣ P.twoRhoPairing b d t := by
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨i, rfl⟩ := ht
      exact ⟨_, hd.twoRhoPairing_root b i⟩
    | zero => simp
    | add t t' _ _ h h' => rw [map_add]; exact h.add h'
    | smul n t _ h => rw [map_smul]; exact h.mul_left n
  obtain ⟨k, hk⟩ := h2
  have hsign : u ^ P.twoRhoPairing b d (x + p • t) = u ^ P.twoRhoPairing b d x := by
    rw [map_add, map_nsmul, hk, nsmul_eq_mul, mul_left_comm, zpow_add, zpow_mul, zpow_ofNat, hu,
      one_zpow, mul_one]
  refine mul_right_cancel₀ (prod_height_flip_ne_zero (A := A) b p hρ) ?_
  rw [hd.laurentEval_qWeylDimension_mul_prod_of_sq_eq_one b hu,
    hd.laurentEval_qWeylDimension_mul_prod_of_sq_eq_one b hu, hsign]
  simp

end IsSymmetrizer

end RootPairing
