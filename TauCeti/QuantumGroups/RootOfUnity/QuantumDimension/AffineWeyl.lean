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
  is the level-`ℓ` affine Weyl group `W_ℓ = W ⋉ M_ℓ`, with `M_ℓ` spanned by the `ℓ_β β`. For `ℓ ≥ 2`
  this is Sawin's Lemma 9.
* **`u² = 1`.** Let `p` be the characteristic of the domain, zero or a prime. The walls are
  `⟨λ + ρ, β^∨⟩ ∈ p ℤ`, and the group is `W ⋉ p ℤΦ`. If `p` is a prime that divides no `d_β`, this
  is `W_ℓ` for `ℓ = p`.

The assumption that `ρ` lies on no wall is `ℓ_β ∤ ht β^∨`, respectively `p ∤ ht β^∨`, for every
positive root `β`. It holds under Sawin's bound `ht β^∨ < ℓ_β` for every positive root `β`, that is
when the level-`ℓ` alcove contains `0` (`RootPairing.Base.zero_mem_rootLevelAlcove_iff`), and for a
prime `p` when `ht β^∨ < p` for every positive root `β`, that is when `p` is at least the Coxeter
number of every simple factor (`RootPairing.Base.IsPos.not_dvd_flip_height_of_lt`). It cannot be
dropped: `d_0(u) = 1` always, also when `ρ` lies on a wall. For `SL₃` at `ℓ = 2` the values at `0`
and at its translate `(4, -2)` differ as well; see
`TauCeti/Examples/QuantumGroups/QuantumWeylDimension.lean`.

The finite Weyl group needs no assumption: `d_{w ⬝ λ}(v) = ε(w) d_λ(v)` in `ℤ[v, v⁻¹]`. The rest
follows from the quantum Weyl dimension formula
`d_λ(v) ∏_{β > 0} [(ρ, β)]_v = ∏_{β > 0} [(λ + ρ, β)]_v`. In the first case its value at `u` is
used, with the properties of `RootPairing.quantumWeylProduct`. For `u² = 1` the factors `[d_β]_v`,
whose values at `u` may vanish, are cancelled first.

## Main results

* `RootPairing.qWeylDimension_latticeDotAction`: `d_{w ⬝ λ}(v) = ε(w) d_λ(v)` for `w ∈ W`.
* `RootPairing.IsSymmetrizer.laurentEval_qWeylDimension_of_mem_affineWeylGroup_levelPairing`:
  `d_{f ⬝ λ}(u) = ε(w) d_λ(u)` for `f ∈ W_ℓ` with linear part `w`, and
  `RootPairing.IsSymmetrizer.laurentEval_qWeylDimension_latticeDotAction_add` is the same statement
  on `M`, for `w ⬝ λ + t` with `w ∈ W` and `t ∈ M_ℓ`.
* `RootPairing.IsSymmetrizer.laurentEval_qWeylDimension_eq_zero_iff`: `d_λ(u) = 0` if and only if
  `λ + ρ` lies on a wall of `W_ℓ`.
* `RootPairing.IsSymmetrizer.laurentEval_qWeylDimension_mul_prod_of_sq_eq_one`,
  `RootPairing.IsSymmetrizer.laurentEval_one_qWeylDimension_mul_prod` and
  `RootPairing.IsSymmetrizer.laurentEval_neg_one_qWeylDimension`: Weyl's dimension formula for
  `d_λ(1)`, and `d_λ(-1) = (-1) ^ (2ρ, λ) d_λ(1)`.
* `RootPairing.IsSymmetrizer.laurentEval_qWeylDimension_eq_zero_iff_of_sq_eq_one` and
  `RootPairing.IsSymmetrizer.laurentEval_qWeylDimension_latticeDotAction_add_of_sq_eq_one`: the
  walls and the translations for `u² = 1`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), Lemma 9.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §24.3, for
  Weyl's dimension formula.
-/

public section

open Set LaurentPolynomial TauCeti TensorProduct

namespace RootPairing

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [P.IsReduced] (b : P.Base) {d : ι → ℕ}

/-! ### The Weyl group -/

variable (P d) in
/-- **The quantum Weyl dimension is alternating for the dot action of the Weyl group**, as a Laurent
polynomial: `d_{w ⬝ λ}(v) = ε(w) d_λ(v)`. -/
@[simp]
theorem qWeylDimension_latticeDotAction (w : P.weylGroup) (lam : M) :
    P.qWeylDimension b d (latticeDotAction P b w lam) =
      (weylSign P b w : ℤ) • P.qWeylDimension b d lam := by
  rw [qWeylDimension_def, qWeylDimension_def, weylCharacter_latticeDotAction]
  simpa only [AddMonoidAlgebra.mapDomainRingHom_apply, LinearMap.toAddMonoidHom_coe] using
    map_zsmul (AddMonoidAlgebra.mapDomainRingHom ℤ (P.twoRhoPairing b d).toAddMonoidHom) _ _

/-- The value at `v = 1` of the quantum Weyl dimension of `λ` is the sum of the coefficients of the
Weyl character `χ(λ)`, so it is the dimension of every module with character `χ(λ)`. -/
theorem laurentEval_one_qWeylDimension {A : Type*} [CommRing A] (lam : M) :
    laurentEval (R := ℤ) (1 : Aˣ) (P.qWeylDimension b d lam) =
      ((weylCharacter P b lam).coeff.sum fun _ c ↦ c : ℤ) := by
  rw [qWeylDimension_def]
  induction weylCharacter P b lam using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [AddMonoidAlgebra.mapDomain_add, map_add, hf, hg, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl, Int.cast_add]
  | single x c =>
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index rfl, single_eq_C_mul_T, map_mul, laurentEval_T]
    simp

namespace IsSymmetrizer

/-- `(2ρ, β) = 2 d_β ht β^∨` for a root `β`. In particular it is even. -/
theorem twoRhoPairing_root (hd : P.IsSymmetrizer d) (j : ι) :
    P.twoRhoPairing b d (P.root j) = 2 * (d j * b.flip.height j) := by
  have h := coroot'_twoWeylVector_eq_two_mul_height_flip P b j
  simp only [twoWeylVector_def, map_sum, root_coroot'_eq_pairing] at h
  rw [twoRhoPairing_apply, mul_left_comm, ← Int.cast_id (n := b.flip.height j), ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ]
  exact hd.mul_pairingIn i j

variable [Module.Free ℤ N] [Module.Finite ℤ N] (hd : P.IsSymmetrizer d)
include hd

/-- **The quantum Weyl dimension formula for a symmetrizer**. This is
`RootPairing.qWeylDimension_mul_qWeylNumerator_zero` without a form in the hypotheses. -/
theorem qWeylDimension_mul_qWeylNumerator_zero (lam : M) :
    P.qWeylDimension b d lam * P.qWeylNumerator b d 0 = P.qWeylNumerator b d lam := by
  obtain ⟨B, hsymm, hB⟩ := hd.exists_bilinForm ℚ
  exact P.qWeylDimension_mul_qWeylNumerator_zero b hsymm (by simpa using hB) lam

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

variable {b} in
/-- A positive root `β` whose coroot has height less than `m` satisfies `⟨ρ, β^∨⟩ ∉ m ℤ`. For
`m = ℓ_β` this gives the hypothesis of the theorems below from Sawin's bound `0 ∈ C_ℓ`
(`RootPairing.Base.zero_mem_rootLevelAlcove_iff`). -/
theorem Base.IsPos.not_dvd_flip_height_of_lt {i : ι} (hi : b.IsPos i) {m : ℕ}
    (h : b.flip.height i < m) : ¬(m : ℤ) ∣ b.flip.height i := fun hm ↦
  have := P.flip_isReduced
  h.not_ge (Int.le_of_dvd ((Base.isPos_flip_iff P b i).mpr hi) hm)

omit [P.IsReduced] in
/-- A family of conditions `m_β ∣ ⟨λ + ρ, β^∨⟩` with `m_{-β} = m_β` holds for some root exactly when
it holds for some positive root. -/
private theorem exists_pos_dvd_iff {m : ι → ℤ} (hm : ∀ i, m (P.reflectionPerm i i) = m i)
    (lam : M) : (∃ i ∈ posRootsFinset P b, m i ∣ P.coroot' i lam + b.flip.height i) ↔
      ∃ i, m i ∣ P.coroot' i lam + b.flip.height i := by
  refine ⟨fun ⟨i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ?_⟩
  by_cases hi : b.IsPos i
  · exact ⟨i, (mem_posRootsFinset P b _).mpr ((mem_posRoots P b i).mpr hi), h⟩
  · refine ⟨P.reflectionPerm i i, (mem_posRootsFinset P b _).mpr <| (mem_posRoots P b _).mpr
      ((isPos_reflectionPerm_self_iff_mem_negRoots P b i).mpr ((mem_negRoots P b i).mpr hi)), ?_⟩
    have hh : b.flip.height (P.reflectionPerm i i) = -b.flip.height i :=
      b.flip.height_reflectionPerm_self i
    rw [hm, hh, coroot'_reflectionPerm_self, LinearMap.neg_apply, ← neg_add]
    exact h.neg_right

/-- `⟨λ + ρ, β^∨⟩ = ⟨λ, β^∨⟩ + ht β^∨`, after extending scalars to a field. -/
private theorem coroot'_one_tmul_add_weylVector [Module.Free ℤ N] [Module.Finite ℤ N] (K : Type*)
    [Field K] [CharZero K] (lam : M) (i : ι) : (P.baseChange K).coroot' i
      ((1 : K) ⊗ₜ[ℤ] lam + weylVector (P.baseChange K) (b.baseChange K)) =
        ((P.coroot' i lam + b.flip.height i : ℤ) : K) := by
  rw [map_add, weylVector_def, map_smul, twoWeylVector_baseChange, baseChange_coroot'_tmul,
    baseChange_coroot'_tmul, coroot'_twoWeylVector_eq_two_mul_height_flip]
  simp

section RootOfUnity

variable {ℓ : ℕ} {A : Type*} [CommRing A] [IsDomain A] {u : Aˣ}

omit [P.IsReduced] in
/-- **The numerator vanishes at a root of unity exactly on the walls**: if `u²` is a primitive
`ℓ`-th root of unity with `ℓ ≠ 1`, then `∏_{β > 0} [(λ + ρ, β)]_u = 0` if and only if
`⟨λ + ρ, β^∨⟩ ∈ ℓ_β ℤ` for some root `β`. For `ℓ = 0`, that is when `u²` is not a root of unity,
the condition is `⟨λ + ρ, β^∨⟩ = 0`. -/
theorem IsSymmetrizer.laurentEval_qWeylNumerator_eq_zero_iff (hd : P.IsSymmetrizer d)
    (hu : IsPrimitiveRoot (u ^ 2) ℓ) (hl : ℓ ≠ 1) (lam : M) :
    laurentEval (R := ℤ) u (P.qWeylNumerator b d lam) = 0 ↔
      ∃ i, (rootLevel d ℓ i : ℤ) ∣ P.coroot' i lam + b.flip.height i := by
  have hu1 : u ^ 2 ≠ 1 := fun h ↦ hl (hu.eq_orderOf.trans (by rw [h, orderOf_one]))
  rw [qWeylNumerator_def, map_prod, Finset.prod_eq_zero_iff,
    ← exists_pos_dvd_iff b (m := fun i ↦ (rootLevel d ℓ i : ℤ)) fun i ↦ by
      rw [rootLevel_def, rootLevel_def, hd.apply_reflectionPerm]]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  rw [shiftedPairing_def, laurentEval_laurentQuantumInteger_eq_zero_iff hu1,
    hu.zpow_eq_one_iff_dvd, natCast_rootLevel_dvd_iff_of_ne_zero (hd.pos i).ne']

variable (hd : P.IsSymmetrizer d) (hu : IsPrimitiveRoot (u ^ 2) ℓ)
  (hρ : ∀ i, b.IsPos i → ¬(rootLevel d ℓ i : ℤ) ∣ b.flip.height i)

omit [Finite ι] [P.IsReduced] in
include hρ in
/-- If there is a root and `ρ` lies on no wall, then `ℓ ≠ 1`: for `ℓ = 1` every `ℓ_β` is `1`. -/
private theorem ne_one_of_not_dvd_flip_height [Nonempty ι] : ℓ ≠ 1 := by
  rintro rfl
  obtain ⟨i, hi⟩ := b.support_nonempty
  exact hρ i (b.isPos_of_mem_support hi) (by simp [rootLevel_def])

omit [Finite ι] [P.IsReduced] [IsDomain A] in
include hu hρ in
private theorem sq_ne_one_of_not_dvd_flip_height [Nonempty ι] : u ^ 2 ≠ 1 := fun h ↦
  ne_one_of_not_dvd_flip_height b hρ (hu.eq_orderOf.trans (by rw [h, orderOf_one]))

omit [P.IsReduced] in
include hd hu hρ in
/-- The denominator of the quantum Weyl dimension formula does not vanish at `u` when `ρ` lies on no
wall. -/
private theorem laurentEval_qWeylNumerator_zero_ne_zero :
    laurentEval (R := ℤ) u (P.qWeylNumerator b d 0) ≠ 0 := by
  cases isEmpty_or_nonempty ι
  · simp [qWeylNumerator_def, Finset.eq_empty_of_isEmpty]
  rw [Ne, hd.laurentEval_qWeylNumerator_eq_zero_iff b hu (ne_one_of_not_dvd_flip_height b hρ),
    ← exists_pos_dvd_iff b (m := fun i ↦ (rootLevel d ℓ i : ℤ)) fun i ↦ by
      rw [rootLevel_def, rootLevel_def, hd.apply_reflectionPerm]]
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
/-- **The quantum Weyl dimension vanishes at a root of unity exactly on the walls** (Sawin,
Lemma 9): let `u` be a unit of a domain such that `u²` is a primitive `ℓ`-th root of unity, and
suppose that `ρ` lies on no wall, `ℓ_β ∤ ht β^∨` for every positive root `β`. Then
`d_λ(u) = 0` if and only if `⟨λ + ρ, β^∨⟩ ∈ ℓ_β ℤ` for some root `β`. The hypothesis on `ρ` holds
when `ht β^∨ < ℓ_β` for every positive root `β`
(`RootPairing.Base.IsPos.not_dvd_flip_height_of_lt`). -/
theorem IsSymmetrizer.laurentEval_qWeylDimension_eq_zero_iff (lam : M) :
    laurentEval (R := ℤ) u (P.qWeylDimension b d lam) = 0 ↔
      ∃ i, (rootLevel d ℓ i : ℤ) ∣ P.coroot' i lam + b.flip.height i := by
  cases isEmpty_or_nonempty ι
  · simp [laurentEval_qWeylDimension_of_isEmpty b hd]
  rw [← hd.laurentEval_qWeylNumerator_eq_zero_iff b hu (ne_one_of_not_dvd_flip_height b hρ),
    ← laurentEval_qWeylDimension_mul b hd, mul_eq_zero, or_iff_left
      (laurentEval_qWeylNumerator_zero_ne_zero b hd hu hρ)]

include hu hρ in
/-- **The quantum Weyl dimension at a root of unity is alternating for the dot action of the
level-`ℓ` affine Weyl group** (Sawin, Lemma 9): `d_{f ⬝ λ}(u) = ε(w) d_λ(u)` for `f ∈ W_ℓ` with
linear part `w ∈ W`, where `u²` is a primitive `ℓ`-th root of unity in a domain and `ρ`
lies on no wall, `ℓ_β ∤ ht β^∨` for every positive root `β`. The group `W_ℓ` acts on the weights
after extending scalars to a field `K` of characteristic zero, where `ρ` exists; it preserves the
lattice of weights, and `μ` is the weight `f ⬝ λ`. -/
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
    hu.pow_eq_one (sq_ne_one_of_not_dvd_flip_height b hu hρ) hf hw fun i ↦
      ⟨_, coroot'_one_tmul_add_weylVector b K lam i⟩

include hd hu hρ in
/-- **The quantum Weyl dimension at a root of unity on the weight lattice**:
`d_{w ⬝ λ + t}(u) = ε(w) d_λ(u)` for `w ∈ W` and `t` in the lattice `M_ℓ` spanned by the `ℓ_β β`,
where `u²` is a primitive `ℓ`-th root of unity in a domain and `ρ` lies on no wall,
`ℓ_β ∤ ht β^∨` for every positive root `β`. -/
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
  have hn (y : M) (i : ι) := coroot'_one_tmul_add_weylVector (P := P) b ℚ y i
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
    (sq_ne_one_of_not_dvd_flip_height b hu hρ)
    (fun i ↦ ⟨_, hn x i⟩) ht'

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

/-- **Weyl's dimension formula for `d_λ(1)`**:
`d_λ(1) ∏_{β > 0} ⟨ρ, β^∨⟩ = ∏_{β > 0} ⟨λ + ρ, β^∨⟩` in every commutative ring. -/
theorem laurentEval_one_qWeylDimension_mul_prod (lam : M) :
    laurentEval (R := ℤ) (1 : Aˣ) (P.qWeylDimension b d lam) *
        ∏ i ∈ posRootsFinset P b, ((b.flip.height i : ℤ) : A) =
      ∏ i ∈ posRootsFinset P b, ((P.coroot' i lam + b.flip.height i : ℤ) : A) := by
  simpa using hd.laurentEval_qWeylDimension_mul_prod_of_sq_eq_one b (one_pow 2 : (1 : Aˣ) ^ 2 = 1)
    lam

/-- **The value of the quantum Weyl dimension at `-1`**: `d_λ(-1) = (-1) ^ (2ρ, λ) d_λ(1)` in every
commutative ring. -/
theorem laurentEval_neg_one_qWeylDimension (lam : M) :
    laurentEval (R := ℤ) (-1 : Aˣ) (P.qWeylDimension b d lam) =
      (((-1) ^ P.twoRhoPairing b d lam : Aˣ) : A) *
        laurentEval (R := ℤ) (1 : Aˣ) (P.qWeylDimension b d lam) := by
  -- first over `ℤ`, where the heights can be cancelled
  have h1 := hd.laurentEval_one_qWeylDimension_mul_prod (A := ℤ) b lam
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
private theorem prod_flip_height_ne_zero :
    ∏ i ∈ posRootsFinset P b, ((b.flip.height i : ℤ) : A) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
    rw [Ne, CharP.intCast_eq_zero_iff A p]
    exact hρ i ((mem_posRoots P b i).mp ((mem_posRootsFinset P b _).mp hi))

/-- **The quantum Weyl dimension at `u` with `u² = 1` vanishes exactly on the walls**: in a domain
of characteristic `p`, zero or a prime, suppose that `p ∤ ht β^∨` for every positive root `β`. Then
`d_λ(u) = 0` if and only if `⟨λ + ρ, β^∨⟩ ∈ p ℤ` for some root `β`. For a prime `p` the hypothesis
holds when `ht β^∨ < p` for every positive root `β`
(`RootPairing.Base.IsPos.not_dvd_flip_height_of_lt`). -/
theorem laurentEval_qWeylDimension_eq_zero_iff_of_sq_eq_one (lam : M) :
    laurentEval (R := ℤ) u (P.qWeylDimension b d lam) = 0 ↔
      ∃ i, (p : ℤ) ∣ P.coroot' i lam + b.flip.height i := by
  rw [← exists_pos_dvd_iff b (m := fun _ ↦ (p : ℤ)) fun _ ↦ rfl,
    ← mul_eq_zero_iff_right (prod_flip_height_ne_zero (A := A) b p hρ),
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
  refine mul_right_cancel₀ (prod_flip_height_ne_zero (A := A) b p hρ) ?_
  rw [hd.laurentEval_qWeylDimension_mul_prod_of_sq_eq_one b hu,
    hd.laurentEval_qWeylDimension_mul_prod_of_sq_eq_one b hu, hsign]
  simp

end IsSymmetrizer

end RootPairing
