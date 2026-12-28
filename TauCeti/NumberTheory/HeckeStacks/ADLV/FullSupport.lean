/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.GroupTheory.TwistedReduction
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.LocalField
public import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.CoxeterReduction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.SimpleReflection
import TauCeti.NumberTheory.HeckeStacks.ADLV.Lang
import TauCeti.NumberTheory.HeckeStacks.ADLV.ReductionPath
import TauCeti.RingTheory.WittVector.Complete

/-!
# Nonemptiness for basic classes and Weyl group elements of full support, for `GL_n`

Let `L` be a discretely valued field with an endomorphism `σ` that fixes a uniformizer `π`, and let
`I` be the Iwahori subgroup of `GL_(n+1)(L)`, the matrices with integral entries and integral
inverse that are upper triangular modulo `π`. For `w` in the Iwahori–Weyl group
`ℤ ^ (n + 1) ⋊ S_(n+1)` let `X_w(b) = {g I | g⁻¹ b σ(g) ∈ I m_w I}`, where `m_w` is the monomial
lift of `w` for `π` (`TauCeti.GeneralLinear.iwahoriWeylLift`), so that `t_λ` lifts to the diagonal
matrix with entries `π ^ (-λ i)`.

Let `λ` be nonincreasing, and let `a` be a permutation of full support: it lies in no proper
standard parabolic subgroup of `S_(n+1)`. This file proves that for basic `b` the set `X_{a t_λ}(b)`
is nonempty if and only if the Kottwitz invariant of `b` is `-∑ λ i`. Here `λ` may lie on walls of
the dominant chamber, and in particular the alcove of `a t_λ` need not lie in a shrunken Weyl
chamber.

A nonempty `X_w(b)` determines the Kottwitz invariant of `b`, because it is trivial on `I`. For the
converse, let `λ` be non-constant. The Deligne–Lusztig reduction method leads from `a t_λ` to
`t_λ c` for a Coxeter element `c` of `S_(n+1)`, which is a cycle of length `n + 1`. The power of
`t_λ c` whose exponent is the order of `c` is a translation by a constant vector, because it
commutes with `t_λ c`. So the class of the lift of `t_λ c` is basic, and it is the class of `b`
because the Kottwitz invariants agree. If `λ` is constant, the same argument applies to `a t_λ`
itself.

The result is stated for a local ring `O` with a surjective endomorphism that extends to `σ`. It is
then specialized to the fraction field of the Witt vectors of an algebraically closed field, and to
the completion `Breve E` of the maximal unramified extension of a nonarchimedean local field `E` of
any characteristic.

## Main results

* `TauCeti.ADLV.affineDeligneLusztigPoints_iwahoriWeylLift_nonempty_of_hasReductionPath`:
  nonemptiness propagates backwards along the reduction paths in `ℤ ^ (n + 1) ⋊ S_(n+1)` that use
  adjacent transpositions.
* `TauCeti.ADLV.isBasic_mk_iwahoriWeylLift`: if a power of `w` is the translation by a constant
  vector, the class of the lift of `w` is basic.
* `TauCeti.ADLV.kottwitzInvariant_eq_of_affineDeligneLusztigPoints_nonempty`: the Kottwitz
  obstruction to nonemptiness.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_kottwitzInvariant_eq_of_isBasic`: the
  criterion for basic `b` and `a t_λ`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_kottwitzInvariant_eq_wittVector_of_isBasic`
  and `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_kottwitzInvariant_eq_breve_of_isBasic`:
  the criterion over the fraction field of the Witt vectors, and over `Breve E`.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §11.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §6.
* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028.
-/

public section

open Equiv hiding swap_mul_self
open IsLocalRing _root_.Matrix MonoidHom SemidirectProduct TauCeti.GeneralLinear
open scoped Isocrystal MatrixGroups WithZero

namespace TauCeti.ADLV

universe v

variable {n : ℕ}

section ReductionPath

variable {O : Type*} [CommRing O] [IsLocalRing O] {L : Type*} [CommRing L] [Algebra O L]
  {σ : L →+* L} {ϖ : O} {u : Lˣ} {b : GL (Fin (n + 1)) L}

/-- The Iwahori subgroup of `GL_(n+1)(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin (n + 1)) O)

/-- **Reduction paths at Iwahori level.** Let `σ` be an endomorphism of `L` that preserves the
Iwahori subgroup `I` of `GL_(n+1)(L)` and fixes the unit `u` of `L`, the image of an element of the
maximal ideal of `O`. If there is a reduction path from `f` to `g` in `ℤ ^ (n + 1) ⋊ S_(n+1)` that
uses adjacent transpositions, and `X_g(b)` is nonempty, then `X_f(b)` is nonempty. -/
theorem affineDeligneLusztigPoints_iwahoriWeylLift_nonempty_of_hasReductionPath
    [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
    (hσ : (I).map (GeneralLinearGroup.map σ) = I) (hϖ : ϖ ∈ maximalIdeal O)
    (hu : u = algebraMap O L ϖ) (hσu : σ u = u) {m : ℕ}
    {f g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (h : (MonoidHom.id _).HasReductionPath
      (fun w ↦ (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w))
      (fun k : Fin n ↦ inr (Equiv.swap k.castSucc k.succ)) m f g)
    (hg : (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b
      (iwahoriWeylLift u g)).Nonempty) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b (iwahoriWeylLift u f)).Nonempty := by
  have hs (k : Fin n) : iwahoriWeylLift u (inr (Equiv.swap k.castSucc k.succ)) =
      permutationGL (Equiv.swap k.castSucc k.succ) := iwahoriWeylLift_inr _ _
  refine affineDeligneLusztigPoints_nonempty_of_hasReductionPath hσ (fun w ↦ ?_) (fun k ↦ ?_)
    (fun k w hw x hx ↦ ?_) (fun k w hw x hx ↦ ?_) (fun k ↦ ?_) (fun k w hw ↦ ?_) h hg
  · rw [map_iwahoriWeylLift, MonoidHom.id_apply]
    exact congrArg (iwahoriWeylLift · w) (Units.ext hσu)
  · rw [← map_mul, Equiv.swap_mul_self, map_one]
  · rw [hs]
    exact permutationGL_swap_mul_mul_iwahoriWeylLift_mem_doubleCoset_of_lt hϖ hu hw hx
  · rw [MonoidHom.id_apply, hs]
    exact iwahoriWeylLift_mul_mul_permutationGL_swap_mem_doubleCoset_of_lt hϖ hu hw hx
  · obtain ⟨x, hx, h⟩ := exists_mem_iwahori_permutationGL_swap_mul_mul_mem_doubleCoset (O := O)
      k.castSucc_lt_succ
    obtain ⟨y, hy, z, hz, h⟩ := DoubleCoset.mem_doubleCoset.1 h
    refine ⟨_, Subgroup.mem_map_of_mem _ hx, DoubleCoset.mem_doubleCoset.2
      ⟨_, Subgroup.mem_map_of_mem _ hy, _, Subgroup.mem_map_of_mem _ hz, ?_⟩⟩
    simpa [hs, map_permutationGL] using congrArg (GeneralLinearGroup.map (algebraMap O L)) h
  · -- The exchange property for the reflection in the simple root `k`.
    have hk := (mem_diagonalRootBase_support.{v} n _).2 ⟨k, rfl⟩
    rw [MonoidHom.id_apply, ← map_inv, Equiv.swap_inv, map_mul, map_mul,
      diagonalExtendedAffineWeylGroupMulEquiv_inr_swap_castSucc_succ] at hw
    have h := RootPairing.Base.iwahoriWeylLength_lt_or_lt_or_ofIdx_mul_eq_mul_ofIdx _ hk hk hw
    rwa [← diagonalExtendedAffineWeylGroupMulEquiv_inr_swap_castSucc_succ, ← map_mul, ← map_mul,
      EmbeddingLike.apply_eq_iff_eq] at h

end ReductionPath

section Basic

variable {L : Type*} [Field L] {σ : L →+* L} {π : L} {u : Lˣ}

/-- If a nonzero power of `w` is the translation by the constant vector `d`, the class of the lift
of `w` for a unit `π` fixed by `σ` is basic: its Newton slopes are all equal to `-d / m`. -/
theorem isBasic_mk_iwahoriWeylLift {ι : Type*} [Fintype ι] [DecidableEq ι] (hu : (u : L) = π)
    (hπ : σ π = π) {w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι} {m : ℕ}
    (hm : m ≠ 0) {d : ℤ} (h : w ^ m = inl fun _ ↦ .ofAdd d) :
    (TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w)).IsBasic π := by
  refine TwistedConjClasses.isBasic_iff.2
    ⟨(-d : ℤ) / m, TwistedConjClasses.hasNewtonSlopes_mk.2 ?_⟩
  refine LinearMap.hasNewtonSlopes_of_twistedNorm_toMatrix_eq_diagonal (Pi.basisFun L ι) hm
    (a := fun _ ↦ -d) ?_
  rw [toMatrix_basisFun_mulVecSemilinear]
  have hσ : GeneralLinearGroup.map σ (iwahoriWeylLift u w) = iwahoriWeylLift u w := by
    rw [map_iwahoriWeylLift]
    exact congrArg (iwahoriWeylLift · w) (Units.ext (by simp [hu, hπ]))
  have hnorm := map_twistedNorm (Units.coeHom (Matrix ι ι L)) (τ := GeneralLinearGroup.map σ)
    (τ' := (σ.mapMatrix : Matrix ι ι L →+* Matrix ι ι L).toMonoidHom)
    (fun x ↦ Matrix.ext fun i j ↦ GeneralLinearGroup.map_apply σ i j x) m (iwahoriWeylLift u w)
  rw [twistedNorm_eq_pow_of_apply_eq_self _ hσ, ← map_pow, h, iwahoriWeylLift_inl] at hnorm
  refine hnorm.symm.trans ?_
  simp only [Units.coeHom_apply, GeneralLinearGroup.coe_diagonal_apply, toAdd_ofAdd,
    Units.val_zpow_eq_zpow_val, hu]

/-- If the cycles of `c` act transitively and `c ^ m = 1`, the `m`-th power of `t_x c` is a
translation by a constant vector. -/
private theorem exists_inl_mul_inr_pow_eq_inl {ι : Type*} [Nonempty ι] (x : ι → Multiplicative ℤ)
    {c : Perm ι} (hc : ∀ i j, c.SameCycle i j) {m : ℕ} (hm : c ^ m = 1) :
    ∃ d : ℤ, (inl x * inr c : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) ^ m =
      inl fun _ ↦ .ofAdd d := by
  have hright : ((inl x * inr c :
      PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) ^ m).right = 1 := by
    rw [← hm, ← rightHom_eq_right, map_pow]
    simp
  have hcomm := pow_mul_comm' (inl x * inr c :
    PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) m
  generalize (inl x * inr c : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) ^ m = y
    at hright hcomm ⊢
  -- `t_x c` commutes with `y`, so `c` fixes the translation `y`.
  have hfix (i : ι) : y.left (c⁻¹ i) = y.left i := by
    have h := congrFun (congrArg SemidirectProduct.left hcomm) i
    simpa [hright, mul_comm] using h.symm
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨(y.left i₀).toAdd, SemidirectProduct.ext (funext fun i ↦ ?_) hright⟩
  rw [left_inl, ofAdd_toAdd]
  obtain ⟨z, rfl⟩ := hc i₀ i
  have hfix' (i : ι) : y.left (c i) = y.left i := by simpa using (hfix (c i)).symm
  have hzpow (i : ι) : y.left ((c ^ z) i) = y.left i := by
    induction z generalizing i with
    | zero => simp
    | succ z ih => rw [_root_.zpow_add_one, Perm.mul_apply, ih, hfix']
    | pred z ih => rw [_root_.zpow_sub_one, Perm.mul_apply, ih, hfix]
  exact hzpow i₀

/-- For nonincreasing `λ` and `a` of full support there is a reduction path from `a t_λ` to an
element `w` with a power which is a translation by a constant vector. The translation parts of `w`
and `t_λ` have the same sum. -/
private theorem exists_hasReductionPath_pow_eq_inl
    [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
    {lam : Fin (n + 1) → ℤ} (hlam : Antitone lam) {a : Perm (Fin (n + 1))}
    (ha : ∀ J, a ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ) :
    ∃ w m, ∃ d : ℤ, ∃ l, (MonoidHom.id _).HasReductionPath
        (fun w ↦ (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w))
        (fun k : Fin n ↦ inr (swap k.castSucc k.succ)) l
        (inr a * inl fun i ↦ .ofAdd (lam i)) w ∧
      m ≠ 0 ∧ w ^ m = inl (fun _ ↦ .ofAdd d) ∧ ∑ i, (w.left i).toAdd = ∑ i, lam i := by
  by_cases hne : ∃ i j, lam i ≠ lam j
  · obtain ⟨c, l, hc, hpath⟩ := exists_hasReductionPath_isTwistedCoxeterElement hlam hne ha
    obtain ⟨ω, hω, hω', rfl⟩ := CoxeterSystem.isTwistedCoxeterElement_one_iff.1 hc
    have hperm := (List.perm_ext_iff_of_nodup hω (List.nodup_finRange _)).2 (by simp [hω'])
    obtain ⟨d, hd⟩ := exists_inl_mul_inr_pow_eq_inl (fun i ↦ .ofAdd (lam i))
      (sameCycle_wordProd_permCoxeterSystem hperm) (pow_orderOf_eq_one _)
    exact ⟨_, _, d, l, hpath, (orderOf_pos _).ne', hd, by simp⟩
  · push Not at hne
    refine ⟨_, orderOf a, orderOf a * lam 0, 0, .refl _, (orderOf_pos a).ne', ?_, ?_⟩
    · have hcomm : Commute (inr a : PermutationWreathProduct (Multiplicative ℤ)
          (Perm (Fin (n + 1))) (Fin (n + 1))) (inl fun i ↦ .ofAdd (lam i)) := by
        refine SemidirectProduct.ext (funext fun i ↦ ?_) (by simp)
        simpa using hne _ _
      rw [hcomm.mul_pow, ← map_pow, pow_orderOf_eq_one, map_one, one_mul, ← map_pow]
      congr 1
      ext i
      simp [hne i 0]
    · simpa using Equiv.sum_comp a⁻¹ lam

end Basic

section FullSupport

variable {O : Type*} [CommRing O] [IsLocalRing O] {φ : O →+* O} {π : O} {L : Type*} [Field L]
  [Algebra O L] {σ : L →+* L} {v : Valuation L ℤᵐ⁰} {u : Lˣ} {b : GL (Fin (n + 1)) L}

/-- The Iwahori subgroup of `GL_(n+1)(L)`. -/
local notation "I" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap O L)) (iwahori (Fin (n + 1)) O)

/-- **The Kottwitz obstruction.** If `X_w(b)` is nonempty for `w = (x, r)`, the Kottwitz invariant
of `b` is `-∑ x i`. -/
theorem kottwitzInvariant_eq_of_affineDeligneLusztigPoints_nonempty (hv : ∀ x, v (σ x) = v x)
    (hvO : ∀ x, v (algebraMap O L x) ≤ 1) (hvu : v u = WithZero.exp (-1))
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (h : (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b
      (iwahoriWeylLift u w)).Nonempty) :
    TwistedConjClasses.kottwitzInvariant hv (.mk _ b) = -∑ i, (w.left i).toAdd := by
  obtain ⟨x, hx⟩ := exists_twistedConjugate_eq_of_nonempty (κ := GeneralLinearGroup.kottwitzHom v)
    (τ := .id _) (MonoidHom.ext fun x ↦ GeneralLinearGroup.kottwitzHom_map hv x)
    (((iwahori _ O).map_le_range _).trans (GeneralLinearGroup.range_map_le_ker_kottwitzHom hvO)) h
  rw [twistedConjugate_apply, MonoidHom.id_apply, mul_right_comm, inv_mul_cancel, one_mul] at hx
  rw [TwistedConjClasses.kottwitzInvariant_mk, ← GeneralLinearGroup.toAdd_kottwitzHom_apply, hx,
    GeneralLinearGroup.toAdd_kottwitzHom_apply, ord_det_iwahoriWeylLift, Valuation.ord_def, hvu]
  simp

/-- **Nonemptiness for basic `b`.** Let `O` be a local ring with a surjective endomorphism `φ` that
fixes `π`, let `σ` be an endomorphism of a field `L` over `O` that extends `φ` and has elements of
every nonzero minimal period, and let `v` be a `σ`-invariant valuation of `L` which is at most `1`
on `O` and equal to `exp (-1)` at `π`. Let `b ∈ GL_(n+1)(L)` be basic, let `λ` be nonincreasing, and
let `a` be a permutation which lies in no proper standard parabolic subgroup. The affine
Deligne–Lusztig set of `b` and `a t_λ` at Iwahori level is nonempty if and only if the Kottwitz
invariant of `b` is `-∑ λ i`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_kottwitzInvariant_eq_of_isBasic
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hφ : Function.Surjective φ)
    (hφπ : φ π = π) (hv : ∀ x, v (σ x) = v x) (hvO : ∀ x, v (algebraMap O L x) ≤ 1)
    (hvπ : v (algebraMap O L π) = WithZero.exp (-1))
    (hper : ∀ m ≠ 0, ∃ x, Function.minimalPeriod σ x = m) (hu : (u : L) = algebraMap O L π)
    {lam : Fin (n + 1) → ℤ} (hlam : Antitone lam) {a : Perm (Fin (n + 1))}
    (ha : ∀ J, a ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map σ) b).IsBasic (algebraMap O L π)) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I b
      (iwahoriWeylLift u (inr a * inl fun i ↦ .ofAdd (lam i)))).Nonempty ↔
      TwistedConjClasses.kottwitzInvariant hv (.mk _ b) = -∑ i, lam i := by
  classical
  have hσπ : σ (algebraMap O L π) = algebraMap O L π := by rw [hσ, hφπ]
  have hsum (c : Perm (Fin (n + 1))) : ∑ i, (((inr c * inl fun i ↦ .ofAdd (lam i)) :
      PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))).left
        i).toAdd = ∑ i, lam i := by
    simpa using Equiv.sum_comp c⁻¹ lam
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [kottwitzInvariant_eq_of_affineDeligneLusztigPoints_nonempty hv hvO (hu ▸ hvπ) h, hsum]
  obtain ⟨w, m, d, l, hw, hm, hwm, hl⟩ := exists_hasReductionPath_pow_eq_inl.{0} hlam ha
  refine affineDeligneLusztigPoints_iwahoriWeylLift_nonempty_of_hasReductionPath
    (map_map_algebraMap_iwahori_of_surjective hσ hφ) ?_ hu (hu ▸ hσπ) hw
    (affineDeligneLusztigPoints_nonempty_of_mk_eq_mk ?_)
  · -- `v π < 1`, so `π` is not a unit of `O`.
    refine (mem_maximalIdeal _).2 fun ⟨e, he⟩ ↦ ?_
    have h1 : v (algebraMap O L π) * v (algebraMap O L ↑e⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, ← he, Units.mul_inv, map_one, map_one]
    have h2 : v (algebraMap O L π) < 1 := by rw [hvπ]; exact WithZero.exp_lt_one_iff.2 (by simp)
    exact (mul_lt_one_of_lt_of_le h2 (hvO _)).ne h1
  · refine hb.eq_of_kottwitzInvariant_eq hv hvπ hσπ hper
      (isBasic_mk_iwahoriWeylLift hu hσπ hm hwm) ?_
    rw [h, TwistedConjClasses.kottwitzInvariant_mk, ord_det_iwahoriWeylLift, hl,
      Valuation.ord_def, hu, hvπ]
    simp

end FullSupport

section WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [IsAlgClosed k] [CharP k p]

/-- **Nonemptiness for basic `b` over the Witt vectors** of an algebraically closed field of
characteristic `p`. Let `b ∈ GL_(n+1)(K(p, k))` be basic, let `λ` be nonincreasing, and let `a` be a
permutation which lies in no proper standard parabolic subgroup. The affine Deligne–Lusztig set of
`b` and `a t_λ` at Iwahori level is nonempty if and only if the Kottwitz invariant of `b` is
`-∑ λ i`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_kottwitzInvariant_eq_wittVector_of_isBasic
    {b : GL (Fin (n + 1)) K(p, k)} {u : K(p, k)ˣ} (hu : (u : K(p, k)) = p)
    {lam : Fin (n + 1) → ℤ} (hlam : Antitone lam) {a : Perm (Fin (n + 1))}
    (ha : ∀ J, a ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map φ(p, k)) b).IsBasic (p : K(p, k))) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map φ(p, k))
      ((iwahori (Fin (n + 1)) (_root_.WittVector p k)).map
        (GeneralLinearGroup.map (algebraMap (_root_.WittVector p k) K(p, k)))) b
      (iwahoriWeylLift u (inr a * inl fun i ↦ .ofAdd (lam i)))).Nonempty ↔
      TwistedConjClasses.kottwitzInvariant (_root_.WittVector.FractionRing.valuation_frobenius p k)
        (.mk _ b) = -∑ i, lam i := by
  rw [← map_natCast (algebraMap (_root_.WittVector p k) K(p, k))] at hu hb
  refine affineDeligneLusztigPoints_nonempty_iff_kottwitzInvariant_eq_of_isBasic
    (φ := _root_.WittVector.frobenius)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k)
    (_root_.WittVector.frobenius_bijective p k).surjective (map_natCast _ p) _
    (fun x ↦ (IsDiscreteValuationRing.maximalIdeal _).valuation_le_one x) ?_
    (fun m _ ↦ _root_.WittVector.FractionRing.exists_minimalPeriod_frobenius_eq p k m) hu hlam ha hb
  rw [map_natCast, _root_.WittVector.FractionRing.valuation_natCast_p]

end WittVector

section LocalField

open MaxUnramifiedCompletion _root_.ValuativeRel

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **Nonemptiness for basic `b` over `Breve E`**, for a nonarchimedean local field `E` of any
characteristic. Let `b ∈ GL_(n+1)(Breve E)` be basic, let `λ` be nonincreasing, and let `a` be a
permutation which lies in no proper standard parabolic subgroup. The affine Deligne–Lusztig set of
`b` and `a t_λ` at Iwahori level is nonempty if and only if the Kottwitz invariant of `b` is
`-∑ λ i`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_kottwitzInvariant_eq_breve_of_isBasic
    {π : 𝒪[E]} (hπ : Irreducible π) {b : GL (Fin (n + 1)) (Breve E)} {u : (Breve E)ˣ}
    (hu : (u : Breve E) = algebraMap E (Breve E) π)
    {lam : Fin (n + 1) → ℤ} (hlam : Antitone lam) {a : Perm (Fin (n + 1))}
    (ha : ∀ J, a ∈ (permCoxeterSystem (n + 1)).parabolic J → J = Set.univ)
    (hb : (TwistedConjClasses.mk (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E))
      b).IsBasic (algebraMap E (Breve E) π)) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E))
      ((iwahori (Fin (n + 1)) 𝒪[Breve E]).map
        (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E)))) b
      (iwahoriWeylLift u (inr a * inl fun i ↦ .ofAdd (lam i)))).Nonempty ↔
      MaxUnramifiedCompletion.kottwitzInvariant E (Fin (n + 1)) (.mk _ b) = -∑ i, lam i := by
  have h := discreteNormalization_algebraMap_of_irreducible hπ
  rw [← Valuation.HasExtension.val_algebraMap (vA := valuation (Breve E)) π,
    ← Algebra.algebraMap_ofSubsemiring_apply] at hu hb h
  exact affineDeligneLusztigPoints_nonempty_iff_kottwitzInvariant_eq_of_isBasic
    (O := 𝒪[Breve E]) (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) (integerFrobenius E).surjective (by simp)
    (discreteNormalization_frobenius E)
    (fun x ↦ (Valuation.discreteNormalization_le_one_iff _).2 x.property) h
    (fun _ ↦ exists_minimalPeriod_frobenius_eq E) hu hlam ha hb

end LocalField

end TauCeti.ADLV
