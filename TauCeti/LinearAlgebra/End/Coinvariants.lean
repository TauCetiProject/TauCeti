/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

public import Mathlib.LinearAlgebra.Unimodular
import TauCeti.RingTheory.LocalRing.Module

/-!
# Rank-one coinvariants of unipotent endomorphisms

`HasRankOneCoinvariants` means that the quotient by the image of the endomorphism minus
the identity is linearly equivalent to the coefficient ring. `hasRankOneCoinvariants_congr_iff`
shows that this property is invariant under an intertwining linear equivalence.
On a free rank-two module,
`hasRankOneCoinvariants_of_sq_eq_zero_of_isUnimodular` gives rank-one coinvariants when
`u - 1` is square-zero and its image contains a unimodular vector. Over a local ring,
`hasRankOneCoinvariants_of_primitive_unipotent` expresses primitivity as the image not being
contained in the maximal ideal times the module. These criteria apply, for example, to the
coinvariants of a primitive unipotent monodromy operator on a rank-two lattice.

In the other direction, `hasRankOneCoinvariants_one_iff` shows that the identity has free
rank-one coinvariants only on a module that is itself free of rank one
(`not_hasRankOneCoinvariants_one`), and `HasRankOneCoinvariants.mem_range_of_smul_mem_range`
shows that free rank-one coinvariants are torsion-free over a ring without zero divisors. Hence
a transvection `Matrix.transvection i j a`, such as `!![1, a; 0, 1]`, with `a` a nonunit of a
domain fails the property (`not_hasRankOneCoinvariants_toLin'_transvection`): residual
nontriviality of a unipotent operator, not unipotence alone, is what gives free rank-one
coinvariants.
-/

public section

open Module

namespace Module.End

section Ring

variable {O T : Type*} [Ring O] [AddCommGroup T] [Module O T]

/-- An endomorphism `u` has free rank-one coinvariants if the quotient by the range of
`u - 1` is `O`-linearly equivalent to `O`. -/
def HasRankOneCoinvariants (u : Module.End O T) : Prop :=
  Nonempty ((T ⧸ LinearMap.range (u - 1)) ≃ₗ[O] O)

/-- `HasRankOneCoinvariants` is witnessed by an equivalence from the quotient by the range
of `u - 1` to the coefficient ring. This is not a simp lemma so that simplification
preserves the named predicate. -/
theorem hasRankOneCoinvariants_iff {u : Module.End O T} :
    HasRankOneCoinvariants u ↔ Nonempty ((T ⧸ LinearMap.range (u - 1)) ≃ₗ[O] O) :=
  Iff.rfl

-- Not a simp lemma: the target endomorphism is not determined by the left-hand side.
/-- Intertwining linear equivalences preserve free rank-one coinvariants. -/
theorem hasRankOneCoinvariants_congr_iff {T₂ : Type*} [AddCommGroup T₂] [Module O T₂]
    {u : End O T} {v : End O T₂} (e : T ≃ₗ[O] T₂)
    (h : e.toLinearMap.comp u = v.comp e.toLinearMap) :
    HasRankOneCoinvariants u ↔ HasRankOneCoinvariants v := by
  have hd : e.toLinearMap.comp (u - 1) = (v - 1).comp e.toLinearMap := by
    simpa only [LinearMap.comp_sub, LinearMap.sub_comp, one_eq_id, LinearMap.comp_id,
      LinearMap.id_comp] using congrArg (fun f ↦ f - e.toLinearMap) h
  have hrange : (LinearMap.range (u - 1)).map e.toLinearMap = LinearMap.range (v - 1) := by
    rw [← LinearMap.range_comp, hd, e.range_comp]
  let q := Submodule.Quotient.equiv _ _ e hrange
  rw [hasRankOneCoinvariants_iff, hasRankOneCoinvariants_iff]
  exact ⟨fun ⟨a⟩ ↦ ⟨q.symm.trans a⟩, fun ⟨a⟩ ↦ ⟨q.trans a⟩⟩

/-- The identity has free rank-one coinvariants exactly when the module itself is free of rank
one: the range of `1 - 1` is zero, so the coinvariants are the whole module. -/
theorem hasRankOneCoinvariants_one_iff :
    HasRankOneCoinvariants (1 : End O T) ↔ Nonempty (T ≃ₗ[O] O) := by
  have h : LinearMap.range ((1 : End O T) - 1) = ⊥ := by
    rw [sub_self, LinearMap.range_zero]
  rw [hasRankOneCoinvariants_iff]
  exact ⟨fun ⟨a⟩ ↦ ⟨(Submodule.quotEquivOfEqBot _ h).symm.trans a⟩,
    fun ⟨a⟩ ↦ ⟨(Submodule.quotEquivOfEqBot _ h).trans a⟩⟩

/-- The identity of a module whose rank is not one never has free rank-one coinvariants; for
instance the coinvariants of the identity of `O²` are `O²`. -/
theorem not_hasRankOneCoinvariants_one [StrongRankCondition O] (hrank : finrank O T ≠ 1) :
    ¬ HasRankOneCoinvariants (1 : End O T) := by
  rintro h
  obtain ⟨e⟩ := hasRankOneCoinvariants_one_iff.mp h
  exact hrank (e.finrank_eq.trans (finrank_self O))

/-- **Free rank-one coinvariants are torsion-free.** Over a ring without zero divisors, if
`u` has free rank-one coinvariants and a nonzero multiple `a • x` lies in the range of `u - 1`,
then so does `x`. -/
theorem HasRankOneCoinvariants.mem_range_of_smul_mem_range [NoZeroDivisors O]
    {u : End O T} (h : HasRankOneCoinvariants u) {a : O} (ha : a ≠ 0) {x : T}
    (hx : a • x ∈ LinearMap.range (u - 1)) : x ∈ LinearMap.range (u - 1) := by
  obtain ⟨e⟩ := hasRankOneCoinvariants_iff.mp h
  rw [← Submodule.Quotient.mk_eq_zero] at hx ⊢
  have hzero : a * e (Submodule.Quotient.mk x) = 0 := by
    rw [← smul_eq_mul, ← map_smul, ← Submodule.Quotient.mk_smul, hx, map_zero]
  exact e.map_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left ha)

end Ring

variable {O T : Type*} [CommRing O] [AddCommGroup T] [Module O T]

/-- An endomorphism `u` of a free rank-two module has free rank-one coinvariants if
`u - 1` is square-zero and takes some vector `x` to a unimodular vector. -/
theorem hasRankOneCoinvariants_of_sq_eq_zero_of_isUnimodular [Free O T]
    {u : End O T} (hrank : finrank O T = 2) (hsq : (u - 1) ^ 2 = 0)
    {x : T} (hx : IsUnimodular O ((u - 1) x)) : HasRankOneCoinvariants u := by
  let d : End O T := u - 1
  have hxD : IsUnimodular O (d x) := hx
  obtain ⟨b, hb⟩ := hxD.exists_basis_zero_eq hrank
  have hd0 : d (b 0) = 0 := by
    rw [hb]
    simpa only [pow_two, mul_apply_eq_comp, LinearMap.zero_apply] using
      DFunLike.congr_fun hsq x
  have expand (y : T) : b.coord 0 y • b 0 + b.coord 1 y • b 1 = y := by
    simpa only [Fin.sum_univ_two, Basis.coord_apply] using b.sum_repr y
  have hd (y : T) : d y = b.coord 1 y • d (b 1) := by
    simpa only [map_add, map_smul, hd0, smul_zero, zero_add] using
      (congrArg d (expand y)).symm
  -- The second coordinate of the preimage of `b 0` is a unit.
  have he : b.coord 1 x • d (b 1) = b 0 := (hd x).symm.trans hb.symm
  have hunit : IsUnit (b.coord 1 x) := isUnit_iff_exists_inv.mpr
    ⟨b.coord 0 (d (b 1)), by simpa using congrArg (b.coord 0) he⟩
  have hd1 : b.coord 1 (d (b 1)) = 0 := by
    apply hunit.mul_left_cancel
    simpa using congrArg (b.coord 1) he
  have hker : LinearMap.range d = LinearMap.ker (b.coord 1) := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      simp only [LinearMap.mem_ker, hd y, map_smul, hd1, smul_zero]
    · intro y hy
      have hy0 : b.coord 1 y = 0 := LinearMap.mem_ker.mp hy
      refine ⟨b.coord 0 y • x, ?_⟩
      simpa only [map_smul, ← hb, hy0, zero_smul, add_zero] using expand y
  have hsurj : Function.Surjective (b.coord 1) := by
    intro a
    exact ⟨a • b 1, by simp⟩
  exact hasRankOneCoinvariants_iff.mpr
    ⟨(Submodule.quotEquivOfEq _ _ hker).trans ((b.coord 1).quotKerEquivOfSurjective hsurj)⟩

/-- Over a commutative local ring, a free rank-two module has free rank-one coinvariants
for `u` if `u - 1` is square-zero and its range is not contained in the maximal ideal
times the module. -/
theorem hasRankOneCoinvariants_of_primitive_unipotent [IsLocalRing O] [Free O T]
    {u : End O T} (hrank : finrank O T = 2) (hsq : (u - 1) ^ 2 = 0)
    (hprim : ¬ LinearMap.range (u - 1) ≤ IsLocalRing.maximalIdeal O • (⊤ : Submodule O T)) :
    HasRankOneCoinvariants u := by
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := not_le_iff_exists_mem_notMem.mp hprim
  exact hasRankOneCoinvariants_of_sq_eq_zero_of_isUnimodular hrank hsq
    (x := x) (isUnimodular_iff_notMem_maximalIdeal_smul_top.mpr hx)

/-- Over a domain, a transvection `Matrix.transvection i j a` with `i ≠ j` and `a` not a unit does
not have free rank-one coinvariants on `n → O`. For `a ≠ 0` the class of the basis vector
`Pi.single i 1` is a nonzero torsion class, since `a • Pi.single i 1` is the image of
`Pi.single j 1` under `u - 1`; for `a = 0` the transvection is the identity of a module of rank at
least two. On `O²` the transvection `Matrix.transvection 0 1 a = !![1, a; 0, 1]` has coinvariants
`O ⧸ (a) ⊕ O`; for `a` a uniformiser of a discrete valuation ring, the range of `u - 1` lies in the
maximal ideal times `O²`, so the primitivity hypothesis of
`hasRankOneCoinvariants_of_primitive_unipotent` cannot be dropped. -/
theorem not_hasRankOneCoinvariants_toLin'_transvection [IsDomain O] {n : Type*} [Fintype n]
    [DecidableEq n] {i j : n} (hij : i ≠ j) {a : O} (hunit : ¬ IsUnit a) :
    ¬ HasRankOneCoinvariants (Matrix.toLin' (Matrix.transvection i j a) : End O (n → O)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [Matrix.transvection_zero, Matrix.toLin'_apply', Matrix.mulVecLin_one, ← one_eq_id]
    refine not_hasRankOneCoinvariants_one ?_
    rw [finrank_fintype_fun_eq_card]
    exact (Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩).ne'
  intro h
  have hd (y : n → O) :
      (Matrix.toLin' (Matrix.transvection i j a) - 1 : End O (n → O)) y =
        Pi.single i (a * y j) := by
    simp [Matrix.transvection, Matrix.single_mulVec, Pi.single]
  have hmem : a • Pi.single i (1 : O) ∈ LinearMap.range
      (Matrix.toLin' (Matrix.transvection i j a) - 1 : End O (n → O)) :=
    ⟨Pi.single j 1, by rw [hd, Pi.single_eq_same, ← smul_eq_mul, Pi.single_smul']⟩
  obtain ⟨y, hy⟩ := h.mem_range_of_smul_mem_range ha hmem
  rw [hd] at hy
  exact hunit (.of_mul_eq_one (y j) (by simpa using congrFun hy i))

end Module.End
