/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

public import Mathlib.LinearAlgebra.Unimodular
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.LinearAlgebra.Matrix.Transvection.Invariant
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.LocalRing.Module

/-!
# Rank-one coinvariants of unipotent endomorphisms

`HasRankOneCoinvariants` means that the quotient by the image of the endomorphism minus
the identity is linearly equivalent to the coefficient ring. `hasRankOneCoinvariants_congr_iff`
shows that this property is invariant under an intertwining linear equivalence.
`hasRankOneCoinvariants_pow_two_iff` gives invariance under squaring when `u - 1` is square-zero
and two is a unit.
On a free rank-two module,
`hasRankOneCoinvariants_of_sq_eq_zero_of_isUnimodular` gives rank-one coinvariants when
`u - 1` is square-zero and its image contains a unimodular vector. Over a local ring,
`hasRankOneCoinvariants_of_primitive_unipotent` expresses primitivity as the image not being
contained in the maximal ideal times the module. These criteria apply, for example, to the
coinvariants of a primitive unipotent monodromy operator on a rank-two lattice. Conversely, free
rank-one coinvariants force `u` to be nontrivial modulo every proper ideal on a free module whose
rank is not one (`HasRankOneCoinvariants.not_range_sub_one_le_smul_top`), so over a local ring, for
square-zero `u - 1` on a free rank-two module, the property is exactly residual nontriviality
(`hasRankOneCoinvariants_iff_not_range_sub_one_le_maximalIdeal_smul_top`).

In the other direction, `hasRankOneCoinvariants_one_iff` shows that the identity has free
rank-one coinvariants only on a module that is itself free of rank one
(`not_hasRankOneCoinvariants_one`), and `HasRankOneCoinvariants.mem_range_of_smul_mem_range`
shows that free rank-one coinvariants are torsion-free over a ring without zero divisors. Hence
a transvection `Matrix.transvection i j a`, such as `!![1, a; 0, 1]`, with `a` a nonunit of a
domain fails the property (`not_hasRankOneCoinvariants_mulVecLin_transvection`): residual
nontriviality of a unipotent operator, not unipotence alone, is what gives free rank-one
coinvariants.

In general, the property forces the coinvariants to be torsion-free of rank one
(`HasRankOneCoinvariants.isTorsionFree`, `HasRankOneCoinvariants.finrank_eq_one`), and over a
principal ideal domain these two conditions characterise it for finitely generated modules
(`hasRankOneCoinvariants_iff_isTorsionFree_and_finrank_eq_one`). It is preserved by extension
of scalars along any commutative algebra (`HasRankOneCoinvariants.baseChange`), for instance a
finite extension of discrete valuation rings.

For the elementary unipotent matrix with entry `a` above the diagonal,
`hasRankOneCoinvariants_mulVecLin_transvection_iff` shows that the property holds exactly when `a`
is a unit, while `Matrix.finrank_quotient_range_mulVecLin_transvection_sub_one` shows that the
coinvariants of a transvection `Matrix.transvection i j a` on `n → O` have rank `card n - 1`
whenever `a ≠ 0` in a domain, hence rank one on `O²`. So for a nonzero nonunit `a`, such as
a uniformiser of a discrete valuation ring, rank one alone does not give the property.
-/

public section

open Module TensorProduct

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

variable {u : End O T}

/-- Free rank-one coinvariants are torsion-free: regular scalars act injectively on them. -/
theorem HasRankOneCoinvariants.isTorsionFree (h : HasRankOneCoinvariants u) :
    IsTorsionFree O (T ⧸ LinearMap.range (u - 1)) :=
  let ⟨e⟩ := h
  e.injective.moduleIsTorsionFree _ (map_smul e)

/-- Free rank-one coinvariants have rank one. -/
theorem HasRankOneCoinvariants.finrank_eq_one [StrongRankCondition O]
    (h : HasRankOneCoinvariants u) : finrank O (T ⧸ LinearMap.range (u - 1)) = 1 :=
  let ⟨e⟩ := h
  e.finrank_eq.trans (finrank_self O)

/-- An endomorphism has free rank-one coinvariants after squaring if and only if it did before,
provided its difference from the identity is square-zero and two is a unit in the scalar ring. -/
theorem hasRankOneCoinvariants_pow_two_iff {u : End O T} (hsq : (u - 1) ^ 2 = 0)
    (h2 : IsUnit (2 : O)) : HasRankOneCoinvariants (u ^ 2) ↔ HasRankOneCoinvariants u := by
  have hs : u ^ 2 - 1 = (u - 1).comp ((2 : ℕ) • (1 : End O T)) := by
    calc
      u ^ 2 - 1 = (u - 1) ^ 2 + (u - 1) + (u - 1) := by
        simp only [sq, sub_mul, mul_sub, mul_one, one_mul]
        abel
      _ = (u - 1) * ((2 : ℕ) • (1 : End O T)) := by
        rw [hsq, zero_add, two_nsmul, mul_add, mul_one]
      _ = _ := rfl
  have hsurj : Function.Surjective ((2 : ℕ) • (1 : End O T)) := by
    obtain ⟨a, ha⟩ := h2
    intro x
    refine ⟨(↑a⁻¹ : O) • x, ?_⟩
    simp only [two_nsmul, LinearMap.add_apply, one_apply_eq_self]
    rw [← two_smul O, ← ha, smul_smul, Units.mul_inv, one_smul]
  rw [hasRankOneCoinvariants_iff, hasRankOneCoinvariants_iff, hs, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]

end Ring

variable {O T : Type*} [CommRing O] [AddCommGroup T] [Module O T]

/-- Over a principal ideal domain, an endomorphism of a finitely generated module has free
rank-one coinvariants if and only if its coinvariants are torsion-free of rank one. -/
theorem hasRankOneCoinvariants_iff_isTorsionFree_and_finrank_eq_one [IsDomain O]
    [IsPrincipalIdealRing O] [Module.Finite O T] {u : End O T} :
    HasRankOneCoinvariants u ↔ IsTorsionFree O (T ⧸ LinearMap.range (u - 1)) ∧
      finrank O (T ⧸ LinearMap.range (u - 1)) = 1 := by
  refine ⟨fun h ↦ ⟨h.isTorsionFree, h.finrank_eq_one⟩, fun ⟨_, h⟩ ↦ ?_⟩
  obtain ⟨e⟩ := nonempty_linearEquiv_of_finrank_eq_one h
  exact ⟨e.symm⟩

/-- Free rank-one coinvariants are preserved by extension of scalars: if `u` has free rank-one
coinvariants over `O`, then so does its base change to any commutative `O`-algebra `A`. -/
theorem HasRankOneCoinvariants.baseChange {u : End O T} (A : Type*) [CommRing A] [Algebra O A]
    (h : HasRankOneCoinvariants u) : HasRankOneCoinvariants (u.baseChange A) := by
  obtain ⟨e⟩ := h
  have hrange : LinearMap.range ((u - 1).baseChange A) = LinearMap.range (u.baseChange A - 1) := by
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_one]
  exact ⟨(Submodule.quotEquivOfEq _ _ hrange.symm).trans
    ((u - 1).cokernelBaseChangeEquiv.symm.trans
      ((e.baseChange O A _ _).trans (AlgebraTensorModule.rid O A A)))⟩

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

/-- **Free rank-one coinvariants are nontrivial modulo every proper ideal.** If `u` has free
rank-one coinvariants on a free module whose rank is not one, then the range of `u - 1` is not
contained in `I` times the module for any proper ideal `I`: modulo `I` the endomorphism `u` would
be the identity, whose coinvariants have the wrong rank. -/
theorem HasRankOneCoinvariants.not_range_sub_one_le_smul_top [Free O T] {u : End O T}
    (h : HasRankOneCoinvariants u) (hrank : finrank O T ≠ 1) {I : Ideal O} (hI : I ≠ ⊤) :
    ¬ LinearMap.range (u - 1) ≤ I • (⊤ : Submodule O T) := by
  intro hle
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : Nontrivial O := (Ideal.Quotient.mk I).domain_nontrivial
  -- Modulo `I`, `u` becomes the identity of `(O ⧸ I) ⊗ T`, whose rank is not one.
  have h1 : u.baseChange (O ⧸ I) = 1 := by
    rw [← sub_eq_zero, ← (LinearMap.baseChange_quotient_eq_zero_iff (u - 1)).2 hle,
      LinearMap.baseChange_sub, LinearMap.baseChange_one]
  have hk := h.baseChange (O ⧸ I)
  rw [h1] at hk
  exact not_hasRankOneCoinvariants_one (by rwa [finrank_baseChange]) hk

/-- **Square-zero criterion.** Over a local ring, an endomorphism `u` of a free rank-two module
with `(u - 1) ^ 2 = 0` has free rank-one coinvariants exactly when the range of `u - 1` is not
contained in the maximal ideal times the module, that is, when `u` is nontrivial modulo the
maximal ideal. -/
theorem hasRankOneCoinvariants_iff_not_range_sub_one_le_maximalIdeal_smul_top [IsLocalRing O]
    [Free O T] {u : End O T} (hrank : finrank O T = 2) (hsq : (u - 1) ^ 2 = 0) :
    HasRankOneCoinvariants u ↔
      ¬ LinearMap.range (u - 1) ≤ IsLocalRing.maximalIdeal O • (⊤ : Submodule O T) :=
  ⟨fun h ↦ h.not_range_sub_one_le_smul_top (by omega) (IsLocalRing.maximalIdeal.isMaximal O).ne_top,
    hasRankOneCoinvariants_of_primitive_unipotent hrank hsq⟩

section Transvection

/-- The elementary unipotent matrix with entry `a` above the diagonal has free rank-one
coinvariants if and only if `a` is a unit. -/
@[simp]
theorem hasRankOneCoinvariants_mulVecLin_transvection_iff {a : O} :
    HasRankOneCoinvariants ((Matrix.transvection (0 : Fin 2) 1 a).mulVecLin) ↔ IsUnit a := by
  rw [hasRankOneCoinvariants_iff, Matrix.range_mulVecLin_transvection_sub_one]
  constructor
  · rintro ⟨e⟩
    -- `φ` is a surjection `O² → O` whose kernel is the line spanned by `(a, 0)`.
    obtain ⟨φ, hker, hsurj⟩ : ∃ φ : (Fin 2 → O) →ₗ[O] O,
        LinearMap.ker φ = (O ∙ Pi.single 0 a) ∧ Function.Surjective φ :=
      ⟨e.toLinearMap ∘ₗ Submodule.mkQ _, by simp [LinearMap.ker_comp],
        e.surjective.comp (Submodule.mkQ_surjective _)⟩
    have hφ (v : Fin 2 → O) : φ v = v 0 * φ (Pi.single 0 1) + v 1 * φ (Pi.single 1 1) := by
      have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
        ext i
        fin_cases i <;> simp
      conv_lhs => rw [hv]
      simp only [map_add, map_smul, smul_eq_mul]
    -- The vector `(φ e₁, -φ e₀)` lies in the kernel, so `φ e₀ = 0` and `a ∣ φ e₁`.
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp <| hker ▸ LinearMap.mem_ker.mpr <|
      (hφ ![φ (Pi.single 1 1), -φ (Pi.single 0 1)]).trans (by simp [mul_comm])
    have hc : φ (Pi.single 0 1) = 0 := by simpa using (congrFun hr 1).symm
    have hd : φ (Pi.single 1 1) = r * a := by simpa using (congrFun hr 0).symm
    -- Surjectivity of `φ` now makes `a` a unit.
    obtain ⟨v, hv⟩ := hsurj 1
    rw [hφ, hc, hd, mul_zero, zero_add, ← mul_assoc] at hv
    exact IsUnit.of_mul_eq_one_right _ hv
  · intro ha
    let p : (Fin 2 → O) →ₗ[O] O := LinearMap.proj 1
    have hp : Function.Surjective p := fun t ↦ ⟨Pi.single 1 t, by simp [p]⟩
    have hker : (O ∙ Pi.single (0 : Fin 2) a) = LinearMap.ker p := by
      ext v
      rw [Submodule.mem_span_singleton, LinearMap.mem_ker, LinearMap.proj_apply (i := 1) v]
      refine ⟨fun ⟨r, hr⟩ ↦ by simp [← hr], fun hv ↦ ⟨v 0 * ↑ha.unit⁻¹, ?_⟩⟩
      ext i
      fin_cases i <;> simp [hv, mul_assoc]
    exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (p.quotKerEquivOfSurjective hp)⟩

/-- Over a domain, a transvection `Matrix.transvection i j a` with `i ≠ j` and `a` not a unit does
not have free rank-one coinvariants on `n → O`. For `a` a uniformiser of a discrete valuation ring,
the range of `u - 1` lies in the maximal ideal times `O²`, so the primitivity hypothesis of
`hasRankOneCoinvariants_of_primitive_unipotent` cannot be dropped. -/
theorem not_hasRankOneCoinvariants_mulVecLin_transvection [IsDomain O] {n : Type*} [Fintype n]
    [DecidableEq n] {i j : n} (hij : i ≠ j) {a : O} (hunit : ¬ IsUnit a) :
    ¬ HasRankOneCoinvariants (Matrix.transvection i j a).mulVecLin := by
  rcases eq_or_ne a 0 with rfl | ha
  -- For `a = 0` the transvection is the identity of a module of rank at least two.
  · rw [Matrix.transvection_zero, Matrix.mulVecLin_one, ← one_eq_id]
    refine not_hasRankOneCoinvariants_one ?_
    rw [finrank_fintype_fun_eq_card]
    exact (Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩).ne'
  -- For `a ≠ 0` the class of `Pi.single i 1` is a nonzero torsion class, since
  -- `a • Pi.single i 1` lies in the range of `u - 1`, the line spanned by `Pi.single i a`.
  intro h
  have hmem : a • Pi.single i (1 : O) ∈
      LinearMap.range ((Matrix.transvection i j a).mulVecLin - 1) := by
    rw [Matrix.range_mulVecLin_transvection_sub_one, ← Pi.single_smul', smul_eq_mul, mul_one]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp <|
    Matrix.range_mulVecLin_transvection_sub_one i j a ▸ h.mem_range_of_smul_mem_range ha hmem
  exact hunit (.of_mul_eq_one_right r (by simpa using congrFun hr i))

end Transvection

end Module.End
