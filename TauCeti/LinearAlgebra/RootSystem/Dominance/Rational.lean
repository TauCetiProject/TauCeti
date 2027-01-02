/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Base
public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.Geometry.Convex.Cone.Saturation
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Hom
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Rational dominance

Let `P` be a root pairing with base `b`. Write `μ ≤_ℚ λ` when some positive multiple of `λ - μ` is a
sum of simple roots (`RootPairing.Base.RatLE`), that is, when `λ - μ` lies in the saturation of the
monoid `Q⁺` of sums of simple roots. For a root datum over `ℤ` this says that `λ - μ` is a
combination of simple roots with nonnegative rational coefficients.

It is weaker than integral dominance `RootPairing.rootLE`, where `λ - μ` itself lies in `Q⁺`: a
fundamental weight `ω` of a semisimple root datum satisfies `0 ≤_ℚ ω`, but it need not lie in the
root lattice. The relation `RootPairing.rootConeLE` allows the nonnegative scalars of the
coefficient ring, so over `ℤ` it is integral dominance and not this relation.

## Main definitions

* `RootPairing.Base.RatLE`: the relation `μ ≤_ℚ λ`.

## Main results

* `RootPairing.Base.RatLE.refl`, `RootPairing.Base.RatLE.trans`, `RootPairing.Base.RatLE.antisymm`:
  rational dominance is a partial order, for a domain of coefficients of characteristic zero.
* `RootPairing.Base.ratLE_add_right_iff`, `RootPairing.Base.ratLE_add_left_iff`,
  `RootPairing.Base.RatLE.add`: it is compatible with addition.
* `RootPairing.Base.ratLE_zero_left_iff`: `0 ≤_ℚ x` exactly when `x` lies in the saturation of `Q⁺`.
* `RootPairing.Base.RatLE.toLinearMap_apply_lt`: a coweight positive on the simple roots is strictly
  monotone for it.
* `RootPairing.Base.rootLE_iff_ratLE_and_sub_mem_rootSpan`: integral dominance is rational dominance
  inside one class modulo the root lattice; the two agree if the quotient by the root lattice has no
  torsion (`RootPairing.Base.rootLE_iff_ratLE`).
* `RootPairing.Base.ratLE_iff_exists_nonneg`: for a root pairing over `ℤ`, rational dominance
  through nonnegative rational coefficients and the pairings with the coweights.
* `RootPairing.Base.rootConeLE_iff_ratLE`: for a root pairing over `ℚ`, cone dominance is rational
  dominance.
* `RootPairing.Base.rootConeLE_baseChange_one_tmul_iff`: for a root datum, rational dominance is
  cone dominance after base change to `ℚ`.
* `RootPairing.Hom.rootConeLE_baseChange_coweightMap_iff`: a morphism of root data which carries
  simple roots to simple roots preserves and reflects cone dominance between rational coweights
  which differ by a combination of coroots, and
  `RootPairing.Hom.eq_of_baseChange_coweightMap_eq`: it separates such coweights.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.
-/

public section

open TauCeti TensorProduct

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

/-- **The rational dominance order** `μ ≤_ℚ λ`: some positive multiple of `λ - μ` is a sum of simple
roots. -/
def RatLE (μ lam : M) : Prop :=
  lam - μ ∈ (posRootCone P b).nsmulSaturation

/-- The defining criterion for rational dominance, through the saturation of the monoid of sums of
simple roots. -/
theorem ratLE_iff_sub_mem_nsmulSaturation {μ lam : M} :
    b.RatLE μ lam ↔ lam - μ ∈ (posRootCone P b).nsmulSaturation := Iff.rfl

/-- `μ ≤_ℚ λ` exactly when some positive multiple of `λ - μ` is a sum of simple roots. -/
theorem ratLE_iff {μ lam : M} :
    b.RatLE μ lam ↔ ∃ n : ℕ, 0 < n ∧ n • (lam - μ) ∈ posRootCone P b :=
  AddSubmonoid.mem_nsmulSaturation

/-- Integral dominance implies rational dominance. -/
theorem ratLE_of_rootLE {μ lam : M} (h : P.rootLE b μ lam) : b.RatLE μ lam :=
  AddSubmonoid.le_nsmulSaturation ((P.rootLE_iff_sub_mem_posRootCone b).mp h)

/-- The weights above zero in rational dominance are exactly the members of the saturation of the
monoid of sums of simple roots. -/
@[simp]
theorem ratLE_zero_left_iff (x : M) : b.RatLE 0 x ↔ x ∈ (posRootCone P b).nsmulSaturation := by
  rw [ratLE_iff_sub_mem_nsmulSaturation, sub_zero]

/-- Every weight is below itself in rational dominance. -/
@[refl, simp]
theorem RatLE.refl (x : M) : b.RatLE x x := by
  rw [ratLE_iff_sub_mem_nsmulSaturation, sub_self]
  exact zero_mem _

/-- Translating both weights on the right leaves rational dominance unchanged. -/
@[simp]
theorem ratLE_add_right_iff (x y z : M) : b.RatLE (x + z) (y + z) ↔ b.RatLE x y := by
  simp only [ratLE_iff_sub_mem_nsmulSaturation, add_sub_add_right_eq_sub]

/-- Translating both weights on the left leaves rational dominance unchanged. -/
@[simp]
theorem ratLE_add_left_iff (x y z : M) : b.RatLE (z + x) (z + y) ↔ b.RatLE x y := by
  simp only [ratLE_iff_sub_mem_nsmulSaturation, add_sub_add_left_eq_sub]

namespace RatLE

variable {b}

/-- Rational dominance is transitive. -/
theorem trans {x y z : M} (hxy : b.RatLE x y) (hyz : b.RatLE y z) : b.RatLE x z := by
  rw [ratLE_iff_sub_mem_nsmulSaturation] at *
  simpa only [sub_add_sub_cancel] using add_mem hyz hxy

/-- Rational dominance is compatible with adding comparisons. -/
theorem add {x₁ y₁ x₂ y₂ : M} (h₁ : b.RatLE x₁ y₁) (h₂ : b.RatLE x₂ y₂) :
    b.RatLE (x₁ + x₂) (y₁ + y₂) := by
  rw [ratLE_iff_sub_mem_nsmulSaturation] at *
  simpa only [add_sub_add_comm] using add_mem h₁ h₂

/-- Rational dominance is antisymmetric, for a domain of coefficients of characteristic zero. -/
theorem antisymm [CharZero R] [IsDomain R] {x y : M} (hxy : b.RatLE x y) (hyx : b.RatLE y x) :
    x = y := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  obtain ⟨m, hm, hxy⟩ := b.ratLE_iff.mp hxy
  obtain ⟨n, hn, hyx⟩ := b.ratLE_iff.mp hyx
  have h := (isPointed_posRootCone P b).eq_zero_of_mem_of_neg_mem (nsmul_mem hxy n) (by
    rw [← smul_neg, ← smul_neg, neg_sub, smul_comm]
    exact nsmul_mem hyx m)
  rw [smul_smul, ← Nat.cast_smul_eq_nsmul R, smul_eq_zero_iff_right
    (Nat.cast_ne_zero.mpr (Nat.mul_pos hn hm).ne'), sub_eq_zero] at h
  exact h.symm

/-- **A coweight positive on the simple roots is strictly monotone for rational dominance**: if
`x ≤_ℚ y` and `x ≠ y`, then `⟨x, c⟩ < ⟨y, c⟩`. -/
theorem toLinearMap_apply_lt [LinearOrder R] [IsStrictOrderedRing R] {x y : M} (h : b.RatLE x y)
    (hne : x ≠ y) {c : N} (hc : ∀ i ∈ b.support, 0 < P.root' i c) :
    P.toLinearMap x c < P.toLinearMap y c := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  obtain ⟨n, hn, h⟩ := b.ratLE_iff.mp h
  have hn' : (0 : R) < n := Nat.cast_pos.mpr hn
  rw [← Nat.cast_smul_eq_nsmul R] at h
  have h0 : (0 : M) ≠ (n : R) • (y - x) :=
    (smul_ne_zero hn'.ne' (sub_ne_zero.mpr hne.symm)).symm
  have := P.toLinearMap_apply_lt_of_rootLE_of_ne b ((P.rootLE_zero_left_iff b _).mpr h) h0 hc
  simpa [smul_eq_mul, mul_pos_iff_of_pos_left hn', sub_pos] using this

end RatLE

section RootLattice

variable [CharZero R]

/-- **Integral dominance is rational dominance inside one class modulo the root lattice.** -/
theorem rootLE_iff_ratLE_and_sub_mem_rootSpan {x y : M} :
    P.rootLE b x y ↔ b.RatLE x y ∧ y - x ∈ P.rootSpan ℤ := by
  refine ⟨fun h ↦ ⟨b.ratLE_of_rootLE h, P.sub_mem_rootSpan_of_rootLE b h⟩, fun ⟨h, hs⟩ ↦ ?_⟩
  obtain ⟨n, hn, h⟩ := b.ratLE_iff.mp h
  rw [rootSpan, ← b.span_int_root_support, Set.image_eq_range,
    Submodule.mem_span_range_iff_exists_fun] at hs
  -- The difference has integral simple-root coordinates `c`, and the `n * c i` are nonnegative.
  obtain ⟨c, hc⟩ := hs
  have hnc : n • (y - x) - 0 = ∑ i, ((n : ℤ) * c i) • P.root i := by
    simp only [sub_zero, ← hc, Finset.smul_sum, mul_smul, natCast_zsmul]
  refine (P.rootLE_iff_forall_nonneg_of_sub_eq b hc.symm).mpr fun i ↦ ?_
  exact nonneg_of_mul_nonneg_right ((P.rootLE_iff_forall_nonneg_of_sub_eq b hnc).mp
    ((P.rootLE_zero_left_iff b _).mpr h) i) (Nat.cast_pos.mpr hn)

/-- **Integral and rational dominance agree when the root lattice is saturated**, that is, when the
weights modulo the root lattice have no torsion. -/
theorem rootLE_iff_ratLE [Module.IsTorsionFree ℤ (M ⧸ P.rootSpan ℤ)] {x y : M} :
    P.rootLE b x y ↔ b.RatLE x y := by
  refine b.rootLE_iff_ratLE_and_sub_mem_rootSpan.trans (and_iff_left_of_imp fun h ↦ ?_)
  obtain ⟨n, hn, h⟩ := b.ratLE_iff.mp h
  have h' := P.sub_mem_rootSpan_of_rootLE (S := ℤ) b ((P.rootLE_zero_left_iff b _).mpr h)
  exact Submodule.isTorsionFree_quotient_iff.mp ‹_› (n : ℤ) (y - x)
    (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')) (by simpa using h')

end RootLattice

/-- **Rational dominance in terms of the pairings with coweights**: `x ≤_ℚ y` exactly when `y`, as
an additive map on the coweights, is the sum of `x` and a nonnegative rational combination of the
simple roots. -/
theorem ratLE_iff_exists_nonneg {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) {x y : M} :
    b.RatLE x y ↔ ∃ c : ι → ℚ, (∀ i ∈ b.support, 0 ≤ c i) ∧
      ∀ n, (P.toLinearMap y n : ℚ) = P.toLinearMap x n + ∑ i ∈ b.support, P.root' i n • c i := by
  rw [b.ratLE_iff]
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨d, hd⟩ := (mem_posRootCone P b).mp h
    refine ⟨fun i ↦ d i / n, fun i _ ↦ by positivity, fun z ↦ ?_⟩
    have hz : (n : ℚ) * (P.toLinearMap y z - P.toLinearMap x z) =
        ∑ i ∈ b.support, (d i : ℚ) * P.root' i z := by
      have := congrArg (fun m ↦ (P.toLinearMap m z : ℚ)) hd
      simpa [LinearMap.sum_apply, RootPairing.root'] using this
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [← sub_eq_iff_eq_add', ← mul_right_inj' hn', hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [zsmul_eq_mul]; field_simp
  · rintro ⟨c, hc, h⟩
    obtain ⟨n, d, hn, hd⟩ := b.support.exists_nat_mul_eq_natCast hc
    refine ⟨n, hn, (mem_posRootCone P b).mpr ⟨d, ?_⟩⟩
    refine P.toLinearMap.toPerfPair.injective (LinearMap.ext fun z ↦ Int.cast_injective (α := ℚ) ?_)
    simp only [LinearMap.toPerfPair_apply, map_nsmul, map_sub, map_sum, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.sum_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_sub,
      Int.cast_sum, Int.cast_natCast, h, add_sub_cancel_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [← hd i hi, zsmul_eq_mul, RootPairing.root']; ring

/-- **For a root pairing over `ℚ`, cone dominance is rational dominance**: a nonnegative rational
combination of simple roots has a positive multiple with natural coefficients. -/
theorem rootConeLE_iff_ratLE {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N]
    [Module ℚ N] {P : RootPairing ι ℚ M N} (b : P.Base) {x y : M} :
    P.rootConeLE b x y ↔ b.RatLE x y := by
  rw [rootConeLE_iff_sub_mem_hull, ratLE_iff_sub_mem_nsmulSaturation, posRootCone_def]
  exact PointedCone.mem_hull_rat_iff_mem_nsmulSaturation_closure _

/-- **Rational dominance is cone dominance over `ℚ`**: for a root datum, `x ≤_ℚ y` exactly when
`1 ⊗ y - 1 ⊗ x` lies in the rational cone spanned by the simple roots of the base change. -/
theorem rootConeLE_baseChange_one_tmul_iff {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] {P : RootPairing ι ℤ M N} (b : P.Base) {x y : M} :
    (P.baseChange ℚ).rootConeLE (b.baseChange ℚ) (1 ⊗ₜ x) (1 ⊗ₜ y) ↔ b.RatLE x y := by
  rw [rootConeLE_iff_exists_nonneg, ratLE_iff_exists_nonneg, support_baseChange]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [← (P.baseChange ℚ).toLinearMap.toPerfPair.injective.eq_iff]
  -- Both sides compare the values of functionals on the vectors `1 ⊗ n`.
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · have h := LinearMap.congr_fun h (1 ⊗ₜ n)
    simpa [LinearMap.sum_apply, root', mul_comm, sub_eq_iff_eq_add'] using h
  · ext n
    simp [LinearMap.sum_apply, root', mul_comm, h]

end RootPairing.Base

/-- **Comparison of rational coweights along a morphism of root data.** Let `f` carry simple roots
to simple roots. For vectors `x` and `y` of `ℚ ⊗ N₂` which differ by a rational combination of
coroots, `y` is above `x` in the rational cone of the simple coroots exactly when this holds for
their images in `ℚ ⊗ N`. -/
theorem RootPairing.Hom.rootConeLE_baseChange_coweightMap_iff {ι ι₂ M N M₂ N₂ : Type*}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₂] [AddCommGroup N₂] [Module.Free ℤ M]
    [Module.Finite ℤ M] [Module.Free ℤ M₂] [Module.Finite ℤ M₂] {P : RootPairing ι ℤ M N}
    {Q : RootPairing ι₂ ℤ M₂ N₂} (f : P.Hom Q) {b : P.Base} {c : Q.Base}
    (hbase : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support) {x y : ℚ ⊗[ℤ] N₂}
    (hxy : y - x ∈ (Q.flip.baseChange ℚ).rootSpan ℚ) :
    (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) (f.coweightMap.baseChange ℚ x)
        (f.coweightMap.baseChange ℚ y) ↔
      (Q.flip.baseChange ℚ).rootConeLE (c.flip.baseChange ℚ) x y := by
  have hmap : f.coweightMap.baseChange ℚ = (f.flip.baseChange ℚ).weightMap := by
    rw [Hom.weightMap_baseChange, Hom.flip_weightMap]
  rw [hmap]
  refine (f.flip.baseChange ℚ).rootConeLE_weightMap_iff (b := c.flip.baseChange ℚ)
    (b.flip.baseChange ℚ) (fun i hi ↦ ?_) hxy
  obtain ⟨i, rfl⟩ := f.indexEquiv.surjective i
  simpa using (f.mem_support_indexEquiv_iff hbase i).mp (by simpa using hi)

/-- **The base change of the coweight map to a field of characteristic zero is injective on the
cosets of the span of the coroots.** The coweight map itself need not be injective. -/
theorem RootPairing.Hom.eq_of_baseChange_coweightMap_eq {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₂] [Module R N₂] [Module.Free R M] [Module.Finite R M] [Module.Free R M₂]
    [Module.Finite R M₂] [Finite ι₂] {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂}
    (K : Type*) [Field K] [CharZero K] [Algebra R K] [FaithfulSMul R K] (f : P.Hom Q)
    {x y : K ⊗[R] N₂} (hxy : x - y ∈ (Q.flip.baseChange K).rootSpan K)
    (h : f.coweightMap.baseChange K x = f.coweightMap.baseChange K y) : x = y := by
  refine sub_eq_zero.mp (Submodule.disjoint_def.mp
    (Q.flip.baseChange K).isCompl_rootSpan_corootKer.disjoint _ hxy ?_)
  rw [← (f.flip.baseChange K).weightMap_mem_corootKer_iff, Hom.weightMap_baseChange,
    Hom.flip_weightMap, map_sub, h, sub_self]
  exact zero_mem _
