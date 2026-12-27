/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.PurelyInseparable
public import TauCeti.AlgebraicGeometry.LineBundle.Limit.FieldExtension
public import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Frobenius
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.FieldTheory.PurelyInseparable.Exponent

/-!
# Picard groups under purely inseparable field extensions

Let `Y` be the base change of a scheme `X` along a purely inseparable field extension `K/k`
of exponential characteristic `p`. If the extension has exponent at most `n`, there is a
morphism `X ⟶ Y` whose pullback inverts Picard pullback up to the `p ^ n`-th power.
Thus `p ^ n` kills both the kernel and the cokernel, even for an infinite extension.
The two-sided formula uses `LineBundleClass.pullback_iterateFrobenius`. In the finite case,
`TauCeti.IsPurelyInseparable.exponent_le_of_finrank_le_pow` gives the degree bound for the
cokernel. The degree bound for the kernel holds for every finite field extension by
`CategoryTheory.IsPullback.isTorsionBy_ker_picardPullbackLinearMap` in
`TauCeti.AlgebraicGeometry.LineBundle.Norm.Pullback`.

For a quasi-compact quasi-separated `X`, even if the extension has no finite exponent,
every line bundle and every equality of classes descend to a finite subextension. The kernel
and cokernel are therefore elementwise killed by powers of `p`. This gives the rational
Picard comparison needed to pass from a separable closure to an algebraic closure without
any perfectness assumption on the ground field. The map in
`CategoryTheory.IsPullback.bijective_picardPullbackLinearMap_baseChange_rat_of_isPurelyInseparable`
is the scalar extension of the usual integral pullback.

## References

* D. Huybrechts, *Lectures on K3 Surfaces*, Chapter 17, §2, for Picard descent.
* The Stacks Project, Tag 01ZR, for descent to a finite stage.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace CategoryTheory.IsPullback

open TauCeti.AlgebraicGeometry LineBundleClass

variable {X Y : Scheme.{u}}
  {k K : Type u} [Field k] [Field K] [Algebra k K]
  {π : Y ⟶ X} {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of K)}
  (H : IsPullback π g f (Spec.algebraMap k K))

include H

/-- If `K/k` has exponent at most `n`, pullback along the projection `π : Y ⟶ X` has an
inverse up to the `p ^ n`-th power on both Picard groups, itself given by pullback. -/
theorem exists_pullback_comp_eq_pow_of_exponent_le [IsPurelyInseparable.HasExponent k K]
    (p : ℕ) [ExpChar k p] {n : ℕ} (hn : IsPurelyInseparable.exponent k K ≤ n) :
    ∃ ψ : X ⟶ Y, (∀ b, pullback π (pullback ψ b) = b ^ p ^ n) ∧
      ∀ a, pullback ψ (pullback π a) = a ^ p ^ n := by
  rcases ‹ExpChar k p› with _ | hp
  · have : IsIso (CommRingCat.ofHom (algebraMap k K)) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        (IsPurelyInseparable.bijective_algebraMap_of_isSeparable k K)
    have : IsIso π := H.isIso_fst_of_isIso
    exact ⟨inv π, by simp, by simp⟩
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ψ, hπ, hψ⟩ := H.exists_comp_eq_iterateFrobenius_of_hasExponent p hn
    exact ⟨ψ, by simp [hπ], by simp [hψ]⟩

/-- For a finite purely inseparable extension the two Picard pullbacks can be taken to
compose in either order to multiplication by the extension degree. -/
theorem exists_pullback_comp_eq_pow_finrank_of_isPurelyInseparable
    [IsPurelyInseparable k K] [FiniteDimensional k K] :
    ∃ ψ : X ⟶ Y, (∀ b, pullback π (pullback ψ b) = b ^ Module.finrank k K) ∧
      ∀ a, pullback ψ (pullback π a) = a ^ Module.finrank k K := by
  obtain ⟨p, hp⟩ := ExpChar.exists k
  obtain ⟨n, hn⟩ := IsPurelyInseparable.finrank_eq_pow k K p
  rw [hn]
  exact exists_pullback_comp_eq_pow_of_exponent_le H p
    (TauCeti.IsPurelyInseparable.exponent_le_of_finrank_le_pow k K p hn.le)

section Arbitrary

variable [IsPurelyInseparable k K] [QuasiCompact f] [QuasiSeparated f]

/-- After arbitrary purely inseparable base change, some `p`-power of each line-bundle
class descends. The exponent can depend on the class. -/
theorem exists_pullback_eq_pow_of_isPurelyInseparable (p : ℕ) [ExpChar k p]
    (b : LineBundleClass Y) : ∃ (n : ℕ) (a : LineBundleClass X), pullback π a = b ^ p ^ n := by
  have H' : IsPullback g π (Spec.algebraMap k K ≫ 𝟙 _) f := by simpa using H.flip
  obtain ⟨F, hF, c, hc⟩ := exists_pullback_fiberTowerMap_eq f (𝟙 _) (k := k) (K := K)
    (pullback H'.isoPullback.inv b)
  have : IsPurelyInseparable k F := IsPurelyInseparable.tower_bot k F K
  have h : IsPullback (Limits.pullback.snd (Spec.algebraMap k F ≫ 𝟙 _) f)
      (Limits.pullback.fst _ _) f (Spec.algebraMap k F) := by
    rw [Category.comp_id]
    exact (IsPullback.of_hasPullback _ _).flip
  obtain ⟨ψ, hψ, -⟩ := exists_pullback_comp_eq_pow_finrank_of_isPurelyInseparable h
  obtain ⟨n, hn⟩ := IsPurelyInseparable.finrank_eq_pow k F p
  refine ⟨n, pullback ψ c, ?_⟩
  -- Pull the finite-stage identity back to Y.
  have he := congrArg (pullback (fiberTowerMap f (𝟙 _) F K)) (hψ c)
  rw [pullback_comp, fiberTowerMap_snd, pullback_pow, hc, hn] at he
  rw [← H'.isoPullback_hom_snd, ← pullback_comp, he, pullback_pow, pullback_comp,
    Iso.hom_inv_id, pullback_id]

/-- A line-bundle class trivialized by an arbitrary purely inseparable extension has
`p`-power order. -/
theorem exists_pow_eq_one_of_pullback_eq_one_of_isPurelyInseparable (p : ℕ) [ExpChar k p]
    {a : LineBundleClass X} (ha : pullback π a = 1) : ∃ n : ℕ, a ^ p ^ n = 1 := by
  have H' : IsPullback g π (Spec.algebraMap k K ≫ 𝟙 _) f := by simpa using H.flip
  have h := congrArg (pullback H'.isoPullback.inv) ha
  rw [pullback_comp, H'.isoPullback_inv_snd, pullback_one] at h
  obtain ⟨F, hF, hF'⟩ := exists_finiteSubextension_pullback_eq_pullback f (𝟙 _)
    (k := k) (K := K) (a := a) (b := 1) (by rw [pullback_one]; exact h)
  have : IsPurelyInseparable k F := IsPurelyInseparable.tower_bot k F K
  rw [pullback_one, Category.comp_id] at hF'
  obtain ⟨n, hn⟩ := IsPurelyInseparable.finrank_eq_pow k F p
  obtain ⟨ψ, -, hψ⟩ := exists_pullback_comp_eq_pow_finrank_of_isPurelyInseparable
    (IsPullback.of_hasPullback (Spec.algebraMap k F) f).flip
  exact ⟨n, by rw [← hn, ← hψ, hF', pullback_one]⟩

end Arbitrary

/-- If the exponent is at most `n`, then `p ^ n` kills the kernel of Picard pullback. -/
theorem isTorsionBy_ker_picardPullbackLinearMap_of_exponent_le
    [IsPurelyInseparable.HasExponent k K] (p : ℕ) [ExpChar k p] {n : ℕ}
    (hn : IsPurelyInseparable.exponent k K ≤ n) :
    Module.IsTorsionBy ℤ (LinearMap.ker π.picardPullbackLinearMap) ((p : ℤ) ^ n) := by
  obtain ⟨ψ, -, hψ⟩ := H.exists_pullback_comp_eq_pow_of_exponent_le p hn
  intro a
  have ha := congrArg Additive.toMul (LinearMap.mem_ker.mp a.property)
  rw [Scheme.Hom.toMul_picardPullbackLinearMap_apply, toMul_zero] at ha
  apply Subtype.ext
  apply Additive.toMul.injective
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  simp [← hψ, ha]

/-- If the exponent is at most `n`, then `p ^ n` kills the cokernel of Picard pullback. -/
theorem isTorsionBy_coker_picardPullbackLinearMap_of_exponent_le
    [IsPurelyInseparable.HasExponent k K] (p : ℕ) [ExpChar k p] {n : ℕ}
    (hn : IsPurelyInseparable.exponent k K ≤ n) :
    Module.IsTorsionBy ℤ (Additive (LineBundleClass Y) ⧸ LinearMap.range π.picardPullbackLinearMap)
      ((p : ℤ) ^ n) := by
  obtain ⟨ψ, hψ, -⟩ := H.exists_pullback_comp_eq_pow_of_exponent_le p hn
  refine (Module.isTorsionBy_quotient_iff _ _).2 fun b ↦ ⟨ψ.picardPullbackLinearMap b, ?_⟩
  apply Additive.toMul.injective
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  simp [hψ]

variable [IsPurelyInseparable k K]

/-- The degree of a finite purely inseparable extension kills the cokernel of Picard pullback
on any scheme. For infinite extensions `finrank` is zero and the assertion is automatic. -/
theorem isTorsionBy_coker_picardPullbackLinearMap_of_isPurelyInseparable :
    Module.IsTorsionBy ℤ (Additive (LineBundleClass Y) ⧸ LinearMap.range π.picardPullbackLinearMap)
      (Module.finrank k K) := by
  by_cases h : FiniteDimensional k K
  · obtain ⟨p, hp⟩ := ExpChar.exists k
    obtain ⟨n, hn⟩ := IsPurelyInseparable.finrank_eq_pow k K p
    rw [hn, Nat.cast_pow]
    exact H.isTorsionBy_coker_picardPullbackLinearMap_of_exponent_le p
      (TauCeti.IsPurelyInseparable.exponent_le_of_finrank_le_pow k K p hn.le)
  · intro b
    rw [Module.finrank_of_not_finite h, Nat.cast_zero, zero_smul]

variable [QuasiCompact f] [QuasiSeparated f]

/-- The kernel of Picard pullback along a purely inseparable extension is killed
elementwise by powers of the exponential characteristic `p`. -/
theorem isTorsion'_ker_picardPullbackLinearMap_of_isPurelyInseparable (p : ℕ) [ExpChar k p] :
    Module.IsTorsion' (LinearMap.ker π.picardPullbackLinearMap) (Submonoid.powers (p : ℤ)) := by
  refine (Submodule.isTorsion'_powers_iff _).2 fun a ↦ ?_
  have ha := congrArg Additive.toMul (LinearMap.mem_ker.mp a.property)
  rw [Scheme.Hom.toMul_picardPullbackLinearMap_apply, toMul_zero] at ha
  obtain ⟨n, hn⟩ := exists_pow_eq_one_of_pullback_eq_one_of_isPurelyInseparable H p ha
  refine ⟨n, Subtype.ext (Additive.toMul.injective ?_)⟩
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  simp [hn]

/-- The cokernel of Picard pullback along a purely inseparable extension is killed
elementwise by powers of the exponential characteristic `p`. -/
theorem isTorsion'_coker_picardPullbackLinearMap_of_isPurelyInseparable (p : ℕ) [ExpChar k p] :
    Module.IsTorsion' (Additive (LineBundleClass Y) ⧸ LinearMap.range π.picardPullbackLinearMap)
      (Submonoid.powers (p : ℤ)) := by
  refine (Submodule.isTorsion'_quotient_iff _ _).2 fun b ↦ ?_
  obtain ⟨n, a, ha⟩ := exists_pullback_eq_pow_of_isPurelyInseparable H p b.toMul
  refine ⟨(p : ℤ) ^ n, ⟨n, rfl⟩, Additive.ofMul a, ?_⟩
  apply Additive.toMul.injective
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  simp [ha]

/-- **Purely inseparable invariance of the rational Picard group.** For a quasi-compact
quasi-separated scheme over a field, extending the field by any purely inseparable extension
induces an isomorphism on Picard groups tensored with `ℚ`. -/
theorem bijective_picardPullbackLinearMap_baseChange_rat_of_isPurelyInseparable :
    Function.Bijective (π.picardPullbackLinearMap.baseChange ℚ) := by
  obtain ⟨p, hp⟩ := ExpChar.exists k
  have h := powers_le_nonZeroDivisors_of_noZeroDivisors
    (Nat.cast_ne_zero.mpr (expChar_pos k p).ne' : (p : ℤ) ≠ 0)
  exact (LinearMap.baseChange_bijective_iff_isTorsion _ ℚ).2
    ⟨(isTorsion'_ker_picardPullbackLinearMap_of_isPurelyInseparable H p).mono h,
      (isTorsion'_coker_picardPullbackLinearMap_of_isPurelyInseparable H p).mono h⟩

end CategoryTheory.IsPullback
