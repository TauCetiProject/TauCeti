/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TwistedReduction
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Hom
public import TauCeti.LinearAlgebra.RootSystem.Dominance.Rational
public import TauCeti.LinearAlgebra.RootSystem.HodgeInvariants
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.FiniteWeyl
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.NewtonPoint
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.RootSpan
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-!
# Newton points and Kottwitz classes of the Iwahori–Weyl group

Let `P` be a root datum with cocharacter lattice `N` and base `b`, and let `N ⋊ W` be its
Iwahori–Weyl group, `RootPairing.extendedAffineWeylGroup`. Let `σ` be an endomorphism of `N ⋊ W`,
for instance the action of Frobenius on the Iwahori–Weyl group of an unramified reductive group.
This file attaches to `w : N ⋊ W` the two invariants of the class which a lift of `w` defines in the
Kottwitz set `B(G)`.

* **The Newton point.** If `σⁿ w = w` and `w · σ w ⋯ σ^(n-1) w` is the translation by `x`, the
  Newton point of `w` is `x / n` in `ℚ ⊗ N` (`MonoidHom.newtonPoint`). Such `n` exists for every
  `w` periodic under `σ`, because the Weyl group is finite. The dominant element of the Weyl orbit
  of the Newton point, `RootPairing.Base.dominantNewtonPoint`, depends only on the `σ`-conjugacy
  class of `w` when every element is periodic.
* **The Kottwitz class.** Let `Γ` act on `P` by `μ : Γ →* P.Aut`. The class of the translation part
  of `w` in the coinvariants `(N ⧸ ℤΦ^∨)_Γ` is a homomorphism on `N ⋊ W`
  (`RootPairing.extendedAffineWeylGroupToCoinvariants`). On the translation by `x` it is the
  integral Hodge invariant `x^♯`. It is constant on `σ`-conjugacy classes when `σ` is the action of
  an element of `Γ`. Torsion is retained.

Suppose that the Kottwitz homomorphism is invariant under `σ`. If `σⁿ w = w` for some `n ≠ 0` for
which `w · σ w ⋯ σ^(n-1) w` is a translation, the two invariants of `w` have the same image in
`ℚ ⊗ (N ⧸ ℤΦ^∨)_Γ`, so the Newton point determines the Kottwitz class modulo torsion. The two
invariants of a `σ`-conjugacy class have the same image when every element of `N ⋊ W` is periodic
under `σ`.

If `σ` is the action of an element of `Γ` which preserves the base, the dominant Newton point is
fixed by that element.

## Main definitions

* `RootPairing.Base.dominantNewtonPoint`: the dominant Newton point of an element of `N ⋊ W`.
* `RootPairing.Base.twistedConjClassesNewtonPoint`: the dominant Newton point of a `σ`-conjugacy
  class.
* `RootPairing.extendedAffineWeylGroupToCoinvariants`: the Kottwitz homomorphism of `N ⋊ W`.
* `RootPairing.twistedConjClassesToCoinvariants`: the Kottwitz class of a `σ`-conjugacy class.
* `RootPairing.Base.twistedConjClassesInvariants`: the pair of the two invariants of a
  `σ`-conjugacy class.

## Main results

* `RootPairing.newtonPoint_map_eq_baseChange_coweightEquiv_symm`: the Newton point of `σ w`, for
  conjugation `σ` by an automorphism of `P`.
* `RootPairing.root'_newtonPoint` and `RootPairing.root'_indexEquiv_symm_newtonPoint`: the values of
  the roots on the Newton point, and their invariance under `w δ`, the automorphism `δ` followed by
  the finite part of `w`, if `σ` is conjugation by `δ`.
* `RootPairing.root'_newtonPoint_nonneg_iff`: the sign of a root on the Newton point can be read off
  from a twisted norm which is a translation.
* `MonoidHom.IsNormTranslation.coweightEquiv_symm_eq_and_linear_eq`: let `σ` be conjugation by an
  automorphism `δ` of `P` which preserves the base. If the twisted norm of `w` for an admissible
  exponent is the translation by a dominant `y`, then `y` is fixed by `δ` and by the linear part
  of `w`.
* `RootPairing.Base.dominantNewtonPoint_eq_tmul`: the dominant Newton point is `x⁺ / n`.
* `RootPairing.Base.rootConeLE_dominantNewtonPoint_iff`: the comparison of two dominant Newton
  points in terms of the translations `x⁺` and `y⁺` for a common exponent `n`.
* `RootPairing.Base.dominantNewtonPoint_mul_mul_inv`: invariance under `σ`-conjugation by periodic
  elements; `RootPairing.Base.dominantNewtonPoint_eq_of_twistedReduces` is the version for
  reductions.
* `RootPairing.Base.baseChange_hodgeSharp_dominantNewtonPoint`: **compatibility of the two
  invariants** of an element, if the Kottwitz homomorphism is `σ`-invariant;
  `RootPairing.Base.baseChange_hodgeSharp_twistedConjClassesNewtonPoint` is the version for
  `σ`-conjugacy classes, if moreover every element is periodic.
* `RootPairing.Base.baseChange_mkQ_dominantNewtonPoint`: if `Γ` is compact and acts smoothly through
  the powers of an element `φ`, `σ` acts as `φ` modulo coroots, and some twisted norm of `w` with an
  admissible exponent is a translation, **the image of the dominant Newton point of `w` in
  `ℚ ⊗ (N ⧸ ℤΦ^∨)` is the `Γ`-average of the Kottwitz class.**
* `RootPairing.Base.hodgeDiamond_sub_dominantNewtonPoint_mem_rootSpan_iff`: under the same
  assumptions, the dominant Newton point of `w` and the rational Hodge invariant `x^◇` agree modulo
  the rational span of the coroots exactly when the Kottwitz class of `w` is `x^♯` up to torsion.
* `RootPairing.Base.dominantNewtonPoint_eq_sub_rootSpanProj`: if moreover `w` is basic and its
  Kottwitz class is `x^♯` up to torsion, its dominant Newton point is the central component of
  `x^◇`.
* `RootPairing.fundamentalGroupCoinvariantsRepresentation_extendedAffineWeylGroupToCoinvariants`:
  for a normal subgroup `I` of `Γ`, the Kottwitz homomorphism with values in `(N ⧸ ℤΦ^∨)_I` is
  equivariant for `Γ`.
* `RootPairing.Base.baseChange_dualGaloisRepresentation_dominantNewtonPoint`: the dominant Newton
  point is fixed by Frobenius. If `Γ` acts through the powers of Frobenius, the dominant Newton
  point is fixed by `Γ` (`RootPairing.Base.dominantNewtonPoint_mem_invariants`).
* `RootPairing.Base.rootConeLE_dominantNewtonPoint_hodgeDiamond`: if `σ` is the action of an element
  `φ` of `Γ` which preserves the base, and the compact group `Γ` acts smoothly through the powers of
  `φ`, **the dominant Newton point of `w` is at most the rational Hodge invariant of its translation
  part `w 0`.**

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §§2–3.
* M. Kisin, R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, §§2.1–2.2.
* R. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§4, 7.
-/

public section

open Function Representation Set TensorProduct

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

/-! ### Roots on the Newton point -/

section Root

variable {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}
  {w : P.extendedAffineWeylGroup} {n : ℕ} {x : N}

/-- A twisted norm which acts by the translation by `x` is the translation by `x`. -/
theorem twistedNorm_eq_cocharacterTranslation
    (h : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x) :
    σ.twistedNorm n w = P.cocharacterTranslation (.ofAdd x) :=
  Subtype.ext (by simpa using h.map_twistedNorm_eq)

/-- **The linear part of an element with dominant norm.** Let `σ` be conjugation by the based
automorphism `δ`. Let `n` be an admissible exponent for `w`, that is, `n ≠ 0` and `σⁿ w = w`, and
the `n`-th twisted norm of `w` is a translation. If this translation is by a dominant cocharacter
`y`, then `δ` fixes `y`, and so does the linear part of `w`. -/
theorem _root_.MonoidHom.IsNormTranslation.coweightEquiv_symm_eq_and_linear_eq [Finite ι]
    {b : P.Base} {δ : P.Aut} {y : N}
    (hδ : δ ∈ b.basedAut) (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f)
    (h : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n y)
    (hy : y ∈ dominantChamber P.flip b.flip) :
    δ.coweightEquiv.symm y = y ∧ w.val.linear y = y := by
  -- The norm of `σ w` is the translation by `δ y`, and `w` carries it to the norm of `w`.
  have hσw : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ (σ w) n
      (δ.coweightEquiv.symm y) := by
    refine (MonoidHom.isNormTranslation_map_iff ?_ (fun _ ↦ rfl) fun g z ↦ ?_).mpr h
    · rw [funext hσ]
      exact MulEquiv.injective _
    · rw [Subgroup.subtype_apply, Subgroup.subtype_apply, hσ,
        conjExtendedAffineWeylGroup_apply_coweightEquiv_symm]
  have hlin : w.val.linear (δ.coweightEquiv.symm y) = y := by
    have hw := (MonoidHom.isNormTranslation_apply_iff h.isPeriodicPt).mp hσw
    simpa using congr($(hw.map_twistedNorm_eq.symm.trans h.map_twistedNorm_eq) 0)
  have hδy : δ.coweightEquiv.symm y ∈ dominantChamber P.flip b.flip := by
    rwa [← Base.coweightEquiv_apply_mem_dominantChamber_flip_iff hδ, LinearEquiv.apply_symm_apply]
  obtain ⟨v, hv⟩ := P.exists_flip_weylGroup_smul_eq_of_mem_closure_range_coreflection
    (P.mem_extendedAffineWeylGroup_iff.mp w.property).1
  have := b.isReduced
  have := b.flip.isReduced
  have heq : y = δ.coweightEquiv.symm y :=
    TauCeti.eq_of_mem_orbit_of_mem_dominantChamber P.flip b.flip ⟨v, (hv _).trans hlin⟩ hδy hy
  exact ⟨heq.symm, by rw [← heq] at hlin; exact hlin⟩

/-- **The translation part of a norm is invariant modulo coroots.** If `σ` acts on the translation
parts modulo the coroot lattice as the automorphism `δ`, and a twisted norm of some `w` with an
admissible exponent is the translation by `x`, then `δ` fixes the class of `x` in `N ⧸ ℤΦ^∨`. -/
theorem _root_.MonoidHom.IsNormTranslation.coweightEquiv_symm_sub_mem_corootSpan {δ : P.Aut}
    (hσ : ∀ f, (σ f).val 0 - δ.coweightEquiv.symm (f.val 0) ∈ P.corootSpan ℤ)
    (h : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x) :
    δ.coweightEquiv.symm x - x ∈ P.corootSpan ℤ := by
  -- `w` conjugates `σ t` to `t` for the translation `t` by `x`, so both have the same class.
  have hq := (σ.semiconjBy_twistedNorm h.isPeriodicPt.eq).map P.extendedAffineWeylGroupToQuotient
  rw [twistedNorm_eq_cocharacterTranslation h, semiconjBy_iff_eq,
    extendedAffineWeylGroupToQuotient_apply, extendedAffineWeylGroupToQuotient_apply,
    Multiplicative.ofAdd.injective.eq_iff, Submodule.Quotient.eq, Submodule.mem_comap] at hq
  simpa using sub_mem hq (hσ (P.cocharacterTranslation (.ofAdd x)))

variable (w) in
/-- If `σ` is conjugation by the automorphism `δ`, the Newton point of `σ w` is the image under `δ`
of that of `w`. -/
theorem newtonPoint_map_eq_baseChange_coweightEquiv_symm {δ : P.Aut}
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f) :
    P.extendedAffineWeylGroup.subtype.newtonPoint σ (σ w) =
      (δ.coweightEquiv.symm : N →ₗ[ℤ] N).baseChange ℚ
        (P.extendedAffineWeylGroup.subtype.newtonPoint σ w) := by
  have hinj : Injective σ := by
    rw [funext hσ]
    exact MulEquiv.injective _
  refine MonoidHom.newtonPoint_map_of_injective _ σ w hinj (fun _ ↦ rfl) fun g y ↦ ?_
  rw [Subgroup.subtype_apply, Subgroup.subtype_apply, hσ,
    conjExtendedAffineWeylGroup_apply_coweightEquiv_symm]

variable [Module.Free ℤ N] [Module.Finite ℤ N]

/-- If the `n`-th twisted norm of `w` is the translation by `x`, the root `αⱼ` takes the value
`αⱼ(x) / n` on the Newton point of `w`. -/
theorem root'_newtonPoint (h : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x)
    (j : ι) :
    (P.baseChange ℚ).root' j (P.extendedAffineWeylGroup.subtype.newtonPoint σ w) =
      P.root' j x / n := by
  rw [h.newtonPoint_eq, baseChange_root'_tmul, eq_intCast, div_eq_inv_mul]

/-- If a twisted norm of `w` is the translation by `x`, the root `αⱼ` is nonnegative on the Newton
point of `w` exactly when it is nonnegative on `x`. -/
theorem root'_newtonPoint_nonneg_iff
    (h : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x) {j : ι} :
    0 ≤ (P.baseChange ℚ).root' j (P.extendedAffineWeylGroup.subtype.newtonPoint σ w) ↔
      0 ≤ P.root' j x := by
  have hn : (0 : ℚ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.ne_zero)
  rw [root'_newtonPoint h, le_div_iff₀ hn, zero_mul, Int.cast_nonneg_iff]

/-- **The root functionals `αⱼ` and `(w δ)⁻¹ αⱼ` agree on the Newton point of `w`**, if `σ` is
conjugation by the automorphism `δ` and `w` acts on the roots through its finite part. So `w δ`
permutes the roots which vanish on the Newton point, and those which are positive on it. -/
theorem root'_indexEquiv_symm_newtonPoint {δ : P.Aut}
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f) (j : ι) :
    (P.baseChange ℚ).root' ((P.extendedAffineWeylGroupToWeylGroup w * δ : P.Aut).indexEquiv.symm j)
        (P.extendedAffineWeylGroup.subtype.newtonPoint σ w) =
      (P.baseChange ℚ).root' j (P.extendedAffineWeylGroup.subtype.newtonPoint σ w) := by
  by_cases hw : ∃ n x, P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x
  · obtain ⟨n, x, h⟩ := hw
    -- The Newton point of `σ w` is the image under `δ` of that of `w`, and `w` carries it back.
    have hw := MonoidHom.baseChange_linear_newtonPoint_map P.extendedAffineWeylGroup.subtype
      h.mem_periodicPts
    rw [newtonPoint_map_eq_baseChange_coweightEquiv_symm w hσ, Subgroup.subtype_apply,
      ← coweightEquiv_symm_extendedAffineWeylGroupToWeylGroup] at hw
    conv_rhs => rw [← hw, Equiv.root'_baseChange_coweightEquiv_symm_apply,
      Equiv.root'_baseChange_coweightEquiv_symm_apply]
    simp
  · rw [MonoidHom.newtonPoint_of_not_exists hw, map_zero, map_zero]

end Root

/-! ### The dominant Newton point -/

namespace Base

variable [Finite ι] [P.flip.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] (b : P.Base)
  (σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup)

/-- **The dominant Newton point** of an element `w` of the Iwahori–Weyl group `N ⋊ W`, for an
endomorphism `σ`: the dominant element of the Weyl orbit of the Newton point of `w` in `ℚ ⊗ N`. -/
noncomputable def dominantNewtonPoint (w : P.extendedAffineWeylGroup) : ℚ ⊗[ℤ] N :=
  (P.flip.baseChange ℚ).dominantRepresentative (b.flip.baseChange ℚ)
    (P.extendedAffineWeylGroup.subtype.newtonPoint σ w)

/-- The dominant Newton point is the dominant representative of the Newton point. -/
theorem dominantNewtonPoint_def (w : P.extendedAffineWeylGroup) :
    b.dominantNewtonPoint σ w =
      (P.flip.baseChange ℚ).dominantRepresentative (b.flip.baseChange ℚ)
        (P.extendedAffineWeylGroup.subtype.newtonPoint σ w) :=
  (rfl)

/-- The dominant Newton point is dominant. -/
theorem dominantNewtonPoint_mem_dominantChamber (w : P.extendedAffineWeylGroup) :
    b.dominantNewtonPoint σ w ∈ dominantChamber (P.flip.baseChange ℚ) (b.flip.baseChange ℚ) :=
  dominantRepresentative_mem_dominantChamber _ _ _

variable {σ} {w : P.extendedAffineWeylGroup}

/-- If the Newton point of `w` is `a ⊗ x` with `a ≥ 0`, the dominant Newton point is `a ⊗ x⁺`, where
`x⁺` is the dominant element of the Weyl orbit of `x`. -/
private theorem dominantNewtonPoint_eq_tmul_of_newtonPoint_eq {a : ℚ} {x : N} (ha : 0 ≤ a)
    (h : P.extendedAffineWeylGroup.subtype.newtonPoint σ w = a ⊗ₜ x) :
    b.dominantNewtonPoint σ w = a ⊗ₜ P.flip.dominantRepresentative b.flip x := by
  rw [dominantNewtonPoint_def, h, dominantRepresentative_baseChange_tmul _ _ ha]

/-- **The dominant Newton point is `x⁺ / n`** when `n ≠ 0`, `σⁿ w = w` and the `n`-th twisted norm
of `w` is the translation by `x`, where `x⁺` is the dominant element of the Weyl orbit of `x`. -/
theorem dominantNewtonPoint_eq_tmul {n : ℕ} {x : N}
    (h : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x) :
    b.dominantNewtonPoint σ w = (n : ℚ)⁻¹ ⊗ₜ P.flip.dominantRepresentative b.flip x :=
  b.dominantNewtonPoint_eq_tmul_of_newtonPoint_eq (by simp) h.newtonPoint_eq

/-- Let `n` be an admissible exponent for both `v` and `w`: `n ≠ 0`, `σⁿ` fixes `v` and `w`, and
their `n`-th twisted norms are the translations by some `x` and `y`. The dominant Newton points of
`v` and `w` agree exactly when the Weyl orbits of `x` and `y` have the same dominant element. -/
theorem dominantNewtonPoint_eq_dominantNewtonPoint_iff {v : P.extendedAffineWeylGroup} {n : ℕ}
    {x y : N} (hv : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ v n x)
    (hw : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n y) :
    b.dominantNewtonPoint σ v = b.dominantNewtonPoint σ w ↔
      P.flip.dominantRepresentative b.flip x = P.flip.dominantRepresentative b.flip y := by
  rw [b.dominantNewtonPoint_eq_tmul hv, b.dominantNewtonPoint_eq_tmul hw]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne_zero
  have h1 (z : N) : (1 : ℚ) ⊗ₜ[ℤ] z = (n : ℚ) • (n : ℚ)⁻¹ ⊗ₜ z := by
    rw [smul_tmul', smul_eq_mul, mul_inv_cancel₀ hn]
  refine P.flip.tensorProduct_mk_injective ℚ ?_
  rw [TensorProduct.mk_apply, TensorProduct.mk_apply, h1, h, ← h1]

/-- Let `n` be an admissible exponent for both `v` and `w`, so that their `n`-th twisted norms are
the translations by some `x` and `y`. The dominant Newton point of `v` is below that of `w` in the
rational cone of the simple coroots exactly when the dominant element of the Weyl orbit of `x` is
below that of `y` in rational dominance. -/
theorem rootConeLE_dominantNewtonPoint_iff {v : P.extendedAffineWeylGroup}
    {n : ℕ} {x y : N}
    (hv : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ v n x)
    (hw : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n y) :
    (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) (b.dominantNewtonPoint σ v)
        (b.dominantNewtonPoint σ w) ↔
      b.flip.RatLE (P.flip.dominantRepresentative b.flip x)
        (P.flip.dominantRepresentative b.flip y) := by
  have hn : (0 : ℚ) < (n : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv.ne_zero))
  have h (z : N) : (n : ℚ)⁻¹ ⊗ₜ[ℤ] z = (n : ℚ)⁻¹ • 1 ⊗ₜ z := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  rw [b.dominantNewtonPoint_eq_tmul hv, b.dominantNewtonPoint_eq_tmul hw, h, h,
    rootConeLE_smul_iff _ _ hn, rootConeLE_baseChange_one_tmul_iff]

/-- An element without admissible exponent has dominant Newton point `0`. -/
theorem dominantNewtonPoint_of_not_exists
    (h : ¬ ∃ n x, P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x) :
    b.dominantNewtonPoint σ w = 0 := by
  rw [dominantNewtonPoint_def, MonoidHom.newtonPoint_of_not_exists h, dominantRepresentative_zero]

variable (σ) in
/-- The dominant Newton point of `1` is `0`. -/
@[simp]
theorem dominantNewtonPoint_one : b.dominantNewtonPoint σ 1 = 0 := by
  rw [dominantNewtonPoint_def, MonoidHom.newtonPoint_one, dominantRepresentative_zero]

/-- The dominant Newton point of the translation by `x`, if `σ` fixes it, is the dominant element
of the Weyl orbit of `x`. -/
theorem dominantNewtonPoint_of_eq_constVAdd {x : N} (hσ : σ w = w)
    (hx : w.val = AffineEquiv.constVAdd ℤ N x) :
    b.dominantNewtonPoint σ w = 1 ⊗ₜ P.flip.dominantRepresentative b.flip x :=
  b.dominantNewtonPoint_eq_tmul_of_newtonPoint_eq zero_le_one
    (MonoidHom.newtonPoint_of_eq_constVAdd hσ hx)

variable (w) in
/-- **The dominant Newton point is invariant under `σ`-conjugation** `w ↦ g w σ(g)⁻¹` by an element
`g` periodic under `σ`. -/
theorem dominantNewtonPoint_mul_mul_inv {g : P.extendedAffineWeylGroup} (hg : g ∈ periodicPts σ) :
    b.dominantNewtonPoint σ (g * w * (σ g)⁻¹) = b.dominantNewtonPoint σ w := by
  have hcov := MonoidHom.newtonPoint_mul_mul_inv P.extendedAffineWeylGroup.subtype w hg
  obtain ⟨v, hv⟩ := P.exists_flip_weylGroup_smul_eq_of_mem_closure_range_coreflection
    (P.mem_extendedAffineWeylGroup_iff.mp g.property).1
  by_cases hw : ∃ n x, P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x
  · obtain ⟨n, x, h⟩ := hw
    rw [h.newtonPoint_eq, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
      Subgroup.subtype_apply, ← hv] at hcov
    rw [b.dominantNewtonPoint_eq_tmul_of_newtonPoint_eq (by simp) hcov,
      dominantRepresentative_weylGroup_smul, b.dominantNewtonPoint_eq_tmul h]
  · rw [dominantNewtonPoint_def, hcov, dominantNewtonPoint_def,
      MonoidHom.newtonPoint_of_not_exists hw, map_zero]

/-- **Reductions preserve the dominant Newton point**, if the elements `s k` are periodic under
`σ`. -/
theorem dominantNewtonPoint_eq_of_twistedReduces {κ : Type*} {s : κ → P.extendedAffineWeylGroup}
    {ℓ : P.extendedAffineWeylGroup → ℕ} (hs : ∀ k, s k ∈ periodicPts σ)
    {v : P.extendedAffineWeylGroup} (h : σ.TwistedReduces ℓ s w v) :
    b.dominantNewtonPoint σ v = b.dominantNewtonPoint σ w := by
  rw [MonoidHom.twistedReduces_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨k, rfl, -⟩ := MonoidHom.twistedReductionStep_iff.mp hstep
    exact (b.dominantNewtonPoint_mul_mul_inv _ (hs k)).trans ih

/-- The elements `σ w` and `w` have the same dominant Newton point, for `w` periodic under `σ`. -/
theorem dominantNewtonPoint_map (hw : w ∈ periodicPts σ) :
    b.dominantNewtonPoint σ (σ w) = b.dominantNewtonPoint σ w := by
  rw [← b.dominantNewtonPoint_mul_mul_inv (σ w) hw, mul_inv_cancel_right]

/-- **The dominant Newton point of a `σ`-conjugacy class** of the Iwahori–Weyl group, for an
endomorphism `σ` under which every element is periodic. -/
noncomputable def twistedConjClassesNewtonPoint (hσ : ∀ g, g ∈ periodicPts σ) :
    σ.TwistedConjClasses → ℚ ⊗[ℤ] N :=
  MonoidHom.TwistedConjClasses.lift (b.dominantNewtonPoint σ) fun g w ↦
    b.dominantNewtonPoint_mul_mul_inv w (hσ g)

/-- The dominant Newton point of the class of `w` is that of `w`. -/
@[simp]
theorem twistedConjClassesNewtonPoint_mk (hσ : ∀ g, g ∈ periodicPts σ)
    (w : P.extendedAffineWeylGroup) :
    b.twistedConjClassesNewtonPoint hσ (MonoidHom.TwistedConjClasses.mk σ w) =
      b.dominantNewtonPoint σ w :=
  MonoidHom.TwistedConjClasses.lift_mk _ _ w

end Base

/-! ### The Kottwitz class -/

section Kottwitz

variable {Γ : Type*} [Monoid Γ] (μ : Γ →* P.Aut)

variable (P) in
/-- **The Kottwitz homomorphism of the Iwahori–Weyl group** `N ⋊ W`: the class of the translation
part in the coinvariants `(N ⧸ ℤΦ^∨)_Γ` of the algebraic fundamental group. On the translation by
`x` it is the integral Hodge invariant `x^♯`. -/
noncomputable def extendedAffineWeylGroupToCoinvariants :
    P.extendedAffineWeylGroup →*
      Multiplicative (Coinvariants (P.fundamentalGroupRepresentation μ)) :=
  (Coinvariants.mk (P.fundamentalGroupRepresentation μ) ∘ₗ
    Submodule.mapQ _ (P.corootSpan ℤ) P.coweightLattice.subtype
      le_rfl).toAddMonoidHom.toMultiplicative.comp P.extendedAffineWeylGroupToQuotient

/-- The Kottwitz homomorphism is the integral Hodge invariant of the translation part. -/
@[simp]
theorem extendedAffineWeylGroupToCoinvariants_apply (f : P.extendedAffineWeylGroup) :
    P.extendedAffineWeylGroupToCoinvariants μ f = .ofAdd (P.hodgeSharp μ (f.val 0)) := by
  simp [extendedAffineWeylGroupToCoinvariants, hodgeSharp_apply]

/-- The Kottwitz homomorphism is surjective: every coinvariant class is the Kottwitz class of an
element of `N ⋊ W`. -/
theorem extendedAffineWeylGroupToCoinvariants_surjective :
    Surjective (P.extendedAffineWeylGroupToCoinvariants μ) := fun c ↦ by
  obtain ⟨x, hx⟩ := P.hodgeSharp_surjective μ c.toAdd
  exact ⟨⟨AffineEquiv.constVAdd ℤ N x, by simp⟩, by simp [hx]⟩

/-- The Kottwitz homomorphism is trivial on the affine Weyl group `ℤΦ^∨ ⋊ W`. -/
theorem affineWeylGroup_subgroupOf_le_ker_extendedAffineWeylGroupToCoinvariants :
    P.affineWeylGroup.subgroupOf P.extendedAffineWeylGroup ≤
      (P.extendedAffineWeylGroupToCoinvariants μ).ker := by
  rw [← ker_extendedAffineWeylGroupToQuotient, extendedAffineWeylGroupToCoinvariants,
    ← MonoidHom.comap_ker]
  exact MonoidHom.ker_le_comap _ _

/-- The Kottwitz homomorphism is invariant under the action of each `γ : Γ`. As a `simp` lemma it
applies before the homomorphism and the action are unfolded. -/
@[simp↓]
theorem extendedAffineWeylGroupToCoinvariants_conj (γ : Γ) (f : P.extendedAffineWeylGroup) :
    P.extendedAffineWeylGroupToCoinvariants μ (P.conjExtendedAffineWeylGroup (μ γ) f) =
      P.extendedAffineWeylGroupToCoinvariants μ f := by
  rw [extendedAffineWeylGroupToCoinvariants_apply, conjExtendedAffineWeylGroup_apply_zero,
    ← dualGaloisRepresentation_apply_eq_coweightEquiv_symm, hodgeSharp_dualGaloisRepresentation,
    extendedAffineWeylGroupToCoinvariants_apply]

variable {μ} {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}

/-- The Kottwitz homomorphism is invariant under every endomorphism `σ` which acts on the
translation parts modulo the coroot lattice as an element `γ` of `Γ`, such as the action of
Frobenius for an inner form
(`RootPairing.IsInnerFrobenius.map_apply_zero_sub_mem_corootSpan`). -/
theorem extendedAffineWeylGroupToCoinvariants_map_of_sub_mem {γ : Γ} {f : P.extendedAffineWeylGroup}
    (hσ : (σ f).val 0 - (μ γ).coweightEquiv.symm (f.val 0) ∈ P.corootSpan ℤ) :
    P.extendedAffineWeylGroupToCoinvariants μ (σ f) =
      P.extendedAffineWeylGroupToCoinvariants μ f := by
  have h : P.hodgeSharp μ ((σ f).val 0 - (μ γ).coweightEquiv.symm (f.val 0)) = 0 := by
    rw [← LinearMap.mem_ker, ker_hodgeSharp]
    exact Submodule.mem_sup_left hσ
  rw [← extendedAffineWeylGroupToCoinvariants_conj μ γ f,
    extendedAffineWeylGroupToCoinvariants_apply, extendedAffineWeylGroupToCoinvariants_apply,
    conjExtendedAffineWeylGroup_apply_zero, sub_eq_zero.mp ((map_sub _ _ _).symm.trans h)]

variable (hσ : ∀ f, P.extendedAffineWeylGroupToCoinvariants μ (σ f) =
    P.extendedAffineWeylGroupToCoinvariants μ f)

/-- **The Kottwitz class of a `σ`-conjugacy class** of the Iwahori–Weyl group, for an endomorphism
`σ` which leaves the Kottwitz homomorphism invariant, such as the action of an element of `Γ`
(`RootPairing.extendedAffineWeylGroupToCoinvariants_conj`). -/
noncomputable def twistedConjClassesToCoinvariants :
    σ.TwistedConjClasses → Coinvariants (P.fundamentalGroupRepresentation μ) :=
  MonoidHom.TwistedConjClasses.lift
    (fun f ↦ (P.extendedAffineWeylGroupToCoinvariants μ f).toAdd) fun g f ↦ congrArg _ <| by
      rw [map_mul, map_mul, map_inv, hσ, mul_inv_cancel_comm]

/-- The Kottwitz class of the class of `f` is the integral Hodge invariant of its translation
part. -/
@[simp]
theorem twistedConjClassesToCoinvariants_mk (f : P.extendedAffineWeylGroup) :
    twistedConjClassesToCoinvariants hσ (MonoidHom.TwistedConjClasses.mk σ f) =
      P.hodgeSharp μ (f.val 0) :=
  (MonoidHom.TwistedConjClasses.lift_mk _ _ f).trans <| by simp

/-- Every coinvariant class is the Kottwitz class of a `σ`-conjugacy class. -/
theorem twistedConjClassesToCoinvariants_surjective :
    Surjective (twistedConjClassesToCoinvariants hσ) := fun c ↦ by
  obtain ⟨f, hf⟩ := P.extendedAffineWeylGroupToCoinvariants_surjective μ (.ofAdd c)
  exact ⟨.mk σ f, by simpa using hf⟩

/-! ### Compatibility of the two invariants -/

namespace Base

variable [Finite ι] [P.flip.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] (b : P.Base)
include hσ

/-- **Compatibility of the Newton point and the Kottwitz class.** Let the Kottwitz homomorphism be
invariant under `σ`. If `σⁿ w = w` for some `n ≠ 0` for which the `n`-th twisted norm of `w` is a
translation, the dominant Newton point and the Kottwitz class of `w` have the same image in
`ℚ ⊗ (N ⧸ ℤΦ^∨)_Γ`. -/
theorem baseChange_hodgeSharp_dominantNewtonPoint {w : P.extendedAffineWeylGroup}
    (hw : ∃ n x, P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x) :
    (P.hodgeSharp μ).baseChange ℚ (b.dominantNewtonPoint σ w) =
      1 ⊗ₜ P.hodgeSharp μ (w.val 0) := by
  obtain ⟨n, x, h⟩ := hw
  have hcompat := h.baseChange_newtonPoint (P.hodgeSharp μ)
    (P.extendedAffineWeylGroupToCoinvariants μ) hσ fun g ↦ by
      rw [extendedAffineWeylGroupToCoinvariants_apply, toAdd_ofAdd, Subgroup.subtype_apply]
  rw [h.newtonPoint_eq, LinearMap.baseChange_tmul] at hcompat
  rw [b.dominantNewtonPoint_eq_tmul h, LinearMap.baseChange_tmul,
    hodgeSharp_dominantRepresentative, hcompat, extendedAffineWeylGroupToCoinvariants_apply,
    toAdd_ofAdd]

/-- Let the Kottwitz homomorphism be invariant under `σ`, and let `σⁿ w = w` for some `n ≠ 0` for
which the `n`-th twisted norm of `w` is a translation. The Kottwitz class of `w` is torsion exactly
when the dominant Newton point of `w` has image `0` in `ℚ ⊗ (N ⧸ ℤΦ^∨)_Γ`. In particular it is
torsion when the Newton point is `0`. -/
theorem isOfFinAddOrder_hodgeSharp_iff_dominantNewtonPoint {w : P.extendedAffineWeylGroup}
    (hw : ∃ n x, P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x) :
    IsOfFinAddOrder (P.hodgeSharp μ (w.val 0)) ↔
      (P.hodgeSharp μ).baseChange ℚ (b.dominantNewtonPoint σ w) = 0 := by
  rw [b.baseChange_hodgeSharp_dominantNewtonPoint hσ hw,
    TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder]

/-- **Compatibility of the two invariants of a `σ`-conjugacy class**: they have the same image in
`ℚ ⊗ (N ⧸ ℤΦ^∨)_Γ`, if the Kottwitz homomorphism is invariant under `σ` and every element of `N ⋊ W`
is periodic under `σ`. -/
theorem baseChange_hodgeSharp_twistedConjClassesNewtonPoint (hp : ∀ g, g ∈ periodicPts σ)
    (c : σ.TwistedConjClasses) :
    (P.hodgeSharp μ).baseChange ℚ (b.twistedConjClassesNewtonPoint hp c) =
      1 ⊗ₜ twistedConjClassesToCoinvariants hσ c := by
  have : P.IsReduced := P.flip.flip_isReduced
  have := P.finite_weylGroup_of_isCrystallographic
  obtain ⟨w, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective σ c
  rw [twistedConjClassesNewtonPoint_mk, twistedConjClassesToCoinvariants_mk,
    b.baseChange_hodgeSharp_dominantNewtonPoint hσ (exists_isNormTranslation (hp w))]

/-- **The two invariants of a `σ`-conjugacy class** of the Iwahori–Weyl group: the pair of its
dominant Newton point and its Kottwitz class. Here every element of `N ⋊ W` is periodic under `σ`,
and the Kottwitz homomorphism is invariant under `σ`. -/
noncomputable def twistedConjClassesInvariants (hp : ∀ g, g ∈ periodicPts σ)
    (c : σ.TwistedConjClasses) :
    (ℚ ⊗[ℤ] N) × Coinvariants (P.fundamentalGroupRepresentation μ) :=
  (b.twistedConjClassesNewtonPoint hp c, twistedConjClassesToCoinvariants hσ c)

/-- The first invariant is the dominant Newton point. -/
@[simp]
theorem fst_twistedConjClassesInvariants (hp : ∀ g, g ∈ periodicPts σ)
    (c : σ.TwistedConjClasses) :
    (b.twistedConjClassesInvariants hσ hp c).1 = b.twistedConjClassesNewtonPoint hp c :=
  (rfl)

/-- The second invariant is the Kottwitz class. -/
@[simp]
theorem snd_twistedConjClassesInvariants (hp : ∀ g, g ∈ periodicPts σ)
    (c : σ.TwistedConjClasses) :
    (b.twistedConjClassesInvariants hσ hp c).2 = twistedConjClassesToCoinvariants hσ c :=
  (rfl)

/-- The invariants of the class of `w` are the dominant Newton point of `w` and the class of the
translation part of `w`. -/
@[simp]
theorem twistedConjClassesInvariants_mk (hp : ∀ g, g ∈ periodicPts σ)
    (w : P.extendedAffineWeylGroup) :
    b.twistedConjClassesInvariants hσ hp (MonoidHom.TwistedConjClasses.mk σ w) =
      (b.dominantNewtonPoint σ w, P.hodgeSharp μ (w.val 0)) :=
  Prod.ext (by simp) (by simp)

end Base

end Kottwitz

section KottwitzNormal

variable {Γ : Type*} [Group Γ] (P) (μ : Γ →* P.Aut) (I : Subgroup Γ) [I.Normal]

/-- **The Kottwitz homomorphism of `N ⋊ W` is equivariant**: with values in the coinvariants of a
normal subgroup `I` of `Γ`, it intertwines the action of `Γ` on `N ⋊ W` by conjugation with the
action on `(N ⧸ ℤΦ^∨)_I`. -/
theorem fundamentalGroupCoinvariantsRepresentation_extendedAffineWeylGroupToCoinvariants (γ : Γ)
    (f : P.extendedAffineWeylGroup) :
    P.fundamentalGroupCoinvariantsRepresentation μ I γ
        (P.extendedAffineWeylGroupToCoinvariants (μ.comp I.subtype) f).toAdd =
      (P.extendedAffineWeylGroupToCoinvariants (μ.comp I.subtype)
        (P.conjExtendedAffineWeylGroup (μ γ) f)).toAdd := by
  rw [extendedAffineWeylGroupToCoinvariants_apply, extendedAffineWeylGroupToCoinvariants_apply,
    toAdd_ofAdd, toAdd_ofAdd, fundamentalGroupCoinvariantsRepresentation_hodgeSharp,
    conjExtendedAffineWeylGroup_apply_zero, dualGaloisRepresentation_apply_eq_coweightEquiv_symm]

end KottwitzNormal

/-! ### The average of the Kottwitz class -/

namespace Base

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ]
  {μ : Γ →* P.Aut} {φ : Γ} {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}
  {w : P.extendedAffineWeylGroup} [Finite ι] [P.flip.IsReduced] [Module.Free ℤ M]
  [Module.Finite ℤ M] (b : P.Base)
  (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ))
  (hσ : ∀ f, (σ f).val 0 - (μ φ).coweightEquiv.symm (f.val 0) ∈ P.corootSpan ℤ)
  (hw : ∃ n x, P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x)
include hφ hσ hw

/-- **The image of the dominant Newton point in `ℚ ⊗ (N ⧸ ℤΦ^∨)` is the average of the Kottwitz
class.** Here the compact group `Γ` acts smoothly on `N ⧸ ℤΦ^∨`, through the powers of `φ`, and `σ`
acts as `φ` on the translation parts modulo the coroot lattice. Moreover, `σⁿ w = w` for some
`n ≠ 0` for which the `n`-th twisted norm of `w` is a translation. For the rational Hodge invariant
this is `RootPairing.Base.baseChange_mkQ_hodgeDiamond`. -/
theorem baseChange_mkQ_dominantNewtonPoint [IsSmooth (P.fundamentalGroupRepresentation μ)] :
    (P.corootSpan ℤ).mkQ.baseChange ℚ (b.dominantNewtonPoint σ w) =
      (P.fundamentalGroupRepresentation μ).coinvariantsAverage
        (TauCeti.hasUnitProOrder_of_algebra ℚ) (P.hodgeSharp μ (w.val 0)) := by
  obtain ⟨n, x, h⟩ := hw
  -- The class of `x` modulo coroots is fixed by `φ`, so by `Γ`, and it is its own average.
  have hinv (γ : Γ) : P.fundamentalGroupRepresentation μ γ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk x := by
    have hφx : P.fundamentalGroupRepresentation μ φ (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk x := by
      rw [fundamentalGroupRepresentation_mk, dualGaloisRepresentation_apply_eq_coweightEquiv_symm,
        Submodule.Quotient.eq]
      exact h.coweightEquiv_symm_sub_mem_corootSpan hσ
    rw [← MonoidHom.id_comp μ, fundamentalGroupRepresentation_comp, MonoidHom.comp_apply,
      ← mem_stabilizer] at hφx ⊢
    exact Subgroup.zpowers_le.mpr hφx (hφ γ)
  have havg : (P.fundamentalGroupRepresentation μ).coinvariantsAverage
      (TauCeti.hasUnitProOrder_of_algebra ℚ) (P.hodgeSharp μ x) =
      (1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk x : N ⧸ P.corootSpan ℤ) := by
    rw [hodgeSharp_apply, coinvariantsAverage_mk]
    exact smoothAverage_apply_of_mem_invariants _ _ <| (mem_invariants _ _).mpr fun γ ↦ by
      rw [baseChange_apply, LinearMap.baseChange_tmul, hinv]
  -- Average the identity between the images in `ℚ ⊗ (N ⧸ ℤΦ^∨)_Γ`.
  have hκ := b.baseChange_hodgeSharp_dominantNewtonPoint
    (fun f ↦ extendedAffineWeylGroupToCoinvariants_map_of_sub_mem (hσ f)) ⟨n, x, h⟩
  rw [b.dominantNewtonPoint_eq_tmul h, LinearMap.baseChange_tmul,
    hodgeSharp_dominantRepresentative] at hκ
  replace hκ := smul_coinvariantsAverage_eq_of_tmul_eq _ (TauCeti.hasUnitProOrder_of_algebra ℚ) hκ
  rw [havg, one_smul, smul_tmul', smul_eq_mul, mul_one] at hκ
  rw [dominantNewtonPoint_def, baseChange_mkQ_corootSpan_dominantRepresentative, h.newtonPoint_eq,
    LinearMap.baseChange_tmul, Submodule.mkQ_apply, hκ]

variable [IsSmooth (P.dualGaloisRepresentation μ)] {x : N}

/-- **The difference between the rational Hodge invariant `x^◇` and the dominant Newton point of
`w` lies in the rational span of the coroots** exactly when the Kottwitz class of `w` is `x^♯` up to
torsion. The assumptions are those of `RootPairing.Base.baseChange_mkQ_dominantNewtonPoint`, with
`Γ` acting smoothly on `N`: it acts through the powers of `φ`, `σ` acts as `φ` on the translation
parts modulo the coroot lattice, and `σⁿ w = w` for some `n ≠ 0` for which the `n`-th twisted norm
of `w` is a translation. -/
theorem hodgeDiamond_sub_dominantNewtonPoint_mem_rootSpan_iff :
    b.hodgeDiamond μ x - b.dominantNewtonPoint σ w ∈ (P.flip.baseChange ℚ).rootSpan ℚ ↔
      IsOfFinAddOrder (P.hodgeSharp μ x - P.hodgeSharp μ (w.val 0)) := by
  rw [← coinvariantsAverage_eq_zero_iff _ (TauCeti.hasUnitProOrder_of_algebra (A := ℚ) ℚ), map_sub,
    ← b.baseChange_mkQ_hodgeDiamond, ← b.baseChange_mkQ_dominantNewtonPoint hφ hσ hw, sub_eq_zero,
    ← rootSpan_flip, baseChange_mkQ_rootSpan_eq_iff, Submodule.Quotient.eq]

/-- **The Newton point of a basic element.** Let `Γ` act through the powers of `φ`, let `σ` act as
`φ` on the translation parts modulo the coroot lattice, and suppose that `σⁿ w = w` for some `n ≠ 0`
for which the `n`-th twisted norm of `w` is a translation. Suppose that all roots vanish on the
dominant Newton point of `w`, and that the Kottwitz class of `w` is `x^♯` up to torsion. Then the
dominant Newton point of `w` is the central component of the rational Hodge invariant `x^◇`, for the
decomposition of `ℚ ⊗ N` into the span of the coroots and the vectors on which all roots vanish. -/
theorem dominantNewtonPoint_eq_sub_rootSpanProj
    (hx : IsOfFinAddOrder (P.hodgeSharp μ x - P.hodgeSharp μ (w.val 0)))
    (hb : b.dominantNewtonPoint σ w ∈ (P.flip.baseChange ℚ).corootKer) :
    b.dominantNewtonPoint σ w =
      b.hodgeDiamond μ x - (P.flip.baseChange ℚ).rootSpanProj (b.hodgeDiamond μ x) := by
  have h := (b.hodgeDiamond_sub_dominantNewtonPoint_mem_rootSpan_iff hφ hσ hw).mpr hx
  rw [((P.flip.baseChange ℚ).rootSpanProj_eq_iff (y := ⟨_, h⟩)).mpr (by rwa [sub_sub_cancel]),
    sub_sub_cancel]

end Base

/-! ### The action of Frobenius -/

section Frobenius

variable {Γ : Type*} [Monoid Γ] {μ : Γ →* P.Aut} {γ : Γ}
  {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}

/-- **The Newton point is equivariant for Frobenius.** If `σ` is the action on `N ⋊ W` of `γ : Γ`,
the Newton point of `σ w` is the image under `γ` of that of `w`. -/
theorem newtonPoint_map_of_eq_conjExtendedAffineWeylGroup
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup (μ γ) f) (w : P.extendedAffineWeylGroup) :
    P.extendedAffineWeylGroup.subtype.newtonPoint σ (σ w) =
      (P.dualGaloisRepresentation μ γ).baseChange ℚ
        (P.extendedAffineWeylGroup.subtype.newtonPoint σ w) := by
  have he : (μ γ).coweightEquiv.symm.toLinearMap = P.dualGaloisRepresentation μ γ :=
    LinearMap.ext fun x ↦ (P.dualGaloisRepresentation_apply_eq_coweightEquiv_symm μ γ x).symm
  rw [newtonPoint_map_eq_baseChange_coweightEquiv_symm w hσ, he]

/-- **The dominant Newton point is fixed by Frobenius.** Let `σ` be the action on `N ⋊ W` of
`γ : Γ`, which preserves the base `b`. The dominant Newton point of each `w : N ⋊ W` is fixed
by `γ`. -/
theorem Base.baseChange_dualGaloisRepresentation_dominantNewtonPoint [Finite ι] [P.flip.IsReduced]
    [Module.Free ℤ M] [Module.Finite ℤ M] (b : P.Base)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup (μ γ) f) (hb : μ γ ∈ b.basedAut)
    (w : P.extendedAffineWeylGroup) :
    (P.dualGaloisRepresentation μ γ).baseChange ℚ (b.dominantNewtonPoint σ w) =
      b.dominantNewtonPoint σ w := by
  by_cases hw : ∃ n x, P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x
  · obtain ⟨n, x, h⟩ := hw
    have hν := newtonPoint_map_of_eq_conjExtendedAffineWeylGroup hσ w
    rw [h.newtonPoint_eq, LinearMap.baseChange_tmul, dualGaloisRepresentation_apply,
      dualGaloisAction_apply] at hν
    refine Eq.trans ?_ (b.dominantNewtonPoint_map h.mem_periodicPts)
    rw [b.dominantNewtonPoint_eq_tmul_of_newtonPoint_eq (by simp) hν,
      dominantRepresentative_smul_of_mem_basedAut _ _ (autFlip_mem_basedAut_flip_iff.mpr hb),
      b.dominantNewtonPoint_eq_tmul h, LinearMap.baseChange_tmul, dualGaloisRepresentation_apply,
      dualGaloisAction_apply]
  · rw [b.dominantNewtonPoint_of_not_exists hw, map_zero]

/-- **The dominant Newton point is fixed by `Γ`**, if `Γ` acts through the powers of `φ`, and `σ` is
the action on `N ⋊ W` of `φ`, which preserves the base. -/
theorem Base.dominantNewtonPoint_mem_invariants {Γ : Type*} [Group Γ] {μ : Γ →* P.Aut} {φ : Γ}
    [Finite ι] [P.flip.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] {b : P.Base}
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) (hb : μ φ ∈ b.basedAut)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup (μ φ) f) (w : P.extendedAffineWeylGroup) :
    b.dominantNewtonPoint σ w ∈ ((P.dualGaloisRepresentation μ).baseChange ℚ).invariants := by
  refine (mem_invariants _ _).mpr fun γ ↦ ?_
  have h := b.baseChange_dualGaloisRepresentation_dominantNewtonPoint hσ hb w
  rw [← baseChange_apply, ← baseChangeHom_dualGaloisAction_smul, dualGaloisAction_apply] at h
  rw [← baseChangeHom_dualGaloisAction_smul, dualGaloisAction_apply]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hφ γ)
  rw [← hk, map_zpow, map_zpow]
  exact MulAction.mem_stabilizer_iff.mp (zpow_mem (MulAction.mem_stabilizer_iff.mpr h) k)

/-- **The dominant Newton point of `w` is at most the rational Hodge invariant `x^◇`** of its
translation part `x = w 0`. Here `σ` is the action on `N ⋊ W` of `φ`, which preserves the base, and
the compact group `Γ` acts smoothly through the powers of `φ`. -/
theorem Base.rootConeLE_dominantNewtonPoint_hodgeDiamond {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] [CompactSpace Γ] {μ : Γ →* P.Aut} {φ : Γ}
    [IsSmooth (P.dualGaloisRepresentation μ)] [Finite ι] [P.flip.IsReduced] [Module.Free ℤ M]
    [Module.Finite ℤ M] {b : P.Base} (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ))
    (hb : μ φ ∈ b.basedAut) (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup (μ φ) f)
    (w : P.extendedAffineWeylGroup) :
    (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) (b.dominantNewtonPoint σ w)
      (b.hodgeDiamond μ (w.val 0)) := by
  have hμ (γ : Γ) : μ γ ∈ b.basedAut := Subgroup.zpowers_le.mpr hb (hφ γ)
  have := P.finite_weylGroup_of_isCrystallographic
  have : Module.Finite ℤ N := .equiv P.flip.toLinearMap.toPerfPair.symm
  obtain ⟨n, y, h⟩ := exists_isNormTranslation (mem_periodicPts_of_eq_conjExtendedAffineWeylGroup
    (P.isOfFinOrder_of_isSmooth μ φ) hσ w)
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne_zero
  -- The twisted norm of `w` is the translation by `y = ∑ Tⁱ (w 0)`, where `T` is `φ` followed by
  -- the linear part of `w`.
  set T := w.val.linear.toLinearMap ∘ₗ (μ φ).coweightEquiv.symm.toLinearMap
  obtain rfl : ∑ i ∈ Finset.range n, (T ^ i) (w.val 0) = y := by
    rw [← twistedNorm_apply_zero (fun f ↦ by
      rw [hσ, conjExtendedAffineWeylGroup_apply_zero, LinearEquiv.coe_toLinearMap]) w n]
    simpa using congr($(h.map_twistedNorm_eq) 0)
  -- The element `u` carries this sum to the dominant chamber.
  obtain ⟨u, hu : u • _ = _⟩ := P.flip.dominantRepresentative_mem_orbit b.flip
    (∑ i ∈ Finset.range n, (T ^ i) (w.val 0))
  obtain ⟨v, hv⟩ := P.exists_flip_weylGroup_smul_eq_of_mem_closure_range_coreflection
    (P.mem_extendedAffineWeylGroup_iff.mp w.property).1
  -- The rational Hodge invariant is invariant under `φ` and under the Weyl group, so under `T`.
  have hT (z : N) : b.hodgeDiamond μ (T z) = b.hodgeDiamond μ z := by
    have hz : T z = v • P.dualGaloisRepresentation μ φ z := by
      simp only [T, hv, dualGaloisRepresentation_apply_eq_coweightEquiv_symm, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
    rw [hz, hodgeDiamond_weylGroup_smul, b.hodgeDiamond_dualGaloisRepresentation hb]
  have hdiam (i : ℕ) : b.hodgeDiamond μ (u • (T ^ i) (w.val 0)) = b.hodgeDiamond μ (w.val 0) := by
    rw [hodgeDiamond_weylGroup_smul]
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', mul_apply_eq_comp, hT, ih]
  have hν : b.dominantNewtonPoint σ w =
      (n : ℚ)⁻¹ • ∑ i ∈ Finset.range n, (1 : ℚ) ⊗ₜ[ℤ] (u • (T ^ i) (w.val 0)) := by
    rw [b.dominantNewtonPoint_eq_tmul h, ← hu, Finset.smul_sum, ← tmul_sum, smul_tmul',
      smul_eq_mul, mul_one]
  have hx : b.hodgeDiamond μ (w.val 0) =
      (n : ℚ)⁻¹ • ∑ i ∈ Finset.range n, b.hodgeDiamond μ (u • (T ^ i) (w.val 0)) := by
    simp [hdiam, ← Nat.cast_smul_eq_nsmul ℚ, hn]
  -- The Newton point is its own `Γ`-average. Compare the averages of the terms with `(w 0)^◇`.
  rw [← smoothAverage_apply_of_mem_invariants _ (TauCeti.hasUnitProOrder_of_algebra ℚ)
    (dominantNewtonPoint_mem_invariants hφ hb hσ _), hν, hx, map_smul, map_sum]
  refine rootConeLE_smul _ _ (by positivity) ?_
  rw [rootConeLE_iff_sub_mem_hull, ← Finset.sum_sub_distrib]
  exact sum_mem fun i _ ↦ (rootConeLE_iff_sub_mem_hull _ _).mp
    (b.rootConeLE_smoothAverage_one_tmul_hodgeDiamond hμ _)

end Frobenius

end RootPairing
