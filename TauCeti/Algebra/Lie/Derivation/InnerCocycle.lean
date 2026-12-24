/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Center

/-!
# Derivations equivariant up to an inner cocycle

Let a monoid `H` act on an associative `R`-algebra `A` by ring automorphisms `a h`. A derivation
`δ` of `A` whose class modulo inner derivations is fixed by `H` satisfies
`a h ∘ δ ∘ (a h)⁻¹ = δ + ad (b h)` for some elements `b h` of `A`. These elements are determined
only up to the center, so the identity does not say how `b (g * h)` is related to `b g` and `b h`.
`TauCeti.derivationLieAlgebra.IsInnerCocycle a δ b` asks in addition that they form a cocycle,
`b (g * h) = b g + a g (b h)`. It is this condition on the actual elements, and not only on the
inner derivations `ad (b h)`, that makes the comparisons of modules twisted by `H` and deformed
along `δ` compose coherently.

The pairs `(δ, b)` are closed under sums and under multiplication by the central elements which `H`
fixes. Replacing `δ` by `δ + ad c` replaces `b h` by `b h + (a h c - c)`
(`IsInnerCocycle.add_innerDerivation`), and a central cocycle can be added to `b`
(`IsInnerCocycle.add_center`).

Such pairs come from deformations (`isInnerCocycle_of_mul_eq`). Let `π : B → A` be a surjective
ring homomorphism, equivariant for actions of `H`, and let `t : B` be central, left-regular and
fixed by `H`; for instance `A = B / t B`. If `z : B` has the property that all commutators
`z * x - x * z` and all differences `z - h • z` are divisible by `t`, then the divided commutator
`δ (π x) = π ((z * x - x * z) / t)` and the divided differences `b h = π ((h • z - z) / t)` form
such a pair.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4, for the
  outer derivations of the completed enveloping algebra at the critical level which are obtained by
  deforming the level.
-/

public section

namespace TauCeti.derivationLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*} [Monoid H] {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- If conjugating the derivation `δ` by a ring automorphism `φ` adds the inner derivation `ad c`,
then `δ` precomposed with `φ⁻¹` is `δ + ad c` followed by `φ⁻¹`. -/
theorem apply_ringEquiv_symm_apply {φ : A ≃+* A} {δ : derivationLieAlgebra R A} {c : A}
    (h : ∀ x, φ ((δ : Module.End R A) x) = (δ : Module.End R A) (φ x) + ⁅c, φ x⁆) (x : A) :
    (δ : Module.End R A) (φ.symm x) =
      φ.symm (((δ + innerDerivation R c : derivationLieAlgebra R A) : Module.End R A) x) := by
  rw [RingEquiv.eq_symm_apply, h]
  simp

/-- For an action `a` of a monoid `H` on `A` by ring automorphisms, `IsInnerCocycle a δ b` says
that conjugating the derivation `δ` by `a h` adds the inner derivation `ad (b h)`, and that the
elements `b h` satisfy the cocycle identity `b (g * h) = b g + a g (b h)`. -/
structure IsInnerCocycle (a : H →* RingAut A) (δ : derivationLieAlgebra R A) (b : H → A) :
    Prop where
  /-- Moving `a h` past `δ` costs a commutator with `b h`. -/
  conj_apply (h : H) (x : A) :
    a h ((δ : Module.End R A) x) = (δ : Module.End R A) (a h x) + ⁅b h, a h x⁆
  /-- The elements `b h` form a cocycle. -/
  apply_mul (g h : H) : b (g * h) = b g + a g (b h)

/-- The correction vanishes identically exactly when the derivation commutes with the action. -/
theorem isInnerCocycle_zero_right_iff {a : H →* RingAut A} {δ : derivationLieAlgebra R A} :
    IsInnerCocycle a δ 0 ↔
      ∀ h x, a h ((δ : Module.End R A) x) = (δ : Module.End R A) (a h x) :=
  ⟨fun hb h x ↦ by simpa using hb.conj_apply h x, fun hδ ↦ ⟨by simp [hδ], by simp⟩⟩

/-- The inner derivation `ad c` has the correction `h ↦ a h c - c`. -/
theorem isInnerCocycle_innerDerivation (a : H →* RingAut A) (c : A) :
    IsInnerCocycle a (innerDerivation R c) fun h ↦ a h c - c where
  conj_apply h x := by
    simp only [coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, map_sub, map_mul, sub_mul,
      mul_sub]
    abel
  apply_mul g h := by simp [RingAut.mul_apply]

namespace IsInnerCocycle

variable {a : H →* RingAut A} {δ δ' : derivationLieAlgebra R A} {b b' : H → A}

/-- If `a h` is the algebra automorphism `e`, then conjugating `δ` by `e` adds the inner derivation
of `b h`. -/
theorem derivationLieAlgebraCongr_eq (hb : IsInnerCocycle a δ b) {h : H} {e : A ≃ₐ[R] A}
    (he : ∀ x, e x = a h x) :
    derivationLieAlgebraCongr e.toLinearEquiv (fun x y ↦ by simp) δ =
      δ + innerDerivation R (b h) := by
  ext x
  simpa [← he] using hb.conj_apply h (e.symm x)

/-- The correction at the identity vanishes. -/
theorem apply_one (hb : IsInnerCocycle a δ b) : b 1 = 0 := by
  simpa using hb.apply_mul 1 1

/-- The product law for the elements `(a h)⁻¹ (b h)`. -/
theorem symm_apply_mul (hb : IsInnerCocycle a δ b) (g h : H) :
    (a (g * h)).symm (b (g * h)) = (a h).symm ((a g).symm (b g)) + (a h).symm (b h) := by
  rw [RingEquiv.symm_apply_eq, map_mul, RingAut.mul_apply, map_add, map_add]
  simp [hb.apply_mul]

/-- The correction at an inverse. -/
theorem apply_inv {G : Type*} [Group G] {a : G →* RingAut A} {b : G → A}
    (hb : IsInnerCocycle a δ b) (g : G) : b g⁻¹ = -a g⁻¹ (b g) := by
  rw [eq_neg_iff_add_eq_zero, ← hb.apply_mul, inv_mul_cancel, hb.apply_one]

/-- Restricting the action along a homomorphism of monoids restricts the correction. -/
theorem comp {K : Type*} [Monoid K] (hb : IsInnerCocycle a δ b) (f : K →* H) :
    IsInnerCocycle (a.comp f) δ (b ∘ f) where
  conj_apply k := hb.conj_apply (f k)
  apply_mul k l := by simp [hb.apply_mul]

/-- The corrections of two derivations add up to a correction of their sum. -/
theorem add (hb : IsInnerCocycle a δ b) (hb' : IsInnerCocycle a δ' b') :
    IsInnerCocycle a (δ + δ') (b + b') where
  conj_apply h x := by
    simp only [AddMemClass.coe_add, LinearMap.add_apply, map_add, hb.conj_apply,
      hb'.conj_apply, Pi.add_apply, add_lie]
    abel
  apply_mul g h := by
    simp only [Pi.add_apply, hb.apply_mul, hb'.apply_mul, map_add]
    abel

/-- A central element fixed by the action multiplies a derivation and its correction. -/
theorem center_smul (hb : IsInnerCocycle a δ b) (z : Subalgebra.center R A)
    (hz : ∀ h, a h z = z) : IsInnerCocycle a (z • δ) fun h ↦ (z : A) * b h where
  conj_apply h x := by
    simp only [center_smul_apply, map_mul, hz, hb.conj_apply, mul_add, Ring.lie_def, mul_sub,
      ← mul_assoc, Subalgebra.mem_center_iff.mp z.property (a h x)]
  apply_mul g h := by simp [hb.apply_mul, hz, mul_add]

/-- The negative of a correction is a correction of the negative derivation. -/
theorem neg (hb : IsInnerCocycle a δ b) : IsInnerCocycle a (-δ) (-b) := by
  simpa [Pi.neg_def] using hb.center_smul (-1) (by simp)

/-- Replacing `δ` by `δ + ad c` replaces the correction `b h` by `b h + (a h c - c)`. -/
theorem add_innerDerivation (hb : IsInnerCocycle a δ b) (c : A) :
    IsInnerCocycle a (δ + innerDerivation R c) fun h ↦ b h + (a h c - c) :=
  hb.add (isInnerCocycle_innerDerivation a c)

/-- A cocycle with central values can be added to the correction, for the same derivation. The
correction is therefore additional data: the derivation determines it only up to such cocycles. -/
theorem add_center (hb : IsInnerCocycle a δ b) {z : H → A} (hz : ∀ h, z h ∈ Subalgebra.center R A)
    (hmul : ∀ g h, z (g * h) = z g + a g (z h)) : IsInnerCocycle a δ (b + z) := by
  have hz' : IsInnerCocycle a (0 : derivationLieAlgebra R A) z :=
    ⟨fun h x ↦ by simp [Ring.lie_def, Subalgebra.mem_center_iff.mp (hz h)], hmul⟩
  simpa using hb.add hz'

end IsInnerCocycle

/-- **Divided commutators and divided differences form an inner cocycle.** Let `π : B → A` be a
surjective ring homomorphism, equivariant for actions `a'` and `a` of `H`, and let `t : B` be
central, left-regular and fixed by `H`. Suppose that for some `z : B` the derivation `δ` is the
divided commutator `δ (π x) = π ((z * x - x * z) / t)`, and that `b h = π ((a' h z - z) / t)`.
Then `a h ∘ δ ∘ (a h)⁻¹ = δ + ad (b h)` and `b (g * h) = b g + a g (b h)`. -/
theorem isInnerCocycle_of_mul_eq {B : Type*} [Ring B] {a : H →* RingAut A}
    {a' : H →* RingAut B} {π : B →+* A} (hπ : Function.Surjective π)
    (hequiv : ∀ h x, π (a' h x) = a h (π x)) {t : B} (ht : ∀ x, Commute t x)
    (hreg : IsLeftRegular t) (hfix : ∀ h, a' h t = t) {z : B} {δ : derivationLieAlgebra R A}
    {b : H → A} (hδ : ∀ x, ∃ q, t * q = z * x - x * z ∧ (δ : Module.End R A) (π x) = π q)
    (hb : ∀ h, ∃ q, t * q = a' h z - z ∧ b h = π q) : IsInnerCocycle a δ b where
  conj_apply h y := by
    obtain ⟨x, rfl⟩ := hπ y
    obtain ⟨q, hq, hδq⟩ := hδ x
    obtain ⟨q', hq', hδq'⟩ := hδ (a' h x)
    obtain ⟨p, hp, hbp⟩ := hb h
    have key : a' h q = q' + (p * a' h x - a' h x * p) := by
      refine hreg ?_
      have hq := congrArg (a' h) hq
      simp only [map_mul, map_sub, hfix] at hq
      simp only [mul_add, mul_sub, ← mul_assoc, hq, hq', hp, (ht (a' h x)).eq]
      simp only [mul_assoc, hp, sub_mul, mul_sub]
      abel
    rw [hδq, ← hequiv, key, ← hequiv, hδq', hbp, Ring.lie_def]
    simp only [map_add, map_sub, map_mul]
  apply_mul g h := by
    obtain ⟨p, hp, hbp⟩ := hb g
    obtain ⟨q, hq, hbq⟩ := hb h
    obtain ⟨s, hs, hbs⟩ := hb (g * h)
    have key : s = p + a' g q := by
      refine hreg ?_
      have hq := congrArg (a' g) hq
      simp only [map_mul, map_sub, hfix] at hq
      simp only [mul_add, hs, hp, hq, map_mul, RingAut.mul_apply]
      abel
    rw [hbs, key, hbp, hbq, map_add, hequiv]

end TauCeti.derivationLieAlgebra
