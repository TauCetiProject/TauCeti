/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Dynamics.PeriodicPts.MulHom
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The Newton point of a twisted affine action on a lattice

Let a group `G`, or more generally a monoid, act on an abelian group `N` by affine automorphisms,
`ρ : G →* N ≃ᵃ[ℤ] N`, and let `σ` be an endomorphism of `G`. For `w : G` with `σⁿ w = w`, `n ≠ 0`,
suppose that the twisted norm

`N_n(w) = w · σ w ⋯ σ^(n - 1) w`

acts by a translation `t_x`. The **Newton point** of `w` is the vector `ν(w) = x / n` of `ℚ ⊗[ℤ] N`.
It does not depend on the choice of `n`, among the exponents `n ≠ 0` with `σⁿ w = w` for which
`N_n(w)` acts by a translation, the *admissible* exponents: if `N_m(w)` acts by `t_y`, both
`N_(nm)(w) = N_n(w)^m` and `N_(mn)(w) = N_m(w)^n` give `m x = n y`. For the identity endomorphism,
`ν(w)` is the vector along which a power of `w` translates, divided by the exponent.

The Newton point is covariant for twisted conjugation, `ν(g w σ(g)⁻¹) = g ν(w)`, by the elements
`g` periodic under `σ`, where `g` acts through its linear part. If `w` has an admissible exponent,
`ν(w)` is compatible with every `σ`-invariant homomorphism from `G` to an abelian group `B` which is
computed on translation parts by an additive map `N → B`.

For an action `ρ : G →* V ≃ᵃ[K] V` on a vector space over a division ring of characteristic zero no
tensor product is needed, and the Newton point is the vector `x / n` of `V` itself
(`MonoidHom.newtonVector`).

## Implementation notes

`MonoidHom.IsNormTranslation` records an admissible exponent `n` with its translation vector `x`.
It makes sense for affine actions on a module over any ring, and serves both Newton points.
The Newton point has the value `0` when there is no such pair. An exponent exists as soon as `w` is
periodic under `σ` and the linear parts form a finite group
(`MonoidHom.exists_isNormTranslation`).

## Main definitions

* `MonoidHom.IsNormTranslation ρ σ w n x`: the norm `N_n(w)` acts by the translation by `x`, for an
  exponent `n ≠ 0` with `σⁿ w = w`.
* `MonoidHom.newtonPoint ρ σ w`: the Newton point `x / n` in `ℚ ⊗[ℤ] N`, for an action on `N`.
* `MonoidHom.newtonVector ρ σ w`: the Newton point `x / n` in `V`, for an action on a vector space.

## Main results

* `MonoidHom.exists_isNormTranslation_and`: two elements with admissible exponents have a common
  one.
* `MonoidHom.IsNormTranslation.newtonPoint_eq`: every admissible exponent computes the Newton point.
* `MonoidHom.newtonPoint_mul_mul_inv`: covariance for twisted conjugation by periodic elements.
* `MonoidHom.baseChange_newtonPoint_eq_newtonPoint_map`: functoriality, for elements with
  admissible exponents.
* `MonoidHom.IsNormTranslation.baseChange_newtonPoint`: compatibility with invariant homomorphisms,
  for an element with an admissible exponent.
* `MonoidHom.newtonPoint_map_of_injective`: invariance under isomorphism.
* `MonoidHom.newtonPoint_eq_zero_iff`: the Newton point of an element with an admissible exponent
  vanishes exactly when `N_n(w)` acts trivially for some `n ≠ 0` with `σⁿ w = w`.
* `MonoidHom.newtonPoint_constVAddHom`: for the action of `N` on itself by translations and an
  additive endomorphism `τ`, the Newton point of `y` is the average of the `τⁱ y` over a period.
* `MonoidHom.baseChange_newtonPoint_constVAddHom`: this average is invariant under `τ`.
* `MonoidHom.IsNormTranslation.newtonVector_eq` and `MonoidHom.newtonVector_mul_mul_inv`: the first
  two results for actions on vector spaces.
* `MonoidHom.map_newtonVector_eq_newtonVector_map`: functoriality for actions on vector spaces, for
  elements with admissible exponents.
* `MonoidHom.liftBaseChange_newtonPoint_eq_newtonVector_map`: a map from an abelian group to a
  vector space which is compatible with the actions carries the first Newton point to the second,
  for elements with admissible exponents.
* `MonoidHom.newtonVector_eq_of_twistedNorm_eq`: elements with a common twisted norm have the same
  Newton point, if they have admissible exponents.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §§2–3.
* M. Kisin, R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, §2.1.
* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
-/

public section

open Function TensorProduct

namespace MonoidHom

variable {G N : Type*} [Monoid G] [AddCommGroup N]

/-- The `n`-th twisted norm of `w`, for an exponent `n ≠ 0` with `σⁿ w = w`, acts by the
translation by `x`. -/
structure IsNormTranslation {R : Type*} [Ring R] [Module R N] (ρ : G →* N ≃ᵃ[R] N) (σ : G →* G)
    (w : G) (n : ℕ) (x : N) : Prop where
  /-- The exponent is not zero. -/
  ne_zero : n ≠ 0
  /-- The `n`-th iterate of `σ` fixes `w`. -/
  isPeriodicPt : IsPeriodicPt σ n w
  /-- The `n`-th twisted norm acts by the translation by `x`. -/
  map_twistedNorm_eq : ρ (σ.twistedNorm n w) = AffineEquiv.constVAdd R N x

open Classical in
/-- **The Newton point** of `w` in `ℚ ⊗[ℤ] N`: the vector `x / n` when the `n`-th twisted norm of
`w` acts by the translation by `x`, for some `n ≠ 0` with `σⁿ w = w`. It is `0` when there is no
such `n`. -/
noncomputable def newtonPoint (ρ : G →* N ≃ᵃ[ℤ] N) (σ : G →* G) (w : G) : ℚ ⊗[ℤ] N :=
  if h : ∃ p : ℕ × N, ρ.IsNormTranslation σ w p.1 p.2 then (h.choose.1 : ℚ)⁻¹ ⊗ₜ h.choose.2 else 0

variable {ρ : G →* N ≃ᵃ[ℤ] N} {σ : G →* G} {w : G} {n : ℕ} {x : N}

/-! ### Admissible exponents -/

namespace IsNormTranslation

section Ring

variable {R : Type*} [Ring R] [Module R N] {ρ : G →* N ≃ᵃ[R] N}

/-- A multiple of an admissible exponent is admissible, and multiplies the translation vector. -/
theorem mul_right (h : ρ.IsNormTranslation σ w n x) {r : ℕ} (hr : r ≠ 0) :
    ρ.IsNormTranslation σ w (n * r) (r • x) where
  ne_zero := mul_ne_zero h.ne_zero hr
  isPeriodicPt := h.isPeriodicPt.mul_const r
  map_twistedNorm_eq := by
    rw [twistedNorm_mul_eq_pow σ h.isPeriodicPt, map_pow, h.map_twistedNorm_eq,
      AffineEquiv.constVAdd_nsmul]

/-- **Independence of the exponent**: the translation vectors of two admissible exponents are
proportional to the exponents. -/
theorem nsmul_eq_nsmul (h : ρ.IsNormTranslation σ w n x) {m : ℕ} {y : N}
    (h' : ρ.IsNormTranslation σ w m y) : m • x = n • y := by
  have hx := (h.mul_right h'.ne_zero).map_twistedNorm_eq
  rw [mul_comm, (h'.mul_right h.ne_zero).map_twistedNorm_eq] at hx
  simpa using congr($hx.symm 0)

/-- An element with an admissible exponent is periodic. -/
theorem mem_periodicPts (h : ρ.IsNormTranslation σ w n x) : w ∈ periodicPts σ :=
  mk_mem_periodicPts (Nat.pos_of_ne_zero h.ne_zero) h.isPeriodicPt

/-- For an element fixed by `σ` which acts by the translation by `x`, the exponent `1` is
admissible, with translation vector `x`. -/
theorem of_eq_constVAdd (hσ : σ w = w) (hx : ρ w = AffineEquiv.constVAdd R N x) :
    ρ.IsNormTranslation σ w 1 x :=
  ⟨one_ne_zero, IsFixedPt.isPeriodicPt hσ 1, by simpa using hx⟩

end Ring

/-- **Every admissible exponent computes the Newton point**: it is `x / n` whenever `n ≠ 0`,
`σⁿ w = w` and the `n`-th twisted norm acts by the translation by `x`. -/
theorem newtonPoint_eq (h : ρ.IsNormTranslation σ w n x) :
    ρ.newtonPoint σ w = (n : ℚ)⁻¹ ⊗ₜ x := by
  have hex : ∃ p : ℕ × N, ρ.IsNormTranslation σ w p.1 p.2 := ⟨(n, x), h⟩
  rw [newtonPoint, dite_eq_left hex]
  have hp := hex.choose_spec
  generalize hex.choose = p at hp
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne_zero
  have hm : (p.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [← inv_natCast_mul_tmul_nsmul hn, ← h.nsmul_eq_nsmul hp, mul_comm,
    inv_natCast_mul_tmul_nsmul hm]

/-- The Newton point vanishes exactly when the translation vector of an admissible exponent has
finite order. -/
theorem newtonPoint_eq_zero_iff (h : ρ.IsNormTranslation σ w n x) :
    ρ.newtonPoint σ w = 0 ↔ IsOfFinAddOrder x := by
  have hn : (n : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr h.ne_zero)
  rw [h.newtonPoint_eq, ← mul_one (n : ℚ)⁻¹, ← smul_eq_mul, ← smul_tmul', smul_eq_zero_iff_right hn,
    TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder]

end IsNormTranslation

/-! ### The Newton point -/

/-- An element without admissible exponent has Newton point `0`. -/
theorem newtonPoint_of_not_exists (h : ¬ ∃ n x, ρ.IsNormTranslation σ w n x) :
    ρ.newtonPoint σ w = 0 :=
  dite_eq_right fun ⟨p, hp⟩ ↦ h ⟨p.1, p.2, hp⟩

/-- An element fixed by `σ` which acts by the translation by `x` has Newton point `x`. -/
theorem newtonPoint_of_eq_constVAdd (hσ : σ w = w) (hx : ρ w = AffineEquiv.constVAdd ℤ N x) :
    ρ.newtonPoint σ w = 1 ⊗ₜ x := by
  simpa using (IsNormTranslation.of_eq_constVAdd hσ hx).newtonPoint_eq

variable (ρ σ) in
/-- The Newton point of `1` is `0`. -/
@[simp]
theorem newtonPoint_one : ρ.newtonPoint σ 1 = 0 := by
  simpa using ρ.newtonPoint_of_eq_constVAdd (x := 0) (map_one σ) (by ext; simp)

/-- **Common exponents.** If two elements have admissible exponents, possibly for different actions,
then they have a common one. -/
theorem exists_isNormTranslation_and {R R' H N' : Type*} [Ring R] [Module R N] [Ring R']
    [Monoid H] [AddCommGroup N'] [Module R' N'] {ρ : G →* N ≃ᵃ[R] N} {ρ' : H →* N' ≃ᵃ[R'] N'}
    {σ' : H →* H} {w' : H} (hw : ∃ n x, ρ.IsNormTranslation σ w n x)
    (hw' : ∃ n x, ρ'.IsNormTranslation σ' w' n x) :
    ∃ n x y, ρ.IsNormTranslation σ w n x ∧ ρ'.IsNormTranslation σ' w' n y := by
  obtain ⟨n, x, h⟩ := hw
  obtain ⟨m, y, h'⟩ := hw'
  exact ⟨_, _, _, h.mul_right h'.ne_zero, mul_comm m n ▸ h'.mul_right h.ne_zero⟩

/-- **Common exponents along a homomorphism.** Let `φ : G →* H` intertwine `σ` with `σ'`, and let
the map `f` carry the translation part `ρ g 0` of each `g : G` to the translation part `ρ' (φ g) 0`
of `φ g`. If `w` and `φ w` have admissible exponents, they have a common one, for which
`f` carries the translation vector of `w` to that of `φ w`. -/
theorem exists_isNormTranslation_and_map {R R' H N' : Type*} [Ring R] [Module R N] [Ring R']
    [Monoid H] [AddCommGroup N'] [Module R' N'] {ρ : G →* N ≃ᵃ[R] N} {ρ' : H →* N' ≃ᵃ[R'] N'}
    {σ' : H →* H} (φ : G →* H) (hφ : ∀ g, φ (σ g) = σ' (φ g)) (f : N → N')
    (hf : ∀ g, f (ρ g 0) = ρ' (φ g) 0)
    (hw : ∃ n x, ρ.IsNormTranslation σ w n x) (hw' : ∃ n x, ρ'.IsNormTranslation σ' (φ w) n x) :
    ∃ n x, ρ.IsNormTranslation σ w n x ∧ ρ'.IsNormTranslation σ' (φ w) n (f x) := by
  obtain ⟨n, x, y, hx, hy⟩ := exists_isNormTranslation_and hw hw'
  have hxy : f x = y := by
    have := hf (σ.twistedNorm n w)
    rw [map_twistedNorm φ hφ, hx.map_twistedNorm_eq, hy.map_twistedNorm_eq] at this
    simpa using this
  exact ⟨n, x, hx, by rwa [hxy]⟩

/-- Two elements with admissible exponents and a common twisted norm `N_n(w) = N_n(w')`, `n ≠ 0`,
have a common admissible exponent with the same translation vector. The exponent `n` itself need not
be admissible. -/
theorem exists_isNormTranslation_and_of_twistedNorm_eq {R : Type*} [Ring R] [Module R N]
    {ρ : G →* N ≃ᵃ[R] N} {w' : G} (hw : ∃ n x, ρ.IsNormTranslation σ w n x)
    (hw' : ∃ n x, ρ.IsNormTranslation σ w' n x) (hn : n ≠ 0)
    (h : σ.twistedNorm n w = σ.twistedNorm n w') :
    ∃ m x, ρ.IsNormTranslation σ w m x ∧ ρ.IsNormTranslation σ w' m x := by
  obtain ⟨m, x, y, h₁, h₂⟩ := exists_isNormTranslation_and hw hw'
  -- The product of `n` with a common exponent is admissible for both elements.
  have h₁' := h₁.mul_right hn
  have h₂' := h₂.mul_right hn
  have hN : σ.twistedNorm (m * n) w' = σ.twistedNorm (m * n) w := by
    rw [mul_comm]
    exact (twistedNorm_mul σ n _ w').trans <|
      (congrArg _ h.symm).trans (twistedNorm_mul σ n _ w).symm
  exact ⟨_, _, h₁', h₁'.ne_zero, h₂'.isPeriodicPt, hN ▸ h₁'.map_twistedNorm_eq⟩

/-- Two elements with admissible exponents and a common twisted norm `N_n(w) = N_n(w')`, `n ≠ 0`,
have the same Newton point. -/
theorem newtonPoint_eq_of_twistedNorm_eq {w' : G} (hw : ∃ n x, ρ.IsNormTranslation σ w n x)
    (hw' : ∃ n x, ρ.IsNormTranslation σ w' n x) (hn : n ≠ 0)
    (h : σ.twistedNorm n w = σ.twistedNorm n w') : ρ.newtonPoint σ w = ρ.newtonPoint σ w' := by
  obtain ⟨m, x, h₁, h₂⟩ := exists_isNormTranslation_and_of_twistedNorm_eq hw hw' hn h
  rw [h₁.newtonPoint_eq, h₂.newtonPoint_eq]

/-- **Functoriality.** Let `φ : G →* H` intertwine `σ` with `σ'`, and let `f : N → N'` be additive
and carry the translation part `ρ g 0` of each `g : G` to the translation part `ρ' (φ g) 0` of
`φ g`, for instance because `f` is equivariant for the affine actions `ρ` and `ρ'` along `φ`. If `w`
and `φ w` have admissible exponents, `f` carries the Newton point of `w` to that of `φ w`. -/
theorem baseChange_newtonPoint_eq_newtonPoint_map {H N' : Type*} [Monoid H] [AddCommGroup N']
    {ρ' : H →* N' ≃ᵃ[ℤ] N'} {σ' : H →* H} (φ : G →* H) (hφ : ∀ g, φ (σ g) = σ' (φ g))
    (f : N →ₗ[ℤ] N') (hf : ∀ g, f (ρ g 0) = ρ' (φ g) 0)
    (hw : ∃ n x, ρ.IsNormTranslation σ w n x) (hw' : ∃ n x, ρ'.IsNormTranslation σ' (φ w) n x) :
    f.baseChange ℚ (ρ.newtonPoint σ w) = ρ'.newtonPoint σ' (φ w) := by
  obtain ⟨n, x, h, h'⟩ := exists_isNormTranslation_and_map φ hφ f hf hw hw'
  rw [h.newtonPoint_eq, h'.newtonPoint_eq, LinearMap.baseChange_tmul]

/-- **Compatibility with invariant homomorphisms.** Let `κ : G →* Multiplicative B` satisfy
`κ ∘ σ = κ` and be computed on translation parts by an additive map `f : N → B`. If `w` has an
admissible exponent, `f` carries the Newton point of `w` to the image of `κ w` in `ℚ ⊗[ℤ] B`. This
is functoriality for the action of `B` on itself by translations. -/
theorem IsNormTranslation.baseChange_newtonPoint {B : Type*} [AddCommGroup B]
    (h : ρ.IsNormTranslation σ w n x) (f : N →ₗ[ℤ] B) (κ : G →* Multiplicative B)
    (hσ : ∀ g, κ (σ g) = κ g) (hκ : ∀ g, f (ρ g 0) = (κ g).toAdd) :
    f.baseChange ℚ (ρ.newtonPoint σ w) = 1 ⊗ₜ (κ w).toAdd := by
  have hid : MonoidHom.id _ (κ w) = κ w := id_apply _ _
  have hw := AffineEquiv.constVAddHom_apply ℤ B (κ w)
  rw [baseChange_newtonPoint_eq_newtonPoint_map κ (fun g ↦ by rw [hσ, id_apply]) f
    (fun g ↦ by simp [hκ]) ⟨n, x, h⟩ ⟨1, _, .of_eq_constVAdd hid hw⟩,
    newtonPoint_of_eq_constVAdd hid hw]

/-- **Invariance under isomorphism.** Let the injective homomorphism `φ : G →* H` intertwine `σ`
with `σ'`, and let the additive equivalence `e : N ≃ N'` be equivariant for the affine actions `ρ`
and `ρ'` along `φ`. Then `w` and `φ w` have the same admissible exponents, and `e` matches their
translation vectors. The two actions may be affine over different rings. -/
theorem isNormTranslation_map_iff {R R' H N' E : Type*} [Ring R] [Module R N] [Ring R']
    {ρ : G →* N ≃ᵃ[R] N} [Monoid H] [AddCommGroup N'] [Module R' N'] [EquivLike E N N']
    [AddEquivClass E N N'] {ρ' : H →* N' ≃ᵃ[R'] N'} {σ' : H →* H} {φ : G →* H}
    (hinj : Injective φ) (hφ : ∀ g, φ (σ g) = σ' (φ g)) {e : E}
    (he : ∀ g y, e (ρ g y) = ρ' (φ g) (e y)) :
    ρ'.IsNormTranslation σ' (φ w) n (e x) ↔ ρ.IsNormTranslation σ w n x := by
  have hper : IsPeriodicPt σ' n (φ w) ↔ IsPeriodicPt σ n w := by
    rw [IsPeriodicPt, IsFixedPt, ← (Semiconj.iterate_right hφ n).eq, hinj.eq_iff, IsPeriodicPt,
      IsFixedPt]
  have hnorm : ρ' (σ'.twistedNorm n (φ w)) = AffineEquiv.constVAdd R' N' (e x) ↔
      ρ (σ.twistedNorm n w) = AffineEquiv.constVAdd R N x := by
    rw [← map_twistedNorm φ hφ, AffineEquiv.ext_iff, AffineEquiv.ext_iff,
      (EquivLike.surjective e).forall]
    simp [← he, ← map_add]
  exact ⟨fun h ↦ ⟨h.ne_zero, hper.mp h.isPeriodicPt, hnorm.mp h.map_twistedNorm_eq⟩,
    fun h ↦ ⟨h.ne_zero, hper.mpr h.isPeriodicPt, hnorm.mpr h.map_twistedNorm_eq⟩⟩

/-- In the situation of `MonoidHom.isNormTranslation_map_iff`, the element `φ w` has an admissible
exponent exactly when `w` has one. -/
theorem exists_isNormTranslation_map_iff {R R' H N' E : Type*} [Ring R] [Module R N] [Ring R']
    {ρ : G →* N ≃ᵃ[R] N} [Monoid H] [AddCommGroup N'] [Module R' N'] [EquivLike E N N']
    [AddEquivClass E N N'] {ρ' : H →* N' ≃ᵃ[R'] N'} {σ' : H →* H} {φ : G →* H}
    (hinj : Injective φ) (hφ : ∀ g, φ (σ g) = σ' (φ g)) {e : E}
    (he : ∀ g y, e (ρ g y) = ρ' (φ g) (e y)) :
    (∃ n x, ρ'.IsNormTranslation σ' (φ w) n x) ↔ ∃ n x, ρ.IsNormTranslation σ w n x := by
  simp only [(EquivLike.surjective e).exists, isNormTranslation_map_iff hinj hφ he]

variable (ρ σ w) in
/-- **The Newton point under an isomorphism.** In the situation of
`MonoidHom.isNormTranslation_map_iff`, the map `e` carries the Newton point of `w` to that
of `φ w`. -/
theorem newtonPoint_map_of_injective {H N' : Type*} [Monoid H] [AddCommGroup N']
    {ρ' : H →* N' ≃ᵃ[ℤ] N'} {σ' : H →* H} {φ : G →* H} (hinj : Injective φ)
    (hφ : ∀ g, φ (σ g) = σ' (φ g)) {e : N ≃ₗ[ℤ] N'} (he : ∀ g y, e (ρ g y) = ρ' (φ g) (e y)) :
    ρ'.newtonPoint σ' (φ w) = e.toLinearMap.baseChange ℚ (ρ.newtonPoint σ w) := by
  by_cases hw : ∃ n x, ρ.IsNormTranslation σ w n x
  · obtain ⟨n, x, h⟩ := hw
    rw [((isNormTranslation_map_iff hinj hφ he).mpr h).newtonPoint_eq, h.newtonPoint_eq,
      LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
  · rw [newtonPoint_of_not_exists hw, map_zero,
      newtonPoint_of_not_exists ((exists_isNormTranslation_map_iff hinj hφ he).not.mpr hw)]

/-- The Newton point of an element `w` with an admissible exponent vanishes exactly when the `n`-th
twisted norm of `w` acts trivially for some `n ≠ 0` with `σⁿ w = w`. -/
theorem newtonPoint_eq_zero_iff (hw : ∃ n x, ρ.IsNormTranslation σ w n x) :
    ρ.newtonPoint σ w = 0 ↔ ∃ n ≠ 0, IsPeriodicPt σ n w ∧ ρ (σ.twistedNorm n w) = 1 := by
  have hone : AffineEquiv.constVAdd ℤ N (0 : N) = 1 := AffineEquiv.constVAdd_zero ℤ N
  constructor
  · obtain ⟨n, x, h⟩ := hw
    intro h0
    obtain ⟨r, hr, hrx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (h.newtonPoint_eq_zero_iff.mp h0)
    have h' := h.mul_right hr.ne'
    rw [hrx] at h'
    exact ⟨_, h'.ne_zero, h'.isPeriodicPt, h'.map_twistedNorm_eq.trans hone⟩
  · rintro ⟨n, hn, hnw, h⟩
    exact (IsNormTranslation.newtonPoint_eq_zero_iff ⟨hn, hnw, h.trans hone.symm⟩).mpr
      IsOfFinAddOrder.zero

/-- If `σ` fixes `w`, the Newton point of a power of `w` is the multiple of that of `w`. -/
theorem newtonPoint_pow (hσ : σ w = w) (r : ℕ) :
    ρ.newtonPoint σ (w ^ r) = r • ρ.newtonPoint σ w := by
  obtain rfl | hr := eq_or_ne r 0
  · simp
  have hfix (k : ℕ) : IsFixedPt σ (w ^ k) := by rw [IsFixedPt, map_pow, hσ]
  have hnorm (n k : ℕ) : σ.twistedNorm n (w ^ k) = w ^ (k * n) := by
    simpa [pow_mul] using σ.twistedNorm_mul_eq_pow ((hfix k).isPeriodicPt 1).eq n
  have hnorm_w (n : ℕ) : σ.twistedNorm n w = w ^ n := by simpa using hnorm n 1
  by_cases hw : ∃ n x, ρ.IsNormTranslation σ w n x
  · obtain ⟨n, x, h⟩ := hw
    have h' : ρ.IsNormTranslation σ (w ^ r) n (r • x) :=
      ⟨h.ne_zero, (hfix r).isPeriodicPt n, by
        rw [hnorm, pow_mul', ← hnorm_w, map_pow, h.map_twistedNorm_eq,
          AffineEquiv.constVAdd_nsmul]⟩
    rw [h'.newtonPoint_eq, h.newtonPoint_eq, tmul_smul]
  · rw [newtonPoint_of_not_exists hw, smul_zero, newtonPoint_of_not_exists]
    rintro ⟨n, x, h⟩
    refine hw ⟨r * n, x, mul_ne_zero hr h.ne_zero, IsFixedPt.isPeriodicPt hσ _, ?_⟩
    rw [← h.map_twistedNorm_eq, hnorm, hnorm_w]

/-- **Existence of an admissible exponent.** If the linear parts of the elements of `G` form a
finite monoid, every element periodic under `σ` has an admissible exponent. -/
theorem exists_isNormTranslation {R : Type*} [Ring R] [Module R N] {ρ : G →* N ≃ᵃ[R] N}
    [Finite (mrange (AffineEquiv.linearHom.comp ρ))]
    (hw : w ∈ periodicPts σ) : ∃ n x, ρ.IsNormTranslation σ w n x := by
  obtain ⟨m, hm, hmw⟩ := hw
  have hle : Submonoid.powers (AffineEquiv.linearHom.comp ρ (σ.twistedNorm m w)) ≤
      mrange (AffineEquiv.linearHom.comp ρ) :=
    Submonoid.powers_le.mpr (mem_mrange.mpr ⟨_, rfl⟩)
  obtain ⟨r, hr, hrw⟩ := (finite_powers.mp ((Set.toFinite _).subset hle)).exists_pow_eq_one
  have hker : ρ (σ.twistedNorm m w) ^ r ∈ (AffineEquiv.linearHom (k := R) (P₁ := N)).ker := by
    rwa [MonoidHom.mem_ker, map_pow, ← MonoidHom.comp_apply]
  rw [AffineEquiv.ker_linearHom] at hker
  obtain ⟨x, hx⟩ := hker
  exact ⟨m * r, x.toAdd, (Nat.mul_pos hm hr).ne', hmw.mul_const r, by
    rw [twistedNorm_mul_eq_pow σ hmw, map_pow, ← hx, AffineEquiv.constVAddHom_apply]⟩

/-! ### Twisted conjugation -/

/-- If `σⁿ` fixes `w`, the exponent `n` is admissible for `σ w` exactly when it is for `w`, and the
linear part of `w` carries the translation vector for `σ w` to that for `w`. -/
theorem isNormTranslation_apply_iff {R : Type*} [Ring R] [Module R N] {ρ : G →* N ≃ᵃ[R] N}
    (hw : IsPeriodicPt σ n w) :
    ρ.IsNormTranslation σ (σ w) n x ↔ ρ.IsNormTranslation σ w n ((ρ w).linear x) := by
  have hconj : ρ (σ.twistedNorm n w) = ρ w * ρ (σ.twistedNorm n (σ w)) * (ρ w)⁻¹ := by
    rw [← map_twistedNorm σ (fun _ ↦ rfl), eq_mul_inv_iff_mul_eq, ← map_mul, ← map_mul,
      (semiconjBy_twistedNorm σ hw).eq]
  have hnorm : ρ (σ.twistedNorm n (σ w)) = AffineEquiv.constVAdd R N x ↔
      ρ (σ.twistedNorm n w) = AffineEquiv.constVAdd R N ((ρ w).linear x) := by
    rw [hconj, ← AffineEquiv.mul_constVAdd_mul_inv, mul_left_inj, mul_right_inj]
  exact ⟨fun h ↦ ⟨h.ne_zero, hw, hnorm.mp h.map_twistedNorm_eq⟩,
    fun h ↦ ⟨h.ne_zero, hw.map (fun _ ↦ rfl), hnorm.mpr h.map_twistedNorm_eq⟩⟩

/-- For an element `w` periodic under `σ`, the element `σ w` has an admissible exponent exactly when
`w` has one. -/
theorem exists_isNormTranslation_apply_iff {R : Type*} [Ring R] [Module R N] {ρ : G →* N ≃ᵃ[R] N}
    (hw : w ∈ periodicPts σ) :
    (∃ n x, ρ.IsNormTranslation σ (σ w) n x) ↔ ∃ n x, ρ.IsNormTranslation σ w n x := by
  obtain ⟨m, hm, hmw⟩ := hw
  constructor <;> rintro ⟨n, x, h⟩
  · exact ⟨_, _, (isNormTranslation_apply_iff (hmw.const_mul n)).mp (h.mul_right hm.ne')⟩
  · rw [← (ρ w).linear.apply_symm_apply x, ← isNormTranslation_apply_iff h.isPeriodicPt] at h
    exact ⟨n, _, h⟩

variable (ρ) in
/-- The linear part of a periodic element `w` carries the Newton point of `σ w` to that of `w`. -/
theorem baseChange_linear_newtonPoint_map (hw : w ∈ periodicPts σ) :
    (ρ w).linear.toLinearMap.baseChange ℚ (ρ.newtonPoint σ (σ w)) = ρ.newtonPoint σ w := by
  by_cases h : ∃ n x, ρ.IsNormTranslation σ (σ w) n x
  · obtain ⟨m, hm, hmw⟩ := hw
    obtain ⟨n, x, h⟩ := h
    have h := h.mul_right hm.ne'
    rw [h.newtonPoint_eq, ((isNormTranslation_apply_iff (hmw.const_mul n)).mp h).newtonPoint_eq,
      LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
  · rw [newtonPoint_of_not_exists h, map_zero,
      newtonPoint_of_not_exists ((exists_isNormTranslation_apply_iff hw).not.mp h)]

section Group

variable {G : Type*} [Group G] {ρ : G →* N ≃ᵃ[ℤ] N} {σ : G →* G} {w : G}

/-- If `σⁿ` fixes `g`, twisted conjugation by `g` keeps the exponent `n` admissible and moves the
translation vector by the linear part of `g`. -/
theorem IsNormTranslation.mul_mul_inv {R : Type*} [Ring R] [Module R N] {ρ : G →* N ≃ᵃ[R] N}
    (h : ρ.IsNormTranslation σ w n x) {g : G} (hg : IsPeriodicPt σ n g) :
    ρ.IsNormTranslation σ (g * w * (σ g)⁻¹) n ((ρ g).linear x) where
  ne_zero := h.ne_zero
  isPeriodicPt := by
    rw [IsPeriodicPt, IsFixedPt, iterate_map_mul, iterate_map_mul, iterate_map_inv,
      ← iterate_succ_apply, iterate_succ_apply', h.isPeriodicPt.eq, hg.eq]
  map_twistedNorm_eq := by
    rw [twistedNorm_mul_mul_inv_apply, hg.eq, map_mul, map_mul, map_inv, h.map_twistedNorm_eq,
      AffineEquiv.mul_constVAdd_mul_inv]

/-- Twisted conjugation by an element periodic under `σ` does not change whether an element has an
admissible exponent. -/
theorem exists_isNormTranslation_mul_mul_inv_iff {R : Type*} [Ring R] [Module R N]
    {ρ : G →* N ≃ᵃ[R] N} {g : G} (hg : g ∈ periodicPts σ) :
    (∃ n x, ρ.IsNormTranslation σ (g * w * (σ g)⁻¹) n x) ↔ ∃ n x, ρ.IsNormTranslation σ w n x := by
  obtain ⟨m, hm, hmg⟩ := hg
  constructor <;> rintro ⟨n, x, h⟩
  · have hg' : IsPeriodicPt σ (n * m) g⁻¹ := by
      rw [IsPeriodicPt, IsFixedPt, iterate_map_inv, (hmg.const_mul n).eq]
    have h' := (h.mul_right hm.ne').mul_mul_inv hg'
    rw [map_inv, inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at h'
    exact ⟨_, _, h'⟩
  · exact ⟨_, _, (h.mul_right hm.ne').mul_mul_inv (hmg.const_mul n)⟩

variable (ρ w) in
/-- **Covariance for twisted conjugation**: if `g` is periodic under `σ`, the Newton point of
`g w σ(g)⁻¹` is the image of that of `w` under the linear part of `g`. -/
theorem newtonPoint_mul_mul_inv {g : G} (hg : g ∈ periodicPts σ) :
    ρ.newtonPoint σ (g * w * (σ g)⁻¹) =
      (ρ g).linear.toLinearMap.baseChange ℚ (ρ.newtonPoint σ w) := by
  by_cases hw : ∃ n x, ρ.IsNormTranslation σ w n x
  · obtain ⟨m, hm, hmg⟩ := hg
    obtain ⟨n, x, h⟩ := hw
    have h' := h.mul_right hm.ne'
    rw [(h'.mul_mul_inv (hmg.const_mul n)).newtonPoint_eq, h'.newtonPoint_eq,
      LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]
  · rw [newtonPoint_of_not_exists hw, map_zero,
      newtonPoint_of_not_exists ((exists_isNormTranslation_mul_mul_inv_iff hg).not.mpr hw)]

end Group

/-! ### Translations -/

section Translation

variable {τ : N →+ N}

/-- For the action of `N` on itself by translations, the `n`-th twisted norm of `y` for an additive
endomorphism `τ` with `τⁿ y = y` is the translation by the sum of the `τⁱ y` for `i < n`. -/
theorem isNormTranslation_constVAddHom (hn : n ≠ 0) {y : N} (hy : IsPeriodicPt τ n y) :
    (AffineEquiv.constVAddHom ℤ N).IsNormTranslation τ.toMultiplicative (.ofAdd y) n
      (∑ i ∈ Finset.range n, τ^[i] y) := by
  have h : Semiconj Multiplicative.ofAdd τ (AddMonoidHom.toMultiplicative τ) := fun x ↦ by
    rw [AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd]
  refine ⟨hn, hy.map h, ?_⟩
  simp only [twistedNorm_eq_prod_iterate, ← (h.iterate_right _).eq, ← ofAdd_sum,
    AffineEquiv.constVAddHom_apply, toAdd_ofAdd]

/-- **The Newton point of a translation is an average**: if `τⁿ y = y` with `n ≠ 0`, the Newton
point of the translation by `y` is the average of the `τⁱ y` for `i < n`. -/
theorem newtonPoint_constVAddHom (hn : n ≠ 0) {y : N} (hy : IsPeriodicPt τ n y) :
    (AffineEquiv.constVAddHom ℤ N).newtonPoint τ.toMultiplicative (.ofAdd y) =
      (n : ℚ)⁻¹ ⊗ₜ ∑ i ∈ Finset.range n, τ^[i] y :=
  (isNormTranslation_constVAddHom hn hy).newtonPoint_eq

/-- The Newton points of the translations by `y` and by `c + y - τ c` agree if `c` is periodic
under `τ`. -/
theorem newtonPoint_constVAddHom_add_sub {c : N} (hc : c ∈ periodicPts τ) (y : N) :
    (AffineEquiv.constVAddHom ℤ N).newtonPoint τ.toMultiplicative (.ofAdd (c + y - τ c)) =
      (AffineEquiv.constVAddHom ℤ N).newtonPoint τ.toMultiplicative (.ofAdd y) := by
  have hc' : Multiplicative.ofAdd c ∈ periodicPts (AddMonoidHom.toMultiplicative τ) := by
    obtain ⟨n, hn, h⟩ := hc
    exact ⟨n, hn, (isNormTranslation_constVAddHom hn.ne' h).isPeriodicPt⟩
  have h := newtonPoint_mul_mul_inv (AffineEquiv.constVAddHom ℤ N) (.ofAdd y) hc'
  simpa [ofAdd_add, ofAdd_sub, div_eq_mul_inv] using h

/-- The Newton point of the translation by `y` is `0` if `y` is not periodic under `τ`. -/
theorem newtonPoint_constVAddHom_of_notMem_periodicPts {y : N} (hy : y ∉ periodicPts τ) :
    (AffineEquiv.constVAddHom ℤ N).newtonPoint τ.toMultiplicative (.ofAdd y) = 0 := by
  refine newtonPoint_of_not_exists ?_
  rintro ⟨n, x, h⟩
  have hτ : Semiconj Multiplicative.toAdd (AddMonoidHom.toMultiplicative τ) τ := fun y ↦ by
    rw [AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd]
  exact hy ⟨n, Nat.pos_of_ne_zero h.ne_zero, h.isPeriodicPt.map hτ⟩

/-- The Newton points of translations are additive in the translation vector, on the vectors which
are periodic under `τ`. -/
theorem newtonPoint_constVAddHom_add {y z : N} (hy : y ∈ periodicPts τ) (hz : z ∈ periodicPts τ) :
    (AffineEquiv.constVAddHom ℤ N).newtonPoint τ.toMultiplicative (.ofAdd (y + z)) =
      (AffineEquiv.constVAddHom ℤ N).newtonPoint τ.toMultiplicative (.ofAdd y) +
        (AffineEquiv.constVAddHom ℤ N).newtonPoint τ.toMultiplicative (.ofAdd z) := by
  obtain ⟨m, hm, hy⟩ := hy
  obtain ⟨n, hn, hz⟩ := hz
  have hmn := (Nat.mul_pos hm hn).ne'
  replace hy := hy.mul_const n
  replace hz := hz.const_mul m
  rw [newtonPoint_constVAddHom hmn (isPeriodicPt_add hy hz), newtonPoint_constVAddHom hmn hy,
    newtonPoint_constVAddHom hmn hz, ← tmul_add, ← Finset.sum_add_distrib]
  simp only [iterate_map_add]

variable (τ) in
/-- **The Newton point of a translation is invariant under `τ`.** -/
theorem baseChange_newtonPoint_constVAddHom (y : N) :
    τ.toIntLinearMap.baseChange ℚ
        ((AffineEquiv.constVAddHom ℤ N).newtonPoint τ.toMultiplicative (.ofAdd y)) =
      (AffineEquiv.constVAddHom ℤ N).newtonPoint τ.toMultiplicative (.ofAdd y) := by
  by_cases hy : y ∈ periodicPts τ
  · obtain ⟨n, hn, h⟩ := hy
    rw [newtonPoint_constVAddHom hn.ne' h, LinearMap.baseChange_tmul,
      AddMonoidHom.coe_toIntLinearMap,
      (Finset.isFixedPt_sum_range_iterate_of_isPeriodicPt h).eq]
  · rw [newtonPoint_constVAddHom_of_notMem_periodicPts hy, map_zero]

end Translation

/-! ### Affine actions on vector spaces -/

section Field

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

open Classical in
/-- **The Newton point of a twisted affine action on a vector space**: the vector `x / n` of `V`
when the `n`-th twisted norm of `w` acts by the translation by `x`, for some `n ≠ 0` with
`σⁿ w = w`. It is `0` when there is no such `n`. In characteristic zero it does not depend on `n`
(`MonoidHom.IsNormTranslation.newtonVector_eq`); otherwise it is the value for an arbitrarily chosen
`n`. For an action on a lattice `N` the corresponding vector of `ℚ ⊗[ℤ] N` is
`MonoidHom.newtonPoint`. -/
noncomputable def newtonVector (ρ : G →* V ≃ᵃ[K] V) (σ : G →* G) (w : G) : V :=
  if h : ∃ p : ℕ × V, ρ.IsNormTranslation σ w p.1 p.2 then (h.choose.1 : K)⁻¹ • h.choose.2 else 0

variable {ρ : G →* V ≃ᵃ[K] V} {x : V}

/-- An element without admissible exponent has Newton point `0`. -/
theorem newtonVector_of_not_exists (h : ¬ ∃ n x, ρ.IsNormTranslation σ w n x) :
    ρ.newtonVector σ w = 0 :=
  dite_eq_right fun ⟨p, hp⟩ ↦ h ⟨p.1, p.2, hp⟩

variable (ρ σ) in
/-- The Newton point of `1` is `0`. -/
@[simp]
theorem newtonVector_one : ρ.newtonVector σ 1 = 0 := by
  rw [newtonVector]
  split_ifs with h
  · rw [show h.choose.2 = 0 by simpa using congr($(h.choose_spec.map_twistedNorm_eq) 0).symm,
      smul_zero]
  · rfl

variable [CharZero K]

/-- **Every admissible exponent computes the Newton point**: it is `x / n` whenever `n ≠ 0`,
`σⁿ w = w` and the `n`-th twisted norm acts by the translation by `x`. -/
theorem IsNormTranslation.newtonVector_eq (h : ρ.IsNormTranslation σ w n x) :
    ρ.newtonVector σ w = (n : K)⁻¹ • x := by
  have hex : ∃ p : ℕ × V, ρ.IsNormTranslation σ w p.1 p.2 := ⟨(n, x), h⟩
  rw [newtonVector, dite_eq_left hex]
  have hp := hex.choose_spec
  generalize hex.choose = p at hp
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr h.ne_zero
  have hm : (p.1 : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [inv_smul_eq_iff₀ hm, Nat.cast_smul_eq_nsmul, smul_comm p.1, eq_inv_smul_iff₀ hn,
    Nat.cast_smul_eq_nsmul, h.nsmul_eq_nsmul hp]

/-- The translation vector of an admissible exponent `n` is `n` times the Newton point. -/
theorem IsNormTranslation.nsmul_newtonVector (h : ρ.IsNormTranslation σ w n x) :
    n • ρ.newtonVector σ w = x := by
  rw [h.newtonVector_eq, ← Nat.cast_smul_eq_nsmul K,
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr h.ne_zero)]

/-- Two elements with admissible exponents and a common twisted norm `N_n(w) = N_n(w')`, `n ≠ 0`,
have the same Newton point. The exponent `n` itself need not be admissible. -/
theorem newtonVector_eq_of_twistedNorm_eq {w' : G} (hw : ∃ n x, ρ.IsNormTranslation σ w n x)
    (hw' : ∃ n x, ρ.IsNormTranslation σ w' n x) (hn : n ≠ 0)
    (h : σ.twistedNorm n w = σ.twistedNorm n w') : ρ.newtonVector σ w = ρ.newtonVector σ w' := by
  obtain ⟨m, x, h₁, h₂⟩ := exists_isNormTranslation_and_of_twistedNorm_eq hw hw' hn h
  rw [h₁.newtonVector_eq, h₂.newtonVector_eq]

/-- **Functoriality.** Let `φ : G →* H` intertwine `σ` with `σ'`, and let `f : V → V'` be an
additive map between vector spaces, possibly over different division rings, which carries the
translation part `ρ g 0` of each `g : G` to the translation part `ρ' (φ g) 0` of `φ g`. If `w` and
`φ w` have admissible exponents, `f` carries the Newton point of `w` to that of `φ w`. -/
theorem map_newtonVector_eq_newtonVector_map {K' H V' F : Type*} [DivisionRing K'] [CharZero K']
    [Monoid H] [AddCommGroup V'] [Module K' V'] [FunLike F V V'] [AddMonoidHomClass F V V']
    {ρ' : H →* V' ≃ᵃ[K'] V'} {σ' : H →* H} (φ : G →* H) (hφ : ∀ g, φ (σ g) = σ' (φ g)) (f : F)
    (hf : ∀ g, f (ρ g 0) = ρ' (φ g) 0) (hw : ∃ n x, ρ.IsNormTranslation σ w n x)
    (hw' : ∃ n x, ρ'.IsNormTranslation σ' (φ w) n x) :
    f (ρ.newtonVector σ w) = ρ'.newtonVector σ' (φ w) := by
  obtain ⟨n, x, h, h'⟩ := exists_isNormTranslation_and_map φ hφ f hf hw hw'
  rw [h.newtonVector_eq, h'.newtonVector_eq, map_inv_natCast_smul f K K']

/-- **Comparison with the Newton point of an action on an abelian group.** Let `φ : G →* H`
intertwine `σ` with `σ'`, and let `f : N → V` be an additive map to a vector space which carries the
translation part of `g` to that of `φ g` for all `g`. If `w` and `φ w` have admissible exponents,
the map `ℚ ⊗[ℤ] N → V` induced by `f` carries the Newton point of `w` to that of `φ w`. -/
theorem liftBaseChange_newtonPoint_eq_newtonVector_map {H : Type*} [Monoid H] [Module ℚ V]
    {ρ : G →* N ≃ᵃ[ℤ] N} {ρ' : H →* V ≃ᵃ[K] V} {σ' : H →* H} (φ : G →* H)
    (hφ : ∀ g, φ (σ g) = σ' (φ g)) (f : N →ₗ[ℤ] V) (hf : ∀ g, f (ρ g 0) = ρ' (φ g) 0)
    (hw : ∃ n x, ρ.IsNormTranslation σ w n x) (hw' : ∃ n x, ρ'.IsNormTranslation σ' (φ w) n x) :
    f.liftBaseChange ℚ (ρ.newtonPoint σ w) = ρ'.newtonVector σ' (φ w) := by
  obtain ⟨n, x, h, h'⟩ := exists_isNormTranslation_and_map φ hφ f hf hw hw'
  rw [h.newtonPoint_eq, h'.newtonVector_eq, LinearMap.liftBaseChange_tmul, inv_natCast_smul_eq ℚ K]

/-- An element fixed by `σ` which acts by the translation by `x` has Newton point `x`. -/
theorem newtonVector_of_eq_constVAdd (hσ : σ w = w) (hx : ρ w = AffineEquiv.constVAdd K V x) :
    ρ.newtonVector σ w = x := by
  simpa using (IsNormTranslation.of_eq_constVAdd hσ hx).newtonVector_eq

variable (ρ σ w) in
/-- **The Newton point under an isomorphism.** In the situation of
`MonoidHom.isNormTranslation_map_iff`, the map `e` carries the Newton point of `w` to that
of `φ w`. -/
theorem newtonVector_map_of_injective {K' H V' E : Type*} [DivisionRing K'] [CharZero K'] [Monoid H]
    [AddCommGroup V'] [Module K' V'] [EquivLike E V V'] [AddEquivClass E V V']
    {ρ' : H →* V' ≃ᵃ[K'] V'} {σ' : H →* H} {φ : G →* H} (hinj : Injective φ)
    (hφ : ∀ g, φ (σ g) = σ' (φ g)) {e : E} (he : ∀ g y, e (ρ g y) = ρ' (φ g) (e y)) :
    ρ'.newtonVector σ' (φ w) = e (ρ.newtonVector σ w) := by
  by_cases hw : ∃ n x, ρ.IsNormTranslation σ w n x
  · exact (map_newtonVector_eq_newtonVector_map φ hφ e (fun g ↦ by rw [he, map_zero]) hw
      ((exists_isNormTranslation_map_iff hinj hφ he).mpr hw)).symm
  · rw [newtonVector_of_not_exists hw, map_zero,
      newtonVector_of_not_exists ((exists_isNormTranslation_map_iff hinj hφ he).not.mpr hw)]

variable (ρ) in
/-- The linear part of a periodic element `w` carries the Newton point of `σ w` to that of `w`. -/
theorem linear_newtonVector_map (hw : w ∈ periodicPts σ) :
    (ρ w).linear (ρ.newtonVector σ (σ w)) = ρ.newtonVector σ w := by
  by_cases h : ∃ n x, ρ.IsNormTranslation σ (σ w) n x
  · obtain ⟨m, hm, hmw⟩ := hw
    obtain ⟨n, x, h⟩ := h
    have h := h.mul_right hm.ne'
    rw [h.newtonVector_eq, ((isNormTranslation_apply_iff (hmw.const_mul n)).mp h).newtonVector_eq,
      map_smul]
  · rw [newtonVector_of_not_exists h, map_zero,
      newtonVector_of_not_exists ((exists_isNormTranslation_apply_iff hw).not.mp h)]

/-- **Covariance for twisted conjugation**: if `g` is periodic under `σ`, the Newton point of
`g w σ(g)⁻¹` is the image of that of `w` under the linear part of `g`. -/
theorem newtonVector_mul_mul_inv {G : Type*} [Group G] (ρ : G →* V ≃ᵃ[K] V) {σ : G →* G} (w : G)
    {g : G} (hg : g ∈ periodicPts σ) :
    ρ.newtonVector σ (g * w * (σ g)⁻¹) = (ρ g).linear (ρ.newtonVector σ w) := by
  by_cases hw : ∃ n x, ρ.IsNormTranslation σ w n x
  · obtain ⟨m, hm, hmg⟩ := hg
    obtain ⟨n, x, h⟩ := hw
    have h' := h.mul_right hm.ne'
    rw [(h'.mul_mul_inv (hmg.const_mul n)).newtonVector_eq, h'.newtonVector_eq,
      LinearEquiv.map_smul, map_nsmul]
  · rw [newtonVector_of_not_exists hw, map_zero,
      newtonVector_of_not_exists ((exists_isNormTranslation_mul_mul_inv_iff hg).not.mpr hw)]

end Field

end MonoidHom
