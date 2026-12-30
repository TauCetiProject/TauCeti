/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Logic.Function.Iterate

/-!
# Algebra automorphisms as ring automorphisms; cancelling factors

The underlying ring automorphism of an algebra automorphism turns the identity and product of
`A ≃ₐ[R] A` into the identity and composition of ring equivalences
(`AlgEquiv.toRingEquiv_one`, `AlgEquiv.toRingEquiv_mul`, `AlgEquiv.toRingEquiv_pow`,
`AlgEquiv.toRingEquiv_pow_eq_one`, `AlgEquiv.orderOf_toRingEquiv`), and a power into the power of
ring endomorphisms (`AlgEquiv.toRingHom_pow`). For inverses, Mathlib's
`AlgEquiv.aut_inv` and `AlgEquiv.symm_toRingEquiv` already apply.
`AlgEquiv.toRingHom_commutatorElement` computes the ring map of a commutator.
An algebra with no nontrivial
automorphisms admits at most one isomorphism from any algebra
(`AlgEquiv.subsingleton_of_subsingleton_aut`). A group homomorphism into the algebra
endomorphisms, lifted to the automorphisms through `AlgEquiv.algHomUnitsEquiv`, still acts by the
same endomorphisms (`AlgEquiv.algHomUnitsEquiv_comp_toHomUnits_apply`). The ring maps
underlying a bijective algebra map and its inverse, both written as coerced algebra maps, form a
`RingHomInvPair` (`AlgEquiv.ringHomInvPair_ofBijective`,
`AlgEquiv.ringHomInvPair_ofBijective_symm`). The iterates of an
automorphism and of its inverse cancel (`AlgEquiv.iterate_apply_iterate_symm_apply`,
`AlgEquiv.iterate_symm_apply_iterate_apply`): these restate `Equiv.iterate_apply_iterate_symm_apply`
and `Equiv.iterate_symm_apply_iterate_apply` with the coercions of `A ≃ₐ[R] A`, which `simp` and
`rw` do not identify with those of `A ≃ A`. An automorphism that is an involution as a function
squares to the identity (`AlgEquiv.mul_self_eq_one_of_involutive`). An isomorphism intertwines two
endomorphisms exactly when its inverse intertwines them the other way
(`AlgEquiv.symm_comp_eq_comp_symm_iff`). If an automorphism of an algebra `B` over `A` extends one
of `A`, then so do their powers (`AlgEquiv.pow_apply_algebraMap_of_apply_algebraMap`).

The remaining lemmas relate the action of an algebra automorphism on one factor to its action
on a product or quotient with a fixed cancellable factor. An automorphism negating a nonzero
element is nontrivial when multiplication by `2` is injective. An automorphism multiplying an
element by a fixed factor `c` multiplies it by `cᵏ` under its `k`-th power, so when the element is
cancellable, the order of `c` divides the order of the automorphism
(`AlgEquiv.orderOf_dvd_orderOf_of_apply_eq_mul`). Finally, compatible
ring equivalences `e : K ≃+* K'` and `eL : L ≃+* L'` (whose inverses also commute with
`algebraMap`, `RingEquiv.symm_apply_algebraMap_of_compat`; as ring homomorphisms,
`RingEquiv.algebraMap_comp_of_compat`) induce a group isomorphism
`RingEquiv.algAutCongr : (L ≃ₐ[K] L) ≃* (L' ≃ₐ[K'] L')` by conjugation; `eL` intertwines an
automorphism with its conjugate (`RingEquiv.semiconj_algAutCongr`, and for the actions
`RingEquiv.algAutCongr_smul_apply`), and conjugation by an involution is an involution
(`RingEquiv.algAutCongr_algAutCongr`).
-/

public section

namespace AlgEquiv

variable {R A : Type*} [CommSemiring R]

section Semiring

variable [Semiring A] [Algebra R A]

/-- The underlying ring map of a product of algebra automorphisms is their composition. -/
@[simp]
theorem toRingHom_mul {R A : Type*} [NonAssocSemiring A] [SMul R A] (g h : A ≃ₐ[R] A) :
    ((g * h : A ≃ₐ[R] A) : A →+* A) = (g : A →+* A).comp h :=
  RingHom.ext fun x ↦ AlgEquiv.mul_apply g h x

open scoped commutatorElement in
/-- The underlying ring map of a commutator composes the four factors from right to left. -/
theorem toRingHom_commutatorElement {R A : Type*} [NonAssocSemiring A] [SMul R A]
    (X Y : A ≃ₐ[R] A) :
    (⁅X, Y⁆ : A ≃ₐ[R] A).toRingHom =
      X.toRingHom.comp (Y.toRingHom.comp (X.symm.toRingHom.comp Y.symm.toRingHom)) := by
  ext a
  simp only [commutatorElement_def, AlgEquiv.aut_inv, RingHom.comp_apply,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, AlgEquiv.mul_apply]

/-- `n` steps of an algebra automorphism `σ` cancel `n` steps of `σ⁻¹`: the form of
`Equiv.iterate_apply_iterate_symm_apply` that `simp` and `rw` find for `σ`. -/
@[simp]
theorem iterate_apply_iterate_symm_apply (σ : A ≃ₐ[R] A) (n : ℕ) (a : A) :
    σ^[n] (σ.symm^[n] a) = a :=
  σ.toEquiv.iterate_apply_iterate_symm_apply n a

/-- `n` steps of the inverse `σ⁻¹` of an algebra automorphism cancel `n` steps of `σ`: the form of
`Equiv.iterate_symm_apply_iterate_apply` that `simp` and `rw` find for `σ`. -/
@[simp]
theorem iterate_symm_apply_iterate_apply (σ : A ≃ₐ[R] A) (n : ℕ) (a : A) :
    σ.symm^[n] (σ^[n] a) = a :=
  σ.toEquiv.iterate_symm_apply_iterate_apply n a

/-- The identity algebra automorphism is the identity ring automorphism. -/
@[simp]
theorem toRingEquiv_one : ((1 : A ≃ₐ[R] A) : A ≃+* A) = RingEquiv.refl A :=
  (rfl)

/-- A product of algebra automorphisms is the composite of the ring automorphisms, the right
factor applied first. -/
@[simp]
theorem toRingEquiv_mul (σ τ : A ≃ₐ[R] A) :
    ((σ * τ : A ≃ₐ[R] A) : A ≃+* A) = (τ : A ≃+* A).trans σ :=
  (rfl)

/-- A power of an algebra automorphism has underlying ring automorphism equal to the same power of
its underlying ring automorphism. -/
@[simp]
theorem toRingEquiv_pow (σ : A ≃ₐ[R] A) (n : ℕ) :
    ((σ ^ n : A ≃ₐ[R] A) : A ≃+* A) = (σ : A ≃+* A) ^ n := by
  simpa only [MulSemiringAction.toRingEquiv_algEquiv] using
    map_pow (MulSemiringAction.toRingEquiv (A ≃ₐ[R] A) A) σ n

/-- A power of an algebra automorphism has underlying ring endomorphism equal to the same power of
its underlying ring endomorphism. -/
@[simp]
theorem toRingHom_pow (σ : A ≃ₐ[R] A) (n : ℕ) :
    ((σ ^ n : A ≃ₐ[R] A) : A →+* A) = (σ : A →+* A) ^ n :=
  RingHom.ext fun a => by simp only [RingHom.coe_pow, RingHom.coe_coe, coe_pow]

/-- The underlying ring automorphism of an algebra automorphism `σ` with `σ ^ n = 1` also has
`n`-th power `1`. -/
theorem toRingEquiv_pow_eq_one {σ : A ≃ₐ[R] A} {n : ℕ} (hσ : σ ^ n = 1) :
    (σ : A ≃+* A) ^ n = 1 := by
  rw [← toRingEquiv_pow, hσ, toRingEquiv_one, RingAut.one_eq_refl]

/-- The multiplicative order of an algebra automorphism agrees with that of its underlying ring
automorphism. -/
@[simp]
theorem orderOf_toRingEquiv (σ : A ≃ₐ[R] A) : orderOf (σ : A ≃+* A) = orderOf σ := by
  simpa only [MulSemiringAction.toRingEquiv_algEquiv] using
    orderOf_injective (MulSemiringAction.toRingEquiv (A ≃ₐ[R] A) A)
      (fun _ _ h ↦ AlgEquiv.toRingEquiv_injective (by
        simpa only [MulSemiringAction.toRingEquiv_algEquiv] using h)) σ

/-- Iterating an algebra automorphism by its group-theoretic order gives the identity. -/
theorem iterate_orderOf_eq_id (σ : A ≃ₐ[R] A) : (σ : A → A)^[orderOf σ] = id :=
  (AlgEquiv.coe_pow σ _).symm.trans (congrArg DFunLike.coe (pow_orderOf_eq_one σ))

/-- If an automorphism `τ` of an `A`-algebra `B` extends the automorphism `σ` of `A`, then `τ ^ n`
extends `σ ^ n`. This is `RingHom.pow_apply_algebraMap` for automorphisms. -/
theorem pow_apply_algebraMap_of_apply_algebraMap {A B : Type*} [CommSemiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Algebra A B] {σ : A ≃ₐ[R] A} {τ : B ≃ₐ[R] B}
    (h : ∀ x, τ (algebraMap A B x) = algebraMap A B (σ x)) (n : ℕ) (x : A) :
    (τ ^ n) (algebraMap A B x) = algebraMap A B ((σ ^ n) x) := by
  simpa using RingHom.pow_apply_algebraMap (σ := (τ : B →+* B)) (τ := (σ : A →+* A)) h n x

/-- An algebra automorphism that is an involution as a function squares to the identity. -/
theorem mul_self_eq_one_of_involutive {σ : A ≃ₐ[R] A} (hσ : Function.Involutive σ) : σ * σ = 1 :=
  AlgEquiv.ext fun x ↦ by rw [mul_apply, hσ x, one_apply]

/-- If an algebra `B` has no nontrivial automorphisms, then there is at most one isomorphism from
any algebra onto `B`. -/
theorem subsingleton_of_subsingleton_aut {B : Type*} [Semiring B] [Algebra R B]
    [Subsingleton (B ≃ₐ[R] B)] : Subsingleton (A ≃ₐ[R] B) :=
  ⟨fun e₁ e₂ ↦ AlgEquiv.ext fun x ↦ by
    simpa using congr($(Subsingleton.elim (e₁.symm.trans e₂) AlgEquiv.refl) (e₁ x)).symm⟩

/-- An isomorphism of algebras intertwines two endomorphisms exactly when its inverse intertwines
them the other way. -/
@[simp]
theorem symm_comp_eq_comp_symm_iff {A' : Type*} [Semiring A'] [Algebra R A'] {F : A →ₐ[R] A}
    {F' : A' →ₐ[R] A'} (ψ : A ≃ₐ[R] A') :
    (ψ.symm : A' →ₐ[R] A).comp F' = F.comp (ψ.symm : A' →ₐ[R] A) ↔
      (ψ : A →ₐ[R] A').comp F = F'.comp (ψ : A →ₐ[R] A') :=
  ⟨fun h ↦ AlgHom.ext <| Function.Semiconj.inverse_left (f := ψ.symm) (DFunLike.congr_fun h)
      ψ.apply_symm_apply ψ.symm_apply_apply,
    fun h ↦ AlgHom.ext <| Function.Semiconj.inverse_left (f := ψ) (DFunLike.congr_fun h)
      ψ.symm_apply_apply ψ.apply_symm_apply⟩

/-- An automorphism fixing a left-regular factor `x` fixes `x * y` exactly when it fixes `y`. -/
theorem apply_mul_eq_mul_iff (σ : A ≃ₐ[R] A) {x y : A} (hx : IsLeftRegular x)
    (hσx : σ x = x) : σ (x * y) = x * y ↔ σ y = y := by
  rw [map_mul, hσx, hx.eq_iff]

/-- If an automorphism `σ` multiplies `u` by a factor `c` that it fixes, then `σᵏ` multiplies `u`
by `cᵏ`. -/
theorem pow_apply_eq_mul_pow (σ : A ≃ₐ[R] A) {u c : A} (hc : σ c = c) (h : σ u = u * c)
    (k : ℕ) : (σ ^ k) u = u * c ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ', mul_apply, ih, map_mul, map_pow, h, hc, mul_assoc]

/-- If an automorphism `σ` multiplies a left-cancellable `u` by a factor `c` that it fixes, then the
order of `c` divides the order of `σ`: `σ ^ orderOf σ = 1` multiplies `u` by `c ^ orderOf σ`. -/
theorem orderOf_dvd_orderOf_of_apply_eq_mul (σ : A ≃ₐ[R] A) {u c : A} (hu : IsLeftRegular u)
    (hc : σ c = c) (h : σ u = u * c) : orderOf c ∣ orderOf σ := by
  -- `σ ^ orderOf σ = 1` fixes `u`, and multiplies it by `c ^ orderOf σ`
  refine orderOf_dvd_of_pow_eq_one (hu.mul_left_eq_self_iff.1 ?_)
  rw [← σ.pow_apply_eq_mul_pow hc h, pow_orderOf_eq_one, one_apply]

/-- A group homomorphism `f` into the algebra endomorphisms, lifted to the units and then to the
algebra automorphisms through `AlgEquiv.algHomUnitsEquiv`, still acts by `f`: the automorphism
attached to `g` applies `f g`. -/
theorem algHomUnitsEquiv_comp_toHomUnits_apply {G : Type*} [Group G] (f : G →* (A →ₐ[R] A))
    (g : G) (x : A) : (algHomUnitsEquiv R A).toMonoidHom.comp f.toHomUnits g x = f g x := by
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, algHomUnitsEquiv_apply_apply,
    MonoidHom.coe_toHomUnits]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom,
    OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_ofClass]

end Semiring

/-- An automorphism that negates a nonzero element is not the identity when multiplication by
`2` is injective. -/
theorem ne_one_of_apply_eq_neg [Ring A] [Algebra R A] (σ : A ≃ₐ[R] A)
    (h2 : IsLeftRegular (2 : A)) {x : A} (hx : x ≠ 0) (h : σ x = -x) : σ ≠ 1 := by
  rintro rfl
  exact hx <| h2 <| by simpa [two_mul, eq_neg_iff_add_eq_zero] using h

/-- An automorphism fixing the nonzero element `e` negates `x / e` exactly when it negates `x`. -/
theorem apply_div_eq_neg_iff [DivisionRing A] [Algebra R A] (σ : A ≃ₐ[R] A) {x e : A}
    (he : e ≠ 0) (hσe : σ e = e) : σ (x / e) = -(x / e) ↔ σ x = -x := by
  rw [map_div₀, hσe, ← neg_div, div_left_inj₀ he]

section OfBijective

variable {B B' : Type*} [Semiring B] [Semiring B'] [Algebra R B] [Algebra R B']

/-- The ring map underlying a bijective algebra map `φ` and that of its inverse
`(AlgEquiv.ofBijective φ hφ).symm` are mutually inverse. This is Mathlib's
`RingHomInvPair.of_ringEquiv` with both maps written as coerced algebra maps, the form that
`LinearEquiv.ofBijective` needs for maps semilinear over `φ`; instance search does not identify
the two coercions. -/
theorem ringHomInvPair_ofBijective (φ : B →ₐ[R] B') (hφ : Function.Bijective φ) :
    RingHomInvPair (φ : B →+* B') (((ofBijective φ hφ).symm : B' →ₐ[R] B) : B' →+* B) :=
  RingHomInvPair.of_ringEquiv (ofBijective φ hφ).toRingEquiv

/-- The mirror of `AlgEquiv.ringHomInvPair_ofBijective`: Mathlib's
`RingHomInvPair.of_ringEquiv_symm` with both maps written as coerced algebra maps. -/
theorem ringHomInvPair_ofBijective_symm (φ : B →ₐ[R] B') (hφ : Function.Bijective φ) :
    RingHomInvPair (((ofBijective φ hφ).symm : B' →ₐ[R] B) : B' →+* B) (φ : B →+* B') :=
  RingHomInvPair.of_ringEquiv_symm (ofBijective φ hφ).toRingEquiv

end OfBijective

end AlgEquiv

namespace RingEquiv

variable {K K' L L' : Type*} [CommSemiring K] [CommSemiring K'] [Semiring L] [Semiring L']
  [Algebra K L] [Algebra K' L']

/-- If ring equivalences `e : K ≃+* K'` and `eL : L ≃+* L'` commute with `algebraMap`, then their
inverses also commute with `algebraMap`. -/
theorem symm_apply_algebraMap_of_compat {e : K ≃+* K'} {eL : L ≃+* L'}
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) (c' : K') :
    eL.symm (algebraMap K' L' c') = algebraMap K L (e.symm c') :=
  eL.symm_apply_eq.2 (by rw [heL, e.apply_symm_apply])

/-- If ring equivalences `e : K ≃+* K'` and `eL : L ≃+* L'` commute with `algebraMap`, then the
structure maps intertwine `e` and `eL`, as an equality of ring homomorphisms. -/
theorem algebraMap_comp_of_compat (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    (algebraMap K' L').comp (e : K →+* K') = (eL : L →+* L').comp (algebraMap K L) :=
  RingHom.ext fun c ↦ (heL c).symm

/-- **Conjugation of algebra automorphisms along compatible ring equivalences.** Given ring
equivalences `e : K ≃+* K'` and `eL : L ≃+* L'` commuting with `algebraMap`, conjugation
`σ ↦ eL ∘ σ ∘ eL⁻¹` is a group isomorphism `(L ≃ₐ[K] L) ≃* (L' ≃ₐ[K'] L')`. -/
def algAutCongr (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    (L ≃ₐ[K] L) ≃* (L' ≃ₐ[K'] L') where
  toFun σ := AlgEquiv.ofCommutes (e := eL.symm.trans (σ.toRingEquiv.trans eL)) fun c' ↦ by
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, symm_apply_algebraMap_of_compat heL,
      AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes, heL, e.apply_symm_apply]
  invFun σ' := AlgEquiv.ofCommutes (e := eL.trans (σ'.toRingEquiv.trans eL.symm)) fun c ↦ by
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, heL, AlgEquiv.coe_toRingEquiv,
      AlgEquiv.commutes]
    exact eL.symm_apply_eq.2 (heL c).symm
  left_inv σ := AlgEquiv.ext fun x ↦ by simp
  right_inv σ' := AlgEquiv.ext fun x' ↦ by simp
  map_mul' σ τ := AlgEquiv.ext fun x' ↦ by simp

/-- Conjugation along `(e, eL)` evaluates on `x'` as `eL (σ (eL.symm x'))`. -/
@[simp]
theorem algAutCongr_apply (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c))
    (σ : L ≃ₐ[K] L) (x' : L') :
    algAutCongr e eL heL σ x' = eL (σ (eL.symm x')) :=
  (rfl)

/-- The underlying ring equivalence of `algAutCongr e eL heL σ` is `eL.symm.trans (σ.trans eL)`. -/
@[simp]
theorem toRingEquiv_algAutCongr (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c))
    (σ : L ≃ₐ[K] L) :
    ((algAutCongr e eL heL σ : L' ≃ₐ[K'] L') : L' ≃+* L') =
      eL.symm.trans ((σ : L ≃+* L).trans eL) :=
  (rfl)

/-- `eL` intertwines `σ` with its conjugate: `eL ∘ σ = (eL ∘ σ ∘ eL⁻¹) ∘ eL`. -/
theorem semiconj_algAutCongr (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) (σ : L ≃ₐ[K] L) :
    Function.Semiconj eL σ (algAutCongr e eL heL σ) :=
  fun x ↦ by simp

/-- The conjugate of `σ` along `(e, eL)` acts on `eL a` as `eL` after `σ`. -/
theorem algAutCongr_smul_apply (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) (σ : L ≃ₐ[K] L) (a : L) :
    algAutCongr e eL heL σ • eL a = eL (σ • a) :=
  (semiconj_algAutCongr e eL heL σ a).symm

/-- **Conjugation by an involution is an involution**: if `eL ∘ eL = id`, as for a complex
conjugation, then conjugating twice along `(e, eL)` is the identity. -/
theorem algAutCongr_algAutCongr (e : K ≃+* K) (eL : L ≃+* L)
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K L (e c)) (heL₂ : ∀ x, eL (eL x) = x)
    (σ : L ≃ₐ[K] L) : algAutCongr e eL heL (algAutCongr e eL heL σ) = σ := by
  have hsymm (x : L) : eL.symm x = eL x := by rw [symm_apply_eq, heL₂]
  exact AlgEquiv.ext fun x ↦ by simp [hsymm, heL₂]

/-- Conjugation along identity ring equivalences is the identity automorphism of `L ≃ₐ[K] L`. -/
@[simp]
theorem algAutCongr_refl
    (h : ∀ c : K, RingEquiv.refl L (algebraMap K L c) = algebraMap K L (RingEquiv.refl K c)) :
    algAutCongr (RingEquiv.refl K) (RingEquiv.refl L) h = MulEquiv.refl (L ≃ₐ[K] L) := by
  ext; rfl

/-- The inverse of `algAutCongr e eL heL` is `algAutCongr e.symm eL.symm _`. -/
@[simp]
theorem algAutCongr_symm (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    (algAutCongr e eL heL).symm =
      algAutCongr e.symm eL.symm (symm_apply_algebraMap_of_compat heL) :=
  (rfl)

/-- Conjugating along `(e, eL)` and then `(e', eL')` is conjugating along
`(e.trans e', eL.trans eL')`. -/
@[simp]
theorem algAutCongr_trans {K'' L'' : Type*} [CommSemiring K''] [Semiring L''] [Algebra K'' L'']
    (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c))
    (e' : K' ≃+* K'') (eL' : L' ≃+* L'')
    (heL' : ∀ c' : K', eL' (algebraMap K' L' c') = algebraMap K'' L'' (e' c')) :
    (algAutCongr e eL heL).trans (algAutCongr e' eL' heL') =
      algAutCongr (e.trans e') (eL.trans eL') (fun c ↦ by simp [heL, heL']) := by
  ext; simp

omit [CommSemiring K'] [Algebra K' L'] in
/-- Over a fixed base ring `K`, conjugating along `(RingEquiv.refl K, φ)` for an algebra
equivalence `φ : L ≃ₐ[K] L'` recovers `AlgEquiv.autCongr φ`. -/
@[simp]
theorem algAutCongr_refl_toRingEquiv [Algebra K L'] (φ : L ≃ₐ[K] L')
    (h : ∀ c : K, (φ : L ≃+* L') (algebraMap K L c) = algebraMap K L' (RingEquiv.refl K c)) :
    algAutCongr (RingEquiv.refl K) (φ : L ≃+* L') h = AlgEquiv.autCongr φ := by
  ext; rfl

end RingEquiv
