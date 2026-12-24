/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Center
public import TauCeti.Algebra.Subalgebra.Center.DividedCommutator
import Mathlib.Tactic.NoncommRing

/-!
# The derivations of a specialization given by divided commutators

Let `π : A → B` be a surjective homomorphism of associative algebras, and let `h` be a central
regular element of `A` such that every element of `ker π` is a multiple of `h`. We think of `A` as
a deformation of `B` with parameter `h`. If `x : A` lifts a central element of `B`, every commutator
`x * a - a * x` is divisible by `h`, and

`δ_x (π a) = π ((x * a - a * x) / h)`

is a well-defined derivation of `B`. This file constructs `x ↦ δ_x` as a linear map
`AlgHom.centerDividedDerivation` from the preimage of the center to the derivations of `B`.

The derivation depends on the lift: replacing `x` by `x + h * b` adds the inner derivation
`ad (π b)`. On the center of `B`, where inner derivations vanish, `δ_x` is the bracket
`AlgHom.centerDividedCommutator` with `π x`.

## Main definitions

* `AlgHom.centerDividedDerivation`: the linear map `x ↦ δ_x`.

## Main results

* `AlgHom.centerDividedDerivation_apply_of_commutator_eq`: `δ_x (π a) = π q` whenever
  `h * q = x * a - a * x`.
* `AlgHom.centerDividedDerivation_eq_innerDerivation`: `δ_x = ad (π b)` for `x = h * b`, and
  `AlgHom.exists_centerDividedDerivation_eq_add`: two lifts of the same central element give
  derivations which differ by an inner derivation.
* `AlgHom.centerDividedDerivation_eq_zero_iff`: if `π h = 0`, then `δ_x = 0` exactly when all
  commutators with `x` are divisible by `h ^ 2`.
* `AlgHom.centerDividedDerivation_mul`: `δ_(x * y) = π x • δ_y + π y • δ_x`.
* `AlgHom.lie_centerDividedDerivation`: `⁅δ_x, δ_y⁆ = δ_q` whenever `h * q = x * y - y * x`.
* `AlgHom.restrictCenter_centerDividedDerivation`: `δ_x` restricts to the bracket with `π x` on the
  center.
* `AlgHom.map_centerDividedDerivation_apply`: compatibility with homomorphisms of deformations, and
  `AlgHom.derivationLieAlgebraCongr_centerDividedDerivation`: its form for isomorphisms.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4, for these derivations of the completed enveloping algebra at the critical level.
-/

public section

namespace AlgHom

open TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (π : A →ₐ[R] B) (h : A) (hπ : Function.Surjective π) (hcentral : h ∈ Subalgebra.center R A)
  (hregular : IsLeftRegular h) (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)

private theorem mul_left_comm_of_mem_center {h : A} (hcentral : h ∈ Subalgebra.center R A)
    (a b : A) : a * (h * b) = h * (a * b) :=
  Commute.left_comm (Subalgebra.mem_center_iff.mp hcentral a) b

/-- The commutators with the lifts of central elements, divided by the parameter in `A`. -/
private noncomputable def liftedDividedCommutator :
    (Subalgebra.center R B).comap π →ₗ[R] A →ₗ[R] A :=
  LinearMap.codRestrict₂
    ((LinearMap.mul R A - (LinearMap.mul R A).flip) ∘ₗ
      ((Subalgebra.center R B).comap π).val.toLinearMap)
    (LinearMap.mul R A h) hregular fun x a ↦ by
      simpa using exists_mul_eq_commutator_of_map_mem_center π h hkernel
        ((Subalgebra.mem_comap _ _ _).mp x.property) a

private theorem mul_liftedDividedCommutator (x : (Subalgebra.center R B).comap π) (a : A) :
    h * liftedDividedCommutator π h hregular hkernel x a = x * a - a * x := by
  refine (LinearMap.codRestrict₂_apply _ (LinearMap.mul R A h) hregular _ x a).trans ?_
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.flip_apply]
  simp

/-- The divided commutators kill the kernel of the specialization in the second argument. -/
private theorem ker_le_ker_comp_liftedDividedCommutator (hcentral : h ∈ Subalgebra.center R A)
    (x : (Subalgebra.center R B).comap π) :
    LinearMap.ker π.toLinearMap ≤
      LinearMap.ker (π.toLinearMap ∘ₗ liftedDividedCommutator π h hregular hkernel x) := by
  intro a ha
  have h0 := map_eq_map_of_mul_eq_commutator_of_map_eq π h hregular hkernel a 0 x
    (-liftedDividedCommutator π h hregular hkernel x a) 0
    (Subalgebra.mem_center_iff.mp hcentral (x : A)).symm (by simpa using ha)
    ((Subalgebra.mem_comap _ _ _).mp x.property)
    (by rw [mul_neg, mul_liftedDividedCommutator, neg_sub]) (by simp)
  simpa using h0

/-- The endomorphism `π a ↦ π ((x * a - a * x) / h)` of `B`. -/
private noncomputable def dividedCommutatorEnd (x : (Subalgebra.center R B).comap π) :
    Module.End R B :=
  π.toLinearMap.liftOfSurjective hπ
    ⟨_, ker_le_ker_comp_liftedDividedCommutator π h hregular hkernel hcentral x⟩

private theorem dividedCommutatorEnd_map (x : (Subalgebra.center R B).comap π) {a q : A}
    (heq : h * q = x * a - a * x) :
    dividedCommutatorEnd π h hπ hcentral hregular hkernel x (π a) = π q := by
  have hq : liftedDividedCommutator π h hregular hkernel x a = q :=
    hregular ((mul_liftedDividedCommutator π h hregular hkernel x a).trans heq.symm)
  rw [← hq]
  exact LinearMap.equivOfSurjective_apply hπ
    (ker_le_ker_comp_liftedDividedCommutator π h hregular hkernel hcentral x)

private theorem dividedCommutatorEnd_mem (x : (Subalgebra.center R B).comap π) :
    dividedCommutatorEnd π h hπ hcentral hregular hkernel x ∈ derivationLieAlgebra R B := by
  refine mem_derivationLieAlgebra.mpr fun a b ↦ ?_
  obtain ⟨a, rfl⟩ := hπ a
  obtain ⟨b, rfl⟩ := hπ b
  have ha := mul_liftedDividedCommutator π h hregular hkernel x a
  have hb := mul_liftedDividedCommutator π h hregular hkernel x b
  rw [← map_mul, dividedCommutatorEnd_map π h hπ hcentral hregular hkernel x ha,
    dividedCommutatorEnd_map π h hπ hcentral hregular hkernel x hb, ← map_mul, ← map_mul,
    ← map_add]
  apply dividedCommutatorEnd_map
  rw [mul_add, ← mul_assoc, ha, ← mul_left_comm_of_mem_center hcentral a, hb]
  noncomm_ring

/-- **The derivation given by divided commutators.** Let `π : A → B` be a surjective homomorphism
whose kernel consists of multiples of a central regular element `h`. A lift `x : A` of a central
element of `B` gives the derivation `π a ↦ π ((x * a - a * x) / h)` of `B`, and this derivation is
linear in `x`. -/
noncomputable def centerDividedDerivation :
    (Subalgebra.center R B).comap π →ₗ[R] derivationLieAlgebra R B where
  toFun x := ⟨_, dividedCommutatorEnd_mem π h hπ hcentral hregular hkernel x⟩
  map_add' x y := by
    ext b
    obtain ⟨a, rfl⟩ := hπ b
    have hx := mul_liftedDividedCommutator π h hregular hkernel x a
    have hy := mul_liftedDividedCommutator π h hregular hkernel y a
    simp only [AddMemClass.coe_add, LinearMap.add_apply]
    rw [dividedCommutatorEnd_map π h hπ hcentral hregular hkernel x hx,
      dividedCommutatorEnd_map π h hπ hcentral hregular hkernel y hy, ← map_add]
    apply dividedCommutatorEnd_map
    rw [mul_add, hx, hy, Subalgebra.coe_add]
    noncomm_ring
  map_smul' r x := by
    ext b
    obtain ⟨a, rfl⟩ := hπ b
    have hx := mul_liftedDividedCommutator π h hregular hkernel x a
    simp only [SetLike.val_smul, LinearMap.smul_apply, RingHom.id_apply]
    rw [dividedCommutatorEnd_map π h hπ hcentral hregular hkernel x hx, ← map_smul]
    apply dividedCommutatorEnd_map
    rw [mul_smul_comm, hx, Subalgebra.coe_smul, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- **The defining formula** of `AlgHom.centerDividedDerivation`: any `q` with
`h * q = x * a - a * x` computes the value at `π a`. -/
theorem centerDividedDerivation_apply_of_commutator_eq (x : (Subalgebra.center R B).comap π)
    {a q : A} (heq : h * q = x * a - a * x) :
    (centerDividedDerivation π h hπ hcentral hregular hkernel x : Module.End R B) (π a) = π q :=
  dividedCommutatorEnd_map π h hπ hcentral hregular hkernel x heq

/-- A derivation of `B` is the one given by divided commutators with `x` when its values satisfy the
defining formula. -/
theorem eq_centerDividedDerivation_of_commutator_eq (x : (Subalgebra.center R B).comap π)
    {D : derivationLieAlgebra R B}
    (hD : ∀ a q : A, h * q = x * a - a * x → (D : Module.End R B) (π a) = π q) :
    D = centerDividedDerivation π h hπ hcentral hregular hkernel x := by
  ext b
  obtain ⟨a, rfl⟩ := hπ b
  have hx := mul_liftedDividedCommutator π h hregular hkernel x a
  rw [hD a _ hx, centerDividedDerivation_apply_of_commutator_eq π h hπ hcentral hregular hkernel x
    hx]

/-- The lift `h * b` of zero gives the inner derivation `ad (π b)`. -/
theorem centerDividedDerivation_eq_innerDerivation {x : (Subalgebra.center R B).comap π} {b : A}
    (hx : (x : A) = h * b) :
    centerDividedDerivation π h hπ hcentral hregular hkernel x = innerDerivation R (π b) := by
  refine (eq_centerDividedDerivation_of_commutator_eq π h hπ hcentral hregular hkernel x
    fun a q hq ↦ ?_).symm
  have hq' : q = b * a - a * b := by
    apply hregular
    dsimp only
    rw [hq, hx, mul_sub, mul_assoc, mul_left_comm_of_mem_center hcentral]
  rw [hq', coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, map_sub, map_mul, map_mul]

/-- **Change of lift**: replacing the lift `x` by `y = x + h * b` adds the inner derivation
`ad (π b)`. -/
theorem centerDividedDerivation_eq_add_innerDerivation
    {x y : (Subalgebra.center R B).comap π} {b : A} (hy : (y : A) = x + h * b) :
    centerDividedDerivation π h hπ hcentral hregular hkernel y =
      centerDividedDerivation π h hπ hcentral hregular hkernel x + innerDerivation R (π b) := by
  rw [← centerDividedDerivation_eq_innerDerivation π h hπ hcentral hregular hkernel (x := y - x)
    (b := b) (by rw [Subalgebra.coe_sub, hy, add_sub_cancel_left]), map_sub, add_sub_cancel]

/-- Two lifts of the same central element give derivations which differ by an inner derivation. -/
theorem exists_centerDividedDerivation_eq_add {x y : (Subalgebra.center R B).comap π}
    (hxy : π x = π y) :
    ∃ b : B, centerDividedDerivation π h hπ hcentral hregular hkernel y =
      centerDividedDerivation π h hπ hcentral hregular hkernel x + innerDerivation R b := by
  obtain ⟨b, hb⟩ := hkernel (y - x) (by rw [map_sub, hxy, sub_self])
  exact ⟨π b, centerDividedDerivation_eq_add_innerDerivation π h hπ hcentral hregular hkernel
    (by rw [hb, add_sub_cancel])⟩

/-- A central lift gives the zero derivation. -/
theorem centerDividedDerivation_eq_zero_of_mem_center {x : (Subalgebra.center R B).comap π}
    (hx : (x : A) ∈ Subalgebra.center R A) :
    centerDividedDerivation π h hπ hcentral hregular hkernel x = 0 := by
  refine (eq_centerDividedDerivation_of_commutator_eq π h hπ hcentral hregular hkernel x
    fun a q hq ↦ ?_).symm
  have hq' : q = 0 := hregular (by
    dsimp only
    rw [hq, Subalgebra.mem_center_iff.mp hx a, sub_self, mul_zero])
  rw [hq', map_zero, ZeroMemClass.coe_zero, LinearMap.zero_apply]

/-- If the parameter specializes to zero, the derivation given by the lift `x` vanishes exactly when
all commutators with `x` are divisible by `h ^ 2`. -/
theorem centerDividedDerivation_eq_zero_iff (hzero : π h = 0)
    (x : (Subalgebra.center R B).comap π) :
    centerDividedDerivation π h hπ hcentral hregular hkernel x = 0 ↔
      ∀ a : A, ∃ q : A, h ^ 2 * q = x * a - a * x := by
  refine ⟨fun hx a ↦ ?_, fun hx ↦ (eq_centerDividedDerivation_of_commutator_eq π h hπ hcentral
    hregular hkernel x fun a q hq ↦ ?_).symm⟩
  · have ha := mul_liftedDividedCommutator π h hregular hkernel x a
    have hd := centerDividedDerivation_apply_of_commutator_eq π h hπ hcentral hregular hkernel x ha
    rw [hx, ZeroMemClass.coe_zero, LinearMap.zero_apply] at hd
    obtain ⟨q, hq⟩ := hkernel _ hd.symm
    exact ⟨q, by rw [pow_two, mul_assoc, hq, ha]⟩
  · obtain ⟨r, hr⟩ := hx a
    have hq' : q = h * r := hregular (by
      dsimp only
      rw [hq, ← hr, pow_two, mul_assoc])
    rw [hq', map_mul, hzero, zero_mul, ZeroMemClass.coe_zero, LinearMap.zero_apply]

/-- **The Leibniz rule in the lift**: `δ_(x * y) = π x • δ_y + π y • δ_x`. The identity is exact for
the lift `x * y` of `π x * π y`; another lift changes the left side by an inner derivation. -/
theorem centerDividedDerivation_mul (x y : (Subalgebra.center R B).comap π) :
    centerDividedDerivation π h hπ hcentral hregular hkernel (x * y) =
      π.subalgebraComap (Subalgebra.center R B) x •
          centerDividedDerivation π h hπ hcentral hregular hkernel y +
        π.subalgebraComap (Subalgebra.center R B) y •
          centerDividedDerivation π h hπ hcentral hregular hkernel x := by
  ext b
  obtain ⟨a, rfl⟩ := hπ b
  have hx := mul_liftedDividedCommutator π h hregular hkernel x a
  have hy := mul_liftedDividedCommutator π h hregular hkernel y a
  have hc := Subalgebra.mem_center_iff.mp (Subtype.property (π.subalgebraComap _ y))
    (π (liftedDividedCommutator π h hregular hkernel x a))
  rw [subalgebraComap_coe_apply] at hc
  simp only [AddMemClass.coe_add, LinearMap.add_apply, derivationLieAlgebra.center_smul_apply,
    subalgebraComap_coe_apply]
  rw [centerDividedDerivation_apply_of_commutator_eq π h hπ hcentral hregular hkernel x hx,
    centerDividedDerivation_apply_of_commutator_eq π h hπ hcentral hregular hkernel y hy,
    ← hc, ← map_mul, ← map_mul, ← map_add]
  apply centerDividedDerivation_apply_of_commutator_eq
  rw [mul_add, ← mul_left_comm_of_mem_center hcentral (x : A), hy, ← mul_assoc, hx,
    Subalgebra.coe_mul]
  noncomm_ring

/-- **The commutator of two derivations given by divided commutators** is the one given by the
divided commutator of the lifts: `⁅δ_x, δ_y⁆ = δ_q` when `h * q = x * y - y * x`. Such an element
`q` lifts a central element by `AlgHom.map_mem_center_of_mul_eq_commutator`. -/
theorem lie_centerDividedDerivation {x y q : (Subalgebra.center R B).comap π}
    (heq : h * (q : A) = x * y - y * x) :
    ⁅centerDividedDerivation π h hπ hcentral hregular hkernel x,
        centerDividedDerivation π h hπ hcentral hregular hkernel y⁆ =
      centerDividedDerivation π h hπ hcentral hregular hkernel q := by
  refine eq_centerDividedDerivation_of_commutator_eq π h hπ hcentral hregular hkernel q
    fun a r hr ↦ ?_
  let c (x : (Subalgebra.center R B).comap π) := liftedDividedCommutator π h hregular hkernel x
  have hc (x : (Subalgebra.center R B).comap π) (a : A) : h * c x a = x * a - a * x :=
    mul_liftedDividedCommutator π h hregular hkernel x a
  have hδ (x : (Subalgebra.center R B).comap π) (a : A) :
      (centerDividedDerivation π h hπ hcentral hregular hkernel x : Module.End R B) (π a) =
        π (c x a) :=
    centerDividedDerivation_apply_of_commutator_eq π h hπ hcentral hregular hkernel x (hc x a)
  have hh := mul_left_comm_of_mem_center hcentral
  have hcomm : c x (c y a) - c y (c x a) = r := by
    apply hregular
    apply hregular
    dsimp only
    have hh' (a b : A) : h * (a * b) = a * (h * b) := (hh a b).symm
    calc h * (h * (c x (c y a) - c y (c x a)))
        = x * (h * c y a) - h * c y a * x - (y * (h * c x a) - h * c x a * y) := by
          rw [mul_sub, hc, hc]; simp only [mul_sub, hh', mul_assoc]
      _ = h * q * a - a * (h * q) := by rw [hc, hc, heq]; noncomm_ring
      _ = h * (h * r) := by rw [hr, mul_sub, hh, mul_assoc]
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, hδ]
  rw [← map_sub, hcomm]

/-- On the center of `B` the derivation given by divided commutators with `x` is the bracket
`AlgHom.centerDividedCommutator` with `π x`. -/
theorem restrictCenter_centerDividedDerivation (x : (Subalgebra.center R B).comap π)
    (z : Subalgebra.center R B) :
    derivationLieAlgebra.restrictCenter R B
        (centerDividedDerivation π h hπ hcentral hregular hkernel x) z =
      centerDividedCommutator π h hπ hcentral hregular hkernel
        (π.subalgebraComap (Subalgebra.center R B) x) z := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨y, rfl⟩ := hπ z
  have hy := mul_liftedDividedCommutator π h hregular hkernel x y
  have hx : π.subalgebraComap (Subalgebra.center R B) x =
      ⟨π x, (Subalgebra.mem_comap _ _ _).mp x.property⟩ :=
    Subtype.ext (π.subalgebraComap_coe_apply _ x)
  apply Subtype.ext
  rw [hx, derivationLieAlgebra.coe_restrictCenter_apply,
    centerDividedDerivation_apply_of_commutator_eq π h hπ hcentral hregular hkernel x hy,
    centerDividedCommutator_apply_of_commutator_eq π h hπ hcentral hregular hkernel x y _ _ hz hy]

section Functoriality

variable {A' B' : Type*} [Ring A'] [Ring B'] [Algebra R A'] [Algebra R B'] (π' : A' →ₐ[R] B')
  (h' : A') (hπ' : Function.Surjective π') (hcentral' : h' ∈ Subalgebra.center R A')
  (hregular' : IsLeftRegular h') (hkernel' : ∀ z : A', π' z = 0 → ∃ a : A', h' * a = z)

/-- **Compatibility with homomorphisms of deformations.** Let `E : A → A'` and `e : B → B'` be
homomorphisms compatible with the specializations and the parameters. If `E x` lifts a central
element of `B'`, then `e` intertwines the derivations given by the lifts `x` and `E x`. -/
theorem map_centerDividedDerivation_apply (E : A →ₐ[R] A') (e : B →ₐ[R] B')
    (hE : ∀ a, π' (E a) = e (π a)) (hh : E h = h')
    (x : (Subalgebra.center R B).comap π) (x' : (Subalgebra.center R B').comap π')
    (hx : (x' : A') = E x) (b : B) :
    e ((centerDividedDerivation π h hπ hcentral hregular hkernel x : Module.End R B) b) =
      (centerDividedDerivation π' h' hπ' hcentral' hregular' hkernel' x' : Module.End R B')
        (e b) := by
  obtain ⟨a, rfl⟩ := hπ b
  have ha := mul_liftedDividedCommutator π h hregular hkernel x a
  rw [centerDividedDerivation_apply_of_commutator_eq π h hπ hcentral hregular hkernel x ha, ← hE,
    ← hE]
  refine (centerDividedDerivation_apply_of_commutator_eq π' h' hπ' hcentral' hregular' hkernel' x'
    ?_).symm
  rw [← hh, hx, ← map_mul, ha, map_sub, map_mul, map_mul]

/-- **Compatibility with isomorphisms of deformations.** Let `E : A ≃ A'` and `e : B ≃ B'` be
isomorphisms compatible with the specializations and the parameters. Conjugation by `e` carries the
derivation given by the lift `x` to the one given by the lift `E x`. -/
theorem derivationLieAlgebraCongr_centerDividedDerivation (E : A ≃ₐ[R] A') (e : B ≃ₐ[R] B')
    (hE : ∀ a, π' (E a) = e (π a)) (hh : E h = h')
    (x : (Subalgebra.center R B).comap π) (x' : (Subalgebra.center R B').comap π')
    (hx : (x' : A') = E x) :
    derivationLieAlgebraCongr e.toLinearEquiv (map_mul e)
        (centerDividedDerivation π h hπ hcentral hregular hkernel x) =
      centerDividedDerivation π' h' hπ' hcentral' hregular' hkernel' x' := by
  ext b
  obtain ⟨b, rfl⟩ := e.surjective b
  refine (derivationLieAlgebraCongr_apply _ _ _ _).trans ?_
  simpa using map_centerDividedDerivation_apply π h hπ hcentral hregular hkernel π' h' hπ'
    hcentral' hregular' hkernel' (E : A →ₐ[R] A') (e : B →ₐ[R] B') hE hh x x' hx b

end Functoriality

end AlgHom
