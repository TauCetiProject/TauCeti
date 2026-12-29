/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.DividedCommutator.Basic
public import TauCeti.Algebra.Lie.Derivation.OuterCenter
public import TauCeti.RingTheory.Poisson.Cotangent
public import TauCeti.RingTheory.Poisson.DividedCommutator
import Mathlib.Topology.LocalAtTarget

/-!
# From differentials of the center to outer derivations

Let `π : A → B` be a surjective homomorphism of associative algebras whose kernel consists of
multiples of a central regular element `h`, and let `Z` be the center of `B`. A lift `x : A` of
`z : Z` gives the derivation `δ_x (π a) = π ((x * a - a * x) / h)` of `B`
(`AlgHom.centerDividedDerivation`), and another lift changes it by an inner derivation. So its class
in the outer derivations depends only on `z`. The class is a derivation in `z`, and therefore
defines a `Z`-linear map

`θ : Ω[Z⁄R] → OutDer_cont(B)`, `θ (dz) = [δ_x]`.

The center `Z` carries the Poisson bracket `{π x, π y} = π ((x * y - y * x) / h)`, which makes
`Ω[Z⁄R]` a Lie–Rinehart algebra. We prove that `θ` is a morphism of Lie–Rinehart algebras: it
preserves brackets, and the outer derivation `θ α` acts on `Z` by the Hamiltonian derivation of `α`.

Here `B` has a topology, and outer derivations are the continuous derivations modulo the inner ones.
The construction needs each `δ_x` to be continuous. This holds if `π` is a quotient map and
multiplication by `h` induces the topology of `A`
(`AlgHom.continuous_centerDividedDerivation`). If `π` is moreover open, `θ (dz)` depends
continuously on `z` (`AlgHom.continuous_cotangentToOuterDerivation_d`). For the discrete topologies
one obtains the purely algebraic statement.

The domain of `θ` is the module of algebraic Kähler differentials; no completion of it is taken. The
extension to continuous differentials is `AlgHom.completedDifferentialToOuterDerivation`.

## Main definitions

* `AlgHom.centerContinuousDividedDerivation`: the map `x ↦ δ_x` into the continuous derivations.
* `AlgHom.centerToOuterDerivation`: the derivation `z ↦ [δ_x]` from the center of `B` to the
  continuous outer derivations.
* `AlgHom.cotangentToOuterDerivation`: the morphism `θ` of Lie–Rinehart algebras.

## Main results

* `AlgHom.cotangentToOuterDerivation_d` and `AlgHom.centerToOuterDerivation_subalgebraComap`:
  `θ (dz)` is the class of `δ_x` for every lift `x` of `z`.
* `AlgHom.restrictCenter_cotangentToOuterDerivation`: the action of `θ α` on the center.
* `AlgHom.continuous_centerDividedDerivation_uncurry`: `δ_x b` is jointly continuous in `x` and `b`.
* `AlgHom.cotangentToOuterDerivation_d_eq_zero_iff`: if `π h = 0`, then `θ (dz) = 0` exactly when
  `z` has a lift whose commutators are all divisible by `h ^ 2`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4, where this map is considered for the completed enveloping algebra at the critical
  level.
-/

public section

namespace AlgHom

open TauCeti Topology

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (π : A →ₐ[R] B) (h : A) (hπ : Function.Surjective π) (hcentral : h ∈ Subalgebra.center R A)
  (hregular : IsLeftRegular h) (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)

section Continuity

variable [TopologicalSpace A] [TopologicalSpace B]

/-- If the topology of `A` is induced by multiplication by `h`, then `δ_x (π a)` depends
continuously on parameters on which the commutator of `x` and `a` depends continuously. -/
private theorem continuous_centerDividedDerivation_of_continuous_commutator (hcont : Continuous π)
    (hind : IsInducing (h * ·)) {T : Type*} [TopologicalSpace T]
    {x : T → (Subalgebra.center R B).comap π} {a : T → A}
    (hxa : Continuous fun t ↦ (x t : A) * a t - a t * x t) :
    Continuous fun t ↦
      (centerDividedDerivation π h hπ hcentral hregular hkernel (x t) : Module.End R B)
        (π (a t)) := by
  choose q hq using fun t ↦ exists_mul_eq_commutator_of_map_mem_center π h hkernel
    ((Subalgebra.mem_comap _ _ _).mp (x t).property) (a t)
  have hqc : Continuous q := hind.continuous_iff.mpr <| by simpa only [Function.comp_def, hq]
  exact (hcont.comp hqc).congr fun t ↦
    (centerDividedDerivation_apply_of_commutator_eq π h hπ hcentral hregular hkernel (x t)
      (hq t)).symm

variable [ContinuousSub A] [SeparatelyContinuousMul A]

/-- If the topology of `A` is induced by multiplication by `h` and `π` is a quotient map, then the
derivations of `B` given by divided commutators are continuous. -/
theorem continuous_centerDividedDerivation (hquot : IsQuotientMap π) (hind : IsInducing (h * ·))
    (x : (Subalgebra.center R B).comap π) :
    Continuous (centerDividedDerivation π h hquot.surjective hcentral hregular hkernel x :
      Module.End R B) :=
  hquot.continuous_iff.mpr <|
    continuous_centerDividedDerivation_of_continuous_commutator π h hquot.surjective hcentral
      hregular hkernel hquot.continuous hind
      ((continuous_const_mul (x : A)).sub (continuous_mul_const (x : A)))

/-- If the topology of `A` is induced by multiplication by `h` and `π` is continuous, then the
values of the derivation given by divided commutators with `x` depend continuously on `x`. -/
theorem continuous_centerDividedDerivation_apply (hcont : Continuous π) (hind : IsInducing (h * ·))
    (b : B) :
    Continuous fun x : (Subalgebra.center R B).comap π ↦
      (centerDividedDerivation π h hπ hcentral hregular hkernel x : Module.End R B) b := by
  obtain ⟨a, rfl⟩ := hπ b
  exact continuous_centerDividedDerivation_of_continuous_commutator π h hπ hcentral hregular hkernel
    hcont hind (((continuous_mul_const a).comp continuous_subtypeVal).sub
      ((continuous_const_mul a).comp continuous_subtypeVal))

omit [SeparatelyContinuousMul A] in
/-- If the topology of `A` is induced by multiplication by `h` and `π` is an open quotient map, then
the value at `b` of the derivation given by divided commutators with `x` depends continuously on the
pair `(x, b)`. -/
theorem continuous_centerDividedDerivation_uncurry [ContinuousMul A] (hopen : IsOpenQuotientMap π)
    (hind : IsInducing (h * ·)) :
    Continuous fun y : (Subalgebra.center R B).comap π × B ↦
      (centerDividedDerivation π h hopen.surjective hcentral hregular hkernel y.1 :
        Module.End R B) y.2 :=
  (IsOpenQuotientMap.id.prodMap hopen).isQuotientMap.continuous_iff.mpr <|
    continuous_centerDividedDerivation_of_continuous_commutator π h hopen.surjective hcentral
      hregular hkernel hopen.continuous hind (x := Prod.fst) (a := Prod.snd) (by fun_prop)

end Continuity

variable [TopologicalSpace B] [IsTopologicalAddGroup B] [ContinuousConstSMul R B]
  (hcont : ∀ x, Continuous
    (centerDividedDerivation π h hπ hcentral hregular hkernel x : Module.End R B))

/-- The map `AlgHom.centerDividedDerivation` with values in the continuous derivations. -/
noncomputable def centerContinuousDividedDerivation :
    (Subalgebra.center R B).comap π →ₗ[R] continuousDerivationLieAlgebra R B :=
  (centerDividedDerivation π h hπ hcentral hregular hkernel).codRestrict
    (continuousDerivationLieAlgebra R B).toSubmodule fun x ↦
      mem_continuousDerivationLieAlgebra.mpr (hcont x)

/-- The underlying derivation of `AlgHom.centerContinuousDividedDerivation` is the one given by
divided commutators. -/
@[simp]
theorem coe_centerContinuousDividedDerivation (x : (Subalgebra.center R B).comap π) :
    (centerContinuousDividedDerivation π h hπ hcentral hregular hkernel hcont x :
      derivationLieAlgebra R B) = centerDividedDerivation π h hπ hcentral hregular hkernel x :=
  (rfl)

/-- If the topology of `A` is induced by multiplication by `h` and `π` is continuous, then the
continuous derivation given by divided commutators with `x` depends continuously on `x`, for the
topology of pointwise convergence. -/
theorem continuous_centerContinuousDividedDerivation [TopologicalSpace A] [ContinuousSub A]
    [SeparatelyContinuousMul A] (hπc : Continuous π) (hind : IsInducing (h * ·)) :
    Continuous (centerContinuousDividedDerivation π h hπ hcentral hregular hkernel hcont) :=
  continuousDerivationLieAlgebra.continuous_iff.mpr
    (continuous_centerDividedDerivation_apply π h hπ hcentral hregular hkernel hπc hind)

variable [SeparatelyContinuousMul B]

/-- The class of the derivation given by divided commutators with a lift, as a linear map on the
lifts. -/
private noncomputable def liftToOuterDerivation :
    (Subalgebra.center R B).comap π →ₗ[R] ContinuousOuterDerivation R B :=
  (LieIdeal.mkQ (continuousInnerDerivation R :
    B →ₗ⁅R⁆ continuousDerivationLieAlgebra R B).idealRange).toLinearMap ∘ₗ
      centerContinuousDividedDerivation π h hπ hcentral hregular hkernel hcont

private theorem ker_le_ker_liftToOuterDerivation :
    LinearMap.ker (π.subalgebraComap (Subalgebra.center R B)).toLinearMap ≤
      LinearMap.ker (liftToOuterDerivation π h hπ hcentral hregular hkernel hcont) := by
  intro x hx
  have hx' : π (x : A) = 0 := by
    simpa using congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  obtain ⟨b, hb⟩ := hkernel x hx'
  refine LinearMap.mem_ker.mpr (ContinuousOuterDerivation.mkQ_eq_zero_iff.mpr ⟨π b, ?_⟩)
  apply Subtype.ext
  rw [coe_continuousInnerDerivation, coe_centerContinuousDividedDerivation,
    centerDividedDerivation_eq_innerDerivation π h hπ hcentral hregular hkernel hb.symm]

private noncomputable def centerToOuterDerivationLinear :
    Subalgebra.center R B →ₗ[R] ContinuousOuterDerivation R B :=
  (π.subalgebraComap (Subalgebra.center R B)).toLinearMap.liftOfSurjective
    (subalgebraComap_surjective hπ _)
    ⟨_, ker_le_ker_liftToOuterDerivation π h hπ hcentral hregular hkernel hcont⟩

private theorem centerToOuterDerivationLinear_apply (x : (Subalgebra.center R B).comap π) :
    centerToOuterDerivationLinear π h hπ hcentral hregular hkernel hcont
        (π.subalgebraComap (Subalgebra.center R B) x) =
      LieIdeal.mkQ _ (centerContinuousDividedDerivation π h hπ hcentral hregular hkernel hcont x) :=
  LinearMap.equivOfSurjective_apply (subalgebraComap_surjective hπ _)
    (ker_le_ker_liftToOuterDerivation π h hπ hcentral hregular hkernel hcont)

/-- **The outer derivation attached to a central element** of the specialization: the class of the
derivation given by divided commutators with any lift. It is a derivation in the central element. -/
noncomputable def centerToOuterDerivation :
    Derivation R (Subalgebra.center R B) (ContinuousOuterDerivation R B) :=
  .mk' (centerToOuterDerivationLinear π h hπ hcentral hregular hkernel hcont) fun z w ↦ by
    obtain ⟨x, rfl⟩ := subalgebraComap_surjective hπ (Subalgebra.center R B) z
    obtain ⟨y, rfl⟩ := subalgebraComap_surjective hπ (Subalgebra.center R B) w
    rw [← map_mul, centerToOuterDerivationLinear_apply, centerToOuterDerivationLinear_apply,
      centerToOuterDerivationLinear_apply, ← ContinuousOuterDerivation.mkQ_center_smul,
      ← ContinuousOuterDerivation.mkQ_center_smul, ← map_add]
    congr 1
    apply Subtype.ext
    simpa only [AddMemClass.coe_add, continuousDerivationLieAlgebra.coe_center_smul,
      coe_centerContinuousDividedDerivation] using
        centerDividedDerivation_mul π h hπ hcentral hregular hkernel x y

/-- The outer derivation attached to a central element is the class of the derivation given by
divided commutators with any lift. -/
@[simp]
theorem centerToOuterDerivation_subalgebraComap (x : (Subalgebra.center R B).comap π) :
    centerToOuterDerivation π h hπ hcentral hregular hkernel hcont
        (π.subalgebraComap (Subalgebra.center R B) x) =
      LieIdeal.mkQ _ (centerContinuousDividedDerivation π h hπ hcentral hregular hkernel hcont x) :=
  centerToOuterDerivationLinear_apply π h hπ hcentral hregular hkernel hcont x

/-- The outer derivation attached to `z` acts on the center by the bracket with `z`. -/
@[simp]
theorem restrictCenter_centerToOuterDerivation (z w : Subalgebra.center R B) :
    ContinuousOuterDerivation.restrictCenter R B
        (centerToOuterDerivation π h hπ hcentral hregular hkernel hcont z) w =
      centerDividedCommutator π h hπ hcentral hregular hkernel z w := by
  obtain ⟨x, rfl⟩ := subalgebraComap_surjective hπ (Subalgebra.center R B) z
  rw [centerToOuterDerivation_subalgebraComap, ContinuousOuterDerivation.restrictCenter_mkQ,
    coe_centerContinuousDividedDerivation, restrictCenter_centerDividedDerivation]

/-- The commutator of the outer derivations attached to `z` and `w` is the one attached to the
bracket of `z` and `w`. -/
theorem lie_centerToOuterDerivation (z w : Subalgebra.center R B) :
    ⁅centerToOuterDerivation π h hπ hcentral hregular hkernel hcont z,
        centerToOuterDerivation π h hπ hcentral hregular hkernel hcont w⁆ =
      centerToOuterDerivation π h hπ hcentral hregular hkernel hcont
        (centerDividedCommutator π h hπ hcentral hregular hkernel z w) := by
  obtain ⟨x, rfl⟩ := subalgebraComap_surjective hπ (Subalgebra.center R B) z
  obtain ⟨y, rfl⟩ := subalgebraComap_surjective hπ (Subalgebra.center R B) w
  have hx := (Subalgebra.mem_comap _ _ _).mp x.property
  have hy := (Subalgebra.mem_comap _ _ _).mp y.property
  obtain ⟨q, hq⟩ := exists_mul_eq_commutator_of_map_mem_center π h hkernel hx (y : A)
  have hqc := map_mem_center_of_mul_eq_commutator π h hπ hcentral hregular hkernel x y q hx hy hq
  let q' : (Subalgebra.center R B).comap π := ⟨q, (Subalgebra.mem_comap _ _ _).mpr hqc⟩
  have hbracket : centerDividedCommutator π h hπ hcentral hregular hkernel
      (π.subalgebraComap _ x) (π.subalgebraComap _ y) = π.subalgebraComap _ q' := by
    rw [← restrictCenter_centerDividedDerivation]
    apply Subtype.ext
    rw [derivationLieAlgebra.coe_restrictCenter_apply, subalgebraComap_coe_apply,
      subalgebraComap_coe_apply, centerDividedDerivation_apply_of_commutator_eq π h hπ hcentral
        hregular hkernel x hq]
  rw [hbracket, centerToOuterDerivation_subalgebraComap, centerToOuterDerivation_subalgebraComap,
    centerToOuterDerivation_subalgebraComap, ← LieHom.map_lie]
  congr 1
  apply Subtype.ext
  simpa only [LieSubalgebra.coe_bracket, coe_centerContinuousDividedDerivation] using
    lie_centerDividedDerivation π h hπ hcentral hregular hkernel hq

/-- **The morphism `θ` from differentials of the center to outer derivations.** It sends `dz` to the
class of the derivation given by divided commutators with any lift of `z`, and it is a morphism of
Lie–Rinehart algebras over the center from the cotangent Lie–Rinehart algebra of the bracket
`AlgHom.centerPoissonBracket`. -/
noncomputable def cotangentToOuterDerivation :
    LieRinehartAlgebra.Hom (.id R (Subalgebra.center R B))
      (centerPoissonBracket π h hπ hcentral hregular hkernel).Cotangent
      (ContinuousOuterDerivation R B) :=
  PoissonBracket.Cotangent.lift (centerToOuterDerivation π h hπ hcentral hregular hkernel hcont)
    (fun z w ↦ by rw [ContinuousOuterDerivation.lie_center_apply,
      restrictCenter_centerToOuterDerivation, centerPoissonBracket_apply])
    (fun z w ↦ by rw [lie_centerToOuterDerivation, centerPoissonBracket_apply])

/-- The value of `θ` at an exact differential. -/
@[simp]
theorem cotangentToOuterDerivation_d (z : Subalgebra.center R B) :
    cotangentToOuterDerivation π h hπ hcentral hregular hkernel hcont
        ((centerPoissonBracket π h hπ hcentral hregular hkernel).d z) =
      centerToOuterDerivation π h hπ hcentral hregular hkernel hcont z :=
  PoissonBracket.Cotangent.lift_d _ _ _ z

/-- **The anchor of `θ`**: the outer derivation `θ α` acts on the center by the Hamiltonian
derivation of `α`. -/
@[simp]
theorem restrictCenter_cotangentToOuterDerivation
    (α : (centerPoissonBracket π h hπ hcentral hregular hkernel).Cotangent) :
    ContinuousOuterDerivation.restrictCenter R B
        (cotangentToOuterDerivation π h hπ hcentral hregular hkernel hcont α) =
      LieRinehartAlgebra.anchor R (Subalgebra.center R B) _ α := by
  refine Derivation.ext fun z ↦ ?_
  rw [← ContinuousOuterDerivation.lie_center_apply, LieRinehartAlgebra.anchor_apply]
  exact ((cotangentToOuterDerivation π h hπ hcentral hregular hkernel hcont).apply_lie z α).symm

/-- If the parameter specializes to zero, then `θ (dz)` vanishes exactly when `z` has a lift all of
whose commutators are divisible by `h ^ 2`. -/
theorem cotangentToOuterDerivation_d_eq_zero_iff (hzero : π h = 0) (z : Subalgebra.center R B) :
    cotangentToOuterDerivation π h hπ hcentral hregular hkernel hcont
        ((centerPoissonBracket π h hπ hcentral hregular hkernel).d z) = 0 ↔
      ∃ x : A, π x = z ∧ ∀ a : A, ∃ q : A, h ^ 2 * q = x * a - a * x := by
  rw [cotangentToOuterDerivation_d]
  constructor
  · obtain ⟨x, rfl⟩ := subalgebraComap_surjective hπ (Subalgebra.center R B) z
    rw [centerToOuterDerivation_subalgebraComap, ContinuousOuterDerivation.mkQ_eq_zero_iff]
    rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := hπ b
    have hb' := congrArg Subtype.val hb
    rw [coe_continuousInnerDerivation, coe_centerContinuousDividedDerivation] at hb'
    have hmap : π (x - h * b) = π x := by rw [map_sub, map_mul, hzero, zero_mul, sub_zero]
    let y : (Subalgebra.center R B).comap π :=
      ⟨x - h * b, (Subalgebra.mem_comap _ _ _).mpr <| by
        rw [hmap]; exact (Subalgebra.mem_comap _ _ _).mp x.property⟩
    refine ⟨y, hmap.trans (subalgebraComap_coe_apply π _ x).symm,
      (centerDividedDerivation_eq_zero_iff π h hπ hcentral hregular hkernel hzero y).mp ?_⟩
    have hxy := centerDividedDerivation_eq_add_innerDerivation π h hπ hcentral hregular hkernel
      (x := y) (y := x) (sub_add_cancel (x : A) (h * b)).symm
    rwa [← hb', right_eq_add] at hxy
  · rintro ⟨x, hx, hdiv⟩
    let x' : (Subalgebra.center R B).comap π :=
      ⟨x, (Subalgebra.mem_comap _ _ _).mpr (hx ▸ z.property)⟩
    have hz : π.subalgebraComap (Subalgebra.center R B) x' = z :=
      Subtype.ext ((subalgebraComap_coe_apply π _ x').trans hx)
    have hzero' : centerContinuousDividedDerivation π h hπ hcentral hregular hkernel hcont x' = 0 :=
      Subtype.ext
        ((centerDividedDerivation_eq_zero_iff π h hπ hcentral hregular hkernel hzero x').mpr hdiv)
    rw [← hz, centerToOuterDerivation_subalgebraComap, hzero', map_zero]

/-- If `π` is an open quotient map and the topology of `A` is induced by multiplication by `h`, then
the outer derivation `θ (dz)` depends continuously on `z`. -/
theorem continuous_cotangentToOuterDerivation_d [TopologicalSpace A] [ContinuousSub A]
    [SeparatelyContinuousMul A] (hopen : IsOpenQuotientMap π) (hind : IsInducing (h * ·)) :
    Continuous fun z ↦ cotangentToOuterDerivation π h hπ hcentral hregular hkernel hcont
      ((centerPoissonBracket π h hπ hcentral hregular hkernel).d z) := by
  have hq : IsQuotientMap (π.subalgebraComap (Subalgebra.center R B)) := by
    rw [coe_subalgebraComap]
    exact (hopen.restrictPreimage _).isQuotientMap
  simp only [cotangentToOuterDerivation_d]
  refine hq.continuous_iff.mpr (((LieIdeal.isOpenQuotientMap_mkQ _).continuous.comp
    (continuous_centerContinuousDividedDerivation π h hπ hcentral hregular hkernel hcont
      hopen.continuous hind)).congr fun x ↦ ?_)
  exact (centerToOuterDerivation_subalgebraComap π h hπ hcentral hregular hkernel hcont x).symm

end AlgHom
