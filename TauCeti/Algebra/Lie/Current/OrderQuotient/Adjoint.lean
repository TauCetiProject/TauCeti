/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.LeftIdeal

/-!
# The adjoint action of the positive currents on a congruence quotient

Let `U = U(ĝ) / (ι K - a)` be the enveloping algebra at the central value `a` of the residue
central extension of formal currents `L((t))`, and let `Q_M = U / I_M` be its congruence quotient,
where `I_M = U · ι(t^M L[[t]])`. Left multiplication makes `Q_M` a `U`-module. The positive currents
`x ∈ L[[t]]` also act on `Q_M` by right multiplication: `t^M L[[t]]` is an ideal of `L[[t]]` for
`M ≥ 0`, and the residue pairing vanishes on two currents without poles, so `I_M · ι(x) ⊆ I_M`
(`TauCeti.CurrentAlgebra.mul_envelopingι_mem_orderLeftIdeal`). Hence `[ι(x), -]` descends to `Q_M`,
where it is the difference

`ad(x) = left(x) - right(x)`

of the two multiplications (`TauCeti.CurrentAlgebra.orderQuotientAdjoint`). This is an action of the
Lie algebra `L[[t]]`, by derivations of the `U`-module `Q_M` over the inner derivations of `U`
(`TauCeti.CurrentAlgebra.orderQuotientAdjoint_smul`), and it is compatible with the projections
`Q_N → Q_M`.

The adjoint action differs from the given left action. It kills the class of `1`, on which `ι(x)`
acts by left multiplication as the class of `ι(x)`. Over a field, the operators
`ad(x)` and `left(x)` agree exactly when `x` has order at least `M`
(`TauCeti.CurrentAlgebra.orderQuotientAdjoint_eq_lsmul_iff`).

## Main definitions

* `TauCeti.CurrentAlgebra.orderQuotientMulRight`: right multiplication by a positive current, as an
  endomorphism of the `U`-module `U / I_M`.
* `TauCeti.CurrentAlgebra.orderQuotientAdjoint`: the adjoint action of the positive currents on
  `U / I_M`, as a homomorphism of Lie algebras.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §1.3.1 and §2.1.2, for the
  congruence-induced modules.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §20.2, pp. 121–122, for weakly equivariant objects. The adjoint action is the
  derivative of the conjugation action, which makes `U / I_M` such an object, and not the given left
  action.
-/

public section

noncomputable section

open scoped TensorProduct LaurentSeries
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι)

-- Match the coefficientwise algebra structure used by formal currents.
attribute [local instance 1100] HahnSeries.instAlgebra

-- The commutator bracket on the endomorphisms of a module.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

local notation "C" => currentAlgebra R L
local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "U" => CentralQuotient R (centralElement c) a

/-! ### Right multiplication by a positive current -/

variable {Φ hΦ hΦs a} in
/-- **Right multiplication by a positive current preserves the left ideals `I_M`**, for every
integer `M`. -/
theorem mul_envelopingι_mem_orderLeftIdeal {M : ℤ} {x : C} (hx : x ∈ orderSubmodule R L 0) {b : U}
    (hb : b ∈ orderLeftIdeal Φ hΦ hΦs a M) :
    b * envelopingι c a x ∈ orderLeftIdeal Φ hΦ hΦs a M := by
  rcases lt_or_ge M 0 with hM | hM
  · -- For `M < 0` the current `x` itself has order at least `M`.
    exact Ideal.mul_mem_left _ b
      (envelopingι_mem_orderLeftIdeal (orderSubmodule_antitone R L hM.le hx))
  · suffices h : orderLeftIdeal Φ hΦ hΦs a M ≤
        (orderLeftIdeal Φ hΦ hΦs a M).comap (LinearMap.toSpanSingleton U U (envelopingι c a x)) from
      h hb
    refine orderLeftIdeal_le_iff.mpr fun u hu ↦ ?_
    -- `ι(u) ι(x) = ι(x) ι(u) + ι(⁅u, x⁆)`, with no central term.
    have h := envelopingι_mul_sub_mul_residuePairing Φ hΦ hΦs a u x
    rw [residuePairing_eq_zero_of_mem_orderSubmodule_zero R L Φ
      (orderSubmodule_antitone R L hM hu) hx, mul_zero, map_zero, add_zero, sub_eq_iff_eq_add] at h
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul, h]
    refine add_mem (envelopingι_mem_orderLeftIdeal ?_)
      (Ideal.mul_mem_left _ _ (envelopingι_mem_orderLeftIdeal hu))
    simpa using lie_mem_orderSubmodule R L hu hx

/-- Right multiplication by the generator of a positive current `x`, as an endomorphism of the left
`U`-module `U / I_M`. -/
def orderQuotientMulRight (M : ℤ) (x : orderLieSubalgebra R L 0) :
    Module.End U (U ⧸ orderLeftIdeal Φ hΦ hΦs a M) :=
  Submodule.mapQ _ _ (LinearMap.toSpanSingleton U U (envelopingι c a x)) fun _ hb ↦
    mul_envelopingι_mem_orderLeftIdeal
      (by simpa using (mem_orderLieSubalgebra R L 0 _).mp x.property) hb

/-- Right multiplication by `x` sends the class of `b` to the class of `b * ι(x)`. -/
@[simp]
theorem orderQuotientMulRight_mk (M : ℤ) (x : orderLieSubalgebra R L 0) (b : U) :
    orderQuotientMulRight Φ hΦ hΦs a M x (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (b * envelopingι c a x) :=
  (rfl)

/-! ### The adjoint action -/

/-- The endomorphism `left(x) - right(x)` of `U / I_M`, before it is bundled as a homomorphism of
Lie algebras in `x`. -/
private def adjointEnd (M : ℤ) (x : orderLieSubalgebra R L 0) :
    Module.End R (U ⧸ orderLeftIdeal Φ hΦ hΦs a M) :=
  Algebra.lsmul R R (U ⧸ orderLeftIdeal Φ hΦ hΦs a M) (envelopingι c a x) -
    (orderQuotientMulRight Φ hΦ hΦs a M x).restrictScalars R

private theorem adjointEnd_mk (M : ℤ) (x : orderLieSubalgebra R L 0) (b : U) :
    adjointEnd Φ hΦ hΦs a M x (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (envelopingι c a x * b - b * envelopingι c a x) := by
  rw [adjointEnd, LinearMap.sub_apply, Algebra.lsmul_coe, LinearMap.restrictScalars_apply,
    orderQuotientMulRight_mk, Submodule.Quotient.mk_sub, ← smul_eq_mul (envelopingι c a x),
    Submodule.Quotient.mk_smul]

/-- **The adjoint action of the positive currents** `L[[t]]` on the congruence quotient `U / I_M`:
the difference `left(x) - right(x)` of left and right multiplication by the generator of `x`. It
sends the class of `b` to the class of `[ι(x), b]`. -/
def orderQuotientAdjoint (M : ℤ) :
    orderLieSubalgebra R L 0 →ₗ⁅R⁆ Module.End R (U ⧸ orderLeftIdeal Φ hΦ hΦs a M) where
  toFun := adjointEnd Φ hΦ hΦs a M
  map_add' x y := LinearMap.ext fun q ↦ by
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.add_apply]
    simp only [adjointEnd_mk, ← Submodule.Quotient.mk_add]
    congr 1
    rw [AddMemClass.coe_add, map_add, add_mul, mul_add]
    abel
  map_smul' r x := LinearMap.ext fun q ↦ by
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.smul_apply]
    simp only [adjointEnd_mk, ← Submodule.Quotient.mk_smul]
    congr 1
    rw [SetLike.val_smul, map_smul, RingHom.id_apply, smul_mul_assoc, mul_smul_comm, smul_sub]
  map_lie' {x y} := LinearMap.ext fun q ↦ by
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    -- The generators of two positive currents commute up to the generator of their bracket.
    have h := envelopingι_mul_sub_mul_residuePairing Φ hΦ hΦs a (x : C) y
    rw [residuePairing_eq_zero_of_mem_orderSubmodule_zero R L Φ
      (by simpa using (mem_orderLieSubalgebra R L 0 _).mp x.property)
      (by simpa using (mem_orderLieSubalgebra R L 0 _).mp y.property), mul_zero, map_zero,
      add_zero] at h
    rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp]
    simp only [adjointEnd_mk, ← Submodule.Quotient.mk_sub]
    congr 1
    rw [LieSubalgebra.coe_bracket, ← h]
    simp only [mul_sub, sub_mul, mul_assoc]
    abel

/-- The adjoint action is the difference of left and right multiplication. -/
theorem orderQuotientAdjoint_apply (M : ℤ) (x : orderLieSubalgebra R L 0)
    (q : U ⧸ orderLeftIdeal Φ hΦ hΦs a M) :
    orderQuotientAdjoint Φ hΦ hΦs a M x q =
      envelopingι c a x • q - orderQuotientMulRight Φ hΦ hΦs a M x q :=
  (rfl)

/-- The adjoint action of `x` sends the class of `b` to the class of the commutator of `ι(x)` and
`b`. -/
@[simp]
theorem orderQuotientAdjoint_mk (M : ℤ) (x : orderLieSubalgebra R L 0) (b : U) :
    orderQuotientAdjoint Φ hΦ hΦs a M x (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (envelopingι c a x * b - b * envelopingι c a x) :=
  adjointEnd_mk Φ hΦ hΦs a M x b

/-- The adjoint action kills the class of `1`. -/
theorem orderQuotientAdjoint_mk_one (M : ℤ) (x : orderLieSubalgebra R L 0) :
    orderQuotientAdjoint Φ hΦ hΦs a M x (Submodule.Quotient.mk 1) = 0 := by
  rw [orderQuotientAdjoint_mk, mul_one, one_mul, sub_self, Submodule.Quotient.mk_zero]

/-- **The Leibniz rule.** The adjoint action of `x` is a derivation of the `U`-module `U / I_M` over
the inner derivation `[ι(x), -]` of `U`. -/
theorem orderQuotientAdjoint_smul (M : ℤ) (x : orderLieSubalgebra R L 0) (b : U)
    (q : U ⧸ orderLeftIdeal Φ hΦ hΦs a M) :
    orderQuotientAdjoint Φ hΦ hΦs a M x (b • q) =
      (envelopingι c a x * b - b * envelopingι c a x) • q +
        b • orderQuotientAdjoint Φ hΦ hΦs a M x q := by
  rw [orderQuotientAdjoint_apply, orderQuotientAdjoint_apply, map_smul, sub_smul, mul_smul,
    mul_smul, smul_sub]
  abel

/-- The Leibniz rule on the generator of a current `u`: the commutator of `ι(x)` and `ι(u)` is
`ι(⁅x, u⁆) + a Res(x du)`. -/
theorem orderQuotientAdjoint_envelopingι_smul (M : ℤ) (x : orderLieSubalgebra R L 0) (u : C)
    (q : U ⧸ orderLeftIdeal Φ hΦ hΦs a M) :
    orderQuotientAdjoint Φ hΦ hΦs a M x (envelopingι c a u • q) =
      envelopingι c a ⁅(x : C), u⁆ • q + (a * residuePairing R L Φ x u) • q +
        envelopingι c a u • orderQuotientAdjoint Φ hΦ hΦs a M x q := by
  rw [orderQuotientAdjoint_smul, envelopingι_mul_sub_mul_residuePairing, add_smul, algebraMap_smul]

/-- The adjoint action is compatible with the projections `U / I_N → U / I_M` for `M ≤ N`. -/
theorem factor_orderQuotientAdjoint {M N : ℤ} (h : M ≤ N) (x : orderLieSubalgebra R L 0)
    (q : U ⧸ orderLeftIdeal Φ hΦ hΦs a N) :
    Submodule.factor (orderLeftIdeal_antitone Φ hΦ hΦs a h)
        (orderQuotientAdjoint Φ hΦ hΦs a N x q) =
      orderQuotientAdjoint Φ hΦ hΦs a M x
        (Submodule.factor (orderLeftIdeal_antitone Φ hΦ hΦs a h) q) := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [orderQuotientAdjoint_mk, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply, Submodule.factor_mk,
    Submodule.factor_mk, Submodule.mkQ_apply, Submodule.mkQ_apply, orderQuotientAdjoint_mk]

/-! ### Comparison with the left action -/

variable {Φ hΦ hΦs a} in
/-- **A current of order at least `M` acts on `U / I_M` through the adjoint action as it does by
left multiplication**: its right multiplication vanishes. -/
theorem orderQuotientAdjoint_apply_of_mem_orderSubmodule {M : ℤ} {x : orderLieSubalgebra R L 0}
    (hx : (x : C) ∈ orderSubmodule R L M) (q : U ⧸ orderLeftIdeal Φ hΦ hΦs a M) :
    orderQuotientAdjoint Φ hΦ hΦs a M x q = envelopingι c a x • q := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [orderQuotientAdjoint_apply, orderQuotientMulRight_mk, (Submodule.Quotient.mk_eq_zero _).mpr
    (Ideal.mul_mem_left _ b (envelopingι_mem_orderLeftIdeal hx)), sub_zero]

section Field

variable {K : Type*} [Field K] [LieAlgebra K L]
  (Ψ : LinearMap.BilinForm K L) (hΨ : Ψ.lieInvariant L) (hΨs : Ψ.IsSymm) (b : K)

/-- **The adjoint and the left action differ below order `M`.** Over a field, the adjoint action of
a positive current `x` on `U / I_M` is its left action exactly when `x` has order at least `M`. -/
theorem orderQuotientAdjoint_eq_lsmul_iff {M : ℤ} (x : orderLieSubalgebra K L 0) :
    orderQuotientAdjoint Ψ hΨ hΨs b M x = Algebra.lsmul K K
        (CentralQuotient K (centralElement (twoCocycleOfBilinear K L Ψ hΨ hΨs)) b ⧸
          orderLeftIdeal Ψ hΨ hΨs b M)
        (envelopingι (twoCocycleOfBilinear K L Ψ hΨ hΨs) b x) ↔
      (x : currentAlgebra K L) ∈ orderSubmodule K L M := by
  refine ⟨fun h ↦ ?_, fun hx ↦ LinearMap.ext fun q ↦
    orderQuotientAdjoint_apply_of_mem_orderSubmodule hx q⟩
  -- For `M < 0` every positive current has order at least `M`.
  rcases lt_or_ge M 0 with hM | hM
  · exact orderSubmodule_antitone K L hM.le
      (by simpa using (mem_orderLieSubalgebra K L 0 _).mp x.property)
  -- Compare the two actions on the class of `1`, which the adjoint action kills.
  have h₁ := LinearMap.congr_fun h (Submodule.Quotient.mk 1)
  rw [orderQuotientAdjoint_mk_one, Algebra.lsmul_coe] at h₁
  beta_reduce at h₁
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul,
    mul_one, eq_comm, Submodule.Quotient.mk_eq_zero] at h₁
  exact (envelopingι_mem_orderLeftIdeal_iff Ψ hΨ hΨs b hM _).mp h₁

end Field

end TauCeti.CurrentAlgebra
