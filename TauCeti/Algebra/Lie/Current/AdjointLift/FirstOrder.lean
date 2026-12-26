/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.FirstOrderPoint
public import TauCeti.Algebra.Lie.Current.AdjointLift.Enveloping
public import TauCeti.Algebra.Lie.Current.OrderQuotient.Adjoint
public import TauCeti.Algebra.Lie.Derivation.FirstOrder

/-!
# The derivative of the action of the loop group

Let `G` be an affine group over a commutative ring `R` with coordinate Hopf algebra `H` and finite
projective cotangent space, let `𝔤` be its Lie algebra, and let `e ∈ R` have square zero. A formal
current `x ∈ 𝔤⸨t⸩` gives the first-order loop `1 + e x ∈ G(R⸨t⸩)`
(`TauCeti.CurrentAlgebra.firstOrderLoop`). This file computes the affine action of these loops, and
so, for `R` an algebra over the dual numbers and `e = ε`, the derivative at the identity of the
action of the loop group.

* On currents, `Ad (1 + e x) u = u + e ⁅x, u⁆`, and `dlog (1 + e x) = e x′`
  (`TauCeti.CurrentAlgebra.loopAdjoint_firstOrderLoop`,
  `TauCeti.CurrentAlgebra.loopLogDeriv_firstOrderLoop`).
* Every invariant form is preserved by the first-order loops
  (`TauCeti.CurrentAlgebra.firstOrderLoop_mem_adjointFormStabilizer`), without any condition on the
  components of `G`.
* On the enveloping algebra `U = U(ĝ) / (ι K - a)`, the loop `1 + e x` acts by `1 + e [ι(x), -]`:
  **the derivative of the loop action is the inner derivation of the current**
  (`TauCeti.CurrentAlgebra.envelopingAut_firstOrderLoop`). The central term of the commutator
  `[ι(x), ι(u)]` is the derivative of the term `-a Res Φ(dlog g, Ad g u)` of the affine action. The
  same holds on the completion `lim_N U / I_N`
  (`TauCeti.CurrentAlgebra.completedEnvelopingAut_firstOrderLoop`).
* For `x` without poles, `1 + e x` preserves the left ideals `I_N`, and the map it induces on the
  congruence quotient `U / I_N` is `1 + e ad(x)`, for the adjoint action
  `ad(x) = left(x) - right(x)` (`TauCeti.CurrentAlgebra.mk_envelopingAut_firstOrderLoop`).

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, pp. 29–30, for the action of the loop group on the affine Kac–Moody algebra.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §20.2, pp. 121–122, for weakly equivariant objects.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open TauCeti.UniversalEnvelopingAlgebra WithConv
open LieAlgebra.ofTwoCocycle (centralElement envelopingι algHom_ext_envelopingι)

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- `R`-algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

-- The commutator bracket on an associative algebra, used by inner derivations.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  (e : R) (he : e * e = 0)

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)
local notation "C" => currentAlgebra R 𝔤
local notation "E" => Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := R⸨X⸩)

/-! ### First-order loops -/

/-- **The first-order loop** `1 + e x` of a current `x`, for a scalar `e` of square zero. -/
def firstOrderLoop (x : currentAlgebra R (Module.Dual R (Bialgebra.CotangentSpace R H))) :
    WithConv (H →ₐ[R] R⸨X⸩) :=
  Derivation.firstOrderPoint (algebraMap R R⸨X⸩ e) (by rw [← map_mul, he, map_zero]) (E x)

/-- The first-order loop of a current is the first-order point of the corresponding tangent
vector. -/
theorem firstOrderLoop_def (x : C) : firstOrderLoop e he x =
    Derivation.firstOrderPoint (algebraMap R R⸨X⸩ e) (by rw [← map_mul, he, map_zero]) (E x) :=
  (rfl)

/-- The loop `1 + e 0` is the identity. -/
@[simp]
theorem firstOrderLoop_zero : firstOrderLoop e he (0 : C) = 1 := by
  rw [firstOrderLoop, map_zero, Derivation.firstOrderPoint_zero]

/-- Currents add as first-order loops multiply. -/
@[simp]
theorem firstOrderLoop_add (x y : C) :
    firstOrderLoop e he (x + y) = firstOrderLoop e he x * firstOrderLoop e he y := by
  rw [firstOrderLoop, map_add, Derivation.firstOrderPoint_add, ← firstOrderLoop_def,
    ← firstOrderLoop_def]

/-- The first-order loop of `-x` is the inverse of that of `x`. -/
@[simp]
theorem firstOrderLoop_neg (x : C) : firstOrderLoop e he (-x) = (firstOrderLoop e he x)⁻¹ := by
  rw [firstOrderLoop, map_neg, Derivation.firstOrderPoint_neg, ← firstOrderLoop_def]

/-- **The adjoint action of a first-order loop**: `Ad (1 + e x) u = u + e ⁅x, u⁆`. -/
@[simp]
theorem loopAdjoint_firstOrderLoop (x u : C) :
    loopAdjoint R H (firstOrderLoop e he x) u = u + e • ⁅x, u⁆ := by
  apply (E).injective
  rw [tangentScalarExtensionEquiv_loopAdjoint, firstOrderLoop_def,
    Derivation.adDerivation_firstOrderPoint, map_add,
    ← Derivation.tangentScalarExtensionEquiv_bracket, ← map_smul, algebraMap_smul]

/-- **The logarithmic derivative of a first-order loop**: `dlog (1 + e x) = e x′`. -/
@[simp]
theorem loopLogDeriv_firstOrderLoop (x : C) :
    loopLogDeriv R H (firstOrderLoop e he x) = e • vectorFieldDerivation R 𝔤 1 x := by
  apply (E).injective
  rw [tangentScalarExtensionEquiv_loopLogDeriv, firstOrderLoop_def,
    Derivation.pointRightLogDeriv_firstOrderPoint _ _ _
      (by rw [Derivation.map_algebraMap, mul_zero]),
    ← map_smul, algebraMap_smul, ← map_smul,
    ← tangentScalarExtensionEquiv_vectorFieldDerivation_one]

variable {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}

/-- **First-order loops preserve every invariant form.** -/
theorem firstOrderLoop_mem_adjointFormStabilizer
    (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H))) (x : C) :
    firstOrderLoop e he x ∈ Derivation.adjointFormStabilizer R⸨X⸩ Φ := by
  rw [mem_adjointFormStabilizer_iff_loopAdjoint]
  intro u v
  have hinv := hΦ.baseChange R⸨X⸩ x u v
  rw [loopAdjoint_firstOrderLoop, loopAdjoint_firstOrderLoop, ← algebraMap_smul R⸨X⸩ e ⁅x, u⁆,
    ← algebraMap_smul R⸨X⸩ e ⁅x, v⁆]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_smul, ← map_mul, he,
    map_zero, zero_smul, add_zero, smul_add, hinv, smul_neg]
  abel

/-! ### The action on the enveloping algebra -/

section Enveloping

variable (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H))) (hΦs : Φ.IsSymm)
  (a : R)

local notation "c" => twoCocycleOfBilinear R 𝔤 Φ hΦ hΦs
local notation "UK" => CentralQuotient R (centralElement c) a

/-- **The derivative of the loop action on `U(ĝ) / (ι K - a)` is the inner derivation**: the
first-order loop `1 + e x` acts by the automorphism `1 + e [ι(x), -]`. -/
theorem envelopingAut_firstOrderLoop (x : C) :
    (loopMaurerCartanAction R H Φ).envelopingAut hΦ hΦs a
        ⟨firstOrderLoop e he x, firstOrderLoop_mem_adjointFormStabilizer e he hΦ x⟩ =
      derivationLieAlgebra.firstOrderAlgEquiv e he (innerDerivation R (envelopingι c a x)) := by
  refine AlgEquiv.coe_toAlgHom_injective (algHom_ext_envelopingι _ a fun u ↦ ?_)
  -- The central term is `-Res Φ(x′, u) = Res Φ(x, u′)`, the residue cocycle of `x` and `u`.
  have hres : residueProductPairing R 𝔤 Φ (vectorFieldDerivation R 𝔤 1 x) u =
      -residuePairing R 𝔤 Φ x u := by
    rw [residuePairing_eq_neg_swap R 𝔤 hΦs, neg_neg, residuePairing_eq_residueProductPairing,
      ← (isSymm_residueProductPairing R 𝔤 hΦs).eq u]
  simp only [AlgEquiv.coe_toAlgHom, MaurerCartanAction.envelopingAut_envelopingι,
    loopMaurerCartanAction_toMonoidHom_apply, loopMaurerCartanAction_logDeriv,
    loopAdjoint_firstOrderLoop, loopLogDeriv_firstOrderLoop,
    derivationLieAlgebra.firstOrderAlgEquiv_apply, coe_innerDerivation, LieAlgebra.ad_apply,
    Ring.lie_def, envelopingι_mul_sub_mul_residuePairing]
  simp only [map_add, map_smul, LinearMap.smul_apply, smul_add, smul_smul, he, zero_smul, add_zero,
    hres, smul_neg, mul_neg, map_neg, sub_neg_eq_add, add_assoc]
  rw [mul_smul_comm, smul_eq_mul, map_mul, ← Algebra.smul_def]

/-- **The derivative of the loop action on the completion `lim_N U / I_N`** is the inner derivation
of the image of the current. -/
theorem completedEnvelopingAut_firstOrderLoop (x : C) :
    (loopMaurerCartanAction R H Φ).completedEnvelopingAut hΦ hΦs a
        ⟨firstOrderLoop e he x, firstOrderLoop_mem_adjointFormStabilizer e he hΦ x⟩ =
      derivationLieAlgebra.firstOrderAlgEquiv e he
        (innerDerivation R (toCompletedEnveloping Φ hΦ hΦs a (envelopingι c a x))) := by
  refine AlgEquiv.coe_toAlgHom_injective
    (MaurerCartanAction.eq_completedEnvelopingAut _ _ _ _ ?_ fun u ↦ ?_).symm
  · -- Multiplication in the completion is continuous, and so is `y ↦ y + e [ι(x), y]`.
    refine Continuous.congr (f := fun y ↦ y + algebraMap R (CompletedEnveloping Φ hΦ hΦs a) e *
      (toCompletedEnveloping Φ hΦ hΦs a (envelopingι c a x) * y -
        y * toCompletedEnveloping Φ hΦ hΦs a (envelopingι c a x))) (by fun_prop) fun y ↦ ?_
    rw [← Algebra.smul_def, AlgEquiv.coe_toAlgHom,
      derivationLieAlgebra.firstOrderAlgEquiv_apply, coe_innerDerivation, LieAlgebra.ad_apply,
      Ring.lie_def]
  · -- On a current, both sides are the image of the action on `U`.
    rw [← MaurerCartanAction.envelopingAut_envelopingι, envelopingAut_firstOrderLoop]
    simp only [AlgEquiv.coe_toAlgHom, derivationLieAlgebra.firstOrderAlgEquiv_apply,
      coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, map_add, map_smul, map_sub, map_mul]

/-- **The derivative of the action of the loops without poles on the congruence quotient** `U / I_M`
is the adjoint action `ad(x) = left(x) - right(x)`: the class of `(1 + e x) · b` is `q + e ad(x) q`,
for `q` the class of `b`. -/
theorem mk_envelopingAut_firstOrderLoop (M : ℤ) (x : orderLieSubalgebra R 𝔤 0) (b : UK) :
    (Submodule.Quotient.mk ((loopMaurerCartanAction R H Φ).envelopingAut hΦ hΦs a
        ⟨firstOrderLoop e he x, firstOrderLoop_mem_adjointFormStabilizer e he hΦ x⟩ b) :
          UK ⧸ orderLeftIdeal Φ hΦ hΦs a M) =
      Submodule.Quotient.mk b +
        e • orderQuotientAdjoint Φ hΦ hΦs a M x (Submodule.Quotient.mk b) := by
  rw [envelopingAut_firstOrderLoop, orderQuotientAdjoint_mk, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_add, derivationLieAlgebra.firstOrderAlgEquiv_apply, coe_innerDerivation,
    LieAlgebra.ad_apply, Ring.lie_def]

/-- A first-order loop without poles preserves every left ideal `I_M`. -/
theorem envelopingAut_firstOrderLoop_mem_orderLeftIdeal {M : ℤ} {x : C}
    (hx : x ∈ orderSubmodule R 𝔤 0) {b : UK} (hb : b ∈ orderLeftIdeal Φ hΦ hΦs a M) :
    (loopMaurerCartanAction R H Φ).envelopingAut hΦ hΦs a
        ⟨firstOrderLoop e he x, firstOrderLoop_mem_adjointFormStabilizer e he hΦ x⟩ b ∈
      orderLeftIdeal Φ hΦ hΦs a M := by
  rw [envelopingAut_firstOrderLoop, derivationLieAlgebra.firstOrderAlgEquiv_apply,
    coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def]
  exact add_mem hb (Submodule.smul_of_tower_mem _ e
    (sub_mem (Ideal.mul_mem_left _ _ hb) (mul_envelopingι_mem_orderLeftIdeal hx hb)))

end Enveloping

end TauCeti.CurrentAlgebra
