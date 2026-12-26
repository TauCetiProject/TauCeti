/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm

/-!
# The sign action of the coweight lattice

Let `D` be a Cartan datum with coweight lattice `Y`. An element `y ∈ Y` acts on the quantized
enveloping algebra by the automorphism that multiplies `Eᵢ` and `Fᵢ` by `(-1)^⟨αᵢ, y⟩` and fixes
every `K_z`. The action factors through `Y / 2Y`, multiplies a homogeneous element of degree `c` by
`(-1)^⟨∑ cᵢ αᵢ, y⟩`, and preserves Lusztig's integral form. It is the action through which sign
operators commute with the quantized enveloping algebra in the comparison of the parameters `q` and
`-q`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.SignGroup Y`: the group `Y / 2Y`, written multiplicatively.
* `TauCeti.QuantizedEnvelopingAlgebra.rootSigns D R`: the signs `(-1)^⟨αᵢ, y⟩` in a ring `R`.
* `TauCeti.QuantizedEnvelopingAlgebra.signAut D q`: the action of `Y / 2Y` on the quantized
  enveloping algebra.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormSignAut D K`: the action of `Y / 2Y` on the
  integral form.

Both actions are also instances of `MulSemiringAction`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.signAut_mk_of_mem_gradedPiece`: the action on homogeneous
  elements.
* `TauCeti.QuantizedEnvelopingAlgebra.coe_signGroup_smul`: the two actions agree on the integral
  form.
-/

public section

noncomputable section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-! ### The signs of the roots -/

/-- The group `Y / 2Y`, written multiplicatively. -/
abbrev SignGroup (Y : Type*) [AddCommGroup Y] : Type _ :=
  Multiplicative Y ⧸ (powMonoidHom 2 : Multiplicative Y →* Multiplicative Y).range

/-- Every element of `Y / 2Y` has square one. -/
theorem signGroup_mul_self (g : SignGroup Y) : g * g = 1 := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective g
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
  exact ⟨y, by rw [powMonoidHom_apply, pow_two]⟩

/-- The signs `(-1)^⟨αᵢ, y⟩` in a ring `R`, as a homomorphism on `Y / 2Y`. -/
def rootSigns (D : CartanDatum ι X Y) (R : Type*) [Ring R] : SignGroup Y →* (ι → Rˣ) :=
  QuotientGroup.lift _
    { toFun := fun y i => (-1) ^ D.pairing (D.root i) y.toAdd
      map_one' := by ext; simp
      map_mul' := fun y z => by ext; simp [zpow_add] } <| by
    rintro _ ⟨y, rfl⟩
    ext i
    simp [zpow_mul]

@[simp]
theorem rootSigns_mk (D : CartanDatum ι X Y) (R : Type*) [Ring R] (y : Multiplicative Y) (i : ι) :
    rootSigns D R (y : SignGroup Y) i = (-1) ^ D.pairing (D.root i) y.toAdd := (rfl)

/-- Ring homomorphisms preserve the signs of the roots. -/
@[simp]
theorem map_rootSigns (D : CartanDatum ι X Y) {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (g : SignGroup Y) (i : ι) :
    Units.map (φ : R →* S) (rootSigns D R g i) = rootSigns D S g i := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective g
  rw [rootSigns_mk, rootSigns_mk, map_zpow]
  congr 1
  ext
  simp

variable [DecidableEq ι] {D : CartanDatum ι X Y} {K : Type*} [Field K]

/-! ### The action on the quantized enveloping algebra -/

variable (D) in
/-- The action of `Y / 2Y` on the quantized enveloping algebra by signs: the class of `y`
multiplies `Eᵢ` and `Fᵢ` by `(-1)^⟨αᵢ, y⟩` and fixes every `K_z`. -/
def signAut (q : K) : SignGroup Y →*
    (QuantizedEnvelopingAlgebra D q ≃ₐ[K] QuantizedEnvelopingAlgebra D q) where
  toFun g := rescale D q (rootSigns D K g)
  map_one' := by
    apply AlgEquiv.coe_toAlgHom_injective
    ext <;> simp
  map_mul' g h := by
    apply AlgEquiv.coe_toAlgHom_injective
    ext <;> simp [smul_smul, mul_comm]

/-- The sign action is a diagonal rescaling of the generators. -/
theorem signAut_apply (q : K) (g : SignGroup Y) (x : QuantizedEnvelopingAlgebra D q) :
    signAut D q g x = rescale D q (rootSigns D K g) x := (rfl)

@[simp]
theorem signAut_mk_e (q : K) (y : Multiplicative Y) (i : ι) :
    signAut D q y (e D q i) = (-1 : K) ^ D.pairing (D.root i) y.toAdd • e D q i := by
  simp [signAut_apply]

@[simp]
theorem signAut_mk_f (q : K) (y : Multiplicative Y) (i : ι) :
    signAut D q y (f D q i) = (-1 : K) ^ D.pairing (D.root i) y.toAdd • f D q i := by
  simp [signAut_apply, ← inv_zpow]

@[simp]
theorem signAut_k (q : K) (g : SignGroup Y) (z : Y) : signAut D q g (k D q z) = k D q z := by
  rw [signAut_apply, rescale_k]

/-- The class of `y` in `Y / 2Y` multiplies a homogeneous element of degree `c` by
`(-1)^⟨∑ cᵢ αᵢ, y⟩`. -/
theorem signAut_mk_of_mem_gradedPiece {q : K} (y : Multiplicative Y) {c : ι →₀ ℤ}
    {x : QuantizedEnvelopingAlgebra D q} (hx : x ∈ gradedPiece D q c) :
    signAut D q y x =
      (-1 : K) ^ D.pairing (Finsupp.linearCombination ℤ D.root c) y.toAdd • x := by
  have h (S : Finset ι) (n : ι → ℤ) : (-1 : K) ^ ∑ i ∈ S, n i = ∏ i ∈ S, (-1) ^ n i := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons i S hi ih =>
      rw [Finset.sum_cons, Finset.prod_cons, zpow_add₀ (neg_ne_zero.2 one_ne_zero), ih]
  rw [signAut_apply, rescale_of_mem_gradedPiece _ hx, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, LinearMap.sum_apply, h]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [zpow_mul, mul_comm (c i)]

/-- The sign action of `Y / 2Y` on the quantized enveloping algebra, `signAut`. -/
instance signGroupMulSemiringAction (q : K) :
    MulSemiringAction (SignGroup Y) (QuantizedEnvelopingAlgebra D q) :=
  MulSemiringAction.compHom _ (signAut D q)

theorem signGroup_smul_def {q : K} (g : SignGroup Y) (x : QuantizedEnvelopingAlgebra D q) :
    g • x = signAut D q g x := (rfl)

instance signGroup_smulCommClass (q : K) :
    SMulCommClass (SignGroup Y) K (QuantizedEnvelopingAlgebra D q) where
  smul_comm g c x := by rw [signGroup_smul_def, signGroup_smul_def, map_smul]

/-! ### The action on the integral form -/

variable [Algebra ℤ[T;T⁻¹] K]

variable (D K) in
/-- The action of `Y / 2Y` on the integral form by signs: the class of `y` multiplies `Eᵢ^(n)` and
`Fᵢ^(n)` by `(-1)^(n⟨αᵢ, y⟩)` and fixes the toral part. -/
def integralFormSignAut : SignGroup Y →* (integralForm D K ≃ₐ[ℤ[T;T⁻¹]] integralForm D K) where
  toFun g := integralFormRescale D K (rootSigns D ℤ[T;T⁻¹] g)
  map_one' := AlgEquiv.ext fun x => Subtype.ext <| by
    rw [coe_integralFormRescale]
    simp only [map_rootSigns]
    rw [← signAut_apply, map_one, AlgEquiv.one_apply, AlgEquiv.one_apply]
  map_mul' g h := AlgEquiv.ext fun x => Subtype.ext <| by
    rw [AlgEquiv.mul_apply]
    simp only [coe_integralFormRescale, map_rootSigns]
    rw [← signAut_apply, ← signAut_apply, ← signAut_apply, map_mul, AlgEquiv.mul_apply]

/-- The sign action on the integral form is a diagonal rescaling of the generators. -/
theorem integralFormSignAut_apply (g : SignGroup Y) (x : integralForm D K) :
    integralFormSignAut D K g x = integralFormRescale D K (rootSigns D ℤ[T;T⁻¹] g) x := (rfl)

/-- The sign action on the integral form is the restriction of `signAut`. -/
@[simp]
theorem coe_integralFormSignAut (g : SignGroup Y) (x : integralForm D K) :
    (integralFormSignAut D K g x : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      signAut D (laurentParameter K) g x := by
  rw [integralFormSignAut_apply, coe_integralFormRescale, signAut_apply]
  simp only [map_rootSigns]

/-- The sign action of `Y / 2Y` on the integral form, `integralFormSignAut`. -/
instance integralFormSignGroupMulSemiringAction :
    MulSemiringAction (SignGroup Y) (integralForm D K) :=
  MulSemiringAction.compHom _ (integralFormSignAut D K)

theorem integralForm_signGroup_smul_def (g : SignGroup Y) (x : integralForm D K) :
    g • x = integralFormSignAut D K g x := (rfl)

/-- The inclusion of the integral form commutes with the sign actions. -/
@[simp]
theorem coe_signGroup_smul (g : SignGroup Y) (x : integralForm D K) :
    ((g • x : integralForm D K) : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      g • (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) := by
  rw [integralForm_signGroup_smul_def, coe_integralFormSignAut, signGroup_smul_def]

instance integralForm_signGroup_smulCommClass :
    SMulCommClass (SignGroup Y) ℤ[T;T⁻¹] (integralForm D K) where
  smul_comm g a x := by
    rw [integralForm_signGroup_smul_def, integralForm_signGroup_smul_def, map_smul]

end TauCeti.QuantizedEnvelopingAlgebra
