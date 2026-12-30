/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading

import TauCeti.Algebra.BigOperators.ZPow

/-!
# The sign action of the coweight lattice

Let `D` be a Cartan datum with coweight lattice `Y`. An element `y ∈ Y` acts on the quantized
enveloping algebra by the automorphism that multiplies `Eᵢ` and `Fᵢ` by `(-1)^⟨αᵢ, y⟩` and fixes
every `K_z`. The action factors through `Y / 2Y` and multiplies a homogeneous element of degree `c`
by `(-1)^⟨∑ cᵢ αᵢ, y⟩`. It is the action through which sign operators commute with the quantized
enveloping algebra in the comparison of the parameters `q` and `-q`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.SignGroup Y`: the group `Y / 2Y`, written multiplicatively, as
  the group of square classes `powerClassQuotient (Multiplicative Y) 2`.
* `TauCeti.QuantizedEnvelopingAlgebra.rootSigns D R`: the signs `(-1)^⟨αᵢ, y⟩` in a ring `R`.
* `TauCeti.QuantizedEnvelopingAlgebra.signAut D q`: the action of `Y / 2Y` on the quantized
  enveloping algebra. It is also an instance of `MulSemiringAction`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.signAut_mk_of_mem_gradedPiece`: the action on homogeneous
  elements.
-/

public section

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-! ### The signs of the roots -/

/-- The group `Y / 2Y`, written multiplicatively. -/
abbrev SignGroup (Y : Type*) [AddCommGroup Y] : Type _ :=
  powerClassQuotient (Multiplicative Y) 2

/-- Every element of `Y / 2Y` has square one. -/
@[simp]
theorem signGroup_mul_self (g : SignGroup Y) : g * g = 1 := by
  simpa only [pow_two] using powerClassQuotient_pow_eq_one 2 g

/-- Every element of `Y / 2Y` is its own inverse. -/
@[simp]
theorem signGroup_inv (g : SignGroup Y) : g⁻¹ = g :=
  inv_eq_of_mul_eq_one_left (signGroup_mul_self g)

/-- The signs `(-1)^⟨αᵢ, y⟩` in a ring `R`, as a homomorphism on `Y / 2Y`. -/
def rootSigns (D : CartanDatum ι X Y) (R : Type*) [Ring R] : SignGroup Y →* (ι → Rˣ) :=
  powerClassLift (n := 2) (MonoidHom.pi fun i =>
    (zpowersHom Rˣ (-1)).comp (D.pairing (D.root i)).toAddMonoidHom.toMultiplicative) fun y => by
    ext i
    simp [zpow_mul]

@[simp]
theorem rootSigns_mk (D : CartanDatum ι X Y) (R : Type*) [Ring R] (y : Multiplicative Y) (i : ι) :
    rootSigns D R (y : SignGroup Y) i = (-1) ^ D.pairing (D.root i) y.toAdd := by
  simp [rootSigns]

/-- Ring homomorphisms preserve the signs of the roots. -/
@[simp]
theorem map_rootSigns (D : CartanDatum ι X Y) {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (g : SignGroup Y) (i : ι) :
    Units.map (φ : R →* S) (rootSigns D R g i) = rootSigns D S g i := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective g
  rw [rootSigns_mk, rootSigns_mk, map_zpow, Units.map_neg_one φ]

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

/-- The sign action of an element of `Y / 2Y` is an involution. -/
@[simp]
theorem signAut_signAut (q : K) (g : SignGroup Y) (x : QuantizedEnvelopingAlgebra D q) :
    signAut D q g (signAut D q g x) = x := by
  rw [← AlgEquiv.mul_apply, ← map_mul, signGroup_mul_self, map_one, AlgEquiv.one_apply]

/-- The sign action of an element of `Y / 2Y` is its own inverse. -/
@[simp]
theorem signAut_symm (q : K) (g : SignGroup Y) : (signAut D q g).symm = signAut D q g :=
  AlgEquiv.ext fun x => (AlgEquiv.symm_apply_eq _).2 (signAut_signAut q g x).symm

/-- The class of `y` in `Y / 2Y` multiplies a homogeneous element of degree `c` by
`(-1)^⟨∑ cᵢ αᵢ, y⟩`. -/
theorem signAut_mk_of_mem_gradedPiece {q : K} (y : Multiplicative Y) {c : ι →₀ ℤ}
    {x : QuantizedEnvelopingAlgebra D q} (hx : x ∈ gradedPiece D q c) :
    signAut D q y x =
      (-1 : K) ^ D.pairing (Finsupp.linearCombination ℤ D.root c) y.toAdd • x := by
  have h := Finset.prod_zpow_eq_zpow_sum_of_isUnit c.support (isUnit_neg_one : IsUnit (-1 : K))
    fun i => c i * D.pairing (D.root i) y.toAdd
  have hc : D.pairing (Finsupp.linearCombination ℤ D.root c) y.toAdd =
      ∑ i ∈ c.support, c i * D.pairing (D.root i) y.toAdd := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [signAut_apply, rescale_of_mem_gradedPiece _ hx, hc, ← h]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [zpow_mul, mul_comm (c i)]

/-- The sign action of `Y / 2Y` on the quantized enveloping algebra, `signAut`. -/
instance signGroupMulSemiringAction (q : K) :
    MulSemiringAction (SignGroup Y) (QuantizedEnvelopingAlgebra D q) :=
  MulSemiringAction.compHom _ (signAut D q)

/-- The sign action, as a scalar action, is given by `signAut`. -/
@[simp]
theorem signGroup_smul_def {q : K} (g : SignGroup Y) (x : QuantizedEnvelopingAlgebra D q) :
    g • x = signAut D q g x := (rfl)

instance signGroup_smulCommClass (q : K) :
    SMulCommClass (SignGroup Y) K (QuantizedEnvelopingAlgebra D q) :=
  SMul.comp.smulCommClass (signAut D q)

end TauCeti.QuantizedEnvelopingAlgebra
