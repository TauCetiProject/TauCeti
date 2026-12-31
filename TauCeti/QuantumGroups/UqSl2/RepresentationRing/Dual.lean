/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.QuantumGroups.UqSl2.RepresentationRing
public import TauCeti.QuantumGroups.UqSl2.Dual.LadderModule
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Rigid
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.RightRigid
import Mathlib.Tactic
-- The raw-to-bundled dual comparison unfolds the native scalar action.
-- Keep these implementation bodies private; downstream consumers need only this module.
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Algebra.RingQuot
import all Mathlib.Algebra.FreeAlgebra
import all TauCeti.QuantumGroups.UqSl2.Basic
import all TauCeti.QuantumGroups.UqSl2.LadderModule.Basic
import all TauCeti.Algebra.HopfAlgebra.Module.Dual.Basic

/-!
# Self-duality of the generic representation ring of U_q(sl₂)

The categorical right dual of a signed ladder module is its contragredient.
The landed `hopfDualEquiv` therefore fixes every ladder class under `SplitK0.dual`.
Extending over the integral ladder basis shows that duality is the identity on the
whole representation ring, not just on classes of simple modules.

The product-reversing duality becomes a ring homomorphism by generic commutativity.
Consequently an arbitrary finite-dimensional module and its right dual have the
same formal character. The existing character-range theorem supplies inversion
symmetry of weights; it is reused rather than reproved here.

The right dual is the antipode contragredient, with the same inverse-pivot
convention as Jantzen's double dual.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6,
  American Mathematical Society, 1996, Sections 5.3(3)–(4) and 5.4, printed page 71.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.UqSl2

variable {q : ℂ} [Fact (q ≠ 0)]

/-- Package the landed contragredient equivalence as categorical right self-duality. -/
def ladderModuleRightDualIso (hq : IsGenericQuantumParameter q) (m : ℕ) (ε : ℤˣ) :
    (FiniteHopfModuleCat.of (LadderModule q m ε) :
      FiniteHopfModuleCat ℂ (UqSl2 q))ᘁ ≅
      FiniteHopfModuleCat.of (LadderModule q m ε) := by
  exact (LadderModule.hopfDualEquiv (m := m) (ε := ε) hq).toFiniteHopfModuleCatIso.symm

/-- Duality fixes every element of the generic representation ring. -/
theorem repRing_dual_eq (hq : IsGenericQuantumParameter q) (x : repRing q) :
    SplitK0.dual x = x := by
  have he : (SplitK0.dual : repRing q →+ repRing q).toIntLinearMap =
      LinearMap.id := by
    apply (repRingBasis hq).ext
    intro p
    simp only [AddMonoidHom.coe_toIntLinearMap, LinearMap.id_apply]
    rw [repRingBasis_apply, SplitK0.dual_of]
    exact SplitK0.of_congr (ladderModuleRightDualIso hq p.1 p.2)
  exact LinearMap.congr_fun he x

/-- Product-reversing duality is a ring homomorphism here by generic commutativity. -/
@[expose] def repRingDualHom (hq : IsGenericQuantumParameter q) : repRing q →+* repRing q where
  toFun := SplitK0.dual
  map_zero' := map_zero _
  map_one' := SplitK0.dual_one
  map_add' := map_add _
  map_mul' x y := (SplitK0.dual_mul x y).trans (repRing_mul_comm hq _ _)

/-- The duality ring homomorphism is the original additive duality on every element. -/
@[simp] theorem repRingDualHom_apply (hq : IsGenericQuantumParameter q) (x : repRing q) :
    repRingDualHom hq x = SplitK0.dual x := rfl

/-- The character homomorphism takes the same value on an element and its dual. -/
theorem repRingCharacter_dual (hq : IsGenericQuantumParameter q) (x : repRing q) :
    repRingCharacter hq (SplitK0.dual x) = repRingCharacter hq x :=
  congrArg (repRingCharacter hq) (repRing_dual_eq hq x)

/-- An arbitrary finite-dimensional module has the same character as its categorical right dual. -/
theorem formalCharacter_rightDual (hq : IsGenericQuantumParameter q)
    (M : FiniteHopfModuleCat ℂ (UqSl2 q)) :
    formalCharacter q (Mᘁ : FiniteHopfModuleCat ℂ (UqSl2 q)) = formalCharacter q M := by
  rw [← repRingCharacter_of hq Mᘁ, ← SplitK0.dual_of, repRingCharacter_dual,
    repRingCharacter_of]

/-- A concrete two-dimensional ladder class is nonzero and fixed by duality. -/
theorem repRing_ladder_one_nonzero_fixed (hq : IsGenericQuantumParameter q) (ε : ℤˣ) :
    (SplitK0.of (.of (LadderModule q 1 ε)) : repRing q) ≠ 0 ∧
      SplitK0.dual (SplitK0.of (.of (LadderModule q 1 ε)) : repRing q) =
        SplitK0.of (.of (LadderModule q 1 ε)) := by
  refine ⟨?_, repRing_dual_eq hq _⟩
  simpa only [repRingBasis_apply] using (repRingBasis hq).ne_zero (1, ε)

end TauCeti.UqSl2
