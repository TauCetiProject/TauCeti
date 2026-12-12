/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Triangular
public import TauCeti.Algebra.Lie.UniversalEnveloping.Antipode
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality

/-!
# The Chevalley anti-involution

The enveloping algebra of the full Kac–Moody presentation has an involutive algebra
anti-automorphism fixing the Cartan elements and exchanging the raising and lowering generators.
It is the composition of the enveloping-algebra map of the Chevalley involution with the
antipode. The two minus signs cancel on the generators.

`chevalleyAntiEquiv` records reversal of multiplication by taking values in the opposite
algebra. `chevalleyAntiInvolution` is its underlying linear map, convenient for the identity
`B (u • v) w = B v (chevalleyAntiInvolution R u • w)` defining contravariant forms.
The construction works for arbitrary integer matrices over any field, including singular
matrices and realizations with additional central directions.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §§1.3 and 9.4.

The construction reuses `UniversalEnvelopingAlgebra.antipodeEquiv` and
`TauCeti.UniversalEnvelopingAlgebra.mapEquiv`.
-/

public section

namespace TauCeti.KacMoody

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)

local notation "U" => _root_.UniversalEnvelopingAlgebra K (PresentedLieAlgebra R)
local notation "η" => _root_.UniversalEnvelopingAlgebra.ι K

/-- The Chevalley algebra anti-automorphism, as an equivalence with the opposite algebra. -/
noncomputable def chevalleyAntiEquiv : U ≃ₐ[K] Uᵐᵒᵖ :=
  (UniversalEnvelopingAlgebra.mapEquiv K (chevalleyInvolution R)).trans
    (_root_.UniversalEnvelopingAlgebra.antipodeEquiv K)

/-- On the Lie algebra, the anti-automorphism is minus the Chevalley involution. -/
theorem chevalleyAntiEquiv_ι (x : PresentedLieAlgebra R) :
    chevalleyAntiEquiv R (η x) = MulOpposite.op (-η (chevalleyInvolution R x)) := by
  rw [chevalleyAntiEquiv, AlgEquiv.trans_apply, UniversalEnvelopingAlgebra.mapEquiv_ι,
    _root_.UniversalEnvelopingAlgebra.antipodeEquiv_ι]

/-- The Chevalley anti-involution as a linear endomorphism of the enveloping algebra. -/
noncomputable def chevalleyAntiInvolution : U →ₗ[K] U :=
  (MulOpposite.opLinearEquiv K).symm.toLinearMap.comp
    (chevalleyAntiEquiv R).toLinearMap

/-- The linear anti-involution is the unopposite of the algebra anti-automorphism. -/
theorem chevalleyAntiInvolution_apply (u : U) :
    chevalleyAntiInvolution R u = (chevalleyAntiEquiv R u).unop := (rfl)

/-- The anti-involution acts on the Lie algebra as minus the Chevalley involution. -/
theorem chevalleyAntiInvolution_ι (x : PresentedLieAlgebra R) :
    chevalleyAntiInvolution R (η x) = -η (chevalleyInvolution R x) := by
  rw [chevalleyAntiInvolution_apply, chevalleyAntiEquiv_ι, MulOpposite.unop_op]

/-- The generator rule in the normal form used by the simplifier for the canonical Lie map. -/
@[simp]
theorem chevalleyAntiInvolution_mkAlgHom_ι (x : PresentedLieAlgebra R) :
    chevalleyAntiInvolution R
        (_root_.UniversalEnvelopingAlgebra.mkAlgHom K _ (TensorAlgebra.ι K x)) =
      -_root_.UniversalEnvelopingAlgebra.mkAlgHom K _
        (TensorAlgebra.ι K (chevalleyInvolution R x)) := by
  -- The canonical Lie map is definitionally `mkAlgHom` composed with `TensorAlgebra.ι`.
  exact chevalleyAntiInvolution_ι R x

/-- The anti-involution fixes every Cartan element, including central directions. -/
theorem chevalleyAntiInvolution_cartanElement (h : H) :
    chevalleyAntiInvolution R (η (cartanElement R h)) = η (cartanElement R h) := by
  simp

/-- The anti-involution exchanges raising and lowering generators. -/
theorem chevalleyAntiInvolution_positiveGenerator (i : I) :
    chevalleyAntiInvolution R (η (positiveGenerator R i)) = η (negativeGenerator R i) := by
  simp

/-- The anti-involution exchanges lowering and raising generators. -/
theorem chevalleyAntiInvolution_negativeGenerator (i : I) :
    chevalleyAntiInvolution R (η (negativeGenerator R i)) = η (positiveGenerator R i) := by
  simp

/-- The anti-involution fixes scalars. -/
@[simp]
theorem chevalleyAntiInvolution_algebraMap (c : K) :
    chevalleyAntiInvolution R (algebraMap K U c) = algebraMap K U c := by
  simp [chevalleyAntiInvolution_apply]

/-- The anti-involution fixes the identity. -/
@[simp]
theorem chevalleyAntiInvolution_one : chevalleyAntiInvolution R 1 = 1 := by
  simp [chevalleyAntiInvolution_apply]

/-- The Chevalley anti-involution reverses the order of multiplication. -/
@[simp]
theorem chevalleyAntiInvolution_mul (u v : U) :
    chevalleyAntiInvolution R (u * v) =
      chevalleyAntiInvolution R v * chevalleyAntiInvolution R u := by
  simp [chevalleyAntiInvolution_apply]

/-- The anti-involution commutes with powers of a single element. -/
@[simp]
theorem chevalleyAntiInvolution_pow (u : U) (n : ℕ) :
    chevalleyAntiInvolution R (u ^ n) = chevalleyAntiInvolution R u ^ n := by
  simp [chevalleyAntiInvolution_apply]

/-- Applying the Chevalley anti-involution twice is the identity. -/
@[simp]
theorem chevalleyAntiInvolution_chevalleyAntiInvolution (u : U) :
    chevalleyAntiInvolution R (chevalleyAntiInvolution R u) = u := by
  induction u using UniversalEnvelopingAlgebra.induction_ι with
  | ι x => simp only [chevalleyAntiInvolution_ι, map_neg,
      chevalleyInvolution_chevalleyInvolution, neg_neg]
  | algebraMap c => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | mul u v hu hv => simp only [chevalleyAntiInvolution_mul, hu, hv]

/-- The Chevalley anti-involution is involutive. -/
theorem chevalleyAntiInvolution_involutive : Function.Involutive (chevalleyAntiInvolution R) :=
  chevalleyAntiInvolution_chevalleyAntiInvolution R

/-- The algebra anti-automorphism is the opposite of the linear anti-involution. -/
@[simp]
theorem chevalleyAntiEquiv_apply (u : U) :
    chevalleyAntiEquiv R u = MulOpposite.op (chevalleyAntiInvolution R u) := (rfl)

/-- The inverse algebra anti-automorphism has the same underlying linear map. -/
@[simp]
theorem chevalleyAntiEquiv_symm_apply (u : Uᵐᵒᵖ) :
    (chevalleyAntiEquiv R).symm u = chevalleyAntiInvolution R u.unop := by
  apply (chevalleyAntiEquiv R).injective
  apply MulOpposite.unop_injective
  rw [AlgEquiv.apply_symm_apply, ← chevalleyAntiInvolution_apply,
    chevalleyAntiInvolution_chevalleyAntiInvolution]

variable {R} in
/-- The images of the Cartan, raising and lowering generators uniquely characterize the
Chevalley anti-automorphism among algebra homomorphisms to the opposite algebra. -/
theorem eq_chevalleyAntiEquiv {f : U →ₐ[K] Uᵐᵒᵖ}
    (hH : ∀ h, f (η (cartanElement R h)) = MulOpposite.op (η (cartanElement R h)))
    (hE : ∀ i, f (η (positiveGenerator R i)) = MulOpposite.op (η (negativeGenerator R i)))
    (hF : ∀ i, f (η (negativeGenerator R i)) = MulOpposite.op (η (positiveGenerator R i))) :
    f = (chevalleyAntiEquiv R).toAlgHom := by
  apply _root_.UniversalEnvelopingAlgebra.hom_ext
  apply hom_ext
  all_goals
    intro x
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgEquiv.toAlgHom_apply]
  · rw [hH]
    simp
  · rw [hE]
    simp
  · rw [hF]
    simp

end TauCeti.KacMoody
