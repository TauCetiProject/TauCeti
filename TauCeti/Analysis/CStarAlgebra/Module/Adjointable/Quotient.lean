/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable
public import TauCeti.Analysis.CStarAlgebra.Module.Quotient.Basic

/-!
# Adjointable maps of quotient Hilbert modules

For a closed two-sided ideal `J` of `C`, an adjointable map `T : F → F'` of right Hilbert
`C`-modules descends to an adjointable map `F/FJ → F'/F'J` of right Hilbert `C/J`-modules.

## Main declarations

* `TauCeti.AdjointableMap.quotientMap J T`: the adjointable map `F/FJ → F'/F'J` induced by `T`.
* `TauCeti.AdjointableMap.quotientStarHom J`: the star homomorphism `L_C(F) → L_(C/J)(F/FJ)`.

* `NonUnitalStarAlgHom.quotientAction φ J`: the left action of `B` on `F/FJ`.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 3.
-/

public section

open MulOpposite TwoSidedIdeal

namespace TauCeti.AdjointableMap

variable {C F F' F'' : Type*} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F]
  [NormedAddCommGroup F'] [NormedSpace ℂ F'] [SMul Cᵐᵒᵖ F'] [CStarModule Cᵐᵒᵖ F']
  [NormedAddCommGroup F''] [NormedSpace ℂ F''] [SMul Cᵐᵒᵖ F''] [CStarModule Cᵐᵒᵖ F'']
  (J : TwoSidedIdeal C) [IsClosed (J : Set C)] [PartialOrder (C ⧸ J)] [StarOrderedRing (C ⧸ J)]

/-- The adjointable map `F/FJ → F'/F'J` induced by an adjointable map `T : F → F'`. -/
noncomputable def quotientMap (T : AdjointableMap Cᵐᵒᵖ F F') :
    AdjointableMap (C ⧸ J)ᵐᵒᵖ (F ⧸ CStarModule.idealSubmodule J.op F)
      (F' ⧸ CStarModule.idealSubmodule J.op F') where
  toContinuousLinearMap :=
    CStarModule.quotientMapCLM J.op T.toContinuousLinearMap T.map_smul_coeff
  adjoint' :=
    CStarModule.quotientMapCLM J.op T.adjoint.toContinuousLinearMap T.adjoint.map_smul_coeff
  inner_map_eq' := CStarModule.inner_quotientMapCLM_op_adjoint J T.map_smul_coeff
    T.adjoint.map_smul_coeff fun x y => (T.adjoint_inner_right x y).symm

@[simp] theorem toContinuousLinearMap_quotientMap (T : AdjointableMap Cᵐᵒᵖ F F') :
    (quotientMap J T).toContinuousLinearMap =
      CStarModule.quotientMapCLM J.op T.toContinuousLinearMap T.map_smul_coeff := (rfl)

@[simp] theorem quotientMap_mk (T : AdjointableMap Cᵐᵒᵖ F F') (x : F) :
    quotientMap J T (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x) :=
  CStarModule.quotientMapCLM_mk J.op T.toContinuousLinearMap T.map_smul_coeff x

@[simp] theorem quotientMap_zero :
    quotientMap J (0 : AdjointableMap Cᵐᵒᵖ F F') = 0 :=
  AdjointableMap.ext fun x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp

@[simp] theorem quotientMap_add (S T : AdjointableMap Cᵐᵒᵖ F F') :
    quotientMap J (S + T) = quotientMap J S + quotientMap J T :=
  AdjointableMap.ext fun x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp

@[simp] theorem quotientMap_smul (c : ℂ) (T : AdjointableMap Cᵐᵒᵖ F F') :
    quotientMap J (c • T) = c • quotientMap J T :=
  AdjointableMap.ext fun x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp

/-- Descending to the quotient can only decrease the operator norm. -/
theorem norm_quotientMap_le (T : AdjointableMap Cᵐᵒᵖ F F') :
    ‖quotientMap J T‖ ≤ ‖T‖ := by
  rw [norm_def, toContinuousLinearMap_quotientMap, norm_def]
  exact CStarModule.norm_quotientMapCLM_le J.op T.toContinuousLinearMap T.map_smul_coeff

@[simp] theorem quotientMap_id :
    quotientMap J (AdjointableMap.id Cᵐᵒᵖ F) =
      AdjointableMap.id (C ⧸ J)ᵐᵒᵖ (F ⧸ CStarModule.idealSubmodule J.op F) :=
  AdjointableMap.ext fun x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp

@[simp] theorem adjoint_quotientMap (T : AdjointableMap Cᵐᵒᵖ F F') :
    (quotientMap J T).adjoint = quotientMap J T.adjoint :=
  AdjointableMap.ext fun y => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [quotientMap_mk]
    exact (adjoint_mk_apply ..).trans (CStarModule.quotientMapCLM_mk J.op
      T.adjoint.toContinuousLinearMap T.adjoint.map_smul_coeff y)

@[simp] theorem quotientMap_neg (T : AdjointableMap Cᵐᵒᵖ F F') :
    quotientMap J (-T) = -quotientMap J T :=
  AdjointableMap.ext fun x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp

@[simp] theorem quotientMap_sub (S T : AdjointableMap Cᵐᵒᵖ F F') :
    quotientMap J (S - T) = quotientMap J S - quotientMap J T := by
  rw [sub_eq_add_neg, quotientMap_add, quotientMap_neg, sub_eq_add_neg]

@[simp] theorem quotientMap_comp (S : AdjointableMap Cᵐᵒᵖ F' F'') (T : AdjointableMap Cᵐᵒᵖ F F') :
    quotientMap J (S.comp T) = (quotientMap J S).comp (quotientMap J T) :=
  AdjointableMap.ext fun x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp

variable (F) in
/-- The star homomorphism `L_C(F) → L_(C/J)(F/FJ)`. -/
noncomputable def quotientStarHom :
    AdjointableMap Cᵐᵒᵖ F F →⋆ₙₐ[ℂ]
      AdjointableMap (C ⧸ J)ᵐᵒᵖ (F ⧸ CStarModule.idealSubmodule J.op F)
        (F ⧸ CStarModule.idealSubmodule J.op F) where
  toFun := quotientMap J
  map_smul' := quotientMap_smul J
  map_zero' := quotientMap_zero J
  map_add' := quotientMap_add J
  map_mul' S T := quotientMap_comp J S T
  map_star' T := (adjoint_quotientMap J T).symm

@[simp] theorem quotientStarHom_apply (T : AdjointableMap Cᵐᵒᵖ F F) :
    quotientStarHom F J T = quotientMap J T :=
  (rfl)

end TauCeti.AdjointableMap

namespace NonUnitalStarAlgHom

open TauCeti

variable {B C F : Type*} [NonUnitalNonAssocSemiring B] [DistribMulAction ℂ B] [Star B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F]
  (φ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F F)
  (J : TwoSidedIdeal C) [IsClosed (J : Set C)] [PartialOrder (C ⧸ J)] [StarOrderedRing (C ⧸ J)]

/-- The left action of `B` on `F/FJ` induced by a left action of `B` on `F`. -/
noncomputable def quotientAction :
    B →⋆ₙₐ[ℂ] AdjointableMap (C ⧸ J)ᵐᵒᵖ (F ⧸ CStarModule.idealSubmodule J.op F)
      (F ⧸ CStarModule.idealSubmodule J.op F) :=
  (AdjointableMap.quotientStarHom F J).comp φ

@[simp] theorem quotientAction_apply (b : B) :
    quotientAction φ J b = AdjointableMap.quotientMap J (φ b) := by
  rw [quotientAction, NonUnitalStarAlgHom.comp_apply, AdjointableMap.quotientStarHom_apply]

end NonUnitalStarAlgHom
