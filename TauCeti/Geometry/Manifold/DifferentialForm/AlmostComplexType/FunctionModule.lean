/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.DifferentialForm.FunctionModule

/-!
# Forms of type `(p,q)` as modules over the smooth functions

Let `J` be a smooth almost complex structure on a manifold `M`. The type `(p,q)` of a
complex-valued form is a condition on its values, so the forms of type `(p,q)` are a module over
the ring `C^∞(M, ℝ)` of smooth real functions, with the action of
`TauCeti.SmoothBundleForm.instModuleContMDiffMap` on the underlying forms. Pullback along a
pseudoholomorphic map `u` is semilinear for the ring homomorphism `g ↦ g ∘ u`. This is the action
which makes the sheaf of smooth forms of type `(p,q)` a sheaf of modules over the sheaf of smooth
functions. The operator `∂bar` is not linear for it.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.instModuleContMDiffMapTypeForms`: the forms of type `(p,q)`
  are a module over the smooth functions.
* `TauCeti.SmoothAlmostComplexStructure.mpullbackType_contMDiffMap_smul`: pullback of forms of type
  `(p,q)` along a pseudoholomorphic map is semilinear.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 2.6.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (J : SmoothAlmostComplexStructure I M) (p q : ℕ)

/-- A smooth real function acts on the forms of type `(p,q)`. -/
instance instSMulContMDiffMapTypeForms : SMul C^∞⟮I, M; ℝ⟯ (J.typeForms (F := F) p q) where
  smul g φ := ⟨g • φ.val, (J.mem_typeForms p q _).2 <| by
    rw [SmoothForm.contMDiffMap_smul_eq_funSMulₗ]
    exact ((J.mem_typeForms p q _).1 φ.property).funSMul g⟩

/-- The form underlying the product of a form of type `(p,q)` with a smooth function is the
product of the underlying form with the function. -/
@[simp]
theorem coe_contMDiffMap_smul_typeForms (g : C^∞⟮I, M; ℝ⟯) (φ : J.typeForms (F := F) p q) :
    (g • φ).val = g • φ.val :=
  (rfl)

/-- The forms of type `(p,q)` are a module over the ring of smooth real functions. -/
instance instModuleContMDiffMapTypeForms :
    Module C^∞⟮I, M; ℝ⟯ (J.typeForms (F := F) p q) :=
  Function.Injective.module _ (J.typeForms (F := F) p q).subtype.toAddMonoidHom
    Subtype.val_injective (J.coe_contMDiffMap_smul_typeForms p q)

/-- Real scalars act on the forms of type `(p,q)` through the constant functions. -/
instance instIsScalarTowerContMDiffMapTypeForms :
    IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ (J.typeForms (F := F) p q) where
  smul_assoc c g φ := Subtype.ext (smul_assoc c g φ.val)

variable {J p q}

/-- Pullback of forms of type `(p,q)` along a smooth pseudoholomorphic map `u` is semilinear for
`g ↦ g ∘ u`. -/
@[simp]
theorem mpullbackType_contMDiffMap_smul {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' ∞ M'] {J' : SmoothAlmostComplexStructure I' M'}
    (u : C^∞⟮I, M; I', M'⟯) (hJ : IsPseudoholomorphic J J' u) (g : C^∞⟮I', M'; ℝ⟯)
    (φ : J'.typeForms (F := F) p q) :
    mpullbackType u.contMDiff hJ p q (g • φ) = g.comp u • mpullbackType u.contMDiff hJ p q φ :=
  Subtype.ext <| by
    simp only [coe_mpullbackType, coe_contMDiffMap_smul_typeForms,
      SmoothForm.mpullback_contMDiffMap_smul]

end SmoothAlmostComplexStructure

end TauCeti
