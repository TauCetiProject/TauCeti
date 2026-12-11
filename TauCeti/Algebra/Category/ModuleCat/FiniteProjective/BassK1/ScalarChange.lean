/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.BassK1
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ScalarChange

/-!
# Naturality of the comparison of Bass's `K₁` with algebraic `K₁`

Let `f : R →+* S` be a homomorphism of possibly noncommutative rings, and let
`T_f : P ↦ P ⊗_R S` be extension of scalars on finitely generated projective right modules,
`(RingHom.op f).finiteProjectiveModulesExtendScalars`. It sends the free module `R^ι` of columns
to `S^ι`, by `v ⊗ s ↦ (f (vᵢ) s)ᵢ`, and under this identification it sends the action of an
invertible matrix `u` over `R` to the action of `f(u)`. Hence the isomorphism
`TauCeti.FiniteProjectiveRight.bassK1Equiv` between Bass's `K₁` of finitely generated projective
right modules and the algebraic `K₁` of invertible matrices is natural in `f`: it intertwines
`TauCeti.BassK1.map T_f` with `TauCeti.AlgebraicK1.map f`.

## Main definitions

* `TauCeti.FiniteProjectiveRight.extendScalarsFreeLinearEquiv f ι`: the linear equivalence
  `R^ι ⊗_R S ≃ S^ι`.
* `TauCeti.FiniteProjectiveRight.extendScalarsFreeIso f ι`: the isomorphism `T_f(R^ι) ≅ S^ι` of
  finitely generated projective right `S`-modules.

## Main results

* `TauCeti.FiniteProjectiveRight.autFreeEquiv_unitsMap_mapMatrix`: under `T_f(R^ι) ≅ S^ι`,
  extension of scalars sends the action of `u` to the action of `f(u)`.
* `TauCeti.FiniteProjectiveRight.bassK1Equiv_bassK1Map`: the comparison `K₁ᴮ ≅ K₁` intertwines
  `TauCeti.BassK1.map T_f` with `TauCeti.AlgebraicK1.map f`.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter III, Lemma 1.6
  and Corollary 1.6.3.
-/

public noncomputable section

open CategoryTheory Matrix MulOpposite

namespace TauCeti

universe u

variable {R S : Type u} [Ring R] [Ring S] (f : R →+* S)

namespace FiniteProjectiveRight

section Free

variable (ι : Type) [Finite ι]

/-- The linear equivalence `R^ι ⊗_R S ≃ S^ι`, `v ⊗ s ↦ (f (vᵢ) s)ᵢ`, of right `S`-modules. -/
def extendScalarsFreeLinearEquiv :
    BalancedExtension (RingHom.op f) (ι → R) ≃ₗ[Sᵐᵒᵖ] (ι → S) :=
  letI := Fintype.ofFinite ι
  (BalancedExtension.congr (RingHom.op f)
      (LinearEquiv.piCongrRight fun _ ↦ opLinearEquiv Rᵐᵒᵖ)).trans <|
    (BalancedExtension.piScalarRight (RingHom.op f) ι).trans
      (LinearEquiv.piCongrRight fun _ ↦ (opLinearEquiv Sᵐᵒᵖ).symm)

/-- `R^ι ⊗_R S ≃ S^ι` sends `v ⊗ s` to `(f (vᵢ) s)ᵢ`. -/
@[simp]
theorem extendScalarsFreeLinearEquiv_tmul (s : Sᵐᵒᵖ) (v : ι → R) :
    extendScalarsFreeLinearEquiv f ι (BalancedExtension.tmul (RingHom.op f) s v) =
      fun i ↦ f (v i) * s.unop := by
  ext i
  simp [extendScalarsFreeLinearEquiv]

/-- Extension of scalars along `f` sends the free right module `R^ι` of columns to `S^ι`. -/
def extendScalarsFreeIso :
    (RingHom.op f).finiteProjectiveModulesExtendScalars.obj (free R ι) ≅ free S ι :=
  ObjectProperty.isoMk _
    (eqToIso ((RingHom.op f).finiteProjectiveModulesExtendScalars_obj_obj (free R ι)) ≪≫
      (extendScalarsFreeLinearEquiv f ι).toModuleIso)

/-- The underlying linear map of `T_f(R^ι) ≅ S^ι` is
`TauCeti.FiniteProjectiveRight.extendScalarsFreeLinearEquiv`. -/
@[simp]
theorem extendScalarsFreeIso_hom_hom :
    (extendScalarsFreeIso f ι).hom.hom =
      eqToHom ((RingHom.op f).finiteProjectiveModulesExtendScalars_obj_obj (free R ι)) ≫
        ModuleCat.ofHom (extendScalarsFreeLinearEquiv f ι).toLinearMap := by
  simp [extendScalarsFreeIso]

end Free

/-- **Extension of scalars of the action of an invertible matrix.** Under
`T_f(R^ι) ≅ S^ι`, extension of scalars along `f` sends the action of `u ∈ GL_ι(R)` on `R^ι` to the
action of `f(u)` on `S^ι`. -/
theorem autFreeEquiv_unitsMap_mapMatrix (ι : Type) [Fintype ι] [DecidableEq ι] (u : GL ι R) :
    (autFreeEquiv S ι (Units.map f.mapMatrix.toMonoidHom u)).asIso =
      (extendScalarsFreeIso f ι).symm ≪≫
        (RingHom.op f).finiteProjectiveModulesExtendScalars.mapIso (autFreeEquiv R ι u).asIso ≪≫
          extendScalarsFreeIso f ι := by
  ext1
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.eq_inv_comp]
  refine ObjectProperty.hom_ext _ ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, extendScalarsFreeIso_hom_hom,
    RingHom.finiteProjectiveModulesExtendScalars_map_hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, cancel_epi]
  refine ModuleCat.hom_ext (BalancedExtension.hom_ext fun v ↦ funext fun i ↦ ?_)
  simp [mulVec, dotProduct]

/-- **Naturality of `K₁ᴮ ≅ K₁` in the ring.** The isomorphism between Bass's `K₁` of finitely
generated projective right modules and algebraic `K₁` intertwines the map induced by extension of
scalars along `f` with `TauCeti.AlgebraicK1.map f`. -/
theorem bassK1Equiv_bassK1Map (x : BassK1 (FiniteProjectiveRight R)) :
    bassK1Equiv S (BassK1.map (RingHom.op f).finiteProjectiveModulesExtendScalars x) =
      (AlgebraicK1.map f).toAdditive (bassK1Equiv R x) := by
  obtain ⟨n, u, hx⟩ := AlgebraicK1.exists_mk (bassK1Equiv R x).toMul
  obtain rfl : x = BassK1.of (autFreeEquiv R (Fin n) u).asIso := by
    rw [← bassK1Equiv_symm_ofMul_mk, hx, ofMul_toMul, AddEquiv.symm_apply_apply]
  rw [BassK1.map_of, ← BassK1.of_conjugate (extendScalarsFreeIso f (Fin n)),
    ← autFreeEquiv_unitsMap_mapMatrix]
  simp

/-- `TauCeti.FiniteProjectiveRight.bassK1Equiv_bassK1Map` for the inverse isomorphism, on the
class of `x ∈ K₁(R)`. -/
@[simp]
theorem bassK1Map_bassK1Equiv_symm_ofMul (x : AlgebraicK1 R) :
    BassK1.map (RingHom.op f).finiteProjectiveModulesExtendScalars
        ((bassK1Equiv R).symm (.ofMul x)) =
      (bassK1Equiv S).symm (.ofMul (AlgebraicK1.map f x)) := by
  rw [AddEquiv.eq_symm_apply, bassK1Equiv_bassK1Map, AddEquiv.apply_symm_apply,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul]

end FiniteProjectiveRight

end TauCeti
