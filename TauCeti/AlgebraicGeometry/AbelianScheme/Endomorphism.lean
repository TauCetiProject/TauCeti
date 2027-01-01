/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.AbelianScheme.CommGrp
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic

/-!
# Endomorphisms of a commutative abelian scheme over a field

An action of a ring `O` on a commutative abelian scheme `A` over `S` is a ring homomorphism
`O →+* End (CommGrp.mk A.toOver)` to the endomorphism ring of the underlying commutative group
scheme. Over a field, this file compares that ring with the endomorphism ring of the abelian variety
`A.toAbelianVariety`.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.toAbelianVarietyEnd`: over a field, the ring isomorphism
  `End (CommGrp.mk A.toOver) ≃+* AbelianVariety.End A.toAbelianVariety` that keeps the underlying
  morphism.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj

open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

variable {K : Type u} [Field K] (A : AbelianScheme (Spec (.of K))) [IsCommMonObj A.toOver]

variable {A} in
private theorem toOverHom_toAbelianVarietyHom_homEquivCommGrp_symm
    (f : CommGrp.mk A.toOver ⟶ CommGrp.mk A.toOver) :
    AbelianVariety.Hom.toOverHom (toAbelianVarietyHom ((homEquivCommGrp A A).symm f)) =
      f.hom.hom.hom :=
  (toOverHom_toAbelianVarietyHom _).trans (toOverHom_homEquivCommGrp_symm_apply f)

/-- **The endomorphism ring of the commutative group scheme `A` is that of the abelian variety
`A`**: over a field, the ring isomorphism to the endomorphism ring of `A.toAbelianVariety` that
keeps the underlying morphism. -/
noncomputable def toAbelianVarietyEnd :
    End (CommGrp.mk A.toOver) ≃+* AbelianVariety.End A.toAbelianVariety where
  toFun e := AbelianVariety.End.ofHom (toAbelianVarietyHom ((homEquivCommGrp A A).symm e.asHom))
  -- The abelian scheme of `A.toAbelianVariety` is `A` by definition.
  invFun x := End.of (homEquivCommGrp A A (ofAbelianVarietyFunctor.map x.toHom))
  left_inv e := End.ext <| CommGrp.hom_ext _ _ <|
    (homEquivCommGrp_apply_hom_hom_hom _).trans <|
      (toOverHom_ofAbelianVarietyFunctor_map _).trans <|
        (congrArg AbelianVariety.Hom.toOverHom (AbelianVariety.End.toHom_ofHom _)).trans <|
          toOverHom_toAbelianVarietyHom_homEquivCommGrp_symm e.asHom
  right_inv x := AbelianVariety.End.ext <| AbelianVariety.Hom.toOverHom_injective <|
    (congrArg AbelianVariety.Hom.toOverHom (AbelianVariety.End.toHom_ofHom _)).trans <|
      (toOverHom_toAbelianVarietyHom_homEquivCommGrp_symm _).trans <|
        (homEquivCommGrp_apply_hom_hom_hom _).trans (toOverHom_ofAbelianVarietyFunctor_map _)
  map_mul' e e' := AbelianVariety.End.ext <| by
    rw [AbelianVariety.End.toHom_mul, AbelianVariety.End.toHom_ofHom,
      AbelianVariety.End.toHom_ofHom, AbelianVariety.End.toHom_ofHom, End.mul_asHom,
      homEquivCommGrp_symm_comp, toAbelianVarietyHom_comp]
  -- In the last field both sides are formed with the group law of `A.toOver`, which is the
  -- group law of `A.toAbelianVariety.toOver` after unfolding the exposed adapter
  -- `toAbelianVariety`; this unfolding is not reducible, so `rw` does not apply.
  map_add' e e' := AbelianVariety.End.ext <| AbelianVariety.Hom.toOverHom_injective <| by
    rw [AbelianVariety.End.toHom_add, AbelianVariety.End.toHom_ofHom,
      AbelianVariety.End.toHom_ofHom, AbelianVariety.End.toHom_ofHom,
      AbelianVariety.Hom.toOverHom_mul]
    exact (toOverHom_toAbelianVarietyHom_homEquivCommGrp_symm _).trans <|
      (CommGrp.add_hom_hom_hom e.asHom e'.asHom).trans <|
        (congrArg₂ (fun f g : A.toOver ⟶ A.toOver ↦ f * g)
          (toOverHom_toAbelianVarietyHom_homEquivCommGrp_symm e.asHom)
          (toOverHom_toAbelianVarietyHom_homEquivCommGrp_symm e'.asHom)).symm

/-- An endomorphism acts on the abelian variety by its homomorphism of abelian schemes. -/
@[simp]
theorem toHom_toAbelianVarietyEnd (e : End (CommGrp.mk A.toOver)) :
    AbelianVariety.End.toHom (A.toAbelianVarietyEnd e) =
      toAbelianVarietyHom ((homEquivCommGrp A A).symm e.asHom) :=
  AbelianVariety.End.toHom_ofHom _

/-- An endomorphism of the abelian variety `A.toAbelianVariety` and the corresponding endomorphism
of the commutative group scheme `A` have the same underlying morphism. -/
@[simp]
theorem toAbelianVarietyEnd_symm_apply_hom_hom_hom (x : AbelianVariety.End A.toAbelianVariety) :
    (A.toAbelianVarietyEnd.symm x).asHom.hom.hom.hom = AbelianVariety.Hom.toOverHom x.toHom :=
  (homEquivCommGrp_apply_hom_hom_hom _).trans (toOverHom_ofAbelianVarietyFunctor_map _)

end TauCeti.AlgebraicGeometry.AbelianScheme
