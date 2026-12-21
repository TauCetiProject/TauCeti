/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Map

/-!
# Change of coefficients of products of torsor classes

Extending the structure group along a homomorphism of commutative group sheaves preserves
products of torsor classes. An isomorphism of such sheaves induces `NonabelianH1.mapMulEquiv`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Opposite

universe u₁ v₁ w

namespace CategoryTheory.Sheaf.NonabelianH1

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {G H : Sheaf J GrpCat.{w}} [∀ U, IsMulCommutative (G.obj.obj U)]
  [∀ U, IsMulCommutative (H.obj.obj U)]

/-- Extending the structure group along a morphism of commutative group sheaves preserves
products of torsor classes. -/
@[simp]
theorem map_mul (φ : G ⟶ H) (x y : NonabelianH1 G) : map φ (x * y) = map φ x * map φ y := by
  obtain ⟨P, rfl⟩ := mk_surjective x
  obtain ⟨Q, rfl⟩ := mk_surjective y
  rw [mk_mul_mk, Torsor.mul_def P Q, ← map_mk, map_map, map_mk φ P, map_mk φ Q, mk_mul_mk]
  let f := (P.toMap φ ⊗ₘ Q.toMap φ) ≫ Torsor.toMul (P.map φ) (Q.map φ)
  have hf (U : Cᵒᵖ) (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U) :
      f.hom.app U (p, q) = Torsor.mulMk ((P.toMap φ).hom.app U p) ((Q.toMap φ).hom.app U q) :=
    Torsor.tensorHom_toMul_hom_app (P' := P.map φ) (Q' := Q.map φ) (P.toMap φ) (Q.toMap φ) p q
  refine map_mk_eq_mk f (fun U g p ↦ ?_)
  have hg : (grpMul G ≫ φ).hom.app U g = φ.hom.app U (g.1 * g.2) :=
    congrArg (φ.hom.app U) (grpMul_hom_app_apply g.1 g.2)
  calc
    f.hom.app U (g • p) = f.hom.app U (g.1 • p.1, g.2 • p.2) :=
      congrArg (f.hom.app U) (P.prod_smul Q g p)
    _ = φ.hom.app U (g.1 * g.2) • f.hom.app U (p.1, p.2) := by
      rw [hf, hf, Torsor.toMap_smul, Torsor.toMap_smul, Torsor.mulMk_smul_left,
        Torsor.mulMk_smul_right, ← mul_smul, _root_.map_mul (φ.hom.app U).hom]
    _ = (grpMul G ≫ φ).hom.app U g • f.hom.app U p :=
      congrArg (· • f.hom.app U p) hg.symm

/-- An isomorphism of commutative group sheaves induces a multiplicative equivalence of
torsor classes by extension of the structure group. -/
def mapMulEquiv (e : G ≅ H) : NonabelianH1 G ≃* NonabelianH1 H :=
  MulEquiv.mk' (mapEquiv e) (fun x y ↦ by
    simpa only [mapEquiv_apply] using map_mul e.hom x y)

/-- The forward multiplicative equivalence extends coefficients along the isomorphism. -/
@[simp]
theorem mapMulEquiv_apply (e : G ≅ H) (x : NonabelianH1 G) :
    mapMulEquiv e x = map e.hom x :=
  mapEquiv_apply e x

/-- The inverse multiplicative equivalence extends coefficients along the inverse isomorphism. -/
@[simp]
theorem mapMulEquiv_symm_apply (e : G ≅ H) (x : NonabelianH1 H) :
    (mapMulEquiv e).symm x = map e.inv x :=
  mapEquiv_symm_apply e x

end CategoryTheory.Sheaf.NonabelianH1
