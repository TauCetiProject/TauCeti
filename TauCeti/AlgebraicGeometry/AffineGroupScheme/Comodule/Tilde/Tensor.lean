/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Tilde.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pullback.Tensor

/-!
# The action of a bialgebra point on the pullback of a tensor product

Let `H` be a commutative bialgebra over `R` and let `V`, `W` be right `H`-comodules. A point `g` of
`Spec H` over `q : T ⟶ Spec R` acts on `q^* V~`, `q^* W~` and `q^* (V ⊗ W)~`.
The coaction on the tensor product multiplies the two bialgebra coefficients. Evaluating their
product at `g` multiplies their evaluations, as in `TauCeti.Comodule.endOfPoint_tensor_tmul`.

Under the comparison `q^* (V ⊗ W)~ ≅ q^* V~ ⊗ q^* W~`, the action on the left corresponds to the
tensor of the actions on the right (`TauCeti.Comodule.tildeEnd_tensor_comp_δ`).
`TauCeti.Comodule.tildeEnd_tensor_comp_map_δ` separates the tilde and pullback comparisons.

The compatibility statements for algebra maps and scheme points and the separation of the
comparisons are adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
-/

public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory TensorProduct WithConv AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.Scheme.Modules
open Functor.LaxMonoidal Functor.OplaxMonoidal TauCeti.CommHopfAlgCat

namespace TauCeti.Comodule

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [Bialgebra R H]

section Bundled

variable {T : Scheme.{u}} {A : CommRingCat.{u}} [Bialgebra A H] (p : T ⟶ Spec A)
  (M N : ModuleCat.{u} A)

/-- Compatibility of the pullback comparison with the action of an algebra map to global
sections. -/
private theorem pullbackTildeMap_endOfPoint_tensor_comp_δ [Comodule A H M] [Comodule A H N]
    (a : letI := p.sectionsAlgebra ⊤; H →ₐ[A] Γ(T, ⊤)) :
    letI := p.sectionsAlgebra ⊤
    letI : Comodule A H (M ⊗ N : ModuleCat.{u} A) := tensor A H M N
    p.pullbackTildeMap (M := M ⊗ N) (N := M ⊗ N) (endOfPoint (M ⊗ N : ModuleCat.{u} A) a) ≫
        δ (tilde.functor A ⋙ Scheme.Modules.pullback p) M N =
      δ (tilde.functor A ⋙ Scheme.Modules.pullback p) M N ≫
        (p.pullbackTildeMap (endOfPoint M a) ⊗ₘ p.pullbackTildeMap (endOfPoint N a)) := by
  let := p.sectionsAlgebra ⊤
  let : Comodule A H (M ⊗ N : ModuleCat.{u} A) := tensor A H M N
  refine p.pullbackTilde_comp_δ_eq_δ_comp_tensorHom fun v w ↦ ?_
  rw [pullbackTildeMap_app_pullbackTildeSections, pullbackTildeMap_app_pullbackTildeSections,
    pullbackTildeMap_app_pullbackTildeSections]
  have h := endOfPoint_tensor_tmul a (1 : Γ(T, ⊤)) 1 v w
  rw [one_mul] at h
  -- The underlying module of `M ⊗ N` is the tensor product of the underlying modules.
  refine (congrArg _ (congrArg _ h.symm)).trans ?_
  exact p.δ_app_pullbackTildeToSections_distribBaseChange_symm_tmul M N ⊤ _ _

end Bundled

variable {T : Over (Spec (.of R))} (V W : Type u) [AddCommGroup V] [Module R V] [Comodule R H V]
  [AddCommGroup W] [Module R W] [Comodule R H W]

/-- Under the pullback comparison the action of a point on the tensor product corresponds to
the tensor of its actions on the factors. -/
@[reassoc]
theorem tildeEnd_tensor_comp_δ (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    letI : (tilde.functor (.of R)).Braided := TauCeti.AlgebraicGeometry.tildeBraided
    (letI : Comodule R H (V ⊗[R] W) := tensor R H V W
     tildeEnd (V ⊗[R] W) g) ≫
        δ (tilde.functor (.of R) ⋙ Scheme.Modules.pullback T.hom) (.of R V) (.of R W) =
      δ (tilde.functor (.of R) ⋙ Scheme.Modules.pullback T.hom) (.of R V) (.of R W) ≫
        (tildeEnd V g ⊗ₘ tildeEnd W g) := by
  rw [tildeEnd_eq_pullbackTildeMap, tildeEnd_eq_pullbackTildeMap, tildeEnd_eq_pullbackTildeMap]
  exact pullbackTildeMap_endOfPoint_tensor_comp_δ (A := .of R) T.hom (.of R V) (.of R W)
    (schemePointsSectionsMulEquiv H T g).ofConv

/-- The form of `tildeEnd_tensor_comp_δ` with the comparison morphisms of `V ↦ V~` and of the
pullback along `T.hom` separated. -/
@[reassoc]
theorem tildeEnd_tensor_comp_map_δ (g : T ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    letI : (tilde.functor (.of R)).Braided := TauCeti.AlgebraicGeometry.tildeBraided
    (letI : Comodule R H (V ⊗[R] W) := tensor R H V W
     tildeEnd (V ⊗[R] W) g) ≫
        (Scheme.Modules.pullback T.hom).map (δ (tilde.functor (.of R)) (.of R V) (.of R W)) =
      (Scheme.Modules.pullback T.hom).map (δ (tilde.functor (.of R)) (.of R V) (.of R W)) ≫
        δ (Scheme.Modules.pullback T.hom) (tilde (.of R V)) (tilde (.of R W)) ≫
          (tildeEnd V g ⊗ₘ tildeEnd W g) ≫
            μ (Scheme.Modules.pullback T.hom) (tilde (.of R V)) (tilde (.of R W)) := by
  have h := congrArg (· ≫ μ (Scheme.Modules.pullback T.hom) (tilde (.of R V)) (tilde (.of R W)))
    (tildeEnd_tensor_comp_δ V W g)
  -- The objects of the composite are the pullbacks of the two tilde modules.
  simp only [comp_δ, Category.assoc] at h
  refine .trans ?_ h
  exact congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) (Functor.Monoidal.δ_μ _ _ _).symm))

end TauCeti.Comodule
