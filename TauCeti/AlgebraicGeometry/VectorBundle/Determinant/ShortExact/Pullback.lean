/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact.Basic
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Tensor
import TauCeti.Data.Fin.Tuple.Basic

/-!
# The determinant of an extension commutes with pullback

Let `g : Y ⟶ X` be a morphism of schemes, let `0 → E → M → G → 0` be a short exact sequence of
`𝒪_X`-modules and `0 → E' → M' → G' → 0` one of `𝒪_Y`-modules, with end terms finite locally free of
constant ranks `n` and `r`, and let `φ` be a morphism from the pullback along `g` of the first to
the second. Then the square

```
g^* (⋀ⁿ E ⊗ ⋀ʳ G) ⟶ g^* ⋀ⁿ⁺ʳ M
        ↓                 ↓
 ⋀ⁿ E' ⊗ ⋀ʳ G'    ⟶   ⋀ⁿ⁺ʳ M'
```

commutes. The horizontal maps are the determinant comparisons
`FiniteLocallyFreeSheaf.exteriorPowerShortExactIso` and the vertical maps are induced by the
comparisons of pullback with tensor products and with exterior powers, and by `φ`. For `φ` an
isomorphism this says that the determinant comparison commutes with pullback; for `g` the identity
it is the naturality `FiniteLocallyFreeSheaf.exteriorPowerShortExactIso_naturality`. No flatness of
`g` is assumed.

## Main results

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_map_exteriorPowerShortExactIso_hom`:
  the commutative square;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_exteriorPower_tensor_hom_ext`: a
  morphism out of `g^* (⋀ᵃ A ⊗ ⋀ᵇ B)` is determined by its values on the pullbacks of the sections
  `(v₁ ∧ ⋯ ∧ vₐ) ⊗ (w₁ ∧ ⋯ ∧ w_b)`.

## References

* [The Stacks Project, Tag 0FJB](https://stacks.math.columbia.edu/tag/0FJB)
* [The Stacks Project, Tag 0FJC](https://stacks.math.columbia.edu/tag/0FJC)
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}} (g : Y ⟶ X)

local notation "D[" d "," A "]" =>
  (Functor.obj (_root_.SheafOfModules.exteriorPower X.sheaf d) A : X.Modules)

local notation "D'[" d "," A "]" =>
  (Functor.obj (_root_.SheafOfModules.exteriorPower Y.sheaf d) A : Y.Modules)

variable {g} in
/-- A morphism out of `g^* (⋀ᵃ A ⊗ ⋀ᵇ B)`, for finitely presented `A` and `B`, is determined by its
values on the pullbacks of the sections `(v₁ ∧ ⋯ ∧ vₐ) ⊗ (w₁ ∧ ⋯ ∧ w_b)` over the affine opens. -/
theorem pullback_exteriorPower_tensor_hom_ext {A B : X.Modules}
    [A.IsFinitePresentation] [B.IsFinitePresentation] {a b : ℕ} {T : Y.Modules}
    {φ ψ : (Scheme.Modules.pullback g).obj (D[a,A] ⊗ D[b,B]) ⟶ T}
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ (v : Fin a → Γ(A, U)) (w : Fin b → Γ(B, U)),
      φ.app (g ⁻¹ᵁ U) (g.pullbackSections _ U (tmulRight D[a,A] (L := D[b,B])
        (B.exteriorPowerSections U b (ModuleCat.exteriorPower.mk w))
        (A.exteriorPowerSections U a (ModuleCat.exteriorPower.mk v)))) =
      ψ.app (g ⁻¹ᵁ U) (g.pullbackSections _ U (tmulRight D[a,A] (L := D[b,B])
        (B.exteriorPowerSections U b (ModuleCat.exteriorPower.mk w))
        (A.exteriorPowerSections U a (ModuleCat.exteriorPower.mk v))))) :
    φ = ψ := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  refine exteriorPower_tensor_hom_ext fun U hU v w ↦ ?_
  rw [pullbackPushforwardAdjunction_homEquiv_app_apply,
    pullbackPushforwardAdjunction_homEquiv_app_apply]
  exact h U hU v w

/-- For a commutative square `α ≫ b = g^* a ≫ β`, applying `a` to sections before pulling them back
and applying `β` is pulling them back and applying `α` and `b`. -/
private theorem app_comp_pullbackSections_comp {A B : X.Modules} {A' B' : Y.Modules} {a : A ⟶ B}
    {b : A' ⟶ B'} {α : (Scheme.Modules.pullback g).obj A ⟶ A'}
    {β : (Scheme.Modules.pullback g).obj B ⟶ B'} (h : α ≫ b = (Scheme.Modules.pullback g).map a ≫ β)
    {U : X.Opens} {ι : Type*} (m : ι → Γ(A, U)) :
    β.app (g ⁻¹ᵁ U) ∘ g.pullbackSections B U ∘ a.app U ∘ m =
      b.app (g ⁻¹ᵁ U) ∘ α.app (g ⁻¹ᵁ U) ∘ g.pullbackSections A U ∘ m := funext fun k ↦ by
  simp only [Function.comp_apply, ← ConcreteCategory.comp_apply (α.app (g ⁻¹ᵁ U)),
    ← Hom.comp_app, h]
  rw [Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Hom.pullbackSections_naturality]

/-- The comparison `g^* (⋀ᵖ A) ⟶ ⋀ᵖ (g^* A)` followed by `⋀ᵖ φ`, on the pullback of a wedge. -/
private theorem comparison_comp_map_app_pullbackSections_mk {A : X.Modules} {B : Y.Modules}
    (φ : (Scheme.Modules.pullback g).obj A ⟶ B) (U : X.Opens) {p : ℕ} (m : Fin p → Γ(A, U)) :
    ((Scheme.Modules.pullbackExteriorPowerComparison g p).app A ≫
        (SheafOfModules.exteriorPower Y.sheaf p).map φ).app (g ⁻¹ᵁ U)
        (g.pullbackSections _ U (A.exteriorPowerSections U p (ModuleCat.exteriorPower.mk m))) =
      B.exteriorPowerSections (g ⁻¹ᵁ U) p
        (ModuleCat.exteriorPower.mk (φ.app (g ⁻¹ᵁ U) ∘ g.pullbackSections A U ∘ m)) :=
  -- A composite acts on sections by definition.
  (congrArg _ (pullbackExteriorPowerComparison_app_pullbackSections_mk A g U m)).trans
    (exteriorPower_map_app_exteriorPowerSections_mk _ φ _ _)

variable {n r : ℕ} {E : FixedRank X n} {G : FixedRank X r} {M : X.Modules}
  {f : E.obj.obj ⟶ M} {q : M ⟶ G.obj.obj} {hz : f ≫ q = 0}
  {E' : FixedRank Y n} {G' : FixedRank Y r} {M' : Y.Modules}
  {f' : E'.obj.obj ⟶ M'} {q' : M' ⟶ G'.obj.obj} {hz' : f' ≫ q' = 0}

/-- **The determinant of an extension commutes with pullback.** Let `g : Y ⟶ X` be a morphism of
schemes. A morphism `φ` from the pullback along `g` of a short exact sequence `0 → E → M → G → 0` to
a short exact sequence `0 → E' → M' → G' → 0`, all end terms being finite locally free of constant
ranks `n` and `r`, intertwines the determinant comparisons `⋀ⁿ E ⊗ ⋀ʳ G ≅ ⋀ⁿ⁺ʳ M` and
`⋀ⁿ E' ⊗ ⋀ʳ G' ≅ ⋀ⁿ⁺ʳ M'`. -/
@[reassoc]
theorem pullback_map_exteriorPowerShortExactIso_hom
    (h : (ShortComplex.mk f q hz).ShortExact) (h' : (ShortComplex.mk f' q' hz').ShortExact)
    {φ₁ : (Scheme.Modules.pullback g).obj E.obj.obj ⟶ E'.obj.obj}
    {φ₂ : (Scheme.Modules.pullback g).obj M ⟶ M'}
    {φ₃ : (Scheme.Modules.pullback g).obj G.obj.obj ⟶ G'.obj.obj}
    (h₁₂ : φ₁ ≫ f' = (Scheme.Modules.pullback g).map f ≫ φ₂)
    (h₂₃ : φ₂ ≫ q' = (Scheme.Modules.pullback g).map q ≫ φ₃) :
    (Scheme.Modules.pullback g).map (exteriorPowerShortExactIso h).hom ≫
        (Scheme.Modules.pullbackExteriorPowerComparison g (n + r)).app M ≫
          (SheafOfModules.exteriorPower Y.sheaf (n + r)).map φ₂ =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) D[n,E.obj.obj] D[r,G.obj.obj] ≫
        (((Scheme.Modules.pullbackExteriorPowerComparison g n).app E.obj.obj ≫
            (SheafOfModules.exteriorPower Y.sheaf n).map φ₁) ⊗ₘ
          ((Scheme.Modules.pullbackExteriorPowerComparison g r).app G.obj.obj ≫
            (SheafOfModules.exteriorPower Y.sheaf r).map φ₃)) ≫
          (exteriorPowerShortExactIso h').hom := by
  refine pullback_exteriorPower_tensor_hom_ext (A := E.obj.obj) (B := G.obj.obj)
    fun U hU v w ↦ ?_
  obtain ⟨z, rfl⟩ := exists_comp_eq_of_shortExact h hU w
  -- The images in `E'` and `M'` of the pullbacks of the sections of `E` and `M`.
  let v' : Fin n → Γ(E'.obj.obj, g ⁻¹ᵁ U) := φ₁.app (g ⁻¹ᵁ U) ∘ g.pullbackSections E.obj.obj U ∘ v
  let z' : Fin r → Γ(M', g ⁻¹ᵁ U) := φ₂.app (g ⁻¹ᵁ U) ∘ g.pullbackSections M U ∘ z
  -- Composites act on sections by definition, so both sides are evaluated step by step.
  have hl := (congrArg (((Scheme.Modules.pullbackExteriorPowerComparison g (n + r)).app M ≫
      (SheafOfModules.exteriorPower Y.sheaf (n + r)).map φ₂).app (g ⁻¹ᵁ U))
    ((g.pullbackSections_naturality _ U (exteriorPowerShortExactIso h).hom _).trans
      (congrArg _ (exteriorPowerShortExactIso_hom_app h v z)))).trans
    (comparison_comp_map_app_pullbackSections_mk g φ₂ U _)
  have hδ := g.δ_app_pullbackSections_tmulRight D[n,E.obj.obj] D[r,G.obj.obj]
    (G.obj.obj.exteriorPowerSections U r (ModuleCat.exteriorPower.mk (q.app U ∘ z)))
    (E.obj.obj.exteriorPowerSections U n (ModuleCat.exteriorPower.mk v))
  have hr := (congrArg (Hom.app (_ ⊗ₘ _) (g ⁻¹ᵁ U)) hδ).trans ((tensorHom_app_tmulRight _
    ((Scheme.Modules.pullbackExteriorPowerComparison g n).app E.obj.obj ≫
      (SheafOfModules.exteriorPower Y.sheaf n).map φ₁)
    ((Scheme.Modules.pullbackExteriorPowerComparison g r).app G.obj.obj ≫
      (SheafOfModules.exteriorPower Y.sheaf r).map φ₃) _ _).trans
    (congrArg₂ (fun a b ↦ tmulRight D'[n,E'.obj.obj] a b)
      ((comparison_comp_map_app_pullbackSections_mk g φ₃ U _).trans (congrArg (fun u ↦
        G'.obj.obj.exteriorPowerSections (g ⁻¹ᵁ U) r (ModuleCat.exteriorPower.mk u))
          (app_comp_pullbackSections_comp g h₂₃ z)))
      (comparison_comp_map_app_pullbackSections_mk g φ₁ U _)))
  have happ : φ₂.app (g ⁻¹ᵁ U) ∘ g.pullbackSections M U ∘ Fin.append (f.app U ∘ v) z =
      Fin.append (f'.app (g ⁻¹ᵁ U) ∘ v') z' := by
    rw [Fin.comp_append, Fin.comp_append, app_comp_pullbackSections_comp g h₁₂ v]
  exact (hl.trans (congrArg (fun u ↦ M'.exteriorPowerSections (g ⁻¹ᵁ U) (n + r)
    (ModuleCat.exteriorPower.mk u)) happ)).trans
      ((congrArg ((exteriorPowerShortExactIso h').hom.app (g ⁻¹ᵁ U)) hr).trans
        (exteriorPowerShortExactIso_hom_app h' v' z')).symm

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
