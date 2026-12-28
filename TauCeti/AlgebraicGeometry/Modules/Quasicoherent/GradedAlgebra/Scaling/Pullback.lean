/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Scaling

/-!
# Scaling and pullback of graded algebras

Let `A = ⨁ₙ Aₙ` be a graded quasicoherent algebra on a scheme `X`, and let `g : Y ⟶ X` and
`q : T ⟶ Y` be morphisms of schemes. An algebra map `⨁ₙ g^* Aₙ ⟶ q_* 𝒪_T` on `Y` has a transpose
`⨁ₙ Aₙ ⟶ (q ≫ g)_* 𝒪_T` on `X`. This file proves that transposition commutes with scaling by a
global function on `T`. For the relative spectra, it is the reason why the contraction of
`Spec_X (⨁ₙ Aₙ)` commutes with base change.

## Main declarations

* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pullbackHomEquiv_comp_scaleHom`: the
  transpose of a scaled algebra map is the scaled transpose.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Appendix B.5 (cones).
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

namespace GradedQuasicoherentAlgebra

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (A : GradedQuasicoherentAlgebra X) {T : Scheme.{u}}
  (q : T ⟶ Y)

/-- Transposing along `g` the scaling of an algebra map `⨁ₙ g^* Aₙ ⟶ q_* 𝒪_T` by a function `c` is
scaling the transposed algebra map `⨁ₙ Aₙ ⟶ (q ≫ g)_* 𝒪_T` by `c`. -/
lemma pullbackHomEquiv_comp_scaleHom
    (ψ : (toQuasicoherentAlgebra.obj ((GradedQuasicoherentAlgebra.pullback g).obj A)).obj ⟶
      q.pushforwardStructureAlgebra)
    (c : Γ(T, ⊤)) :
    QuasicoherentAlgebra.pullbackHomEquiv g _ _
        (((pullbackToQuasicoherentAlgebraIso g).hom.app A).hom ≫ scaleHom _ q ψ c) ≫
          (q.pushforwardStructureAlgebraCompIso g).hom =
      scaleHom A (q ≫ g) (QuasicoherentAlgebra.pullbackHomEquiv g _ _
        (((pullbackToQuasicoherentAlgebraIso g).hom.app A).hom ≫ ψ) ≫
          (q.pushforwardStructureAlgebraCompIso g).hom) c := by
  -- Restricted to the summand `Aₙ`, both sides are the transpose of `g^* Aₙ ⟶ q_* 𝒪_T` followed by
  -- multiplication by `c ^ n`: on the left by `ιTotal_scaleHom` over `Y` and naturality of the
  -- adjunction, on the right by `ιTotal_scaleHom` over `X`.
  refine CommMon.hom_ext _ _ (toQuasicoherentAlgebra_hom_ext fun n ↦ ?_)
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  let σ := Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules) (c ^ n)
  let e := eqToHom (pullback_obj_obj_X g A n).symm
  -- The types of the following morphisms fix the modules underlying the function algebras, so that
  -- `rw` can reassociate their composites.
  let N := (Scheme.Modules.pushforward g).obj q.pushforwardStructureAlgebra.X
  let M := (q ≫ g).pushforwardStructureAlgebra.X
  let σq : q.pushforwardStructureAlgebra.X ⟶ q.pushforwardStructureAlgebra.X :=
    (Scheme.Modules.pushforward q).map σ
  let σqg : M ⟶ M := (Scheme.Modules.pushforward (q ≫ g)).map σ
  let k : N ⟶ M := (Scheme.Modules.pushforwardComp q g).hom.app _
  let i : A.obj.X n ⟶ (toQuasicoherentAlgebra.obj A).obj.X := ιTotal A n
  -- the restriction of an algebra map `φ` to `g^* Aₙ`, and the transpose of `φ`
  let r (φ : (toQuasicoherentAlgebra.obj ((GradedQuasicoherentAlgebra.pullback g).obj A)).obj ⟶
      q.pushforwardStructureAlgebra) :
      ((GradedQuasicoherentAlgebra.pullback g).obj A).obj.X n ⟶ q.pushforwardStructureAlgebra.X :=
    ιTotal ((GradedQuasicoherentAlgebra.pullback g).obj A) n ≫ φ.hom.hom
  let w (φ : (toQuasicoherentAlgebra.obj ((GradedQuasicoherentAlgebra.pullback g).obj A)).obj ⟶
      q.pushforwardStructureAlgebra) : (toQuasicoherentAlgebra.obj A).obj.X ⟶ N :=
    (QuasicoherentAlgebra.pullbackHomEquiv g _ _
      (((pullbackToQuasicoherentAlgebraIso g).hom.app A).hom ≫ φ)).hom.hom
  have hk : (Scheme.Modules.pushforward g).map σq ≫ k = k ≫ σqg :=
    (Scheme.Modules.pushforwardComp q g).hom.naturality σ
  have hr : r (scaleHom _ q ψ c) = r ψ ≫ σq :=
    (ιTotal_scaleHom _ q ψ c n).trans (Category.assoc _ _ _).symm
  have hw φ : i ≫ w φ = adj.homEquiv _ _ (e ≫ r φ) := ιTotal_comp_pullbackHomEquiv g A φ n
  have transpose : i ≫ w (scaleHom _ q ψ c) =
      (i ≫ w ψ) ≫ (Scheme.Modules.pushforward g).map σq := by
    rw [hw, hw, hr, ← adj.homEquiv_naturality_right, Category.assoc]
  refine Eq.trans ?_ (ιTotal_scaleHom A (q ≫ g) _ c n).symm
  rw [CommMon.comp_hom, CommMon.comp_hom, Scheme.Hom.pushforwardStructureAlgebraCompIso_hom_hom_hom]
  change i ≫ w (scaleHom _ q ψ c) ≫ k = i ≫ (w ψ ≫ k) ≫ σqg
  rw [reassoc_of% transpose, hk, Category.assoc]

end GradedQuasicoherentAlgebra

end TauCeti.AlgebraicGeometry
