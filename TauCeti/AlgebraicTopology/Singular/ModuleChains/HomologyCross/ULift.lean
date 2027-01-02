/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross
import TauCeti.Algebra.Ring.Parity

/-!
# The integral homology cross product and coefficients `ULift ℤ`

Fundamental classes are taken with coefficients `ULift ℤ`, while the homology cross product
`TopCat.singularHomologyCrossBilinear` is integral. This file compares the two through
`TauCeti.uliftIntHomologyIso`.

## Main results

* `TauCeti.singularHomologyCrossBilinear_uliftIntHomologyIso_hom`: the integral singular cross
  product, read with coefficients `ULift ℤ`, is the cross product along the multiplication
  `ULift ℤ ⊗ ULift ℤ ≅ ULift ℤ`.
* `TauCeti.map_prodMap_uliftIntHomologyIso_inv_singularHomologyCrossBilinear`: the integral cross
  product read with coefficients `ULift ℤ` is natural.
* `TauCeti.uliftIntHomologyIso_inv_singularHomologyCrossBilinear_swap`: it is graded commutative.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.B.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory MonoidalCategory

namespace TauCeti

/-- The integral homology cross product of classes read with coefficients `ℤ` is the cross
product with coefficients `ULift ℤ ⊗ ULift ℤ` followed by the multiplication
`ULift ℤ ⊗ ULift ℤ ≅ ULift ℤ`, read with coefficients `ℤ`. -/
theorem singularHomologyCrossBilinear_uliftIntHomologyIso_hom (X Y : TopCat.{0})
    {p q n : ℕ} (h : p + q = n)
    (a : ((TopCat.toSSet.obj X).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) p : ModuleCat.{0} ℤ))
    (b : ((TopCat.toSSet.obj Y).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) q : ModuleCat.{0} ℤ)) :
    TopCat.singularHomologyCrossBilinear ℤ X Y p q n h ((uliftIntHomologyIso X p).hom a)
        ((uliftIntHomologyIso Y q).hom b) =
      (uliftIntHomologyIso (X ⊗ Y) n).hom
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
            (ModuleCat.uliftTensorSelfIso ℤ).hom).app (X ⊗ Y)
          (TopCat.singularHomologyCross X Y (ModuleCat.of ℤ (ULift.{0} ℤ))
            (ModuleCat.of ℤ (ULift.{0} ℤ)) p q n h (a ⊗ₜ b))) := by
  have hmor := TopCat.singularHomologyCross_coefficient_naturality X Y uliftIntIso.hom
    uliftIntIso.hom p q n h =≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
        (λ_ (ModuleCat.of ℤ ℤ)).hom).app (X ⊗ Y)
  simp only [Category.assoc] at hmor
  rw [← NatTrans.comp_app, ← Functor.map_comp, tensorHom_uliftIntIso_hom_comp_leftUnitor_hom,
    Functor.map_comp, NatTrans.comp_app] at hmor
  refine (TopCat.singularHomologyCrossBilinear_apply ℤ X Y p q n h _ _).trans ?_
  rw [uliftIntHomologyIso_hom, uliftIntHomologyIso_hom, uliftIntHomologyIso_hom]
  exact ConcreteCategory.congr_hom hmor (a ⊗ₜ b)

/-- The integral cross product read with coefficients `ULift ℤ` is natural in both spaces. -/
theorem map_prodMap_uliftIntHomologyIso_inv_singularHomologyCrossBilinear {A B A' B' : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace A'] [TopologicalSpace B']
    {p q n : ℕ} (h : p + q = n) (f : C(A, A')) (g : C(B, B'))
    (a : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
      (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of A))
    (b : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
      (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of B)) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (f.prodMap g))).hom
          ((uliftIntHomologyIso (TopCat.of (A × B)) n).inv.hom
            (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of A) (TopCat.of B) p q n h a b)) =
      (uliftIntHomologyIso (TopCat.of (A' × B')) n).inv.hom
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of A') (TopCat.of B') p q n h
          ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
            (𝟙_ (ModuleCat.{0} ℤ))).map (TopCat.ofHom f)).hom a)
          ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
            (𝟙_ (ModuleCat.{0} ℤ))).map (TopCat.ofHom g)).hom b)) := by
  have hcross : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (𝟙_ (ModuleCat.{0} ℤ))).map (TopCat.ofHom (f.prodMap g))).hom
          (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of A) (TopCat.of B) p q n h a b) =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of A') (TopCat.of B') p q n h
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
          (𝟙_ (ModuleCat.{0} ℤ))).map (TopCat.ofHom f)).hom a)
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
          (𝟙_ (ModuleCat.{0} ℤ))).map (TopCat.ofHom g)).hom b) := by
    have hnat := TopCat.singularHomologyCrossBilinear_naturality ℤ (TopCat.ofHom f)
      (TopCat.ofHom g) p q n h a b
    simp only [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map,
      TopCat.hom_ofHom] at hnat
    exact hnat
  exact (uliftIntHomologyIso_inv_map_apply _ n _).trans (congrArg _ hcross)

/-- **Graded commutativity** of the integral cross product read with coefficients `ULift ℤ`:
`b × a` is `(-1) ^ (p * q)` times the image of `a × b` under the exchange of the factors. -/
theorem uliftIntHomologyIso_inv_singularHomologyCrossBilinear_swap {A B : Type}
    [TopologicalSpace A] [TopologicalSpace B] {p q n : ℕ} (h : p + q = n) (h' : q + p = n)
    (a : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
      (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of A))
    (b : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
      (𝟙_ (ModuleCat.{0} ℤ))).obj (TopCat.of B)) :
    (uliftIntHomologyIso (TopCat.of (B × A)) n).inv.hom
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of B) (TopCat.of A) q p n h' b a) =
      (-1 : ℤ) ^ (p * q) •
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom (ContinuousMap.prodSwap : C(A × B, B × A)))).hom
              ((uliftIntHomologyIso (TopCat.of (A × B)) n).inv.hom
                (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of A) (TopCat.of B) p q n h
                  a b)) := by
  have hsw : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (𝟙_ (ModuleCat.{0} ℤ))).map (TopCat.ofHom (ContinuousMap.prodSwap : C(A × B, B × A)))).hom
          (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of A) (TopCat.of B) p q n h a b) =
      (-1 : ℤ) ^ (p * q) •
        TopCat.singularHomologyCrossBilinear ℤ (TopCat.of B) (TopCat.of A) q p n h' b a := by
    have hswap := TopCat.singularHomologyMap_prodSwap_singularHomologyCrossBilinear ℤ (A := A)
      (B := B) p q n h a b
    rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at hswap
    exact hswap
  refine Eq.symm <| (congrArg ((-1 : ℤ) ^ (p * q) • ·)
    ((uliftIntHomologyIso_inv_map_apply _ n _).trans (congrArg _ hsw))).trans ?_
  exact (congrArg ((-1 : ℤ) ^ (p * q) • ·) (map_zsmul _ _ _)).trans <|
    (smul_smul _ _ _).trans <| by
      rw [neg_one_pow_mul_neg_one_pow]
      exact one_smul _ _

end TauCeti
