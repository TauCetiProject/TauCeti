/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Kunneth
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Cycles
public import TauCeti.AlgebraicTopology.Singular.Pontryagin.Basic

/-!
# The cubical and the singular Pontryagin products

Let `G` be a topological monoid. The Pontryagin product of normalized cubical chains of `G`
(`TauCeti.NormalizedCubicalChain.mul`) is the cubical cross product followed by the
multiplication `G × G → G`, and on cycles it is `TauCeti.NormalizedCubicalChain.mulCycles`. The
Pontryagin product on singular homology (`TopCat.pontryaginMul`) is the singular cross product
followed by the multiplication. The comparison isomorphism between singular and normalized cubical
homology (`TauCeti.singularCubicalHomologyIso`) carries the cubical cross product to the singular
one (`TauCeti.singularCubicalHomologyIso_inv_homologyMap_cubicalCrossProduct_homologyCross`) and is
natural, so it carries the one Pontryagin product to the other
(`TauCeti.singularCubicalHomologyIso_inv_homologyπ_mulCycles`). Computations of Pontryagin
products made on cubical cycles, such as the Wang sequence of the based path fibration, can thus
be read in singular homology.

## Main results

* `TauCeti.singularCubicalHomologyIso_inv_homologyπ_mulCycles`: the comparison isomorphism sends
  the class of the cubical Pontryagin product `a · b` of two cycles to the singular Pontryagin
  product of the classes of `a` and `b`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex MonObj

universe u

namespace TauCeti

variable {G : Type u} [TopologicalSpace G] [Monoid G] [ContinuousMul G] (k : Type u) [CommRing k]

/-- The cubical Pontryagin product of two cycles is the image of their cubical cross product under
the multiplication of `G`, on homology classes. -/
theorem homologyπ_mulCycles {p q : ℕ}
    (a : ((normalizedCubicalChainComplex k).obj (TopCat.of G)).cycles p)
    (b : ((normalizedCubicalChainComplex k).obj (TopCat.of G)).cycles q) :
    ((normalizedCubicalChainComplex k).obj (TopCat.of G)).homologyπ (p + q)
        (NormalizedCubicalChain.mulCycles k a b) =
      homologyMap ((normalizedCubicalChainComplex k).map μ[TopCat.of G]) (p + q)
        (homologyMap (cubicalCrossProduct k (TopCat.of G) (TopCat.of G)) (p + q)
          (homologyCross ((normalizedCubicalChainComplex k).obj (TopCat.of G))
            ((normalizedCubicalChainComplex k).obj (TopCat.of G)) p q (p + q) rfl
            (((normalizedCubicalChainComplex k).obj (TopCat.of G)).homologyπ p a ⊗ₜ
              ((normalizedCubicalChainComplex k).obj (TopCat.of G)).homologyπ q b))) := by
  -- The cross product of the classes is the class of the cross product of the cycles.
  have h₁ := ConcreteCategory.congr_hom (homologyπ_tensorHom_homologyCross
    ((normalizedCubicalChainComplex k).obj (TopCat.of G))
    ((normalizedCubicalChainComplex k).obj (TopCat.of G)) p q (p + q) rfl) (a ⊗ₜ b)
  rw [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at h₁
  rw [h₁]
  have h₂ := ConcreteCategory.congr_hom
    (homologyπ_naturality (cubicalCrossProduct k (TopCat.of G) (TopCat.of G)) (p + q))
    ((cyclesCross ((normalizedCubicalChainComplex k).obj (TopCat.of G))
      ((normalizedCubicalChainComplex k).obj (TopCat.of G)) p q (p + q) rfl).hom (a ⊗ₜ b))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₂
  have h₃ := ConcreteCategory.congr_hom
    (homologyπ_naturality ((normalizedCubicalChainComplex k).map μ[TopCat.of G]) (p + q))
    ((cyclesMap (cubicalCrossProduct k (TopCat.of G) (TopCat.of G)) (p + q)).hom
      ((cyclesCross ((normalizedCubicalChainComplex k).obj (TopCat.of G))
        ((normalizedCubicalChainComplex k).obj (TopCat.of G)) p q (p + q) rfl).hom (a ⊗ₜ b)))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₃
  refine Eq.trans ?_ ((congrArg _ h₂).trans h₃).symm
  refine congrArg _ (moduleCat_iCycles_injective _ _ ?_)
  -- On chains, both sides are the cross product of the underlying chains pushed along `μ`.
  have h₄ := ConcreteCategory.congr_hom (cyclesCross_iCycles
    ((normalizedCubicalChainComplex k).obj (TopCat.of G))
    ((normalizedCubicalChainComplex k).obj (TopCat.of G)) p q (p + q) rfl) (a ⊗ₜ b)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at h₄
  have h₅ := ConcreteCategory.congr_hom (ι_cubicalCrossProduct_f (R := k) (X := TopCat.of G)
    (Y := TopCat.of G) (rfl : p + q = p + q))
    ((((normalizedCubicalChainComplex k).obj (TopCat.of G)).iCycles p).hom a ⊗ₜ
      (((normalizedCubicalChainComplex k).obj (TopCat.of G)).iCycles q).hom b)
  simp only [ModuleCat.hom_comp] at h₅
  refine (NormalizedCubicalChain.iCycles_mulCycles _ _).trans ?_
  refine Eq.trans ?_ (moduleCat_iCycles_cyclesMap_apply _ _ _ _).symm
  refine Eq.trans ?_ (congrArg _ (moduleCat_iCycles_cyclesMap_apply _ _ _ _).symm)
  refine Eq.trans ?_ (congrArg _ (congrArg _ h₄.symm))
  refine Eq.trans ?_ (congrArg _ h₅.symm)
  refine Eq.trans ?_ (congrArg _ (cubicalCrossProductSummand_apply k _ _ p q _ rfl _ _).symm)
  refine Eq.trans ?_ (normalizedCubicalChainComplex_map_f_apply _ _ _).symm
  have hμ : (μ[TopCat.of G]).hom = mulMap G :=
    ContinuousMap.ext fun x ↦ (TopCat.of_mul_apply x).trans (mulMap_apply G x).symm
  rw [NormalizedCubicalChain.cast_rfl, hμ, normalizedCubicalChainComplexXEquiv_symm_apply,
    NormalizedCubicalChain.mul_def]
  rfl

/-- **The comparison isomorphism carries the cubical Pontryagin product to the singular one.** For
cycles `a` and `b` of normalized cubical chains of a topological monoid `G`, the class of their
cubical Pontryagin product `a · b` (`TauCeti.NormalizedCubicalChain.mulCycles`) corresponds, under
`TauCeti.singularCubicalHomologyIso`, to the singular Pontryagin product (`TopCat.pontryaginMul`)
of the classes corresponding to `a` and `b`. -/
theorem singularCubicalHomologyIso_inv_homologyπ_mulCycles {p q : ℕ}
    (a : ((normalizedCubicalChainComplex k).obj (TopCat.of G)).cycles p)
    (b : ((normalizedCubicalChainComplex k).obj (TopCat.of G)).cycles q) :
    (singularCubicalHomologyIso k (TopCat.of G) (p + q)).inv
        (((normalizedCubicalChainComplex k).obj (TopCat.of G)).homologyπ (p + q)
          (NormalizedCubicalChain.mulCycles k a b)) =
      TopCat.pontryaginMul k (TopCat.of G) p q (p + q) rfl
        ((singularCubicalHomologyIso k (TopCat.of G) p).inv
          (((normalizedCubicalChainComplex k).obj (TopCat.of G)).homologyπ p a))
        ((singularCubicalHomologyIso k (TopCat.of G) q).inv
          (((normalizedCubicalChainComplex k).obj (TopCat.of G)).homologyπ q b)) := by
  rw [homologyπ_mulCycles, ← ConcreteCategory.comp_apply, singularCubicalHomologyIso_inv,
    ← homologyMap_comp, (cubicalToSingular k).naturality, homologyMap_comp,
    ConcreteCategory.comp_apply, ← singularCubicalHomologyIso_inv,
    singularCubicalHomologyIso_inv_homologyMap_cubicalCrossProduct_homologyCross,
    TopCat.singularHomologyCrossBilinear_apply]
  -- the singular Pontryagin product is the cross product pushed along the multiplication
  have h := TopCat.pontryaginMul_map_map (k := k) (𝟙 (TopCat.of G)) (𝟙 (TopCat.of G)) p q (p + q)
    rfl
    ((singularCubicalHomologyIso k (TopCat.of G) p).inv
      (((normalizedCubicalChainComplex k).obj (TopCat.of G)).homologyπ p a))
    ((singularCubicalHomologyIso k (TopCat.of G) q).inv
      (((normalizedCubicalChainComplex k).obj (TopCat.of G)).homologyπ q b))
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_tensorHom_id,
    Category.id_comp] at h
  exact h.symm

end TauCeti
