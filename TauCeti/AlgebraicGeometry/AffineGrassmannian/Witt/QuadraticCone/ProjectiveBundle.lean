/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Minuscule
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.Truncation
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.ProjectiveLine
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Resolution.SplitBundle
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.RankOne.ProjectiveLine

/-!
# The Demazure resolution of `Gr_{≤(2,0)}` is a projective bundle over the projective line

Let `p` be a prime, `k` a commutative ring, and `μ` the type `(2, 0)`, up to order. The Demazure
resolution `D_{(2,0)}` is a resolution of the bounded piece `Gr_{≤(2,0)}` of the Witt vector affine
Grassmannian of `GL₂`. The quadratic cone `x ^ 2 = y z` is a chart of `Gr_{≤(2,0)}`, over which
`D_{(2,0)}` restricts to a resolution of the cone. This file proves that on perfect `k`-algebras the
whole of `D_{(2,0)}` is the projective bundle of quotient lines of `𝒪(1) ⊕ 𝒪(-1)` over the
projective line.

The truncation `D_{(1,0)}` is the Grassmannian of rank-one quotients of `k²`, that is, the
projective line, with universal quotient `𝒪(1)` and universal kernel `𝒪(-1)`
(`TauCeti.AlgebraicGeometry.projectiveLine.exists_iso_grassmannian`). By
`TauCeti.AffineGrassmannian.exists_iso_grassmannianOver_biprod`, the second step of a chain is a
rank-one quotient of the direct sum of these two line bundles.

## Main results

* `TauCeti.AffineGrassmannian.exists_iso_projectiveBundle_twistingSheaf_biprod`: the isomorphism of
  `D_{(2,0)}` with the projective bundle of `𝒪(1) ⊕ 𝒪(-1)`, over the identification of `D_{(1,0)}`
  with the projective line.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), Appendix B, B.10–B.11.
-/

public section

open CategoryTheory AlgebraicGeometry CommAlgCat Finset Limits TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.ProjectiveBundles TauCeti.CommAlgCat

universe u

namespace TauCeti.AffineGrassmannian

/-- **The Demazure resolution of `Gr_{≤(2,0)}`.** Let `μ` be `(2, 0)` or `(0, 2)`. On
perfect `k`-algebras, `D_μ` is the projective bundle of `𝒪(1) ⊕ 𝒪(-1)` over the projective line. The
projection of this bundle is the truncation `D_μ ⟶ D_{min(μ, 1)}`, where `D_{min(μ, 1)}` is the
Grassmannian of rank-one quotients of `k²`, identified with the projective line by `v`. Under `v`
the universal quotient becomes `𝒪(1)` and the universal kernel becomes `𝒪(-1)`. -/
theorem exists_iso_projectiveBundle_twistingSheaf_biprod (p : ℕ) [Fact p.Prime] (k : Type u)
    [CommRing k] {μ : Fin 2 → ℕ} (hμ : ∀ j, μ j ≤ 2) (h₀ : #{j | 0 < μ j} = 1)
    (h₁ : #{j | 1 < μ j} = 1) :
    letI E := Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) 1 ⊞
      Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (-1)
    letI L : Over (Spec (.of k)) := Over.mk (projectiveLine k ↘ Spec (.of k))
    letI B : Over (Spec (.of k)) :=
      Over.mk (projectiveBundle.projection (projectiveLine k) E ≫ L.hom)
    ∃ (v : L ≅ Over.mk (Scheme.Modules.grassmannianToBase
          (tilde (ModuleCat.of (CommRingCat.of k) (Fin 2 → k))) 1))
        (e : perfectAlgebraWittDemazureResolution p 2 μ k ≅ (perfectPointsFunctor p k).obj B),
      Nonempty ((Scheme.Modules.pullback v.hom.left).obj
          (Scheme.Modules.grassmannianUniversalQuotient _ 1).obj ≅
        Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) 1) ∧
      Nonempty ((Scheme.Modules.pullback v.hom.left).obj
          (Scheme.Modules.grassmannianUniversalKernel _ 1) ≅
        Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (-1)) ∧
      e.hom ≫ (perfectPointsFunctor p k).map
          ((Over.homMk (projectiveBundle.projection (projectiveLine k) E) : B ⟶ L) ≫ v.hom) =
        perfectAlgebraWittDemazureResolutionTruncation p 2 μ 1 k ≫
          (wittDemazureResolutionIsoGrassmannianPoints p 2 k (fun _ ↦ min_le_right _ _)
            (by simpa using h₀ : #{j | 0 < min (μ j) 1} = 1)).hom := by
  obtain ⟨v, hv, ⟨q⟩, ⟨s⟩⟩ := projectiveLine.exists_iso_grassmannian k
  let L : Over (Spec (.of k)) := Over.mk (projectiveLine k ↘ Spec (.of k))
  -- By definition `w.hom.left` is `v.hom`, so `q` and `s` below are statements about `w`.
  let w : L ≅ Over.mk (Scheme.Modules.grassmannianToBase
    (tilde (ModuleCat.of (CommRingCat.of k) (Fin 2 → k))) 1) := Over.isoMk v hv
  let E : L.left.Modules :=
    Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) 1 ⊞
      Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (-1)
  have h := exists_iso_grassmannianOver_biprod p k hμ h₀ rfl
  rw [h₁] at h
  obtain ⟨e, he⟩ := h
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (Scheme.Modules.pullback w.hom.left)
  let i : (Scheme.Modules.pullback w.hom.left).obj _ ≅ E :=
    (Scheme.Modules.pullback w.hom.left).mapBiprod _ _ ≪≫ biprod.mapIso s q ≪≫ biprod.braiding _ _
  let c := Scheme.Modules.perfectPointsFunctorGrassmannianOverIso p w.hom 1 i
  let B : Over (Spec (.of k)) :=
    Over.mk (projectiveBundle.projection (projectiveLine k) E ≫ L.hom)
  let π : B ⟶ L := Over.homMk (projectiveBundle.projection (projectiveLine k) E)
  let g : E.grassmannianOver L 1 ≅ B := Over.isoMk (Scheme.Modules.grassmannianOneIso E)
    (Scheme.Modules.grassmannianOneIso_hom_projection_assoc E L.hom)
  have hg : g.hom ≫ π = E.grassmannianOverToBase L 1 := Over.OverMorphism.ext <| by
    simp only [g, π, Over.comp_left, Over.isoMk_hom_left, Over.homMk_left]
    exact Scheme.Modules.grassmannianOneIso_hom_projection E
  refine ⟨w, e ≪≫ c.symm ≪≫ (perfectPointsFunctor p k).mapIso g, ⟨q⟩, ⟨s⟩, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp, reassoc_of% hg, Functor.map_comp,
    Scheme.Modules.perfectPointsFunctorGrassmannianOverIso_inv_comp_toBase, he]

end TauCeti.AffineGrassmannian
