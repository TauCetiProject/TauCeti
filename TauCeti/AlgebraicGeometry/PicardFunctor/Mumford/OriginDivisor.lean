/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section.LineBundle
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Jacobi.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Mumford
import TauCeti.AlgebraicGeometry.GroupScheme.Translation.OriginDivisor

/-!
# The Mumford family of a multiple of the origin on a group curve

For a separated smooth group scheme of relative dimension one, translation by a point `a`
pulls back the origin divisor to the graph of `a⁻¹`. Thus the Mumford family of `𝒪(n[0])`
agrees modulo pullbacks from the parameter space with `𝒪(n[Γ(a⁻¹)] - n[0])` on every test
scheme. The result uses the relative Picard presheaf, before sheafification.

## References

* J. S. Milne, *Abelian Varieties*, Section 11.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {G T : Over S} [GrpObj G]
  [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]

/-- Translation pulls the absolute line-bundle class of `n` times the origin back to the class
of `n` times the graph of the inverse point, before passage to the relative Picard presheaf. -/
theorem pullback_mk_sectionDivisorLineBundle_one_left (a : T ⟶ G) (n : ℕ) :
    LineBundleClass.pullback ((fst T G ≫ a) * snd T G).left
        (LineBundleClass.mk (sectionDivisorLineBundle (η[G].w.trans Over.tensorUnit_hom) n)) =
      (graphDivisorIdealClass G.hom (a⁻¹ : T ⟶ G))⁻¹ ^ n := by
  let h := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension η[G].left
    (η[G].w.trans Over.tensorUnit_hom)).isEffectiveCartier
  let hG := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension _
    (graphSection_fst (a⁻¹ : T ⟶ G))).isEffectiveCartier
  have hcomap := comap_ker_one_left_eq_ker_graphSection_inv a
  have h' : (η[G].left.ker.comap ((fst T G ≫ a) * snd T G).left).IsEffectiveCartier :=
    hcomap ▸ hG
  rw [mk_sectionDivisorLineBundle_eq_inv_pow, LineBundleClass.pullback_pow,
    LineBundleClass.pullback_inv, graphDivisorIdealClass_def]
  exact congrArg (fun c ↦ c⁻¹ ^ n) ((h.pullback_mk_toInvertibleSheaf h').trans
    (LineBundleClass.mk_toInvertibleSheaf_congr h' hG hcomap))

/-- For the line bundle of `n` times the origin on a separated smooth group curve, the
normalized Mumford class at `a` corresponds to the `n`-th power of the Abel–Jacobi class
of `a⁻¹` in the relative Picard presheaf. -/
theorem rigidifiedPicardFunctorIso_hom_app_mumfordPicardMap_sectionDivisorLineBundle_one_left
    (a : T ⟶ G) (n : ℕ) :
    (rigidifiedPicardFunctorIso G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)).hom.app (op T)
        ((mumfordPicardMap (G := G)
          (sectionDivisorLineBundle (η[G].w.trans Over.tensorUnit_hom) n)).app (op T) ⟨a⟩) =
      ((abelJacobiMap G.hom (η[G].w.trans Over.tensorUnit_hom)).app (op T)
        ⟨(a⁻¹ : T ⟶ G)⟩) ^ n := by
  let o : T ⟶ Over.mk G.hom := basePoint (η[G].w.trans Over.tensorUnit_hom) T
  have ho : (1 : T ⟶ G) = o := one_eq_basePoint T
  have hm : (fst T G ≫ (1 : T ⟶ G)) * snd T G = snd T G := by
    simp
  have h1 := pullback_mk_sectionDivisorLineBundle_one_left (G := G) (T := T) 1 n
  rw [hm, inv_one, ho] at h1
  have hunit : (1 : T ⊗ G ⟶ G) = fst T G ≫ (1 : T ⟶ G) := by simp
  have hbase (b : LineBundleClass T.left) :
      (QuotientGroup.mk (LineBundleClass.pullback (pullback.fst T.hom G.hom) b) :
        (relativePicardPresheaf G.hom).obj (op T)) = 1 :=
    relativePicardPresheaf_mk_pullback_eq_one G.hom (op T) b
  -- The two factors depending only on the parameter vanish in the relative quotient.
  refine (rigidifiedPicardFunctorIso_hom_app_apply G.hom η[G].left
    (η[G].w.trans Over.tensorUnit_hom) (op T) _).trans ?_
  rw [toLineBundleClass_mumfordPicardMap_app_eq_pairing,
    LineBundleClass.pairing_def, pullback_mk_sectionDivisorLineBundle_one_left a n, h1, hunit]
  rw [abelJacobiMap_app_apply, abelMap_app_graphDivisor, abelMap_app_graphDivisor]
  simp only [Over.comp_left, ← LineBundleClass.pullback_comp, Over.fst_left,
    QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow,
    hbase, inv_one, mul_one, o]
  exact (div_eq_mul_inv _ _).symm.trans (div_pow _ _ _).symm

end TauCeti.GroupScheme
