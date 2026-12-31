/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Kernel
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.Group.Abelian
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Acyclic
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Opens
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Translation.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Vanishing
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.LineBundle.TranslationLift
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.RationalPoint.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Slice

/-!
# The twisted translates of a nondegenerate class are not all acyclic

Let `G` be a proper geometrically integral group scheme over an algebraically closed field `K`,
that is, an abelian variety, and let `c` be a line-bundle class on `G` for which the group
`K(c)(K)` of the `K`-points `a` with `t_a^* c = c` is finite, for instance an ample class. This file
proves that for every class `e` on `G` one of the classes `t_a^* c · c⁻¹ · e`, for `a` a `K`-point,
has nonzero cohomology in some degree
(`TauCeti.GroupScheme.exists_nontrivial_cohomology_pairing_mul`). Finiteness of `K(c)(K)` cannot be
dropped: for `c = 1` all these classes are `e`, which may be acyclic.

There are two uses. For `e` the inverse of a translation-invariant class `d`, the class
`t_a^* c · c⁻¹ · d⁻¹` is translation-invariant, so it is acyclic unless it is trivial; hence
`d = t_a^* c · c⁻¹` for some `a`. For `e = c` the classes are the translates of `c`, which all have
the same cohomology; hence `c` itself has nonzero cohomology.

## The proof

This is an argument of Mumford, with the Leray spectral sequences replaced by the Mayer-Vietoris
sequence. Suppose that all these classes are acyclic, and consider the class
`N = m^* c · p₁^* c⁻¹ · p₂^* (c⁻¹ · e)` on `G × G`, up to a normalization. Its restriction to
`{a} × G` is `t_a^* c · c⁻¹ · e`, so `H^*(G × G, N) = 0`. Its restriction to `G × {b}` is
`t_b^* c · c⁻¹`, which is translation-invariant and hence acyclic unless `b` lies in the finite
group `K(c)(K)` (`TauCeti.GroupScheme.subsingleton_cohomology_of_mem_ker_mumfordClass`). A family
with vanishing cohomology cannot fail to be acyclic on finitely many closed fibres only
(`AlgebraicGeometry.Scheme.Hom.subsingleton_cohomology_fiber_of_finite`), so `N` is acyclic on
`G × {1}` as well. But there it is trivial, and `H⁰(G, 𝒪_G) ≠ 0`.

## References

* D. Mumford, *Abelian Varieties*, §8, proof of Theorem 1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj
open AlgebraicGeometry TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.GroupScheme

variable {K : Type u} [Field K] {G : Over (Spec (.of K))} [GrpObj G]

/-- The restriction of the class `⟨p₁, p₂⟩_c · p₂^* e` on `G × G` to the slice `{a} × G`. -/
private lemma pullback_lift_toUnit_comp_id (c e : LineBundleClass G.left)
    (a : 𝟙_ (Over (Spec (.of K))) ⟶ G) :
    LineBundleClass.pullback (lift (toUnit G ≫ a) (𝟙 G)).left
      (pairing c (fst G G) (snd G G) * LineBundleClass.pullback (snd G G).left e) =
        pairing c (toUnit G ≫ a) (𝟙 G) * e := by
  simp only [LineBundleClass.pullback_mul, pullback_pairing, LineBundleClass.pullback_comp,
    ← Over.comp_left, lift_fst, lift_snd, Over.id_left, LineBundleClass.pullback_id]

/-- The restriction of the class `⟨p₁, p₂⟩_c · p₂^* e` on `G × G` to the slice `G × {b}`. -/
private lemma pullback_lift_id_toUnit_comp [IsCommMonObj G] (c e : LineBundleClass G.left)
    (b : 𝟙_ (Over (Spec (.of K))) ⟶ G) :
    LineBundleClass.pullback (lift (𝟙 G) (toUnit G ≫ b)).left
      (pairing c (fst G G) (snd G G) * LineBundleClass.pullback (snd G G).left e) =
        pairing c (toUnit G ≫ b) (𝟙 G) := by
  have : Subsingleton (LineBundleClass (𝟙_ (Over (Spec (.of K)))).left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of K))))
  have he : LineBundleClass.pullback (toUnit G ≫ b).left e = 1 := by
    rw [Over.comp_left, ← LineBundleClass.pullback_comp,
      Subsingleton.elim (LineBundleClass.pullback b.left e) 1, LineBundleClass.pullback_one]
  simp only [LineBundleClass.pullback_mul, pullback_pairing, LineBundleClass.pullback_comp,
    ← Over.comp_left, lift_fst, lift_snd, he, _root_.mul_one]
  exact pairing_comm ..

variable [IsProper G.hom] [IsAlgClosed K]

/-- If the line bundles in all the classes `⟨a, id⟩_c · e` are acyclic, then so are the line bundles
on `G × G` in the class `⟨p₁, p₂⟩_c · p₂^* e`: they are acyclic on all the fibres of the first
projection. -/
private lemma subsingleton_cohomology_of_forall_pairing_mul {c e : LineBundleClass G.left}
    (h : ∀ (a : 𝟙_ (Over (Spec (.of K))) ⟶ G) (n : ℕ) (M : InvertibleSheaf G.left),
      LineBundleClass.mk M = pairing c (toUnit G ≫ a) (𝟙 G) * e →
        Subsingleton (Cohomology M.obj n))
    {L : InvertibleSheaf (G ⊗ G).left} (hL : LineBundleClass.mk L =
      pairing c (fst G G) (snd G G) * LineBundleClass.pullback (snd G G).left e) (n : ℕ) :
    Subsingleton (Cohomology L.obj n) := by
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  have H : IsPullback (fst G G).left (snd G G).left G.hom G.hom :=
    IsPullback.of_hasPullback G.hom G.hom
  have : IsProper (fst G G).left := MorphismProperty.of_isPullback H.flip ‹_›
  have : Flat (fst G G).left := MorphismProperty.of_isPullback H.flip inferInstance
  refine (fst G G).left.subsingleton_cohomology_of_forall_closedPoints L.obj
    (fun x ↦ L.obj.flat_stalk_over_target (fst G G).left x) (fun s hs n ↦ ?_) n
  rw [← RationalPoint.pointOfClosedPoint_apply s hs (IsLocalRing.closedPoint K)]
  refine ((Over.isPullback_lift_toUnit_comp_id
    (RationalPoint.pointOfClosedPoint s hs)).subsingleton_cohomology_fiber_iff_of_field
      L.obj n _).mpr ?_
  rw [← InvertibleSheaf.pullback_obj_obj]
  exact h _ n _ (by rw [← LineBundleClass.pullback_mk, hL, pullback_lift_toUnit_comp_id])

/-- **The twisted translates of a nondegenerate class are not all acyclic.** Let `c` be a
line-bundle class on a proper geometrically integral group scheme `G` over an algebraically closed
field `K` such that only finitely many `K`-points `a` of `G` satisfy `t_a^* c = c`, for instance an
ample class. Then for every class `e` there are a `K`-point `a` and a line bundle `L` in the class
`⟨a, id⟩_c · e`, which is `t_a^* c · c⁻¹ · e`, with nonzero cohomology in some degree. -/
theorem exists_nontrivial_cohomology_pairing_mul [GeometricallyIntegral G.hom]
    (c e : LineBundleClass G.left) [Finite (pairingKernel c (𝟙_ (Over (Spec (.of K)))))] :
    ∃ (a : 𝟙_ (Over (Spec (.of K))) ⟶ G) (n : ℕ) (L : InvertibleSheaf G.left),
      LineBundleClass.mk L = pairing c (toUnit G ≫ a) (𝟙 G) * e ∧
        Nontrivial (Cohomology L.obj n) := by
  by_contra! hne
  have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  have H : IsPullback (fst G G).left (snd G G).left G.hom G.hom :=
    IsPullback.of_hasPullback G.hom G.hom
  have : IsProper (snd G G).left := MorphismProperty.of_isPullback H ‹_›
  have : Flat (snd G G).left := MorphismProperty.of_isPullback H inferInstance
  have : IsCommMonObj G := isCommMonObj_of_isProper_of_geometricallyIntegral G
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective
    (pairing c (fst G G) (snd G G) * LineBundleClass.pullback (snd G G).left e)
  -- `L` is acyclic on the slices `G × {b}` for `b` outside the finite group `K(c)(K)`.
  let F : Set G.left := Set.range fun b : pairingKernel c (𝟙_ (Over (Spec (.of K)))) ↦
    b.val.left (IsLocalRing.closedPoint K)
  have hfib := (snd G G).left.subsingleton_cohomology_fiber_of_finite L.obj
    (fun x ↦ L.obj.flat_stalk_over_target _ x)
    (subsingleton_cohomology_of_forall_pairing_mul hne hL)
    (Set.finite_range _ : F.Finite) (fun s hs hsF n ↦ by
      have hp := RationalPoint.pointOfClosedPoint_apply s hs (IsLocalRing.closedPoint K)
      rw [← hp]
      refine ((Over.isPullback_lift_id_toUnit_comp
        (RationalPoint.pointOfClosedPoint s hs)).subsingleton_cohomology_fiber_iff_of_field
          L.obj n _).mpr ?_
      rw [← InvertibleSheaf.pullback_obj_obj]
      have hM := pullback_lift_id_toUnit_comp c e (RationalPoint.pointOfClosedPoint s hs)
      rw [← hL, LineBundleClass.pullback_mk] at hM
      refine subsingleton_cohomology_of_mem_ker_mumfordClass
        (hM ▸ pairing_toUnit_comp_id_mem_ker_mumfordClass c _) (fun h ↦ hsF ⟨⟨_, ?_⟩, hp⟩) n
      exact mem_pairingKernel_tensorUnit_iff.mpr (hM.symm.trans h))
  -- So `L` is acyclic on `G × {1}`, where it is trivial: a contradiction.
  have h₀ := ((Over.isPullback_lift_id_toUnit_comp
    (1 : 𝟙_ (Over (Spec (.of K))) ⟶ G)).subsingleton_cohomology_fiber_iff_of_field L.obj 0
      (IsLocalRing.closedPoint K)).mp (hfib _ 0)
  have h₁ := pullback_lift_id_toUnit_comp c e 1
  simp only [← hL, MonObj.comp_one, pairing_one_left, LineBundleClass.pullback_mk, mk_eq_one_iff,
    InvertibleSheaf.pullback_obj_obj] at h₁
  obtain ⟨i⟩ := h₁
  have : Nontrivial (Cohomology (InvertibleSheaf.trivial G.left).obj 0) :=
    Module.nontrivial_of_finrank_pos (R := Γ(G.left, ⊤)) (by simp)
  exact not_subsingleton _ ((subsingleton_cohomology_congr
    (i ≪≫ (InvertibleSheaf.trivialObjIsoUnit G.left).symm) 0).mp h₀)

/-- **A nondegenerate class is not acyclic.** Let `L` be a line bundle on a proper geometrically
integral group scheme `G` over an algebraically closed field `K` such that only finitely many
`K`-points `a` of `G` satisfy `t_a^* L ≅ L`, for instance an ample line bundle. Then `L` has nonzero
cohomology in some degree. -/
theorem exists_nontrivial_cohomology_of_finite_pairingKernel [GeometricallyIntegral G.hom]
    (L : InvertibleSheaf G.left)
    [Finite (pairingKernel (LineBundleClass.mk L) (𝟙_ (Over (Spec (.of K)))))] :
    ∃ n : ℕ, Nontrivial (Cohomology L.obj n) := by
  obtain ⟨a, n, M, hM, hn⟩ :=
    exists_nontrivial_cohomology_pairing_mul (LineBundleClass.mk L) (LineBundleClass.mk L)
  -- The line bundle `M` is the translate of `L` by `a`.
  rw [pairing_toUnit_comp_id_of_subsingleton, inv_mul_cancel_right, LineBundleClass.pullback_mk,
    LineBundleClass.mk_eq_mk_iff, InvertibleSheaf.pullback_obj_obj] at hM
  obtain ⟨i⟩ := hM
  refine ⟨n, not_subsingleton_iff_nontrivial.mp fun h ↦ not_subsingleton (Cohomology M.obj n) ?_⟩
  rwa [subsingleton_cohomology_congr i n, Scheme.Hom.subsingleton_cohomology_pullback_iff_of_isIso]

end TauCeti.GroupScheme
