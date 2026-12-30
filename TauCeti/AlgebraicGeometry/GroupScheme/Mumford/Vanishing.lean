/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FieldProduct.Twist
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Vanishing of the cohomology of a line bundle in the kernel of the Mumford correspondence

Let `G` be a proper geometrically integral group scheme over a field `K`, that is, an abelian
variety, and let `L` be a line bundle on `G` whose class lies in the kernel of the Mumford
correspondence `c ↦ m^*c · (p₁^*c · p₂^*c)⁻¹`. If `L` is not trivial, then all its cohomology
vanishes (`TauCeti.GroupScheme.subsingleton_cohomology_of_mem_ker_mumfordClass`).

In degree zero, a nonzero section of `L` pulls back along the inversion to a nonzero section of
`[-1]^* L ≅ L^∨`, and nonzero sections of `L` and of its dual trivialize `L`. In general, let
`x ∈ Hⁿ(G, L)`. The class `m^* x` lives in `Hⁿ(G × G, p₁^* L ⊗ p₂^* L)`, and
`Rⁿ p₂_* (p₁^* L ⊗ p₂^* L) ≅ Hⁿ(G, L) ⊗ L` has no nonzero global section, so `m^* x` vanishes over
every affine open of the second factor. Pulling back along `g ↦ (g, 1)`, a section of `m`, gives
`x = 0`.

## References

* D. Mumford, *Abelian Varieties*, §8.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonObj AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

variable {K : Type u} [Field K] {G : Over (Spec (.of K))} [GrpObj G] [IsProper G.hom]
  [GeometricallyIntegral G.hom]

/-- A line bundle in the kernel of the Mumford correspondence of a proper geometrically integral
group scheme over a field has no nonzero global section unless it is trivial. -/
theorem unitHom_eq_zero_of_mem_ker_mumfordClass_of_ne_one {L : InvertibleSheaf G.left}
    (hL : LineBundleClass.mk L ∈ (mumfordClass G).ker) (hne : LineBundleClass.mk L ≠ 1)
    (s : 𝟙_ G.left.Modules ⟶ L.obj) : s = 0 := by
  by_contra hs
  have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
  have : Subsingleton (LineBundleClass (𝟙_ (Over (Spec (.of K)))).left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of K))))
  -- The inversion is an isomorphism with `[-1]^* L ≅ L^∨`.
  have hinv : LineBundleClass.pullback ι[G].left (LineBundleClass.mk L) =
      LineBundleClass.mk L.dual := by
    have h := pullback_zpow_id_of_mem_ker_mumfordClass hL (-1)
    rwa [zpow_neg_one, ← GrpObj.inv_eq_inv, Subsingleton.elim
      (LineBundleClass.pullback η[G].left (LineBundleClass.mk L)) 1, LineBundleClass.pullback_one,
      one_zpow, _root_.mul_one, zpow_neg_one, LineBundleClass.inv_mk] at h
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp ((LineBundleClass.pullback_mk _ _).symm.trans hinv)
  let F := Scheme.Modules.pullback ι[G].left
  have : F.IsEquivalence := inferInstance
  let t : 𝟙_ G.left.Modules ⟶ L.dual.obj :=
    (Scheme.Modules.pullbackObjUnitIso ι[G].left).inv ≫ F.map s ≫
      eqToHom (InvertibleSheaf.pullback_obj_obj ι[G].left L).symm ≫ e.hom
  have ht : t ≠ 0 := by
    simpa [t, Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero,
      F.map_eq_zero_iff] using hs
  have h {M : G.left.Modules} {φ : 𝟙_ G.left.Modules ⟶ M} (hφ : φ ≠ 0) : ∃ x : Γ(M, ⊤), x ≠ 0 :=
    ⟨M.unitHomEquivTop φ, fun h ↦ hφ (M.unitHomEquivTop.injective
      (h.trans M.unitHomEquivTop_zero.symm))⟩
  exact hne ((InvertibleSheaf.mk_eq_one_iff_exists_ne_zero_of_isField
    (isField_of_universallyClosed K G.hom)
    (by rw [← LineBundleClass.inv_mk, mul_inv_cancel])).mpr ⟨h hs, h ht⟩)

/-- **Vanishing of cohomology** (Mumford, §8). Let `G` be a proper geometrically integral group
scheme over a field, that is, an abelian variety, and `L` a line bundle on `G` whose class lies in
the kernel of the Mumford correspondence. If `L` is not trivial, then `Hⁿ(G, L) = 0` for all
`n`. -/
theorem subsingleton_cohomology_of_mem_ker_mumfordClass {L : InvertibleSheaf G.left}
    (hL : LineBundleClass.mk L ∈ (mumfordClass G).ker) (hne : LineBundleClass.mk L ≠ 1) (n : ℕ) :
    Subsingleton (Scheme.Modules.Cohomology L.obj n) := by
  have hmul := mem_ker_mumfordClass_iff_of_subsingleton.mp hL
  rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
    ← LineBundleClass.mk_tensorProduct] at hmul
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmul
  have H : IsPullback (fst G G).left (snd G G).left G.hom G.hom :=
    IsPullback.of_hasPullback G.hom G.hom
  let E := (InvertibleSheaf.toFiniteLocallyFree G.left).obj L
  let N := (Scheme.Modules.pullback μ[G].left).obj L.obj
  let e' : N ≅ (Scheme.Modules.pullback (fst G G).left).obj L.obj ⊗
      (Scheme.Modules.pullback (snd G G).left).obj E.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj μ[G].left L).symm ≪≫ e ≪≫
      InvertibleSheaf.tensorProductObjIso _ _ ≪≫
      (eqToIso (InvertibleSheaf.pullback_obj_obj (fst G G).left L) ⊗ᵢ
        eqToIso (InvertibleSheaf.pullback_obj_obj (snd G G).left L))
  have hN (φ : 𝟙_ G.left.Modules ⟶ ((snd G G).left.higherDirectImage n).obj N) : φ = 0 := by
    have h := H.hom_higherDirectImage_tensor_eq_zero_of_forall_hom_eq_zero L.obj E
      (unitHom_eq_zero_of_mem_ker_mumfordClass_of_ne_one hL hne) n
      (φ ≫ ((snd G G).left.higherDirectImage n).map e'.hom)
    exact (Preadditive.IsIso.comp_right_eq_zero _ _).mp h
  have : IsProper (snd G G).left := MorphismProperty.of_isPullback H ‹_›
  have hs : (lift (𝟙 G) (1 : G ⟶ G)).left ≫ μ[G].left = 𝟙 _ := by
    rw [← Over.comp_left, Hom.one_def, MonObj.lift_comp_one_right]
    simp
  have hzero (x : Scheme.Modules.cohomologyOn L.obj n ⊤) : x = 0 := by
    refine Scheme.Hom.cohomologyOnPullback_comp_cohomologyOnPullback_injective hs L.obj n ⊤ ?_
    rw [ConcreteCategory.comp_apply, map_zero]
    refine (snd G G).left.cohomologyOnPullback_eq_zero_of_comp_apply_eq N n
      (fun V hV ↦ (snd G G).left.cohomologyOnRes_eq_zero_of_forall_hom_eq_zero N n hN _ hV)
      (lift (𝟙 G) (1 : G ⟶ G)).left (η[G].left (default : Spec (.of K))) fun x ↦ ?_
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd, Hom.one_def, Over.comp_left,
      Scheme.Hom.comp_apply]
    exact congrArg _ (Subsingleton.elim (α := Spec (.of K)) _ _)
  have : Subsingleton (Scheme.Modules.cohomologyOn L.obj n ⊤) :=
    ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩
  exact (Scheme.Modules.cohomologyOnTopIso L.obj n).addCommGroupIsoToAddEquiv.symm.subsingleton

end TauCeti.GroupScheme
