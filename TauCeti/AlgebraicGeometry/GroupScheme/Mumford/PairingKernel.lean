/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Closure
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Kernel
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Ample
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.TrivialLocus
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Affine

/-!
# Finiteness of `K(L)` for an ample line bundle over a field

Let `G` be a proper geometrically integral group scheme over a field `K`, for instance an abelian
variety, and `c` a line-bundle class on `G`. The rational points `a` of `G` with `t_a^*c = c` form
the subgroup `K(c)(K)` of the points of `G`
(`TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernel`). This file proves that it is finite
when `c` is ample (`TauCeti.GroupScheme.finite_pairingKernel_of_isAmple`), and more generally that
the group of points of `K(c)` with values in any field over `K`, such as an algebraic closure, is
finite (`TauCeti.GroupScheme.finite_pairingKernel_of_isAmple_of_field`). This is the
finiteness of `K(L)` for ample `L` in Mumford's §6, which makes the Mumford map `φ_L` of an ample
line bundle on an abelian variety an isogeny onto the dual abelian variety.

The proof follows Mumford, first for perfect `K`. Let `Z ⊆ G` be the reduced Zariski closure of
`K(c)(K)`, a reduced closed subgroup scheme (`TauCeti.ClosedSubgroupScheme.ofPointSubgroup`). On
`Z ×_K G` consider the pairing `⟨i ∘ pr₁, pr₂⟩_c` of the inclusion `i : Z ⟶ G` with the
tautological point. It is trivial on the fibre over each point of `K(c)(K)`, and these points are
dense in `Z` (`TauCeti.ClosedSubgroupScheme.dense_pointValue_ofPointSubgroup`). The locus of points
of `Z` over whose fibre a line bundle is trivial is closed, so the pairing is trivial on every
fibre, and it is trivial along the unit section of `G`. The seesaw principle then makes it trivial
(`TauCeti.AlgebraicGeometry.LineBundleClass.eq_one_of_dense_setOf_pullback_fiberι_eq_one`): `i`
lies in `K(c)(Z)`, so the whole of `Z` lies in `K(c)`
(`TauCeti.GroupScheme.ofPointSubgroup_pairingKernel_arrow_mem_pairingKernel`). This step needs
neither ampleness nor the theorem of the cube.

If `c` is ample, its restriction to `Z` is an ample class in the kernel of the Mumford
correspondence of `Z`, and `[-1]^*` inverts such a class up to a class from the base, so `Z` is
finite over `K` (`TauCeti.GroupScheme.isFinite_hom_of_isAmple_of_mem_pairingKernel`). A finite
scheme over a field has finitely many rational points
(`AlgebraicGeometry.Scheme.Hom.finite_points_of_isFinite`), and every point of `K(c)(K)` is one of
`Z`.

The perfectness of `K` gives the reduced closure of a subgroup of rational points the structure of
a subgroup scheme. Over an arbitrary field `K`, the points with values in an extension `L` are the
rational points of the base change of `G` to `L`, since `K(c)` commutes with base change
(`TauCeti.AlgebraicGeometry.LineBundleClass.mem_pairingKernel_pullback_fst_iff`). Taking for `L` an
algebraic closure of `K`, the `K`-points inject into these, since the spectrum of a field extension
is an epimorphism of schemes; this proves the statement for `K`-points over any field, and then by
base change for points with values in any field `L`.

## Main results

* `TauCeti.GroupScheme.ofPointSubgroup_pairingKernel_arrow_mem_pairingKernel`: the reduced
  closure of `K(c)(K)` lies in `K(c)`.
* `TauCeti.GroupScheme.isFinite_ofPointSubgroup_pairingKernel`: for ample `c` this closure is
  finite over `K`.
* `TauCeti.GroupScheme.finite_pairingKernel_of_isAmple`: for ample `c` and any field `K`, the
  group `K(c)(K)` is finite.
* `TauCeti.GroupScheme.finite_pairingKernel_of_isAmple_of_field`: for ample `c` and any field
  `K`, the group of points of `K(c)` with values in any field over `K` is finite.

## References

* D. Mumford, *Abelian Varieties*, §6, Application 1, and §8, Theorem 1.
* J. S. Milne, *Abelian Varieties* (2008), I, Proposition 8.1 and Proposition 9.1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry LineBundleClass ClosedSubgroupScheme

universe u

section PerfectField

variable {K : Type u} [Field K] [PerfectField K] (G : Over (Spec (.of K))) [GrpObj G]
  [IsProper G.hom] [GeometricallyIntegral G.hom] (c : LineBundleClass G.left)

/-- **The closure of `K(c)(K)` lies in `K(c)`.** For a line-bundle class `c` on a proper
geometrically integral group scheme `G` over a perfect field, the inclusion of the reduced Zariski
closure of the group `K(c)(K)` of rational points of the kernel of the pairing of `c`, viewed as a
point of `G` with values in that closure, lies in the kernel of the pairing of `c`. -/
theorem ofPointSubgroup_pairingKernel_arrow_mem_pairingKernel :
    (ofPointSubgroup (G := Grp.mk G)
        (pairingKernel c (𝟙_ (Over (Spec (.of K)))))).val.arrow.hom.hom ∈
      pairingKernel c _ := by
  set H := pairingKernel c (𝟙_ (Over (Spec (.of K))))
  set P := ofPointSubgroup (G := Grp.mk G) H
  set Z : Over (Spec (.of K)) := (P.val : Grp (Over (Spec (.of K)))).X
  set i : Z ⟶ G := P.val.arrow.hom.hom
  let : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
  let : G.left.Over (Spec (.of K)) := ⟨G.hom⟩
  have : IsReduced Z.left := isReduced_ofPointSubgroup (G := Grp.mk G) H
  have : LocallyOfFiniteType Z.hom := locallyOfFiniteType_ofPointSubgroup (G := Grp.mk G) H
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have : IsProper (G.left ↘ Spec (.of K)) := ‹IsProper G.hom›
  have : GeometricallyIntegral (G.left ↘ Spec (.of K)) := ‹GeometricallyIntegral G.hom›
  rw [mem_pairingKernel_iff]
  have hη : η[G].left ≫ (G.left ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := Over.w η[G]
  refine eq_one_of_dense_setOf_pullback_fiberι_eq_one (S := Z.left) (X := G.left) hη _ ?_ ?_
  · -- The points of `Z` lying over `K(c)(K)` are dense, and the pairing is trivial on their
    -- fibres, which are copies of `G`.
    refine Dense.mono ?_ (dense_pointValue_ofPointSubgroup (G := Grp.mk G) H)
    rintro _ ⟨q, hq, rfl⟩
    -- `(Z ⊗ G).left` is `pullback Z.hom G.hom` (`Over.tensorObj_left`), and `Z.hom`, `G.hom` are
    -- the structure morphisms `Z.left ↘ Spec K`, `G.left ↘ Spec K` by the instances above.
    let g : G.left ⟶ Limits.pullback (Z.left ↘ Spec (.of K)) (G.left ↘ Spec (.of K)) :=
      (lift (toUnit G ≫ q) (𝟙 G)).left
    have hgsnd : g ≫ Limits.pullback.snd _ _ = 𝟙 _ := by
      simp only [g, Over.lift_left, Over.id_left]; exact Limits.pullback.lift_snd _ _ _
    have hgfst : g ≫ Limits.pullback.fst _ _ = G.hom ≫ q.left := by
      simp only [g, Over.lift_left, Over.comp_left, Over.toUnit_left]
      exact Limits.pullback.lift_fst _ _ _
    have hsq : IsPullback g (G.left ↘ Spec (.of K))
        (Limits.pullback.fst (Z.left ↘ Spec (.of K)) (G.left ↘ Spec (.of K))) q.left := by
      refine IsPullback.of_right ?_ hgfst (IsPullback.of_hasPullback _ _).flip
      rw [hgsnd, show q.left ≫ (Z.left ↘ Spec (.of K)) = 𝟙 _ from Over.w q]
      exact IsPullback.id_horiz _
    refine (LineBundleClass.pullback_eq_one_iff_pullback_fiberι_eq_one _ _ hsq).1 ?_
    refine (pullback_pairing c (lift (toUnit G ≫ q) (𝟙 G)) (fst Z G ≫ i) (snd Z G)).trans ?_
    rw [lift_fst_assoc, lift_snd, Category.assoc]
    exact mem_pairingKernel_tensorUnit_iff.mp hq
  · -- Along the unit section `⟨𝟙, 1⟩` of `Z ⊗ G`, the pairing is the pairing with the unit point.
    have hlift : Limits.pullback.lift (f := Z.hom) (g := G.hom) (𝟙 Z.left) (Z.hom ≫ η[G].left)
        (by simp) = (lift (𝟙 Z) (1 : Z ⟶ G)).left :=
      Limits.pullback.hom_ext (by simp) (by simp [Hom.one_def])
    refine (congrArg (fun f ↦ LineBundleClass.pullback f (pairing c (fst Z G ≫ i) (snd Z G)))
      hlift).trans ((pullback_pairing c _ _ _).trans ?_)
    rw [lift_fst_assoc, Category.id_comp, lift_snd]
    exact pairing_one_right c i

/-- **The closure of `K(c)(K)` is finite for ample `c`.** For an ample class `c` on a proper
geometrically integral group scheme `G` over a perfect field, the reduced Zariski closure of the
group `K(c)(K)` of rational points of the kernel of the pairing of `c` is finite over the field. -/
theorem isFinite_ofPointSubgroup_pairingKernel {c : LineBundleClass G.left}
    (hc : c.IsAmple) :
    IsFinite ((ofPointSubgroup (G := Grp.mk G)
      (pairingKernel c (𝟙_ (Over (Spec (.of K)))))).val : Grp (Over (Spec (.of K)))).X.hom :=
  GroupScheme.isFinite_hom_of_isAmple_of_mem_pairingKernel _ hc
    (ofPointSubgroup_pairingKernel_arrow_mem_pairingKernel G c)

/-- For an ample class `c` on a proper geometrically integral group scheme `G` over a perfect
field `K`, the group `K(c)(K)` of rational points `a` of `G` with `t_a^*c = c` is finite. -/
private theorem finite_pairingKernel_of_isAmple_of_perfect {c : LineBundleClass G.left}
    (hc : c.IsAmple) :
    Finite (pairingKernel c (𝟙_ (Over (Spec (.of K))))) := by
  set H := pairingKernel c (𝟙_ (Over (Spec (.of K))))
  set P := ofPointSubgroup (G := Grp.mk G) H
  set Z : Over (Spec (.of K)) := (P.val : Grp (Over (Spec (.of K)))).X
  have : IsFinite Z.hom := isFinite_ofPointSubgroup_pairingKernel G hc
  have : Finite (𝟙_ (Over (Spec (.of K))) ⟶ Z) := Z.hom.finite_points_of_isFinite
  -- Every point of `K(c)(K)` is a rational point of `Z`.
  have hlift (h : H) : ∃ q : 𝟙_ (Over (Spec (.of K))) ⟶ Z, q ≫ P.val.arrow.hom.hom = h :=
    (exists_comp_ofPointSubgroup_arrow_iff (G := Grp.mk G) H).2
      (subset_closure ⟨h, h.property, rfl⟩)
  choose q hq using hlift
  exact .of_injective q fun h h' hhh' ↦ Subtype.ext ((hq h).symm.trans
    ((congrArg (· ≫ P.val.arrow.hom.hom) hhh').trans (hq h')))

end PerfectField

open scoped CategoryTheory.Obj in
/-- Base change to a field `L` over `K`: if the rational `K(c)` of every ample class on every
proper geometrically integral group scheme over `L` is finite, then so is the group of `L`-points
`a` of `G` with `t_a^*c = c`, for `c` ample on `G` over `K`. -/
private theorem finite_pairingKernel_of_isAmple_of_baseChange {K : Type u} [Field K]
    (G : Over (Spec (.of K))) [GrpObj G] [IsProper G.hom] [GeometricallyIntegral G.hom]
    {c : LineBundleClass G.left} (hc : c.IsAmple) (L : Type u) [Field L] [Algebra K L]
    (hL : ∀ (G' : Over (Spec (.of L))) [GrpObj G'] [IsProper G'.hom]
      [GeometricallyIntegral G'.hom] {c' : LineBundleClass G'.left}, c'.IsAmple →
        Finite (pairingKernel c' (𝟙_ (Over (Spec (.of L)))))) :
    Finite (pairingKernel c (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))))) := by
  set s := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have : IsAffineHom (Limits.pullback.fst G.hom s) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback G.hom s).flip (isAffineHom_of_isAffine s)
  have : IsProper ((Over.pullback s).obj G).hom :=
    inferInstanceAs (IsProper (Limits.pullback.snd G.hom s))
  have : GeometricallyIntegral ((Over.pullback s).obj G).hom :=
    inferInstanceAs (GeometricallyIntegral (Limits.pullback.snd G.hom s))
  have := hL ((Over.pullback s).obj G) (hc.pullback (Limits.pullback.fst G.hom s))
  -- The `L`-points of `G` over `K` are the rational points of the base change of `G` to `L`.
  let e : (Over.map s).obj (𝟙_ (Over (Spec (.of L)))) ≅ Over.mk s :=
    Over.isoMk (Iso.refl _) (Category.id_comp _)
  let φ (a : pairingKernel c (Over.mk s)) :
      pairingKernel (LineBundleClass.pullback (Limits.pullback.fst G.hom s) c)
        (𝟙_ (Over (Spec (.of L)))) :=
    ⟨(Over.mapPullbackAdj s).homEquiv _ G (e.hom ≫ a.val), by
      rw [mem_pairingKernel_pullback_fst_iff, Equiv.symm_apply_apply]
      exact comp_mem_pairingKernel a.property e.hom⟩
  refine .of_injective φ fun a b hab ↦ Subtype.ext ?_
  have h := ((Over.mapPullbackAdj s).homEquiv _ G).injective (congrArg Subtype.val hab)
  exact (cancel_epi e.hom).mp h

/-- **`K(L)` is finite for ample `L`.** For an ample class `c` on a proper geometrically integral
group scheme `G` over a field `K`, such as an abelian variety, the group `K(c)(K)` of rational
points `a` of `G` with `t_a^*c = c` is finite. Over an algebraically closed field this is the
finiteness of the kernel of the Mumford map `φ_L`. -/
theorem finite_pairingKernel_of_isAmple {K : Type u} [Field K] (G : Over (Spec (.of K)))
    [GrpObj G] [IsProper G.hom] [GeometricallyIntegral G.hom] {c : LineBundleClass G.left}
    (hc : c.IsAmple) : Finite (pairingKernel c (𝟙_ (Over (Spec (.of K))))) := by
  set s := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have := finite_pairingKernel_of_isAmple_of_baseChange G hc (AlgebraicClosure K)
    fun G' _ _ _ _ hc' ↦ finite_pairingKernel_of_isAmple_of_perfect G' hc'
  -- A rational point is determined by the `AlgebraicClosure K`-point it induces, since `s` is an
  -- epimorphism of schemes.
  refine .of_injective (fun a ↦ (⟨toUnit (Over.mk s) ≫ a.val,
    comp_mem_pairingKernel a.property _⟩ : pairingKernel c (Over.mk s))) fun a b hab ↦ ?_
  have h := congrArg (fun x : pairingKernel c (Over.mk s) ↦ x.val.left) hab
  simp only [Over.comp_left, Over.toUnit_left, Over.mk_hom] at h
  exact Subtype.ext (Over.OverMorphism.ext ((cancel_epi s).mp h))

/-- **`K(L)` is finite for ample `L`, with values in any field.** For an ample class `c` on a
proper geometrically integral group scheme `G` over a field `K` and any field `L` over `K`, such
as an algebraic closure of `K`, the group of `L`-points `a` of `G` with `t_a^*c = c` is finite. -/
theorem finite_pairingKernel_of_isAmple_of_field {K : Type u} [Field K]
    (G : Over (Spec (.of K))) [GrpObj G] [IsProper G.hom] [GeometricallyIntegral G.hom]
    {c : LineBundleClass G.left} (hc : c.IsAmple) (L : Type u) [Field L] [Algebra K L] :
    Finite (pairingKernel c (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))))) :=
  finite_pairingKernel_of_isAmple_of_baseChange G hc L
    fun G' _ _ _ _ hc' ↦ finite_pairingKernel_of_isAmple G' hc'

end TauCeti.GroupScheme
