/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.PairingKernel
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Fibers.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Equidimensional
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.ResidueFiber
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Surjective
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Translation.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Vanishing
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.LineBundle.TrivialLocus.Flat
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Fiber
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Slice

/-!
# The fibres of the homomorphism attached to a line bundle

Let `G` be a proper, flat group scheme with geometrically integral fibres over a locally Noetherian
base `S`, and let `c` and `d` be line bundle classes on `G`. Write `φ_c(a) = t_a^* c ⊗ c⁻¹` for the
homomorphism attached to `c`. This file studies the closed subscheme `φ_c⁻¹(d)` of `G` whose points
`a` are those with `φ_c(a) = d`, for `d` trivial along the unit section
(`TauCeti.AlgebraicGeometry.LineBundleClass.pairingFiberIdeal`).

Suppose that the kernel `K(c)` of `φ_c` is finite over `S`. This holds if `c` is relatively ample
(`TauCeti.GroupScheme.isFinite_pairingKernelScheme_of_isRelativelyAmple`), but also for the inverse
of a relatively ample class. Then `φ_c⁻¹(d)` is finite and flat over `S`. If moreover `d` lies in
`Pic⁰`, which is the condition `mumfordClass G d = 1`, then it is surjective over `S`; over the
points of `S` over which `d` does not lie in `Pic⁰` it is empty
(`pullback_fiberι_mumfordClass_eq_one_of_mem_support_pairingFiberIdeal`). In particular `K(c)` is
then a finite flat group scheme, over a base on which no integer has to be invertible.

Finiteness holds since two points of `φ_c⁻¹(d)` over an algebraically closed field differ by an
element of `K(c)`, which has finitely many points over this field, and surjectivity since `φ_c` is
surjective onto `Pic⁰` over such a field. For flatness, near a point of `φ_c⁻¹(d)` the restriction
of `pairingFiberClass c d` to each fibre of the first projection lies in `Pic⁰`, so it has no
cohomology if it is not trivial, and the general criterion
`TauCeti.AlgebraicGeometry.LineBundleClass.flat_subschemeι_trivialLocus_comp` applies: a smooth
fibre of `G` is Cohen–Macaulay, so its local rings at closed points have depth `dim G_s`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.isFinite_subschemeι_pairingFiberIdeal_comp`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.flat_subschemeι_pairingFiberIdeal_comp`: if `K(c)` is
  finite over `S`, the morphism `φ_c⁻¹(d) ⟶ S` is finite and flat.
* `TauCeti.AlgebraicGeometry.LineBundleClass.surjective_subschemeι_pairingFiberIdeal_comp`: it is
  surjective if `d` lies in `Pic⁰`.
* `TauCeti.GroupScheme.flat_pairingKernelScheme_of_isFinite` and
  `TauCeti.GroupScheme.flat_pairingKernelScheme_of_isRelativelyAmple`: `K(c)` is flat over `S` if
  it is finite over `S`, for instance if `c` is relatively ample.

## References

* D. Mumford, *Abelian Varieties*, §§8, 13 and 23
* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, Chapter 6, §2
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TauCeti.GroupScheme
open scoped MonObj

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {S : Scheme.{u}} {G : Over S}

variable [GrpObj G] [IsLocallyNoetherian S] [IsProper G.hom] [Flat G.hom]
  [GeometricallyIntegral G.hom] {c d : LineBundleClass G.left}

section Fiber

open scoped CategoryTheory.Obj

variable {K : Type u} [Field K] (s : Spec (.of K) ⟶ S)
  (a : (Over.map s).obj (𝟙_ (Over (Spec (.of K)))) ⟶ G)

omit [GrpObj G] [IsLocallyNoetherian S] [IsProper G.hom] [Flat G.hom]
  [GeometricallyIntegral G.hom] in
/-- For a point `a` of `G` over `s : Spec K ⟶ S`, the morphism `x ↦ (a, x)` from the base change
`G_K` to `G ×_S G`. It identifies `G_K` with the fibre of the first projection over `a`. -/
private noncomputable def fiberMap (s : Spec (.of K) ⟶ S)
    (a : (Over.map s).obj (𝟙_ (Over (Spec (.of K)))) ⟶ G) :
    (Over.map s).obj ((Over.pullback s).obj G) ⟶ G ⊗ G :=
  CartesianMonoidalCategory.lift ((Over.map s).map (toUnit _) ≫ a)
    ((Over.mapPullbackAdj s).counit.app G)

omit [GrpObj G] [IsLocallyNoetherian S] [IsProper G.hom] [Flat G.hom]
  [GeometricallyIntegral G.hom] in
private theorem isPullback_fiberMap :
    IsPullback (fiberMap s a).left ((Over.pullback s).obj G).hom
      (Limits.pullback.fst G.hom G.hom) a.left := by
  rw [fiberMap, ← Over.fst_left]
  exact Over.isPullback_lift_map_toUnit_comp_counit s a

omit [GrpObj G] [IsLocallyNoetherian S] [IsProper G.hom] [Flat G.hom]
  [GeometricallyIntegral G.hom] in
/-- Every point `y` of `G` is the image of a point `b : Spec K ⟶ G` with values in a field, over the
image of `y` in `S`. The base change of `G` along `Spec K ⟶ S` is the fibre of the first projection
over `b`. -/
private theorem exists_isPullback_fiberMap (y : G.left) :
    ∃ (K : Type u) (_ : Field K) (s : Spec (.of K) ⟶ S)
      (a : (Over.map s).obj (𝟙_ (Over (Spec (.of K)))) ⟶ G) (b : Spec (.of K) ⟶ G.left),
      IsPullback (fiberMap s a).left ((Over.pullback s).obj G).hom
        (Limits.pullback.fst G.hom G.hom) b ∧
      b (IsLocalRing.closedPoint K) = y ∧ s (IsLocalRing.closedPoint K) = G.hom y := by
  obtain ⟨K, _, b, hb⟩ : ∃ (K : Type u) (_ : Field K) (b : Spec (.of K) ⟶ G.left),
      b (IsLocalRing.closedPoint K) = y :=
    ⟨_, inferInstance, G.left.fromSpecResidueField y, Scheme.fromSpecResidueField_apply _ _⟩
  let a : (Over.map (b ≫ G.hom)).obj (𝟙_ (Over (Spec (.of K)))) ⟶ G := Over.homMk b (by simp)
  refine ⟨K, inferInstance, b ≫ G.hom, a, b, ?_, hb,
    (Scheme.Hom.comp_apply _ _ _).trans (congrArg (fun x ↦ G.hom x) hb)⟩
  simpa only [a, Over.homMk_left] using isPullback_fiberMap (b ≫ G.hom) a

omit [IsLocallyNoetherian S] [IsProper G.hom] [Flat G.hom] [GeometricallyIntegral G.hom] in
/-- The restriction of `pairingFiberClass c d` to the fibre over `a` is `φ_c(a) ⊗ d⁻¹` on `G_K`. -/
private theorem pullback_fiberMap (c d : LineBundleClass G.left) :
    pullback (fiberMap s a).left (pairingFiberClass c d) =
      pairing (G := (Over.pullback s).obj G) (pullback (Limits.pullback.fst G.hom s) c)
        (toUnit _ ≫ (Over.mapPullbackAdj s).homEquiv _ _ a) (𝟙 ((Over.pullback s).obj G)) *
        (pullback (Limits.pullback.fst G.hom s) d :
          LineBundleClass ((Over.pullback s).obj G).left)⁻¹ := by
  have h : ((Over.mapPullbackAdj s).homEquiv _ _).symm
      (toUnit ((Over.pullback s).obj G) ≫ (Over.mapPullbackAdj s).homEquiv _ _ a) =
        (Over.map s).map (toUnit _) ≫ a := by
    rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  rw [pairing_pullback_fst, h, Adjunction.homEquiv_symm_id, fiberMap,
    pullback_lift_pairingFiberClass, Over.mapPullbackAdj_counit_app]
  simp only [Over.homMk_left]

/-- A point `a` of `G` over a field lies on `φ_c⁻¹(d)` exactly when `φ_c(a) ⊗ d⁻¹` is trivial. -/
private theorem exists_comp_eq_iff (hd : pullback η[G].left d = 1) :
    (∃ x : Spec (.of K) ⟶ (c.pairingFiberIdeal d).subscheme,
      x ≫ (c.pairingFiberIdeal d).subschemeι = a.left) ↔
      pullback (fiberMap s a).left (pairingFiberClass c d) = 1 := by
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  rw [← trivialLocus_le_ker_iff_of_isPullback (by simp) _
    (pullback_lift_id_unit_pairingFiberClass c hd) (isPullback_fiberMap s a),
    ← pairingFiberIdeal_def, ← Scheme.IdealSheafData.existsUnique_lift_iff_le_ker]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx, fun _ h ↦
    (cancel_mono (c.pairingFiberIdeal d).subschemeι).1 (h.trans hx.symm)⟩, ExistsUnique.exists⟩

end Fiber

/-- Two geometric points of `φ_c⁻¹(d)` over the same point of `S` differ by an element of the finite
group `K(c)`, so `φ_c⁻¹(d)` is quasi-finite over `S`. -/
private theorem locallyQuasiFinite_subschemeι_pairingFiberIdeal_comp
    (hc : IsFinite (c.pairingKernelScheme.val : Grp (Over S)).X.hom)
    (hd : pullback η[G].left d = 1) :
    LocallyQuasiFinite ((c.pairingFiberIdeal d).subschemeι ≫ G.hom) := by
  refine .of_finite_comp_eq _ fun Ω _ _ s ↦ ?_
  have := finite_pairingKernel_of_isFinite G hc s
  rcases isEmpty_or_nonempty
      {x : Spec (.of Ω) ⟶ _ // x ≫ (c.pairingFiberIdeal d).subschemeι ≫ G.hom = s}
    with h | ⟨⟨x₀, hx₀⟩⟩
  · infer_instance
  let F (x : {x : Spec (.of Ω) ⟶ _ // x ≫ (c.pairingFiberIdeal d).subschemeι ≫ G.hom = s}) :
      Over.mk s ⟶ G := Over.homMk (x.val ≫ (c.pairingFiberIdeal d).subschemeι)
        ((Category.assoc _ _ _).trans x.property)
  have hF (x) : pairing c (fst _ G ≫ F x) (snd _ G) = pullback (snd (Over.mk s) G).left d :=
    (pairingFiberIdeal_le_ker_iff hd).1
      ((c.pairingFiberIdeal d).ker_subschemeι.ge.trans (Scheme.Hom.le_ker_comp _ _))
  have hmem (x) : F x * (F ⟨x₀, hx₀⟩)⁻¹ ∈ pairingKernel c (Over.mk s) := by
    rw [mem_pairingKernel_iff, MonObj.comp_mul, GrpObj.comp_inv,
      ← pairingHom_apply (cubeClass_eq_one c)]
    simp only [map_mul, map_inv, _root_.mul_apply, _root_.inv_apply, pairingHom_apply, hF,
      mul_inv_cancel]
  refine .of_injective (fun x ↦ (⟨_, hmem x⟩ : pairingKernel c (Over.mk s))) fun x y hxy ↦ ?_
  have h := mul_right_cancel (congrArg Subtype.val hxy)
  exact Subtype.ext ((cancel_mono (c.pairingFiberIdeal d).subschemeι).1 congr($(h).left))

/-- If `K(c)` is finite over `S` and `d` is trivial along the unit section, then `φ_c⁻¹(d)` is
finite over `S`. It may be empty. -/
theorem isFinite_subschemeι_pairingFiberIdeal_comp
    (hc : IsFinite (c.pairingKernelScheme.val : Grp (Over S)).X.hom)
    (hd : pullback η[G].left d = 1) : IsFinite ((c.pairingFiberIdeal d).subschemeι ≫ G.hom) := by
  have := locallyQuasiFinite_subschemeι_pairingFiberIdeal_comp hc hd
  exact (IsFinite.iff_isProper_and_locallyQuasiFinite _).2 ⟨inferInstance, this⟩

open scoped CategoryTheory.Obj in
/-- Over an algebraically closed field, `d` in `Pic⁰` is of the form `φ_c(a)` if `K(c)` is
finite. -/
private theorem exists_pullback_fiberMap_eq_one {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (hc : IsFinite (c.pairingKernelScheme.val : Grp (Over S)).X.hom)
    (hd : mumfordClass G d = 1) :
    ∃ a, pullback (fiberMap s a).left (pairingFiberClass c d) = 1 := by
  let G' := (Over.pullback s).obj G
  let c' : LineBundleClass G'.left := pullback (Limits.pullback.fst G.hom s) c
  have : Finite (pairingKernel c' (𝟙_ (Over (Spec (.of Ω))))) :=
    finite_pairingKernel_of_isFinite G' (isFinite_pairingKernelScheme_pullback_fst G hc s) (𝟙 _)
  obtain ⟨b, hb⟩ :=
    TauCeti.GroupScheme.exists_pairing_eq_of_mem_ker_mumfordClass c'
      ((pullback_fst_mem_ker_mumfordClass_iff s d).2 (by rw [hd, pullback_one]))
  refine ⟨((Over.mapPullbackAdj s).homEquiv _ _).symm b, ?_⟩
  rw [pullback_fiberMap, Equiv.apply_symm_apply, mul_inv_eq_one]
  exact hb

/-- If `K(c)` is finite over `S` and `d` lies in `Pic⁰` and is trivial along the unit section, then
`φ_c⁻¹(d)` is surjective over `S`. -/
theorem surjective_subschemeι_pairingFiberIdeal_comp
    (hc : IsFinite (c.pairingKernelScheme.val : Grp (Over S)).X.hom)
    (hd : pullback η[G].left d = 1) (hd' : mumfordClass G d = 1) :
    Surjective ((c.pairingFiberIdeal d).subschemeι ≫ G.hom) := by
  refine Scheme.Hom.surjective_of_geometricPoint_lifts _ fun Ω _ _ s ↦ ?_
  obtain ⟨a, ha⟩ := exists_pullback_fiberMap_eq_one s hc hd'
  obtain ⟨z, hz⟩ := (exists_comp_eq_iff s a hd).2 ha
  exact ⟨z, by rw [← Category.assoc, hz]; simp⟩

omit [IsLocallyNoetherian S] [Flat G.hom] in
open scoped CategoryTheory.Obj in
/-- The cohomology of `φ_c(a) ⊗ d⁻¹` on the fibre over `a` vanishes if this class is not trivial,
since it lies in `Pic⁰` if `d` does on the fibre of `G` in question. -/
private theorem subsingleton_cohomology_pullback_fiberι
    {L : InvertibleSheaf (Limits.pullback G.hom G.hom)}
    (hL : mk L = pairingFiberClass c d) {y : G.left}
    (hd : pullback ((Limits.pullback.fst G.hom G.hom ≫ G.hom).fiberι (G.hom y))
      (mumfordClass G d) = 1)
    (hy : pullback ((Limits.pullback.fst G.hom G.hom).fiberι y) (mk L) ≠ 1) (n : ℕ) :
    Subsingleton (Scheme.Modules.Cohomology ((Scheme.Modules.pullback
      ((Limits.pullback.fst G.hom G.hom).fiberι y)).obj L.obj) n) := by
  obtain ⟨K, _, s, a, b, H, rfl, hs⟩ := exists_isPullback_fiberMap y
  rw [← hs] at hd
  let G' := (Over.pullback s).obj G
  let M : InvertibleSheaf G'.left := (InvertibleSheaf.pullback (fiberMap s a).left).obj L
  have hM : pullback (fiberMap s a).left (mk L) = mk M := pullback_mk _ _
  rw [Ne, ← pullback_eq_one_iff_pullback_fiberι_eq_one _ _ H, hM] at hy
  rw [H.subsingleton_cohomology_fiber_iff_of_field L.obj n (IsLocalRing.closedPoint _),
    ← InvertibleSheaf.pullback_obj_obj]
  refine subsingleton_cohomology_of_mem_ker_mumfordClass (G := G') (L := M) ?_ hy n
  rw [← hM, hL, pullback_fiberMap]
  exact mul_mem (pairing_toUnit_comp_id_mem_ker_mumfordClass _ _)
    (inv_mem ((pullback_fst_mem_ker_mumfordClass_iff s d).2 hd))

open scoped CategoryTheory.Obj in
/-- If `φ_c⁻¹(d)` has a point `z`, for `d` trivial along the unit section, then `d` lies in `Pic⁰`
on the fibre of `G` over the image of `z` in `S`. So `φ_c⁻¹(d)` is empty over the points of `S` over
which `d` does not lie in `Pic⁰`. -/
theorem pullback_fiberι_mumfordClass_eq_one_of_mem_support_pairingFiberIdeal
    (hd : pullback η[G].left d = 1) {z : G.left} (hz : z ∈ (c.pairingFiberIdeal d).support) :
    pullback ((Limits.pullback.fst G.hom G.hom ≫ G.hom).fiberι (G.hom z)) (mumfordClass G d) =
      1 := by
  obtain ⟨K, _, s, a, b, H, rfl, hs⟩ := exists_isPullback_fiberMap z
  rw [mem_support_pairingFiberIdeal_iff hd, ← pullback_eq_one_iff_pullback_fiberι_eq_one _ _ H,
    pullback_fiberMap, mul_inv_eq_one] at hz
  rw [← hs]
  refine (pullback_fst_mem_ker_mumfordClass_iff s d).1 ?_
  rw [← hz]
  exact pairing_toUnit_comp_id_mem_ker_mumfordClass (G := (Over.pullback s).obj G) _ _

/-- If `K(c)` is finite over `S` and `d` is trivial along the unit section, then `φ_c⁻¹(d)` is flat
over `S`. -/
theorem flat_subschemeι_pairingFiberIdeal_comp
    (hc : IsFinite (c.pairingKernelScheme.val : Grp (Over S)).X.hom)
    (hd : pullback η[G].left d = 1) : Flat ((c.pairingFiberIdeal d).subschemeι ≫ G.hom) := by
  obtain ⟨L, hL⟩ := mk_surjective (pairingFiberClass c d)
  have hZ : c.pairingFiberIdeal d = (mk L).trivialLocus (Limits.pullback.fst G.hom G.hom) := by
    rw [hL, pairingFiberIdeal_def]
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have := locallyQuasiFinite_subschemeι_pairingFiberIdeal_comp hc hd
  rw [hZ] at this ⊢
  refine flat_subschemeι_trivialLocus_comp (by simp) L
    (hL ▸ pullback_lift_id_unit_pairingFiberClass c hd) (fun x z hz ↦ ?_) fun y z hyz hz hy n ↦ ?_
  · rw [topologicalKrullDim_fiber_of_isPullback (IsPullback.of_hasPullback G.hom G.hom).flip,
      G.hom.apply_fiberι]
    have hcl : IsClosed {z} := Scheme.Hom.isClosed_singleton_of_fiberι_mem_range
      ((mk L).trivialLocus (Limits.pullback.fst G.hom G.hom)).subschemeι G.hom
      (by rwa [Scheme.IdealSheafData.range_subschemeι])
    let F := (Over.pullback (S.fromSpecResidueField x)).obj G
    let : GrpObj F := CategoryTheory.Functor.grpObjObj
    -- `Over.mk F.hom` is `F` by the eta rule for structures. Below, the scheme `F.left` is the
    -- fibre `G.hom.fiber x`, since both are defined as the same pullback.
    have : GrpObj (Over.mk F.hom) := ‹GrpObj F›
    have : Smooth F.hom := smooth_of_grpObj (K := S.residueField x) F.hom
    exact (depth_stalk_eq_topologicalKrullDim (k := S.residueField x) F hcl).ge
  · exact subsingleton_cohomology_pullback_fiberι hL
      ((hyz.map G.hom.continuous).mem_open (isClopen_setOf_pullback_fiberι_mumfordClass_eq_one
        (i := 𝟙 G.left) (t := 𝟙 S) (.of_vert_isIso ⟨by simp⟩) (by simp) d).2
          (pullback_fiberι_mumfordClass_eq_one_of_mem_support_pairingFiberIdeal hd (hZ ▸ hz))) hy n

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass

variable {S : Scheme.{u}} (G : Over S) [GrpObj G] [IsLocallyNoetherian S] [IsProper G.hom]
  [Flat G.hom] [GeometricallyIntegral G.hom] {c : LineBundleClass G.left}

/-- If the kernel `K(c)` of the homomorphism attached to `c` is finite over the base, then it is
flat. So it is a finite locally free group scheme. -/
theorem flat_pairingKernelScheme_of_isFinite
    (hc : IsFinite (c.pairingKernelScheme.val : Grp (Over S)).X.hom) :
    Flat (c.pairingKernelScheme.val : Grp (Over S)).X.hom := by
  rw [pairingKernelScheme_hom_iff _ @Flat, ← pairingFiberIdeal_one]
  exact flat_subschemeι_pairingFiberIdeal_comp hc (pullback_one _)

/-- The kernel `K(c)` of the homomorphism attached to a relatively ample class `c` is flat over the
base. Together with its finiteness, this says that it is a finite locally free group scheme. -/
theorem flat_pairingKernelScheme_of_isRelativelyAmple (hc : c.IsRelativelyAmple G.hom) :
    Flat (c.pairingKernelScheme.val : Grp (Over S)).X.hom :=
  flat_pairingKernelScheme_of_isFinite G (isFinite_pairingKernelScheme_of_isRelativelyAmple G hc)

end TauCeti.GroupScheme
