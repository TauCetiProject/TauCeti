/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross.Left
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Real
public import TauCeti.Geometry.Manifold.Boundary.Collar.Product
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Triple
import TauCeti.AlgebraicTopology.Singular.Cubical.CrossProduct.Assoc
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross.Cubical
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Path

/-!
# The collar suspension of a cross product with the normal interval

Let `c : D × [0, 1) → X` be a collar of a subset `D` of a Hausdorff space `X`, such as the boundary
of a manifold, and `z ∈ D`. The collar suspension `Hₖ₊₁(X, X ∖ {c (z, 1 / 2)}) ≅ Hₖ(D, D ∖ {z})`
(`TauCeti.IsCollar.localHomologySuccIso`) computes the local images of the connecting morphism of
`(X, D)`. There is also a map in the other direction, defined by a cross product: a local class `a`
of `D` at `z` goes to `[−∂r] × a`, where `[−∂r]` is the class in `H₁(ℝ, ℝ ∖ {0})` of a path crossing
`0` from right to left (`TauCeti.realLocalOrientation`), read in the chart
`(s, y) ↦ c (y, Real.sigmoid s)` of the collar. In this chart the depth increases with `s`, so the
path runs towards `D`: this is the convention of the outward normal first. This file proves that the
two maps are inverse to each other, with sign `+1` in every degree
(`TauCeti.IsCollar.localHomologySuccIso_hom_crossLeft`).

## Proof

The statement is first proved in the model `B × [0, 1)`
(`TauCeti.CollarModel.localHomologySuccIso_hom_cylinderChart_crossLeft`), where the collar
suspension is the connecting morphism of the triple of `B × [0, 1)`, the complement of `(b, 1 / 2)`
and the complement of the segment `{b} × [0, 1 / 2]`. Represent `a` by a normalized cubical chain
`d` of `B` and `[−∂r]` by the path `γ : t ↦ 1 - 2 t`. Then `[−∂r] × a` is represented by the cubical
cross product `γ × d`. By the Leibniz rule its boundary is the slice `{-1} × d`, minus the slice
`{1} × d`, minus the cross product of `γ` with the boundary of `d`. The last two lie in the
complement of the segment, the slice `{1} × d` because it is deeper than `1 / 2` and the cross
product because the boundary of `d` lies outside `b`. The slice `{-1} × d` has depth less than
`1 / 2`, so it represents the image of `a` (`TauCeti.CollarModel.singularHomologyMap_depthMap`).

## Main definitions

* `TauCeti.CollarModel.cylinderChart`: the chart `(s, y) ↦ (y, Real.sigmoid s)` of `B × [0, 1)`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.B (the cross
  product and its boundary formula) and Section 3.3 (collars and fundamental classes of manifolds
  with boundary).
-/

public section

noncomputable section

open CategoryTheory Set Topology unitInterval

namespace TauCeti

section Chains

open NormalizedCubicalChain

variable {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]

/-- **The boundary of the cross product of a path with a relative cycle.** If the boundary of a
chain `d` of `Y` comes from `A`, the boundary of the cross product of a path `γ` of `X` with `d` is
the slice of `d` at the end of `γ`, minus the slice at its start, minus the image of a chain of
`X × A`. -/
private lemma exists_boundary_cast_crossProduct (j : C(A, Y)) (γ : C(I, X)) :
    ∀ {n : ℕ} (d : NormalizedCubicalChain Y ℤ n)
      (_ : ∀ m (h : n = m + 1), ∃ a, map ℤ j m a = boundary Y ℤ m (cast ℤ h d)),
    ∃ w : NormalizedCubicalChain (X × A) ℤ n,
      boundary (X × Y) ℤ n (cast ℤ (Nat.add_comm 1 n) (crossProduct X Y ℤ 1 n
          (ofCube X ℤ (γ.comp ⟨fun z : Fin 1 → I ↦ z 0, by fun_prop⟩)) d)) =
        map ℤ (.prodMk (.const Y (γ 1)) (.id Y)) n d -
          map ℤ (.prodMk (.const Y (γ 0)) (.id Y)) n d -
            map ℤ ((ContinuousMap.id X).prodMap j) n w := by
  set c : SingularCube X 1 := γ.comp ⟨fun z : Fin 1 → I ↦ z 0, by fun_prop⟩
  have hc : boundary X ℤ 0 (ofCube X ℤ c) =
      ofCube X ℤ (SingularCube.point (γ 1)) - ofCube X ℤ (SingularCube.point (γ 0)) := by
    rw [boundary_ofCube]
    simp [SingularCube.face_eq_point, c]
  rintro (_ | m) d hd
  · refine ⟨0, ?_⟩
    have h := boundary_crossProduct_zero_right ℤ (ofCube X ℤ c) d
    rw [hc, map_sub, LinearMap.sub_apply] at h
    rw [map_zero (map ℤ ((ContinuousMap.id X).prodMap j) 0), sub_zero, ← crossProduct_point_left,
      ← crossProduct_point_left, cast_rfl, cast_rfl, cast_rfl]
    exact h
  · obtain ⟨a, ha⟩ := hd m rfl
    refine ⟨cast ℤ (Nat.add_comm 1 m) (crossProduct X A ℤ 1 m (ofCube X ℤ c) a), ?_⟩
    have h := boundary_crossProduct ℤ (p := 0) (ofCube X ℤ c) d
    rw [hc, map_sub, LinearMap.sub_apply] at h
    have h' := congrArg (cast ℤ (by omega : 0 + m + 1 = m + 1)) h
    rw [← boundary_cast, NormalizedCubicalChain.cast_cast, map_add, map_sub] at h'
    refine h'.trans ?_
    rw [← crossProduct_point_left, ← crossProduct_point_left, map_cast, map_crossProduct, map_id,
      LinearMap.id_apply, ha, cast_rfl]
    simp [sub_eq_add_neg]

end Chains

namespace CollarModel

variable {B : Type} [TopologicalSpace B] (b : B)

variable (B) in
/-- **The cylinder chart of the model** `B × [0, 1)`: `(s, y) ↦ (y, Real.sigmoid s)`. -/
def cylinderChart : C(ℝ × B, B × Ico (0 : ℝ) 1) where
  toFun p := (p.2, IsCollar.sigmoidDepth p.1)
  continuous_toFun := continuous_snd.prodMk
    (IsCollar.isOpenEmbedding_sigmoidDepth.continuous.comp continuous_fst)

/-- The cylinder chart sends `(s, y)` to `y` at depth `Real.sigmoid s`. -/
@[simp]
lemma cylinderChart_apply (p : ℝ × B) :
    cylinderChart B p = (p.2, IsCollar.sigmoidDepth p.1) :=
  (rfl)

/-- The cylinder chart carries only `(0, b)` to `(b, 1 / 2)`. -/
lemma preimage_cylinderChart_half : cylinderChart B ⁻¹' {(b, half)} = {((0 : ℝ), b)} := by
  ext ⟨s, y⟩
  have h : IsCollar.sigmoidDepth s = half ↔ s = 0 := by
    rw [Subtype.ext_iff, IsCollar.coe_sigmoidDepth, coe_half, one_div, ← Real.sigmoid_zero,
      Real.sigmoid_injective.eq_iff]
  simp only [mem_preimage, cylinderChart_apply, mem_singleton_iff, Prod.mk.injEq, h, and_comm]

open TopPair in
/-- Reading integral classes with coefficients `ℤ` commutes with the connecting morphism of a
triple. -/
private lemma uliftIntSingularHomologyIso_hom_singularHomologyδ_triple (T : TopTriple.{0}) (n : ℕ)
    (γ : ((TopTriple.outerPair.obj T).singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1) :
      ModuleCat.{0} ℤ)) :
    (uliftIntSingularHomologyIso (TopTriple.innerPair.obj T) n).hom
        (T.singularHomologyδ (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1) n rfl γ) =
      T.singularHomologyδ (ModuleCat.of ℤ ℤ) (n + 1) n rfl
        ((uliftIntSingularHomologyIso (TopTriple.outerPair.obj T) (n + 1)).hom γ) := by
  -- Both connecting morphisms factor through the homology of the middle space, which is the
  -- subspace of the outer pair and the ambient space of the inner pair; the composites are chained
  -- as terms since these two readings of it agree only by definition.
  have h₁ := T.singularHomologyδ_eq_comp_singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1)
    n rfl
  have h₂ := T.singularHomologyδ_eq_comp_singularHomologyπ (ModuleCat.of ℤ ℤ) (n + 1) n rfl
  have h₃ := ConcreteCategory.congr_hom
    (singularHomologyδ_comp_uliftInt (TopTriple.outerPair.obj T) (n + 1) n rfl) γ
  have h₄ := ConcreteCategory.congr_hom
    (singularHomologyπ_comp_uliftIntSingularHomologyIso_hom (TopTriple.innerPair.obj T) n)
    (((TopTriple.outerPair.obj T).singularHomologyδ (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1) n
      rfl).hom γ)
  refine (congrArg _ (ConcreteCategory.congr_hom h₁ γ)).trans (Eq.trans h₄ ?_)
  exact (congrArg ((TopTriple.innerPair.obj T).singularHomologyπ (ModuleCat.of ℤ ℤ) n).hom h₃).trans
    (ConcreteCategory.congr_hom h₂ _).symm

/-- The depth of normal coordinate `-1` is less than `1 / 2`. -/
private lemma sigmoidDepth_neg_one_lt : (IsCollar.sigmoidDepth (-1) : ℝ) < 1 / 2 := by
  rw [IsCollar.coe_sigmoidDepth, one_div, ← Real.sigmoid_zero]
  exact Real.sigmoid_lt (by norm_num)

/-- The slice of the cylinder chart at normal coordinate `1`, in the complement of the segment. -/
private def upperSlice : C(B, ↥(segment b)ᶜ) where
  toFun y := ⟨(y, IsCollar.sigmoidDepth 1), fun h ↦ by
    have := ((mem_segment_iff b).1 h).2
    rw [IsCollar.coe_sigmoidDepth, one_div, ← Real.sigmoid_zero, Real.sigmoid_le_iff] at this
    norm_num at this⟩
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _

/-- The cylinder chart over the complement of `b`, in the complement of the segment. -/
private def sideCylinder : C(ℝ × ↥({b}ᶜ : Set B), ↥(segment b)ᶜ) where
  toFun p := ⟨cylinderChart B (p.1, p.2), fun h ↦ p.2.property ((mem_segment_iff b).1 h).1⟩
  continuous_toFun := by fun_prop

/-- The path `t ↦ 1 - 2 t` of normal coordinates, crossing `0` from right to left, that is, towards
the boundary. -/
private def outwardPath : C(I, ℝ) := ⟨fun t ↦ 1 - 2 * t, by fun_prop⟩

private lemma outwardPath_zero : outwardPath 0 = 1 := by simp [outwardPath]

private lemma outwardPath_one : outwardPath 1 = -1 := by norm_num [outwardPath]

/-- The chain of the complement of `(b, 1 / 2)` bounding the cylinder over a chain `d` of `B`: the
slice of `d` at normal coordinate `-1`, minus the slice at normal coordinate `1` and a chain `w`
over the complement of `b`. -/
private def sideChain {k : ℕ} (d : NormalizedCubicalChain B ℤ k)
    (w : NormalizedCubicalChain (ℝ × ↥({b}ᶜ : Set B)) ℤ k) :
    NormalizedCubicalChain (triple b).snd ℤ k :=
  NormalizedCubicalChain.map ℤ
      (TopPair.Hom.fst (depthMap b (IsCollar.sigmoidDepth (-1)) sigmoidDepth_neg_one_lt)).hom k d -
    NormalizedCubicalChain.map ℤ (triple b).innerMap.hom k
      (NormalizedCubicalChain.map ℤ (upperSlice b) k d +
        NormalizedCubicalChain.map ℤ (sideCylinder b) k w)

/-- Relative to the complement of the segment above `b`, the chain `sideChain b d w` represents the
image under the slice at normal coordinate `-1` of the class represented by `d`. -/
private lemma isCubicalRepresentative_sideChain {k : ℕ} {d : NormalizedCubicalChain B ℤ k}
    {a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({b} : Set B) k}
    (hd : IsLocalCubicalRepresentative {b} d a)
    (w : NormalizedCubicalChain (ℝ × ↥({b}ᶜ : Set B)) ℤ k) :
    (TopTriple.innerPair.obj (triple b)).IsCubicalRepresentative ℤ (sideChain b d w)
      ((TopPair.singularCubicalHomologyIso ℤ _ k).hom ((TopPair.uliftIntSingularHomologyIso _ k).hom
        (TopPair.singularHomologyMap
          (depthMap b (IsCollar.sigmoidDepth (-1)) sigmoidDepth_neg_one_lt)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) k a))) := by
  set D := depthMap b (IsCollar.sigmoidDepth (-1)) sigmoidDepth_neg_one_lt
  have h₁ := ConcreteCategory.congr_hom
    (TopPair.singularHomologyMap_comp_uliftIntSingularHomologyIso_hom D k) a
  have h₂ := ConcreteCategory.congr_hom (TopPair.singularCubicalHomologyIso_hom_naturality ℤ D k)
    ((TopPair.uliftIntSingularHomologyIso _ k).hom a)
  have h₃ := (isLocalCubicalRepresentative_iff.1 hd).map D
  refine TopPair.IsCubicalRepresentative.of_sub_mem_range
    ((h₂.trans (congrArg (TopPair.singularCubicalHomologyIso ℤ _ k).hom.hom h₁.symm)) ▸ h₃)
    ⟨-(NormalizedCubicalChain.map ℤ (upperSlice b) k d +
      NormalizedCubicalChain.map ℤ (sideCylinder b) k w), (map_neg _ _).trans ?_⟩
  exact (sub_sub_cancel_left _ _).symm

/-- The image of `sideChain b d w` in `B × [0, 1)`, read in the cylinder chart. -/
private lemma map_outerMap_sideChain {k : ℕ} (d : NormalizedCubicalChain B ℤ k)
    (w : NormalizedCubicalChain (ℝ × ↥({b}ᶜ : Set B)) ℤ k) :
    NormalizedCubicalChain.map ℤ (triple b).outerMap.hom k (sideChain b d w) =
      NormalizedCubicalChain.map ℤ (cylinderChart B) k
        (NormalizedCubicalChain.map ℤ (.prodMk (.const B (-1)) (.id B)) k d -
          NormalizedCubicalChain.map ℤ (.prodMk (.const B 1) (.id B)) k d -
            NormalizedCubicalChain.map ℤ
              ((ContinuousMap.id ℝ).prodMap ⟨Subtype.val, continuous_subtypeVal⟩) k w) := by
  rw [sideChain, map_sub, map_sub, map_sub, map_add, map_add, sub_sub]
  simp only [← LinearMap.comp_apply, ← NormalizedCubicalChain.map_comp]
  have e₁ : (triple b).outerMap.hom.comp (TopPair.Hom.fst
      (depthMap b (IsCollar.sigmoidDepth (-1)) sigmoidDepth_neg_one_lt)).hom =
      (cylinderChart B).comp (.prodMk (.const B (-1)) (.id B)) :=
    ContinuousMap.ext fun y ↦ coe_depthMap_fst_apply b _ sigmoidDepth_neg_one_lt y
  have e₂ : (triple b).outerMap.hom.comp ((triple b).innerMap.hom.comp (upperSlice b)) =
      (cylinderChart B).comp (.prodMk (.const B 1) (.id B)) := rfl
  have e₃ : (triple b).outerMap.hom.comp ((triple b).innerMap.hom.comp (sideCylinder b)) =
      (cylinderChart B).comp
        ((ContinuousMap.id ℝ).prodMap ⟨Subtype.val, continuous_subtypeVal⟩) := rfl
  rw [e₁, e₂, e₃]

/-- **The suspension in the model inverts the outward-first cross product.** For a local class `a`
of `B` at `b`, the cross product `[−∂r] × a` with the class `TauCeti.realLocalOrientation 0` of a
path crossing `0` from right to left, read in the cylinder chart `(s, y) ↦ (y, Real.sigmoid s)`, is
a local class of `B × [0, 1)` at `(b, 1 / 2)`. The suspension
`TauCeti.CollarModel.localHomologySuccIso` sends it to `a`, with sign `+1` in every degree. -/
theorem localHomologySuccIso_hom_cylinderChart_crossLeft [T1Space B] (k : ℕ)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({b} : Set B) k) :
    (localHomologySuccIso (ModuleCat.of ℤ (ULift.{0} ℤ)) b k).hom
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (cylinderChart B)
          (preimage_cylinderChart_half b).subset (k + 1)
          (eqToHom (congrArg (localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
              {((0 : ℝ), b)}) (Nat.add_comm 1 k))
            (localHomologyCrossLeft (0 : ℝ) (realLocalOrientation 0).val k b a))) = a := by
  -- Represent the class by the cross product of the outward path with a representative `d` of `a`.
  obtain ⟨d, hd⟩ := exists_isLocalCubicalRepresentative _ a
  have hγ := isLocalCubicalRepresentative_ofCube_realLocalOrientation outwardPath (x := 0)
    (by simp [outwardPath_zero]) (by simp [outwardPath_one])
  have he := ((hγ.localHomologyCrossLeft hd).cast (Nat.add_comm 1 k)).map (cylinderChart B)
    (preimage_cylinderChart_half b).subset
  -- Its boundary in `B × [0, 1)` is the image of a chain `sideChain b d w`.
  obtain ⟨w, hw⟩ := exists_boundary_cast_crossProduct
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥({b}ᶜ : Set B), B)) outwardPath d (by
      rintro m rfl
      rw [NormalizedCubicalChain.cast_rfl]
      exact (isLocalCubicalRepresentative_iff.1 hd).exists_map_eq_boundary)
  rw [outwardPath_zero, outwardPath_one] at hw
  -- So the connecting morphism of the model triple sends the class to the image of `a`.
  have key := (triple b).singularHomologyδ_eq_of_isCubicalRepresentative
    (isLocalCubicalRepresentative_iff.1 he) (isCubicalRepresentative_sideChain b hd w)
    ((map_outerMap_sideChain b d w).trans ((congrArg _ hw.symm).trans
      (NormalizedCubicalChain.map_boundary_apply ℤ _ _)))
  refine (ModuleCat.mono_iff_injective (TopPair.singularHomologyMap (boundaryMap b)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) k)).1 inferInstance ?_
  refine (ConcreteCategory.congr_hom (localHomologySuccIso_hom_comp_singularHomologyMap_boundaryMap
    (ModuleCat.of ℤ (ULift.{0} ℤ)) b k) _).trans ?_
  rw [← singularHomologyMap_depthMap _ b _ sigmoidDepth_neg_one_lt]
  refine (TopPair.uliftIntSingularHomologyIso _ k).toLinearEquiv.injective ?_
  exact (uliftIntSingularHomologyIso_hom_singularHomologyδ_triple _ k _).trans key

end CollarModel

section Collar

variable {X : Type} [TopologicalSpace X] [T2Space X] {D : Set X} {c : ↥D × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : ↥D → X) c) (z : ↥D)
include hc

omit [T2Space X] in
/-- The chart `(s, y) ↦ c (y, Real.sigmoid s)` of a collar carries only `(0, z)` to
`c (z, 1 / 2)`. -/
lemma IsCollar.preimage_cylinderChart :
    ((⟨c, hc.isOpenEmbedding.continuous⟩ : C(↥D × Ico (0 : ℝ) 1, X)).comp
      (CollarModel.cylinderChart ↥D)) ⁻¹' {c (z, CollarModel.half)} = {((0 : ℝ), z)} :=
  (congrArg (CollarModel.cylinderChart ↥D ⁻¹' ·) (hc.preimage_apply_half z)).trans
    (CollarModel.preimage_cylinderChart_half z)

/-- **The collar suspension inverts the outward-first cross product.** Let `c` be a collar of a
subset `D` of a Hausdorff space `X`, such as the boundary of a manifold, and `z ∈ D`. For a local
class `a ∈ Hₖ(D, D ∖ {z})`, the cross product `[−∂r] × a` of the class of the normal interval
oriented towards `D` with `a`, read in the chart `(s, y) ↦ c (y, Real.sigmoid s)` of `X`, is a
class of `Hₖ₊₁(X, X ∖ {c (z, 1 / 2)})`. The collar suspension
`TauCeti.IsCollar.localHomologySuccIso`, through which the connecting morphisms of `(X, D)` are read
at `z`
(`TauCeti.IsCollar.singularHomologyδ_comp_singularHomologyπ`), sends it to `a`: the boundary of
`[−∂r] × a` is `a`, with sign `+1` in every degree. -/
theorem IsCollar.localHomologySuccIso_hom_crossLeft (k : ℕ)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({z} : Set ↥D) k) :
    (hc.localHomologySuccIso (ModuleCat.of ℤ (ULift.{0} ℤ)) z k).hom
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          ((⟨c, hc.isOpenEmbedding.continuous⟩ : C(↥D × Ico (0 : ℝ) 1, X)).comp
            (CollarModel.cylinderChart ↥D)) (hc.preimage_cylinderChart z).subset (k + 1)
          (eqToHom (congrArg (localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
              {((0 : ℝ), z)}) (Nat.add_comm 1 k))
            (localHomologyCrossLeft (0 : ℝ) (realLocalOrientation 0).val k z a))) = a := by
  rw [← localHomologyMap_comp _ _ _ (CollarModel.preimage_cylinderChart_half z).subset
    (hc.preimage_apply_half z).subset, ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    hc.localHomologyMap_comp_localHomologySuccIso_hom]
  exact CollarModel.localHomologySuccIso_hom_cylinderChart_crossLeft z k a

end Collar

end TauCeti
