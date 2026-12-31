/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Pushforward
import Mathlib.Analysis.Convex.Cone.Dual
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Specialization

/-!
# The relative nef cone

Let `f : X ⟶ S` be a proper morphism of schemes. The *relative nef cone*
`Nef(X/S) ⊆ N¹(X/S) = ℝ ⊗ Num(X/S)` is the dual of the cone of curves `NE(X/S)`: it consists of the
real classes `α` with `(α · z) ≥ 0` for all `z ∈ NE(X/S)`, equivalently with `(α · C) ≥ 0` for every
curve `C` over `S`, an integral closed curve in a fibre of `f` over a closed point.

The class of a line bundle lies in `Nef(X/S)` exactly when the line bundle is nef on the fibres over
all closed points of `S`. If `S` is locally Noetherian, or if every point of `S` is closed, this is
relative nefness `LineBundleClass.IsRelNef`, which tests the fibres over all points.

For a morphism `g : X' ⟶ X` of proper schemes over `S`, the projection formula shows that `g^*` maps
`Nef(X/S)` into `Nef(X'/S)`. If `g` is surjective, then `g_* NE(X'/S) = NE(X/S)`, so `α` is nef as
soon as `g^* α` is.

When `N¹(X/S)` is finite-dimensional, the cone `Nef(X/S)` is closed for its Euclidean topology; and
`Nef(X/S)` is also the dual of the closure of `NE(X/S)`.

## Main declarations

* `LineBundleClass.relNefCone f`: the relative nef cone `Nef(X/S)`, with
  `LineBundleClass.relNefCone_eq_dual` presenting it as the dual of the cone of curves,
  `LineBundleClass.mem_relNefCone_iff` and
  `LineBundleClass.mem_relNefCone_iff_forall_degree_nonneg`;
* `LineBundleClass.one_tmul_mk_mem_relNefCone_iff`: the class of a line bundle lies in the cone iff
  the line bundle is nef on the fibres over closed points, with the variants
  `LineBundleClass.one_tmul_mk_mem_relNefCone_iff_isRelNef`,
  `LineBundleClass.one_tmul_mk_mem_relNefCone_iff_isRelNef_of_t1Space` and
  `LineBundleClass.one_tmul_mk_mem_relNefCone_iff_isNef`;
* `LineBundleClass.isClosed_relNefCone` and
  `LineBundleClass.mem_relNefCone_iff_forall_mem_closure`: closedness, and duality with the closed
  cone of curves;
* `LineBundleClass.relRealNumericalPullback_mem_relNefCone` and
  `LineBundleClass.relRealNumericalPullback_mem_relNefCone_iff`: functoriality, and descent along
  surjections.

## References

* B. Bhatt et al., *Globally +-regular varieties and the minimal model program for threefolds in
  mixed characteristic*, Publ. Math. IHÉS 138 (2023), §2.5, before Remark 2.22: relatively nef
  classes and the cone `NE(X/S)`.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace LineBundleClass

variable {X X' S : Scheme.{u}} (f : X ⟶ S) [IsProper f]

/-- The **relative nef cone** `Nef(X/S) ⊆ N¹(X/S)`: the dual of the cone of curves `NE(X/S)` under
the intersection pairing. -/
def relNefCone : PointedCone ℝ (RelRealNumericalClasses f) :=
  PointedCone.dual (relCurvePairing f).flip (relCurveCone f)

/-- The relative nef cone is the dual of the cone of curves under the intersection pairing. -/
theorem relNefCone_eq_dual :
    relNefCone f = PointedCone.dual (relCurvePairing f).flip (relCurveCone f) := by
  rw [relNefCone]

variable {f}

/-- A class lies in the relative nef cone exactly when it is nonnegative on the cone of curves. -/
theorem mem_relNefCone_iff {α : RelRealNumericalClasses f} :
    α ∈ relNefCone f ↔ ∀ z ∈ relCurveCone f, 0 ≤ relCurvePairing f α z := by
  rw [relNefCone, PointedCone.mem_dual]
  simp only [SetLike.mem_coe, LinearMap.flip_apply]

/-- A class lies in the relative nef cone exactly when it has nonnegative degree on every curve
over `S`. -/
theorem mem_relNefCone_iff_forall_degree_nonneg {α : RelRealNumericalClasses f} :
    α ∈ relNefCone f ↔ ∀ γ : RelCurve f, 0 ≤ γ.degree α := by
  rw [relNefCone, relCurveCone_eq_hull, PointedCone.dual_hull]
  simp only [PointedCone.mem_dual, Set.forall_mem_range, LinearMap.flip_apply,
    relCurvePairing_relCurveClass]

/-! ### Classes of line bundles -/

/-- The class of a line bundle lies in the relative nef cone exactly when the line bundle is nef on
the fibres over the closed points of `S`, since every integral curve in such a fibre is a curve
over `S`. -/
theorem one_tmul_mk_mem_relNefCone_iff {a : LineBundleClass X} :
    (1 : ℝ) ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f) ∈
      relNefCone f ↔ ∀ s : S, IsClosed ({s} : Set S) →
        IsNef (S.residueField s) (f.fiberToSpecResidueField s) (pullback (f.fiberι s) a) := by
  rw [mem_relNefCone_iff_forall_degree_nonneg]
  refine ⟨fun h s hs ↦ (isNef_iff _ _ _).mpr fun C _ _ _ i _ hi hC ↦ ?_, fun ha γ ↦ ?_⟩
  · have hγ := h (RelCurve.ofClosedImmersion hs i hC)
    rw [RelCurve.degree_ofClosedImmersion_tmul _ _ hi, one_mul] at hγ
    exact_mod_cast hγ
  · rw [RelCurve.degree_tmul, one_mul]
    exact_mod_cast (ha γ.point γ.isClosed_point).intersectionNumber_nonneg
      γ.ideal.subschemeι γ.over_eq γ.dim_eq

/-- The class of a relatively nef line bundle lies in the relative nef cone. -/
theorem IsRelNef.one_tmul_mk_mem_relNefCone {a : LineBundleClass X} (ha : IsRelNef f a) :
    (1 : ℝ) ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f) ∈
      relNefCone f :=
  one_tmul_mk_mem_relNefCone_iff.mpr fun s _ ↦ (isRelNef_iff f a).mp ha s

/-- Over a locally Noetherian base `S`, the class of a line bundle lies in the relative nef cone
exactly when the line bundle is relatively nef, although the cone only sees the curves in the fibres
over the closed points of `S`. -/
@[simp low]
theorem one_tmul_mk_mem_relNefCone_iff_isRelNef [IsLocallyNoetherian S] {a : LineBundleClass X} :
    (1 : ℝ) ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f) ∈
      relNefCone f ↔ IsRelNef f a :=
  one_tmul_mk_mem_relNefCone_iff.trans isRelNef_iff_forall_isClosed.symm

/-- If the points of `S` are closed, the class of a line bundle lies in the relative nef cone
exactly when the line bundle is relatively nef. -/
@[simp low]
theorem one_tmul_mk_mem_relNefCone_iff_isRelNef_of_t1Space [T1Space S] {a : LineBundleClass X} :
    (1 : ℝ) ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses f) ∈
      relNefCone f ↔ IsRelNef f a :=
  ⟨fun h ↦ (isRelNef_iff f a).mpr fun s ↦
    one_tmul_mk_mem_relNefCone_iff.mp h s isClosed_singleton, (·.one_tmul_mk_mem_relNefCone)⟩

/-- Over a field, the class of a line bundle lies in the relative nef cone exactly when the line
bundle is nef. -/
@[simp]
theorem one_tmul_mk_mem_relNefCone_iff_isNef {k : Type u} [Field k] {x : X ⟶ Spec (.of k)}
    [IsProper x] {a : LineBundleClass X} :
    (1 : ℝ) ⊗ₜ Additive.ofMul (a : LineBundleClass X ⧸ relNumericallyTrivialClasses x) ∈
      relNefCone x ↔ IsNef k x a :=
  one_tmul_mk_mem_relNefCone_iff_isRelNef.trans (isRelNef_iff_isNef x a)

/-- For the identity of `S` there are no curves over `S`, and every class is nef. -/
@[simp]
theorem relNefCone_id : relNefCone (𝟙 S) = ⊤ :=
  eq_top_iff.mpr fun α _ ↦ by rw [Subsingleton.elim α 0]; exact zero_mem _

/-! ### Topology -/

section Topology

variable (f) in
/-- **The relative nef cone is closed** in the Hausdorff vector space topology of `N¹(X/S)`, when
this space is finite-dimensional. -/
theorem isClosed_relNefCone [TopologicalSpace (RelRealNumericalClasses f)]
    [IsTopologicalAddGroup (RelRealNumericalClasses f)]
    [ContinuousSMul ℝ (RelRealNumericalClasses f)] [T2Space (RelRealNumericalClasses f)]
    [FiniteDimensional ℝ (RelRealNumericalClasses f)] :
    IsClosed (relNefCone f : Set (RelRealNumericalClasses f)) :=
  PointedCone.isClosed_dual fun z ↦ ((relCurvePairing f).flip z).continuous_of_finiteDimensional

/-- If pairing with `α` is continuous on `N₁(X/S)`, then `α` lies in the relative nef cone exactly
when it is nonnegative on the closure of the cone of curves. For the Hausdorff vector space topology
of a finite-dimensional `N₁(X/S)` the pairing is continuous, by
`LinearMap.continuous_of_finiteDimensional`. -/
theorem mem_relNefCone_iff_forall_mem_closure [TopologicalSpace (RelRealCurveClasses f)]
    {α : RelRealNumericalClasses f} (hα : Continuous (relCurvePairing f α)) :
    α ∈ relNefCone f ↔ ∀ z ∈ closure (relCurveCone f : Set (RelRealCurveClasses f)),
      0 ≤ relCurvePairing f α z :=
  mem_relNefCone_iff.trans
    ⟨fun h _ hz ↦ le_on_closure h continuousOn_const hα.continuousOn hz,
      fun h z hz ↦ h z (subset_closure hz)⟩

end Topology

/-! ### Functoriality -/

section Pullback

variable {f' : X' ⟶ S} [IsProper f'] (g : X' ⟶ X) (hg : g ≫ f = f')

/-- **Pullback preserves nefness**: `g^* Nef(X/S) ⊆ Nef(X'/S)` for a morphism `g : X' ⟶ X` over
`S`. -/
theorem relRealNumericalPullback_mem_relNefCone {α : RelRealNumericalClasses f}
    (hα : α ∈ relNefCone f) : relRealNumericalPullback f f' g hg α ∈ relNefCone f' :=
  mem_relNefCone_iff.mpr fun z hz ↦ by
    rw [← relCurvePairing_relCurvePushforward]
    exact mem_relNefCone_iff.mp hα _ (relCurvePushforward_mem_relCurveCone g hg hz)

/-- **Descent of nefness along surjections**: for a surjective morphism `g : X' ⟶ X` over `S`, a
class `α ∈ N¹(X/S)` is nef exactly when `g^* α` is. -/
@[simp]
theorem relRealNumericalPullback_mem_relNefCone_iff [Surjective g]
    {α : RelRealNumericalClasses f} :
    relRealNumericalPullback f f' g hg α ∈ relNefCone f' ↔ α ∈ relNefCone f := by
  refine ⟨fun h ↦ mem_relNefCone_iff.mpr fun z hz ↦ ?_,
    relRealNumericalPullback_mem_relNefCone g hg⟩
  rw [← map_relCurvePushforward_relCurveCone g hg] at hz
  obtain ⟨w, hw, rfl⟩ := PointedCone.mem_map.mp hz
  rw [relCurvePairing_relCurvePushforward]
  exact mem_relNefCone_iff.mp h w hw

/-- For a surjective morphism `g` over `S`, the relative nef cone of `X` is the preimage under `g^*`
of the relative nef cone of `X'`. -/
@[simp]
theorem comap_relRealNumericalPullback_relNefCone [Surjective g] :
    (relNefCone f').comap (relRealNumericalPullback f f' g hg) = relNefCone f := by
  ext α
  rw [PointedCone.mem_comap, relRealNumericalPullback_mem_relNefCone_iff]

end Pullback

end LineBundleClass

end

end TauCeti.AlgebraicGeometry
