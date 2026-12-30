/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification
public import TauCeti.AlgebraicGeometry.Scheme.Stratification.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.FieldTheory.IsAlgClosed.ULift
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Smooth strata of closed supports under analytification

For a closed support `S` in a complex scheme locally of finite type, the algebraic filtration
`AlgebraicGeometry.Scheme.Hom.smoothClosedFiltration` starts at `S₀ = S`. To obtain `Sₙ₊₁`,
remove from `Sₙ` the smooth locus of its reduced induced closed subscheme. Pulling these
supports back along the comparison map lets us study classes with singular support one smooth
locally closed layer at a time.

## Main definitions

* `TauCeti.complexSchemeAnalytification.smoothClosedFiltration` is the analytic filtration.
* `TauCeti.LocallyOfFiniteTypeComplexScheme.smoothStratum` and `smoothStratumι` give the
  smooth locus and its immersion over the complex base.

## Main results

* `range_map_smoothStratumι_base` describes the analytic image of a stratum.
* `range_map_smoothStratumι_smoothClosedFiltration_base` identifies each analytic layer.
* `isClosed_preimage_val_range_map_smoothStratumι_base` gives its relative closedness.
* `smoothClosedFiltration_eq_bot_of_topologicalKrullDim_lt` and
  `exists_smoothClosedFiltration_eq_bot` give termination by dimension or Noetherianity.

## References

The analytic support filtration is adapted from
[HodgeConjecture, SingularClosedFiltration.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Component/SingularClosedFiltration.lean#L285-L323)
-/

public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace TauCeti

open ComplexAnalyticSpace

/-- Complex schemes locally of finite type are locally Noetherian. -/
instance (X : LocallyOfFiniteTypeComplexScheme.{u}) : IsLocallyNoetherian X.obj.left :=
  LocallyOfFiniteType.isLocallyNoetherian X.obj.hom

namespace complexSchemeAnalytification

open Topology

variable (X : LocallyOfFiniteTypeComplexScheme.{u})

/-- The inverse image of `AlgebraicGeometry.Scheme.Hom.smoothClosedFiltration` under
the comparison from the analytic space to the scheme. -/
def smoothClosedFiltration (S : Closeds X.obj.left) (n : ℕ) :
    Closeds (complexSchemeAnalytification.obj X).obj.left :=
  (X.obj.hom.smoothClosedFiltration S n).preimage (comparison X).left.base.hom.continuous

/-- The underlying set at each step is the inverse image of the corresponding algebraic set. -/
theorem coe_smoothClosedFiltration (S : Closeds X.obj.left) (n : ℕ) :
    (smoothClosedFiltration X S n : Set (complexSchemeAnalytification.obj X).obj.left) =
      (comparison X).left.base ⁻¹' (X.obj.hom.smoothClosedFiltration S n : Set X.obj.left) := by
  rfl

/-- Membership in the analytic filtration is detected by the comparison on points. -/
@[simp] theorem mem_smoothClosedFiltration_iff (S : Closeds X.obj.left) (n : ℕ)
    (x : (complexSchemeAnalytification.obj X).obj.left) :
    x ∈ smoothClosedFiltration X S n ↔
      (comparison X).left.base x ∈ X.obj.hom.smoothClosedFiltration S n := by
  rw [← SetLike.mem_coe, coe_smoothClosedFiltration]
  rfl

/-- The first support consists of the analytic points lying over the given closed set. -/
@[simp] theorem coe_smoothClosedFiltration_zero (S : Closeds X.obj.left) :
    (smoothClosedFiltration X S 0 : Set (complexSchemeAnalytification.obj X).obj.left) =
      (comparison X).left.base ⁻¹' (S : Set X.obj.left) := by
  rw [coe_smoothClosedFiltration, Scheme.Hom.smoothClosedFiltration_zero]

/-- The next support consists of the points over the nonsmooth remainder of the current
reduced support. -/
@[simp] theorem coe_smoothClosedFiltration_succ (S : Closeds X.obj.left) (n : ℕ) :
    (smoothClosedFiltration X S (n + 1) : Set (complexSchemeAnalytification.obj X).obj.left) =
      (comparison X).left.base ⁻¹'
        (X.obj.hom.reducedNonsmoothRemainder
          (X.obj.hom.smoothClosedFiltration S n) : Set X.obj.left) := by
  rw [coe_smoothClosedFiltration, Scheme.Hom.smoothClosedFiltration_succ']

/-- The analytic smooth closed filtration of a closed support is decreasing. -/
theorem smoothClosedFiltration_antitone (S : Closeds X.obj.left) :
    Antitone (smoothClosedFiltration X S) := by
  intro i j h x hx
  rw [mem_smoothClosedFiltration_iff] at hx ⊢
  exact X.obj.hom.smoothClosedFiltration_antitone S h hx

/-- A dimension bound on the algebraic support gives a termination bound on its analytic
filtration, without a quasi-compactness hypothesis. -/
theorem smoothClosedFiltration_eq_bot_of_topologicalKrullDim_lt
    {S : Closeds X.obj.left} {n : ℕ} (h : topologicalKrullDim (S : Set X.obj.left) < n) :
    smoothClosedFiltration X S n = ⊥ := by
  apply SetLike.coe_injective
  rw [coe_smoothClosedFiltration]
  rw [X.obj.hom.smoothClosedFiltration_eq_bot_of_topologicalKrullDim_lt h]
  exact Set.preimage_empty

/-- On a Noetherian scheme the analytic filtration terminates. -/
theorem exists_smoothClosedFiltration_eq_bot [NoetherianSpace X.obj.left]
    (S : Closeds X.obj.left) : ∃ n, smoothClosedFiltration X S n = ⊥ := by
  obtain ⟨n, hn⟩ := X.obj.hom.exists_smoothClosedFiltration_eq_bot S
  refine ⟨n, SetLike.coe_injective ?_⟩
  rw [coe_smoothClosedFiltration]
  rw [hn]
  exact Set.preimage_empty

end complexSchemeAnalytification

namespace LocallyOfFiniteTypeComplexScheme

variable (X : LocallyOfFiniteTypeComplexScheme.{u})

/-- The smooth locus of the reduced induced closed subscheme on `S`, viewed as a complex
scheme locally of finite type through `X`. -/
@[expose] def smoothStratum (S : Closeds X.obj.left) : LocallyOfFiniteTypeComplexScheme.{u} :=
  ⟨Over.mk (X.obj.hom.smoothStratumι S ≫ X.obj.hom),
    inferInstanceAs (LocallyOfFiniteType (X.obj.hom.smoothStratumι S ≫ X.obj.hom))⟩

/-- The canonical stratum immersion over the complex base. -/
def smoothStratumι (S : Closeds X.obj.left) : smoothStratum X S ⟶ X :=
  ObjectProperty.homMk (Over.homMk (X.obj.hom.smoothStratumι S) rfl)

/-- The stratum has smooth structure morphism. -/
instance (S : Closeds X.obj.left) : Smooth (smoothStratum X S).obj.hom := by
  exact inferInstanceAs (Smooth (X.obj.hom.smoothStratumι S ≫ X.obj.hom))

/-- The stratum immersion is locally closed. -/
instance (S : Closeds X.obj.left) : IsImmersion (smoothStratumι X S).hom.left := by
  exact inferInstanceAs (IsImmersion (X.obj.hom.smoothStratumι S))

/-- The underlying scheme is the smooth locus of the reduced support. -/
@[simp] theorem smoothStratum_obj_left (S : Closeds X.obj.left) :
    (X.smoothStratum S).obj.left = X.obj.hom.smoothStratum S :=
  (rfl)

/-- The structure map is the stratum immersion followed by the structure map of `X`. -/
@[simp] theorem smoothStratum_obj_hom (S : Closeds X.obj.left) :
    (X.smoothStratum S).obj.hom = X.obj.hom.smoothStratumι S ≫ X.obj.hom :=
  (rfl)

/-- The underlying scheme map is the algebraic stratum immersion. -/
@[simp] theorem smoothStratumι_hom_left (S : Closeds X.obj.left) :
    (X.smoothStratumι S).hom.left = X.obj.hom.smoothStratumι S := by
  rfl

end LocallyOfFiniteTypeComplexScheme

namespace complexSchemeAnalytification

variable (X : LocallyOfFiniteTypeComplexScheme.{u})

/-- The analytic image of a smooth stratum is the inverse image of the support with
its nonsmooth remainder removed. -/
theorem range_map_smoothStratumι_base (S : Closeds X.obj.left) :
    Set.range (complexSchemeAnalytification.map (X.smoothStratumι S)).hom.left.base =
      (comparison X).left.base ⁻¹' ((S : Set X.obj.left) \
        (X.obj.hom.reducedNonsmoothRemainder S : Set X.obj.left)) := by
  let j := X.smoothStratumι S
  have : JacobsonSpace X.obj.left := LocallyOfFiniteType.jacobsonSpace X.obj.hom
  have : LocallyOfFiniteType (j.hom.left ≫ X.obj.hom) := by
    rw [Over.w]
    infer_instance
  have : LocallyOfFiniteType j.hom.left := locallyOfFiniteType_of_comp _ X.obj.hom
  have he (x : (complexSchemeAnalytification.obj (X.smoothStratum S)).obj.left) :
      (comparison X).left.base ((complexSchemeAnalytification.map j).hom.left.base x) =
        j.hom.left ((comparison (X.smoothStratum S)).left.base x) :=
    congrArg (fun f ↦ f.left.base x) (map_comp_comparison j)
  have hr : Set.range j.hom.left =
      (S : Set X.obj.left) \ (X.obj.hom.reducedNonsmoothRemainder S : Set X.obj.left) := by
    rw [LocallyOfFiniteTypeComplexScheme.smoothStratumι_hom_left]
    exact X.obj.hom.range_smoothStratumι S
  refine Eq.trans ?_ (congrArg ((comparison X).left.base ⁻¹' ·) hr)
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (he y).symm⟩
  · intro hx
    have hc := (range_comparison_base (X := X)).le ⟨x, rfl⟩
    obtain ⟨y, hy, hyx⟩ := (j.hom.left.image_closedPoints_eq_range_inter_closedPoints).ge
      ⟨hx, hc⟩
    obtain ⟨z, rfl⟩ := (range_comparison_base (X := X.smoothStratum S)).ge hy
    exact ⟨z, (comparison_base_injective (X := X)) ((he z).trans hyx)⟩

/-- The image of the analytification of a stratum in the filtration is the difference
of consecutive analytic supports. -/
theorem range_map_smoothStratumι_smoothClosedFiltration_base (S : Closeds X.obj.left) (n : ℕ) :
    Set.range (complexSchemeAnalytification.map
      (X.smoothStratumι (X.obj.hom.smoothClosedFiltration S n))).hom.left.base =
      (smoothClosedFiltration X S n : Set (complexSchemeAnalytification.obj X).obj.left) \
        (smoothClosedFiltration X S (n + 1) : Set _) := by
  rw [range_map_smoothStratumι_base, coe_smoothClosedFiltration, coe_smoothClosedFiltration_succ]
  exact Set.preimage_sdiff _ _ _

/-- The analytic stratum is relatively closed in the open complement of the next support. -/
theorem isClosed_preimage_val_range_map_smoothStratumι_base (S : Closeds X.obj.left) (n : ℕ) :
    let U : Set (complexSchemeAnalytification.obj X).obj.left :=
      (smoothClosedFiltration X S (n + 1) : Set _)ᶜ
    IsClosed (Subtype.val ⁻¹' Set.range (complexSchemeAnalytification.map
      (X.smoothStratumι (X.obj.hom.smoothClosedFiltration S n))).hom.left.base : Set U) := by
  dsimp only
  rw [range_map_smoothStratumι_smoothClosedFiltration_base, Set.sdiff_eq,
    Subtype.preimage_coe_inter_self]
  exact (smoothClosedFiltration X S n).isClosed.preimage continuous_subtypeVal

end complexSchemeAnalytification

end TauCeti
