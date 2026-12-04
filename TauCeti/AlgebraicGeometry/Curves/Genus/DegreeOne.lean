/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
public import TauCeti.AlgebraicGeometry.Curves.Normalization
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Curves.Degree.Normalization
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
import TauCeti.AlgebraicGeometry.LineBundle.Effective
import TauCeti.AlgebraicGeometry.Normalization.Finite

/-!
# Genus-zero curves with a line bundle of degree one

A proper integral curve of arithmetic genus zero carrying a line bundle of degree one is a
projective line over the ground field. A degree-one bundle forces the global functions on the
curve and on its normalization to be constant. The normalization genus comparison then gives
regularity, and the bundle has an effective Weil divisor representative consisting of a
single rational point.

See [Stacks Project, Proposition 53.10.4](https://stacks.math.columbia.edu/tag/0C6U).
The use of the genus comparison extends the argument for the algebraically closed case in
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`QPainleve/AlgebraicGeometry/Curves/GenusZero.lean`.
-/

public section

open CategoryTheory Order AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules
open Module (finrank)

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- A degree-one line-bundle class on an integral scheme universally closed over a field forces
all global functions to be constant. -/
theorem bijective_baseRingToGlobalSections_of_eulerDegree_eq_one
    [IsIntegral X] [UniversallyClosed (X ↘ Spec (.of k))] (a : LineBundleClass X)
    (ha : a.eulerDegree k = 1) :
    Function.Bijective (baseRingToGlobalSections k X) := by
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let : Module k (Cohomology M 0) := cohomologyBaseModule k X M 0
  let : Algebra k Γ(X, ⊤) := (baseRingToGlobalSections k X).toAlgebra
  have hdvd := LineBundleClass.finrank_cohomology_zero_trivial_dvd_eulerDegree k
    (isField_of_universallyClosed k (X ↘ Spec (.of k))) a
  rw [ha] at hdvd
  have hrank := Int.eq_one_of_dvd_one (Nat.cast_nonneg _) hdvd
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
  -- The global sections of the unit module are the global functions with their base action.
  change finrank k Γ(M, ⊤) = 1
  rw [← (cohomologyZeroBaseLinearEquiv k X M).finrank_eq,
    ← (trivialCohomologyBaseLinearEquiv k X 0).finrank_eq]
  exact_mod_cast hrank

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- A proper integral curve of arithmetic genus zero carrying a line-bundle class of degree one
is isomorphic to the projective line over its ground field. -/
theorem exists_iso_projectiveLine_of_genus_eq_zero_of_eulerDegree_eq_one
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))] (hdim : topologicalKrullDim X ≤ 1)
    (hg : finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (a : LineBundleClass X) (ha : a.eulerDegree k = 1) :
    ∃ e : X ≅ projectiveLine k, e.hom.IsOver (Spec (.of k)) := by
  have : X.IsCurveOver k :=
    (isCurveOver_or_isFinite_of_topologicalKrullDim_le_one k hdim).resolve_right fun hfinite ↦ by
      have := isAffine_of_isAffineHom (X ↘ Spec (.of k))
      let := (isField_of_universallyClosed k (X ↘ Spec (.of k))).toField
      rw [Subsingleton.elim a 1, LineBundleClass.eulerDegree_one] at ha
      exact zero_ne_one ha
  have hg₀ : X.genus k = 0 := (Scheme.genus_def k X).trans hg
  let ν := (X.fromSpecStalk (genericPoint X)).fromNormalization
  let Y := (X.fromSpecStalk (genericPoint X)).normalization
  let : Y.Over (Spec (.of k)) := ⟨ν ≫ X ↘ Spec (.of k)⟩
  have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsFinite ν := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  have : Y.IsCurveOver k := IsCurveOver.isCurveOver_normalization k
  have hy : (a.pullback ν).eulerDegree k = 1 := by
    rw [LineBundleClass.eulerDegree_pullback_fromNormalization, ha]
  have hconst := (LineBundleClass.bijective_baseRingToGlobalSections_of_eulerDegree_eq_one
    (LineBundleClass.pullback ν a) hy).surjective
  have hle : Y.genus k ≤ X.genus k := genus_le_of_isModification k ν
  have : IsRegular X := (IsCurveOver.isRegular_iff_genus_eq_genus_normalization k hconst).mpr
    (hg₀.trans (Nat.eq_zero_of_le_zero (hle.trans_eq hg₀)).symm)
  have : IsNoetherian X := IsCurveOver.isNoetherian k X
  have (x : CodimensionOnePoint X) : IsDiscreteValuationRing (X.presheaf.stalk (x : X)) :=
    CodimensionOnePoint.isDiscreteValuationRing_stalk x
  have hφ := (a.bijective_baseRingToGlobalSections_of_eulerDegree_eq_one ha).surjective
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  rw [LineBundleClass.eulerDegree_mk] at ha
  have hdim := IsCurveOver.coheight_le_one (k := k) (X := X)
  obtain ⟨D, hD, -, hdeg, -⟩ := L.exists_nonneg_iso_sheaf_of_genus_le_eulerDegree hdim hφ
    (by rw [hg, ha]; norm_num)
  rw [ha] at hdeg
  have hclosed (x : CodimensionOnePoint X) :=
    isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hdim x.property
  obtain ⟨x, hx, _⟩ := WeilDivisor.exists_eq_ofPoint_of_weightedDegree_eq_one hD
    (fun x _ ↦ Int.natCast_pos.mpr (Nat.pos_of_ne_zero
      ((X ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed (hclosed x))))
    (by rwa [WeilDivisor.weightedDegree_apply, ← SchemeWeilDivisor.relativeDegree_apply])
  exact X.exists_iso_projectiveLine_of_genus_eq_zero_of_divisor_degree_eq_one
    (X.isIntegrallyClosedIn_functionField_of_residueDegree_eq_one (x := x) (by exact_mod_cast hx))
    hg hdeg

end AlgebraicGeometry.Scheme
