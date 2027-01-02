/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.CoherentSheaf.NumericalClass
public import TauCeti.CategoryTheory.Abelian.StabilityFunction.RankDegree
import TauCeti.AlgebraicGeometry.VectorBundle.Reduced
import TauCeti.CategoryTheory.GrothendieckGroup.HNFiltration
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Harder–Narasimhan filtrations of coherent sheaves on a curve

Let `X` be a curve over a field `k`: an integral scheme, proper and of dimension one over `k`. It
may be singular. A coherent sheaf `F` on `X` has a class `(rk F, deg F)`, and its *slope* is
`deg F / rk F` when the rank is positive and `⊤`, standing for `+∞`, when `F` is a torsion sheaf. A
nonzero coherent sheaf is *semistable* when none of its nonzero coherent subsheaves has larger
slope.

Every coherent sheaf `F` on `X` has a unique *Harder–Narasimhan filtration*, a chain of coherent
subsheaves `0 = F₀ ⊂ F₁ ⊂ ⋯ ⊂ Fₙ = F` whose quotients `Fᵢ₊₁ / Fᵢ` are semistable with strictly
decreasing slopes. The classes of the quotients, in order, form the *Harder–Narasimhan type* of
`F`, a `TauCeti.CurveSheafClass.HNType` with total class `(rk F, deg F)`. The zero sheaf has the
empty type, and `F` is semistable exactly when its type has one entry.

Existence is the criterion for a rank and a degree
(`CategoryTheory.StabilityFunction.hasHNProperty_ofRankDegree`), for the stability function
`Z(F) = -deg F + i rk F` on the abelian category of coherent sheaves
(`TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.stabilityFunction`): nonzero torsion sheaves
have positive degree, so `Z` takes values in the semi-closed upper half-plane, and coherent sheaves
on a Noetherian scheme are Noetherian objects. Phases for `Z` are ordered as slopes.

The abelian structure on coherent sheaves needs `[IsLocallyNoetherian X]`. This holds for a curve
over `k` by `AlgebraicGeometry.Scheme.IsCurveOver.isNoetherian`, but typeclass search cannot find it
since `k` is not determined by `X`, so the statements take it as an instance argument.

## Main definitions

* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.slope`: the slope of a coherent sheaf.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.IsSemistable`: semistable coherent sheaves.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.stabilityFunction`: the stability function
  `-deg + i rk`.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.hnFiltration`: the Harder–Narasimhan
  filtration of a coherent sheaf.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.hnType`: its Harder–Narasimhan type.

## Main results

* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.isSemistable_iff_quotients`: a nonzero coherent
  sheaf on a curve is semistable exactly when no nonzero coherent quotient has smaller slope.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.hasHNProperty`: every coherent sheaf on a curve
  has a Harder–Narasimhan filtration. It is unique by
  `CategoryTheory.Abelian.HNFiltration.instSubsingleton`, which applies by the instances below.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.total_hnType`: the total class of the type of
  `F` is the class of `F`.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.forall_le_slope_hnType_iff`: the slopes of the
  type of `F` are all at least `t` exactly when every nonzero coherent quotient of `F` has slope at
  least `t`.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.classes_hnType_eq_append_of_shortExact`: the
  type of an extension of `F₃` by `F₁` is the concatenation of their types when all the slopes of
  `F₁` are larger than those of `F₃`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isSemistable_toFinitelyPresented_obj`: line bundles
  are semistable. The slope of a line bundle is its degree
  (`TauCeti.AlgebraicGeometry.InvertibleSheaf.slope_toFinitelyPresented_obj`).

## References

* C. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, §2.1.
* T. Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007), §2.
* G. Harder and M. S. Narasimhan, *On the cohomology groups of moduli spaces of vector bundles on
  curves*, Math. Ann. 212 (1975), §1.3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped ZeroObject

universe w u

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-! ### Slopes and semistability -/

section Slope

variable [IsIntegral X] {F G : FinitelyPresentedSheaf X}

/-- The slope `deg F / rk F` of a coherent sheaf `F` on an integral scheme over `k`, and `⊤`,
standing for `+∞`, when `F` has rank zero. The zero sheaf also has slope `⊤`. -/
noncomputable def slope (F : FinitelyPresentedSheaf X) : WithTop ℚ :=
  (curveSheafClass k F).slope

/-- The slope of a coherent sheaf is the slope of its class. -/
lemma slope_def (F : FinitelyPresentedSheaf X) : slope k F = (curveSheafClass k F).slope :=
  (rfl)

/-- The slope of a coherent sheaf is `⊤` exactly when its rank is zero. -/
@[simp]
theorem slope_eq_top_iff : slope k F = ⊤ ↔ ((toModules X).obj F).genericRank = 0 := by
  rw [slope_def, CurveSheafClass.slope_eq_top_iff, rank_curveSheafClass]

/-- Isomorphic coherent sheaves have the same slope. -/
theorem slope_congr (e : F ≅ G) : slope k F = slope k G := by
  rw [slope_def, slope_def, curveSheafClass_congr k e]

/-- A coherent sheaf is *semistable* when it is nonzero and no nonzero coherent subsheaf has larger
slope. -/
structure IsSemistable (F : FinitelyPresentedSheaf X) : Prop where
  /-- A semistable sheaf is nonzero. -/
  not_isZero : ¬ IsZero F
  /-- No nonzero coherent subsheaf has larger slope. -/
  slope_le_of_mono ⦃G : FinitelyPresentedSheaf X⦄ (i : G ⟶ F) [Mono i] (hG : ¬ IsZero G) :
    slope k G ≤ slope k F

/-- Semistable coherent sheaves are nonzero. -/
instance : ObjectProperty.NotIsZero (IsSemistable k (X := X)) :=
  ⟨fun _ h ↦ h.not_isZero⟩

/-- Semistability is invariant under isomorphism of coherent sheaves. -/
instance : ObjectProperty.IsClosedUnderIsomorphisms (IsSemistable k (X := X)) where
  of_iso e h := ⟨fun hG ↦ h.not_isZero (hG.of_iso e), fun _ i _ hH ↦
    (h.slope_le_of_mono (i ≫ e.inv) hH).trans_eq (slope_congr k e)⟩

/-- A nonzero coherent sheaf of slope `⊤`, that is, a nonzero torsion sheaf, is semistable. -/
theorem isSemistable_of_slope_eq_top (hF : ¬ IsZero F) (h : slope k F = ⊤) : IsSemistable k F :=
  ⟨hF, fun _ _ _ _ ↦ h ▸ le_top⟩

end Slope

/-! ### The stability function -/

section Curve

variable [X.IsCurveOver k] {F G : FinitelyPresentedSheaf X}

variable [IsLocallyNoetherian X]

section StabilityFunction

variable (X) [EssentiallySmall.{w} (FinitelyPresentedSheaf X)]

/-- The stability function `Z(F) = -deg F + i rk F` on the category of coherent sheaves on a
curve. -/
noncomputable def stabilityFunction : StabilityFunction.{w} (FinitelyPresentedSheaf X) :=
  .ofRankDegree (rankHom X) ((Int.castAddHom ℝ).comp (degreeHom k X)) (fun F ↦ by simp)
    fun F hF h ↦ by
      have := ((isNonzeroEffective_curveSheafClass_iff k).2 hF).degree_pos_of_rank_eq_zero
        (by simpa using h)
      simpa using this

variable {X}

/-- The central charge of a coherent sheaf `F` is `-deg F + i rk F`. -/
@[simp]
lemma stabilityFunction_centralCharge_of (F : FinitelyPresentedSheaf X) :
    (stabilityFunction.{w} k X).centralCharge (AbelianK0.of F) =
      ⟨-(curveSheafClass k F).degree, (curveSheafClass k F).rank⟩ := by
  simp [stabilityFunction]

/-- The phases of nonzero coherent sheaves for the stability function `-deg + i rk` are ordered as
their slopes. -/
theorem phase_stabilityFunction_le_iff (hF : ¬ IsZero F) (hG : ¬ IsZero G) :
    (stabilityFunction.{w} k X).phase F ≤ (stabilityFunction.{w} k X).phase G ↔
      slope k F ≤ slope k G := by
  rw [slope_def, slope_def, CurveSheafClass.slope_le_slope_iff
    ((isNonzeroEffective_curveSheafClass_iff k).2 hF)
    ((isNonzeroEffective_curveSheafClass_iff k).2 hG),
    mul_comm ((curveSheafClass k G).rank : ℤ), stabilityFunction,
    StabilityFunction.phase_ofRankDegree_le_iff _ _ _ _ hF hG]
  simp only [AddMonoidHom.comp_apply, rankHom_of, degreeHom_of, Int.coe_castAddHom,
    rank_curveSheafClass]
  norm_cast

/-- The phases of nonzero coherent sheaves for the stability function `-deg + i rk` are strictly
ordered as their slopes. -/
theorem phase_stabilityFunction_lt_iff (hF : ¬ IsZero F) (hG : ¬ IsZero G) :
    (stabilityFunction.{w} k X).phase F < (stabilityFunction.{w} k X).phase G ↔
      slope k F < slope k G :=
  lt_iff_lt_of_le_iff_le (phase_stabilityFunction_le_iff k hG hF)

/-- A coherent sheaf on a curve is semistable exactly when it is semistable for the stability
function `-deg + i rk`. -/
theorem isSemistable_stabilityFunction_iff :
    (stabilityFunction.{w} k X).IsSemistable F ↔ IsSemistable k F :=
  ⟨fun h ↦ ⟨h.not_isZero, fun _ i _ hG ↦
      (phase_stabilityFunction_le_iff k hG h.not_isZero).1 (h.phase_le_of_mono i hG)⟩,
    fun h ↦ ⟨h.not_isZero, fun _ i _ hG ↦
      (phase_stabilityFunction_le_iff k hG h.not_isZero).2 (h.slope_le_of_mono i hG)⟩⟩

end StabilityFunction

/-- A coherent sheaf on a curve is semistable exactly when it is nonzero and has slope at most that
of each of its nonzero coherent quotients. -/
theorem isSemistable_iff_quotients :
    IsSemistable k F ↔ ¬ IsZero F ∧
      ∀ ⦃Q : FinitelyPresentedSheaf X⦄ (p : F ⟶ Q) [Epi p], ¬ IsZero Q → slope k F ≤ slope k Q := by
  rw [← isSemistable_stabilityFunction_iff.{u + 1}, StabilityFunction.isSemistable_iff_quotients]
  exact and_congr_right fun hF ↦ forall₄_congr fun _ _ _ hQ ↦ phase_stabilityFunction_le_iff k hF hQ

/-! ### Harder–Narasimhan filtrations -/

/-- There are no nonzero morphisms from a semistable coherent sheaf on a curve to a semistable
coherent sheaf of smaller slope. -/
instance : ObjectProperty.HomVanishing (IsSemistable k (X := X)) (slope k) where
  hom_eq_zero _ _ f hF hG h := by
    exact ((isSemistable_stabilityFunction_iff.{u + 1} k).2 hF).hom_eq_zero_of_phase_lt
      ((isSemistable_stabilityFunction_iff k).2 hG)
      ((phase_stabilityFunction_lt_iff k hG.not_isZero hF.not_isZero).2 h) f

variable (X) in
/-- **Existence of Harder–Narasimhan filtrations**: every coherent sheaf on a curve has a filtration
by coherent subsheaves with semistable quotients of strictly decreasing slopes. -/
theorem hasHNProperty : Abelian.HasHNProperty (IsSemistable k (X := X)) (slope k) := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  exact (Abelian.hasHNProperty_congr (fun _ ↦ isSemistable_stabilityFunction_iff.{u + 1} k)
    fun _ _ hF hG ↦ phase_stabilityFunction_lt_iff k hF.not_isZero hG.not_isZero).1
      (StabilityFunction.hasHNProperty_ofRankDegree _ _ _ _)

/-- The Harder–Narasimhan filtration of a coherent sheaf on a curve. It is the only one, by
`CategoryTheory.Abelian.HNFiltration.instSubsingleton`. -/
noncomputable def hnFiltration (F : FinitelyPresentedSheaf X) :
    Abelian.HNFiltration (IsSemistable k) (slope k) F :=
  ((hasHNProperty k X).nonempty_hnFiltration F).some

/-- **Uniqueness of Harder–Narasimhan filtrations**: a filtration of a coherent sheaf on a curve
with semistable quotients of strictly decreasing slopes is the Harder–Narasimhan filtration. -/
theorem eq_hnFiltration (H : Abelian.HNFiltration (IsSemistable k) (slope k) F) :
    H = hnFiltration k F :=
  Subsingleton.elim _ _

/-- The Harder–Narasimhan type of a coherent sheaf on a curve: the classes of the quotients of its
Harder–Narasimhan filtration, in order. -/
noncomputable def hnType (F : FinitelyPresentedSheaf X) : CurveSheafClass.HNType where
  classes := List.ofFn fun i : Fin (hnFiltration k F).n ↦
    curveSheafClass k ((hnFiltration k F).factor i)
  isNonzeroEffective c hc := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact (isNonzeroEffective_curveSheafClass_iff k).2
      ((hnFiltration k F).isSemistable_factor i i.isLt).not_isZero
  pairwise_slope_lt := List.pairwise_ofFn.2 fun _ j hij ↦ by
    simpa only [slope_def] using (hnFiltration k F).phase_factor_lt hij j.isLt

/-- The Harder–Narasimhan type of `F` is computed by any filtration of `F` with semistable quotients
of strictly decreasing slopes. -/
theorem classes_hnType_eq_ofFn (H : Abelian.HNFiltration (IsSemistable k) (slope k) F) :
    (hnType k F).classes = List.ofFn fun i : Fin H.n ↦ curveSheafClass k (H.factor i) := by
  rw [eq_hnFiltration k H]
  rfl

/-- The number of entries of the Harder–Narasimhan type is the number of quotients of the
filtration. -/
@[simp]
theorem length_classes_hnType (F : FinitelyPresentedSheaf X) :
    (hnType k F).classes.length = (hnFiltration k F).n := by
  rw [classes_hnType_eq_ofFn k (hnFiltration k F), List.length_ofFn]

/-- **The total class of the Harder–Narasimhan type** of a coherent sheaf is the class of the
sheaf: ranks and degrees of the quotients add up to the rank and the degree. -/
@[simp]
theorem total_hnType (F : FinitelyPresentedSheaf X) :
    (hnType k F).total = curveSheafClass k F := by
  -- an additive function on `K₀` is the sum of its values on the quotients
  have hsum (f : AbelianK0.{u + 1} (FinitelyPresentedSheaf X) →+ ℤ) :
      f (AbelianK0.of F) = ∑ i : Fin (hnFiltration k F).n,
        f (AbelianK0.of ((hnFiltration k F).factor i)) := by
    rw [(hnFiltration k F).abelianK0_of_eq_sum_factor, map_sum, Finset.sum_range]
  rw [CurveSheafClass.HNType.total_def, classes_hnType_eq_ofFn k (hnFiltration k F)]
  refine CurveSheafClass.ext (Nat.cast_injective (R := ℤ) ?_) ?_
  · rw [CurveSheafClass.rank_list_sum, List.map_ofFn, List.sum_ofFn]
    simpa using (hsum (rankHom X)).symm
  · rw [CurveSheafClass.degree_list_sum, List.map_ofFn, List.sum_ofFn]
    simpa using (hsum (degreeHom k X)).symm

/-- The Harder–Narasimhan type of a coherent sheaf on a curve is empty exactly when the sheaf is
zero. -/
@[simp]
theorem classes_hnType_eq_nil_iff : (hnType k F).classes = [] ↔ IsZero F := by
  rw [← List.length_eq_zero_iff, length_classes_hnType, Abelian.HNFiltration.n_eq_zero_iff]

/-- A coherent sheaf on a curve is semistable exactly when its Harder–Narasimhan type has a single
entry, which is then the class of the sheaf. -/
theorem classes_hnType_eq_singleton_iff :
    (hnType k F).classes = [curveSheafClass k F] ↔ IsSemistable k F := by
  rw [← (hnFiltration k F).n_eq_one_iff, ← length_classes_hnType]
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 h
  rw [hc, ← total_hnType k F, CurveSheafClass.HNType.total_def, hc, List.sum_singleton]

/-- **Harder–Narasimhan types of extensions.** In a short exact sequence
`0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of coherent sheaves on a curve in which every slope of the
Harder–Narasimhan type of `F₁` is larger than every slope of that of `F₃`, the type of `F₂` is the
concatenation of those of `F₁` and `F₃`. -/
theorem classes_hnType_eq_append_of_shortExact {S : ShortComplex (FinitelyPresentedSheaf X)}
    (hS : S.ShortExact) (h : ∀ c ∈ (hnType k S.X₁).classes, ∀ c' ∈ (hnType k S.X₃).classes,
      c'.slope < c.slope) :
    (hnType k S.X₂).classes = (hnType k S.X₁).classes ++ (hnType k S.X₃).classes := by
  let H₁ := hnFiltration k S.X₁
  let H₃ := hnFiltration k S.X₃
  rw [classes_hnType_eq_ofFn k H₁, classes_hnType_eq_ofFn k H₃] at h ⊢
  let H := Abelian.HNFiltration.ofShortExact hS H₁ H₃ (fun _ _ e _ _ ↦ slope_congr k e)
    fun i hi j hj ↦ by
      rw [slope_def, slope_def]
      exact h _ (List.mem_ofFn.2 ⟨⟨i, hi⟩, rfl⟩) _ (List.mem_ofFn.2 ⟨⟨j, hj⟩, rfl⟩)
  have hn : H.n = H₁.n + H₃.n := Abelian.HNFiltration.ofShortExact_n hS H₁ H₃ _ _
  rw [classes_hnType_eq_ofFn k H]
  refine ((List.ofFn_congr hn _).trans List.ofFn_add).trans ?_
  congr 2 <;> funext i
  · exact curveSheafClass_congr k
      (Abelian.HNFiltration.ofShortExactFactorIsoOfLT hS H₁ H₃ _ _ i.isLt)
  · exact curveSheafClass_congr k (Abelian.HNFiltration.ofShortExactFactorIsoAdd hS H₁ H₃ _ _ rfl)

/-- The Harder–Narasimhan type of a direct sum `F ⊞ G` of semistable coherent sheaves on a curve,
where `G` has smaller slope than `F`, consists of the classes of `F` and `G`. -/
theorem classes_hnType_biprod_of_isSemistable (hF : IsSemistable k F) (hG : IsSemistable k G)
    (h : slope k G < slope k F) :
    (hnType k (F ⊞ G)).classes = [curveSheafClass k F, curveSheafClass k G] := by
  have hF' := (classes_hnType_eq_singleton_iff k).2 hF
  have hG' := (classes_hnType_eq_singleton_iff k).2 hG
  have := classes_hnType_eq_append_of_shortExact k
    (ShortComplex.Splitting.ofHasBinaryBiproduct F G).shortExact
    (by simpa [hF', hG', ← slope_def] using h)
  simpa [hF', hG'] using this

/-- **The minimal slope through quotients.** All slopes of the Harder–Narasimhan type of a coherent
sheaf `F` on a curve are at least `t` exactly when every nonzero coherent quotient of `F` has slope
at least `t`. -/
theorem forall_le_slope_hnType_iff {t : WithTop ℚ} : (∀ c ∈ (hnType k F).classes, t ≤ c.slope) ↔
    ∀ ⦃Q : FinitelyPresentedSheaf X⦄ (p : F ⟶ Q) [Epi p], ¬ IsZero Q → t ≤ slope k Q := by
  have hmem {F : FinitelyPresentedSheaf X} {i : ℕ} (hi : i < (hnFiltration k F).n) :
      curveSheafClass k ((hnFiltration k F).factor i) ∈ (hnType k F).classes := by
    rw [classes_hnType_eq_ofFn k (hnFiltration k F)]
    exact List.mem_ofFn.2 ⟨⟨i, hi⟩, rfl⟩
  have hlast {F : FinitelyPresentedSheaf X} {c : CurveSheafClass} (hc : c ∈ (hnType k F).classes) :
      0 < (hnFiltration k F).n ∧
        slope k ((hnFiltration k F).factor ((hnFiltration k F).n - 1)) ≤ c.slope := by
    rw [classes_hnType_eq_ofFn k (hnFiltration k F)] at hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    have := i.isLt
    rw [← slope_def]
    exact ⟨i.pos, (hnFiltration k F).phase_factor_le (by omega) (by omega)⟩
  refine ⟨fun h Q p _ _ ↦ ?_, fun h c hc ↦ ?_⟩
  · rw [slope_def, ← total_hnType]
    refine CurveSheafClass.HNType.le_slope_total fun c hc ↦ ?_
    obtain ⟨hn, hle⟩ := hlast hc
    refine le_trans ?_ hle
    obtain ⟨q, _⟩ := (hnFiltration k Q).exists_epi_factor_last
    have hS := (hnFiltration k Q).isSemistable_factor ((hnFiltration k Q).n - 1) (by omega)
    have hpq : p ≫ q ≠ 0 := fun h0 ↦ hS.not_isZero (IsZero.of_epi_eq_zero (p ≫ q) h0)
    have hF : 0 < (hnFiltration k F).n := Nat.pos_of_ne_zero fun h0 ↦
      hpq (((hnFiltration k F).n_eq_zero_iff.1 h0).eq_zero_of_src _)
    refine (h _ (hmem (by omega : (hnFiltration k F).n - 1 < _))).trans ?_
    rw [← slope_def]
    exact ((hnFiltration k F).isLeast_phase_factor_last hF).2 ⟨_, p ≫ q, hS, hpq, rfl⟩
  · obtain ⟨hn, hle⟩ := hlast hc
    obtain ⟨q, _⟩ := (hnFiltration k F).exists_epi_factor_last
    exact (h q ((hnFiltration k F).isSemistable_factor _ (by omega)).not_isZero).trans hle

/-- Isomorphic coherent sheaves on a curve have the same Harder–Narasimhan type. -/
theorem hnType_congr (e : F ≅ G) : hnType k F = hnType k G := by
  -- apply the statement on extensions to `0 ⟶ F ⟶ G ⟶ 0 ⟶ 0`
  have h0 := (classes_hnType_eq_nil_iff k).2 (isZero_zero (FinitelyPresentedSheaf X))
  have hS : (ShortComplex.mk e.hom (0 : G ⟶ 0) comp_zero).ShortExact :=
    .mk' ((ShortComplex.exact_iff_epi _ rfl).2 (inferInstanceAs (Epi e.hom)))
      (inferInstanceAs (Mono e.hom)) ((isZero_zero _).epi _)
  have h := classes_hnType_eq_append_of_shortExact k hS (by simp [h0])
  exact CurveSheafClass.HNType.classes_injective (by simpa [h0] using h.symm)

/-! ### Line bundles -/

/-- A coherent sheaf of rank one on a curve whose nonzero coherent subsheaves have nonzero rank is
semistable. -/
theorem isSemistable_of_rank_eq_one_of_forall_rank_ne_zero (hF : (curveSheafClass k F).rank = 1)
    (h : ∀ ⦃G : FinitelyPresentedSheaf X⦄ (i : G ⟶ F) [Mono i], ¬ IsZero G →
      (curveSheafClass k G).rank ≠ 0) : IsSemistable k F := by
  have hF0 : ¬ IsZero F :=
    (isNonzeroEffective_curveSheafClass_iff k).1 (.of_rank_ne_zero (by omega))
  refine ⟨hF0, fun G i _ hG ↦ ?_⟩
  have hadd : curveSheafClass k F = curveSheafClass k G + curveSheafClass k (cokernel i) :=
    curveSheafClass_eq_add_of_shortExact k (cokernelSequence_shortExact i)
  have hr := congrArg CurveSheafClass.rank hadd
  have hrG := h i hG
  rw [CurveSheafClass.rank_add] at hr
  rw [slope_def, slope_def, hadd]
  by_cases h0 : IsZero (cokernel i)
  · rw [(curveSheafClass_eq_zero_iff k).2 h0, add_zero]
  · -- the quotient `F / G` has rank zero, so its slope is `⊤`
    rw [CurveSheafClass.slope_le_slope_add_iff ((isNonzeroEffective_curveSheafClass_iff k).2 h0),
      CurveSheafClass.slope_of_rank_eq_zero (c := curveSheafClass k (cokernel i)) (by omega)]
    exact le_top

end Curve

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

namespace TauCeti.AlgebraicGeometry

open FinitelyPresentedSheaf

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

section Slope

variable [IsIntegral X]

/-- The slope of a line bundle `L` is its degree. -/
@[simp]
theorem InvertibleSheaf.slope_toFinitelyPresented_obj (L : InvertibleSheaf X) :
    slope k ((InvertibleSheaf.toFinitelyPresented X).obj L) =
      ((L.eulerDegree k : ℚ) : WithTop ℚ) := by
  simp [slope_def]

/-- The slope of a vector bundle `E` of constant rank `r ≠ 0` is `deg E / r`. -/
@[simp]
theorem FiniteLocallyFreeSheaf.FixedRank.slope_toFinitelyPresented_obj {r : ℕ} (hr : r ≠ 0)
    (E : FixedRank X r) : slope k ((FiniteLocallyFreeSheaf.toFinitelyPresented X).obj E.obj) =
      ((E.vectorBundleDegree k / r : ℚ) : WithTop ℚ) := by
  simp [slope_def, hr]

end Slope

variable [X.IsCurveOver k] [IsLocallyNoetherian X]

/-- **Line bundles are semistable.** -/
theorem InvertibleSheaf.isSemistable_toFinitelyPresented_obj (L : InvertibleSheaf X) :
    IsSemistable k ((InvertibleSheaf.toFinitelyPresented X).obj L) := by
  refine isSemistable_of_rank_eq_one_of_forall_rank_ne_zero k (by simp) fun G i _ hG h0 ↦ hG ?_
  -- a coherent subsheaf of rank zero has zero generic stalk
  rw [rank_curveSheafClass, Scheme.Modules.genericRank_eq_zero_iff] at h0
  have hL : Scheme.Modules.isFiniteLocallyFree X
      ((toModules X).obj ((InvertibleSheaf.toFinitelyPresented X).obj L)) := by
    rw [InvertibleSheaf.toModules_obj_toFinitelyPresented_obj]
    exact ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property
  exact (toModules X).isZero_of_isZero_obj
    (FiniteLocallyFreeSheaf.isZero_of_mono_of_subsingleton_stalk ⟨_, hL⟩
      (dense_iff_closure_eq.2 (genericPoint_closure X)) ((toModules X).map i)
      fun _ hx ↦ Set.mem_singleton_iff.1 hx ▸ h0)

/-- **The Harder–Narasimhan type of a direct sum of two line bundles** `L ⊕ M` with
`deg M < deg L` is `(1, deg L), (1, deg M)`. For instance `𝒪(2) ⊕ 𝒪(-1)` on the projective line has
slopes `2 > -1`. -/
theorem InvertibleSheaf.classes_hnType_biprod_toFinitelyPresented_obj
    (L M : InvertibleSheaf X) (h : M.eulerDegree k < L.eulerDegree k) :
    (hnType k ((InvertibleSheaf.toFinitelyPresented X).obj L ⊞
      (InvertibleSheaf.toFinitelyPresented X).obj M)).classes =
        [⟨1, L.eulerDegree k⟩, ⟨1, M.eulerDegree k⟩] := by
  rw [classes_hnType_biprod_of_isSemistable k (L.isSemistable_toFinitelyPresented_obj k)
    (M.isSemistable_toFinitelyPresented_obj k)
    (by simpa using h),
    InvertibleSheaf.curveSheafClass_toFinitelyPresented_obj,
    InvertibleSheaf.curveSheafClass_toFinitelyPresented_obj]

end TauCeti.AlgebraicGeometry
