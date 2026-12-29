/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import TauCeti.Geometry.Manifold.SmoothSingular.FundamentalClass
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
import TauCeti.AlgebraicTopology.Cohomology.Cross.Product
import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.IntegralClass
import TauCeti.Geometry.Manifold.SmoothSingular.Cross.Torus
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.PrescribedPeriods

/-!
# Wedge products of closed two-forms and cup products of integral classes

Let `M` be a compact smooth manifold. A closed two-form `φ` on `M` represents a class
`u ∈ H²(M; ℤ)` when its periods are the values of `u`: `⟨[φ], z⟩ = ⟨u, z⟩` for every
`z ∈ H₂(M; ℤ)`. This file proves that if `φ` represents `u` and `θ` represents `v`, then `φ ∧ θ`
represents `u ⌣ v`:

`⟨[φ ∧ θ], z⟩ = ⟨u ⌣ v, z⟩` for every `z ∈ H₄(M; ℤ)`

(`TauCeti.closedFormHomologyPeriod_wedge_eq_singularCupPairing`). This is the multiplicativity of
the de Rham isomorphism on classes of degree two with integral periods. In particular the period
of the square of the curvature form of a line is computed by the cup square of its first Chern
class.

On a closed connected oriented four-manifold `M` and `z = [M]`, this is the formula
`∫_M φ ∧ θ = ⟨u ⌣ v, [M]⟩` (`TauCeti.integralTopForm_wedge_eq_singularCupPairing`). Representing a
class is preserved by smooth pullback, in every degree
(`TauCeti.closedFormHomologyPeriod_mpullback_eq_singularKronecker`).

**The proof.** By polarization it suffices to treat squares, `φ = θ`. Every `u ∈ H²(M; ℤ)` is
`f^* h` for a smooth map `f : M → CPⁿ` and the first Chern class `h` of the Hopf line, and for all
large `n` (`TauCeti.ComplexProjectiveSpace.`
`eventually_exists_singularCohomologyMap_hopfLineFirstChernClass_eq`). Both sides are natural, and
the periods of `φ ∧ φ` depend only on those of `φ` (`TauCeti.closedFormHomologyPeriod_wedge_congr`),
so it suffices to treat `h` on `CPⁿ`. There `H₄(CPⁿ; ℤ)` is infinite cyclic, so the formula needs
to be checked on one class where the cup square of `h` is nonzero. For this, pull `h` back to a
product `T × T` of two tori, as the class
`u = pr₁^* b + pr₂^* b` with `⟨b, [T]⟩ ≠ 0`. On `[T] × [T]` both `⟨u ⌣ u, -⟩` and the period of the
square of a representing form are `2 ⟨b, [T]⟩²`: the squares of the two summands vanish, as the
projections kill `[T] × [T]`, and the mixed terms are products of values on `[T]`.

## References

* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer, 1993,
  Chapter VI (cross products and cup products).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, §14 and §15 (the de Rham theorem and its product structure).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module AlgebraicTopology
open scoped Manifold ContDiff

-- The cup pairing with unit coefficients is taken with the `ℤ`-linear structure
-- `ModuleCat.instLinear`; instance search would find `Linear.preadditiveIntLinear`.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti

section Represents

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]

/-- `H²(X; ℤ)`, with the coefficients in which cup pairings are taken. -/
private abbrev H2 (X : Type) [TopologicalSpace X] : Type :=
  (TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2

/-- The pairing of a class of `H²(X; ℤ)` with `H₂(X; ℤ)`. -/
private def kronecker {X : Type} [TopologicalSpace X] (u : H2 X) :
    ((singularChains ℤ).obj (TopCat.of X)).homology 2 →+ ℤ :=
  ((TopCat.of X).singularKronecker ℤ 2 u).hom.toAddMonoidHom

/-- The closed two-form `φ` represents the integral class `u`: its periods are the values of `u`. -/
private def Represents (φ : closedForms I M 2) (u : H2 M) : Prop :=
  closedFormHomologyPeriod φ = (Int.castAddHom ℝ).comp (kronecker u)

/-- The wedge product of two closed two-forms, as a closed form. -/
private abbrev wedgeClosed (φ θ : closedForms I M 2) : closedForms I M 4 :=
  ⟨SmoothForm.wedge φ.val θ.val, SmoothForm.wedge_mem_closedForms φ.property θ.property⟩

/-- Every integral class of degree two is represented by a closed two-form. -/
private theorem exists_represents (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (u : H2 M) :
    ∃ φ : closedForms I M 2, Represents φ u :=
  exists_closedFormHomologyPeriod_eq _

/-- Sums of closed two-forms represent sums of classes. -/
private theorem Represents.add {φ θ : closedForms I M 2} {u v : H2 M} (hφ : Represents φ u)
    (hθ : Represents θ v) : Represents (φ + θ) (u + v) := by
  have h : kronecker (u + v) = kronecker u + kronecker v := AddMonoidHom.ext fun z ↦
    congrArg (fun g ↦ g.hom z) (map_add ((TopCat.of M).singularKronecker ℤ 2) u v)
  rw [Represents, closedFormHomologyPeriod_add, hφ, hθ, h, AddMonoidHom.comp_add]

variable {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N]
  [ChartedSpace H' N] [T2Space N] [SigmaCompactSpace N] [IsManifold J ∞ N]

/-- **Pullbacks of closed forms represent pullbacks of classes.** If the periods of the closed
`p`-form `φ` on `N` are the values of `u ∈ Hᵖ(N; ℤ)`, then for a smooth map `f : M → N` the periods
of `f^* φ` are the values of `f^* u`. -/
theorem closedFormHomologyPeriod_mpullback_eq_singularKronecker {p : ℕ} {f : M → N}
    (hf : ContMDiff I J ∞ f) {φ : closedForms J N p}
    {u : (TopCat.of N).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) p}
    (hφ : ∀ z : ((singularChains ℤ).obj (TopCat.of N)).homology p, closedFormHomologyPeriod φ z =
      (((TopCat.of N).singularKronecker ℤ p u).hom z : ℤ))
    (z : ((singularChains ℤ).obj (TopCat.of M)).homology p) :
    closedFormHomologyPeriod (closedForms.mpullback f hf p φ) z =
      (((TopCat.of M).singularKronecker ℤ p
        (TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) p u)).hom z : ℤ) := by
  rw [closedFormHomologyPeriod_mpullback, hφ,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
  exact congrArg (fun g ↦ ((g.hom z : ℤ) : ℝ))
    (TopCat.singularKronecker_naturality (k := ℤ) (TopCat.ofHom ⟨f, hf.continuous⟩) p u).symm

/-- Pullbacks of closed two-forms represent pullbacks of classes. -/
private theorem Represents.mpullback {f : M → N} (hf : ContMDiff I J ∞ f) {φ : closedForms J N 2}
    {u : H2 N} (hφ : Represents φ u) :
    Represents (closedForms.mpullback f hf 2 φ)
      (TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) 2 u) :=
  AddMonoidHom.ext (closedFormHomologyPeriod_mpullback_eq_singularKronecker hf
    (DFunLike.congr_fun hφ))

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem wedgeClosed_add_left (φ φ' θ : closedForms I M 2) :
    wedgeClosed (φ + φ') θ = wedgeClosed φ θ + wedgeClosed φ' θ :=
  Subtype.ext (by simp)

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem wedgeClosed_add_right (φ θ θ' : closedForms I M 2) :
    wedgeClosed φ (θ + θ') = wedgeClosed φ θ + wedgeClosed φ θ' :=
  Subtype.ext (by simp)

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem wedgeClosed_comm (φ θ : closedForms I M 2) : wedgeClosed φ θ = wedgeClosed θ φ :=
  Subtype.ext (SmoothForm.wedge_comm_of_even even_two φ.val θ.val)

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E'] [T2Space N]
  [SigmaCompactSpace N] in
private theorem wedgeClosed_mpullback {f : M → N} (hf : ContMDiff I J ∞ f)
    (φ θ : closedForms J N 2) :
    wedgeClosed (closedForms.mpullback f hf 2 φ) (closedForms.mpullback f hf 2 θ) =
      closedForms.mpullback f hf 4 (wedgeClosed φ θ) := Subtype.ext <| by
  simp only [closedForms.coe_mpullback]
  exact (SmoothForm.mpullback_wedge f hf φ.val θ.val).symm

/-- The pairing of the cup product of two classes of `H²(X; ℤ)` with `H₄(X; ℤ)`: the cup pairing
`TopCat.singularCupPairing` (`cup_apply`), as an additive map on the presentation
`((singularChains ℤ).obj (TopCat.of X)).homology 4` of `H₄(X; ℤ)` in which periods and cross
products are stated. The cup pairing takes the definitionally equal but syntactically different
presentation by the singular homology functor, and rewriting across the two fails, so the lemmas
below transfer its additivity, symmetry and naturality to this presentation. -/
private def cup {X : Type} [TopologicalSpace X] (u v : H2 X) :
    ((singularChains ℤ).obj (TopCat.of X)).homology 4 →+ ℤ :=
  ((TopCat.of X).singularKronecker ℤ 4 ((TopCat.of X).singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
    (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom 2 2 4 rfl u v)).hom.toAddMonoidHom

section Cup

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem cup_apply (u v : H2 X) (z : ((singularChains ℤ).obj (TopCat.of X)).homology 4) :
    cup u v z = (TopCat.of X).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl z u v :=
  ((TopCat.of X).singularCupPairing_apply ℤ (p := 2) (q := 2) (n := 4) rfl z u v).symm

private theorem cup_add_left (u u' v : H2 X)
    (z : ((singularChains ℤ).obj (TopCat.of X)).homology 4) :
    cup (u + u') v z = cup u v z + cup u' v z := by
  simp only [cup_apply, map_add, LinearMap.add_apply]

private theorem cup_add_right (u v v' : H2 X)
    (z : ((singularChains ℤ).obj (TopCat.of X)).homology 4) :
    cup u (v + v') z = cup u v z + cup u v' z := by
  simp only [cup_apply, map_add]

private theorem cup_comm (u v : H2 X) (z : ((singularChains ℤ).obj (TopCat.of X)).homology 4) :
    cup u v z = cup v u z := by
  rw [cup_apply, cup_apply]
  exact LinearMap.isSymm_def.1 ((TopCat.of X).isSymm_singularCupPairing ℤ even_two rfl z) u v

private theorem cup_singularCohomologyMap (f : C(X, Y)) (u v : H2 Y)
    (z : ((singularChains ℤ).obj (TopCat.of X)).homology 4) :
    cup (TopCat.singularCohomologyMap (TopCat.ofHom f) 2 u)
        (TopCat.singularCohomologyMap (TopCat.ofHom f) 2 v) z =
      cup u v (ContinuousMap.singularHomologyMap ℤ 4 f z) := by
  rw [cup_apply, cup_apply, ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
  exact TopCat.singularCupPairing_naturality ℤ (TopCat.ofHom f) (p := 2) (q := 2) (n := 4) rfl z u v

private theorem cup_fst_snd (u : H2 X) (v : H2 Y)
    (x : ((singularChains ℤ).obj (TopCat.of X)).homology 2)
    (y : ((singularChains ℤ).obj (TopCat.of Y)).homology 2) :
    cup (TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.fst : C(X × Y, X))) 2 u)
        (TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.snd : C(X × Y, Y))) 2 v)
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of X) (TopCat.of Y) 2 2 4 rfl x y) =
      kronecker u x * kronecker v y := by
  rw [TopCat.singularHomologyCrossBilinear_apply]
  -- The product space is by definition the tensor product of the cartesian structure of `TopCat`.
  exact TopCat.singularKronecker_singularCup_fst_snd_singularHomologyCross (TopCat.of X)
    (TopCat.of Y) (k := ℤ) (p := 2) (q := 2) (n := 4) rfl u v x y

end Cup

/-- The square of the closed two-form `φ` has the same period on `z` as the cup square of `u`. -/
private def SquareAt (φ : closedForms I M 2) (u : H2 M)
    (z : ((singularChains ℤ).obj (TopCat.of M)).homology 4) : Prop :=
  closedFormHomologyPeriod (wedgeClosed φ φ) z = cup u u z

/-- Naturality of the comparison of the square of a form with a cup square. -/
private theorem squareAt_mpullback_iff {f : M → N} (hf : ContMDiff I J ∞ f)
    (φ : closedForms J N 2) (u : H2 N)
    (z : ((singularChains ℤ).obj (TopCat.of M)).homology 4) :
    SquareAt (closedForms.mpullback f hf 2 φ)
        (TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) 2 u) z ↔
      SquareAt φ u (ContinuousMap.singularHomologyMap ℤ 4 ⟨f, hf.continuous⟩ z) := by
  rw [SquareAt, SquareAt, wedgeClosed_mpullback, closedFormHomologyPeriod_mpullback,
    cup_singularCohomologyMap]

/-- Whether the square of a form representing `u` has the periods of the cup square of `u` does not
depend on the form. -/
private theorem Represents.squareAt_iff {φ θ : closedForms I M 2} {u : H2 M}
    (hφ : Represents φ u) (hθ : Represents θ u)
    (z : ((singularChains ℤ).obj (TopCat.of M)).homology 4) :
    SquareAt φ u z ↔ SquareAt θ u z := by
  have h : closedFormHomologyPeriod φ = closedFormHomologyPeriod θ := hφ.trans hθ.symm
  rw [SquareAt, SquareAt, closedFormHomologyPeriod_wedge_congr h h]

/-- The class `pr₁^* b + pr₂^* c` of a product. -/
private def sumClass {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (b : H2 X) (c : H2 Y) :
    H2 (X × Y) :=
  TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.fst : C(X × Y, X))) 2 b +
    TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.snd : C(X × Y, Y))) 2 c

/-- The closed form `pr₁^* σ + pr₂^* ρ` on a product. -/
private def sumForm (σ : closedForms I M 2) (ρ : closedForms J N 2) :
    closedForms (I.prod J) (M × N) 2 :=
  closedForms.mpullback Prod.fst contMDiff_fst 2 σ +
    closedForms.mpullback Prod.snd contMDiff_snd 2 ρ

private theorem Represents.sumForm {σ : closedForms I M 2} {ρ : closedForms J N 2} {b : H2 M}
    {c : H2 N} (hσ : Represents σ b) (hρ : Represents ρ c) :
    Represents (sumForm σ ρ) (sumClass b c) :=
  (hσ.mpullback contMDiff_fst).add (hρ.mpullback contMDiff_snd)

/-- `⟨(pr₁^* b + pr₂^* c)², x × y⟩ = 2 ⟨b, x⟩ ⟨c, y⟩`. -/
private theorem cup_sumClass {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (b : H2 X)
    (c : H2 Y) (x : ((singularChains ℤ).obj (TopCat.of X)).homology 2)
    (y : ((singularChains ℤ).obj (TopCat.of Y)).homology 2) :
    cup (sumClass b c) (sumClass b c)
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of X) (TopCat.of Y) 2 2 4 rfl x y) =
      2 * (kronecker b x * kronecker c y) := by
  rw [sumClass, cup_add_left, cup_add_right, cup_add_right,
    cup_comm (TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.snd) 2 c)
      (TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.fst) 2 b), cup_fst_snd,
    cup_singularCohomologyMap, cup_singularCohomologyMap,
    TopCat.singularHomologyMap_fst_singularHomologyCrossBilinear_eq_zero ℤ
      (p := 2) (q := 2) (n := 4) rfl two_ne_zero,
    TopCat.singularHomologyMap_snd_singularHomologyCrossBilinear_eq_zero ℤ
      (p := 2) (q := 2) (n := 4) rfl two_ne_zero,
    map_zero, map_zero]
  ring

/-- If the period of `pr₁^* σ ∧ pr₂^* ρ` on `x × y` is `⟨b, x⟩ ⟨c, y⟩`, then the square of
`pr₁^* σ + pr₂^* ρ` has the period of the cup square of `pr₁^* b + pr₂^* c` on `x × y`. -/
private theorem squareAt_sumForm (b : H2 M) (c : H2 N)
    (x : ((singularChains ℤ).obj (TopCat.of M)).homology 2)
    (y : ((singularChains ℤ).obj (TopCat.of N)).homology 2)
    (σ : closedForms I M 2) (ρ : closedForms J N 2)
    (h : closedFormHomologyPeriod (wedgeClosed (closedForms.mpullback Prod.fst contMDiff_fst 2 σ)
        (closedForms.mpullback Prod.snd contMDiff_snd 2 ρ) : closedForms (I.prod J) (M × N) 4)
      (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M) (TopCat.of N) 2 2 4 rfl x y) =
        kronecker b x * kronecker c y) :
    SquareAt (sumForm σ ρ) (sumClass b c)
      (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M) (TopCat.of N) 2 2 4 rfl x y) := by
  rw [SquareAt, cup_sumClass, sumForm, wedgeClosed_add_left, wedgeClosed_add_right,
    wedgeClosed_add_right, wedgeClosed_comm (closedForms.mpullback Prod.snd contMDiff_snd 2 ρ),
    wedgeClosed_mpullback, wedgeClosed_mpullback]
  simp only [closedFormHomologyPeriod_add, add_apply, h,
    closedFormHomologyPeriod_mpullback_fst_singularHomologyCrossBilinear_eq_zero (i := 2) (j := 2)
      rfl two_ne_zero,
    closedFormHomologyPeriod_mpullback_snd_singularHomologyCrossBilinear_eq_zero (i := 2) (j := 2)
      rfl two_ne_zero]
  push_cast
  ring

end Represents

/-! ### The product of two tori -/

section Torus

/-- The torus `ℝ / ℤ × ℝ / ℤ`. -/
private abbrev Torus : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- The class of the torus. -/
private abbrev torusClass : ((singularChains ℤ).obj (TopCat.of Torus)).homology 2 :=
  addCircleProdFundamentalClass 1 1

/-- A class `b` of `H²(T; ℤ)` with `⟨b, [T]⟩ ≠ 0`, and the multiple of the area form representing
it. -/
private theorem exists_represents_smul_wedgeTimeForm :
    ∃ b : H2 Torus, kronecker b torusClass ≠ 0 ∧
      Represents ((kronecker b torusClass : ℝ) • AddCircle.wedgeTimeForm 1 1) b := by
  -- The model of a product of manifolds is `ModelProd ℝ ℝ`, which is `ℝ × ℝ` by definition.
  let _ : ChartedSpace (ℝ × ℝ) Torus := inferInstanceAs (ChartedSpace (ModelProd ℝ ℝ) Torus)
  have hT := isFundamentalClass_addCircleProdFundamentalClass 1 1
  obtain ⟨e, he⟩ := hT.exists_linearEquiv_isUnit (E := ℝ × ℝ) (by simp) (LinearEquiv.refl ℤ ℤ)
  obtain ⟨b, hb⟩ := (TopCat.of Torus).singularKronecker_surjective (k := ℤ)
    (R := 𝟙_ (ModuleCat.{0} ℤ)) (M := 𝟙_ (ModuleCat.{0} ℤ)) 2 (ModuleCat.ofHom e.toLinearMap)
  refine ⟨b, (congrArg (fun g ↦ g.hom torusClass) hb).trans_ne he.ne_zero,
    AddMonoidHom.ext fun z ↦ ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, z = k • torusClass :=
    let ⟨k, hk, _⟩ := hT.existsUnique_eq_smul (E := ℝ × ℝ) (by simp) z
    ⟨k, hk.trans (int_smul_eq_zsmul _ k _)⟩
  rw [hk, map_zsmul, map_zsmul, closedFormHomologyPeriod_smul]
  congr 1
  have h := AddCircle.closedFormHomologyPeriod_wedgeTimeForm_addCircleProdFundamentalClass 1 1
  simp [h]

/-- The period of `pr₁^* σ ∧ pr₂^* (r ds ∧ dt)` on `y × [T]`. -/
private theorem closedFormHomologyPeriod_wedgeClosed_smul_wedgeTimeForm {E H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [SigmaCompactSpace M] [IsManifold I ∞ M] (σ : closedForms I M 2) (r : ℝ)
    (y : ((singularChains ℤ).obj (TopCat.of M)).homology 2) :
    closedFormHomologyPeriod (wedgeClosed (closedForms.mpullback Prod.fst contMDiff_fst 2 σ)
        (closedForms.mpullback Prod.snd contMDiff_snd 2 (r • AddCircle.wedgeTimeForm 1 1)) :
          closedForms (I.prod (𝓘(ℝ).prod 𝓘(ℝ))) (M × Torus) 4)
      (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M) (TopCat.of Torus) 2 2 4 rfl y
        torusClass) = closedFormHomologyPeriod σ y * r := by
  have h := closedFormHomologyPeriod_wedge_wedgeTimeForm_singularHomologyCrossBilinear 1 1 σ y
  have hw : (wedgeClosed (closedForms.mpullback Prod.fst contMDiff_fst 2 σ)
      (closedForms.mpullback Prod.snd contMDiff_snd 2 (r • AddCircle.wedgeTimeForm 1 1)) :
        closedForms (I.prod (𝓘(ℝ).prod 𝓘(ℝ))) (M × Torus) 4) =
      r • ⟨_, SmoothForm.wedge_mpullback_fst_snd_mem_closedForms
        (SmoothForm.mem_closedForms_iff_isClosed.1 σ.property)
        (SmoothForm.mem_closedForms_iff_isClosed.1 (AddCircle.wedgeTimeForm 1 1).property)⟩ :=
    Subtype.ext <| by
      simp only [map_smul, Submodule.coe_smul, closedForms.coe_mpullback]
  rw [hw, closedFormHomologyPeriod_smul, AddMonoidHom.smul_apply, smul_eq_mul, h]
  ring

/-- **The test case.** On the product `T × T` of two tori there are a class `u ∈ H²(T × T; ℤ)`
with `⟨u ⌣ u, [T] × [T]⟩ ≠ 0` and a closed two-form representing `u` whose square has the period
`⟨u ⌣ u, [T] × [T]⟩` on `[T] × [T]`. -/
private theorem exists_represents_squareAt_torus :
    ∃ (u : H2 (Torus × Torus)) (φ : closedForms ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓘(ℝ).prod 𝓘(ℝ)))
      (Torus × Torus) 2) (w : ((singularChains ℤ).obj (TopCat.of (Torus × Torus))).homology 4),
      Represents φ u ∧ cup u u w ≠ 0 ∧ SquareAt φ u w := by
  obtain ⟨b, hb, hσ⟩ := exists_represents_smul_wedgeTimeForm
  refine ⟨sumClass b b, sumForm _ _, TopCat.singularHomologyCrossBilinear ℤ (TopCat.of Torus)
    (TopCat.of Torus) 2 2 4 rfl torusClass torusClass, hσ.sumForm hσ, ?_,
    squareAt_sumForm b b torusClass torusClass _ _ ?_⟩
  · rw [cup_sumClass]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hb hb)
  · rw [closedFormHomologyPeriod_wedgeClosed_smul_wedgeTimeForm, hσ, AddMonoidHom.comp_apply,
      Int.coe_castAddHom]

end Torus

/-! ### Transfer through complex projective space -/

section Transfer

open Filter

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

/-- The first Chern class of the Hopf line over `CPⁿ`, with the coefficients in which cup pairings
are taken. -/
private def hopfClass (n : ℕ) : H2 (ComplexProjectiveSpace n) :=
  (TopCat.of (ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
    (ComplexProjectiveSpace.hopfLineFirstChernClass n)

variable (I) in
/-- Every class of `H²(M; ℤ)` is a pullback of the first Chern class of a Hopf line, with the
coefficients in which cup pairings are taken. -/
private theorem eventually_exists_singularCohomologyMap_hopfClass_eq [I.Boundaryless] (u : H2 M) :
    ∀ᶠ n : ℕ in atTop,
      ∃ f : C^∞⟮I, M; 𝓘(ℝ, Fin (n + 1) → ℂ), ComplexProjectiveSpace (n + 1)⟯,
        TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2
          (hopfClass (n + 1)) = u := by
  open ComplexProjectiveSpace in
  filter_upwards [eventually_exists_singularCohomologyMap_hopfLineFirstChernClass_eq I
    (((TopCat.of M).uliftIntegralCohomologyEquiv 2).symm u)] with n ⟨f, hf⟩
  refine ⟨f, ?_⟩
  rw [hopfClass, ← TopCat.uliftIntegralCohomologyEquiv_naturality, hf, LinearEquiv.apply_symm_apply]

/-- Any class of `H₄(CPⁿ; ℤ)`, for `2 ≤ n`, has a nonzero multiple which is a multiple of a given
nonzero class, because `H₄(CPⁿ; ℤ)` is infinite cyclic. -/
private theorem exists_zsmul_eq_zsmul {n : ℕ} (hn : 2 ≤ n)
    {w : ((singularChains ℤ).obj (TopCat.of (ComplexProjectiveSpace n))).homology 4} (hw : w ≠ 0)
    (z : ((singularChains ℤ).obj (TopCat.of (ComplexProjectiveSpace n))).homology 4) :
    ∃ a c : ℤ, a ≠ 0 ∧ a • z = c • w := by
  let e : ((singularChains ℤ).obj (TopCat.of (ComplexProjectiveSpace n))).homology 4 ≃+ ℤ :=
    (ComplexProjectiveSpace.singularHomologyIso (ModuleCat.of ℤ ℤ) (i := 2)
      hn).toLinearEquiv.toAddEquiv
  refine ⟨e w, e z, (map_ne_zero_iff e e.injective).2 hw, e.injective ?_⟩
  rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- If the square of `φ` has the period of the cup square of `h` on one class of `H₄(CPⁿ; ℤ)`
where this is nonzero, it does on every class. -/
private theorem SquareAt.of_cup_ne_zero {n : ℕ} (hn : 2 ≤ n)
    {φ : closedForms 𝓘(ℝ, Fin n → ℂ) (ComplexProjectiveSpace n) 2}
    {h : H2 (ComplexProjectiveSpace n)}
    {w : ((singularChains ℤ).obj (TopCat.of (ComplexProjectiveSpace n))).homology 4}
    (hφ : SquareAt φ h w) (hw : cup h h w ≠ 0)
    (z : ((singularChains ℤ).obj (TopCat.of (ComplexProjectiveSpace n))).homology 4) :
    SquareAt φ h z := by
  obtain ⟨a, c, ha, hac⟩ := exists_zsmul_eq_zsmul hn (w := w) (fun h0 ↦ hw (by rw [h0, map_zero])) z
  rw [SquareAt] at hφ ⊢
  have h₁ := congrArg (closedFormHomologyPeriod (wedgeClosed φ φ)) hac
  have h₂ := congrArg (cup h h) hac
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, hφ] at h₁
  rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at h₂
  refine mul_left_cancel₀ (Int.cast_ne_zero.2 ha : (a : ℝ) ≠ 0) (h₁.trans ?_)
  exact_mod_cast h₂.symm

/-- The square of a closed two-form representing an integral class has the periods of the cup square
of the class. -/
private theorem Represents.squareAt [I.Boundaryless] {φ : closedForms I M 2} {u : H2 M}
    (hφ : Represents φ u) (z : ((singularChains ℤ).obj (TopCat.of M)).homology 4) :
    SquareAt φ u z := by
  obtain ⟨v, θ, w, hθ, hw, hsq⟩ := exists_represents_squareAt_torus
  -- Both classes are pulled back from the Hopf class `h` of one projective space.
  obtain ⟨n, ⟨f, hf⟩, ⟨g, hg⟩, hn⟩ :=
    ((eventually_exists_singularCohomologyMap_hopfClass_eq I u).and
      ((eventually_exists_singularCohomologyMap_hopfClass_eq
        ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓘(ℝ).prod 𝓘(ℝ))) v).and
        (eventually_ge_atTop 1))).exists
  obtain ⟨σ, hσ⟩ := exists_represents 𝓘(ℝ, Fin (n + 1) → ℂ) (hopfClass (n + 1))
  -- The test case gives the claim for `h` on `g_* w`, hence on all of `H₄(CPⁿ⁺¹; ℤ)`.
  subst hg
  have h₁ := (squareAt_mpullback_iff g.contMDiff σ _ w).1
    (((hσ.mpullback g.contMDiff).squareAt_iff hθ w).2 hsq)
  rw [cup_singularCohomologyMap] at hw
  -- Pull back along `f`.
  subst hf
  exact ((hσ.mpullback f.contMDiff).squareAt_iff hφ z).1
    ((squareAt_mpullback_iff f.contMDiff σ _ z).2 (h₁.of_cup_ne_zero (by omega) hw _))

/-- **The wedge product of closed two-forms represents the cup product.** Let `M` be a compact
smooth manifold and `u, v ∈ H²(M; ℤ)`. If the periods of the closed two-forms `φ` and `θ` are the
values of `u` and `v` on `H₂(M; ℤ)`, then the period of `φ ∧ θ` on every class `z ∈ H₄(M; ℤ)` is
`⟨u ⌣ v, z⟩`. -/
theorem closedFormHomologyPeriod_wedge_eq_singularCupPairing [I.Boundaryless]
    (φ θ : closedForms I M 2)
    (u v : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2)
    (hφ : ∀ z : ((singularChains ℤ).obj (TopCat.of M)).homology 2, closedFormHomologyPeriod φ z =
      (((TopCat.of M).singularKronecker ℤ 2 u).hom z : ℤ))
    (hθ : ∀ z : ((singularChains ℤ).obj (TopCat.of M)).homology 2, closedFormHomologyPeriod θ z =
      (((TopCat.of M).singularKronecker ℤ 2 v).hom z : ℤ))
    (z : ((singularChains ℤ).obj (TopCat.of M)).homology 4) :
    closedFormHomologyPeriod
        ⟨SmoothForm.wedge φ.val θ.val, SmoothForm.wedge_mem_closedForms φ.property θ.property⟩ z =
      ((TopCat.of M).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl z u v : ℤ) := by
  have hφ' : Represents φ u := AddMonoidHom.ext hφ
  have hθ' : Represents θ v := AddMonoidHom.ext hθ
  -- Polarize the statement for squares.
  have h := (hφ'.add hθ').squareAt z
  have h₁ := hφ'.squareAt z
  have h₂ := hθ'.squareAt z
  rw [SquareAt] at h h₁ h₂
  rw [wedgeClosed_add_left, wedgeClosed_add_right, wedgeClosed_add_right, wedgeClosed_comm θ φ,
    cup_add_left, cup_add_right, cup_add_right, cup_comm v u] at h
  simp only [closedFormHomologyPeriod_add, add_apply, h₁, h₂] at h
  push_cast at h
  rw [← cup_apply]
  linarith

/-- **The integral of a wedge product of closed two-forms is a cup pairing.** Let `M` be a closed
connected four-manifold oriented by `o`, and `u, v ∈ H²(M; ℤ)`. If the periods of the closed
two-forms `φ` and `θ` are the values of `u` and `v` on `H₂(M; ℤ)`, then
`∫_M φ ∧ θ = ⟨u ⌣ v, [M]⟩`. -/
theorem integralTopForm_wedge_eq_singularCupPairing [I.Boundaryless] [ConnectedSpace M]
    [ChartedSpace E M] (hE : finrank ℝ E = 3 + 1) (o : Manifold.Orientation I M (Fin 4))
    {φ θ : closedForms I M 2}
    {u v : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2}
    (hφ : ∀ z : ((singularChains ℤ).obj (TopCat.of M)).homology 2, closedFormHomologyPeriod φ z =
      (((TopCat.of M).singularKronecker ℤ 2 u).hom z : ℤ))
    (hθ : ∀ z : ((singularChains ℤ).obj (TopCat.of M)).homology 2, closedFormHomologyPeriod θ z =
      (((TopCat.of M).singularKronecker ℤ 2 v).hom z : ℤ)) :
    integralTopForm o (RoughForm.wedge (k := 2) (l := 2) φ.val.val θ.val.val) =
      ((TopCat.of M).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((o.toHomologicalOrientation hE).intFundamentalClass hE) u v : ℤ) := by
  rw [← SmoothForm.coe_wedge]
  exact (closedFormHomologyPeriod_intFundamentalClass_eq_integralTopForm hE o
    ⟨_, SmoothForm.wedge_mem_closedForms (k := 2) (l := 2) φ.property θ.property⟩).symm.trans
    (closedFormHomologyPeriod_wedge_eq_singularCupPairing φ θ u v hφ hθ _)

end Transfer

end TauCeti
