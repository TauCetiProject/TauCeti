/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.DualGraph
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap.Finite
public import TauCeti.RingTheory.NovikovSeries.Basic

/-!
# Effective classes of stable maps and their areas

Let `X` be a manifold with a smooth almost complex structure `J`. A **stable map of type
`(g, n)`** is a prestable map `u` (`TauCeti.IsPrestableMap`) from a connected nodal curve with
compact connected normalization components `C i`, of arithmetic genus `g`, carrying `n` ordered
marks, whose automorphism group is finite: only finitely many automorphisms of the marked curve
intertwine `u` (`TauCeti.NodalGluing.AuxiliaryAut.isotropy`). The arithmetic genus is that of the
dual graph of the curve (`TauCeti.NodalGluing.dualGraph`) with the vertices labelled by the genera
`TauCeti.surfaceGenus (C i)` of the components, so that it is `∑ᵢ gᵢ + #nodes - #components + 1`.
The **effective set** `TauCeti.effectiveClasses J g n ⊆ H₂(X; ℤ)` consists of the classes
`TauCeti.normalizationClass u` of stable maps of type `(g, n)`, with `0` adjoined. These are the
classes in which the Gromov–Witten moduli spaces of type `(g, n)` can be nonempty, and so the
exponents of the Novikov variables weighting the Gromov–Witten invariants.

For a closed two-form `σ` the **area homomorphism** `TauCeti.areaHom σ : H₂(X; ℤ) → ℝ` takes a
class to the integral of `σ` over it, for the fundamental classes of complex curves with their
complex orientation: on the class `u_*[C]` of a smooth map from a compact connected Riemann surface
it is `∫_C u^* σ`. In Tau Ceti's conventions this is minus the period
`TauCeti.closedFormHomologyPeriod σ` of the de Rham class of `σ`, because that period is minus
the integral on the complex fundamental class
(`TauCeti.closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm`);
the same sign appears in `TauCeti.SmoothMappingTorus.suspensionAreaHom`. Its image need not be
discrete.

If `σ` tames `J`, then:

* **Positivity of area.** A nonconstant `J`-holomorphic map from a compact connected Riemann
  surface has positive area (`TauCeti.areaHom_mapFundamentalClass_pos`), by the pointwise
  positivity of `σ(v, J v)`. Hence the class of a prestable map has nonnegative area, and positive
  area exactly when the map is nonconstant on some component
  (`TauCeti.areaHom_normalizationClass_pos_iff`); in particular a prestable map of area zero is
  constant on every component and has class `0`. So every effective class other than `0` has
  positive area (`TauCeti.areaHom_pos_of_mem_effectiveClasses`).
* **Torsion.** A nonzero torsion class has area `0`, so it lies in no effective set
  (`TauCeti.eq_zero_of_mem_effectiveClasses_of_zsmul_eq_zero`), although it lies in the kernel of
  the area homomorphism.
* **Finiteness.** For a family `p ↦ J p` over a compact parameter space, continuous in `(p, x)`
  and tamed by `σ` on a closed manifold `X`, only finitely many classes of area at most `c` are
  effective for some `J p`, in some type `(g, n)`
  (`TauCeti.finite_setOf_exists_mem_effectiveClasses_areaHom_le`). This is Gromov's finiteness
  `TauCeti.exists_finset_forall_normalizationClass_mem`, read on effective sets; no discreteness of
  the area image is used. Consequently a coefficient function supported on these classes is a
  Novikov series for the area homomorphism (`TauCeti.NovikovSeries.ofEffectiveClasses`).

## Main definitions

* `TauCeti.effectiveClasses J g n`: the classes of stable maps of type `(g, n)`, with `0`
  adjoined.
* `TauCeti.areaHom σ`: the area homomorphism of a closed two-form on `H₂(X; ℤ)`.
* `TauCeti.NovikovSeries.ofEffectiveClasses`: a coefficient function supported on effective
  classes, as a Novikov series for the area homomorphism.

## Main results

* `TauCeti.areaHom_mapFundamentalClass_pos`: nonconstant pseudoholomorphic curves have positive
  area.
* `TauCeti.areaHom_normalizationClass_pos_iff`: a prestable map has positive area exactly when it
  is not constant on every component.
* `TauCeti.areaHom_pos_of_mem_effectiveClasses`: nonzero effective classes have positive area.
* `TauCeti.eq_zero_of_mem_effectiveClasses_of_zsmul_eq_zero`: torsion classes are not effective,
  except `0`.
* `TauCeti.finite_setOf_exists_mem_effectiveClasses_areaHom_le`: finitely many effective classes
  of a compact family lie below every area bound.

## References

* M. Kontsevich and Yu. Manin, *Gromov–Witten classes, quantum cohomology, and enumerative
  geometry*, Comm. Math. Phys. 164 (1994), 525–562, §2.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Lemma 2.2.1 (energy and area), §5.1 (stable maps and their classes) and
  Chapter 11 (the Novikov ring of effective classes).
* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, §9.2.
-/

public section

noncomputable section

open Bundle CategoryTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open NodalGluing

variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-! ### The effective set -/

variable (J : SmoothAlmostComplexStructure I X) (g n : ℕ) in
/-- The **effective set** `Eff(g, n, J) ⊆ H₂(X; ℤ)`: the classes of the stable maps of type
`(g, n)` to `(X, J)`, with `0` adjoined. A stable map of type `(g, n)` is a prestable map `u`
(`TauCeti.IsPrestableMap`) from a connected nodal curve, presented by flag-pair data `d` on
finitely many compact connected Riemann surfaces `C i` with finitely many nodes, with `n` ordered
marks `m` and no auxiliary marks, whose dual graph with the component genera
`TauCeti.surfaceGenus (C i)` has arithmetic genus `g`, and whose isotropy group, the automorphisms
of the marked curve intertwining `u`, is finite. Its class is `TauCeti.normalizationClass u`. -/
def effectiveClasses : Set (secondHomology X) :=
  insert 0 {A | ∃ (ι Flag : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype Flag)
    (_ : DecidableEq Flag) (C : ι → Type) (_ : ∀ i, TopologicalSpace (C i))
    (_ : ∀ i, T2Space (C i)) (_ : ∀ i, ChartedSpace ℂ (C i)) (_ : ∀ i, IsManifold 𝓘(ℂ) ∞ (C i))
    (_ : ∀ i, CompactSpace (C i)) (_ : ∀ i, ConnectedSpace (C i)) (d : FlagPairData ι Flag C)
    (_ : ConnectedSpace (GluedCurve d)) (m : Marking d (Fin n ⊕ Empty)) (u : (Σ i, C i) → X)
    (hu : IsPrestableMap J d u),
    (dualGraph (fun i ↦ surfaceGenus (C i)) m).arithmeticGenus = g ∧
      Finite (AuxiliaryAut.isotropy 𝓘(ℂ) ∞ m u) ∧ normalizationClass ⟨u, hu.continuous⟩ = A}

variable {J : SmoothAlmostComplexStructure I X} {g n : ℕ} {A : secondHomology X}

/-- A class is effective exactly when it is `0` or the class of a stable map of type `(g, n)`. -/
theorem mem_effectiveClasses_iff :
    A ∈ effectiveClasses J g n ↔ A = 0 ∨
      ∃ (ι Flag : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype Flag)
        (_ : DecidableEq Flag) (C : ι → Type) (_ : ∀ i, TopologicalSpace (C i))
        (_ : ∀ i, T2Space (C i)) (_ : ∀ i, ChartedSpace ℂ (C i))
        (_ : ∀ i, IsManifold 𝓘(ℂ) ∞ (C i)) (_ : ∀ i, CompactSpace (C i))
        (_ : ∀ i, ConnectedSpace (C i)) (d : FlagPairData ι Flag C)
        (_ : ConnectedSpace (GluedCurve d)) (m : Marking d (Fin n ⊕ Empty)) (u : (Σ i, C i) → X)
        (hu : IsPrestableMap J d u),
        (dualGraph (fun i ↦ surfaceGenus (C i)) m).arithmeticGenus = g ∧
          Finite (AuxiliaryAut.isotropy 𝓘(ℂ) ∞ m u) ∧ normalizationClass ⟨u, hu.continuous⟩ = A :=
  Set.mem_insert_iff

variable (J g n) in
/-- `0` is effective in every type `(g, n)`, by definition. -/
@[simp]
theorem zero_mem_effectiveClasses : (0 : secondHomology X) ∈ effectiveClasses J g n :=
  Set.mem_insert _ _

/-- **The class of a stable map is effective.** The class of a prestable map from a connected
marked nodal curve of arithmetic genus `g` with `n` ordered marks, with finite isotropy group, lies
in the effective set of type `(g, n)`. -/
theorem normalizationClass_mem_effectiveClasses {ι Flag : Type} [Fintype ι] [DecidableEq ι]
    [Fintype Flag] [DecidableEq Flag] {C : ι → Type} [∀ i, TopologicalSpace (C i)]
    [∀ i, T2Space (C i)] [∀ i, ChartedSpace ℂ (C i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)]
    [∀ i, CompactSpace (C i)] [∀ i, ConnectedSpace (C i)] {d : FlagPairData ι Flag C}
    [ConnectedSpace (GluedCurve d)] {m : Marking d (Fin n ⊕ Empty)} {u : (Σ i, C i) → X}
    (hu : IsPrestableMap J d u)
    (hg : (dualGraph (fun i ↦ surfaceGenus (C i)) m).arithmeticGenus = g)
    (hfin : Finite (AuxiliaryAut.isotropy 𝓘(ℂ) ∞ m u)) :
    normalizationClass ⟨u, hu.continuous⟩ ∈ effectiveClasses J g n :=
  Set.mem_insert_of_mem _ ⟨ι, Flag, _, _, _, _, C, _, _, _, _, _, _, d, _, m, u, hu, hg, hfin, rfl⟩

/-- The class of a component on which a map is constant vanishes. -/
private theorem mapFundamentalClass_comp_sigmaMk_eq_zero {ι : Type} {C : ι → Type}
    [∀ i, TopologicalSpace (C i)] [∀ i, T2Space (C i)] [∀ i, ChartedSpace ℂ (C i)]
    [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [∀ i, CompactSpace (C i)] [∀ i, ConnectedSpace (C i)]
    {v : C((Σ i, C i), X)} {i : ι} (hv : ∀ z z' : C i, v ⟨i, z⟩ = v ⟨i, z'⟩) :
    (complexHomologicalOrientation (C i)).mapFundamentalClass Complex.finrank_real_complex
      (v.comp ⟨Sigma.mk i, continuous_sigmaMk⟩) = 0 := by
  obtain ⟨z₀⟩ := (inferInstance : Nonempty (C i))
  have hconst : v.comp ⟨Sigma.mk i, continuous_sigmaMk⟩ = ContinuousMap.const (C i) (v ⟨i, z₀⟩) :=
    ContinuousMap.ext fun z ↦ hv z z₀
  rw [hconst, HomologicalOrientation.mapFundamentalClass_const _ _ two_ne_zero]

/-! ### The area homomorphism -/

variable [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X]

/-- The **area homomorphism** of a closed two-form `σ` on `H₂(X; ℤ)`, read with integer
coefficients: minus the period `⟨[σ], A⟩` of `σ`. The sign makes it the integral of `σ` over the
fundamental classes of complex curves, `areaHom σ (u_*[C]) = ∫_C u^* σ`, since Tau Ceti's period of
a closed form on the complex fundamental class is minus that integral
(`TauCeti.closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm`).
-/
def areaHom (σ : closedForms I X 2) : secondHomology X →+ ℝ :=
  -((closedFormHomologyPeriod σ).comp (uliftIntHomologyIso (TopCat.of X) 2).hom.hom.toAddMonoidHom)

/-- The area of a class is minus the period of `σ` on the class read with coefficients `ℤ`. -/
theorem areaHom_apply (σ : closedForms I X 2) (A : secondHomology X) :
    areaHom σ A = -closedFormHomologyPeriod σ ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom A) :=
  (rfl)

variable {σ : closedForms I X 2}

open SmoothAlmostComplexStructure in
/-- **Nonconstant pseudoholomorphic curves have positive area.** If the closed two-form `σ` tames
`J`, then for every nonconstant smooth `J`-holomorphic map `u` from a compact connected Riemann
surface `C`, the area of the class `u_*[C]` of the complex orientation is positive. -/
theorem areaHom_mapFundamentalClass_pos (hσ : SmoothTwoForm.Tames σ.val J) {C : Type}
    [TopologicalSpace C] [T2Space C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C] [CompactSpace C]
    [ConnectedSpace C] {u : C → X} (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hhol : IsPseudoholomorphic (ofComplexManifold ℂ C) J u) (hnc : ∃ c c', u c ≠ u c') :
    0 < areaHom σ ((complexHomologicalOrientation C).mapFundamentalClass
      Complex.finrank_real_complex ⟨u, hu.continuous⟩) := by
  have h := (isCurveClass_neg_mapFundamentalClass hu hhol hnc).closedFormHomologyPeriod_pos hσ
  -- The curve class is minus the class of `u`, and the period of `σ` on it is the area.
  rw [areaHom_apply]
  exact h.trans_eq (map_neg (closedFormHomologyPeriod σ) _)

section Prestable

variable {ι Flag : Type} {C : ι → Type} [∀ i, TopologicalSpace (C i)]
  [∀ i, T2Space (C i)] [∀ i, ChartedSpace ℂ (C i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)]
  [∀ i, CompactSpace (C i)] [∀ i, ConnectedSpace (C i)] {d : FlagPairData ι Flag C}
  {u : (Σ i, C i) → X}

/-- Every component of a prestable map has nonnegative area. -/
private theorem areaHom_mapFundamentalClass_comp_sigmaMk_nonneg
    (hσ : SmoothTwoForm.Tames σ.val J) (hu : IsPrestableMap J d u) (i : ι) :
    0 ≤ areaHom σ ((complexHomologicalOrientation (C i)).mapFundamentalClass
      Complex.finrank_real_complex
        ((⟨u, hu.continuous⟩ : C((Σ i, C i), X)).comp ⟨Sigma.mk i, continuous_sigmaMk⟩)) := by
  by_cases hnc : ∃ z z', u ⟨i, z⟩ ≠ u ⟨i, z'⟩
  · exact (areaHom_mapFundamentalClass_pos hσ (hu.contMDiff i) (hu.isPseudoholomorphic i) hnc).le
  push Not at hnc
  rw [mapFundamentalClass_comp_sigmaMk_eq_zero hnc, map_zero]

/-- **Prestable maps have nonnegative area.** If `σ` tames `J`, the class of a prestable map from a
nodal curve with finitely many compact connected components has nonnegative area. -/
theorem areaHom_normalizationClass_nonneg [Finite ι] (hσ : SmoothTwoForm.Tames σ.val J)
    (hu : IsPrestableMap J d u) :
    0 ≤ areaHom σ (normalizationClass ⟨u, hu.continuous⟩) := by
  have := Fintype.ofFinite ι
  rw [normalizationClass_eq_sum, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ areaHom_mapFundamentalClass_comp_sigmaMk_nonneg hσ hu i

/-- **A prestable map has positive area exactly when it is not constant on every component.** If
`σ` tames `J`, the class of a prestable map `u` from a nodal curve with finitely many compact
connected components has positive area exactly when `u` is nonconstant on some component. -/
theorem areaHom_normalizationClass_pos_iff [Finite ι] (hσ : SmoothTwoForm.Tames σ.val J)
    (hu : IsPrestableMap J d u) :
    0 < areaHom σ (normalizationClass ⟨u, hu.continuous⟩) ↔
      ∃ i, ∃ z z' : C i, u ⟨i, z⟩ ≠ u ⟨i, z'⟩ := by
  have := Fintype.ofFinite ι
  rw [normalizationClass_eq_sum, map_sum]
  refine ⟨fun hpos ↦ ?_, fun ⟨i, hnc⟩ ↦ Finset.sum_pos'
    (fun j _ ↦ areaHom_mapFundamentalClass_comp_sigmaMk_nonneg hσ hu j) ⟨i, Finset.mem_univ i,
      areaHom_mapFundamentalClass_pos hσ (hu.contMDiff i) (hu.isPseudoholomorphic i) hnc⟩⟩
  by_contra! hconst
  refine hpos.ne' (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [mapFundamentalClass_comp_sigmaMk_eq_zero (hconst i), map_zero]

/-- **A prestable map of nonzero class has positive area.** If `σ` tames `J` and the class of a
prestable map from a nodal curve with finitely many compact connected components is not `0`, then
its area is positive. -/
theorem areaHom_normalizationClass_pos [Finite ι] (hσ : SmoothTwoForm.Tames σ.val J)
    (hu : IsPrestableMap J d u) (h : normalizationClass ⟨u, hu.continuous⟩ ≠ 0) :
    0 < areaHom σ (normalizationClass ⟨u, hu.continuous⟩) := by
  refine (areaHom_normalizationClass_pos_iff hσ hu).2 ?_
  by_contra! hconst
  refine h ?_
  have := Fintype.ofFinite ι
  rw [normalizationClass_eq_sum]
  exact Finset.sum_eq_zero fun i _ ↦ mapFundamentalClass_comp_sigmaMk_eq_zero (hconst i)

end Prestable

/-! ### Areas of effective classes -/

/-- **Effective classes have nonnegative area** for every closed two-form taming `J`. -/
theorem areaHom_nonneg_of_mem_effectiveClasses (hσ : SmoothTwoForm.Tames σ.val J)
    (hA : A ∈ effectiveClasses J g n) : 0 ≤ areaHom σ A := by
  obtain rfl | ⟨ι, Flag, _, _, _, _, C, _, _, _, _, _, _, d, _, m, u, hu, -, -, rfl⟩ := hA
  · rw [map_zero]
  · exact areaHom_normalizationClass_nonneg hσ hu

/-- **Nonzero effective classes have positive area.** If the closed two-form `σ` tames `J`, an
effective class of type `(g, n)` has positive area exactly when it is not `0`. -/
theorem areaHom_pos_iff_of_mem_effectiveClasses (hσ : SmoothTwoForm.Tames σ.val J)
    (hA : A ∈ effectiveClasses J g n) : 0 < areaHom σ A ↔ A ≠ 0 := by
  refine ⟨fun hpos h0 ↦ by rw [h0, map_zero] at hpos; exact lt_irrefl _ hpos, fun h0 ↦ ?_⟩
  obtain rfl | ⟨ι, Flag, _, _, _, _, C, _, _, _, _, _, _, d, _, m, u, hu, -, -, rfl⟩ := hA
  · exact absurd rfl h0
  · exact areaHom_normalizationClass_pos hσ hu h0

/-- **Torsion classes are not effective.** If some closed two-form tames `J`, a torsion class
`k • A = 0`, `k ≠ 0`, is effective only when `A = 0`: it has area `0`, while nonzero effective
classes have positive area. -/
theorem eq_zero_of_mem_effectiveClasses_of_zsmul_eq_zero (hσ : SmoothTwoForm.Tames σ.val J)
    (hA : A ∈ effectiveClasses J g n) {k : ℤ} (hk : k ≠ 0) (h : k • A = 0) : A = 0 := by
  have h' := congrArg (areaHom σ) h
  rw [map_zsmul, map_zero] at h'
  by_contra h0
  exact ((areaHom_pos_iff_of_mem_effectiveClasses hσ hA).2 h0).ne'
    ((smul_eq_zero.mp h').resolve_left hk)

/-! ### Finitely many effective classes below an area bound -/

section Family

variable [CompactSpace X] [I.Boundaryless] {P : Type*} [TopologicalSpace P] [CompactSpace P]

/-- **Finitely many effective classes below an area bound.** On a closed manifold `X`, let
`p ↦ J p` be a family of smooth almost complex structures over a compact parameter space whose
endomorphisms `J p x` vary continuously in `(p, x)`, and let the closed two-form `σ` tame every
`J p`. For every `c`, only finitely many classes of area at most `c` are effective for some `J p`,
in some type `(g, n)`. -/
theorem finite_setOf_exists_mem_effectiveClasses_areaHom_le
    {J : P → SmoothAlmostComplexStructure I X}
    (hJ : Continuous fun q : P × X ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 ((J q.1).toEndomorphism q.2))
    (hσ : ∀ p, SmoothTwoForm.Tames σ.val (J p)) (c : ℝ) :
    {A | (∃ g n p, A ∈ effectiveClasses (J p) g n) ∧ areaHom σ A ≤ c}.Finite := by
  obtain ⟨F, hF⟩ := exists_finset_forall_normalizationClass_mem hJ hσ c
  refine (F.finite_toSet.insert 0).subset fun A ⟨⟨g, n, p, hA⟩, hc⟩ ↦ ?_
  obtain rfl | ⟨ι, Flag, _, _, _, _, C, _, _, _, _, _, _, d, _, m, u, hu, -, -, rfl⟩ := hA
  · exact Set.mem_insert _ _
  refine Set.mem_insert_of_mem _ (hF p hu ?_)
  -- The period is minus the area, which is nonnegative and at most `c`.
  have hnn := areaHom_normalizationClass_nonneg (hσ p) hu
  rw [areaHom_apply] at hnn hc
  rw [abs_le]
  constructor <;> linarith

/-- **Coefficients supported on effective classes form a Novikov series.** Under the hypotheses of
`TauCeti.finite_setOf_exists_mem_effectiveClasses_areaHom_le`, a coefficient function on
`H₂(X; ℤ)` whose nonzero coefficients sit at classes effective for some `J p` has only finitely
many nonzero coefficients below every area cutoff, so it is a Novikov series for the area
homomorphism of `σ`. -/
def NovikovSeries.ofEffectiveClasses {J : P → SmoothAlmostComplexStructure I X}
    (hJ : Continuous fun q : P × X ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 ((J q.1).toEndomorphism q.2))
    (hσ : ∀ p, SmoothTwoForm.Tames σ.val (J p)) {R : Type*} [Zero R] (a : secondHomology X → R)
    (ha : ∀ A, a A ≠ 0 → ∃ g n p, A ∈ effectiveClasses (J p) g n) :
    NovikovSeries R (secondHomology X) (areaHom σ) where
  coeff := a
  finite_lt c := (finite_setOf_exists_mem_effectiveClasses_areaHom_le hJ hσ c).subset
    fun A ⟨hA, hlt⟩ ↦ ⟨ha A hA, hlt.le⟩

/-- The coefficients of `TauCeti.NovikovSeries.ofEffectiveClasses hJ hσ a ha` are `a`. -/
@[simp]
theorem NovikovSeries.coeff_ofEffectiveClasses {J : P → SmoothAlmostComplexStructure I X}
    (hJ : Continuous fun q : P × X ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 ((J q.1).toEndomorphism q.2))
    (hσ : ∀ p, SmoothTwoForm.Tames σ.val (J p)) {R : Type*} [Zero R] (a : secondHomology X → R)
    (ha : ∀ A, a A ≠ 0 → ∃ g n p, A ∈ effectiveClasses (J p) g n) :
    (NovikovSeries.ofEffectiveClasses hJ hσ a ha).coeff = a :=
  (rfl)

end Family

end TauCeti
