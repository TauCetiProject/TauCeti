/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.ComassBound
public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap.Class
import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# Finitely many classes of prestable maps below an energy bound

Let `X` be a closed manifold, `σ` a closed two-form on `X`, and `p ↦ J p` a family of smooth
almost complex structures on `X`, all tamed by `σ`, over a compact parameter space `P`, whose
endomorphisms `J p x` vary continuously in `(p, x)`; a family continuous for the `C^∞` topology
has this property, by
`SmoothAlmostComplexStructure.continuous_totalSpace_toEndomorphism_of_continuous_frameTopology`.
This file proves Gromov's finiteness of the classes of prestable maps over the family: there is a
finite set of classes in `H₂(X; ℤ)` containing the class of every prestable `J p`-map
(`TauCeti.IsPrestableMap`) of energy at most `c`, for every `p ∈ P` and every nodal curve with
compact connected components (`TauCeti.exists_finset_forall_normalizationClass_mem`). The
components may be of any genus and multiply covered, and no stability is required. Families of
frozen structures over compact parameter spaces are those at which sphere bubbles attach in the
compactness theorems of Floer theory, so this is the finiteness of the classes that can bubble off
below a given energy.

**Classes of prestable maps are sums of curve classes.** The class of a prestable map is the sum
of the images of the fundamental classes of its components (`TauCeti.normalizationClass_eq_sum`).
A component on which the map is constant contributes `0`, and by
`TauCeti.isCurveClass_neg_mapFundamentalClass` a nonconstant component contributes minus a curve
class of `J p`, the sign comparing fundamental classes with integration. So minus the class of a
prestable map is a finite sum of curve classes
(`TauCeti.neg_normalizationClass_mem_closure_isCurveClass`).

**Energy and finiteness.** The energy of a prestable map is the sum of the symplectic areas of its
nonconstant components, the period of `σ` on that sum of curve classes, which is nonnegative. The
period of `σ` on the class itself is minus the energy, so the energy is its absolute value; the
bound is stated on `|⟨[σ], A⟩|`. The finiteness of the sums
of curve classes of the family below an area bound
(`TauCeti.finite_setOf_mem_closure_isCurveClass_closedFormHomologyPeriod_le`), which rests on a
comparison constant for `σ` uniform over the compact family, then gives the finite set of classes.

## Main results

* `TauCeti.neg_normalizationClass_mem_closure_isCurveClass`: minus the class of a prestable map is
  a finite sum of curve classes.
* `TauCeti.exists_finset_forall_normalizationClass_mem`: over a compact family of tamed
  structures, the classes of the prestable maps of energy at most `c` lie in one finite set.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985),
  307–347, §1.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), §4.4 and §5.1.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), §4.2.
-/

public section

noncomputable section

open Bundle CategoryTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open NodalGluing

variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X]

/-- **The class of a prestable map is a sum of curve classes, after one sign.** For every prestable
map `u` to `(X, J)` from a nodal curve with finitely many compact connected components, minus its
class, read with integer coefficients, is a finite sum of curve classes of `J`: one for each
component on which `u` is not constant. -/
theorem neg_normalizationClass_mem_closure_isCurveClass {J : SmoothAlmostComplexStructure I X}
    {ι Flag : Type} [Finite ι] {C : ι → Type} [∀ i, TopologicalSpace (C i)] [∀ i, T2Space (C i)]
    [∀ i, ChartedSpace ℂ (C i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [∀ i, CompactSpace (C i)]
    [∀ i, ConnectedSpace (C i)] {d : FlagPairData ι Flag C} {u : (Σ i, C i) → X}
    (hu : IsPrestableMap J d u) :
    (-(uliftIntHomologyIso (TopCat.of X) 2).hom.hom (normalizationClass ⟨u, hu.continuous⟩) :
      ((singularChains ℤ).obj (TopCat.of X)).homology 2) ∈
        AddSubmonoid.closure {A | J.IsCurveClass 𝓘(ℝ, ℂ) A} := by
  have := Fintype.ofFinite ι
  -- Read with integer coefficients in the type of the curve classes.
  let f : secondHomology X →+ ((singularChains ℤ).obj (TopCat.of X)).homology 2 :=
    (uliftIntHomologyIso (TopCat.of X) 2).hom.hom.toAddMonoidHom
  -- Each component contributes a curve class or `0`.
  have hcomp (i : ι) : -f ((complexHomologicalOrientation (C i)).mapFundamentalClass
      Complex.finrank_real_complex
        ((⟨u, hu.continuous⟩ : C((Σ i, C i), X)).comp ⟨Sigma.mk i, continuous_sigmaMk⟩)) ∈
          AddSubmonoid.closure {A | J.IsCurveClass 𝓘(ℝ, ℂ) A} := by
    by_cases hnc : ∃ c c', u ⟨i, c⟩ ≠ u ⟨i, c'⟩
    · exact AddSubmonoid.subset_closure
        (isCurveClass_neg_mapFundamentalClass (hu.contMDiff i) (hu.isPseudoholomorphic i) hnc)
    -- A component on which `u` is constant factors through a point, so its class vanishes.
    push Not at hnc
    obtain ⟨c₀⟩ := (inferInstance : Nonempty (C i))
    have hconst : (⟨u, hu.continuous⟩ : C((Σ i, C i), X)).comp ⟨Sigma.mk i, continuous_sigmaMk⟩ =
        ContinuousMap.const (C i) (u ⟨i, c₀⟩) :=
      ContinuousMap.ext fun c ↦ hnc c c₀
    have h0 : (complexHomologicalOrientation (C i)).mapFundamentalClass Complex.finrank_real_complex
        (ContinuousMap.const (C i) (u ⟨i, c₀⟩)) = 0 := by
      rw [HomologicalOrientation.mapFundamentalClass_def,
        singularHomologyFunctor_map_const_eq_zero _ _ two_ne_zero]
      rfl
    rw [hconst, h0, map_zero, neg_zero]
    exact zero_mem _
  have h := AddSubmonoid.sum_mem (AddSubmonoid.closure {A | J.IsCurveClass 𝓘(ℝ, ℂ) A})
    fun i (_ : i ∈ Finset.univ) ↦ hcomp i
  have hsum : -f (normalizationClass ⟨u, hu.continuous⟩) = ∑ i, -f
      ((complexHomologicalOrientation (C i)).mapFundamentalClass Complex.finrank_real_complex
        ((⟨u, hu.continuous⟩ : C((Σ i, C i), X)).comp ⟨Sigma.mk i, continuous_sigmaMk⟩)) := by
    rw [normalizationClass_eq_sum, map_sum, Finset.sum_neg_distrib]
  rw [← hsum] at h
  -- `f` is the integer-coefficient reading of the statement, up to the defeq of the two homology
  -- types.
  exact h

variable [CompactSpace X] [I.Boundaryless]

/-- **Gromov's finiteness of the classes of prestable maps over a compact family.** On a closed
manifold `X`, let `p ↦ J p` be a family of smooth almost complex structures over a compact
parameter space `P` whose endomorphisms `J p x` vary continuously in `(p, x)`, and let the closed
two-form `σ` tame every `J p`. For every `c` there is a finite set of classes containing the class
`A` of every prestable `J p`-map with `|⟨[σ], A⟩| ≤ c`, for every `p ∈ P` and every nodal curve with
finitely many compact connected components. Here `|⟨[σ], A⟩|` is the energy of the map, the sum of
the symplectic areas of its components. -/
theorem exists_finset_forall_normalizationClass_mem {P : Type*} [TopologicalSpace P]
    [CompactSpace P] {J : P → SmoothAlmostComplexStructure I X}
    (hJ : Continuous fun q : P × X ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 ((J q.1).toEndomorphism q.2))
    {σ : closedForms I X 2} (hσ : ∀ p, SmoothTwoForm.Tames σ.val (J p)) (c : ℝ) :
    ∃ F : Finset (secondHomology X), ∀ (p : P) {ι Flag : Type} [Finite ι] {C : ι → Type}
      [∀ i, TopologicalSpace (C i)] [∀ i, T2Space (C i)] [∀ i, ChartedSpace ℂ (C i)]
      [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] [∀ i, CompactSpace (C i)] [∀ i, ConnectedSpace (C i)]
      {d : FlagPairData ι Flag C} {u : (Σ i, C i) → X} (hu : IsPrestableMap (J p) d u),
      |closedFormHomologyPeriod σ ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom
        (normalizationClass ⟨u, hu.continuous⟩))| ≤ c →
      normalizationClass ⟨u, hu.continuous⟩ ∈ F := by
  -- Read with integer coefficients in the type of the curve classes.
  let f : secondHomology X →+ ((singularChains ℤ).obj (TopCat.of X)).homology 2 :=
    (uliftIntHomologyIso (TopCat.of X) 2).hom.hom.toAddMonoidHom
  -- `A ↦ -f A` is injective, since `f` is an isomorphism.
  have hinj : Function.Injective fun A ↦ -f A := fun A B h ↦
    (ConcreteCategory.injective_of_mono_of_preservesPullback
      (uliftIntHomologyIso (TopCat.of X) 2).hom) (neg_injective h)
  have hfin := (finite_setOf_mem_closure_isCurveClass_closedFormHomologyPeriod_le 𝓘(ℝ, ℂ) hJ hσ
    c).preimage hinj.injOn
  refine ⟨hfin.toFinset, fun p {ι Flag} _ {C} _ _ _ _ _ _ {d u} hu hc ↦ ?_⟩
  have hB : -f (normalizationClass ⟨u, hu.continuous⟩) ∈
      AddSubmonoid.closure {A | ∃ p, (J p).IsCurveClass 𝓘(ℝ, ℂ) A} :=
    AddSubmonoid.closure_mono (t := {A | ∃ p, (J p).IsCurveClass 𝓘(ℝ, ℂ) A})
      (fun A hA ↦ ⟨p, hA⟩) (neg_normalizationClass_mem_closure_isCurveClass hu)
  refine (Set.Finite.mem_toFinset _).2 ⟨hB, ?_⟩
  -- The period of `σ` on `-f A` is nonnegative and has absolute value `|⟨[σ], f A⟩|`.
  have hnn := closedFormHomologyPeriod_nonneg_of_mem_closure_isCurveClass _ hσ hB
  have hc' : |closedFormHomologyPeriod σ (f (normalizationClass ⟨u, hu.continuous⟩))| ≤ c := hc
  rwa [← abs_of_nonneg hnn, map_neg, abs_neg]

end TauCeti
