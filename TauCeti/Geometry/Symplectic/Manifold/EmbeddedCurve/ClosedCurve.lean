/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CanonicalClass
public import TauCeti.Geometry.Symplectic.Manifold.ExceptionalImage
import TauCeti.Analysis.Complex.RiemannSurface.FundamentalClass
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.CanonicalClass
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Coincidence
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Positivity

/-!
# Cycles of closed pseudoholomorphic curves and embedded curves

Let `X` be a closed four-manifold with an almost complex structure `J`, oriented by `J`, and let
`C` be an embedded `J`-holomorphic curve. This file compares `C` with an arbitrary closed curve, a
`J`-holomorphic map `g : S → X` from a compact connected Riemann surface, which may be constant,
singular or multiply covered, and then with a cycle `∑ m i • [u i]` of such curves.

* **Curves inside `C`.** If `g` is nonconstant and takes its values in the image of `C`, it is
  `C ∘ φ` for a finite holomorphic map `φ` to the parametrizing surface of `C`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.exists_finiteHolomorphicMap_comp_eq`). The
  **covering degree** of `g` over `C` (`TauCeti.EmbeddedPseudoholomorphicCurve.coveringDegree`) is
  the degree of `φ`, and `0` if there is no such `φ`. It is nonzero exactly when `g` and `C` have
  the same image (`TauCeti.EmbeddedPseudoholomorphicCurve.coveringDegree_ne_zero_iff`), and a curve
  inside `C`, constant or not, has class `coveringDegree • [C]`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.mapFundamentalClass_eq_coveringDegree_nsmul`). An
  embedded parametrization of the image of `C` has covering degree one
  (`TauCeti.EmbeddedPseudoholomorphicCurve.coveringDegree_toFun_eq_one`), and the covering degree
  over `C` depends only on the image of `C`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.coveringDegree_eq_of_range_eq`).
* **Curves not inside `C`** meet it nonnegatively, by positivity of intersections
  (`TauCeti.EmbeddedPseudoholomorphicCurve.`
  `ncard_preimage_range_le_intersectionForm_mapFundamentalClass`).
* **Cycles.** So a cycle in class `A`, in which the curves over `C` have total multiplicity
  `M = ∑ m i * coveringDegree (u i)`, satisfies `M ([C] · [C]) ≤ [C] · A`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.sum_mul_coveringDegree_mul_le`). If `[C] · A < 0`, then
  `C` is the image of some curve of the cycle
  (`TauCeti.EmbeddedPseudoholomorphicCurve.exists_range_eq_of_intersectionForm_sum_neg`), and only
  finitely many embedded images pair negatively with `A`
  (`TauCeti.SmoothAlmostComplexStructure.finite_setOf_intersectionForm_sum_neg`).
* **Exceptional spheres.** If `C` is exceptional, `[C] · [C] = -1`, so `M ≥ -[C] · A`; in
  particular `M ≥ 2` for some exceptional sphere if `A` is not a good class
  (`TauCeti.SmoothAlmostComplexStructure.exists_two_le_sum_mul_coveringDegree_of_not_isGoodClass`).
  Since the canonical class pairs to `-1` with every exceptional sphere, each of them is the image
  of a curve in every cycle in the canonical class
  (`TauCeti.SmoothAlmostComplexStructure.`
  `exists_range_eq_of_sum_eq_canonicalClass_of_mem_exceptionalImages`), so there are finitely many
  of them if there is such a cycle
  (`TauCeti.SmoothAlmostComplexStructure.finite_exceptionalImages_of_sum_eq_canonicalClass`).

The curves of a cycle are neither assumed to be embedded nor to have nonnegative index, nor to have
distinct images. For cycles of embedded images satisfying the numerical conditions of
`TauCeti.IsCanonicalCycle`, the last statements are
`TauCeti.SmoothAlmostComplexStructure.exists_eq_of_isCanonicalCycle_of_mem_exceptionalImages` and
`TauCeti.SmoothAlmostComplexStructure.finite_exceptionalImages_of_isCanonicalCycle`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.6 (positivity of intersections).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

open Set Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure
open RiemannSurface (FiniteHolomorphicMap degree_pos)

namespace EmbeddedPseudoholomorphicCurve

/-! ### Closed curves inside an embedded curve -/

section CoveringDegree

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  (C : EmbeddedPseudoholomorphicCurve J)
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

open Classical in
/-- The **covering degree** of a map `g : S → X` from a Riemann surface over an embedded
pseudoholomorphic curve `C : Σ → X`: the degree of the finite holomorphic map `φ : S → Σ` with
`g = C ∘ φ`, which is unique since `C` is injective, and `0` if there is no such `φ`. -/
noncomputable def coveringDegree (g : S → X) : ℕ :=
  if h : ∃ φ : FiniteHolomorphicMap S C.carrier, C.toFun ∘ φ = g then
    RiemannSurface.degree h.choose else 0

/-- The covering degree of `C ∘ φ` over `C` is the degree of `φ`. -/
@[simp]
theorem coveringDegree_comp (φ : FiniteHolomorphicMap S C.carrier) :
    C.coveringDegree (C.toFun ∘ φ) = RiemannSurface.degree φ := by
  have h : ∃ ψ : FiniteHolomorphicMap S C.carrier, C.toFun ∘ ψ = C.toFun ∘ φ := ⟨φ, rfl⟩
  rw [coveringDegree, dite_eq_left h, C.injective.comp_left h.choose_spec]

/-- The covering degree vanishes for a map which does not factor through `C`. -/
theorem coveringDegree_eq_zero_of_not {g : S → X}
    (h : ¬∃ φ : FiniteHolomorphicMap S C.carrier, C.toFun ∘ φ = g) : C.coveringDegree g = 0 :=
  dite_eq_right h

variable [IsManifold 𝓘(ℂ) ∞ S]

/-- One direction of `coveringDegree_eq_of_range_eq`: a finite holomorphic map to `C`, followed by
the biholomorphism from `C` to `D`, is a finite holomorphic map of the same degree. -/
private theorem coveringDegree_comp_of_range_eq [T2Space X] {C D : EmbeddedPseudoholomorphicCurve J}
    (h : range C.toFun = range D.toFun) (φ : FiniteHolomorphicMap S C.carrier) :
    D.coveringDegree (C.toFun ∘ φ) = RiemannSurface.degree φ := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ) 1 D.carrier := .of_le (n := ∞) (by simp)
  let e := C.reparam D h
  have he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
  have hpre (y : C.carrier) : (e ∘ φ) ⁻¹' {e y} = φ ⁻¹' {y} := by
    ext x
    simp
  let ψ : FiniteHolomorphicMap S D.carrier :=
    { toFun := e ∘ φ
      holomorphic := he.comp φ.holomorphic
      nonconstant := φ.nonconstant.imp fun _ ↦ .imp fun _ ↦ e.injective.ne
      finite_fiber := e.surjective.forall.2 fun y ↦ hpre y ▸ φ.finite_fiber y }
  have hψ : D.toFun ∘ ψ = C.toFun ∘ φ := funext fun x ↦ C.toFun_reparam D h (φ x)
  rw [← hψ, coveringDegree_comp, RiemannSurface.degree_def, RiemannSurface.degree_def,
    ← e.surjective.iSup_comp]
  refine iSup_congr fun y ↦ ?_
  rw [RiemannSurface.fiberMultiplicitySum_def, RiemannSurface.fiberMultiplicitySum_def]
  change ∑ᶠ x ∈ (e ∘ φ) ⁻¹' {e y}, RiemannSurface.localMultiplicity (e ∘ φ) x = _
  rw [hpre]
  refine finsum_mem_congr rfl fun x _ ↦ ?_
  rw [RiemannSurface.localMultiplicity_comp_of_eventually_mdifferentiableAt (.of_forall he)
    (.of_forall φ.holomorphic), e.localMultiplicity_eq_one (by simp), one_mul]

/-- **The covering degree depends only on the image of the embedded curve**: two embedded
pseudoholomorphic curves with the same image differ by a biholomorphism, which preserves degrees. -/
theorem coveringDegree_eq_of_range_eq [T2Space X] {C D : EmbeddedPseudoholomorphicCurve J}
    (h : range C.toFun = range D.toFun) (g : S → X) :
    C.coveringDegree g = D.coveringDegree g := by
  by_cases hC : ∃ φ : FiniteHolomorphicMap S C.carrier, C.toFun ∘ φ = g
  · obtain ⟨φ, rfl⟩ := hC
    rw [coveringDegree_comp, coveringDegree_comp_of_range_eq h]
  by_cases hD : ∃ φ : FiniteHolomorphicMap S D.carrier, D.toFun ∘ φ = g
  · obtain ⟨φ, rfl⟩ := hD
    rw [coveringDegree_comp, coveringDegree_comp_of_range_eq h.symm]
  rw [C.coveringDegree_eq_zero_of_not hC, D.coveringDegree_eq_zero_of_not hD]

variable [CompactSpace S] {g : S → X}

/-- **Closed curves inside an embedded curve are branched covers of it.** A nonconstant
pseudoholomorphic map from a compact connected Riemann surface with values in the image of an
embedded pseudoholomorphic curve `C` is `C ∘ φ` for a finite holomorphic map `φ`. -/
theorem exists_finiteHolomorphicMap_comp_eq [T2Space X] [PreconnectedSpace S]
    (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g) (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g)
    (hgC : range g ⊆ range C.toFun) (hne : ∃ x x', g x ≠ g x') :
    ∃ φ : FiniteHolomorphicMap S C.carrier, C.toFun ∘ φ = g := by
  -- `C` is a topological embedding, so `g` lifts to a continuous map through it.
  choose e he using fun x ↦ hgC (mem_range_self x)
  have hcomp : C.toFun ∘ e = g := funext he
  have hec : Continuous e :=
    C.isSmoothEmbedding.isEmbedding.continuous_iff.2 (hcomp ▸ hg.continuous)
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
  obtain ⟨x, x', hx⟩ := hne
  exact ⟨.ofMDifferentiable (C.mdifferentiable_of_toFun_comp_eq hg hJg hec hcomp)
    ⟨x, x', fun h ↦ hx (by rw [← he, ← he, h])⟩, by
      rwa [FiniteHolomorphicMap.coe_ofMDifferentiable]⟩

/-- **The covering degree detects the image.** For a pseudoholomorphic map `g` from a compact
connected Riemann surface, the covering degree of `g` over `C` is nonzero exactly when `g` and `C`
have the same image. -/
theorem coveringDegree_ne_zero_iff [T2Space X] [T2Space S] [PreconnectedSpace S]
    (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g) (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) :
    C.coveringDegree g ≠ 0 ↔ range g = range C.toFun := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨φ, rfl⟩ := not_not.1 (mt C.coveringDegree_eq_zero_of_not h)
    exact φ.surjective.range_comp C.toFun
  · -- The image of `C` is infinite, so `g` is not constant.
    have hne : (range g).Nontrivial := h ▸ C.isEmbeddedPseudoholomorphicImage.infinite.nontrivial
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨x', rfl⟩, hx⟩ := hne
    obtain ⟨φ, rfl⟩ := C.exists_finiteHolomorphicMap_comp_eq hg hJg h.subset ⟨x, x', hx⟩
    rw [coveringDegree_comp]
    exact (degree_pos φ).ne'

/-- **An embedded parametrization has covering degree one**: if the embedded curve `D` has the same
image as `C`, it is `C ∘ φ` for a biholomorphism `φ`. -/
@[simp]
theorem coveringDegree_toFun_eq_one [T2Space X] {D : EmbeddedPseudoholomorphicCurve J}
    (h : range D.toFun = range C.toFun) : C.coveringDegree D.toFun = 1 := by
  have : IsManifold 𝓘(ℂ) 1 D.carrier := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
  have := 𝓘(ℝ, ℂ).infinite_of_nontrivial (M := D.carrier)
  have hφ : C.toFun ∘ (D.reparam C h).toFiniteHolomorphicMap (by simp) = D.toFun :=
    funext fun x ↦ by simp
  rw [← hφ, coveringDegree_comp]
  simp

end CoveringDegree

section Class

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X] {J : SmoothAlmostComplexStructure I X}
  (C : EmbeddedPseudoholomorphicCurve J)
  {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [PreconnectedSpace S] {g : C(S, X)}

/-- **The class of a closed curve inside an embedded curve.** A pseudoholomorphic map `g` from a
compact connected Riemann surface with values in the image of `C` has class
`g_*[S] = d • [C]`, for the covering degree `d` of `g` over `C`. Both sides vanish if `g` is
constant. -/
theorem mapFundamentalClass_eq_coveringDegree_nsmul (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) (hgC : range g ⊆ range C.toFun) :
    (complexHomologicalOrientation S).mapFundamentalClass Complex.finrank_real_complex g =
      C.coveringDegree g • C.homologyClass := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
  by_cases hne : ∃ x x', g x ≠ g x'
  · obtain ⟨φ, hφ⟩ := C.exists_finiteHolomorphicMap_comp_eq hg hJg hgC hne
    have hg' : g = C.toContinuousMap.comp ⟨φ, φ.holomorphic.continuous⟩ :=
      ContinuousMap.ext fun x ↦ by
        rw [ContinuousMap.comp_apply, coe_toContinuousMap]
        exact (congrFun hφ x).symm
    rw [← hφ, coveringDegree_comp, homologyClass_def, hg',
      φ.mapFundamentalClass_complexHomologicalOrientation_comp, natCast_zsmul]
  · push Not at hne
    have h0 : C.coveringDegree g = 0 := C.coveringDegree_eq_zero_of_not fun ⟨φ, hφ⟩ ↦ by
      obtain ⟨x, x', hx⟩ := φ.nonconstant
      exact hx (C.injective ((congrFun hφ x).trans ((hne x x').trans (congrFun hφ x').symm)))
    rw [h0, zero_smul]
    -- `g` is constant; if `S` is empty, any point of `C` serves as its value.
    obtain ⟨p, hp⟩ : ∃ p, g = ContinuousMap.const S p := by
      rcases isEmpty_or_nonempty S with hS | ⟨⟨x⟩⟩
      · exact ⟨C.toFun (Classical.arbitrary _), ContinuousMap.ext hS.elim⟩
      · exact ⟨g x, ContinuousMap.ext fun x' ↦ hne x' x⟩
    rw [hp]
    exact HomologicalOrientation.mapFundamentalClass_const _ _ two_ne_zero _

end Class

/-! ### Intersection numbers of cycles with an embedded curve -/

section Cycle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  (hE : finrank ℝ E = 4) (C : EmbeddedPseudoholomorphicCurve J)

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

/-- **Intersection numbers of closed curves with an embedded curve.** A pseudoholomorphic map `g`
from a compact connected Riemann surface, of covering degree `d` over `C`, satisfies
`d ([C] · [C]) ≤ [C] · g_*[S]`: this is an equality if `g` takes its values in the image of `C`,
and otherwise `d = 0` and the right side is nonnegative by positivity of intersections. -/
theorem coveringDegree_mul_le_intersectionForm_mapFundamentalClass {S : Type} [TopologicalSpace S]
    [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [CompactSpace S] [PreconnectedSpace S]
    {g : C(S, X)} (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) :
    (C.coveringDegree g : ℤ) * BJ C.homologyClass C.homologyClass ≤
      BJ C.homologyClass
        ((complexHomologicalOrientation S).mapFundamentalClass Complex.finrank_real_complex g) := by
  by_cases hgC : range g ⊆ range C.toFun
  · rw [C.mapFundamentalClass_eq_coveringDegree_nsmul hg hJg hgC, map_nsmul, nsmul_eq_mul]
  · have h0 : C.coveringDegree g = 0 :=
      not_not.1 fun h ↦ hgC ((C.coveringDegree_ne_zero_iff hg hJg).1 h).subset
    rw [h0, Nat.cast_zero, zero_mul]
    exact (Nat.cast_nonneg _).trans
      (C.ncard_preimage_range_le_intersectionForm_mapFundamentalClass hE g hg hJg
        ((C.finite_preimage_range_or_range_subset_range hg hJg).resolve_right hgC))

variable {ι : Type*} [Fintype ι] {S : ι → Type} [∀ i, TopologicalSpace (S i)]
  [∀ i, T2Space (S i)] [∀ i, ChartedSpace ℂ (S i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (S i)]
  [∀ i, CompactSpace (S i)] [∀ i, PreconnectedSpace (S i)] {u : ∀ i, C(S i, X)} (m : ι → ℕ)

/-- **Intersection numbers of cycles with an embedded curve.** Let `∑ m i • [u i]` be a cycle of
closed pseudoholomorphic curves, and let `M = ∑ m i * d i` be the total multiplicity with which its
curves cover `C`, for their covering degrees `d i`. Then `M ([C] · [C]) ≤ [C] · ∑ m i • [u i]`. -/
theorem sum_mul_coveringDegree_mul_le (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i)) :
    ((∑ i, m i * C.coveringDegree (u i) : ℕ) : ℤ) * BJ C.homologyClass C.homologyClass ≤
      BJ C.homologyClass (∑ i, m i • (complexHomologicalOrientation (S i)).mapFundamentalClass
        Complex.finrank_real_complex (u i)) := by
  rw [map_sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [map_nsmul, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (C.coveringDegree_mul_le_intersectionForm_mapFundamentalClass hE (hu i) (hJu i))
    (Nat.cast_nonneg _)

/-- **A cycle meeting an embedded curve negatively contains it.** If a cycle `∑ m i • [u i]` of
closed pseudoholomorphic curves has negative intersection number with the embedded curve `C`, then
`C` is the image of one of the `u i` with `m i ≠ 0`. -/
theorem exists_range_eq_of_intersectionForm_sum_neg (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i))
    (hneg : BJ C.homologyClass (∑ i, m i •
      (complexHomologicalOrientation (S i)).mapFundamentalClass Complex.finrank_real_complex
        (u i)) < 0) :
    ∃ i, m i ≠ 0 ∧ range (u i) = range C.toFun := by
  have h := (C.sum_mul_coveringDegree_mul_le hE m hu hJu).trans_lt hneg
  have hM : ∑ i, m i * C.coveringDegree (u i) ≠ 0 := fun h0 ↦ by simp [h0] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
  exact ⟨i, left_ne_zero_of_mul hi,
    (C.coveringDegree_ne_zero_iff (hu i) (hJu i)).1 (right_ne_zero_of_mul hi)⟩

end Cycle

end EmbeddedPseudoholomorphicCurve

/-! ### Exceptional spheres in cycles of closed curves -/

namespace SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  (hE : finrank ℝ E = 4)

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

variable {ι : Type*} [Fintype ι] {S : ι → Type} [∀ i, TopologicalSpace (S i)]
  [∀ i, T2Space (S i)] [∀ i, ChartedSpace ℂ (S i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (S i)]
  [∀ i, CompactSpace (S i)] [∀ i, PreconnectedSpace (S i)] {u : ∀ i, C(S i, X)} {m : ι → ℕ}

/-- **Finiteness of the embedded images meeting a cycle negatively.** Only finitely many embedded
pseudoholomorphic images have negative intersection number with a given cycle of closed
pseudoholomorphic curves, since each of them is the image of one of its curves. -/
theorem finite_setOf_intersectionForm_sum_neg (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i)) :
    {T | BJ (embeddedCurveClass J T) (∑ i, m i •
      (complexHomologicalOrientation (S i)).mapFundamentalClass Complex.finrank_real_complex
        (u i)) < 0}.Finite := by
  refine (finite_range fun i ↦ range (u i)).subset fun T hT ↦ ?_
  have hT' : IsEmbeddedPseudoholomorphicImage J T :=
    isEmbeddedPseudoholomorphicImage_of_embeddedCurveClass_ne_zero fun h0 ↦ by
      simp [h0] at hT
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hT'
  rw [mem_ofPred_eq, embeddedCurveClass_range] at hT
  obtain ⟨i, -, hi⟩ := C.exists_range_eq_of_intersectionForm_sum_neg hE m hu hJu hT
  exact ⟨i, hi⟩

/-- **A cycle in a bad class covers an exceptional sphere at least twice.** If the class of a cycle
`∑ m i • [u i]` of closed pseudoholomorphic curves is not good, its curves cover some exceptional
sphere `C` with total multiplicity `∑ m i * d i` at least `2`, for their covering degrees `d i`
over `C`. -/
theorem exists_two_le_sum_mul_coveringDegree_of_not_isGoodClass
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i))
    (hbad : ¬IsGoodClass J BJ (∑ i, m i •
      (complexHomologicalOrientation (S i)).mapFundamentalClass Complex.finrank_real_complex
        (u i))) :
    ∃ C : EmbeddedPseudoholomorphicCurve J, range C.toFun ∈ exceptionalImages J BJ ∧
      2 ≤ ∑ i, m i * C.coveringDegree (u i) := by
  obtain ⟨T, hT, hlt⟩ := not_isGoodClass_iff.1 hbad
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1
    (isEmbeddedPseudoholomorphicImage_of_mem_exceptionalImages hT)
  refine ⟨C, hT, ?_⟩
  have h := C.sum_mul_coveringDegree_mul_le hE m hu hJu
  have hsq := apply_self_eq_neg_one_of_mem_exceptionalImages hT
  rw [embeddedCurveClass_range] at hsq hlt
  -- The intersection form is symmetric for the `ℤ`-module structure `AddCommGroup.toIntModule`.
  let := AddCommGroup.toIntModule (secondHomology X)
  rw [← (HomologicalOrientation.isSymm_intersectionForm _ hE rfl).eq] at hlt
  rw [hsq] at h
  omega

section CanonicalClass

variable (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- **Every exceptional sphere occurs in every cycle in the canonical class.** If a cycle
`∑ m i • [u i]` of closed pseudoholomorphic curves, possibly singular or multiply covered,
represents the canonical class of `J`, then every exceptional image is the image of one of the `u i`
with `m i ≠ 0`: otherwise it would pair nonnegatively with the canonical class, but the adjunction
formula gives `κ · [T] = -1`. -/
theorem exists_range_eq_of_sum_eq_canonicalClass_of_mem_exceptionalImages
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i))
    (hκ : ∑ i, m i • (complexHomologicalOrientation (S i)).mapFundamentalClass
      Complex.finrank_real_complex (u i) = J.canonicalClass G' hE)
    {T : Set X} (hT : T ∈ exceptionalImages J BJ) : ∃ i, m i ≠ 0 ∧ range (u i) = T := by
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1
    (isEmbeddedPseudoholomorphicImage_of_mem_exceptionalImages hT)
  have h := J.intersectionForm_canonicalClass_eq_neg_one_of_mem_exceptionalImages G' hE hT
  -- The intersection form is symmetric for the `ℤ`-module structure `AddCommGroup.toIntModule`.
  let := AddCommGroup.toIntModule (secondHomology X)
  rw [embeddedCurveClass_range, ← hκ,
    ← (HomologicalOrientation.isSymm_intersectionForm _ hE rfl).eq] at h
  refine C.exists_range_eq_of_intersectionForm_sum_neg hE m hu hJu ?_
  omega

/-- **Finiteness of the exceptional spheres.** If the canonical class of `J` is represented by a
cycle of closed pseudoholomorphic curves, there are finitely many exceptional images. -/
theorem finite_exceptionalImages_of_sum_eq_canonicalClass
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i))
    (hκ : ∑ i, m i • (complexHomologicalOrientation (S i)).mapFundamentalClass
      Complex.finrank_real_complex (u i) = J.canonicalClass G' hE) :
    (exceptionalImages J BJ).Finite :=
  (finite_range fun i ↦ range (u i)).subset fun _ hT ↦
    let ⟨i, _, hi⟩ :=
      exists_range_eq_of_sum_eq_canonicalClass_of_mem_exceptionalImages hE G' hu hJu hκ hT
    ⟨i, hi⟩

end CanonicalClass

end SmoothAlmostComplexStructure

end TauCeti
