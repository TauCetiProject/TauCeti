/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.AlgebraicTopology.Cohomology.LocalEvaluation
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Normal.ThomClass
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Coincidence
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Positivity
import TauCeti.Topology.VectorBundle.Thom.IntersectionPairing

/-!
# Intersection multiplicities with an embedded pseudoholomorphic curve

Let `C` be an embedded `J`-holomorphic curve in an almost complex four-manifold `X`, and let
`g : S → X` be a map from a Riemann surface. The **intersection multiplicity** of `g` with `C` at
`z ∈ S` (`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionMultiplicity`) is the local evaluation
along `g` at `z` of the relative Thom class of `C`. It is `0` unless `z` is an isolated point of
`g⁻¹(C)`. For a `J`-holomorphic `g` it is a positive integer at every isolated point of `g⁻¹(C)`,
and it is `1` exactly when `g` is transverse to `C` there
(`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionMultiplicity_eq_one_iff`). So the points at
which `g` meets `C` without being transverse to it, its **non-transverse points** on `C`
(`TauCeti.EmbeddedPseudoholomorphicCurve.nonTransverseSet`), have multiplicity at least `2` when
they are isolated in `g⁻¹(C)`
(`TauCeti.EmbeddedPseudoholomorphicCurve.two_le_intersectionMultiplicity_iff`). They comprise the
tangencies of `g` with `C` and the critical points of `g` lying on `C`.

If `X` and `S` are compact and `g⁻¹(C)` is finite, the multiplicities add up to the intersection
number `[C] · g_*[S]`, for the orientation of `X` by `J` (`TauCeti.EmbeddedPseudoholomorphicCurve.`
`intersectionForm_mapFundamentalClass_eq_sum_intersectionMultiplicity`); for an arbitrary
orientation of `X` and a `J`-holomorphic `g` they add up to `|[C] · g_*[S]|`. So the number of
points of `g⁻¹(C)` plus the number of non-transverse points is at most `|[C] · g_*[S]|`, and the
number of points of `g⁻¹(C)` is equal to `|[C] · g_*[S]|` exactly when there are no non-transverse
points. In particular
a curve with `|[C] · g_*[S]| = 1` meets `C` exactly once, and transversely, as opposite leaves of
the two rulings of a product of two spheres do.

## Main definitions

* `TauCeti.EmbeddedPseudoholomorphicCurve.intersectionMultiplicity`: the intersection multiplicity
  of a map from a Riemann surface with an embedded curve at a point.
* `TauCeti.EmbeddedPseudoholomorphicCurve.nonTransverseSet`: the points at which a map from a
  Riemann surface meets an embedded curve without being transverse to it.

## Main results

In the namespace `TauCeti.EmbeddedPseudoholomorphicCurve`:

* `intersectionMultiplicity_pos_iff`: positivity of the multiplicity of a pseudoholomorphic map at
  the isolated points of `g⁻¹(C)`.
* `intersectionMultiplicity_eq_one_iff`: the multiplicity at an isolated point of `g⁻¹(C)` is `1`
  exactly at a transverse intersection.
* `intersectionForm_mapFundamentalClass_eq_sum_intersectionMultiplicity`,
  `abs_intersectionForm_mapFundamentalClass_eq_sum_intersectionMultiplicity`: the multiplicities add
  up to the intersection number.
* `ncard_preimage_range_add_ncard_nonTransverseSet_le_abs_intersectionForm_mapFundamentalClass`:
  non-transverse points count at least twice.
* `ncard_preimage_range_eq_abs_intersectionForm_mapFundamentalClass_iff`: the intersection number
  counts the intersection points exactly when all of them are transverse.
* `existsUnique_mem_range_of_abs_intersectionForm_mapFundamentalClass_eq_one`,
  `nonTransverseSet_eq_empty_of_abs_intersectionForm_mapFundamentalClass_le_one`: a curve of
  intersection number `±1` with `C` meets it exactly once, transversely.
* `existsUnique_mem_range_inter_range_of_abs_intersectionForm_homologyClass_eq_one`,
  `isCompl_range_mfderiv_of_abs_intersectionForm_homologyClass_le_one`: the same for two embedded
  curves with distinct images.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.6 and Appendix E.2 (positivity of
  intersections).
* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985), 307–347,
  §2.4 (rulings of a product of two spheres).
-/

public section

noncomputable section

open Filter Function Module Set Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace EmbeddedPseudoholomorphicCurve

/-! ### Non-transverse points -/

section NonTransverse

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The **non-transverse points** of a map `g : S → X` from a surface on an embedded
pseudoholomorphic curve `C`: the points `z` with `g z` on `C` at which the range of `dg (z)` is not
a complement of the tangent plane of `C`. In dimension four, these are the points at which `g` meets
`C` without being transverse to it: its tangencies with `C`, and the critical points of `g` that `g`
maps into `C`
(`TauCeti.EmbeddedPseudoholomorphicCurve.mem_nonTransverseSet_of_mfderiv_eq_zero`). -/
def nonTransverseSet (C : EmbeddedPseudoholomorphicCurve J) (g : S → X) : Set S :=
  {z | ∃ a, C.toFun a = g z ∧ ¬ IsCompl ((mfderiv 𝓘(ℝ, ℂ) I C.toFun a).range : Submodule ℝ E)
    ((mfderiv 𝓘(ℝ, ℂ) I g z).range : Submodule ℝ E)}

@[simp]
theorem mem_nonTransverseSet_iff {C : EmbeddedPseudoholomorphicCurve J} {g : S → X} {z : S} :
    z ∈ C.nonTransverseSet g ↔ ∃ a, C.toFun a = g z ∧
      ¬ IsCompl ((mfderiv 𝓘(ℝ, ℂ) I C.toFun a).range : Submodule ℝ E)
        ((mfderiv 𝓘(ℝ, ℂ) I g z).range : Submodule ℝ E) :=
  Iff.rfl

/-- At a point where `g` meets `C` at `C a`, non-transversality to `C` is non-transversality to
`C` at `a`, because `C` is injective. -/
theorem mem_nonTransverseSet_iff_of_apply_eq {C : EmbeddedPseudoholomorphicCurve J} {g : S → X}
    {z : S} {a : C.carrier} (ha : C.toFun a = g z) :
    z ∈ C.nonTransverseSet g ↔ ¬ IsCompl ((mfderiv 𝓘(ℝ, ℂ) I C.toFun a).range : Submodule ℝ E)
      ((mfderiv 𝓘(ℝ, ℂ) I g z).range : Submodule ℝ E) := by
  refine ⟨fun ⟨b, hb, h⟩ ↦ ?_, fun h ↦ ⟨a, ha, h⟩⟩
  obtain rfl : b = a := C.injective (hb.trans ha.symm)
  exact h

theorem nonTransverseSet_subset_preimage_range (C : EmbeddedPseudoholomorphicCurve J) (g : S → X) :
    C.nonTransverseSet g ⊆ g ⁻¹' range C.toFun :=
  fun _ ⟨a, ha, _⟩ ↦ ⟨a, ha⟩

/-- In a manifold of dimension greater than two, a critical point of `g` lying on `C` is a
non-transverse point. -/
theorem mem_nonTransverseSet_of_mfderiv_eq_zero (hE : 2 < finrank ℝ E)
    {C : EmbeddedPseudoholomorphicCurve J} {g : S → X} {z : S} (hz : g z ∈ range C.toFun)
    (hd : mfderiv 𝓘(ℝ, ℂ) I g z = 0) : z ∈ C.nonTransverseSet g := by
  obtain ⟨a, ha⟩ := hz
  refine ⟨a, ha, fun h ↦ ?_⟩
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  -- The range of `dC` would be everything, but it has dimension at most two.
  have h0 : ((mfderiv 𝓘(ℝ, ℂ) I g z).range : Submodule ℝ E) = ⊥ := by
    rw [hd, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  rw [h0] at h
  -- The tangent spaces `TangentSpace 𝓘(ℝ, ℂ) a` and `TangentSpace I (C.toFun a)` are `ℂ` and `E`
  -- by definition.
  have hT : finrank ℝ (TangentSpace I (C.toFun a)) = finrank ℝ E := rfl
  have h2 : finrank ℝ ((mfderiv 𝓘(ℝ, ℂ) I C.toFun a).range : Submodule ℝ E) ≤ 2 :=
    (LinearMap.finrank_range_le _).trans_eq Complex.finrank_real_complex
  rw [eq_top_of_isCompl_bot h, finrank_top] at h2
  omega

/-- Transversality of two embedded curves is symmetric: the common points at which `D` is not
transverse to `C` are those at which `C` is not transverse to `D`. -/
theorem image_nonTransverseSet_comm (C D : EmbeddedPseudoholomorphicCurve J) :
    D.toFun '' C.nonTransverseSet D.toFun = C.toFun '' D.nonTransverseSet C.toFun := by
  have key (C D : EmbeddedPseudoholomorphicCurve J) :
      D.toFun '' C.nonTransverseSet D.toFun ⊆ C.toFun '' D.nonTransverseSet C.toFun := by
    rintro - ⟨z, ⟨a, ha, h⟩, rfl⟩
    exact ⟨a, ⟨z, ha.symm, fun h' ↦ h h'.symm⟩, ha⟩
  exact (key C D).antisymm (key D C)

end NonTransverse

variable {I : ModelWithCorners ℝ E E} {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X]
  (C : EmbeddedPseudoholomorphicCurve J) (hE : finrank ℝ E = 4)
  {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]

/-! ### Intersection multiplicities -/

section Multiplicity

variable [SecondCountableTopology X]

/-- The **intersection multiplicity** at `z` of a map `g : S → X` from a Riemann surface with an
embedded pseudoholomorphic curve `C` in an almost complex four-manifold: the local evaluation along
`g` at `z` of the relative Thom class of `C`
(`TauCeti.EmbeddedPseudoholomorphicCurve.thomClass`), for the complex orientation of `S`. It is the
local intersection number of `g` with `C` if `z` is an isolated point of `g⁻¹(C)`, and `0` by
convention otherwise. -/
def intersectionMultiplicity (g : C(S, X)) (z : S) : ℤ :=
  ((complexHomologicalOrientation S).localEval (ModuleCat.of ℤ (ULift.{0} ℤ)) (C.thomClass hE) g
    z).down

theorem intersectionMultiplicity_def (g : C(S, X)) (z : S) :
    C.intersectionMultiplicity hE g z =
      ((complexHomologicalOrientation S).localEval (ModuleCat.of ℤ (ULift.{0} ℤ)) (C.thomClass hE)
        g z).down :=
  (rfl)

/-- A map has multiplicity `0` with `C` at a point that it does not map into `C`. -/
theorem intersectionMultiplicity_eq_zero_of_notMem {g : C(S, X)} {z : S}
    (hz : g z ∉ range C.toFun) : C.intersectionMultiplicity hE g z = 0 := by
  rw [intersectionMultiplicity_def, HomologicalOrientation.localEval_of_mem _ _ _ _
    (by rwa [mem_compl_iff, coe_toContinuousMap]), ULift.zero_down]

/-- By convention, a map has multiplicity `0` with `C` at a point of `g⁻¹(C)` that is not
isolated in it. -/
theorem intersectionMultiplicity_eq_zero_of_frequently_mem {g : C(S, X)} {z : S}
    (hz : ∃ᶠ x in 𝓝[≠] z, g x ∈ range C.toFun) : C.intersectionMultiplicity hE g z = 0 := by
  rw [intersectionMultiplicity_def, HomologicalOrientation.localEval_of_frequently_notMem _ _ _ _
    (by simpa using hz), ULift.zero_down]

variable {g : C(S, X)} (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
  (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g)

include hg hJg

/-- **Positivity of intersections.** The intersection multiplicity of a pseudoholomorphic map with
`C` is positive exactly at the isolated points of `g⁻¹(C)`. -/
theorem intersectionMultiplicity_pos_iff {z : S} :
    0 < C.intersectionMultiplicity hE g z ↔
      g z ∈ range C.toFun ∧ ∀ᶠ x in 𝓝[≠] z, g x ∉ range C.toFun := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hgz, hz⟩ ↦ ?_⟩
  · by_contra hz
    exact h.ne' (C.intersectionMultiplicity_eq_zero_of_notMem hE hz)
  · by_contra hz
    exact h.ne' (C.intersectionMultiplicity_eq_zero_of_frequently_mem hE (by simpa using hz))
  · have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
    rw [← coe_toContinuousMap] at hgz hz
    rw [intersectionMultiplicity_def, C.thomClass_def hE hn hdim]
    exact localEval_normalTube_pos hE C hn hdim (C.mapsTo_tangentRange_toSmoothEmbedding hn) g hg
      hJg hgz hz (C.toSmoothEmbedding_tube_zeroSection hn hdim)

theorem intersectionMultiplicity_nonneg (z : S) : 0 ≤ C.intersectionMultiplicity hE g z := by
  by_cases h : g z ∈ range C.toFun ∧ ∀ᶠ x in 𝓝[≠] z, g x ∉ range C.toFun
  · exact ((C.intersectionMultiplicity_pos_iff hE hg hJg).2 h).le
  · rcases not_and_or.1 h with h | h
    · exact (C.intersectionMultiplicity_eq_zero_of_notMem hE h).ge
    · exact (C.intersectionMultiplicity_eq_zero_of_frequently_mem hE (by simpa using h)).ge

/-- **The intersection multiplicity is `1` exactly at a transverse intersection.** Let a
pseudoholomorphic map `g` meet `C` at `g z = C a`, with `z` isolated in `g⁻¹(C)`. The intersection
multiplicity of `g` with `C` at `z` is `1` if and only if the tangent plane of `C` at `a` and the
range of `dg (z)` are complementary. -/
theorem intersectionMultiplicity_eq_one_iff {z : S} {a : C.carrier} (ha : C.toFun a = g z)
    (hz : ∀ᶠ x in 𝓝[≠] z, g x ∉ range C.toFun) :
    C.intersectionMultiplicity hE g z = 1 ↔
      IsCompl ((mfderiv 𝓘(ℝ, ℂ) I C.toFun a).range : Submodule ℝ E)
        ((mfderiv 𝓘(ℝ, ℂ) I g z).range : Submodule ℝ E) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  rw [← coe_toContinuousMap] at hz
  rw [intersectionMultiplicity_def, C.thomClass_def hE hn hdim]
  exact localEval_normalTube_eq_one_iff hE C hn hdim (C.mapsTo_tangentRange_toSmoothEmbedding hn) g
    hg hJg ha hz (C.toSmoothEmbedding_tube_zeroSection hn hdim)

/-- **Non-transverse points have multiplicity at least two.** At an isolated point of `g⁻¹(C)`,
the intersection multiplicity of a pseudoholomorphic map `g` with `C` is at least `2` if and only if
`g` is not transverse to `C` there, in the sense of
`TauCeti.EmbeddedPseudoholomorphicCurve.nonTransverseSet`. -/
theorem two_le_intersectionMultiplicity_iff {z : S} (hz : ∀ᶠ x in 𝓝[≠] z, g x ∉ range C.toFun) :
    2 ≤ C.intersectionMultiplicity hE g z ↔ z ∈ C.nonTransverseSet g := by
  by_cases hgz : g z ∈ range C.toFun
  · have hpos := (C.intersectionMultiplicity_pos_iff hE hg hJg).2 ⟨hgz, hz⟩
    obtain ⟨a, ha⟩ := hgz
    rw [mem_nonTransverseSet_iff_of_apply_eq ha,
      ← C.intersectionMultiplicity_eq_one_iff hE hg hJg ha hz]
    omega
  · rw [C.intersectionMultiplicity_eq_zero_of_notMem hE hgz]
    exact iff_of_false (by norm_num) fun h ↦ hgz (C.nonTransverseSet_subset_preimage_range g h)

end Multiplicity

/-! ### The intersection number as a sum of multiplicities -/

section Compact

variable [CompactSpace X] [SecondCountableTopology X] [CompactSpace S]

/-- **The intersection number is the sum of the intersection multiplicities.** On a closed
four-manifold oriented by its almost complex structure `J`, let `C` be an embedded `J`-holomorphic
curve and `g : S → X` a continuous map from a compact Riemann surface that maps only finitely many
points into `C`. Then `[C] · g_*[S]` is the sum of the intersection multiplicities of `g` with `C`
at these points. -/
theorem intersectionForm_mapFundamentalClass_eq_sum_intersectionMultiplicity (g : C(S, X))
    (hZ : (g ⁻¹' range C.toFun).Finite) :
    ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl C.homologyClass
        ((complexHomologicalOrientation S).mapFundamentalClass Complex.finrank_real_complex g) =
      ∑ z ∈ hZ.toFinset, C.intersectionMultiplicity hE g z := by
  have hZ' : (g ⁻¹' (range C.toContinuousMap)ᶜᶜ).Finite := by rwa [compl_compl, coe_toContinuousMap]
  -- `[C]` is Poincaré dual to the relative Thom class, whose evaluation on `g_*[S]` is a sum of
  -- local evaluations.
  rw [← C.secondPoincareDualEquiv_thomClass hE,
    HomologicalOrientation.intersectionForm_secondPoincareDualEquiv_left]
  refine (TopCat.singularKronecker_uliftIntegralCohomologyEquiv (TopCat.of X) 2 _ _).trans ?_
  have hsum := (HomologicalOrientation.evalFundamentalClass_apply _ _ _ _ _).symm.trans <|
    HomologicalOrientation.evalFundamentalClass_singularCohomologyπ_eq_sum_localEval
      (complexHomologicalOrientation S) (ModuleCat.of ℤ (ULift.{0} ℤ)) (C.thomClass hE) g
      Complex.finrank_real_complex hZ'
  refine (congrArg ULift.down hsum).trans ?_
  -- `AddEquiv.ulift` is `ULift.down`, as an additive equivalence.
  refine (map_sum (AddEquiv.ulift (α := ℤ)) _ _).trans
    (Finset.sum_congr ?_ fun z _ ↦ (C.intersectionMultiplicity_def hE g z).symm)
  ext z
  simp

/-- **The intersection number is, up to sign, the sum of the intersection multiplicities**, for
any orientation of `X`: on a closed oriented four-manifold with an almost complex structure `J`, if
the `J`-holomorphic map `g : S → X` from a compact Riemann surface maps only finitely many points
into `C`, then `|[C] · g_*[S]|` is the sum of the intersection multiplicities of `g` with `C` at
these points. -/
theorem abs_intersectionForm_mapFundamentalClass_eq_sum_intersectionMultiplicity
    (o : HomologicalOrientation X E 4) {g : C(S, X)} (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) (hZ : (g ⁻¹' range C.toFun).Finite) :
    |o.intersectionForm hE rfl C.homologyClass
        ((complexHomologicalOrientation S).mapFundamentalClass Complex.finrank_real_complex g)| =
      ∑ z ∈ hZ.toFinset, C.intersectionMultiplicity hE g z := by
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  set f := C.toSmoothEmbedding
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hJ := C.mapsTo_tangentRange_toSmoothEmbedding hn
  have hZ' : (g ⁻¹' range C.toContinuousMap).Finite := by rwa [coe_toContinuousMap]
  have hsum := abs_intersectionPairing_map_intFundamentalClass_eq_abs_sum_localEval o hE
    (f.isOpenEmbedding_tube hdim) (C.toSmoothEmbedding_tube_zeroSection hn hdim)
    (isCompact_range C.toContinuousMap.continuous).isClosed g
    (complexHomologicalOrientation C.carrier) Complex.finrank_real_complex
    (complexHomologicalOrientation S) Complex.finrank_real_complex Complex.finrank_real_complex rfl
    hZ' (((f.normalComplexStructure hn J hdim hJ).orientation
      Complex.finrank_real_complex).isThomClass_thomClass Complex.finrank_real_complex)
  rw [← C.thomClass_def hE hn hdim,
    Finset.sum_congr rfl fun z _ ↦ (C.intersectionMultiplicity_def hE g z).symm] at hsum
  rw [HomologicalOrientation.intersectionForm_apply, C.uliftIntHomologyIso_homologyClass]
  refine hsum.trans ((abs_of_nonneg (Finset.sum_nonneg fun z _ ↦
    C.intersectionMultiplicity_nonneg hE hg hJg z)).trans (Finset.sum_congr ?_ fun _ _ ↦ rfl))
  ext z
  simp

end Compact

section Count

variable [CompactSpace X] [CompactSpace S]

/-- **Non-transverse points count at least twice.** On a closed oriented four-manifold with an
almost complex
structure `J`, let `C` be an embedded `J`-holomorphic curve and `g : S → X` a `J`-holomorphic map
from a compact Riemann surface that maps only finitely many points into `C`. The number of these
points plus the number of those at which `g` is not transverse to `C` is at most
`|[C] · g_*[S]|`. -/
theorem ncard_preimage_range_add_ncard_nonTransverseSet_le_abs_intersectionForm_mapFundamentalClass
    (o : HomologicalOrientation X E 4) {g : C(S, X)} (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) (hZ : (g ⁻¹' range C.toFun).Finite) :
    ((g ⁻¹' range C.toFun).ncard + (C.nonTransverseSet g).ncard : ℤ) ≤
      |o.intersectionForm hE rfl C.homologyClass
        ((complexHomologicalOrientation S).mapFundamentalClass Complex.finrank_real_complex
          g)| := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact E X
  have hT : (C.nonTransverseSet g).ncard = {z ∈ hZ.toFinset | z ∈ C.nonTransverseSet g}.card := by
    rw [← ncard_coe_finset]
    congr 1
    ext z
    simpa using fun hz ↦ C.nonTransverseSet_subset_preimage_range g hz
  rw [C.abs_intersectionForm_mapFundamentalClass_eq_sum_intersectionMultiplicity hE o hg hJg hZ, hT,
    ncard_eq_toFinset_card _ hZ, Finset.card_filter, Finset.card_eq_sum_ones]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  have hiso : ∀ᶠ x in 𝓝[≠] z, g x ∉ range C.toFun := nhdsNE_le_cofinite z hZ.compl_mem_cofinite
  have h2 := C.two_le_intersectionMultiplicity_iff hE hg hJg hiso
  have hpos := (C.intersectionMultiplicity_pos_iff hE hg hJg).2 ⟨hZ.mem_toFinset.1 hz, hiso⟩
  split_ifs with h
  · exact h2.2 h
  · omega

/-- **The intersection number counts the intersection points exactly when they are all
transverse.** On a closed oriented four-manifold with an almost complex structure `J`, let `C` be an
embedded `J`-holomorphic curve and `g : S → X` a `J`-holomorphic map from a compact Riemann surface
that maps only finitely many points into `C`. The number of these points is `|[C] · g_*[S]|` if and
only if `g` is transverse to `C` at each of them. -/
theorem ncard_preimage_range_eq_abs_intersectionForm_mapFundamentalClass_iff
    (o : HomologicalOrientation X E 4) {g : C(S, X)} (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) (hZ : (g ⁻¹' range C.toFun).Finite) :
    ((g ⁻¹' range C.toFun).ncard : ℤ) = |o.intersectionForm hE rfl C.homologyClass
        ((complexHomologicalOrientation S).mapFundamentalClass Complex.finrank_real_complex g)| ↔
      C.nonTransverseSet g = ∅ := by
  have hle :=
    C.ncard_preimage_range_add_ncard_nonTransverseSet_le_abs_intersectionForm_mapFundamentalClass
      hE o hg hJg hZ
  have hTfin := hZ.subset (C.nonTransverseSet_subset_preimage_range g)
  refine ⟨fun h ↦ (ncard_eq_zero hTfin).1 (by omega), fun h ↦ ?_⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact E X
  rw [C.abs_intersectionForm_mapFundamentalClass_eq_sum_intersectionMultiplicity hE o hg hJg hZ,
    ncard_eq_toFinset_card _ hZ, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hiso : ∀ᶠ x in 𝓝[≠] z, g x ∉ range C.toFun := nhdsNE_le_cofinite z hZ.compl_mem_cofinite
  have h2 := (C.two_le_intersectionMultiplicity_iff hE hg hJg hiso).not.2 (h ▸ notMem_empty z)
  have hpos := (C.intersectionMultiplicity_pos_iff hE hg hJg).2 ⟨hZ.mem_toFinset.1 hz, hiso⟩
  omega

/-- **Curves of intersection number at most one meet transversely.** On a closed oriented
four-manifold with an almost complex structure `J`, let `C` be an embedded `J`-holomorphic curve and
`g : S → X` a `J`-holomorphic map from a compact Riemann surface that maps only finitely many points
into `C`. If `|[C] · g_*[S]| ≤ 1`, then `g` is transverse to `C` at each of them. -/
theorem nonTransverseSet_eq_empty_of_abs_intersectionForm_mapFundamentalClass_le_one
    (o : HomologicalOrientation X E 4) {g : C(S, X)} (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) (hZ : (g ⁻¹' range C.toFun).Finite)
    (h1 : |o.intersectionForm hE rfl C.homologyClass
      ((complexHomologicalOrientation S).mapFundamentalClass Complex.finrank_real_complex g)| ≤ 1) :
    C.nonTransverseSet g = ∅ := by
  have hle :=
    C.ncard_preimage_range_add_ncard_nonTransverseSet_le_abs_intersectionForm_mapFundamentalClass
      hE o hg hJg hZ
  have hmono := ncard_le_ncard (C.nonTransverseSet_subset_preimage_range g) hZ
  exact (ncard_eq_zero (hZ.subset (C.nonTransverseSet_subset_preimage_range g))).1 (by omega)

/-- **A curve of intersection number `±1` meets an embedded curve exactly once.** On a closed
oriented four-manifold with an almost complex structure `J`, let `C` be an embedded `J`-holomorphic
curve and `g : S → X` a `J`-holomorphic map from a compact Riemann surface that maps only finitely
many points into `C`. If `[C] · g_*[S] = ±1`, then `g` maps exactly one point into `C`. By
`TauCeti.EmbeddedPseudoholomorphicCurve.`
`nonTransverseSet_eq_empty_of_abs_intersectionForm_mapFundamentalClass_le_one`, it is transverse
to `C` there. -/
theorem existsUnique_mem_range_of_abs_intersectionForm_mapFundamentalClass_eq_one
    (o : HomologicalOrientation X E 4) {g : C(S, X)} (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) (hZ : (g ⁻¹' range C.toFun).Finite)
    (h1 : |o.intersectionForm hE rfl C.homologyClass
      ((complexHomologicalOrientation S).mapFundamentalClass Complex.finrank_real_complex g)| = 1) :
    ∃! z, g z ∈ range C.toFun := by
  have h := (C.ncard_preimage_range_eq_abs_intersectionForm_mapFundamentalClass_iff hE o hg hJg
    hZ).2 (C.nonTransverseSet_eq_empty_of_abs_intersectionForm_mapFundamentalClass_le_one hE o hg
      hJg hZ h1.le)
  rw [h1] at h
  obtain ⟨z, hz⟩ := ncard_eq_one.1 (by exact_mod_cast h)
  exact ⟨z, (hz.ge (mem_singleton z) : z ∈ g ⁻¹' range C.toFun), fun y hy ↦ hz.le hy⟩

end Count

/-! ### Two embedded curves -/

section Embedded

variable [CompactSpace X] (o : HomologicalOrientation X E 4) (D : EmbeddedPseudoholomorphicCurve J)
  (hCD : range C.toFun ≠ range D.toFun)

include hCD

/-- **Non-transverse common points of embedded curves count at least twice.** On a closed oriented
four-manifold with an almost complex structure, let `C` and `D` be embedded pseudoholomorphic curves
with distinct images. The number of their common points plus the number of those at which they are
not transverse is at most `|[C] · [D]|`. -/
theorem ncard_range_inter_range_add_ncard_nonTransverseSet_le_abs_intersectionForm_homologyClass :
    ((range C.toFun ∩ range D.toFun).ncard + (C.nonTransverseSet D.toFun).ncard : ℤ) ≤
      |o.intersectionForm hE rfl C.homologyClass D.homologyClass| := by
  rw [← ncard_preimage_range, D.homologyClass_def, ← D.coe_toContinuousMap]
  exact
    C.ncard_preimage_range_add_ncard_nonTransverseSet_le_abs_intersectionForm_mapFundamentalClass hE
    o D.contMDiff_toContinuousMap D.isPseudoholomorphic_toContinuousMap
    (C.finite_preimage_range_of_range_ne D hCD)

/-- **The intersection number of two embedded curves counts their common points exactly when they
are transverse.** On a closed oriented four-manifold with an almost complex structure, let `C` and
`D` be embedded pseudoholomorphic curves with distinct images. They have `|[C] · [D]|` common points
if and only if they are transverse at each of them. -/
theorem ncard_range_inter_range_eq_abs_intersectionForm_homologyClass_iff :
    ((range C.toFun ∩ range D.toFun).ncard : ℤ) =
        |o.intersectionForm hE rfl C.homologyClass D.homologyClass| ↔
      C.nonTransverseSet D.toFun = ∅ := by
  rw [← ncard_preimage_range, D.homologyClass_def, ← D.coe_toContinuousMap]
  exact C.ncard_preimage_range_eq_abs_intersectionForm_mapFundamentalClass_iff hE o
    D.contMDiff_toContinuousMap D.isPseudoholomorphic_toContinuousMap
    (C.finite_preimage_range_of_range_ne D hCD)

/-- **Embedded curves of intersection number at most one meet transversely.** On a closed oriented
four-manifold with an almost complex structure, let `C` and `D` be embedded pseudoholomorphic curves
with distinct images and `|[C] · [D]| ≤ 1`. At a common point, their tangent planes are
complementary. -/
theorem isCompl_range_mfderiv_of_abs_intersectionForm_homologyClass_le_one
    (h1 : |o.intersectionForm hE rfl C.homologyClass D.homologyClass| ≤ 1) {a : C.carrier}
    {b : D.carrier} (hab : C.toFun a = D.toFun b) :
    IsCompl ((mfderiv 𝓘(ℝ, ℂ) I C.toFun a).range : Submodule ℝ E)
      ((mfderiv 𝓘(ℝ, ℂ) I D.toFun b).range : Submodule ℝ E) := by
  rw [D.homologyClass_def] at h1
  have h := C.nonTransverseSet_eq_empty_of_abs_intersectionForm_mapFundamentalClass_le_one hE o
    D.contMDiff_toContinuousMap D.isPseudoholomorphic_toContinuousMap
    (C.finite_preimage_range_of_range_ne D hCD) h1
  rw [coe_toContinuousMap] at h
  exact not_not.1 ((mem_nonTransverseSet_iff_of_apply_eq hab).not.1 (h ▸ notMem_empty b))

/-- **Embedded curves of intersection number `±1` meet in exactly one point.** On a closed oriented
four-manifold with an almost complex structure, two embedded pseudoholomorphic curves with distinct
images and `[C] · [D] = ±1` have exactly one common point. By
`TauCeti.EmbeddedPseudoholomorphicCurve.`
`isCompl_range_mfderiv_of_abs_intersectionForm_homologyClass_le_one`, they are transverse there. -/
theorem existsUnique_mem_range_inter_range_of_abs_intersectionForm_homologyClass_eq_one
    (h1 : |o.intersectionForm hE rfl C.homologyClass D.homologyClass| = 1) :
    ∃! p, p ∈ range C.toFun ∩ range D.toFun := by
  rw [D.homologyClass_def] at h1
  obtain ⟨z, hz, huniq⟩ :=
    C.existsUnique_mem_range_of_abs_intersectionForm_mapFundamentalClass_eq_one hE o
      D.contMDiff_toContinuousMap D.isPseudoholomorphic_toContinuousMap
    (C.finite_preimage_range_of_range_ne D hCD) h1
  rw [coe_toContinuousMap] at hz huniq
  refine ⟨D.toFun z, ⟨hz, z, rfl⟩, ?_⟩
  rintro - ⟨hp, w, rfl⟩
  exact congrArg D.toFun (huniq w hp)

end Embedded

end EmbeddedPseudoholomorphicCurve

end TauCeti
