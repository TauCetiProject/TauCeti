/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Nondegenerate
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Topology
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TaubesCount
import TauCeti.Data.SignType.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Realization
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Normal.Incidence
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.StructureChange

/-!
# Perturbing `J` to make a configuration of curves regular

Let `X` be a closed four-manifold with an almost complex structure `J` compatible with a two-form
`σ`. Taubes counts configurations of disjoint embedded `J`-holomorphic curves through given points
`y i` of `X`. The contribution of a configuration is defined through the normal Cauchy–Riemann
operators of its components, which have to be regular:

* for a component `S` that is not a torus of square zero, the normal operator together with the
  evaluation at the points on `S` has to be bijective, that is, the incidence sign of `S` through
  these points has to be nonzero. This is possible only if `S` contains `([S] · [S] - κ · [S]) / 2`
  of the points, for the canonical class `κ`;
* for a torus of square zero, the normal operator has to be nondegenerate on all finite covers of
  the torus (`TauCeti.NormallyFramedTorus.IsNondegenerateOnCovers`).

This file shows that arbitrarily close to `J` in the `C^∞` topology there is a single compatible
structure `J'`, equal to `J` on the given curves and off a given neighbourhood of them, for which
all these conditions hold at once
(`TauCeti.SmoothAlmostComplexStructure.exists_compatible_mem_nhds_forall_regular`). The curves do
not move, and neither do the points. Consequently a configuration through the points whose
components have multiplicity one and contain the expected numbers of points is a configuration for
`J'` in the same class, and has nonzero weight in the count for `J'`
(`TauCeti.SmoothAlmostComplexStructure.`
`exists_compatible_mem_nhds_prod_embeddedCurveWeight_ne_zero`).

The result concerns finitely many given curves. It does not make the other `J'`-holomorphic curves
through the points regular.

## Proof

For one curve this is `TauCeti.EmbeddedPseudoholomorphicCurve.`
`exists_compatible_mem_nhds_embeddedCurveIncidenceSign_ne_zero` or, for a torus of square zero,
`TauCeti.NormallyFramedTorus.exists_compatible_mem_nhds_isNondegenerateOnCovers`. The curves are
compact and disjoint, so the structure can be changed near one of them at a time, away from the
others. The conditions on the others persist, since they depend only on the structure near each
curve (`TauCeti.embeddedCurveIncidenceSign_eq_of_eventuallyEq` and
`TauCeti.NormallyFramedTorus.exists_torusCoeff_eq_of_eventuallyEq`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.2.
-/

public section

noncomputable section

open Bundle Set Module Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J J' : SmoothAlmostComplexStructure I X}
  [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')] (hE : finrank ℝ E = 4) {P : Type*} [Finite P]
  {y : P → X} {S : Set X}

/-- The intersection form of `X` for its orientation by the almost complex structure `J`. The
structure is an argument, so that the notation can be used for a bound structure. -/
local notation "B⟪" J "⟫" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

variable (J y S) in
/-- The regularity of an embedded image `S` through those of the points `y i` that lie on it: if `S`
is not a square-zero torus and has the expected number of points, its incidence sign is nonzero, and
if it is the image of a framed torus, that torus is nondegenerate on all finite covers. -/
private def IsRegularThrough : Prop :=
  (S ∉ squareZeroTorusImages J B⟪J⟫ →
    2 * ({i | y i ∈ S}.ncard : ℤ) = B⟪J⟫ (embeddedCurveClass J S) (embeddedCurveClass J S) -
      B⟪J⟫ (J.canonicalClass G' hE) (embeddedCurveClass J S) → J.pointIncidenceSign hE y S ≠ 0) ∧
  ∀ T : NormallyFramedTorus J hE, range T.toSmoothEmbedding = S → T.IsNondegenerateOnCovers

/-- Regularity depends only on the almost complex structure near the image. -/
private theorem IsRegularThrough.of_eventuallyEq (hS : IsRegularThrough J G' hE y S)
    (h : ∀ᶠ z in 𝓝ˢ S, J'.toEndomorphism z = J.toEndomorphism z) :
    IsRegularThrough J' G' hE y S := by
  have h' (z : X) (hz : z ∈ S) : J'.toEndomorphism z = J.toEndomorphism z := h.self_of_nhdsSet z hz
  refine ⟨fun hS₀ hind ↦ ?_, fun T' hT' ↦ ?_⟩
  · rw [mem_squareZeroTorusImages_iff_of_eqOn hE h'] at hS₀
    rw [apply_self_sub_apply_canonicalClass_eq_of_eqOn hE G' h'] at hind
    rw [pointIncidenceSign_def, embeddedCurveIncidenceSign_eq_of_eventuallyEq hE h,
      ← pointIncidenceSign_def]
    exact hS.1 hS₀ hind
  · obtain ⟨T, hΛ, hr, hν, hμ⟩ := T'.exists_torusCoeff_eq_of_eventuallyEq (J' := J)
      (hT' ▸ h.mono fun _ hz ↦ hz.symm)
    exact (NormallyFramedTorus.isNondegenerateOnCovers_iff_of_torusCoeff_eq hΛ hν hμ).1
      (hS.2 T (hr.trans hT'))

variable {κ : Type*}
  (e : κ → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun y : X ↦ TangentSpace I y →L[ℝ] TangentSpace I y)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : κ → Opens X) (hU : ∀ i, (U i : Set X) ⊆ (e i).baseSet) (hcover : ∀ y, ∃ i, y ∈ U i)
  {σ : SmoothTwoForm I X} {O : Set X} {𝒮 : Set (Set X)}

include hcover

/-- The perturbation for one embedded image. -/
private theorem exists_compatible_mem_nhds_isRegularThrough (h₀ : σ.Compatible J)
    (hS : IsEmbeddedPseudoholomorphicImage J S) (hO : IsOpen O) (hSO : S ⊆ O) (hy : Injective y) :
    letI := frameTopology e U hU
    ∀ 𝒰 ∈ 𝓝 J, ∃ J' ∈ 𝒰, σ.Compatible J' ∧
      (∀ z ∉ O, J'.toEndomorphism z = J.toEndomorphism z) ∧
      (∀ z ∈ S, J'.toEndomorphism z = J.toEndomorphism z) ∧ IsRegularThrough J' G' hE y S := by
  intro 𝒰 h𝒰
  by_cases hS₀ : S ∈ squareZeroTorusImages J B⟪J⟫
  · -- A square-zero torus is the image of a framed torus.
    obtain ⟨T, rfl⟩ := (HomologicalOrientation.mem_squareZeroTorusImages_iff_exists_range_eq
      _ hE).1 hS₀
    obtain ⟨J', hJ', hσ, hJ'O, hval, T', hr, hT'⟩ :=
      T.exists_compatible_mem_nhds_isNondegenerateOnCovers e U hU hcover h₀ hO hSO 𝒰 h𝒰
    exact ⟨J', hJ', hσ, hJ'O, hval,
      fun h ↦ absurd ((mem_squareZeroTorusImages_iff_of_eqOn hE hval).2 hS₀) h, fun T'' hT'' ↦
        (NormallyFramedTorus.isNondegenerateOnCovers_iff_of_range_eq (hT''.trans hr.symm)).2 hT'⟩
  -- If `J'` agrees with `J` along `S`, no framed `J'`-holomorphic torus has image `S`.
  have hframed {J' : SmoothAlmostComplexStructure I X}
      (hval : ∀ z ∈ S, J'.toEndomorphism z = J.toEndomorphism z) (T : NormallyFramedTorus J' hE)
      (hT : range T.toSmoothEmbedding = S) : T.IsNondegenerateOnCovers :=
    absurd ((mem_squareZeroTorusImages_iff_of_eqOn hE hval).1
      ((HomologicalOrientation.mem_squareZeroTorusImages_iff_exists_range_eq _ hE).2 ⟨T, hT⟩)) hS₀
  by_cases hind : 2 * ({i | y i ∈ S}.ncard : ℤ) =
      B⟪J⟫ (embeddedCurveClass J S) (embeddedCurveClass J S) -
        B⟪J⟫ (J.canonicalClass G' hE) (embeddedCurveClass J S)
  · obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
    choose x hx using fun i : {i // y i ∈ range C.toFun} ↦ i.property
    have hxy : C.toFun ∘ x = fun i : {i // y i ∈ range C.toFun} ↦ y i := funext hx
    have hxi : Injective x := .of_comp (f := C.toFun) (hxy ▸ hy.comp Subtype.val_injective)
    rw [embeddedCurveClass_range, Set.ncard_ofPred] at hind
    obtain ⟨J', hJ', hσ, hJ'O, hval, hne⟩ :=
      C.exists_compatible_mem_nhds_embeddedCurveIncidenceSign_ne_zero G' hE e U hU hcover h₀ hO hSO
        hxi hind 𝒰 h𝒰
    rw [hxy, ← pointIncidenceSign_def] at hne
    exact ⟨J', hJ', hσ, hJ'O, hval, fun _ _ ↦ hne, hframed hval⟩
  · let := frameTopology e U hU
    exact ⟨J, mem_of_mem_nhds h𝒰, h₀, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ h ↦ absurd h hind,
      hframed fun _ _ ↦ rfl⟩

/-- The perturbation for a finite family `𝒮` of disjoint embedded images, making the members of the
subfamily `𝒯` regular. The members of `𝒮` stay pseudoholomorphic. -/
private theorem exists_compatible_mem_nhds_forall_isRegularThrough (h₀ : σ.Compatible J)
    (h𝒮 : ∀ S ∈ 𝒮, IsEmbeddedPseudoholomorphicImage J S) (hfin : 𝒮.Finite)
    (hdisj : 𝒮.Pairwise Disjoint) (hO : IsOpen O) (h𝒮O : ∀ S ∈ 𝒮, S ⊆ O) (hy : Injective y) :
    letI := frameTopology e U hU
    ∀ 𝒰 ∈ 𝓝 J, ∃ J' ∈ 𝒰, σ.Compatible J' ∧
      (∀ z ∉ O, J'.toEndomorphism z = J.toEndomorphism z) ∧
      ∀ S ∈ 𝒮, (∀ z ∈ S, J'.toEndomorphism z = J.toEndomorphism z) ∧
        IsRegularThrough J' G' hE y S := by
  intro 𝒰 h𝒰
  let := frameTopology e U hU
  obtain ⟨𝒰', h𝒰', ho, hJ𝒰'⟩ := mem_nhds_iff.1 h𝒰
  suffices ∃ J' ∈ 𝒰', σ.Compatible J' ∧ (∀ z ∉ O, J'.toEndomorphism z = J.toEndomorphism z) ∧
      (∀ S ∈ 𝒮, ∀ z ∈ S, J'.toEndomorphism z = J.toEndomorphism z) ∧
        ∀ S ∈ 𝒮, IsRegularThrough J' G' hE y S from
    let ⟨J', hJ', hσ, hJ'O, hval, hreg⟩ := this
    ⟨J', h𝒰' hJ', hσ, hJ'O, fun S hS ↦ ⟨hval S hS, hreg S hS⟩⟩
  refine hfin.induction_on_subset (motive := fun 𝒯 _ ↦ ∃ J' ∈ 𝒰', σ.Compatible J' ∧
    (∀ z ∉ O, J'.toEndomorphism z = J.toEndomorphism z) ∧
      (∀ S ∈ 𝒮, ∀ z ∈ S, J'.toEndomorphism z = J.toEndomorphism z) ∧
        ∀ S ∈ 𝒯, IsRegularThrough J' G' hE y S) 𝒮
    ⟨J, hJ𝒰', h₀, by simp, by simp, by simp⟩ ?_
  rintro S 𝒯 hS h𝒯 hS𝒯 ⟨J₁, hJ₁𝒰, hσ₁, hJ₁O, hval₁, hreg₁⟩
  -- Separate `S` from the other images, and change `J₁` only near `S`.
  obtain ⟨V, V', hV, hV', hSV, h𝒮V', hd⟩ := SeparatedNhds.of_isCompact_isCompact (h𝒮 S hS).isCompact
    ((hfin.subset sdiff_subset).isCompact_biUnion fun S' hS' ↦ (h𝒮 S' hS'.1).isCompact)
    (disjoint_iUnion₂_right.2 fun S' (hS' : S' ∈ 𝒮 \ {S}) ↦ hdisj hS hS'.1 (Ne.symm hS'.2))
  obtain ⟨J₂, hJ₂𝒰, hσ₂, hJ₂O, hval₂, hreg₂⟩ :=
    exists_compatible_mem_nhds_isRegularThrough G' hE e U hU hcover hσ₁
      ((h𝒮 S hS).of_eqOn (hval₁ S hS)) (hO.inter hV) (subset_inter (h𝒮O S hS) hSV) hy 𝒰'
      (ho.mem_nhds hJ₁𝒰)
  -- Near the other images `J₂` is `J₁`.
  have hJV' (z : X) (hz : z ∈ V') : J₂.toEndomorphism z = J₁.toEndomorphism z :=
    hJ₂O z fun h ↦ hd.le_bot ⟨h.2, hz⟩
  have hsub {S' : Set X} (hS' : S' ∈ 𝒮) (hne : S' ≠ S) : S' ⊆ V' := fun z hz ↦
    h𝒮V' (mem_biUnion (⟨hS', hne⟩ : S' ∈ 𝒮 \ {S}) hz)
  refine ⟨J₂, hJ₂𝒰, hσ₂, fun z hz ↦ (hJ₂O z fun h ↦ hz h.1).trans (hJ₁O z hz),
    fun S' hS' z hz ↦ ?_, forall_mem_insert.2 ⟨hreg₂, fun S' hS' ↦ ?_⟩⟩
  · rcases eq_or_ne S' S with rfl | hne
    · exact (hval₂ z hz).trans (hval₁ S' hS z hz)
    · exact (hJV' z (hsub hS' hne hz)).trans (hval₁ S' hS' z hz)
  · exact (hreg₁ S' hS').of_eventuallyEq G' hE (Filter.mem_of_superset
      (hV'.mem_nhdsSet.2 (hsub (h𝒯 hS') (ne_of_mem_of_not_mem hS' hS𝒯))) hJV')

/-- **Finitely many disjoint curves can be made regular at once.** Let `J` be compatible with `σ` on
a closed four-manifold `X`, let `𝒮` be a finite set of pairwise disjoint embedded `J`-holomorphic
images, contained in an open set `O`, and let `y i` be finitely many distinct points of `X`. In
every `C^∞` neighbourhood `𝒰` of `J` there is a structure `J'` compatible with `σ`, equal to `J` on
the images and outside `O`, such that

* every `S ∈ 𝒮` that is not a square-zero torus and contains `([S] · [S] - κ · [S]) / 2` of the
  points, for the canonical class `κ`, has nonzero incidence sign for `J'` through the points on it;
* every framed `J'`-holomorphic torus with image in `𝒮` is nondegenerate on all finite covers.

The classes and the condition on the number of points are those of `J`. They are the same for `J'`
(`TauCeti.apply_self_sub_apply_canonicalClass_eq_of_eqOn`). The `C^∞` topology
`TauCeti.SmoothAlmostComplexStructure.frameTopology` is formed with any family of trivializations
`e i` over open sets `U i` covering `X`. -/
theorem exists_compatible_mem_nhds_forall_regular (h₀ : σ.Compatible J)
    (h𝒮 : ∀ S ∈ 𝒮, IsEmbeddedPseudoholomorphicImage J S) (hfin : 𝒮.Finite)
    (hdisj : 𝒮.Pairwise Disjoint) (hO : IsOpen O) (h𝒮O : ∀ S ∈ 𝒮, S ⊆ O) (hy : Injective y) :
    letI := frameTopology e U hU
    ∀ 𝒰 ∈ 𝓝 J, ∃ J' ∈ 𝒰, σ.Compatible J' ∧
      (∀ z ∉ O, J'.toEndomorphism z = J.toEndomorphism z) ∧
      ∀ S ∈ 𝒮, (∀ z ∈ S, J'.toEndomorphism z = J.toEndomorphism z) ∧
        (S ∉ squareZeroTorusImages J B⟪J⟫ →
          2 * ({i | y i ∈ S}.ncard : ℤ) =
            B⟪J⟫ (embeddedCurveClass J S) (embeddedCurveClass J S) -
              B⟪J⟫ (J.canonicalClass G' hE) (embeddedCurveClass J S) →
          J'.pointIncidenceSign hE y S ≠ 0) ∧
        ∀ T : NormallyFramedTorus J' hE, range T.toSmoothEmbedding = S →
          T.IsNondegenerateOnCovers := by
  intro 𝒰 h𝒰
  obtain ⟨J', hJ', hσ, hJ'O, h⟩ := exists_compatible_mem_nhds_forall_isRegularThrough G' hE e U hU
    hcover h₀ h𝒮 hfin hdisj hO h𝒮O hy 𝒰 h𝒰
  refine ⟨J', hJ', hσ, hJ'O, fun S hS ↦ ?_⟩
  obtain ⟨hval, hsign, hT⟩ := h S hS
  rw [mem_squareZeroTorusImages_iff_of_eqOn hE hval,
    apply_self_sub_apply_canonicalClass_eq_of_eqOn hE G' hval] at hsign
  exact ⟨hval, hsign, hT⟩

/-- **Configurations of the expected dimension can be made to count.** Let `J` be compatible with
`σ` on a closed four-manifold `X`, and let `l` be a configuration of disjoint embedded
`J`-holomorphic images of multiplicity one in the class `A`, which together contain the distinct
points `y i`. Suppose that every component `S` of `l` that is not a square-zero torus contains
exactly `([S] · [S] - κ · [S]) / 2` of the points, for the canonical class `κ`. In every `C^∞`
neighbourhood `𝒰` of `J` there is a structure `J'` compatible with `σ`, equal to `J` on the
components and outside a given neighbourhood `O` of them, for which `l` is a configuration in the
class `A` through the points with nonzero weight in Taubes's count, and for which its square-zero
tori are nondegenerate on all finite covers. -/
theorem exists_compatible_mem_nhds_prod_embeddedCurveWeight_ne_zero (h₀ : σ.Compatible J)
    {A : secondHomology X} {l : Set X →₀ ℕ}
    (hl : l ∈ pointConfigurations Disjoint (embeddedCurveClass J)
      (fun S ↦ (toFinite {i | y i ∈ S}).toFinset) {S | IsEmbeddedPseudoholomorphicImage J S} A)
    (hone : ∀ S ∈ l.support, l S = 1)
    (hind : ∀ S ∈ l.support, S ∉ squareZeroTorusImages J B⟪J⟫ →
      2 * ({i | y i ∈ S}.ncard : ℤ) = B⟪J⟫ (embeddedCurveClass J S) (embeddedCurveClass J S) -
        B⟪J⟫ (J.canonicalClass G' hE) (embeddedCurveClass J S))
    (hO : IsOpen O) (hlO : ∀ S ∈ l.support, S ⊆ O) (hy : Injective y) :
    letI := frameTopology e U hU
    ∀ 𝒰 ∈ 𝓝 J, ∃ J' ∈ 𝒰, σ.Compatible J' ∧
      (∀ z ∉ O, J'.toEndomorphism z = J.toEndomorphism z) ∧
      (∀ S ∈ l.support, ∀ z ∈ S, J'.toEndomorphism z = J.toEndomorphism z) ∧
      l ∈ pointConfigurations Disjoint (embeddedCurveClass J')
        (fun S ↦ (toFinite {i | y i ∈ S}).toFinset) {S | IsEmbeddedPseudoholomorphicImage J' S} A ∧
      l.prod (embeddedCurveWeight J' hE B⟪J'⟫ fun S ↦ J'.pointIncidenceSign hE y S) ≠ 0 ∧
      ∀ T : NormallyFramedTorus J' hE, range T.toSmoothEmbedding ∈ l.support →
        T.IsNondegenerateOnCovers := by
  intro 𝒰 h𝒰
  obtain ⟨hl, hpts⟩ := mem_pointConfigurations.1 hl
  obtain ⟨hemb, hdisj, hcls⟩ := mem_compatibleConfigurations.1 hl
  obtain ⟨J', hJ', hσ, hJ'O, h⟩ := exists_compatible_mem_nhds_forall_regular G' hE e U hU hcover h₀
    (fun S hS ↦ hemb hS) l.support.finite_toSet hdisj hO hlO hy 𝒰 h𝒰
  refine ⟨J', hJ', hσ, hJ'O, fun S hS ↦ (h S hS).1,
    mem_pointConfigurations.2 ⟨mem_compatibleConfigurations.2
      ⟨fun S hS ↦ (hemb hS).of_eqOn (h S hS).1, hdisj, ?_⟩, hpts⟩, ?_,
    fun T hT ↦ (h _ hT).2.2 T rfl⟩
  · rw [← hcls, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun S hS ↦ by rw [embeddedCurveClass_eq_of_eqOn (h S hS).1]
  · refine Finset.prod_ne_zero_iff.2 fun S hS ↦ ?_
    obtain ⟨hval, hsign, -⟩ := h S hS
    rw [hone S hS]
    by_cases hS₀ : S ∈ squareZeroTorusImages J' B⟪J'⟫
    · rw [embeddedCurveWeight_one_of_mem hS₀]
      split_ifs <;> simp
    · rw [embeddedCurveWeight_one_of_notMem hS₀]
      rw [mem_squareZeroTorusImages_iff_of_eqOn hE hval] at hS₀
      exact fun h ↦ hsign hS₀ (hind S hS hS₀)
        (SignType.coe_injective (h.trans SignType.coe_zero.symm))

end TauCeti.SmoothAlmostComplexStructure
