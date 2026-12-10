/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.SelfIntersection
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Area
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Finiteness
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle.Adjunction
public import TauCeti.Geometry.Manifold.TubularNeighborhood.ThomClass
public import TauCeti.Topology.VectorBundle.Thom.IntegralCoefficients
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# The genus of an embedded pseudoholomorphic curve is bounded by its class

Let `X` be a closed almost complex four-manifold and `u : Σ → X` an embedded `J`-holomorphic curve
of genus `g`, in the class `A = u_*[Σ]`. The adjunction identity
`⟨c₁(TX, J), A⟩ = 2 - 2g + ⟨c₁(N_C, J_N), [Σ]⟩` relates the genus to the first Chern number of the
normal bundle `N_C` with its complex structure (the **normal Chern number**,
`TauCeti.EmbeddedPseudoholomorphicCurve.normalChernNumber`), and the self-intersection `A · A`
is the Euler number of `N_C` for the Thom class of a tube around the curve. This file connects the
two and bounds the genera of embedded curves by their classes.

* **Embedded curves are smooth embeddings.** By elliptic regularity the parametrization is smooth,
  so it is a smooth embedding (`TauCeti.EmbeddedPseudoholomorphicCurve.toSmoothEmbedding`), with
  the normal bundle, its complex structure and the tube of the tubular neighbourhood theorem.
* **The self-intersection is the normal Chern number up to sign.** The Thom class of the complex
  orientation of `N_C`, carried to integral coefficients
  (`TopPair.uliftIntCoeffMap`), is an integral Thom class whose Euler number on `[Σ]` is the normal
  Chern number. The self-intersection of `A` is its Euler number on the shriek image of `[X]`,
  which is `±[Σ]`, so `A · A = ±⟨c₁(N_C), [Σ]⟩`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_or_eq_neg`).
  Fixing the sign `+`, which needs the local comparison of the orientations of `Σ`, of `N_C` and of
  `X` through the tube, is not done here.
* **The adjunction identity in terms of the class**
  (`TauCeti.EmbeddedPseudoholomorphicCurve.singularKronecker_firstChernClass_homologyClass_eq`),
  for the complex orientation of `Σ`, which is its canonical homological orientation
  (`TauCeti.toHomologicalOrientation_orientation_ofComplexManifold`).
* **The genus bound.** Hence `2 g ≤ 2 + |A · A| + |⟨c₁(TX, J), A⟩|`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.two_mul_genus_le`), a bound depending only on `A`.
  With Gromov's finiteness of the classes of embedded curves of bounded area
  (`TauCeti.SmoothTwoForm.Tames.finite_setOf_embeddedCurveClass_abs_closedFormHomologyPeriod_le`),
  the genera of the embedded curves of area at most `R` are bounded
  (`TauCeti.EmbeddedPseudoholomorphicCurve.`
  `exists_forall_genus_le_of_abs_closedFormHomologyPeriod_le`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 (the adjunction formula).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11 (the self-intersection of a submanifold and the Euler class of its normal
  bundle).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Set Module AlgebraicTopology Topology
open scoped Manifold ContDiff

namespace TauCeti

section RiemannSurfaceOrientation

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  [IsManifold 𝓘(ℝ, ℂ) ∞ M]

private theorem orientation_reindex_finCongr {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    (j : SmoothAlmostComplexStructure I' N) {k₁ k₂ : ℕ} (h₁ : finrank ℝ E' = k₁)
    (h₂ : finrank ℝ E' = k₂) (e : k₁ = k₂) :
    (j.orientation h₁).reindex (finCongr e) = j.orientation h₂ := by
  subst e
  ext x
  simp

/-- The complex orientation of the almost complex structure of a Riemann surface is its canonical
homological orientation. -/
theorem toHomologicalOrientation_orientation_ofComplexManifold :
    ((SmoothAlmostComplexStructure.ofComplexManifold ℂ M).orientation
        Complex.finrank_real_complex).toHomologicalOrientation Complex.finrank_real_complex =
      complexHomologicalOrientation M := by
  rw [complexHomologicalOrientation_def,
    ← SmoothAlmostComplexStructure.orientation_ofComplexManifold, orientation_reindex_finCongr]

end RiemannSurfaceOrientation

namespace EmbeddedPseudoholomorphicCurve

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  (C : EmbeddedPseudoholomorphicCurve J)

/-- The parametrizing Riemann surface of a curve, as a real smooth surface. -/
local instance (C : EmbeddedPseudoholomorphicCurve J) : IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier :=
  IsManifold.restrictScalars ℝ C.isManifold

/-- **An embedded pseudoholomorphic curve is a smooth embedding.** Its parametrization, a `C¹`
embedding which is smooth by elliptic regularity, as a smooth embedding of the underlying real
surface. -/
def toSmoothEmbedding : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ C.carrier X where
  toContMDiffMap := ⟨C.toFun, C.contMDiff⟩
  isSmoothEmbedding_toFun :=
    ⟨C.contMDiff.isImmersion_of_injective_mfderiv (by simp)
      (C.isImmersion.mfderiv_injective one_ne_zero), C.isSmoothEmbedding.isEmbedding⟩

omit [CompactSpace X] in
@[simp]
theorem coe_toSmoothEmbedding : ⇑C.toSmoothEmbedding = C.toFun := (rfl)

omit [CompactSpace X] in
/-- The smooth embedding of an embedded pseudoholomorphic curve is pseudoholomorphic for the
complex structure of its Riemann surface. -/
theorem isPseudoholomorphic_toSmoothEmbedding :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ C.carrier) J
      C.toSmoothEmbedding :=
  C.isPseudoholomorphic

/-- The parametrizing Riemann surface of an embedded curve, a compact surface, has finite CW type,
so its genus is defined. -/
instance (C : EmbeddedPseudoholomorphicCurve J) : FiniteCWType C.carrier :=
  FiniteCWType.of_isManifold (I := 𝓘(ℝ, ℂ)) C.carrier

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

private theorem infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

omit [FiniteDimensional ℝ E] in
private theorem finrank_complex_eq_sub (hE : finrank ℝ E = 4) :
    finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by
  simp [hE]

/-- The **normal Chern number** `⟨c₁(N_C, J_N), [Σ]⟩` of an embedded pseudoholomorphic curve
`u : Σ → X` in an almost complex four-manifold: the first Chern number of its normal bundle
`N_C = u^* TX / TΣ`, with the complex structure `J_N` induced by `J`, on the fundamental class of
`Σ` for its complex orientation. -/
def normalChernNumber (hE : finrank ℝ E = 4) : ℤ :=
  letI := C.toSmoothEmbedding.normalSpaceFiberBundle infty_ne_zero (finrank_complex_eq_sub hE)
  letI := C.toSmoothEmbedding.normalSpaceVectorBundle infty_ne_zero (finrank_complex_eq_sub hE)
  ((complexHomologicalOrientation C.carrier).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id C.carrier)
      (firstChernClass ℂ (C.toSmoothEmbedding.normalComplexStructure infty_ne_zero J
        (finrank_complex_eq_sub hE) fun x ↦
          SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt infty_ne_zero
            (C.isPseudoholomorphic.isPseudoholomorphicAt x)).Fiber)).down

omit [CompactSpace X] in
/-- The normal Chern number is the first Chern number of the normal bundle of the curve, with its
complex structure, evaluated on the fundamental class of `Σ`. -/
theorem normalChernNumber_def (hE : finrank ℝ E = 4) :
    letI := C.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (by simp) (P := ℂ) (by simp [hE])
    letI := C.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (by simp) (P := ℂ) (by simp [hE])
    C.normalChernNumber hE =
      ((complexHomologicalOrientation C.carrier).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id C.carrier)
        (firstChernClass ℂ (C.toSmoothEmbedding.normalComplexStructure (by simp) J (P := ℂ)
          (by simp [hE]) fun x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt
            (by simp) (C.isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt x)).Fiber)
        ).down :=
  (rfl)

section SelfIntersection

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the tube and the intersection form use the first.
attribute [local instance 1100] ModuleCat.instLinear

/-- **The self-intersection of an embedded pseudoholomorphic curve is its normal Chern number, up
to sign.** -/
theorem intersectionForm_homologyClass_self_eq_or_eq_neg (o : HomologicalOrientation X E 4)
    (hE : finrank ℝ E = 4) :
    o.intersectionForm hE rfl C.homologyClass C.homologyClass = C.normalChernNumber hE ∨
      o.intersectionForm hE rfl C.homologyClass C.homologyClass = -C.normalChernNumber hE := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E X
  set f := C.toSmoothEmbedding
  have hdim := finrank_complex_eq_sub hE
  let := f.normalSpaceFiberBundle infty_ne_zero hdim
  let := f.normalSpaceVectorBundle infty_ne_zero hdim
  set JN := f.normalComplexStructure infty_ne_zero J hdim fun x ↦
    SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt infty_ne_zero
      (C.isPseudoholomorphic.isPseudoholomorphicAt x)
  have hF : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  set oN := JN.orientation hF
  set t₀ := (thomPair ℂ _).uliftIntCoeffMap 2 (oN.thomClass hF)
  have ht₀ := IsThomClass.uliftIntCoeffMap (B := C.carrier) (F := ℂ)
    (E := fun x ↦ f.isImmersion.NormalSpace x infty_ne_zero) hF (oN.isThomClass_thomClass hF)
  have hL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear :=
    Subsingleton.elim _ _
  set t := eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
      letI := L; (thomPair ℂ (fun x ↦ f.isImmersion.NormalSpace x infty_ne_zero)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2) hL) t₀
  have ht := isThomClass_eqToHom _ _ hL hF t₀ ht₀
  have hkron : (TopCat.of C.carrier).singularKronecker ℤ 2
      (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) ℂ _ 2 t)
      ((complexHomologicalOrientation C.carrier).intFundamentalClass Complex.finrank_real_complex) =
      C.normalChernNumber hE := by
    rw [singularKronecker_eulerClass_eqToHom _ _ hL t₀, normalChernNumber,
      JN.firstChernClass_fiber_eq_eulerClass ℂ hF, VectorBundleOrientation.eulerClass_def,
      ← uliftIntIso_hom_apply,
      ← HomologicalOrientation.evalFundamentalClass_singularCohomologyValueMap,
      ← singularCohomologyChainCoefficientMap_eulerClass_uliftIntCoeffMap,
      HomologicalOrientation.evalFundamentalClass_singularCohomologyChainCoefficientMap]
    -- The rest is stated for the `ℤ`-linear structure of a preadditive category.
    let : Linear ℤ (ModuleCat.{0} ℤ) := Linear.preadditiveIntLinear
    rw [TopCat.ofHom_id, TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply,
      HomologicalOrientation.intFundamentalClass_def, ← uliftIntHomologyIso_hom]
    rfl
  have hzero : ∀ b, f.tube hdim (zeroSection ℂ (fun x ↦ f.isImmersion.NormalSpace x infty_ne_zero)
      b) = C.toContinuousMap b := fun b ↦
    (f.tube_zeroSection hdim b).trans (by simp [f, coe_toContinuousMap])
  have hself := C.intersectionForm_homologyClass_self o hE rfl (f.isOpenEmbedding_tube hdim)
    hzero Complex.finrank_real_complex ht
  rcases tubeShriek_intFundamentalClass_eq_or_eq_neg o hE (f.isOpenEmbedding_tube hdim)
    hzero (isCompact_range C.toContinuousMap.continuous).isClosed
    Complex.finrank_real_complex (complexHomologicalOrientation C.carrier)
    Complex.finrank_real_complex rfl ht with h | h
  · exact Or.inl (by rw [hself, h, hkron])
  · exact Or.inr (by rw [hself, h, map_neg, hkron])

end SelfIntersection

section Genus

variable (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- **The adjunction identity of an embedded pseudoholomorphic curve**, in terms of its class
`A = u_*[Σ]` and its normal Chern number: `⟨c₁(TX, J), A⟩ = 2 - 2g + ⟨c₁(N_C, J_N), [Σ]⟩`, where
`g` is the genus of `Σ`. -/
theorem singularKronecker_firstChernClass_homologyClass_eq (hE : finrank ℝ E = 4) :
    (((TopCat.of X).singularKronecker ℤ 2
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom
          C.homologyClass).down =
      2 - 2 * (RiemannSurface.genus C.carrier : ℤ) + C.normalChernNumber hE := by
  have h :=
    C.toSmoothEmbedding.evalFundamentalClass_firstChernClass_eq_two_sub_two_mul_genus_add_normal
    infty_ne_zero (finrank_complex_eq_sub hE) C.isPseudoholomorphic Complex.finrank_real_complex
    ℂ G' (k' := ⊤)
  rw [toHomologicalOrientation_orientation_ofComplexManifold,
    HomologicalOrientation.evalFundamentalClass_apply] at h
  have hc : (⟨C.toSmoothEmbedding, C.toSmoothEmbedding.contMDiff.continuous⟩ :
      C(C.carrier, X)) = C.toContinuousMap :=
    ContinuousMap.ext fun _ ↦ by simp [coe_toContinuousMap]
  rw [hc] at h
  rw [homologyClass_def, normalChernNumber]
  exact h

/-- **The genus of an embedded curve is bounded by its class.** For an embedded pseudoholomorphic
curve of genus `g` in the class `A` of a closed almost complex four-manifold,
`2 g ≤ 2 + |A · A| + |⟨c₁(TX, J), A⟩|`. -/
theorem two_mul_genus_le (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4) :
    2 * (RiemannSurface.genus C.carrier : ℤ) ≤
      2 + |o.intersectionForm hE rfl C.homologyClass C.homologyClass| +
        |(((TopCat.of X).singularKronecker ℤ 2
          (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom
            C.homologyClass).down| := by
  have h := C.singularKronecker_firstChernClass_homologyClass_eq G' hE
  have hN : |o.intersectionForm hE rfl C.homologyClass C.homologyClass| =
      |C.normalChernNumber hE| := by
    rcases C.intersectionForm_homologyClass_self_eq_or_eq_neg o hE with h' | h' <;>
      simp [h']
  rw [hN]
  linarith [le_abs_self (C.normalChernNumber hE), neg_abs_le (((TopCat.of X).singularKronecker ℤ 2
    (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom
      C.homologyClass).down]

end Genus

/-- **Bounded genera below an area bound.** Let `X` be a closed almost complex four-manifold whose
almost complex structure `J` is tamed by a closed two-form `σ`. The genera of the embedded
`J`-holomorphic curves of area `|⟨[σ], [C]⟩| ≤ R` are bounded by a constant depending only on
`R`. -/
theorem exists_forall_genus_le_of_abs_closedFormHomologyPeriod_le
    {σ : closedForms I X 2} (hσ : SmoothTwoForm.Tames σ.val J) (hE : finrank ℝ E = 4) (R : ℝ) :
    ∃ G : ℕ, ∀ C : EmbeddedPseudoholomorphicCurve J,
      |closedFormHomologyPeriod σ ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom
        C.homologyClass)| ≤ R → RiemannSurface.genus C.carrier ≤ G := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (ℂ × ℂ)) := ⟨by simp [hE]⟩
  let o : HomologicalOrientation X E 4 := (J.orientation hE).toHomologicalOrientation hE
  let F : secondHomology X → ℤ := fun B ↦ 2 + |o.intersectionForm hE rfl B B| +
    |(((TopCat.of X).singularKronecker ℤ 2
      (firstChernClass (ℂ × ℂ) (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom B).down|
  obtain ⟨M, hM⟩ :=
    ((SmoothTwoForm.Tames.finite_setOf_embeddedCurveClass_abs_closedFormHomologyPeriod_le hσ
      R).image F).bddAbove
  refine ⟨M.toNat, fun C hC ↦ ?_⟩
  have hF : F C.homologyClass ≤ M :=
    hM ⟨_, ⟨range C.toFun, C.isEmbeddedPseudoholomorphicImage, embeddedCurveClass_range C, hC⟩, rfl⟩
  have hg := C.two_mul_genus_le (ℂ × ℂ) o hE
  simp only [F] at hF
  omega

end EmbeddedPseudoholomorphicCurve

end TauCeti
