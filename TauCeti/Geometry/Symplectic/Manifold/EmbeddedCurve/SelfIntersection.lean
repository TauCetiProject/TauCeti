/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Area
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle.FirstChernClass
public import TauCeti.Topology.VectorBundle.Thom.IntersectionPairing

/-!
# The self-intersection of an embedded pseudoholomorphic curve

Let `X` be a closed oriented four-manifold with an almost complex structure `J`, and let
`u : Σ → X` be an embedded `J`-holomorphic curve, with class `A = u_*[Σ] ∈ H₂(X; ℤ)`
(`TauCeti.EmbeddedPseudoholomorphicCurve.homologyClass`). The adjunction formula
`2g - 2 = A · A + κ · A` compares the self-intersection `A · A` with the normal bundle of the curve.
This file computes `A · A` from a tube around the curve: for a real vector bundle `V → Σ` of rank
two, such as the normal bundle, an open embedding `Φ : V → X` restricting to `u` on the zero
section and an integral Thom class `t` of `V`,

`A · A = ⟨e(t), i^![X]_ℤ⟩`

(`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self`), where `i^!` is the
shriek map of the tube (`TauCeti.tubeShriek`) and `i^![X]_ℤ = ±[Σ]_ℤ`
(`TauCeti.tubeShriek_intFundamentalClass_eq_or_eq_neg`). For the Thom class whose shriek map sends
`[X]_ℤ` to the integral fundamental class `[Σ]_ℤ` of the complex orientation of `Σ`, one of `t` and
`-t` (`TauCeti.exists_isThomClass_tubeShriek_intFundamentalClass_eq`), this is the Euler number
`⟨e(t), [Σ]_ℤ⟩` of `V`. It is the general self-intersection formula of
`TauCeti.Topology.VectorBundle.Thom.IntersectionPairing`, read on the class of the curve.

For the normal bundle `N_C` with the complex structure induced by `J`, this Euler number is the
**normal Chern number** `⟨c₁(N_C), [Σ]⟩`
(`TauCeti.EmbeddedPseudoholomorphicCurve.normalChernNumber`), defined here. For the curve of a
smooth pseudoholomorphic embedding `f` it is the first Chern number of the normal bundle of `f`
(`TauCeti.EmbeddedPseudoholomorphicCurve.normalChernNumber_ofSmoothEmbedding`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 (the adjunction formula).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11, Theorem 11.11.
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Set Module AlgebraicTopology Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.EmbeddedPseudoholomorphicCurve

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the tube and the intersection form use the first.
attribute [local instance 1100] ModuleCat.instLinear

/-- The tangent planes of an embedded pseudoholomorphic curve are invariant under `J`, so its
normal bundle inherits a complex structure
(`TauCeti.SmoothEmbedding.normalComplexStructure`). -/
theorem mapsTo_tangentRange_toSmoothEmbedding {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I ∞ X]
    {J : SmoothAlmostComplexStructure I X} (C : EmbeddedPseudoholomorphicCurve J)
    (hn : (∞ : ℕ∞ω) ≠ 0) (x : C.carrier) :
    MapsTo (J (C.toSmoothEmbedding x)) (C.toSmoothEmbedding.isImmersion.tangentRange x hn)
      (C.toSmoothEmbedding.isImmersion.tangentRange x hn) :=
  have : IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier := IsManifold.restrictScalars ℝ C.isManifold
  SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt hn
    (C.isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt x)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  (C : EmbeddedPseudoholomorphicCurve J)

/-- **The self-intersection of an embedded pseudoholomorphic curve is an Euler number.** Let `X`
be a closed oriented four-manifold and `u : Σ → X` an embedded pseudoholomorphic curve. For a real
vector bundle `V → Σ` of rank two, a tube `Φ : V → X` around `u` and an integral Thom class `t` of
`V`, the self-intersection of the class `A = u_*[Σ]` is the Euler number of `t` on the shriek image
of `[X]_ℤ`: `A · A = ⟨e(t), i^![X]_ℤ⟩`, where `i^![X]_ℤ = ±[Σ]_ℤ`. -/
theorem intersectionForm_homologyClass_self {n : ℕ} (o : HomologicalOrientation X E n)
    (hE : finrank ℝ E = n) (h : 2 + 2 = n) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : C.carrier → Type} [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommMonoid (V b)]
    [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)] [FiberBundle F V] [VectorBundle ℝ F V]
    {Φ : C(TotalSpace F V, X)} (hΦ : IsOpenEmbedding Φ)
    (hΦf : ∀ b, Φ (zeroSection F V b) = C.toContinuousMap b) (hF : finrank ℝ F = 2)
    {t : (thomPair F V).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2}
    (ht : IsThomClass F V (hF ▸ t)) :
    o.intersectionForm hE h C.homologyClass C.homologyClass =
      (TopCat.of C.carrier).singularKronecker ℤ 2
        (eulerClass (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) F V 2 t)
        (tubeShriek F V (𝟙_ (ModuleCat.{0} ℤ)) hΦ hΦf
          (isCompact_range C.toContinuousMap.continuous).isClosed 2 2 n h t
          (o.intFundamentalClass hE)) :=
  intersectionForm_self_eq_singularKronecker_eulerClass_tubeShriek o hE hΦ hΦf _ h hF
    (complexHomologicalOrientation C.carrier) Complex.finrank_real_complex ht
    C.uliftIntHomologyIso_homologyClass

section NormalChernNumber

variable [I.Boundaryless]

/-- The parametrizing Riemann surface of a curve, as a real smooth surface. -/
local instance (C : EmbeddedPseudoholomorphicCurve J) : IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier :=
  IsManifold.restrictScalars ℝ C.isManifold

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

/-- The **normal Chern number** `⟨c₁(N_C, J_N), [Σ]⟩` of an embedded pseudoholomorphic curve
`u : Σ → X` in an almost complex four-manifold: the first Chern number of its normal bundle
`N_C = u^* TX / TΣ`, with the complex structure `J_N` induced by `J`, on the fundamental class of
`Σ` for its complex orientation. -/
def normalChernNumber (hE : finrank ℝ E = 4) : ℤ :=
  have h0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  letI := C.toSmoothEmbedding.normalSpaceFiberBundle h0 hdim
  letI := C.toSmoothEmbedding.normalSpaceVectorBundle h0 hdim
  ((complexHomologicalOrientation C.carrier).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id C.carrier)
      (firstChernClass ℂ (C.toSmoothEmbedding.normalComplexStructure h0 J hdim
        (C.mapsTo_tangentRange_toSmoothEmbedding h0)).Fiber)).down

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
          (by simp [hE]) (C.mapsTo_tangentRange_toSmoothEmbedding (by simp))).Fiber)).down :=
  (rfl)

omit [CompactSpace X] in
/-- The normal Chern number of a curve, read on a smooth embedding equal to its parametrization. -/
private theorem normalChernNumber_eq_of_toSmoothEmbedding_eq (hE : finrank ℝ E = 4)
    {f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ C.carrier X} (h : C.toSmoothEmbedding = f)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ)
    (hf : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ C.carrier) J f) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    C.normalChernNumber hE =
      ((complexHomologicalOrientation C.carrier).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id C.carrier)
        (firstChernClass ℂ (f.normalComplexStructure hn J hdim fun x ↦
          SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt hn
            (hf.isPseudoholomorphicAt x)).Fiber)).down := by
  subst h
  exact C.normalChernNumber_def hE

omit [CompactSpace X] in
/-- **The normal Chern number of a smooth pseudoholomorphic embedding** `f` of a compact connected
Riemann surface `S` is the first Chern number of the normal bundle of `f`, with the complex
structure induced by `J`. -/
theorem normalChernNumber_ofSmoothEmbedding {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [CompactSpace S] [ConnectedSpace S]
    (f : SmoothEmbedding 𝓘(ℝ, ℂ) I ∞ S X)
    (hf : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f)
    (hE : finrank ℝ E = 4) :
    letI := f.normalSpaceFiberBundle (n := ∞) (by simp) (P := ℂ) (by simp [hE])
    letI := f.normalSpaceVectorBundle (n := ∞) (by simp) (P := ℂ) (by simp [hE])
    (ofSmoothEmbedding f hf).normalChernNumber hE =
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
        (firstChernClass ℂ (f.normalComplexStructure (by simp) J (P := ℂ) (by simp [hE])
          fun x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
            (hf.isPseudoholomorphicAt x)).Fiber)).down :=
  normalChernNumber_eq_of_toSmoothEmbedding_eq (ofSmoothEmbedding f hf) hE
    (toSmoothEmbedding_ofSmoothEmbedding f hf) (by simp) (by simp [hE]) hf

end NormalChernNumber

end TauCeti.EmbeddedPseudoholomorphicCurve
