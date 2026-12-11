/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Basic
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

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 (the adjunction formula).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11, Theorem 11.11.
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Set Module AlgebraicTopology Topology
open scoped Manifold ContDiff

namespace TauCeti.EmbeddedPseudoholomorphicCurve

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the tube and the intersection form use the first.
attribute [local instance 1100] ModuleCat.instLinear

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

end TauCeti.EmbeddedPseudoholomorphicCurve
