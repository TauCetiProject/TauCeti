/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Genus
public import TauCeti.Topology.VectorBundle.Thom.Tube.Frame
import TauCeti.Geometry.Manifold.Complex.CoordinateDisc
import TauCeti.Geometry.Manifold.TubularNeighborhood.ThomClass
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle.Tube
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle
import TauCeti.Geometry.Symplectic.Manifold.Orientation
import TauCeti.Topology.VectorBundle.Complex.EulerClass
import TauCeti.Topology.VectorBundle.Complex.Orientation
import TauCeti.Topology.VectorBundle.Orientation.ComplexFiber

/-!
# The adjunction formula for embedded pseudoholomorphic curves

Let `X` be a closed four-manifold with an almost complex structure `J`, oriented by `J`, and let
`u : Σ → X` be an embedded `J`-holomorphic curve of genus `g`, in the class `A = u_*[Σ]`. This
file proves that the self-intersection of `A` is the first Chern number of the normal bundle
`N_C` with its complex structure,

`A · A = ⟨c₁(N_C), [Σ]⟩`

(`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_normalChernNumber`),
which fixes the sign left open in
`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_or_eq_neg`. With
the adjunction identity `⟨c₁(TX, J), A⟩ = 2 - 2g + ⟨c₁(N_C), [Σ]⟩` it gives the **adjunction
formula** `2 g - 2 = A · A + κ · A` for the canonical class `κ = -c₁(TX, J)`
(`TauCeti.EmbeddedPseudoholomorphicCurve.two_mul_genus_sub_two_eq`).

**The proof.** The self-intersection is the Euler number of the Thom class of the complex
orientation of `N_C`, paired with the shriek image of `[X]` under a tube `Φ : N_C → X`
(`TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self`). By the criterion
`TauCeti.VectorBundleOrientation.`
`tubeShriek_uliftIntCoeffMap_thomClass_intFundamentalClass_eq_of_frame`, that shriek image is
`[Σ]` once a framed chart `τ : ℂ × ℂ → X`, `(w, v) ↦ Φ (Ψ w v)`, carries the product of the
complex local orientations at the origin to the complex local orientation of `X`. Here `φ : ℂ → Σ`
is a coordinate disc (`TauCeti.exists_isOpenEmbedding_isPseudoholomorphicAt_zero`), an inverse
chart after a radial map, which is complex linear to first order at `0`, and `Ψ w : ℂ ≃ N_(φ w)`
a frame carrying the complex orientation of `ℂ` to that of the fibres. At the origin, `τ` is
complex linear along `ℂ × {0}`, and its fibre derivative is complex linear modulo the tangent plane
of the curve, for the complex structure of `N_(φ 0)` read on `ℂ` through `Ψ 0`, which orients `ℂ`
as usual. So `τ` preserves orientations at the origin
(`TauCeti.SmoothEmbedding.isOrientationPreservingAt_tube_frame`), and the Koszul sign
`(-1) ^ (2 · 2)` of the product orientation is `1`.

## Main results

* `TauCeti.EmbeddedPseudoholomorphicCurve.intersectionForm_homologyClass_self_eq_normalChernNumber`:
  `A · A = ⟨c₁(N_C), [Σ]⟩` for the complex orientation of `X`.
* `TauCeti.EmbeddedPseudoholomorphicCurve.two_mul_genus_sub_two_eq`: the adjunction formula
  `2 g - 2 = A · A - ⟨c₁(TX, J), A⟩`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 (the adjunction formula).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer (1982), §6 (the Thom class of a tube as the Poincaré dual of its core).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Set Module AlgebraicTopology Topology
open scoped Manifold ContDiff

namespace TauCeti

open SmoothAlmostComplexStructure

private theorem infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

/-- A map `φ : ℂ → S` into a Riemann surface that is pseudoholomorphic at `0` with injective
derivative there, and sends only `0` to `φ 0`, preserves the complex orientations at `0`, so it
carries the local orientation of `ℂ` at `0` to the complex local orientation of `S` at `φ 0`. -/
private theorem localHomologyMap_localOrientation_of_isPseudoholomorphicAt {S : Type}
    [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] (φ : C(ℂ, S)) (hφ : φ ⁻¹' {φ 0} ⊆ {0})
    (hφJ : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ S) φ 0)
    (hφinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0)) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) φ hφ (1 + 1)
        (Complex.orientation.localOrientation Complex.finrank_real_complex).val =
      (complexHomologicalOrientation S (φ 0)).val := by
  have key :=
    Manifold.Orientation.localHomologyMap_toHomologicalOrientation_of_isOrientationPreservingAt
      Complex.finrank_real_complex Complex.finrank_real_complex _ _ φ rfl hφ
      ((ofComplexManifold ℂ ℂ).isOrientationPreservingAt_orientation Complex.finrank_real_complex
        (J₂ := ofComplexManifold ℂ S) Complex.finrank_real_complex hφJ.mfderiv_apply_commute
        hφinj)
  rwa [toHomologicalOrientation_orientation_ofComplexManifold,
    toHomologicalOrientation_orientation_ofComplexManifold,
    complexHomologicalOrientation_complex_zero] at key

namespace EmbeddedPseudoholomorphicCurve

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  (C : EmbeddedPseudoholomorphicCurve J)

/-- The parametrizing Riemann surface of a curve, as a real smooth surface. -/
local instance (C : EmbeddedPseudoholomorphicCurve J) : IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier :=
  IsManifold.restrictScalars ℝ C.isManifold

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

/-- **The self-intersection of an embedded pseudoholomorphic curve is its normal Chern number.**
For an embedded pseudoholomorphic curve in the class `A` of a closed almost complex
four-manifold `X`, oriented by its almost complex structure, `A · A = ⟨c₁(N_C), [Σ]⟩`. -/
theorem intersectionForm_homologyClass_self_eq_normalChernNumber (hE : finrank ℝ E = 4) :
    ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl C.homologyClass
      C.homologyClass = C.normalChernNumber hE := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E X
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  set f := C.toSmoothEmbedding
  let := f.normalSpaceFiberBundle infty_ne_zero hdim
  let := f.normalSpaceVectorBundle infty_ne_zero hdim
  have hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x infty_ne_zero)
      (f.isImmersion.tangentRange x infty_ne_zero) := fun x ↦
    SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt infty_ne_zero
      (C.isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt x)
  set N : C.carrier → Type := fun x ↦ f.isImmersion.NormalSpace x infty_ne_zero
  set JN := f.normalComplexStructure infty_ne_zero J hdim hJ
  set oN := JN.orientation Complex.finrank_real_complex
  set oX := (J.orientation hE).toHomologicalOrientation hE
  set Φ := f.tube hdim
  have hΦ : IsOpenEmbedding Φ := f.isOpenEmbedding_tube hdim
  have hΦf : ∀ b, Φ (zeroSection ℂ N b) = C.toContinuousMap b := fun b ↦
    (f.tube_zeroSection hdim b).trans
      ((congrFun C.coe_toSmoothEmbedding b).trans (congrFun C.coe_toContinuousMap b).symm)
  -- A frame of `N_C` over a coordinate disc around a point `b` of the curve.
  obtain ⟨b⟩ := (inferInstance : Nonempty C.carrier)
  set e := trivializationAt ℂ N b
  obtain ⟨t, hto, hbt, σ, hσ⟩ := oN.exists_isOpen_map_orientation b
  obtain ⟨φ, hφ, hφ0, hφU, hφJ, hφinj⟩ := exists_isOpenEmbedding_isPseudoholomorphicAt_zero b
    (Filter.inter_mem (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' b))
      (hto.mem_nhds hbt))
  have hφe : ∀ w, φ w ∈ e.baseSet := fun w ↦ (hφU ⟨w, rfl⟩).1
  let Ψ : ∀ w, ℂ ≃L[ℝ] N (φ w) := fun w ↦ σ.trans (e.continuousLinearEquivAt ℝ (φ w) (hφe w)).symm
  have hΨ : Continuous fun q : ℂ × ℂ ↦ TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2) :=
    e.continuousOn_symm.comp_continuous ((φ.continuous.comp continuous_fst).prodMk
      (σ.continuous.comp continuous_snd)) fun q ↦ ⟨hφe q.1, mem_univ _⟩
  have hoΨ : Complex.orientation.map (Fin 2) (Ψ 0).toLinearEquiv = oN (φ 0) :=
    hσ _ (hφe 0) (hφU ⟨0, rfl⟩).2
  have hX : ∀ hτ, localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (Φ.comp ⟨_, hΨ⟩) (S := {0})
      (T := {C.toContinuousMap (φ 0)}) hτ (1 + 1 + 2)
      (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_prod_singleton.ge : ({0} : Set (ℂ × ℂ)) ⊆ {0} ×ˢ {0}) (1 + 1 + 2)
        (localHomologyCross {0} {0} (1 + 1) 2
          ((Complex.orientation.localOrientation Complex.finrank_real_complex).val ⊗ₜ
            (Complex.orientation.localOrientation Complex.finrank_real_complex).val))) =
      (oX (C.toContinuousMap (φ 0))).val := by
    intro hτ
    subst hφ0
    have hfib : ∀ q : ℂ × ℂ, (e (TotalSpace.mk' ℂ (φ q.1) (Ψ q.1 q.2))).2 = σ q.2 := fun q ↦ by
      simp only [Ψ, ContinuousLinearEquiv.trans_apply]
      rw [Trivialization.symm_continuousLinearEquivAt_eq _ (hφe q.1), Trivialization.symmL_apply,
        e.apply_mk_symm (hφe q.1)]
      exact hφe q.1
    -- The framed chart preserves orientations at the origin, so it carries the product of the
    -- complex local orientations of `ℂ` to the Koszul sign `(-1) ^ (2 * 2) = 1` times the complex
    -- local orientation of `X`.
    open Manifold.Orientation in
    have key := localHomologyMap_prod_toHomologicalOrientation_of_isOrientationPreservingAt
        (m := 1) (k := 1) (x₁ := 0) (x₂ := 0) Complex.finrank_real_complex
        Complex.finrank_real_complex (show finrank ℝ E = 1 + 1 + 1 + 1 by rw [hE]) _ _
        (J.orientation hE) (Φ.comp ⟨_, hΨ⟩)
        ((congrArg Φ (congrArg (TotalSpace.mk' ℂ (φ 0)) (map_zero (Ψ 0)))).trans (hΦf (φ 0))) hτ
        (f.isOrientationPreservingAt_tube_frame hdim hE C.isPseudoholomorphic_toSmoothEmbedding φ
          hφJ hφinj σ Ψ hΨ hfib hoΨ)
    rw [HomologicalOrientation.coe_prod_apply,
      toHomologicalOrientation_orientation_ofComplexManifold,
      complexHomologicalOrientation_complex_zero,
      Manifold.Orientation.toHomologicalOrientation_model_zero,
      show (-1 : ℤ) ^ ((1 + 1) * (1 + 1)) = 1 by norm_num, one_smul] at key
    exact key
  have hsh :=
    oN.tubeShriek_uliftIntCoeffMap_thomClass_intFundamentalClass_eq_of_frame (k := 1) oX hE hΦ hΦf
      (complexHomologicalOrientation C.carrier) Complex.finrank_real_complex
      Complex.orientation Complex.finrank_real_complex φ (fun _ h ↦ hφ.injective h) Ψ hΨ hoΨ
      (localHomologyMap_localOrientation_of_isPseudoholomorphicAt φ (fun _ h ↦ hφ.injective h) hφJ
        hφinj) hX
  -- So the self-intersection is the Euler number of the Thom class of `oN`, read in `ULift ℤ`.
  have hL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear :=
    Subsingleton.elim _ _
  set u := oN.thomClass Complex.finrank_real_complex
  have ht := isThomClass_eqToHom _ _ hL Complex.finrank_real_complex
    ((thomPair ℂ N).uliftIntCoeffMap 2 u)
    (IsThomClass.uliftIntCoeffMap Complex.finrank_real_complex
      (oN.isThomClass_thomClass Complex.finrank_real_complex))
  rw [C.intersectionForm_homologyClass_self oX hE rfl hΦ hΦf Complex.finrank_real_complex ht, hsh,
    singularKronecker_eulerClass_eqToHom _ _ hL,
    singularKronecker_eulerClass_uliftIntCoeffMap_intFundamentalClass, normalChernNumber_def,
    JN.firstChernClass_fiber_eq_eulerClass ℂ Complex.finrank_real_complex,
    VectorBundleOrientation.eulerClass_def]

variable (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- **The adjunction formula.** For an embedded pseudoholomorphic curve of genus `g` in the class
`A` of a closed almost complex four-manifold, oriented by its almost complex structure,
`2 g - 2 = A · A - ⟨c₁(TX, J), A⟩`, that is `2 g - 2 = A · A + κ · A` for the canonical class
`κ = -c₁(TX, J)`. -/
theorem two_mul_genus_sub_two_eq (hE : finrank ℝ E = 4) :
    2 * (RiemannSurface.genus C.carrier : ℤ) - 2 =
      ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl C.homologyClass
          C.homologyClass -
        (((TopCat.of X).singularKronecker ℤ 2
          (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom
            C.homologyClass).down := by
  rw [C.intersectionForm_homologyClass_self_eq_normalChernNumber hE,
    C.singularKronecker_firstChernClass_homologyClass_eq G' hE]
  ring

end EmbeddedPseudoholomorphicCurve

end TauCeti
