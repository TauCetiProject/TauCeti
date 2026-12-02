/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.SecondPage
public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation
public import TauCeti.Geometry.Manifold.Morse.DG.LocalSystem

/-!
# The second page of the index spectral sequence of the DG Morse complex

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient `X` satisfying the Morse–Smale condition, and let `S` be a twisting chain system on
the spaces of broken trajectories, graded by the Morse index, that gives each trajectory between
critical points of consecutive index its sign. Its Barraud–Cornea cocycle is evaluated into the
chains on the Moore loops of a space `Y` at `y₀` through a map `θ : M → Y` sending every critical
point to `y₀`. For a DG local system `𝓕` on `(Y, y₀)`, the index filtration of the DG Morse complex
`𝓕 ⊗ ⟨Crit f⟩` has a spectral sequence, whose second page is the homology of the complex
`TauCeti.TwistingCocycle.indexCohomologyComplex` of families indexed by the critical points with
values in the homology `H^k(𝓕)`
(`TauCeti.TwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology`).
This file identifies that complex with the Morse complex with local coefficients, so that the
second page is Morse homology with coefficients in the homology of `𝓕`:
`E²_{p,q} ≅ H_p(M; θ^* H_q(𝓕))` in the homological grading of the source.

The coefficients are a local system `L` on `Y` together with an identification `e` of its fibre at
`y₀`, with its monodromy representation, with `H^k(𝓕)`, with its representation of the
fundamental group (`TauCeti.IsDGRightModule.cohomologyGradingRepresentation`).

* **The entries.** Under `e`, the entry of `indexCohomologyComplex` between critical points of
  consecutive index is `(-1)^k` times the action of the entry of the Barraud–Cornea cocycle on the
  fibre of `L` (`TauCeti.TwistingCocycle.symm_indexCohomologyD_apply`). These actions form the
  twisted differential of the cocycle on the fibre `L(y₀)`, which the transport of the fibres
  along `θ x = y₀` carries to the Morse boundary with coefficients in `θ^* L`
  (`IsMorseSmale.criticalPointsFiberTransportEquiv_twistedDifferential_eq_twistedMorseBoundary`).
* **The terms.** In degree `q`, the families indexed by the critical points of index `q` with
  values in `H^k(𝓕)` are identified, through `e`, extension by zero
  (`TauCeti.indexExtendEquivTwistedTotalGrading`) and the transport along `θ x = y₀`, with the
  families supported on the critical points of index `q` with values in the fibres of `θ^* L`
  (`TauCeti.indexCohomologyEquivTwistedMorseGrading`), and this identification carries the
  differential of `indexCohomologyComplex` to `(-1)^k` times the Morse boundary
  (`IsMorseSmale.coe_indexCohomologyEquivTwistedMorseGrading_indexCohomologyD`).
* **The homology.** Twisting these identifications by the signs `(-1)^{k q}` makes them commute
  with the differentials, so the homology of `indexCohomologyComplex` in degree `q` is the Morse
  homology with coefficients in `θ^* L` in degree `q`, the cohomology of
  `TauCeti.IsAdaptedPseudoGradient.twistedMorseComplex` in degree `-q`
  (`IsMorseSmale.indexCohomologyComplexHomologyIso`).
* **The second page.** The object at `(a, b)` of the second page is therefore the Morse homology
  in degree `b + 1` with coefficients in `θ^* L`, for `L` with fibre `H^{a + 2b + 1}(𝓕)`
  (`IsMorseSmale.dgMorseSpectralSequenceSecondPageXIso`). On a path-connected `Y` such a local
  system always exists, the local system of the representation `H^k(𝓕)`
  (`IsMorseSmale.dgMorseSpectralSequenceSecondPageXIsoOfRepresentation`). When `Y = M` and `θ` is
  homotopic to the identity, as for the collapse of a tree through the critical points followed by
  a homotopy inverse, the pullback is removed: the second page is the Morse homology of `M` with
  coefficients in `L` itself (`IsMorseSmale.dgMorseSpectralSequenceSecondPageXIsoOfHomotopy`).

## Main definitions

* `TauCeti.indexCohomologyEquivTwistedMorseGrading`: the identification of the terms of
  `indexCohomologyComplex` with the chains of the Morse complex with coefficients in `θ^* L`.

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `indexCohomologyComplexXIso`: the identification of the terms twisted by the signs
  `(-1)^{k q}`, which commutes with the differentials (`indexCohomologyComplexXIso_hom_comp_d`).
* `indexCohomologyComplexHomologyIso`: the homology of `indexCohomologyComplex` is the Morse
  homology with coefficients in `θ^* L`; it is induced by `indexCohomologyComplexXIso`
  (`homologyπ_indexCohomologyComplexHomologyIso_hom`).
* `dgMorseSpectralSequenceSecondPageXIso`: the second page of the index spectral sequence of the
  DG Morse complex is Morse homology with coefficients in `θ^* L`.
* `dgMorseSpectralSequenceSecondPageXIsoOfRepresentation`,
  `dgMorseSpectralSequenceSecondPageXIsoOfHomotopy`: the same with the local system of the
  representation `H^k(𝓕)`, and with `θ` homotopic to the identity.

## Main results

* `IsMorseSmale.coe_indexCohomologyEquivTwistedMorseGrading_indexCohomologyD`: the identification
  carries the differential of `indexCohomologyComplex` to `(-1)^k` times the Morse boundary.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.38 and Theorem 3.39.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3 and Section 4.2.
-/

public section

open CategoryTheory MulOpposite Set
open scoped ContDiff Manifold

universe u w

namespace TauCeti

section Coefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ}
  {Y : TopCat.{u}} {θ : C(M, Y)} {y₀ : Y} {R : Type u} [CommRing R]
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (𝓕 : DGLocalSystem.{w} Y y₀ R) {k : ℤ} (L : LocalCoefficientSystem.{u, u, w} R Y)
  (e : (L.monodromyRepresentation y₀).Equiv (𝓕.isDGRightModule.cohomologyGradingRepresentation k))

/-! ### The terms -/

/-- **The terms of the classical complex as chains of the Morse complex.** A family `c` indexed by
the critical points of Morse index `q` with values in `H^k(𝓕)` goes, through the identification
`e` of `H^k(𝓕)` with the fibre at `y₀` of a local system `L` and the transport along `θ x = y₀`
(`TauCeti.criticalPointsFiberTransportEquiv`), to the family supported on the critical points of
index `q` with values in the fibres of `θ^* L`: a chain of degree `-q` of the Morse complex with
coefficients in `θ^* L`. -/
noncomputable def indexCohomologyEquivTwistedMorseGrading (q : ℤ) :
    ({x : criticalPoints 𝓘(ℝ, E) f // (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = q} →
        𝓕.isDGRightModule.cohomologyGrading k) ≃ₗ[R]
      twistedMorseGrading (E := E) f
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) (-q) :=
  LinearEquiv.piCongrRight (fun _ ↦ e.toLinearEquiv.symm) ≪≫ₗ
    indexExtendEquivTwistedTotalGrading (fun _ ↦ by omega) ≪≫ₗ
      (criticalPointsFiberTransportEquiv hθ L).ofSubmodules _ _
        (map_twistedTotalGrading_criticalPointsFiberTransportEquiv_eq_twistedMorseGrading hθ L (-q))

/-- The identification of the terms of the classical complex with the chains of the Morse complex
extends a family by zero, reads it through `e` and transports it along `θ x = y₀`. -/
theorem coe_indexCohomologyEquivTwistedMorseGrading_apply {q : ℤ}
    (c : {x : criticalPoints 𝓘(ℝ, E) f // (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = q} →
      𝓕.isDGRightModule.cohomologyGrading k) :
    (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q c :
        (p : criticalPoints 𝓘(ℝ, E) f) →
          ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
            (FundamentalGroupoid.mk (p : M))) =
      criticalPointsFiberTransportEquiv hθ L
        (indexExtend R _ (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
          q fun x ↦ e.toLinearEquiv.symm (c x)) := by
  rw [indexCohomologyEquivTwistedMorseGrading, LinearEquiv.trans_apply,
    LinearEquiv.ofSubmodules_apply, LinearEquiv.trans_apply,
    coe_indexExtendEquivTwistedTotalGrading_apply]
  -- `LinearEquiv.piCongrRight` applies `e⁻¹` to each value of the family, by definition.
  rfl

/-- The identification of the terms of the classical complex with the chains of the Morse complex,
at a critical point of index `q`: the transport along `θ x = y₀` of the value of the family read
through `e`. -/
theorem coe_indexCohomologyEquivTwistedMorseGrading_apply_of_eq {q : ℤ}
    (c : {x : criticalPoints 𝓘(ℝ, E) f // (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = q} →
      𝓕.isDGRightModule.cohomologyGrading k) {x : criticalPoints 𝓘(ℝ, E) f}
    (hx : (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = q) :
    (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q c :
        (p : criticalPoints 𝓘(ℝ, E) f) →
          ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
            (FundamentalGroupoid.mk (p : M))) x =
      LocalCoefficientSystem.transport L ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))
        (e.toLinearEquiv.symm (c ⟨x, hx⟩)) := by
  rw [coe_indexCohomologyEquivTwistedMorseGrading_apply, criticalPointsFiberTransportEquiv_apply,
    indexExtend_apply_of_eq (x := x) _ hx]

/-- The identification of the terms of the classical complex with the chains of the Morse complex
vanishes at the critical points whose index is not `q`. -/
theorem coe_indexCohomologyEquivTwistedMorseGrading_apply_of_ne {q : ℤ}
    (c : {x : criticalPoints 𝓘(ℝ, E) f // (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = q} →
      𝓕.isDGRightModule.cohomologyGrading k) {x : criticalPoints 𝓘(ℝ, E) f}
    (hx : (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) ≠ q) :
    (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q c :
        (p : criticalPoints 𝓘(ℝ, E) f) →
          ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
            (FundamentalGroupoid.mk (p : M))) x = 0 :=
  (mem_twistedMorseGrading_iff.mp (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q c).property)
    x (by omega)

/-- The inverse of the identification of the terms of the classical complex with the chains of the
Morse complex reads a chain at a critical point of index `q`, transports it back along
`θ x = y₀` and applies `e`. -/
theorem indexCohomologyEquivTwistedMorseGrading_symm_apply {q : ℤ}
    (g : twistedMorseGrading (E := E) f
      ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) (-q))
    (x : {x : criticalPoints 𝓘(ℝ, E) f // (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = q}) :
    (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q).symm g x =
      e ((LocalCoefficientSystem.transport L
        ((Path.Homotopic.Quotient.refl y₀).cast rfl (hθ x))).symm
          ((g : (p : criticalPoints 𝓘(ℝ, E) f) →
            ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
              (FundamentalGroupoid.mk (p : M))) x)) := by
  -- Write `g` as the image of a family `c` and read off its value at `x`.
  obtain ⟨c, rfl⟩ := (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q).surjective g
  rw [LinearEquiv.symm_apply_apply,
    coe_indexCohomologyEquivTwistedMorseGrading_apply_of_eq hθ 𝓕 L e c x.property,
    LinearEquiv.symm_apply_apply, Representation.Equiv.coe_symm,
    Representation.Equiv.apply_symm_apply]

/-! ### The differential -/

namespace IsAdaptedPseudoGradient.IsMorseSmale

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} {hX : IsAdaptedPseudoGradient f X}
  {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (𝔬 : MorseOrientation f X)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))

include h hS in
/-- **The classical complex is the Morse complex with local coefficients, up to sign.** The
identification `indexCohomologyEquivTwistedMorseGrading` of the families indexed by the critical
points with values in `H^k(𝓕)` with the chains of the Morse complex with coefficients in `θ^* L`
carries the differential `indexCohomologyD` of the classical complex of the Barraud–Cornea
cocycle to `(-1)^k` times the Morse boundary with coefficients in `θ^* L`. -/
theorem coe_indexCohomologyEquivTwistedMorseGrading_indexCohomologyD (q : ℤ)
    (c : {x : criticalPoints 𝓘(ℝ, E) f // (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = q + 1} →
      𝓕.isDGRightModule.cohomologyGrading k) :
    (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexCohomologyD 𝓕.isDGRightModule k q c) :
          (p : criticalPoints 𝓘(ℝ, E) f) →
            ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
              (FundamentalGroupoid.mk (p : M))) =
      k.negOnePow • hX.twistedMorseBoundary 𝔬
        ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) hf
          (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e (q + 1) c) := by
  -- The family `c` read through `e` and extended by zero is a chain `g` of degree `-(q + 1)` of the
  -- twisted complex of the fibre `L(y₀)`, on which the Morse boundary is the twisted differential.
  have hg := (indexExtendEquivTwistedTotalGrading (R := R)
    (ind' := fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
    (n := -(q + 1)) (fun _ ↦ by omega) fun x ↦ e.toLinearEquiv.symm (c x)).property
  rw [coe_indexExtendEquivTwistedTotalGrading_apply] at hg
  rw [coe_indexCohomologyEquivTwistedMorseGrading_apply,
    coe_indexCohomologyEquivTwistedMorseGrading_apply,
    ← h.criticalPointsFiberTransportEquiv_twistedDifferential_eq_twistedMorseBoundary hf hdense hθ
      hc S 𝔬 hS L, ← map_zsmul_unit]
  refine congrArg _ (funext fun y ↦ ?_)
  by_cases hy : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) = q
  · -- Only the critical points of index `q + 1` contribute to the twisted differential of `g`.
    rw [indexExtend_apply_of_eq (x := y) _ hy, Representation.Equiv.coe_symm,
      TwistingCocycle.symm_indexCohomologyD_apply, Pi.smul_apply,
      twistedDifferential_trivialGrading_apply, LinearMap.zero_apply, zero_add,
      ← Fintype.sum_subtype_add_sum_subtype
        (fun p : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = q + 1),
      Fintype.sum_eq_zero (fun p : {p : criticalPoints 𝓘(ℝ, E) f //
          ¬(manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = q + 1} ↦ _)
        fun p ↦ by rw [indexExtend_apply_of_ne (x := p.val) _ p.property, smul_zero],
      add_zero]
    refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [indexExtend_apply_of_eq (x := x.val) _ x.property, op_smul_eq_classicalAction]
  · -- The twisted differential of `g` has degree `-q`, so it vanishes off the index `q`.
    rcases (mem_trivialGrading_iff R _).1 (mem_twistedTotalGrading_iff.1
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedDifferential_mem_twistedTotalGrading 0
        (isDGRightModule_fiber L).isHomogeneous hg) y) with hy' | hy'
    · omega
    · rw [indexExtend_apply_of_ne (x := y) _ hy, Pi.smul_apply, hy', smul_zero]

/-! ### The homology -/

include h hS in
/-- The identification `indexCohomologyEquivTwistedMorseGrading` in degree `q`, twisted by the sign
`(-1)^{k q}`, as an isomorphism of the terms of the classical complex and of the Morse complex. -/
noncomputable def indexCohomologyComplexXIso (q : ℤ) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexCohomologyComplex 𝓕.isDGRightModule k).X q ≅
      (hX.twistedMorseComplex 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero hf hdense hθ hc S 𝔬
          hS L)).X (-q) :=
  (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q ≪≫ₗ
    (twistedMorseComplexXEquiv hf _ (-q)).symm ≪≫ₗ
      DistribMulAction.toLinearEquiv R _ (k * q).negOnePow).toModuleIso

/-- On families, the sign-twisted identification of the terms in degree `q` is `(-1)^{k q}` times
`indexCohomologyEquivTwistedMorseGrading`. -/
theorem coe_twistedMorseComplexXEquiv_indexCohomologyComplexXIso_hom (q : ℤ)
    (c : {x : criticalPoints 𝓘(ℝ, E) f // (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) = q} →
      𝓕.isDGRightModule.cohomologyGrading k) :
    (twistedMorseComplexXEquiv hf _ (-q)
        ((indexCohomologyComplexXIso hθ 𝓕 L e h hf hdense hc S 𝔬 hS q).hom c) :
          (p : criticalPoints 𝓘(ℝ, E) f) →
            ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
              (FundamentalGroupoid.mk (p : M))) =
      (k * q).negOnePow • (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q c :
        (p : criticalPoints 𝓘(ℝ, E) f) →
          ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L).obj
            (FundamentalGroupoid.mk (p : M))) := by
  -- The component of the isomorphism is, by definition, the sign times the inverse of
  -- `twistedMorseComplexXEquiv` applied to `indexCohomologyEquivTwistedMorseGrading`.
  have hiso : (indexCohomologyComplexXIso hθ 𝓕 L e h hf hdense hc S 𝔬 hS q).hom c =
      (k * q).negOnePow • (twistedMorseComplexXEquiv hf _ (-q)).symm
        (indexCohomologyEquivTwistedMorseGrading hθ 𝓕 L e q c) := (rfl)
  rw [hiso, map_zsmul_unit, LinearEquiv.apply_symm_apply, Submodule.coe_smul_of_tower]

include h hS in
/-- The sign-twisted identifications of the terms commute with the differentials. -/
theorem indexCohomologyComplexXIso_hom_comp_d (i j : ℤ) (hij : i = j + 1) :
    (indexCohomologyComplexXIso hθ 𝓕 L e h hf hdense hc S 𝔬 hS i).hom ≫
        (hX.twistedMorseComplex 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) hf
          (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero hf hdense hθ hc S 𝔬
            hS L)).d (-i) (-j) =
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexCohomologyComplex
          𝓕.isDGRightModule k).d i j ≫
        (indexCohomologyComplexXIso hθ 𝓕 L e h hf hdense hc S 𝔬 hS j).hom := by
  subst hij
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ (twistedMorseComplexXEquiv hf _ (-j)).injective
    (Subtype.ext ?_))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [(hX.barraudCorneaCocycle hf hdense hθ hc S).indexCohomologyComplex_d_hom_apply
      𝓕.isDGRightModule k j c,
    twistedMorseComplexXEquiv_d_of_add_one_eq hf _ (by ring),
    coe_twistedMorseComplexXEquiv_indexCohomologyComplexXIso_hom hθ 𝓕 L e h hf hdense hc S 𝔬 hS
      (j + 1) c,
    coe_twistedMorseComplexXEquiv_indexCohomologyComplexXIso_hom,
    coe_indexCohomologyEquivTwistedMorseGrading_indexCohomologyD hθ 𝓕 L e h hf hdense hc S 𝔬 hS j
      c]
  -- The differential of the classical complex is `(-1)^k` times the Morse boundary, and
  -- `(-1)^{k (j + 1)} = (-1)^{k j} (-1)^k`, so the signs on both sides agree.
  rw [map_zsmul_unit, smul_smul, mul_add, mul_one, Int.negOnePow_add]

include h hS in
/-- **The homology of the classical complex is Morse homology with local coefficients.** The
homology in degree `q` of the classical complex `indexCohomologyComplex` of the Barraud–Cornea
cocycle on `H^k(𝓕)` is isomorphic to the Morse homology in degree `q` with coefficients in
`θ^* L`, the cohomology in degree `-q` of the Morse complex with coefficients in `θ^* L`, for a
local system `L` whose fibre at `y₀` is identified with `H^k(𝓕)` as a representation of the
fundamental group. -/
noncomputable def indexCohomologyComplexHomologyIso (q : ℤ) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexCohomologyComplex
        𝓕.isDGRightModule k).homology q ≅
      (hX.twistedMorseComplex 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero hf hdense hθ hc S 𝔬
          hS L)).homology (-q) :=
  HomologicalComplex.homologyIsoSc' _ (q + 1) q (q - 1) (ChainComplex.prev ℤ q)
      (ChainComplex.next ℤ q) ≪≫
    ShortComplex.homologyMapIso (ShortComplex.isoMk
      (indexCohomologyComplexXIso hθ 𝓕 L e h hf hdense hc S 𝔬 hS (q + 1))
      (indexCohomologyComplexXIso hθ 𝓕 L e h hf hdense hc S 𝔬 hS q)
      (indexCohomologyComplexXIso hθ 𝓕 L e h hf hdense hc S 𝔬 hS (q - 1))
      (indexCohomologyComplexXIso_hom_comp_d hθ 𝓕 L e h hf hdense hc S 𝔬 hS _ _ rfl)
      (indexCohomologyComplexXIso_hom_comp_d hθ 𝓕 L e h hf hdense hc S 𝔬 hS _ _ (by ring))) ≪≫
    (HomologicalComplex.homologyIsoSc' _ (-(q + 1)) (-q) (-(q - 1))
      (by rw [CochainComplex.prev]; ring) (by rw [CochainComplex.next]; ring)).symm

include h hS in
/-- The isomorphism `indexCohomologyComplexHomologyIso` is induced by the sign-twisted
identifications `indexCohomologyComplexXIso` of the terms: it sends the class of a cycle of the
classical complex in degree `q` to the class of its image in the Morse complex. -/
theorem homologyπ_indexCohomologyComplexHomologyIso_hom (q : ℤ) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexCohomologyComplex
        𝓕.isDGRightModule k).homologyπ q ≫
        (indexCohomologyComplexHomologyIso hθ 𝓕 L e h hf hdense hc S 𝔬 hS q).hom =
      (hX.twistedMorseComplex 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero hf hdense hθ hc S 𝔬
          hS L)).liftCycles
        (((hX.barraudCorneaCocycle hf hdense hθ hc S).indexCohomologyComplex
          𝓕.isDGRightModule k).iCycles q ≫
            (indexCohomologyComplexXIso hθ 𝓕 L e h hf hdense hc S 𝔬 hS q).hom)
        (-(q - 1)) (by rw [CochainComplex.next]; ring)
        (by rw [Category.assoc, indexCohomologyComplexXIso_hom_comp_d hθ 𝓕 L e h hf hdense hc S 𝔬 hS
          q (q - 1) (by ring), HomologicalComplex.iCycles_d_assoc, Limits.zero_comp]) ≫
      (hX.twistedMorseComplex 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero hf hdense hθ hc S 𝔬
          hS L)).homologyπ (-q) := by
  simp only [indexCohomologyComplexHomologyIso, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.π_homologyIsoSc'_hom_assoc, ShortComplex.homologyMapIso_hom,
    ShortComplex.homologyπ_naturality_assoc, HomologicalComplex.π_homologyIsoSc'_inv]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (HomologicalComplex.iCycles _ _)]
  simp

include h hS in
/-- **The second page of the index spectral sequence of the DG Morse complex is Morse homology
with local coefficients.** The object at `(a, b)` of the second page (page `3` in Mathlib's
numbering) of the index spectral sequence of the DG Morse complex with coefficients in a DG local
system `𝓕` is isomorphic to the Morse homology in degree `b + 1` with coefficients in `θ^* L`,
for a local system `L` whose fibre at `y₀` is identified with `H^{a + 2b + 1}(𝓕)` as a
representation of the fundamental group. In the homological grading of the source, with
`p = b + 1` and `q = -(a + 2b + 1)`, this is `E²_{p,q} ≅ H_p(M; θ^* H_q(𝓕))`. -/
noncomputable def dgMorseSpectralSequenceSecondPageXIso [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
    {a b : ℤ} (e : (L.monodromyRepresentation y₀).Equiv
      (𝓕.isDGRightModule.cohomologyGradingRepresentation (a + 2 * b + 1))) :
    (((hX.barraudCorneaCocycle hf hdense hθ hc S).indexSpectralSequence 𝓕.differential
        𝓕.isDGRightModule).page 3).X (a, b) ≅
      (hX.twistedMorseComplex 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj L) hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero hf hdense hθ hc S 𝔬
          hS L)).homology (-(b + 1)) :=
  (hX.barraudCorneaCocycle hf hdense hθ hc S).indexSpectralSequenceSecondPageXIsoCohomology
      𝓕.isDGRightModule a b ≪≫
    indexCohomologyComplexHomologyIso hθ 𝓕 L e h hf hdense hc S 𝔬 hS (b + 1)

include h hS in
/-- The second-page isomorphism with coefficients in `θ^* L` is the second-page isomorphism
`indexSpectralSequenceSecondPageXIsoCohomology` with coefficients in `H(𝓕)` followed by
`indexCohomologyComplexHomologyIso`. -/
theorem dgMorseSpectralSequenceSecondPageXIso_eq [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
    {a b : ℤ} (e : (L.monodromyRepresentation y₀).Equiv
      (𝓕.isDGRightModule.cohomologyGradingRepresentation (a + 2 * b + 1))) :
    dgMorseSpectralSequenceSecondPageXIso hθ 𝓕 L h hf hdense hc S 𝔬 hS e =
      (hX.barraudCorneaCocycle hf hdense hθ hc S).indexSpectralSequenceSecondPageXIsoCohomology
          𝓕.isDGRightModule a b ≪≫
        indexCohomologyComplexHomologyIso hθ 𝓕 L e h hf hdense hc S 𝔬 hS (b + 1) :=
  (rfl)

include h hS in
/-- **The second page with coefficients in the local system of `H^k(𝓕)`.** On a path-connected
space `Y`, the representation of the fundamental group on `H^{a + 2b + 1}(𝓕)` is the monodromy of
its local system (`TauCeti.LocalCoefficientSystem.ofRepresentation`), so the object at `(a, b)` of
the second page of the index spectral sequence of the DG Morse complex is the Morse homology in
degree `b + 1` with coefficients in the pullback along `θ` of that local system. -/
noncomputable def dgMorseSpectralSequenceSecondPageXIsoOfRepresentation [PathConnectedSpace Y]
    [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] (a b : ℤ) :
    (((hX.barraudCorneaCocycle hf hdense hθ hc S).indexSpectralSequence 𝓕.differential
        𝓕.isDGRightModule).page 3).X (a, b) ≅
      (hX.twistedMorseComplex 𝔬 ((LocalCoefficientSystem.pullback (X := TopCat.of M) θ).obj
        (LocalCoefficientSystem.ofRepresentation y₀
          (𝓕.isDGRightModule.cohomologyGradingRepresentation (a + 2 * b + 1)))) hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_pullback_eq_zero hf hdense hθ hc S 𝔬
          hS _)).homology (-(b + 1)) :=
  dgMorseSpectralSequenceSecondPageXIso hθ 𝓕 _ h hf hdense hc S 𝔬 hS
    (.mk (LinearEquiv.refl R _) fun g ↦ by
      rw [LocalCoefficientSystem.monodromyRepresentation_ofRepresentation]
      -- Every fibre of the local system of a representation on `V` is `V` by definition, so both
      -- sides are the action of `g` composed with the identity of `V`.
      rfl)

include h hS in
/-- The second-page isomorphism with coefficients in the local system of `H^{a + 2b + 1}(𝓕)` is
`dgMorseSpectralSequenceSecondPageXIso` for any identification of the fibre at `y₀` with
`H^{a + 2b + 1}(𝓕)` that is the identity of the underlying module. -/
theorem dgMorseSpectralSequenceSecondPageXIsoOfRepresentation_eq [PathConnectedSpace Y]
    [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] (a b : ℤ)
    (e : ((LocalCoefficientSystem.ofRepresentation y₀
      (𝓕.isDGRightModule.cohomologyGradingRepresentation (a + 2 * b + 1))).monodromyRepresentation
        y₀).Equiv (𝓕.isDGRightModule.cohomologyGradingRepresentation (a + 2 * b + 1)))
    (he : ∀ v, e v = v) :
    dgMorseSpectralSequenceSecondPageXIsoOfRepresentation hθ 𝓕 h hf hdense hc S 𝔬 hS a b =
      dgMorseSpectralSequenceSecondPageXIso hθ 𝓕 _ h hf hdense hc S 𝔬 hS e := by
  rw [dgMorseSpectralSequenceSecondPageXIsoOfRepresentation]
  congr 1
  exact Representation.Equiv.ext (funext fun v ↦ (he v).symm)

end IsAdaptedPseudoGradient.IsMorseSmale

end Coefficients

/-! ### Evaluation through a map homotopic to the identity -/

namespace IsAdaptedPseudoGradient.IsMorseSmale

section Homotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {θ : C(M, TopCat.of M)} {y₀ : TopCat.of M} {R : Type u} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (𝔬 : MorseOrientation f X)
  (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y),
    NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w))
  (H : θ.Homotopy (ContinuousMap.id M)) (𝓕 : DGLocalSystem.{w} (TopCat.of M) y₀ R)
  (L : LocalCoefficientSystem.{u, u, w} R (TopCat.of M))

include h hS in
/-- **The second page when `θ` is homotopic to the identity.** When the Barraud–Cornea cocycle is
evaluated into the Moore loops of `M` itself through a map `θ : M → M` homotopic to the identity,
as the collapse of a tree through the critical points followed by a homotopy inverse is, the
object at `(a, b)` of the second page of the index spectral sequence of the DG Morse complex is
the Morse homology of `M` in degree `b + 1` with coefficients in a local system `L` on `M` whose
fibre at `y₀` is identified with `H^{a + 2b + 1}(𝓕)` as a representation of the fundamental
group: in the homological grading of the source, `E²_{p,q} ≅ H_p(M; H_q(𝓕))`. -/
noncomputable def dgMorseSpectralSequenceSecondPageXIsoOfHomotopy {a b : ℤ}
    (e : (L.monodromyRepresentation y₀).Equiv
      (𝓕.isDGRightModule.cohomologyGradingRepresentation (a + 2 * b + 1))) :
    (((hX.barraudCorneaCocycle hf hdense hθ hc S).indexSpectralSequence 𝓕.differential
        𝓕.isDGRightModule).page 3).X (a, b) ≅
      (hX.twistedMorseComplex 𝔬 L hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_eq_zero_of_homotopy hf hdense hθ hc S 𝔬
          hS H L)).homology (-(b + 1)) :=
  dgMorseSpectralSequenceSecondPageXIso hθ 𝓕 L h hf hdense hc S 𝔬 hS e ≪≫
    HomologicalComplex.homologyMapIso (h.twistedMorseComplexIso hf _ _
      ((LocalCoefficientSystem.pullbackHomotopyIso H).app L ≪≫
        (LocalCoefficientSystem.pullbackIdIso _).app L)) _

include h hS in
/-- The second-page isomorphism when `θ` is homotopic to the identity is the second-page
isomorphism with coefficients in `θ^* L` followed by the homology isomorphism of the Morse
complexes induced by `θ^* L ≅ L`. -/
theorem dgMorseSpectralSequenceSecondPageXIsoOfHomotopy_eq {a b : ℤ}
    (e : (L.monodromyRepresentation y₀).Equiv
      (𝓕.isDGRightModule.cohomologyGradingRepresentation (a + 2 * b + 1))) :
    dgMorseSpectralSequenceSecondPageXIsoOfHomotopy h hf hdense hθ hc S 𝔬 hS H 𝓕 L e =
      dgMorseSpectralSequenceSecondPageXIso hθ 𝓕 L h hf hdense hc S 𝔬 hS e ≪≫
        HomologicalComplex.homologyMapIso (h.twistedMorseComplexIso hf _ _
          ((LocalCoefficientSystem.pullbackHomotopyIso H).app L ≪≫
            (LocalCoefficientSystem.pullbackIdIso _).app L)) _ :=
  (rfl)

end Homotopy

end IsAdaptedPseudoGradient.IsMorseSmale

end TauCeti
