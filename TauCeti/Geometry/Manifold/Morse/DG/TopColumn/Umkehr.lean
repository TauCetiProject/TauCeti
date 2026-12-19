/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Functor
public import TauCeti.Algebra.Homology.ModuleCat.Shift.Sequence
public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr

/-!
# The component at the maximum under the Umkehr map

Let `φ : M → M'` be a continuous map between compact boundaryless manifolds of dimensions `n` and
`n'`, carrying Morse functions `f₀` and `f₁` with Morse–Smale adapted pseudo-gradients. The DG
Morse Umkehr map `φ_! : H_*(M'; 𝓕) → H_{* + n - n'}(M; g^* 𝓕)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom`) runs from the DG Morse complex of
`-f₁` to that of `-f₀`, and is read in DG Morse homology through the shift sequence of the
cohomology functor (`CategoryTheory.Functor.shiftMap`). A critical point of top index of `-f₀` is
a minimum of `f₀`, and the component of a class at it
(`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent`) is the class of the coefficient of a
representing cycle there.

This file computes the Umkehr map on these components. On families, `φ_!` sends `a` to
`x ↦ ± Σ_z a_z · νᵀ z x` for the cochain continuation cocycle `νᵀ`
(`TauCeti.IsAdaptedPseudoGradient.morseDirectCochainCocycle`), whose entries never go from a
critical point of `f₁` to one of `f₀` of smaller index. So at a minimum `x_max` of `f₀` only the
minima of `f₁` contribute, and when only the minimum `z_max` has a nonzero entry into `x_max`,

`m₀(φ_! α) = ± m₁(α) · [νᵀ z_max x_max]`,

where `m₀`, `m₁` are the components at `x_max` and `z_max` and `[νᵀ z_max x_max]` is the class of
the entry in `H₀(Ω_{y₀} Y; R)`
(`TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom`). When
that class is a unit, `φ_!` preserves exactly the classes with nonzero component at the maximum
(`IsAdaptedPseudoGradient.dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff`).

If `M` is a point, `φ_!` is the shriek map `i_!` of the inclusion of a point, and the component at
its single critical point detects every class
(`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_eq_zero_iff_of_forall_eq`). So, when the
class of the entry is a unit, `i_! α` vanishes exactly when the component of `α` at the maximum of
`-f₁` vanishes
(`TauCeti.IsAdaptedPseudoGradient.shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_forall_eq`).
Barraud, Damian, Humilière and Oancea say that a class lives over the fundamental class of `M'`
when `i_! α ≠ 0`; this is the Morse side of their characterization of such classes by the
component at the maximum (Proposition 2.5), with the components computed in
`TauCeti.Geometry.Manifold.Morse.DG.TopColumn`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom`: the Umkehr map multiplies the
  component at the maximum by the class of an entry of the cochain continuation cocycle, up to
  the sign of the two Poincaré dualities.
* `dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff`: when that class is a unit,
  the Umkehr map preserves exactly the classes with nonzero component at the maximum.
* `dgMorseMaxComponent_eq_zero_iff_of_forall_eq`: on a manifold with a single critical point, the
  component at it vanishes only on the zero class.
* `shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_forall_eq`: the Umkehr map of the inclusion of a
  point vanishes on a class exactly when its component at the maximum does.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3 and
  Proposition 2.5).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 9 and 10.
-/

public section

noncomputable section

open CategoryTheory Limits Set HomologicalComplex Module
open scoped ContDiff Manifold

namespace TauCeti

section Sign

variable {Y : Type*} [TopologicalSpace Y] {y₀ : Y} {R : Type*} [CommRing R]

/-- A sign `s ∈ ℤˣ` acts on the class of a cycle of a DG local system as on the cycle. -/
private theorem units_smul_quotientMk (𝓕 : DGLocalSystem Y y₀ R) (s : ℤˣ)
    (z : 𝓕.isDGRightModule.cycles) :
    s • (Submodule.Quotient.mk z : 𝓕.isDGRightModule.Cohomology) =
      Submodule.Quotient.mk ⟨s • (z : 𝓕), 𝓕.isDGRightModule.mem_cycles.mpr (by
        rw [Units.smul_def, map_zsmul, 𝓕.isDGRightModule.mem_cycles.mp z.property,
          smul_zero])⟩ := by
  -- A sign is `1` or `-1`. This avoids `Submodule.Quotient.mk_smul` for the `ℤ`-action on the
  -- submodule of cycles, whose instance search exceeds the instance budget.
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [one_smul]
  · simp only [Units.neg_smul, one_smul, ← Submodule.Quotient.mk_neg]
    rfl

/-- `smul_eq_zero_iff_eq` for signs, stated over an arbitrary additive group: applied directly to
module cohomology, the search for its `DistribMulAction` instance exceeds the instance budget. -/
private theorem units_smul_eq_zero_iff {N : Type*} [AddCommGroup N] (s : ℤˣ) (x : N) :
    s • x = 0 ↔ x = 0 :=
  smul_eq_zero_iff_eq s

end Sign

namespace IsAdaptedPseudoGradient

section SingleCriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (𝓕 : DGLocalSystem Y y₀ R) {xmax : criticalPoints 𝓘(ℝ, E) f}
  (hmax : manifoldMorseIndex 𝓘(ℝ, E) f xmax = finrank ℝ E)

/-- **A single critical point detects every class.** If the critical point `x_max` of index `n`,
the dimension of `M`, is the only critical point of `f`, as for the point `ℝ⁰` and any function, a
DG Morse cohomology class vanishes exactly when its component at `x_max` does: there are no
critical points of lower index from which a class could come
(`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_eq_zero_iff`). -/
theorem dgMorseMaxComponent_eq_zero_iff_of_forall_eq
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) f, x = xmax) {k : ℤ}
    (α : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).homology k) :
    hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax k α = 0 ↔ α = 0 := by
  rw [hX.dgMorseMaxComponent_eq_zero_iff hf hdense hθ hc S 𝓕 hmax (fun x _ ↦ hall x)]
  refine ⟨fun ⟨β, hβ⟩ ↦ ?_, fun h ↦ h ▸ Submodule.zero_mem _⟩
  -- Every generator has index `n`, so the stage `F_{n-1}` of the index filtration is zero.
  have hZ : IsZero (((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedIndexCochainComplex
      𝓕.isDGRightModule ((finrank ℝ E : ℤ) - 1)).X k) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    refine ⟨fun u v ↦ ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedIndexCochainComplexXEquiv
      𝓕.isDGRightModule _ k).injective (Subtype.ext (funext fun x ↦ ?_))⟩
    have hx : (finrank ℝ E : ℤ) - 1 < manifoldMorseIndex 𝓘(ℝ, E) f x := by
      rw [hall x, hmax]
      omega
    rw [(mem_twistedIndexGrading_iff.mp (TwistingCocycle.twistedIndexCochainComplexXEquiv _
        𝓕.isDGRightModule _ k u).property).1 x hx,
      (mem_twistedIndexGrading_iff.mp (TwistingCocycle.twistedIndexCochainComplexXEquiv _
        𝓕.isDGRightModule _ k v).property).1 x hx]
  have := ModuleCat.isZero_iff_subsingleton.mp
    (ShortComplex.isZero_homology_of_isZero_X₂ (((hX.barraudCorneaCocycle hf hdense hθ hc
      S).twistedIndexCochainComplex 𝓕.isDGRightModule ((finrank ℝ E : ℤ) - 1)).sc k) hZ)
  rw [← hβ, @Subsingleton.elim _ this β 0, map_zero]
  -- The zero of the homology and that of its short complex agree by definition.
  rfl

end SingleCriticalPoint

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type v} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [Fintype (criticalPoints 𝓘(ℝ, E) (-f₀))]
  [Fintype (criticalPoints 𝓘(ℝ, E') (-f₁))] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)
  (𝓕 : DGLocalSystem Y y₀ R)
  {xmax : criticalPoints 𝓘(ℝ, E) (-f₀)}
  (hxmax : manifoldMorseIndex 𝓘(ℝ, E) (-f₀) xmax = finrank ℝ E)
  {zmax : criticalPoints 𝓘(ℝ, E') (-f₁)}
  (hzmax : manifoldMorseIndex 𝓘(ℝ, E') (-f₁) zmax = finrank ℝ E')

include hxmax hzmax in
/-- **The component at the maximum under the Umkehr map.** Let `x_max` be a critical point of
`-f₀` of top index `n`, that is a minimum of `f₀`, and `z_max` one of `-f₁` of top index `n'`, a
minimum of `f₁`. Suppose that no other critical point of `-f₁` of index `n'` has a nonzero entry
into `x_max` in the cochain continuation cocycle `νᵀ` (`morseDirectCochainCocycle`), as when
`z_max` is the only minimum of `f₁`. Then the Umkehr map `φ_!` (`dgMorseComplexUmkehrHom`), read in
DG Morse homology through `Functor.shiftMap`, multiplies the component at the maximum by the class
in `H₀(Ω_{y₀} Y; R)` of the entry `νᵀ z_max x_max`, up to the sign of the two Poincaré dualities:

`m₀(φ_! α) = (-1)^(n' k) (-1)^(n (k + n' - n)) m₁(α) · [νᵀ z_max x_max]`,

where `m₀` and `m₁` are the components at the maximum of `-f₀` and of `-f₁`, and the cohomology of
the pulled-back coefficients `g^* 𝓕` is read as that of `𝓕`
(`TauCeti.DGRightModuleCat.restrictScalarsCohomologyEquiv`). Only this entry contributes, because
the entries of `νᵀ` never lower the index of `f₀` below that of `f₁`. -/
theorem coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom
    (hν : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁),
      manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = finrank ℝ E' → z ≠ zmax →
      (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T).ν (Set.equivOfEq criticalPoints_neg z) (Set.equivOfEq criticalPoints_neg xmax) = 0)
    {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        𝓕).homology k) :
    DGRightModuleCat.restrictScalarsCohomologyEquiv (loopChainMap R g hg) 𝓕
        ((hX₀.neg hf₀).dgMorseMaxComponent hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) ((DGLocalSystem.pullback R g hg).obj 𝓕)
          hxmax (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
          (((HomologicalComplex.homologyFunctor _ _ 0).shiftMap
            (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
              hg H Tm T 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom α)) =
      (((finrank ℝ E' : ℤ) * k).negOnePow *
          ((finrank ℝ E : ℤ) * (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))).negOnePow) •
        (𝓕.isDGRightModule.cohomologyAction (ContinuationCocycle.indexClassicalClass
          (loopChain_isDGAlgebra Y y₀ R)
          (fun _ _ hxy ↦ (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
            hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν_eq_zero_of_lt_of_nonpos
              (fun _ ↦ cubicalChainGrading_eq_bot _ R) hxy)
          (x := Set.equivOfEq criticalPoints_neg zmax) (y := Set.equivOfEq criticalPoints_neg xmax)
          (by rw [(hf₁.manifoldMorseIndex_neg_eq_iff
              (Set.equivOfEq criticalPoints_neg zmax).property (add_zero _)).mp hzmax,
            (hf₀.manifoldMorseIndex_neg_eq_iff
              (Set.equivOfEq criticalPoints_neg xmax).property (add_zero _)).mp hxmax]))).unop
        ((hX₁.neg hf₁).dgMorseMaxComponent hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 hzmax k α) := by
  -- Represent `α` by a cycle `a`; the Umkehr map sends its class to the class of its image.
  obtain ⟨a, ha, rfl⟩ := HomologicalComplex.exists_homologyπ_moduleCatCyclesMk_eq _ (k + 1)
    (by simp) α
  rw [CochainComplex.shiftMap_homologyπ_moduleCatCyclesMk _ k _ (add_comm _ _) a ha _ rfl
    (CochainComplex.d_shiftFunctorObjXIso_hom_apply_eq_zero _ (add_comm _ _) ha)]
  -- The two components at the maximum are classes of coefficients of cycles. The hypotheses of
  -- the DG Morse complexes of `-f₀` and `-f₁` are stated through `Set.equivOfEq`, so the goal is
  -- not type-correct at the transparency of `rw`, and `erw` is needed.
  erw [coe_dgMorseMaxComponent_homologyπ, coe_dgMorseMaxComponent_homologyπ]
  rw [DGRightModuleCat.restrictScalarsCohomologyEquiv_mk,
    ContinuationCocycle.indexClassicalClass_def, IsDGRightModule.cohomologyAction_mk_quotientMk,
    units_smul_quotientMk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  -- Read the image of `a` through the Umkehr formula. The shift isomorphism is `XIsoOfEq`, which
  -- does not change the family; `dsimp only` removes the cycle proofs that depend on it.
  unfold CochainComplex.shiftFunctorObjXIso
  dsimp only
  erw [twistedCochainComplexXEquiv_XIsoOfEq_hom_apply,
    twistedCochainComplexXEquiv_dgMorseComplexUmkehrHom_f_apply]
  rw [Pi.smul_apply, Units.smul_def, Units.smul_def, map_zsmul, LinearEquiv.apply_symm_apply]
  congr 1
  -- Only the minimum `z_max` of `f₁` contributes to the sum over the critical points of `f₁`.
  have hν₀ (z : criticalPoints 𝓘(ℝ, E') f₁) (hz : z ≠ Set.equivOfEq criticalPoints_neg zmax) :
      (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T).ν z (Set.equivOfEq criticalPoints_neg xmax) = 0 := by
    by_cases hz₀ : manifoldMorseIndex 𝓘(ℝ, E') f₁ (z : M') = 0
    · -- A minimum of `f₁` other than `z_max` has no entry into `x_max`, by hypothesis.
      have h := hν ((Set.equivOfEq criticalPoints_neg).symm z)
        ((hf₁.manifoldMorseIndex_neg_eq_iff z.property (add_zero _)).mpr hz₀)
        (fun h ↦ hz (by rw [← h, Equiv.apply_symm_apply]))
      rwa [Equiv.apply_symm_apply] at h
    · -- The other critical points of `f₁` have positive index, and the entries of the cochain
      -- continuation cocycle do not lower the index.
      refine ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _
        (fun _ ↦ cubicalChainGrading_eq_bot _ R) ?_
      have hx₀ := (hf₀.manifoldMorseIndex_neg_eq_iff
        (Set.equivOfEq criticalPoints_neg xmax).property (add_zero _)).mp hxmax
      simp only [hx₀]
      omega
  rw [Finset.sum_eq_single (Set.equivOfEq criticalPoints_neg zmax)
    (fun z _ hz ↦ by rw [hν₀ z hz, MulOpposite.op_zero, zero_smul])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  -- `Set.equivOfEq` and its inverse do not move `z_max`, and the action on cycles is the action
  -- on their underlying elements.
  rfl

include hxmax hzmax in
/-- **Classes with nonzero component at the maximum under the Umkehr map.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom`, if the
class of the entry `νᵀ z_max x_max` is a unit of `H₀(Ω_{y₀} Y; R)`, the Umkehr map sends a class to
one with zero component at the maximum exactly when the class has zero component at the
maximum. -/
theorem dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff
    (hν : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁),
      manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = finrank ℝ E' → z ≠ zmax →
      (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T).ν (Set.equivOfEq criticalPoints_neg z) (Set.equivOfEq criticalPoints_neg xmax) = 0)
    (hu : IsUnit (ContinuationCocycle.indexClassicalClass
          (loopChain_isDGAlgebra Y y₀ R)
          (fun _ _ hxy ↦ (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
            hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν_eq_zero_of_lt_of_nonpos
              (fun _ ↦ cubicalChainGrading_eq_bot _ R) hxy)
          (x := Set.equivOfEq criticalPoints_neg zmax) (y := Set.equivOfEq criticalPoints_neg xmax)
          (by rw [(hf₁.manifoldMorseIndex_neg_eq_iff
              (Set.equivOfEq criticalPoints_neg zmax).property (add_zero _)).mp hzmax,
            (hf₀.manifoldMorseIndex_neg_eq_iff
              (Set.equivOfEq criticalPoints_neg xmax).property (add_zero _)).mp hxmax])))
    {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        𝓕).homology k) :
    (hX₀.neg hf₀).dgMorseMaxComponent hf₀.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₀
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₀) y) ((-f₀) x) ⊆ closure (range (-c₀))))
          (fun x ↦ (hθ₀ (Set.equivOfEq criticalPoints_neg x) : θ₀ x = x₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₀)
          (hX₀.negMorseTwistingChainSystem hf₀ hc₀ S₀) ((DGLocalSystem.pullback R g hg).obj 𝓕)
          hxmax (k + ((finrank ℝ E' : ℤ) - finrank ℝ E))
          (((HomologicalComplex.homologyFunctor _ _ 0).shiftMap
            (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
              hg H Tm T 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom α) = 0 ↔
      (hX₁.neg hf₁).dgMorseMaxComponent hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 hzmax k α = 0 := by
  rw [← Submodule.coe_eq_zero, ← LinearEquiv.map_eq_zero_iff
      (DGRightModuleCat.restrictScalarsCohomologyEquiv (loopChainMap R g hg) 𝓕),
    coe_dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom hX₀ φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 hxmax hzmax hν α, units_smul_eq_zero_iff,
    map_eq_zero_iff _ (𝓕.isDGRightModule.injective_cohomologyAction_of_isUnit hu),
    Submodule.coe_eq_zero]

include hxmax hzmax in
/-- **The Umkehr map of the inclusion of a point is detected by the component at the maximum.**
Let `x_max` be the only critical point of `-f₀`, of top index, as for the point `M = ℝ⁰`, so that
the Umkehr map along `φ : M → M'` is the shriek map `i_! : H_*(M'; 𝓕) → H_{* - n'}(i^* 𝓕)` of the
inclusion of a point. Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff`,
`i_! α` vanishes exactly when the component of `α` at the maximum of `-f₁` vanishes: a class has
nonzero image under the shriek map of a point exactly when its component at the maximum is
nonzero (Proposition 2.5 of Barraud–Damian–Humilière–Oancea). -/
theorem shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff_of_forall_eq
    (hall : ∀ x : criticalPoints 𝓘(ℝ, E) (-f₀), x = xmax)
    (hν : ∀ z : criticalPoints 𝓘(ℝ, E') (-f₁),
      manifoldMorseIndex 𝓘(ℝ, E') (-f₁) z = finrank ℝ E' → z ≠ zmax →
      (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T).ν (Set.equivOfEq criticalPoints_neg z) (Set.equivOfEq criticalPoints_neg xmax) = 0)
    (hu : IsUnit (ContinuationCocycle.indexClassicalClass
          (loopChain_isDGAlgebra Y y₀ R)
          (fun _ _ hxy ↦ (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
            hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν_eq_zero_of_lt_of_nonpos
              (fun _ ↦ cubicalChainGrading_eq_bot _ R) hxy)
          (x := Set.equivOfEq criticalPoints_neg zmax) (y := Set.equivOfEq criticalPoints_neg xmax)
          (by rw [(hf₁.manifoldMorseIndex_neg_eq_iff
              (Set.equivOfEq criticalPoints_neg zmax).property (add_zero _)).mp hzmax,
            (hf₀.manifoldMorseIndex_neg_eq_iff
              (Set.equivOfEq criticalPoints_neg xmax).property (add_zero _)).mp hxmax])))
    {k : ℤ}
    (α : ((hX₁.neg hf₁).dgMorseComplex hf₁.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc₁) (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁)
        𝓕).homology k) :
    (((HomologicalComplex.homologyFunctor _ _ 0).shiftMap
            (hX₀.dgMorseComplexUmkehrHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
              hg H Tm T 𝓕) k (k + ((finrank ℝ E' : ℤ) - finrank ℝ E)) (add_comm _ _)).hom α) = 0 ↔
      (hX₁.neg hf₁).dgMorseMaxComponent hf₁.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense₁
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f₁) y) ((-f₁) x) ⊆ closure (range (-c₁))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc₁)
          (hX₁.negMorseTwistingChainSystem hf₁ hc₁ S₁) 𝓕 hzmax k α = 0 := by
  refine (dgMorseMaxComponent_eq_zero_iff_of_forall_eq (hX₀.neg hf₀) hf₀.neg _ _
      (neg_apply_ne_of_forall_criticalPoints_ne hc₀) _ _ hxmax hall _).symm.trans ?_
  exact dgMorseMaxComponent_shiftMap_dgMorseComplexUmkehrHom_eq_zero_iff hX₀ φ hX₁ h₀ h₁ hf₀ hf₁
    hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T 𝓕 hxmax hzmax hν hu α

end IsAdaptedPseudoGradient

end TauCeti
