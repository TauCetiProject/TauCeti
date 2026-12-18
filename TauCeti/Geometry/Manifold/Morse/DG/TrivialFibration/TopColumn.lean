/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.TopColumn
public import TauCeti.Geometry.Manifold.Morse.DG.TrivialFibration

/-!
# The component at the maximum of a cross product in DG Morse homology

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `n`, with an
adapted pseudo-gradient, `S` a twisting chain system on its trajectory spaces and `θ : M → Y` a
map sending every critical point to `y₀`. Let `𝓕` be a DG local system on which the chains on
the loops act through their augmentation `ε`, such as the chains `C_*(F)` on the fibre of the
trivial fibration `Y × F → Y` (`TauCeti.op_smul_liftingLocalSystem_fst`). Then the DG Morse
complex `𝓕 ⊗ ⟨Crit f⟩` is the tensor product of `𝓕` with the free complex `𝒦 = R ⊗ ⟨Crit f⟩` of
the augmented Barraud–Cornea cocycle `ε ∘ m`
(`TauCeti.TwistingCocycle.twistedCochainComplexTensorIso`).

* **The cross product.** For a chain `α` of `𝓕` and a chain `g` of `𝒦`, the chain
  `α × g = Σ_x g(x) α ⊗ x` of the DG Morse complex (`dgMorseCrossChain`) satisfies the Leibniz
  rule `d(α × g) = dα × g + (-1)^p α × dg` for `α` of degree `p`
  (`dgMorseComplex_d_dgMorseCrossChain`). For cycles `α` and `g` its class is the Künneth cross
  product of their classes (`homologyπ_dgMorseCrossChain`).
* **Its component at the maximum.** Let `x_max` be a critical point of index `n`. The component
  at the maximum (`dgMorseMaxComponent`) of the class of `α × g` is the class of `g(x_max) α`
  (`coe_dgMorseMaxComponent_homologyπ_dgMorseCrossChain`). When `g(x_max)` is a unit, as for a
  chain representing the fundamental class of `M` with coefficient `1` at a unique maximum, it
  vanishes exactly when `α` is a boundary, and so does the image of the class of `α × g` in the
  top column `E^∞_{n,*}` of the index spectral sequence, whether or not `x_max` is the only
  critical point of index `n` (`indexToTopColumnEInfty_homologyπ_dgMorseCrossChain_eq_zero_iff`).
* **Through a quasi-isomorphism.** The DG local system of the trivial fibration is not `C_*(F)`
  itself but the chains `C_*(F')` on the fibre of its Moore-path replacement, which transport to
  `C_*(F)` by a quasi-isomorphism (`TauCeti.isQuasiIso_transportLocalSystemHom`). Let
  `φ : 𝓖 → 𝓕` be a morphism of DG local systems and `u` a class of the DG Morse homology with
  coefficients in `𝓖` with `φ_* u = [α × g]`. The image under `φ` of the component at the
  maximum of `u` is the class of `g(x_max) α`
  (`cohomologyMap_dgMorseMaxComponent_of_homologyMap_eq_homologyπ_dgMorseCrossChain`). So when
  `φ` is a quasi-isomorphism and `g(x_max)` a unit, the component at the maximum of `u` vanishes
  exactly when `α` is a boundary, and such a class `u` exists
  (`exists_homologyMap_eq_homologyπ_dgMorseCrossChain_and_dgMorseMaxComponent_ne_zero`).

Declarations cited without the `TauCeti.` prefix are in the namespace
`TauCeti.IsAdaptedPseudoGradient`.

This is the DG Morse form of the statement that for the trivial fibration `B × F → B` the class
`[B] × α` lives over the fundamental class for every `α ≠ 0`, with `i_!([B] × α) = α` for the
shriek map `i_!` of the inclusion of a point (Barraud–Damian–Humilière–Oancea, Definition 2.3).
The identification of the component at the maximum with that shriek map is not made here. On the
spheres of dimension at least two, where every critical point of the height function is a cycle
of `𝒦`, the hypotheses on `g` are discharged in
`TauCeti.Geometry.Manifold.Morse.DG.Sphere.TrivialFibration`.

## Main definitions

* `dgMorseCrossChain`: the chain `α × g` of the DG Morse complex.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseComplex_d_dgMorseCrossChain`: the Leibniz rule of the cross product.
* `homologyπ_dgMorseCrossChain`: the class of `α × g` is the Künneth cross product.
* `coe_dgMorseMaxComponent_homologyπ_dgMorseCrossChain`: its component at the maximum is the
  class of `g(x_max) α`.
* `dgMorseMaxComponent_homologyπ_dgMorseCrossChain_eq_zero_iff`,
  `indexToTopColumnEInfty_homologyπ_dgMorseCrossChain_eq_zero_iff`: when `g(x_max)` is a unit,
  the class of `α × g` has zero component at the maximum, respectively vanishes on the top
  column, exactly when `α` is a boundary.
* `cohomologyMap_dgMorseMaxComponent_of_homologyMap_eq_homologyπ_dgMorseCrossChain`,
  `dgMorseMaxComponent_eq_zero_iff_of_homologyMap_eq_homologyπ_dgMorseCrossChain`,
  `exists_homologyMap_eq_homologyπ_dgMorseCrossChain_and_dgMorseMaxComponent_ne_zero`: the same
  for the classes sent to `[α × g]` by a quasi-isomorphism of coefficients.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Definition 2.3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025.
-/

public section

noncomputable section

open CategoryTheory MulOpposite Set Module HomologicalComplex
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u

section TrivialAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {R : Type u} [CommRing R]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)
  (𝓕 : DGLocalSystem.{u} Y y₀ R)
  (h𝓕 : ∀ (a : loopChainAlgebra Y y₀ R) (α : 𝓕), op a • α = loopChainAugmentation Y y₀ R a • α)

/-- The free complex `R ⊗ ⟨Crit f⟩` of the augmented Barraud–Cornea cocycle. -/
local notation "𝒞" => TwistingCocycle.twistedCochainComplex
  (TwistingCocycle.map (loopChainAugmentation Y y₀ R)
    (IsAdaptedPseudoGradient.barraudCorneaCocycle hX hf hdense hθ hc S)) (0 : R →ₗ[R] R)
  (IsDGAlgebra.isDGRightModule (isDGAlgebra_trivialGrading R))

/-- Chains of the free complex of the augmented cocycle as functions on the critical points. -/
local notation "ℰ" => twistedCochainComplexXEquiv
  (TwistingCocycle.mem_graded (TwistingCocycle.map (loopChainAugmentation Y y₀ R)
    (IsAdaptedPseudoGradient.barraudCorneaCocycle hX hf hdense hθ hc S)))
  (TwistingCocycle.twisting (TwistingCocycle.map (loopChainAugmentation Y y₀ R)
    (IsAdaptedPseudoGradient.barraudCorneaCocycle hX hf hdense hθ hc S)))
  (IsDGAlgebra.isDGRightModule (isDGAlgebra_trivialGrading R))

/-- **The cross product of a chain of the coefficients with a chain of the augmented complex.** If
the chains on the loops act on `𝓕` through their augmentation, a chain `α` of `𝓕` of degree `p`
and a chain `g` of the free complex `R ⊗ ⟨Crit f⟩` of the augmented Barraud–Cornea cocycle of
degree `q` give the chain `α × g = Σ_x g(x) α ⊗ x` of degree `p + q` of the DG Morse complex
(`twistedCochainComplexXEquiv_dgMorseCrossChain`): the image of
`α ⊗ g` under `TauCeti.TwistingCocycle.twistedCochainComplexTensorIso`. -/
def dgMorseCrossChain {p q n : ℤ} (hpq : p + q = n) (α : 𝓕.toCochainComplex.X p) (g : (𝒞).X q) :
    (hX.dgMorseComplex hf hdense hθ hc S 𝓕).X n :=
  (((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexTensorIso
    𝓕.isDGRightModule (loopChainAugmentation Y y₀ R) h𝓕).hom.f n).hom
    ((ιTensorObj 𝓕.toCochainComplex (𝒞) p q n hpq).hom (α ⊗ₜ g))

/-- The coefficient of the cross product `α × g` at a critical point `x` is `g(x) α`. -/
@[simp]
theorem twistedCochainComplexXEquiv_dgMorseCrossChain {p q n : ℤ} (hpq : p + q = n)
    (α : 𝓕.toCochainComplex.X p) (g : (𝒞).X q) :
    (twistedCochainComplexXEquiv (hX.barraudCorneaCocycle hf hdense hθ hc S).mem_graded
        (hX.barraudCorneaCocycle hf hdense hθ hc S).twisting 𝓕.isDGRightModule n
        (hX.dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 hpq α g) :
        criticalPoints 𝓘(ℝ, E) f → 𝓕) =
      fun x ↦ (ℰ q g : criticalPoints 𝓘(ℝ, E) f → R) x • (gradedCochainComplexXEquiv p α : 𝓕) :=
  TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexTensorIso_hom_f_ιTensorObj_tmul
    𝓕.isDGRightModule _ _ h𝓕 hpq α g

/-- **The Leibniz rule of the cross product**: `d(α × g) = dα × g + (-1)^p α × dg` for `α` of
degree `p`. -/
theorem dgMorseComplex_d_dgMorseCrossChain {p q n : ℤ} (hpq : p + q = n)
    (α : 𝓕.toCochainComplex.X p) (g : (𝒞).X q) :
    ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).d n (n + 1)).hom
        (hX.dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 hpq α g) =
      hX.dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 (by omega : p + 1 + q = n + 1)
          ((𝓕.toCochainComplex.d p (p + 1)).hom α) g +
        p.negOnePow • hX.dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 (by omega : p + (q + 1) = n + 1)
          α (((𝒞).d q (q + 1)).hom g) := by
  have h := ConcreteCategory.congr_hom (((hX.barraudCorneaCocycle hf hdense hθ hc S)
    |>.twistedCochainComplexTensorIso 𝓕.isDGRightModule (loopChainAugmentation Y y₀ R)
      h𝓕).hom.comm n (n + 1)) ((ιTensorObj 𝓕.toCochainComplex (𝒞) p q n hpq).hom (α ⊗ₜ g))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  simp only [dgMorseCrossChain]
  -- `dgMorseComplex` is by definition the twisted complex of the Barraud–Cornea cocycle, the
  -- target of `twistedCochainComplexTensorIso`, so `h` applies to its differential
  refine h.trans ?_
  rw [d_ιTensorObj_tmul _ _ hpq rfl rfl (by omega) (by omega), map_add, ComplexShape.ε_up_ℤ,
    map_zsmul_unit]
  rfl

/-- The cross product with the zero chain of the coefficients is zero. -/
@[simp]
theorem dgMorseCrossChain_zero_left {p q n : ℤ} (hpq : p + q = n) (g : (𝒞).X q) :
    hX.dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 hpq 0 g = 0 := by
  rw [dgMorseCrossChain, TensorProduct.zero_tmul, map_zero, map_zero]
  -- `dgMorseComplex` is by definition the target of `twistedCochainComplexTensorIso`
  rfl

/-- The cross product with the zero chain of the augmented complex is zero. -/
@[simp]
theorem dgMorseCrossChain_zero_right {p q n : ℤ} (hpq : p + q = n)
    (α : 𝓕.toCochainComplex.X p) :
    hX.dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 hpq α (0 : (𝒞).X q) = 0 := by
  rw [dgMorseCrossChain, TensorProduct.tmul_zero, map_zero, map_zero]
  -- `dgMorseComplex` is by definition the target of `twistedCochainComplexTensorIso`
  rfl

/-- The cross product of two cycles is a cycle of the DG Morse complex. -/
theorem dgMorseComplex_d_dgMorseCrossChain_eq_zero {p q n : ℤ} (hpq : p + q = n)
    {α : 𝓕.toCochainComplex.X p} {g : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hg : ((𝒞).d q (q + 1)).hom g = 0) :
    ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).d n (n + 1)).hom
        (hX.dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 hpq α g) = 0 := by
  rw [dgMorseComplex_d_dgMorseCrossChain, hα, hg, dgMorseCrossChain_zero_left,
    dgMorseCrossChain_zero_right, smul_zero, add_zero]

/-- **The class of a cross product of cycles is their Künneth cross product**: the class of
`α × g` is the image of `[α] ⊗ [g]` under the homology cross product
`Hᵖ(𝓕) ⊗ H^q(R ⊗ ⟨Crit f⟩) ⟶ Hⁿ(𝓕 ⊗ (R ⊗ ⟨Crit f⟩))`, followed by the identification
`TauCeti.TwistingCocycle.twistedCochainComplexTensorIso` with the DG Morse complex. -/
theorem homologyπ_dgMorseCrossChain {p q n : ℤ} (hpq : p + q = n)
    {α : 𝓕.toCochainComplex.X p} {g : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hg : ((𝒞).d q (q + 1)).hom g = 0) :
    ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ n).hom
        ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk
          (hX.dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 hpq α g) (n + 1) (by simp)
          (hX.dgMorseComplex_d_dgMorseCrossChain_eq_zero hf hdense hθ hc S 𝓕 h𝓕 hpq hα hg)) =
      (homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexTensorIso
          𝓕.isDGRightModule (loopChainAugmentation Y y₀ R) h𝓕).hom n).hom
        ((homologyCross 𝓕.toCochainComplex (𝒞) p q n hpq).hom
          ((𝓕.toCochainComplex.homologyπ p).hom
              (𝓕.toCochainComplex.moduleCatCyclesMk α (p + 1) (by simp) hα) ⊗ₜ
            ((𝒞).homologyπ q).hom ((𝒞).moduleCatCyclesMk g (q + 1) (by simp) hg))) := by
  have h := ConcreteCategory.congr_hom
    (homologyπ_tensorHom_homologyCross 𝓕.toCochainComplex (𝒞) p q n hpq)
    (𝓕.toCochainComplex.moduleCatCyclesMk α (p + 1) (by simp) hα ⊗ₜ
      (𝒞).moduleCatCyclesMk g (q + 1) (by simp) hg)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at h
  rw [h, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, homologyπ_naturality, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  congr 1
  apply moduleCat_iCycles_injective
  have hi := ConcreteCategory.congr_hom
    (cyclesCross_iCycles 𝓕.toCochainComplex (𝒞) p q n hpq)
    (𝓕.toCochainComplex.moduleCatCyclesMk α (p + 1) (by simp) hα ⊗ₜ
      (𝒞).moduleCatCyclesMk g (q + 1) (by simp) hg)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, iCycles_moduleCatCyclesMk] at hi
  rw [iCycles_moduleCatCyclesMk]
  have hcyc := moduleCat_iCycles_cyclesMap_apply
    (φ := ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexTensorIso
      𝓕.isDGRightModule (loopChainAugmentation Y y₀ R) h𝓕).hom) (n := n)
    (z := (cyclesCross 𝓕.toCochainComplex (𝒞) p q n hpq).hom
      (𝓕.toCochainComplex.moduleCatCyclesMk α (p + 1) (by simp) hα ⊗ₜ
        (𝒞).moduleCatCyclesMk g (q + 1) (by simp) hg))
  rw [hi] at hcyc
  exact hcyc.symm

variable {xmax : criticalPoints 𝓘(ℝ, E) f}
  (hmax : manifoldMorseIndex 𝓘(ℝ, E) f xmax = finrank ℝ E)

/-- **The component at the maximum of a cross product**: for a critical point `x_max` of maximal
index, the component at the maximum of the class of `α × g` is the class of `g(x_max) α`. -/
theorem coe_dgMorseMaxComponent_homologyπ_dgMorseCrossChain {p q n : ℤ} (hpq : p + q = n)
    {α : 𝓕.toCochainComplex.X p} {g : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hg : ((𝒞).d q (q + 1)).hom g = 0) :
    (hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax n
        (((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ n).hom
          ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk
            (hX.dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 hpq α g) (n + 1) (by simp)
            (hX.dgMorseComplex_d_dgMorseCrossChain_eq_zero hf hdense hθ hc S 𝓕 h𝓕 hpq hα hg))) :
        𝓕.isDGRightModule.Cohomology) =
      (Submodule.Quotient.mk ⟨(ℰ q g : criticalPoints 𝓘(ℝ, E) f → R) xmax •
          (gradedCochainComplexXEquiv p α : 𝓕),
        𝓕.isDGRightModule.mem_cycles.mpr (by
          rw [map_smul, ← gradedCochainComplexXEquiv_d_of_add_one_eq rfl α, hα, map_zero,
            ZeroMemClass.coe_zero, smul_zero])⟩ : 𝓕.isDGRightModule.Cohomology) := by
  rw [coe_dgMorseMaxComponent_homologyπ]
  congr 2
  simp [twistedCochainComplexXEquiv_dgMorseCrossChain]

/-- When `g(x_max)` is a unit, the class of the cross product `α × g` has zero component at the
maximum exactly when `α` is a boundary of `𝓕`. -/
theorem dgMorseMaxComponent_homologyπ_dgMorseCrossChain_eq_zero_iff {p q n : ℤ}
    (hpq : p + q = n) {α : 𝓕.toCochainComplex.X p} {g : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hg : ((𝒞).d q (q + 1)).hom g = 0)
    (hu : IsUnit ((ℰ q g : criticalPoints 𝓘(ℝ, E) f → R) xmax)) :
    hX.dgMorseMaxComponent hf hdense hθ hc S 𝓕 hmax n
        (((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ n).hom
          ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk
            (hX.dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 hpq α g) (n + 1) (by simp)
            (hX.dgMorseComplex_d_dgMorseCrossChain_eq_zero hf hdense hθ hc S 𝓕 h𝓕 hpq hα hg))) =
        0 ↔
      (gradedCochainComplexXEquiv p α : 𝓕) ∈ LinearMap.range 𝓕.differential := by
  rw [dgMorseMaxComponent_homologyπ_eq_zero_iff, twistedCochainComplexXEquiv_dgMorseCrossChain]
  exact Submodule.smul_mem_iff_of_isUnit _ hu

include hmax in
/-- **The cross product is detected on the top column exactly when the coefficient class is
nonzero.** If `g(x_max)` is a unit, the class of `α × g` vanishes on the top column `E^∞_{n,*}` of
the index spectral sequence exactly when `α` is a boundary of `𝓕`. No uniqueness of the critical
point of maximal index is needed. -/
theorem indexToTopColumnEInfty_homologyπ_dgMorseCrossChain_eq_zero_iff
    {p q n : ℤ} (hpq : p + q = n) {α : 𝓕.toCochainComplex.X p} {g : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hg : ((𝒞).d q (q + 1)).hom g = 0)
    (hu : IsUnit ((ℰ q g : criticalPoints 𝓘(ℝ, E) f → R) xmax)) :
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).indexToTopColumnEInfty 𝓕.differential
        𝓕.isDGRightModule
        (fun x ↦ natCast_manifoldMorseIndex_le_finrank_sub_one_add_one (f := f) x) n).hom
        (((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ n).hom
          ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk
            (hX.dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 hpq α g) (n + 1) (by simp)
            (hX.dgMorseComplex_d_dgMorseCrossChain_eq_zero hf hdense hθ hc S 𝓕 h𝓕 hpq hα hg))) =
        0 ↔
      (gradedCochainComplexXEquiv p α : 𝓕) ∈ LinearMap.range 𝓕.differential := by
  refine ⟨fun h ↦ (hX.dgMorseMaxComponent_homologyπ_dgMorseCrossChain_eq_zero_iff hf hdense hθ hc
    S 𝓕 h𝓕 hmax hpq hα hg hu).1
      (hX.dgMorseMaxComponent_eq_zero_of_indexToTopColumnEInfty_eq_zero hf hdense hθ hc S 𝓕 hmax h),
    fun ⟨v, hv⟩ ↦ ?_⟩
  -- a boundary `α` has zero class, so the cross product `[α] × [g]` vanishes
  obtain ⟨y, hy⟩ := mem_range_gradedCochainComplex_d_of_eq (p := p - 1) (by omega) α hv
  have hα₀ : (𝓕.toCochainComplex.homologyπ p).hom
      (𝓕.toCochainComplex.moduleCatCyclesMk α (p + 1) (by simp) hα) = 0 :=
    (𝓕.toCochainComplex.moduleCat_homologyπ_eq_zero_iff_exists_d_eq (by simp) _).2
      ⟨y, by rw [iCycles_moduleCatCyclesMk]; exact hy⟩
  rw [hX.homologyπ_dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 hpq hα hg, hα₀,
    TensorProduct.zero_tmul, map_zero, map_zero, map_zero]

section QuasiIso

variable {𝓖 : DGLocalSystem.{u} Y y₀ R} (φ : 𝓖 ⟶ 𝓕)

/-- **The component at the maximum through a morphism of coefficients.** Let `φ : 𝓖 → 𝓕` be a
morphism of DG local systems and `u` a class of the DG Morse homology with coefficients in `𝓖`
sent by `φ` to the class of the cross product `α × g`. Then the image under `φ` of the component at
the maximum of `u` is the class of `g(x_max) α`. -/
theorem cohomologyMap_dgMorseMaxComponent_of_homologyMap_eq_homologyπ_dgMorseCrossChain
    {p q n : ℤ} (hpq : p + q = n) {α : 𝓕.toCochainComplex.X p} {g : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hg : ((𝒞).d q (q + 1)).hom g = 0)
    (u : (hX.dgMorseComplex hf hdense hθ hc S 𝓖).homology n)
    (huα : (homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexMap
        𝓖.isDGRightModule 𝓕.isDGRightModule φ) n).hom u =
      ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ n).hom
        ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk
          (hX.dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 hpq α g) (n + 1) (by simp)
          (hX.dgMorseComplex_d_dgMorseCrossChain_eq_zero hf hdense hθ hc S 𝓕 h𝓕 hpq hα hg))) :
    DGRightModuleHom.cohomologyMap φ (hX.dgMorseMaxComponent hf hdense hθ hc S 𝓖 hmax n u) =
      (Submodule.Quotient.mk ⟨(ℰ q g : criticalPoints 𝓘(ℝ, E) f → R) xmax •
          (gradedCochainComplexXEquiv p α : 𝓕),
        𝓕.isDGRightModule.mem_cycles.mpr (by
          rw [map_smul, ← gradedCochainComplexXEquiv_d_of_add_one_eq rfl α, hα, map_zero,
            ZeroMemClass.coe_zero, smul_zero])⟩ : 𝓕.isDGRightModule.Cohomology) := by
  rw [← coe_dgMorseMaxComponent_homologyMap_twistedCochainComplexMap, huα]
  exact hX.coe_dgMorseMaxComponent_homologyπ_dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 hmax hpq hα
    hg

/-- Let `φ : 𝓖 → 𝓕` be a morphism of DG local systems injective on cohomology, such as a
quasi-isomorphism, and `u` a class of the DG Morse homology with coefficients in `𝓖` sent by `φ`
to the class of the cross product `α × g`. When `g(x_max)` is a unit, `u` has zero component at
the maximum exactly when `α` is a boundary of `𝓕`. -/
theorem dgMorseMaxComponent_eq_zero_iff_of_homologyMap_eq_homologyπ_dgMorseCrossChain
    (hφ : Function.Injective (DGRightModuleHom.cohomologyMap φ)) {p q n : ℤ} (hpq : p + q = n)
    {α : 𝓕.toCochainComplex.X p} {g : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hg : ((𝒞).d q (q + 1)).hom g = 0)
    (hu : IsUnit ((ℰ q g : criticalPoints 𝓘(ℝ, E) f → R) xmax))
    (u : (hX.dgMorseComplex hf hdense hθ hc S 𝓖).homology n)
    (huα : (homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexMap
        𝓖.isDGRightModule 𝓕.isDGRightModule φ) n).hom u =
      ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ n).hom
        ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk
          (hX.dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 hpq α g) (n + 1) (by simp)
          (hX.dgMorseComplex_d_dgMorseCrossChain_eq_zero hf hdense hθ hc S 𝓕 h𝓕 hpq hα hg))) :
    hX.dgMorseMaxComponent hf hdense hθ hc S 𝓖 hmax n u = 0 ↔
      (gradedCochainComplexXEquiv p α : 𝓕) ∈ LinearMap.range 𝓕.differential := by
  rw [← hX.dgMorseMaxComponent_homologyπ_dgMorseCrossChain_eq_zero_iff hf hdense hθ hc S 𝓕 h𝓕 hmax
    hpq hα hg hu, ← huα, ← Submodule.coe_eq_zero, ← Submodule.coe_eq_zero,
    coe_dgMorseMaxComponent_homologyMap_twistedCochainComplexMap]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ hφ (h.trans (map_zero _).symm)⟩

/-- **Cross products with a nonzero coefficient class lift with nonzero component at the
maximum.** Let `φ : 𝓖 → 𝓕` be a quasi-isomorphism of DG local systems. If `α` is a cycle of `𝓕`
that is not a boundary and `g(x_max)` is a unit, the class of `α × g` is the image under `φ` of a
class of the DG Morse homology with coefficients in `𝓖` with nonzero component at the
maximum. -/
theorem exists_homologyMap_eq_homologyπ_dgMorseCrossChain_and_dgMorseMaxComponent_ne_zero
    (hφ : DGRightModuleCat.IsQuasiIso φ) {p q n : ℤ} (hpq : p + q = n)
    {α : 𝓕.toCochainComplex.X p} {g : (𝒞).X q}
    (hα : (𝓕.toCochainComplex.d p (p + 1)).hom α = 0) (hg : ((𝒞).d q (q + 1)).hom g = 0)
    (hu : IsUnit ((ℰ q g : criticalPoints 𝓘(ℝ, E) f → R) xmax))
    (hαd : (gradedCochainComplexXEquiv p α : 𝓕) ∉ LinearMap.range 𝓕.differential) :
    ∃ u : (hX.dgMorseComplex hf hdense hθ hc S 𝓖).homology n,
      (homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexMap
          𝓖.isDGRightModule 𝓕.isDGRightModule φ) n).hom u =
        ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ n).hom
          ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk
            (hX.dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 hpq α g) (n + 1) (by simp)
            (hX.dgMorseComplex_d_dgMorseCrossChain_eq_zero hf hdense hθ hc S 𝓕 h𝓕 hpq hα hg)) ∧
      hX.dgMorseMaxComponent hf hdense hθ hc S 𝓖 hmax n u ≠ 0 := by
  have hq := hX.quasiIso_dgMorseComplexFunctor_map hf hdense hθ hc S hφ
  have : IsIso (homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexMap
      𝓖.isDGRightModule 𝓕.isDGRightModule φ) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp (hq.quasiIsoAt n)
  obtain ⟨u, hu'⟩ := (ConcreteCategory.bijective_of_isIso
    (homologyMap ((hX.barraudCorneaCocycle hf hdense hθ hc S).twistedCochainComplexMap
      𝓖.isDGRightModule 𝓕.isDGRightModule φ) n)).2
    (((hX.dgMorseComplex hf hdense hθ hc S 𝓕).homologyπ n).hom
      ((hX.dgMorseComplex hf hdense hθ hc S 𝓕).moduleCatCyclesMk
        (hX.dgMorseCrossChain hf hdense hθ hc S 𝓕 h𝓕 hpq α g) (n + 1) (by simp)
        (hX.dgMorseComplex_d_dgMorseCrossChain_eq_zero hf hdense hθ hc S 𝓕 h𝓕 hpq hα hg)))
  exact ⟨u, hu', fun h ↦ hαd
    ((hX.dgMorseMaxComponent_eq_zero_iff_of_homologyMap_eq_homologyπ_dgMorseCrossChain hf hdense
      hθ hc S 𝓕 h𝓕 hmax φ ((DGRightModuleHom.isQuasiIso_iff φ).1 hφ).injective hpq hα hg hu u
      hu').1 h)⟩

end QuasiIso

end TrivialAction

end IsAdaptedPseudoGradient

end TauCeti
