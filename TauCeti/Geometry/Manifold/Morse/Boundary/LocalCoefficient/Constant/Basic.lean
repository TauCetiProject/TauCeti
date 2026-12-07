/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Embedding.HomEquiv
public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedChainComplex

/-!
# The Morse complex with constant coefficients

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` an adapted pseudo-gradient
satisfying the Morse–Smale condition, and `𝔬` orientations of the unstable manifolds. Two Morse
complexes with coefficients in a ring `R` are defined from these data:

* the Morse complex with coefficients in a local system `L`
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseComplex`), a cochain complex indexed by `ℤ` whose
  term in degree `n` is the families supported on the critical points of Morse index `-n`, with the
  twisted boundary as differential; this is the complex that the DG Morse complex with coefficients
  in a classical local system is compared with
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dgMorseComplexClassicalIso`);
* the integral Morse complex (`TauCeti.IsAdaptedPseudoGradient.signedMorseComplex`), a chain
  complex indexed by `ℕ` whose term in degree `n` is the free module on the critical points of
  index `n`, with the signed count of trajectories as differential.

This file identifies the first, for the constant local system with fibre `R`, with the second
extended along `n ↦ -n` (`ComplexShape.embeddingDownNat`), the regrading `C^{-n} = C_n`
between cohomological and homological degrees. The twisted boundary with constant coefficients is
the signed boundary (`IsMorseSmale.twistedMorseBoundary_constant_eq_signedMorseBoundary`), so:

* **`∂² = 0`.** If the signed boundary squares to zero, so does the twisted boundary with
  coefficients in the constant system `R`
  (`IsMorseSmale.twistedMorseBoundary_comp_twistedMorseBoundary_constant_eq_zero`).
* **The chains.** In degree `-n`, a chain with coefficients in the constant system `R` is a
  finitely supported `R`-valued function on the critical points of index `n`
  (`IsMorseSmale.twistedMorseComplexConstantXEquiv`), and the differential corresponds to the
  graded signed boundary.
* **The complexes.** The Morse complex with coefficients in the constant system `R` is the
  integral Morse complex extended along `n ↦ -n` (`IsMorseSmale.twistedMorseComplexConstantIso`).
* **Homology.** Its homology in degree `-n` is the integral Morse homology in degree `n`
  (`IsMorseSmale.twistedMorseComplexConstantHomologyIso`). In positive degrees the Morse complex
  with coefficients in any local system vanishes
  (`TauCeti.IsAdaptedPseudoGradient.isZero_homology_twistedMorseComplex_of_pos`).

With the comparison of the DG Morse complex with the Morse complex with local coefficients, this
reduces DG Morse homology with coefficients in the trivial local system `R` to integral Morse
homology.

The same identification for the Morse cochains with values in the constant system `R` and the
integral Morse cochains `Hom_ℤ(CM_*(f; ℤ), R)` is
`TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Constant.Cochain`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `twistedMorseBoundary_comp_twistedMorseBoundary_constant_eq_zero`: `∂² = 0` for the constant
  system once it holds for the signed boundary.
* `twistedMorseComplexConstantXEquiv`: the chains of degree `-n` with constant coefficients are the
  `R`-valued functions on the critical points of index `n`.
* `twistedMorseComplexConstantIso`: the Morse complex with constant coefficients is the extension of
  the integral Morse complex along `n ↦ -n`, with components described by
  `twistedMorseComplexConstantIso_hom_f` and `twistedMorseComplexConstantIso_inv_f`.
* `twistedMorseComplexConstantHomologyIso`: its homology.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2 (the Morse complex with local coefficients).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5 (the grading
  `C^{-n} = C_n`).
-/

public section

open CategoryTheory Limits Set
open scoped ContDiff Manifold

universe u v

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {R : Type u} [Ring R]

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {𝔬 : MorseOrientation f X}
  (hf : IsMorse 𝓘(ℝ, E) f)

include h in
/-- **`∂² = 0` with constant coefficients.** If the integral Morse boundary with coefficients in
`R` squares to zero, so does the Morse boundary with coefficients in the constant local system with
fibre `R`, which is the same boundary acting on `R`-valued functions. -/
theorem twistedMorseBoundary_comp_twistedMorseBoundary_constant_eq_zero
    (hsq : hX.signedMorseBoundary 𝔬 hf R ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0) :
    hX.twistedMorseBoundary 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf ∘ₗ
      hX.twistedMorseBoundary 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf =
      0 := by
  have := hf.finite_criticalPoints.to_subtype
  refine LinearMap.ext fun c ↦ funext fun q ↦ ?_
  -- Read the family `c` as a finitely supported function, and apply the comparison twice.
  set C : criticalPoints 𝓘(ℝ, E) f →₀ R := Finsupp.equivFunOnFinite.symm fun p ↦ c p
  have hc : c = fun p ↦ C p := (Finsupp.coe_equivFunOnFinite_symm _).symm
  have hC : hX.twistedMorseBoundary 𝔬
      ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf c =
        fun q ↦ hX.signedMorseBoundary 𝔬 hf R C q :=
    hc ▸ funext (h.twistedMorseBoundary_constant_eq_signedMorseBoundary hf C)
  rw [LinearMap.comp_apply, hC, h.twistedMorseBoundary_constant_eq_signedMorseBoundary hf,
    ← LinearMap.comp_apply, hsq]
  simp only [LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]
  -- The zero of `R` is the zero of the fibre `((constantFunctor _).obj (ModuleCat.of R R)).obj _`,
  -- which is `R` by definition.
  rfl

variable {hf}
variable (hsq : hX.signedMorseBoundary 𝔬 hf R ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0)

/-- The chain with constant coefficients of a finitely supported function on the critical points
of index `n`: its value at each critical point. -/
private noncomputable def toConstantChains (n : ℕ) :
    ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) →ₗ[R]
      ((p : criticalPoints 𝓘(ℝ, E) f) →
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)).obj
          (FundamentalGroupoid.mk (p : M))) :=
  (Finsupp.lcoeFun : ((criticalPoints 𝓘(ℝ, E) f) →₀ R) →ₗ[R] _ → R) ∘ₗ
    Finsupp.lmapDomain R R Subtype.val

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem toConstantChains_apply (n : ℕ)
    (g : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R)
    (p : criticalPoints 𝓘(ℝ, E) f) :
    toConstantChains n g p = g.mapDomain Subtype.val p :=
  (rfl)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- A chain of index `n` vanishes off the critical points of index `n`. -/
private theorem toConstantChains_apply_of_ne {n : ℕ}
    (g : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R)
    {p : criticalPoints 𝓘(ℝ, E) f} (hp : manifoldMorseIndex 𝓘(ℝ, E) f p ≠ n) :
    toConstantChains n g p = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ ↦ hp (hq ▸ q.property)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- At a critical point of index `n`, a chain of index `n` takes its value. -/
private theorem toConstantChains_apply_val {n : ℕ}
    (g : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) :
    toConstantChains n g p = g p :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective g p

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The chain of a function of index `n` lies in degree `-n` of the Morse-index grading. -/
private theorem toConstantChains_mem {n : ℕ}
    (g : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) :
    toConstantChains n g ∈ twistedMorseGrading f
      ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) (-(n : ℤ)) :=
  mem_twistedMorseGrading_iff.2 fun p hp ↦
    toConstantChains_apply_of_ne g fun h ↦ hp (by rw [h, neg_neg])

include h in
/-- The twisted boundary with constant coefficients of the chain of a finitely supported function
of index `n + 1` is the chain of its graded signed boundary. -/
private theorem twistedMorseBoundary_toConstantChains (n : ℕ)
    (g : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1} →₀ R) :
    hX.twistedMorseBoundary 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (toConstantChains (n + 1) g) =
      toConstantChains n (hX.signedMorseBoundaryAt 𝔬 hf R n g) := by
  funext q
  rw [toConstantChains_apply, mapDomain_signedMorseBoundaryAt]
  exact h.twistedMorseBoundary_constant_eq_signedMorseBoundary hf _ q

include h hsq in
/-- **The chains of degree `-n` with constant coefficients.** The term of degree `-n` of the Morse
complex with coefficients in the constant local system with fibre `R` is the module of finitely
supported `R`-valued functions on the critical points of index `n`, the term of degree `n` of the
integral Morse complex: a function is sent to the family of its values. -/
noncomputable def twistedMorseComplexConstantXEquiv (n : ℕ) :
    ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) ≃ₗ[R]
      (hX.twistedMorseComplex 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_constant_eq_zero hf hsq)).X
        (-(n : ℤ)) :=
  have := hf.finite_criticalPoints.to_subtype
  { toLinearMap := twistedMorseComplexOfChains _ (-(n : ℤ)) ∘ₗ toConstantChains n
    invFun x := Finsupp.subtypeDomain _
      (Finsupp.equivFunOnFinite.symm fun p ↦ twistedMorseComplexToChains _ (-(n : ℤ)) x p)
    left_inv g := Finsupp.ext fun p ↦ by
      simp only [LinearMap.toFun_eq_coe, LinearMap.coe_comp, Function.comp_apply,
        Finsupp.subtypeDomain_apply, twistedMorseComplexToChains_ofChains,
        homogeneousComponent_apply_of_mem _ (toConstantChains_mem g)]
      exact toConstantChains_apply_val g p
    right_inv x := twistedMorseComplexToChains_injective (-(n : ℤ)) <| funext fun p ↦ by
      simp only [LinearMap.toFun_eq_coe, LinearMap.coe_comp, Function.comp_apply,
        twistedMorseComplexToChains_ofChains, homogeneousComponent_twistedMorseGrading_apply,
        neg_neg, Nat.cast_inj]
      split_ifs with hp
      · -- The right side of `toConstantChains_apply_val` is the value at `p` of the function
        -- `fun p ↦ twistedMorseComplexToChains _ _ x p`, by `Finsupp.subtypeDomain_apply` and
        -- `Finsupp.coe_equivFunOnFinite_symm`; these rewrite only up to the definitional
        -- identification of the fibres of the constant system with `R`.
        exact toConstantChains_apply_val _ ⟨p, hp⟩
      · refine (mem_twistedMorseGrading_iff.1 (twistedMorseComplexToChains_mem _ x) p ?_).symm
        rwa [neg_neg, Ne, Nat.cast_inj] }

/-- Read among all chains, the chain of degree `-n` of a finitely supported function on the
critical points of index `n` is the family of its values, extended by zero to the other critical
points. -/
theorem twistedMorseComplexToChains_twistedMorseComplexConstantXEquiv (n : ℕ)
    (g : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) :
    twistedMorseComplexToChains _ (-(n : ℤ)) (h.twistedMorseComplexConstantXEquiv hsq n g) =
      fun p ↦ g.mapDomain Subtype.val p := by
  simp only [twistedMorseComplexConstantXEquiv, LinearEquiv.coe_mk, LinearMap.coe_comp,
    Function.comp_apply, twistedMorseComplexToChains_ofChains,
    homogeneousComponent_apply_of_mem _ (toConstantChains_mem g)]
  exact funext (toConstantChains_apply n g)

/-- At a critical point of index `n`, the function corresponding to a chain of degree `-n` with
constant coefficients is the value of the chain. -/
@[simp]
theorem twistedMorseComplexConstantXEquiv_symm_apply (n : ℕ)
    (x : (hX.twistedMorseComplex 𝔬
      ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
      (h.twistedMorseBoundary_comp_twistedMorseBoundary_constant_eq_zero hf hsq)).X (-(n : ℤ)))
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) :
    (h.twistedMorseComplexConstantXEquiv hsq n).symm x p =
      twistedMorseComplexToChains _ (-(n : ℤ)) x p := by
  obtain ⟨g, rfl⟩ := (h.twistedMorseComplexConstantXEquiv hsq n).surjective x
  rw [LinearEquiv.symm_apply_apply, twistedMorseComplexToChains_twistedMorseComplexConstantXEquiv]
  exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective g p).symm

/-! ### The complex and its homology -/

/-- The integral Morse complex is the restriction along `n ↦ -n` of the Morse complex with
coefficients in the constant local system `R`. -/
private noncomputable def restrictionIso :
    hX.signedMorseComplex 𝔬 hf R hsq ≅
      (hX.twistedMorseComplex 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_constant_eq_zero hf hsq)).restriction
        ComplexShape.embeddingDownNat :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (h.twistedMorseComplexConstantXEquiv hsq n).toModuleIso) <| by
    rintro _ n rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun g ↦
      twistedMorseComplexToChains_injective (-(n : ℤ)) ?_)
    -- Both sides are the chain of the graded signed boundary of `g`; the differential of the
    -- restriction is that of the Morse complex from degree `-(n + 1)` to degree `-n`.
    have key (g : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1} →₀ R) :
        twistedMorseComplexToChains _ (-(n : ℤ))
        (((hX.twistedMorseComplex 𝔬
          ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
          (h.twistedMorseBoundary_comp_twistedMorseBoundary_constant_eq_zero hf hsq)).d
            (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))).hom
          (h.twistedMorseComplexConstantXEquiv hsq (n + 1) g)) =
        twistedMorseComplexToChains _ (-(n : ℤ)) (h.twistedMorseComplexConstantXEquiv hsq n
          (((hX.signedMorseComplex 𝔬 hf R hsq).d (n + 1) n).hom g)) := by
      rw [twistedMorseComplexToChains_d (by push_cast; ring), signedMorseComplex_d_apply,
        twistedMorseComplexToChains_twistedMorseComplexConstantXEquiv h hsq n]
      exact (congrArg _ (twistedMorseComplexToChains_twistedMorseComplexConstantXEquiv h hsq
        (n + 1) g)).trans (h.twistedMorseBoundary_toConstantChains n g)
    -- The goal is `key g` by definition: the components of `isoOfComponents` are the
    -- `LinearEquiv.toModuleIso` of `twistedMorseComplexConstantXEquiv`, and the differential
    -- `(K.restriction e).d (n + 1) n` of the restriction is `K.d (e.f (n + 1)) (e.f n)`, where
    -- `ComplexShape.embeddingDownNat.f k = -k` (`HomologicalComplex.restriction_d_eq` with
    -- `restrictionXIso` the identity).
    exact key g

/-- The degrees `-n` contain the degrees below them, so the inverse of `restrictionIso` lifts to the
extension along `n ↦ -n`. -/
private theorem hasLift_restrictionIso_inv :
    ComplexShape.embeddingDownNat.HasLift (restrictionIso h hsq).inv :=
  fun _ hj ↦ hj.false_of_isTruncLE.elim

/-- The comparison of the Morse complex with constant coefficients with the extension of the
integral Morse complex along `n ↦ -n`. -/
private noncomputable def toExtend :
    hX.twistedMorseComplex 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_constant_eq_zero hf hsq) ⟶
      (hX.signedMorseComplex 𝔬 hf R hsq).extend ComplexShape.embeddingDownNat :=
  ComplexShape.embeddingDownNat.liftExtend _ (hasLift_restrictionIso_inv h hsq)

/-- The comparison `toExtend` is an isomorphism: in the degrees `-n` it is the inverse of
`twistedMorseComplexConstantXEquiv`, and in positive degrees both terms vanish. -/
private instance : IsIso (toExtend h hsq) := by
  suffices ∀ i, IsIso ((toExtend h hsq).f i) from HomologicalComplex.Hom.isIso_of_components _
  intro i
  by_cases hi : ∃ n, ComplexShape.embeddingDownNat.f n = i
  · obtain ⟨n, rfl⟩ := hi
    exact (ComplexShape.Embedding.isIso_liftExtend_f_iff _ _ _ rfl).2 inferInstance
  · -- In positive degrees both terms vanish.
    have hpos : 0 < i := by
      by_contra hi'
      exact hi ⟨(-i).toNat, by rw [ComplexShape.embeddingDownNat_f]; omega⟩
    exact (isZero_twistedMorseComplex_X_of_pos hf _ hpos).isIso
      (HomologicalComplex.isZero_extend_X _ _ i (by simpa using hi)) _

/-- **The Morse complex with constant coefficients is the integral Morse complex.** Under the
Morse–Smale condition, when the integral Morse boundary with coefficients in `R` squares to zero,
the Morse complex with coefficients in the constant local system with fibre `R`, a cochain complex
indexed by `ℤ`, is isomorphic to the integral Morse complex, a chain complex indexed by `ℕ`,
extended along `n ↦ -n`. In degree `-n` it sends the chain of a function on the critical points of
index `n` to that function (`twistedMorseComplexConstantIso_hom_f`). -/
noncomputable def twistedMorseComplexConstantIso :
    hX.twistedMorseComplex 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_constant_eq_zero hf hsq) ≅
      (hX.signedMorseComplex 𝔬 hf R hsq).extend ComplexShape.embeddingDownNat :=
  asIso (toExtend h hsq)

/-- In degree `-n`, the isomorphism `twistedMorseComplexConstantIso` sends the chain of a function
on the critical points of index `n` (`twistedMorseComplexConstantXEquiv`) to that function, in the
term of degree `-n` of the extended integral Morse complex. -/
@[simp]
theorem twistedMorseComplexConstantIso_hom_f (n : ℕ)
    (g : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) :
    ((h.twistedMorseComplexConstantIso hsq).hom.f (-(n : ℤ))).hom
        (h.twistedMorseComplexConstantXEquiv hsq n g) =
      (((hX.signedMorseComplex 𝔬 hf R hsq).extendXIso ComplexShape.embeddingDownNat
        (i := n) rfl).inv).hom g := by
  rw [twistedMorseComplexConstantIso, asIso_hom, toExtend,
    ComplexShape.Embedding.liftExtend_f _ _ _ (i' := -(n : ℤ)) rfl]
  simp only [restrictionIso, HomologicalComplex.restrictionXIso, eqToIso_refl, Iso.refl_inv,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  -- The component of the inverse of `restrictionIso` is the inverse of the equivalence of chains.
  exact congrArg _ ((h.twistedMorseComplexConstantXEquiv hsq n).symm_apply_apply g)

/-- In degree `-n`, the inverse of `twistedMorseComplexConstantIso` sends a function on the
critical points of index `n`, in the term of degree `-n` of the extended integral Morse complex, to
its chain (`twistedMorseComplexConstantXEquiv`). -/
@[simp]
theorem twistedMorseComplexConstantIso_inv_f (n : ℕ)
    (g : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) :
    ((h.twistedMorseComplexConstantIso hsq).inv.f (-(n : ℤ))).hom
        ((((hX.signedMorseComplex 𝔬 hf R hsq).extendXIso ComplexShape.embeddingDownNat
          (i' := -(n : ℤ)) (i := n) rfl).inv).hom g) =
      h.twistedMorseComplexConstantXEquiv hsq n g := by
  rw [← h.twistedMorseComplexConstantIso_hom_f hsq n g, ← ModuleCat.comp_apply,
    ← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f, ModuleCat.id_apply]

/-- **Morse homology with constant coefficients.** Under the Morse–Smale condition, when the
integral Morse boundary with coefficients in `R` squares to zero, the homology in degree `-n` of
the Morse complex with coefficients in the constant local system with fibre `R` is the integral
Morse homology of degree `n` with coefficients in `R`. -/
noncomputable def twistedMorseComplexConstantHomologyIso (n : ℕ) :
    (hX.twistedMorseComplex 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (h.twistedMorseBoundary_comp_twistedMorseBoundary_constant_eq_zero hf hsq)).homology
        (-(n : ℤ)) ≅
      (hX.signedMorseComplex 𝔬 hf R hsq).homology n :=
  HomologicalComplex.homologyMapIso (h.twistedMorseComplexConstantIso hsq) (-(n : ℤ)) ≪≫
    (hX.signedMorseComplex 𝔬 hf R hsq).extendHomologyIso ComplexShape.embeddingDownNat rfl

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
