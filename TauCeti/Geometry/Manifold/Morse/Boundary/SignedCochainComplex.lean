/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Cochain
public import TauCeti.Geometry.Manifold.Morse.Boundary.OrientationChange
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedChainComplex
public import TauCeti.LinearAlgebra.Finsupp.IntLinearMap
import TauCeti.Data.Finsupp.MapDomain

/-!
# The integral Morse cochain complex

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f`, and `𝔬 : TauCeti.MorseOrientation f X` orientations of the unstable manifolds, and suppose
that the integral Morse boundary squares to zero, so that the integral Morse chain complex
`CM_*(f; ℤ)` (`TauCeti.IsAdaptedPseudoGradient.signedMorseComplex`) is defined. For a ring `R`, the
**Morse cochain complex with coefficients in `R`**
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainComplex`) is

`C^n_M(f; R) = Hom_ℤ(CM_n(f; ℤ), R)`, with coboundary `δa = a ∘ ∂`.

Its cohomology is the Morse cohomology of `(f, X)` with coefficients in `R`. The cochains are the
additive maps on the integral chains, so the construction only uses `∂² = 0` over `ℤ`, and the
signs of the trajectories enter through the integral boundary. It makes no orientability
assumption on `M`. The cochains of index `n` form an `R`-module through the values, and the
coboundary from index `n` to index `n + 1` is the transpose of the graded integral boundary
`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryAt`.

**Change of coefficients.** For a commutative ring `R`, an additive map on the free abelian group
on the critical points of index `n` is determined by its values on the critical points, and so is
an `R`-linear form on the free `R`-module on them. This identifies the integral cochains with the
`R`-linear forms on the Morse chains with coefficients in `R`, compatibly with the coboundaries,
because the boundary with coefficients in `R` is the integral boundary with its coefficients cast
into `R` (`TauCeti.IsAdaptedPseudoGradient.mapRange_signedMorseBoundaryAt`). So the integral Morse
cochain complex is the `R`-dual of the Morse chain complex with coefficients in `R`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainComplexIso`). With coefficients in `ZMod 2`
and under the Morse–Smale condition, it is the mod-two Morse cochain complex
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainComplex`, whatever the orientations
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexIsoMorseCochainComplex`).

The cochains, and so the Morse cohomology, vanish above the dimension of `M`.

**Changing the orientation data.** For two choices `𝔬` and `𝔬'` of orientation data the integral
boundaries are conjugate by the sign reversal of the chains on the reversal set of `𝔬` and `𝔬'`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryAt_eq_signReversal_comp`), so composing
cochains with that sign reversal is an isomorphism of Morse cochain complexes
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainComplexOrientationIso`), the transpose of the
isomorphism `TauCeti.IsAdaptedPseudoGradient.signedMorseComplexIso` of chain complexes. These
isomorphisms form a transitive system, so the Morse cohomology of `(f, X)` is determined, up to
canonical isomorphism, by `f` and `X` alone.

**Cochains as linear forms on all Morse chains.** For a commutative ring `R`, an integral cochain
of index `i` extends to the `R`-linear form on all Morse chains with coefficients in `R` which
vanishes on the critical points of other indices (`TauCeti.signedMorseCochainExtension`), and an
`R`-linear form on all Morse chains restricts to an integral cochain of each index
(`TauCeti.signedMorseCochainRestriction`); restriction undoes extension. Both intertwine the
coboundary `δa = a ∘ ∂` with the total boundary with coefficients in `R`. Products of cochains,
such as the cup product of
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Cohomology`, are built from products of
linear forms on all Morse chains through them.

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `signedMorseCochainComplex`: the Morse cochain complex `Hom_ℤ(CM_*(f; ℤ), R)`.
* `signedMorseCochainComplex_X`, `signedMorseCochainComplex_d_apply`: its terms and its coboundary
  `δa = a ∘ ∂`.
* `signedMorseCochainComplex_d_eq_zero_of_signedMorseBoundaryAt_eq_zero`,
  `signedMorseCochainComplex_d_eq_zero_of_signedMorseBoundary_eq_zero`: the coboundary vanishes
  where the integral boundary does.
* `isZero_homology_signedMorseCochainComplex_of_finrank_lt`: the Morse cohomology vanishes above
  the dimension.
* `nonempty_linearEquiv_homology_zero_signedMorseCochainComplex`: with a unique minimum and zero
  boundary into degree `0`, the Morse cohomology in degree `0` is `R`.
* `intLinearMapEquiv_signedMorseBoundaryAt`: over a commutative ring `R`, the `R`-linear form of
  an integral cochain composed with the boundary is the `R`-linear form of its coboundary.
* `signedMorseCochainComplexIso`: over a commutative ring `R`, the integral Morse cochain complex
  is the `R`-dual of the Morse chain complex with coefficients in `R`.
* `signedMorseCochainComplexIso_hom_f_apply_single`,
  `signedMorseCochainComplexIso_inv_f_apply_single`: its values on the critical points.
* `IsMorseSmale.signedMorseCochainComplexIsoMorseCochainComplex`: with coefficients in `ZMod 2` it
  is the mod-two Morse cochain complex, with the value lemmas
  `IsMorseSmale.signedMorseCochainComplexIsoMorseCochainComplex_hom_f_apply_single` and
  `IsMorseSmale.signedMorseCochainComplexIsoMorseCochainComplex_inv_f_apply_single`.
* `signedMorseCochainComplexOrientationIso`: the isomorphism of Morse cochain complexes for two
  choices of orientation data, with `signedMorseCochainComplexOrientationIso_self`,
  `signedMorseCochainComplexOrientationIso_trans` and
  `signedMorseCochainComplexOrientationIso_symm`.

In the namespace `TauCeti`:

* `signedMorseCochainExtension`, `signedMorseCochainRestriction`: integral cochains as linear forms
  on all Morse chains, and back, with
  `signedMorseCochainRestriction_signedMorseCochainExtension` and, for linear forms of one degree,
  `signedMorseCochainExtension_signedMorseCochainRestriction`.
* `signedMorseCochainExtension_comp_signReversal`,
  `signedMorseCochainRestriction_comp_signReversal`: compatibility with sign reversals of the
  chains.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `signedMorseCochainExtension_comp_signedMorseBoundaryAt`,
  `signedMorseCochainRestriction_comp_signedMorseBoundaryAt`: compatibility with the coboundary.
* `signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff`: a cochain is a cocycle
  exactly when its extension vanishes on boundaries, and
  `signedMorseCochainRestriction_comp_signedMorseBoundary_mem_range`: the restriction of a form
  composed with the total Morse boundary is a coboundary.
* `comp_signedMorseBoundary_eq_zero_of_finrank_le`: a linear form of top degree vanishes on
  boundaries.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (Morse cohomology as the homology of the dual complex).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the Morse complex with integer coefficients and Morse cohomology).
-/

public section

universe u v

open CategoryTheory Limits Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X}
  {hf : IsMorse 𝓘(ℝ, E) f} {R : Type v} [Ring R]

variable (hX 𝔬 hf R) in
/-- **The Morse cochain complex with coefficients in a ring `R`.** When the integral Morse boundary
squares to zero, the cochain complex of `R`-modules whose term in degree `n` is the module
`Hom_ℤ(CM_n(f; ℤ), R)` of additive maps from the integral Morse chains of index `n` to `R`, with
coboundary `δa = a ∘ ∂` given by precomposition with the graded integral Morse boundary. Its
cohomology is the Morse cohomology of `f` and the pseudo-gradient with coefficients in `R`. -/
-- The body is exposed so that the terms of the complex compute to the modules of additive maps on
-- the integral Morse chains, which the statements of `signedMorseCochainComplex_X` and
-- `signedMorseCochainComplex_d` need.
@[expose]
noncomputable def signedMorseCochainComplex
    (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0) :
    CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of
    (fun n ↦ ModuleCat.of R
      (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R))
    (fun n ↦ ModuleCat.ofHom (LinearMap.lcomp R R (hX.signedMorseBoundaryAt 𝔬 hf ℤ n)))
    fun n ↦ by
      have h := (signedMorseBoundaryAt_comp_signedMorseBoundaryAt_eq_zero_iff hf).2 hsq n
      ext a p
      -- The composite sends `a` to `a ∘ ∂ ∘ ∂ = 0`.
      exact (congrArg a (LinearMap.congr_fun h _)).trans (map_zero a)

variable (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0)

/-- The term of the Morse cochain complex in degree `n` is the module of additive maps from the
integral Morse chains of index `n` to `R`. -/
@[simp]
theorem signedMorseCochainComplex_X (n : ℕ) :
    (hX.signedMorseCochainComplex 𝔬 hf R hsq).X n = ModuleCat.of R
      (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :=
  (rfl)

/-- The coboundary of the Morse cochain complex from degree `n` to degree `n + 1` is the transpose
of the graded integral Morse boundary from index `n + 1` to index `n`. -/
theorem signedMorseCochainComplex_d (n : ℕ) :
    (hX.signedMorseCochainComplex 𝔬 hf R hsq).d n (n + 1) =
      ModuleCat.ofHom (LinearMap.lcomp R R (hX.signedMorseBoundaryAt 𝔬 hf ℤ n)) := by
  simp [signedMorseCochainComplex]

/-- The Morse coboundary of a cochain `a` of index `n` is `a ∘ ∂`, its composite with the graded
integral Morse boundary from index `n + 1`. -/
@[simp]
theorem signedMorseCochainComplex_d_apply (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    (hX.signedMorseCochainComplex 𝔬 hf R hsq).d n (n + 1) a =
      a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ n := by
  rw [signedMorseCochainComplex_d]
  -- As in `signedMorseComplex_d_apply`, the morphism is typed between the terms of the complex,
  -- which are the modules of additive maps only by definition, so `simp` does not fire.
  exact ModuleCat.ofHom_apply _ a

/-- If the graded integral Morse boundary from index `n + 1` vanishes, so does the coboundary of the
Morse cochain complex from degree `n` to degree `n + 1`. -/
theorem signedMorseCochainComplex_d_eq_zero_of_signedMorseBoundaryAt_eq_zero (n : ℕ)
    (h0 : hX.signedMorseBoundaryAt 𝔬 hf ℤ n = 0) :
    (hX.signedMorseCochainComplex 𝔬 hf R hsq).d n (n + 1) = 0 := by
  rw [signedMorseCochainComplex_d, h0]
  ext a c
  -- Both sides are zero; the zero morphism is typed between the terms of the complex.
  simp only [ModuleCat.hom_ofHom, LinearMap.lcomp_apply', LinearMap.comp_zero]
  rfl

/-- If the total integral Morse boundary vanishes, every coboundary of the Morse cochain complex is
zero. -/
theorem signedMorseCochainComplex_d_eq_zero_of_signedMorseBoundary_eq_zero
    (h0 : hX.signedMorseBoundary 𝔬 hf ℤ = 0) (i j : ℕ) :
    (hX.signedMorseCochainComplex 𝔬 hf R hsq).d i j = 0 := by
  by_cases hij : (ComplexShape.up ℕ).Rel i j
  · obtain rfl : i + 1 = j := hij
    exact signedMorseCochainComplex_d_eq_zero_of_signedMorseBoundaryAt_eq_zero hsq i
      (signedMorseBoundaryAt_eq_zero_of_signedMorseBoundary_eq_zero h0 i)
  · exact (hX.signedMorseCochainComplex 𝔬 hf R hsq).shape i j hij

/-- The Morse cochain complex vanishes above the dimension of `M`. -/
theorem isZero_signedMorseCochainComplex_X_of_finrank_lt {n : ℕ} (hn : finrank ℝ E < n) :
    IsZero ((hX.signedMorseCochainComplex 𝔬 hf R hsq).X n) := by
  rw [signedMorseCochainComplex_X, ModuleCat.isZero_iff_subsingleton]
  have : IsEmpty {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} :=
    ⟨fun p ↦ (manifoldMorseIndex_le_finrank.trans_lt hn).ne p.property⟩
  infer_instance

/-- The Morse cohomology vanishes above the dimension of `M`. -/
theorem isZero_homology_signedMorseCochainComplex_of_finrank_lt {n : ℕ}
    (hn : finrank ℝ E < n) :
    IsZero ((hX.signedMorseCochainComplex 𝔬 hf R hsq).homology n) :=
  (HomologicalComplex.ExactAt.of_isZero
    (isZero_signedMorseCochainComplex_X_of_finrank_lt hsq hn)).isZero_homology

/-- **`H⁰ = R` with a unique minimum.** If `f` has a unique critical point `p` of index `0` and the
graded integral Morse boundary into index `0` vanishes, the Morse cohomology in degree `0` with
coefficients in `R` is `R`: the coboundary out of degree `0` is the transpose of that boundary, and
a cochain of index `0` is its value at `p`. -/
theorem nonempty_linearEquiv_homology_zero_signedMorseCochainComplex
    (h0 : hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 = 0)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 0})
    (hp : ∀ q : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 0}, q = p) :
    Nonempty ((hX.signedMorseCochainComplex 𝔬 hf R hsq).homology 0 ≃ₗ[R] R) := by
  let : Unique {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 0} := ⟨⟨p⟩, hp⟩
  set K := hX.signedMorseCochainComplex 𝔬 hf R hsq
  -- No coboundary enters degree `0`, and the coboundary out of it is the transpose of the
  -- boundary into degree `0`, which vanishes.
  have h₁ : K.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := K.shape _ _ (by simp)
  have h₂ : K.d 0 ((ComplexShape.up ℕ).next 0) = 0 := by
    rw [CochainComplex.next]
    exact signedMorseCochainComplex_d_eq_zero_of_signedMorseBoundaryAt_eq_zero hsq 0 h0
  exact ⟨(K.XIsoHomologyOfDEqZero 0 h₁ h₂).toLinearEquiv.symm.trans
    ((Finsupp.llift R ℤ R _).symm.trans (LinearEquiv.funUnique _ R R))⟩

/-! ### Change of coefficients -/

section CommRing

variable {R : Type v} [CommRing R]

/-- **The `R`-linear form of a coboundary.** The `R`-linear form associated with an integral
cochain `a`, evaluated on the graded boundary of a chain `c` with coefficients in `R`, is the value
at `c` of the `R`-linear form associated with the coboundary `a ∘ ∂`. -/
theorem intLinearMapEquiv_signedMorseBoundaryAt {n : ℕ}
    (a : ({q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = n} →₀ ℤ) →ₗ[ℤ] R)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1} →₀ R) :
    Finsupp.intLinearMapEquiv _ R R a (hX.signedMorseBoundaryAt 𝔬 hf R n c) =
      Finsupp.intLinearMapEquiv _ R R (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ n) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add]
  | single p r =>
    -- The boundary of `r • p` is `r` times the integral boundary of `p`, cast into `R`.
    have hp : hX.signedMorseBoundaryAt 𝔬 hf R n (Finsupp.single p r) =
        r • Finsupp.mapRange (Int.castAddHom R) (map_zero _)
          (hX.signedMorseBoundaryAt 𝔬 hf ℤ n (Finsupp.single p 1)) := by
      rw [mapRange_signedMorseBoundaryAt, ← map_smul]
      simp
    rw [hp, map_smul, Finsupp.intLinearMapEquiv_apply_mapRange,
      Finsupp.intLinearMapEquiv_apply_single, LinearMap.comp_apply]

/-- `intLinearMapEquiv_signedMorseBoundaryAt` for the `ModuleCat` form
`Finsupp.intLinearMapEquivModuleCat`, whose values are lifted to the universe of the chains. -/
private theorem intLinearMapEquivModuleCat_signedMorseBoundaryAt {n : ℕ}
    (a : ({q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = n} →₀ ℤ) →ₗ[ℤ] R)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1} →₀ R) :
    (Finsupp.intLinearMapEquivModuleCat _ R a (hX.signedMorseBoundaryAt 𝔬 hf R n c)).down =
      (Finsupp.intLinearMapEquivModuleCat _ R (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ n) c).down :=
  (Finsupp.intLinearMapEquivModuleCat_apply _ _).trans
    ((intLinearMapEquiv_signedMorseBoundaryAt a c).trans
      (Finsupp.intLinearMapEquivModuleCat_apply _ _).symm)

variable (R) in
/-- **The integral Morse cochains are the `R`-dual of the Morse chains with coefficients in `R`.**
For a commutative ring `R`, reading an additive map from the integral Morse chains to `R` as the
`R`-linear form on the Morse chains with coefficients in `R` with the same values on the critical
points is an isomorphism from the Morse cochain complex `Hom_ℤ(CM_*(f; ℤ), R)` to the `R`-dual
`Hom_R(CM_*(f; R), R)` of the Morse chain complex with coefficients in `R`. Here `R` is lifted to
the universe of the chains. -/
noncomputable def signedMorseCochainComplexIso :
    hX.signedMorseCochainComplex 𝔬 hf R hsq ≅
      (hX.signedMorseComplex 𝔬 hf R
        (signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_int hsq R)).linearYonedaObj R
        (ModuleCat.of R (ULift.{u} R)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Finsupp.intLinearMapEquivModuleCat
      {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} R).toModuleIso)
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      rw [ChainComplex.linearYonedaObj_d, signedMorseComplex_d, signedMorseCochainComplex_d]
      ext a : 2
      refine ModuleCat.hom_ext (Finsupp.lhom_ext fun p r ↦ ULift.ext ?_)
      -- The terms of both complexes are the modules of `Finsupp.intLinearMapEquivModuleCat` only by
      -- definition (`signedMorseCochainComplex_X`, `signedMorseComplex_X`), so the elementwise
      -- identity is applied with `exact` rather than rewritten into the goal.
      exact intLinearMapEquivModuleCat_signedMorseBoundaryAt a (Finsupp.single p r)

/-- The `R`-linear form associated with an integral cochain `a` of index `n` takes the value
`r * a p` at `r • p`, for every critical point `p` of index `n`. -/
-- The value of the isomorphism is a morphism of modules out of the chains with coefficients in `R`,
-- which are the terms of `signedMorseComplex` only by definition, so the source and target of the
-- morphism applied are named.
@[simp]
theorem signedMorseCochainComplexIso_hom_f_apply_single {n : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) (r : R) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier]
    (ConcreteCategory.hom (X := ModuleCat.of R (_ →₀ R)) (Y := ModuleCat.of R (ULift.{u} R))
      ((hX.signedMorseCochainComplexIso hsq R).hom.f n a) (Finsupp.single p r)).down =
      r * a (Finsupp.single p 1) :=
  (Finsupp.intLinearMapEquivModuleCat_apply a _).trans
    (Finsupp.intLinearMapEquiv_apply_single a p r)

/-- The integral cochain associated with an `R`-linear form `φ` on the Morse chains of index `n`
with coefficients in `R` takes the value `k • φ p` at `k • p`, for every critical point `p` of
index `n`. -/
-- The value of the inverse is an additive map on the integral chains, which are the terms of
-- `signedMorseCochainComplex` only by definition, so the target of the morphism applied is named.
@[simp]
theorem signedMorseCochainComplexIso_inv_f_apply_single {n : ℕ}
    (φ : ModuleCat.of R
        ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) ⟶
      ModuleCat.of R (ULift.{u} R))
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) (k : ℤ) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier]
    ConcreteCategory.hom (Y := ModuleCat.of R (_ →ₗ[ℤ] R))
      ((hX.signedMorseCochainComplexIso hsq R).inv.f n) φ (Finsupp.single p k) =
      k • (φ (Finsupp.single p 1)).down :=
  Finsupp.intLinearMapEquivModuleCat_symm_apply_single φ p k

end CommRing

namespace IsMorseSmale

/-- **The integral Morse cochain complex modulo two is the mod-two Morse cochain complex.** Under
the Morse–Smale condition, the Morse cochain complex `Hom_ℤ(CM_*(f; ℤ), ZMod 2)` is isomorphic to
the mod-two Morse cochain complex `Hom(CM_*(f; ZMod 2), ZMod 2)`, whatever the orientations of the
unstable manifolds. -/
-- The components are those of `signedMorseCochainComplexIso`. The isomorphism is built from them
-- rather than composed with an `eqToIso` along `IsMorseSmale.signedMorseComplex_zmod_two`, so that
-- its values compute by definition, as in the value lemmas below.
noncomputable def signedMorseCochainComplexIsoMorseCochainComplex (h : hX.IsMorseSmale) :
    hX.signedMorseCochainComplex 𝔬 hf (ZMod 2) hsq ≅ h.morseCochainComplex hf :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Finsupp.intLinearMapEquivModuleCat
      {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} (ZMod 2)).toModuleIso)
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      unfold morseCochainComplex
      rw [ChainComplex.linearYonedaObj_d, morseComplex_d,
        ← h.signedMorseBoundaryAt_eq_morseBoundaryAt (𝔬 := 𝔬), signedMorseCochainComplex_d]
      ext a : 2
      refine ModuleCat.hom_ext (Finsupp.lhom_ext fun p r ↦ ULift.ext ?_)
      -- As in `signedMorseCochainComplexIso`, the mod-two boundary being the integral one cast
      -- into `ZMod 2`.
      exact intLinearMapEquivModuleCat_signedMorseBoundaryAt a (Finsupp.single p r)

/-- The mod-two linear form associated with an integral cochain `a` of index `n` takes the value
`r * a p` at `r • p`, for every critical point `p` of index `n`. -/
-- As for `signedMorseCochainComplexIso_hom_f_apply_single`, the source and target of the morphism
-- applied are named.
@[simp]
theorem signedMorseCochainComplexIsoMorseCochainComplex_hom_f_apply_single (h : hX.IsMorseSmale)
    {n : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] ZMod 2)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) (r : ZMod 2) :
    (ConcreteCategory.hom (X := ModuleCat.of (ZMod 2) (_ →₀ ZMod 2))
      (Y := ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))
      ((h.signedMorseCochainComplexIsoMorseCochainComplex hsq).hom.f n a)
        (Finsupp.single p r)).down =
      r * a (Finsupp.single p 1) :=
  (Finsupp.intLinearMapEquivModuleCat_apply a _).trans
    (Finsupp.intLinearMapEquiv_apply_single a p r)

/-- The integral cochain associated with a mod-two linear form `φ` on the Morse chains of index `n`
takes the value `k • φ p` at `k • p`, for every critical point `p` of index `n`. -/
-- As for `signedMorseCochainComplexIso_inv_f_apply_single`, the target of the morphism applied is
-- named.
@[simp]
theorem signedMorseCochainComplexIsoMorseCochainComplex_inv_f_apply_single (h : hX.IsMorseSmale)
    {n : ℕ}
    (φ : ModuleCat.of (ZMod 2)
        ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ZMod 2) ⟶
      ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) (k : ℤ) :
    ConcreteCategory.hom (Y := ModuleCat.of (ZMod 2) (_ →ₗ[ℤ] ZMod 2))
      ((h.signedMorseCochainComplexIsoMorseCochainComplex hsq).inv.f n) φ (Finsupp.single p k) =
      k • (φ (Finsupp.single p 1)).down :=
  Finsupp.intLinearMapEquivModuleCat_symm_apply_single φ p k

end IsMorseSmale

end IsAdaptedPseudoGradient

/-! ### Cochains as linear forms on all Morse chains -/

section Extension

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

variable {R : Type v} [CommRing R]

variable (f R) in
/-- **An integral Morse cochain as a linear form on all Morse chains.** For a commutative ring
`R`, an additive map `a` from the integral Morse chains of index `i` to `R`, extended to the
`R`-linear form on all Morse chains with coefficients in `R` whose value on a chain is the value of
`a` on its part of index `i` (`TauCeti.signedMorseCochainExtension_apply`): it takes the value
`a p` at a critical point `p` of index `i` and vanishes at the critical points of other indices. -/
noncomputable def signedMorseCochainExtension (i : ℕ) :
    (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R) →ₗ[R]
      ((criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R) :=
  LinearMap.lcomp R R (Finsupp.lsubtypeDomain
      {p : criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f p = i}) ∘ₗ
    (Finsupp.intLinearMapEquiv _ R R).toLinearMap

/-- The value of the extension of an integral cochain `a` of index `i` on a chain `c` is the value
of the `R`-linear form associated with `a` on the part of index `i` of `c`. -/
theorem signedMorseCochainExtension_apply (i : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R)
    (c : criticalPoints 𝓘(ℝ, E) f →₀ R) :
    signedMorseCochainExtension f R i a c = Finsupp.intLinearMapEquiv _ R R a
      (c.subtypeDomain fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p = i) :=
  (rfl)

/-- The extension of an integral cochain `a` of index `i` takes at `r • q`, for a critical point
`q` of index `i`, the value `r * a q`. -/
@[simp]
theorem signedMorseCochainExtension_single_of_eq (i : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R)
    {q : criticalPoints 𝓘(ℝ, E) f} (hq : manifoldMorseIndex 𝓘(ℝ, E) f q = i) (r : R) :
    signedMorseCochainExtension f R i a (Finsupp.single q r) =
      r * a (Finsupp.single ⟨q, hq⟩ 1) := by
  rw [signedMorseCochainExtension_apply, Finsupp.subtypeDomain_single_of_pos
    (p := fun x : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f x = i) hq,
    Finsupp.intLinearMapEquiv_apply_single, smul_eq_mul]

/-- The extension of an integral cochain of index `i` vanishes at the critical points of index
other than `i`. -/
@[simp]
theorem signedMorseCochainExtension_single_of_ne (i : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R)
    {q : criticalPoints 𝓘(ℝ, E) f} (hq : manifoldMorseIndex 𝓘(ℝ, E) f q ≠ i) (r : R) :
    signedMorseCochainExtension f R i a (Finsupp.single q r) = 0 := by
  rw [signedMorseCochainExtension_apply, Finsupp.subtypeDomain_single_of_neg
    (p := fun x : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f x = i) hq, map_zero]

/-- On a chain of index `i`, read as a chain on all critical points, the extension of an integral
cochain `a` of index `i` is the `R`-linear form associated with `a`. -/
theorem signedMorseCochainExtension_mapDomain (i : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ R) :
    signedMorseCochainExtension f R i a (c.mapDomain Subtype.val) =
      Finsupp.intLinearMapEquiv _ R R a c := by
  rw [signedMorseCochainExtension_apply, Finsupp.subtypeDomain_mapDomain_subtype]

variable (f R) in
/-- **A linear form on all Morse chains as an integral Morse cochain.** For a commutative ring
`R`, an `R`-linear form `φ` on the Morse chains with coefficients in `R`, restricted to the chains
of index `n` and read as the additive map on the integral chains of index `n` with the same values
on the critical points (`TauCeti.signedMorseCochainRestriction_single`). -/
noncomputable def signedMorseCochainRestriction (n : ℕ) :
    ((criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R) →ₗ[R]
      (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :=
  (Finsupp.intLinearMapEquiv _ R R).symm.toLinearMap ∘ₗ
    LinearMap.lcomp R R (Finsupp.lmapDomain R R Subtype.val)

/-- The restriction of a linear form `φ` takes on an integral chain `c` of index `n` the value of
`φ` on `c`, with its coefficients cast into `R` and read as a chain on all critical points. -/
theorem signedMorseCochainRestriction_apply (n : ℕ)
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) :
    signedMorseCochainRestriction f R n φ c =
      φ ((Finsupp.mapRange (Int.castAddHom R) (map_zero _) c).mapDomain Subtype.val) := by
  rw [← Finsupp.intLinearMapEquiv_apply_mapRange (R := R)]
  simp [signedMorseCochainRestriction]

/-- The restriction of a linear form `φ` takes at `k • p`, for a critical point `p` of index `n`,
the value `k • φ p`. -/
@[simp]
theorem signedMorseCochainRestriction_single (n : ℕ)
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) (k : ℤ) :
    signedMorseCochainRestriction f R n φ (Finsupp.single p k) =
      k • φ (Finsupp.single p.val 1) := by
  simp [signedMorseCochainRestriction, Finsupp.intLinearMapEquiv_symm_apply_single]

/-- **Restriction undoes extension.** Restricting to the chains of index `i` the extension of an
integral cochain `a` of index `i` gives back `a`. -/
@[simp]
theorem signedMorseCochainRestriction_signedMorseCochainExtension (i : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainRestriction f R i (signedMorseCochainExtension f R i a) = a :=
  Finsupp.lhom_ext fun p k ↦ by
    rw [signedMorseCochainRestriction_single,
      signedMorseCochainExtension_single_of_eq _ _ p.property, one_mul,
      Finsupp.map_single_int a p k]

/-- **Extension undoes restriction** on linear forms of degree `n`. Extending the restriction to
the chains of index `n` of an `R`-linear form `φ` on all Morse chains which vanishes at the
critical points of index other than `n` gives back `φ`. -/
theorem signedMorseCochainExtension_signedMorseCochainRestriction (n : ℕ)
    {φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R}
    (hφ : ∀ p : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p ≠ n →
      φ (Finsupp.single p 1) = 0) :
    signedMorseCochainExtension f R n (signedMorseCochainRestriction f R n φ) = φ :=
  Finsupp.lhom_ext fun p r ↦ by
    by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f p = n
    · rw [signedMorseCochainExtension_single_of_eq _ _ hp, signedMorseCochainRestriction_single,
        one_smul, ← smul_eq_mul, ← map_smul, Finsupp.smul_single_one]
    · rw [signedMorseCochainExtension_single_of_ne _ _ hp, ← Finsupp.smul_single_one, map_smul,
        hφ p hp, smul_zero]

end Extension

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X} {hf : IsMorse 𝓘(ℝ, E) f}
  {R : Type v} [CommRing R]

/-- **Extension and the coboundary.** The extension of the coboundary `a ∘ ∂` of an integral
cochain `a` of index `i` is the extension of `a` composed with the total Morse boundary with
coefficients in `R`. -/
theorem signedMorseCochainExtension_comp_signedMorseBoundaryAt (i : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainExtension f R (i + 1) (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ i) =
      signedMorseCochainExtension f R i a ∘ₗ hX.signedMorseBoundary 𝔬 hf R := by
  refine LinearMap.ext fun c ↦ ?_
  rw [LinearMap.comp_apply, signedMorseCochainExtension_apply, signedMorseCochainExtension_apply,
    ← signedMorseBoundaryAt_subtypeDomain, intLinearMapEquiv_signedMorseBoundaryAt]

/-- **Restriction and the coboundary.** The coboundary `φ| ∘ ∂` of the restriction of a linear
form `φ` to the chains of index `n` is the restriction of `φ ∘ ∂` to the chains of index
`n + 1`. -/
theorem signedMorseCochainRestriction_comp_signedMorseBoundaryAt (n : ℕ)
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R) :
    signedMorseCochainRestriction f R n φ ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ n =
      signedMorseCochainRestriction f R (n + 1) (φ ∘ₗ hX.signedMorseBoundary 𝔬 hf R) := by
  refine LinearMap.ext fun c ↦ ?_
  rw [LinearMap.comp_apply, signedMorseCochainRestriction_apply,
    signedMorseCochainRestriction_apply, LinearMap.comp_apply, mapRange_signedMorseBoundaryAt,
    mapDomain_signedMorseBoundaryAt]

/-- **Restricting to index zero kills boundaries.** The restriction to the integral chains of index
`0` of a linear form composed with the total Morse boundary vanishes, since the Morse boundary of a
critical point of index `0` is zero. -/
@[simp]
theorem signedMorseCochainRestriction_zero_comp_signedMorseBoundary
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R) :
    signedMorseCochainRestriction f R 0 (φ ∘ₗ hX.signedMorseBoundary 𝔬 hf R) = 0 :=
  Finsupp.lhom_ext fun p k ↦ by
    rw [signedMorseCochainRestriction_single, LinearMap.comp_apply,
      signedMorseBoundary_single_eq_zero_of_morseIndex_eq_zero hf p.property, map_zero, smul_zero,
      LinearMap.zero_apply]

/-- **Cocycles extend to forms vanishing on boundaries.** The extension of an integral cochain `a`
of index `i` vanishes on boundaries exactly when `a ∘ ∂` vanishes on the integral chains of index
`i + 1`. -/
theorem signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff {i : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainExtension f R i a ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0 ↔
      a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ i = 0 := by
  rw [← signedMorseCochainExtension_comp_signedMorseBoundaryAt]
  exact ⟨fun h0 ↦ by rw [← signedMorseCochainRestriction_signedMorseCochainExtension (i + 1)
    (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ i), h0, map_zero], fun h0 ↦ by rw [h0, map_zero]⟩

/-- **Forms of top degree kill boundaries.** On a manifold of dimension at most `n`, a linear form
on the Morse chains vanishing at the critical points of index other than `n` vanishes on
boundaries, since there is no critical point of index `n + 1`. -/
theorem comp_signedMorseBoundary_eq_zero_of_finrank_le {n : ℕ} (hn : finrank ℝ E ≤ n)
    {φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R}
    (hφ : ∀ p : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p ≠ n →
      φ (Finsupp.single p 1) = 0) :
    φ ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0 := by
  rw [← signedMorseCochainExtension_signedMorseCochainRestriction n hφ,
    signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff]
  have : IsEmpty {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1} :=
    ⟨fun p ↦ by
      have := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := p.val.val)
      have := p.property
      omega⟩
  exact LinearMap.ext fun c ↦ by rw [Subsingleton.elim c 0, map_zero, LinearMap.zero_apply]

/-- **Restrictions of forms composed with the boundary are coboundaries.** The restriction to the
integral chains of index `n` of a linear form composed with the total Morse boundary is the
coboundary of a cochain of degree `n - 1`; for `n = 0` it vanishes. -/
theorem signedMorseCochainRestriction_comp_signedMorseBoundary_mem_range
    (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0) (n : ℕ)
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R) :
    signedMorseCochainRestriction f R n (φ ∘ₗ hX.signedMorseBoundary 𝔬 hf R) ∈
      LinearMap.range ((hX.signedMorseCochainComplex 𝔬 hf R hsq).d (n - 1) n).hom := by
  rcases n with _ | n
  · rw [signedMorseCochainRestriction_zero_comp_signedMorseBoundary]
    exact Submodule.zero_mem _
  · exact ⟨signedMorseCochainRestriction f R n φ,
      (signedMorseCochainComplex_d_apply hsq n _).trans
        (signedMorseCochainRestriction_comp_signedMorseBoundaryAt n φ)⟩

end IsAdaptedPseudoGradient

/-! ### Cochains as linear forms, and sign reversals -/

section SignReversal

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

variable {R : Type v} [CommRing R] (S : Set (criticalPoints 𝓘(ℝ, E) f)) [DecidablePred (· ∈ S)]

/-- **Extension and sign reversal.** Extending to all Morse chains an integral cochain of index `i`
composed with the sign reversal on the points of `S` of index `i` gives the extension of the
cochain composed with the sign reversal on `S`. -/
theorem signedMorseCochainExtension_comp_signReversal (i : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainExtension f R i (a ∘ₗ (Finsupp.signReversal ℤ
        {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} |
          ↑p ∈ S}).toLinearMap) =
      signedMorseCochainExtension f R i a ∘ₗ (Finsupp.signReversal R S).toLinearMap := by
  refine Finsupp.lhom_ext fun q r ↦ ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.signReversal_single]
  by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f q = i
  · rw [signedMorseCochainExtension_single_of_eq _ _ hq,
      signedMorseCochainExtension_single_of_eq _ _ hq, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,
      Finsupp.signReversal_single]
    by_cases hS : q ∈ S <;> simp [hS]
  · rw [signedMorseCochainExtension_single_of_ne _ _ hq,
      signedMorseCochainExtension_single_of_ne _ _ hq]

/-- **Restriction and sign reversal.** Restricting to the chains of index `n` a linear form composed
with the sign reversal on `S` gives the restriction of the form composed with the sign reversal on
the points of `S` of index `n`. -/
theorem signedMorseCochainRestriction_comp_signReversal (n : ℕ)
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R) :
    signedMorseCochainRestriction f R n (φ ∘ₗ (Finsupp.signReversal R S).toLinearMap) =
      signedMorseCochainRestriction f R n φ ∘ₗ (Finsupp.signReversal ℤ
        {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
          ↑p ∈ S}).toLinearMap :=
  Finsupp.lhom_ext fun p k ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.signReversal_single,
      signedMorseCochainRestriction_single, signedMorseCochainRestriction_single,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.signReversal_single]
    by_cases hS : ↑p ∈ S <;> simp [hS]

end SignReversal

namespace IsAdaptedPseudoGradient

/-! ### Changing the orientation data -/

section OrientationChange

variable {hX : IsAdaptedPseudoGradient f X} {𝔬 𝔬' : MorseOrientation f X}
  {hf : IsMorse 𝓘(ℝ, E) f} {R : Type v} [Ring R]
  (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0)
  (hsq' : hX.signedMorseBoundary 𝔬' hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬' hf ℤ = 0)

variable (R) in
/-- **The integral Morse cochain complex does not depend on the orientation data.** For two choices
`𝔬` and `𝔬'` of orientation data for which the integral Morse boundary squares to zero, the Morse
cochain complexes `Hom_ℤ(CM_*(f; ℤ), R)` are isomorphic. In each degree the isomorphism composes a
cochain with the sign reversal of the integral chains on the reversal set of `𝔬` and `𝔬'`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainComplexOrientationIso_hom_f_apply`), the
transpose of the orientation-change isomorphism
`TauCeti.IsAdaptedPseudoGradient.signedMorseComplexIso` of chain complexes. -/
noncomputable def signedMorseCochainComplexOrientationIso [DecidablePred (· ∈ 𝔬.reversalSet 𝔬')] :
    hX.signedMorseCochainComplex 𝔬 hf R hsq ≅ hX.signedMorseCochainComplex 𝔬' hf R hsq' :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (LinearEquiv.ofInvolutive (LinearMap.lcomp R R (Finsupp.signReversal ℤ
      {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
        ↑p ∈ 𝔬.reversalSet 𝔬'}).toLinearMap) fun a ↦ LinearMap.ext fun c ↦ by
          simp).toModuleIso) <| by
    rintro n _ rfl
    rw [signedMorseCochainComplex_d, signedMorseCochainComplex_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun (a : ({p : criticalPoints 𝓘(ℝ, E) f //
      manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) ↦ ?_)
    -- The terms of the cochain complexes are the modules of additive maps on the integral chains
    -- only by definition (`signedMorseCochainComplex_X`), so the goal is stated on those maps.
    change (a ∘ₗ (Finsupp.signReversal ℤ _).toLinearMap) ∘ₗ hX.signedMorseBoundaryAt 𝔬' hf ℤ n =
      (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ n) ∘ₗ (Finsupp.signReversal ℤ _).toLinearMap
    rw [signedMorseBoundaryAt_eq_signReversal_comp 𝔬 𝔬' hf ℤ n]
    refine LinearMap.ext fun c ↦ ?_
    simp

variable [DecidablePred (· ∈ 𝔬.reversalSet 𝔬')]

/-- The orientation-change isomorphism composes a cochain with the sign reversal of the integral
chains on the reversal set. -/
@[simp]
theorem signedMorseCochainComplexOrientationIso_hom_f_apply (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    (hX.signedMorseCochainComplexOrientationIso R hsq hsq').hom.f n a =
      a ∘ₗ (Finsupp.signReversal ℤ
        {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
          ↑p ∈ 𝔬.reversalSet 𝔬'}).toLinearMap :=
  (rfl)

/-- The inverse of the orientation-change isomorphism also composes a cochain with the sign
reversal of the integral chains on the reversal set. -/
@[simp]
theorem signedMorseCochainComplexOrientationIso_inv_f_apply (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    (hX.signedMorseCochainComplexOrientationIso R hsq hsq').inv.f n a =
      a ∘ₗ (Finsupp.signReversal ℤ
        {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
          ↑p ∈ 𝔬.reversalSet 𝔬'}).toLinearMap :=
  (rfl)

/-- **The orientation-change isomorphism from orientation data to themselves is the identity.** -/
@[simp]
theorem signedMorseCochainComplexOrientationIso_self [DecidablePred (· ∈ 𝔬.reversalSet 𝔬)] :
    hX.signedMorseCochainComplexOrientationIso R hsq hsq = Iso.refl _ := by
  ext n : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun (a : ({p : criticalPoints 𝓘(ℝ, E) f //
    manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) ↦ LinearMap.ext fun c ↦ ?_)
  -- The component in degree `n` composes a cochain with the sign reversal of the integral chains
  -- on the empty reversal set.
  exact congrArg a (DFunLike.congr_fun (Finsupp.signReversal_eq_refl (R := ℤ) (A := ℤ)
    (S := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
      ↑p ∈ 𝔬.reversalSet 𝔬}) fun p hp ↦ by simp at hp) c)

/-- **The orientation-change isomorphisms compose.** For three choices `𝔬`, `𝔬'` and `𝔬''` of
orientation data, the isomorphism of Morse cochain complexes from `𝔬` to `𝔬'` followed by that from
`𝔬'` to `𝔬''` is the isomorphism from `𝔬` to `𝔬''`. -/
theorem signedMorseCochainComplexOrientationIso_trans {𝔬'' : MorseOrientation f X}
    (hsq'' : hX.signedMorseBoundary 𝔬'' hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬'' hf ℤ = 0)
    [DecidablePred (· ∈ 𝔬'.reversalSet 𝔬'')] [DecidablePred (· ∈ 𝔬.reversalSet 𝔬'')] :
    hX.signedMorseCochainComplexOrientationIso R hsq hsq' ≪≫
        hX.signedMorseCochainComplexOrientationIso R hsq' hsq'' =
      hX.signedMorseCochainComplexOrientationIso R hsq hsq'' := by
  ext n : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun (a : ({p : criticalPoints 𝓘(ℝ, E) f //
    manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) ↦ LinearMap.ext fun c ↦ ?_)
  -- The composite composes a cochain with the sign reversals of the integral chains on the
  -- reversal sets of `𝔬'` and `𝔬''` and of `𝔬` and `𝔬'`, which compose by symmetric difference.
  have h := Finsupp.signReversal_trans_signReversal (R := ℤ) (A := ℤ)
    (S := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
      ↑p ∈ 𝔬'.reversalSet 𝔬''})
    (T := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
      ↑p ∈ 𝔬.reversalSet 𝔬'})
    (U := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
      ↑p ∈ 𝔬.reversalSet 𝔬''})
    fun _ ↦ by rw [xor_comm]; exact MorseOrientation.mem_reversalSet_iff_xor hX hf
  exact congrArg a (DFunLike.congr_fun h c)

/-- **The orientation-change isomorphisms are inverse to each other.** -/
theorem signedMorseCochainComplexOrientationIso_symm [DecidablePred (· ∈ 𝔬'.reversalSet 𝔬)] :
    (hX.signedMorseCochainComplexOrientationIso R hsq hsq').symm =
      hX.signedMorseCochainComplexOrientationIso R hsq' hsq := by
  ext n : 2
  refine ModuleCat.hom_ext (LinearMap.ext fun (a : ({p : criticalPoints 𝓘(ℝ, E) f //
    manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) ↦ LinearMap.ext fun c ↦ ?_)
  -- Both components compose a cochain with the sign reversal of the integral chains on the same
  -- reversal set.
  exact congrArg a (DFunLike.congr_fun (Finsupp.signReversal_congr (R := ℤ) (A := ℤ)
    (S := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
      ↑p ∈ 𝔬.reversalSet 𝔬'})
    (T := {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} |
      ↑p ∈ 𝔬'.reversalSet 𝔬})
    fun _ ↦ by rw [MorseOrientation.reversalSet_comm hX hf]) c)

end OrientationChange

end IsAdaptedPseudoGradient

end TauCeti
