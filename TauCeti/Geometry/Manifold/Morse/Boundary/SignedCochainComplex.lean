/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Cochain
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

**Cochains as linear forms on all Morse chains.** For a commutative ring `R`, an integral cochain
of index `i` extends to the `R`-linear form on all Morse chains with coefficients in `R` which
vanishes on the critical points of other indices (`TauCeti.signedMorseCochainExtension`), and an
`R`-linear form on all Morse chains restricts to an integral cochain of each index
(`TauCeti.signedMorseCochainRestriction`); restriction undoes extension. Both intertwine the
coboundary `δa = a ∘ ∂` with the total boundary with coefficients in `R`. Products of cochains,
such as the cup product of
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.SignedCohomology`, are built from products of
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
* `signedMorseCochainComplexIso`: over a commutative ring `R`, the integral Morse cochain complex
  is the `R`-dual of the Morse chain complex with coefficients in `R`.
* `signedMorseCochainComplexIso_hom_f_apply_single`,
  `signedMorseCochainComplexIso_inv_f_apply_single`: its values on the critical points.
* `IsMorseSmale.signedMorseCochainComplexIsoMorseCochainComplex`: with coefficients in `ZMod 2` it
  is the mod-two Morse cochain complex, with the value lemmas
  `IsMorseSmale.signedMorseCochainComplexIsoMorseCochainComplex_hom_f_apply_single` and
  `IsMorseSmale.signedMorseCochainComplexIsoMorseCochainComplex_inv_f_apply_single`.

In the namespace `TauCeti`:

* `signedMorseCochainExtension`, `signedMorseCochainRestriction`: integral cochains as linear forms
  on all Morse chains, and back, with
  `signedMorseCochainRestriction_signedMorseCochainExtension`.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `signedMorseCochainExtension_comp_signedMorseBoundaryAt`,
  `signedMorseCochainRestriction_comp_signedMorseBoundaryAt`: compatibility with the coboundary.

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

/-- The `R`-linear form associated with an integral cochain `a`, evaluated on the boundary of
`r • p` with coefficients in `R`, is `r` times the value of `a` on the integral boundary of `p`:
it is the value at `r • p` of the form associated with the coboundary `a ∘ ∂`. -/
private theorem intLinearMapEquiv_signedMorseBoundaryAt {n : ℕ}
    (a : ({q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = n} →₀ ℤ) →ₗ[ℤ] R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1}) (r : R) :
    (Finsupp.intLinearMapEquivModuleCat _ R a
        (hX.signedMorseBoundaryAt 𝔬 hf R n (Finsupp.single p r))).down =
      (Finsupp.intLinearMapEquivModuleCat _ R (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ n)
        (Finsupp.single p r)).down := by
  have hp : hX.signedMorseBoundaryAt 𝔬 hf R n (Finsupp.single p r) =
      r • Finsupp.mapRange (Int.castAddHom R) (map_zero _)
        (hX.signedMorseBoundaryAt 𝔬 hf ℤ n (Finsupp.single p 1)) := by
    rw [mapRange_signedMorseBoundaryAt, ← map_smul]
    simp
  rw [Finsupp.intLinearMapEquivModuleCat_apply, Finsupp.intLinearMapEquivModuleCat_apply, hp,
    map_smul, Finsupp.intLinearMapEquiv_apply_mapRange, Finsupp.intLinearMapEquiv_apply_single,
    LinearMap.comp_apply]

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
      exact intLinearMapEquiv_signedMorseBoundaryAt a p r

/-- The `R`-linear form associated with an integral cochain `a` of index `n` takes the value
`r * a p` at `r • p`, for every critical point `p` of index `n`. -/
-- The value of the isomorphism is a morphism of modules out of the chains with coefficients in `R`,
-- which are the terms of `signedMorseComplex` only by definition, so the source and target of the
-- morphism applied are named.
@[simp]
theorem signedMorseCochainComplexIso_hom_f_apply_single {n : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) (r : R) :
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
      exact intLinearMapEquiv_signedMorseBoundaryAt a p r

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
  rw [← Finsupp.intLinearMapEquiv_apply_mapRange (R := R), signedMorseCochainRestriction,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.lcomp_apply', LinearMap.comp_apply, Finsupp.lmapDomain_apply]

/-- The restriction of a linear form `φ` takes at `k • p`, for a critical point `p` of index `n`,
the value `k • φ p`. -/
@[simp]
theorem signedMorseCochainRestriction_single (n : ℕ)
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) (k : ℤ) :
    signedMorseCochainRestriction f R n φ (Finsupp.single p k) =
      k • φ (Finsupp.single p.val 1) := by
  rw [signedMorseCochainRestriction, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Finsupp.intLinearMapEquiv_symm_apply_single, LinearMap.lcomp_apply', LinearMap.comp_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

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
  refine Finsupp.lhom_ext fun p r ↦ ?_
  rw [LinearMap.comp_apply]
  by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f p = i + 1
  · -- The boundary of `r • p` is the graded boundary of `r • p`, cast from the integral one.
    have hb : hX.signedMorseBoundaryAt 𝔬 hf R i (Finsupp.single ⟨p, hp⟩ r) =
        r • Finsupp.mapRange (Int.castAddHom R) (map_zero _)
          (hX.signedMorseBoundaryAt 𝔬 hf ℤ i (Finsupp.single ⟨p, hp⟩ 1)) := by
      rw [mapRange_signedMorseBoundaryAt, ← map_smul]
      simp
    rw [signedMorseCochainExtension_single_of_eq _ _ hp, ← Finsupp.mapDomain_single
      (f := Subtype.val) (b := r)
      (a := (⟨p, hp⟩ : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i + 1})),
      ← mapDomain_signedMorseBoundaryAt, signedMorseCochainExtension_mapDomain, hb, map_smul,
      Finsupp.intLinearMapEquiv_apply_mapRange, smul_eq_mul, LinearMap.comp_apply]
  · -- The boundary of `r • p` has no part of index `i`.
    have hb : (hX.signedMorseBoundary 𝔬 hf R (Finsupp.single p r)).subtypeDomain
        (fun q : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f q = i) = 0 := by
      ext q
      rw [Finsupp.subtypeDomain_apply, signedMorseBoundary_single_apply,
        signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (by rw [q.property]; exact hp),
        Int.cast_zero, mul_zero, Finsupp.coe_zero, Pi.zero_apply]
    rw [signedMorseCochainExtension_single_of_ne _ _ hp, signedMorseCochainExtension_apply, hb,
      map_zero]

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

end IsAdaptedPseudoGradient

end TauCeti
