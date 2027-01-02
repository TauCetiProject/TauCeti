/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Differential

/-!
# The Morse complex with coefficients in a local system

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale
pseudo-gradient adapted to `f` (`h : hX.IsMorseSmale`), `𝔬` orientation data for the unstable
manifolds and `L` a local coefficient system of `R`-modules on `M`. The Morse boundary with
coefficients in `L` (`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundary`) squares to zero
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseBoundary_comp_twistedMorseBoundary`), so
it is the differential of the **Morse complex with coefficients in `L`**
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplex`).

The complex is written in the cohomological grading `C^{-n} = C_n` of differential graded modules,
with the families supported on the critical points of Morse index `n` in degree `-n`
(`TauCeti.twistedMorseGrading`), the boundary having degree one there
(`TauCeti.IsAdaptedPseudoGradient.isHomogeneous_twistedMorseBoundary`), so that it compares
directly with the DG Morse complex. Its cohomology in degree `-n` is the Morse homology of
`(f, X)` in degree `n` with coefficients in `L`. It is a functor of the local system: a morphism of
local systems, applied at every critical point, is a cochain map
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexMap`), and isomorphic local
systems give isomorphic complexes
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexIso`).

When `p` is the only critical point of Morse index `k`, the term of degree `-k` is the fibre `L(p)`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexXEquivFiber`). Between two
critical points each alone in its index, the differential is then the component of the twisted
boundary from one to the other
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexXEquivFiber_d`), so the cycles
and boundaries there are its kernel and image. This computes the homology of Morse functions with
few critical points, such as those with one critical point of each index.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `twistedMorseComplex`: the Morse complex with coefficients in `L`.
* `twistedMorseComplexToChains`, `twistedMorseComplexOfChains`: its terms read among all chains,
  and the part of a chain in a given degree.
* `projective_twistedMorseComplex_X`: its terms are projective when the fibres of `L` are.
* `twistedMorseComplexXEquivFiber`: the term at the only critical point of an index is the fibre
  of `L` there, with inverse `twistedMorseComplexXEquivFiber_symm_apply`.
* `twistedMorseComplexMap`, `twistedMorseComplexIso`: the cochain map of a morphism of local
  systems, and the isomorphism of an isomorphism.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.2 (orientations) and §2.4 (the Morse complex over `ℤ`).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (local coefficients).
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {R : Type u} [Ring R]

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X}

namespace IsMorseSmale

variable (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {𝔬 : MorseOrientation f X}
  {L : LocalCoefficientSystem.{u, v, w} R (TopCat.of M)}

/-! ### The complex -/

variable (𝔬 L) in
/-- **The Morse complex with coefficients in a local system `L`.** It is written in the
cohomological grading `C^{-n} = C_n` of differential graded modules, so that it compares with the
DG Morse complex: its term of degree `n` is the module of families `c` with `c p ∈ L(p)`, supported
on the critical points `p` of Morse index `-n` (`TauCeti.twistedMorseGrading`), and its
differential is the restriction of the twisted boundary
`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundary`, which squares to zero
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseBoundary_comp_twistedMorseBoundary`).
Its cohomology in degree `-n` is the Morse homology of `(f, X)` in degree `n` with coefficients in
`L`. -/
@[expose] noncomputable def twistedMorseComplex : CochainComplex (ModuleCat.{max v w} R) ℤ :=
  gradedCochainComplex _ (hX.twistedMorseBoundary 𝔬 L hf) (isHomogeneous_twistedMorseBoundary hf)
    fun _ c ↦ h.twistedMorseBoundary_twistedMorseBoundary hf 𝔬 L c

variable (𝔬 L) in
/-- The term of degree `n` of the Morse complex with coefficients in `L` is the module of families
supported on the critical points of Morse index `-n`. -/
@[expose] noncomputable def twistedMorseComplexXEquiv (n : ℤ) :
    (h.twistedMorseComplex hf 𝔬 L).X n ≃ₗ[R] twistedMorseGrading (E := E) f L n :=
  gradedCochainComplexXEquiv n

/-- Under `twistedMorseComplexXEquiv`, the differential of the Morse complex with coefficients in
`L` between any two consecutive degrees is the twisted boundary. -/
theorem twistedMorseComplexXEquiv_d_of_add_one_eq {n n' : ℤ} (hn : n + 1 = n')
    (c : (h.twistedMorseComplex hf 𝔬 L).X n) :
    (h.twistedMorseComplexXEquiv hf 𝔬 L n' (((h.twistedMorseComplex hf 𝔬 L).d n n').hom c) :
        (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
      hX.twistedMorseBoundary 𝔬 L hf (h.twistedMorseComplexXEquiv hf 𝔬 L n c) := by
  unfold twistedMorseComplexXEquiv twistedMorseComplex
  exact gradedCochainComplexXEquiv_d_of_add_one_eq hn c

/-- Two cochain maps into the Morse complex with coefficients in `L` agree when they agree on
families, under `twistedMorseComplexXEquiv`. -/
theorem twistedMorseComplex_hom_ext {C : CochainComplex (ModuleCat.{max v w} R) ℤ}
    {φ ψ : C ⟶ h.twistedMorseComplex hf 𝔬 L}
    (hφψ : ∀ n (x : C.X n),
      (h.twistedMorseComplexXEquiv hf 𝔬 L n ((φ.f n).hom x) :
          (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
        h.twistedMorseComplexXEquiv hf 𝔬 L n ((ψ.f n).hom x)) : φ = ψ := by
  ext n x
  exact (h.twistedMorseComplexXEquiv hf 𝔬 L n).injective (Subtype.ext (hφψ n x))

/-- The Morse complex with coefficients in `L` vanishes in every cohomological degree `n` such that
no critical point has Morse index `-n`. -/
theorem isZero_twistedMorseComplex_X_of_forall_ne {n : ℤ}
    (hn : ∀ p : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) ≠ -n) :
    Limits.IsZero ((h.twistedMorseComplex hf 𝔬 L).X n) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun x y ↦ (h.twistedMorseComplexXEquiv hf 𝔬 L n).injective
    (Subtype.ext (funext fun p ↦ ?_))⟩
  rw [mem_twistedMorseGrading_iff.1 (h.twistedMorseComplexXEquiv hf 𝔬 L n x).property p (hn p),
    mem_twistedMorseGrading_iff.1 (h.twistedMorseComplexXEquiv hf 𝔬 L n y).property p (hn p)]

/-- The Morse complex with coefficients in `L` vanishes in the cohomological degrees below minus
the dimension of `M`, since no critical point has Morse index above the dimension. -/
theorem isZero_twistedMorseComplex_X_of_lt_neg_finrank {n : ℤ}
    (hn : n < -(Module.finrank ℝ E : ℤ)) :
    Limits.IsZero ((h.twistedMorseComplex hf 𝔬 L).X n) :=
  h.isZero_twistedMorseComplex_X_of_forall_ne hf fun p ↦ by
    have : manifoldMorseIndex 𝓘(ℝ, E) f (p : M) ≤ Module.finrank ℝ E :=
      manifoldMorseIndex_le_finrank
    omega

/-- The Morse complex with coefficients in `L` vanishes in positive cohomological degrees, since no
critical point has negative Morse index. -/
theorem isZero_twistedMorseComplex_X_of_pos {n : ℤ} (hn : 0 < n) :
    Limits.IsZero ((h.twistedMorseComplex hf 𝔬 L).X n) :=
  h.isZero_twistedMorseComplex_X_of_forall_ne hf fun _ ↦ by omega

/-- The homology of the Morse complex with coefficients in `L` vanishes in the cohomological
degrees below minus the dimension of `M`, where the complex itself vanishes. -/
theorem isZero_homology_twistedMorseComplex_of_lt_neg_finrank {n : ℤ}
    (hn : n < -(Module.finrank ℝ E : ℤ)) :
    Limits.IsZero ((h.twistedMorseComplex hf 𝔬 L).homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _
    (h.isZero_twistedMorseComplex_X_of_lt_neg_finrank hf hn)

/-- The homology of the Morse complex with coefficients in `L` vanishes in positive cohomological
degrees, where the complex itself vanishes. -/
theorem isZero_homology_twistedMorseComplex_of_pos {n : ℤ} (hn : 0 < n) :
    Limits.IsZero ((h.twistedMorseComplex hf 𝔬 L).homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (h.isZero_twistedMorseComplex_X_of_pos hf hn)

variable (𝔬 L) in
/-- The term of degree `n` of the Morse complex with coefficients in `L`, read among all chains:
the inclusion of the chains supported on the critical points of Morse index `-n`. -/
noncomputable def twistedMorseComplexToChains (n : ℤ) :
    (h.twistedMorseComplex hf 𝔬 L).X n →ₗ[R]
      ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :=
  (twistedMorseGrading f L n).subtype ∘ₗ (h.twistedMorseComplexXEquiv hf 𝔬 L n).toLinearMap

variable (𝔬 L) in
/-- The part of index `-n` of a chain (`TauCeti.homogeneousProj`), as an element of the
term of degree `n` of the Morse complex with coefficients in `L`. -/
noncomputable def twistedMorseComplexOfChains (n : ℤ) :
    ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) →ₗ[R]
      (h.twistedMorseComplex hf 𝔬 L).X n :=
  (h.twistedMorseComplexXEquiv hf 𝔬 L n).symm.toLinearMap ∘ₗ
    homogeneousProj (twistedMorseGrading f L) n

variable {hf}

/-- An element of the term of degree `n` of the Morse complex with coefficients in `L`, read among
all chains, is the family it corresponds to under `twistedMorseComplexXEquiv`. -/
theorem twistedMorseComplexToChains_apply (n : ℤ) (x : (h.twistedMorseComplex hf 𝔬 L).X n) :
    h.twistedMorseComplexToChains hf 𝔬 L n x = h.twistedMorseComplexXEquiv hf 𝔬 L n x := by
  simp [twistedMorseComplexToChains]

/-- Reading the terms of the Morse complex with coefficients in `L` among all chains is
injective. -/
theorem twistedMorseComplexToChains_injective (n : ℤ) :
    Function.Injective (h.twistedMorseComplexToChains hf 𝔬 L n) :=
  Subtype.val_injective.comp (h.twistedMorseComplexXEquiv hf 𝔬 L n).injective

/-- An element of the term of degree `n` of the Morse complex with coefficients in `L`, read among
all chains, lies in degree `n` of the Morse-index grading. -/
theorem twistedMorseComplexToChains_mem (n : ℤ) (x : (h.twistedMorseComplex hf 𝔬 L).X n) :
    h.twistedMorseComplexToChains hf 𝔬 L n x ∈ twistedMorseGrading f L n :=
  (h.twistedMorseComplexXEquiv hf 𝔬 L n x).property

/-- Read among all chains, the differential of the Morse complex with coefficients in `L` is the
twisted boundary. -/
theorem twistedMorseComplexToChains_d {n n' : ℤ} (hn : n + 1 = n')
    (x : (h.twistedMorseComplex hf 𝔬 L).X n) :
    h.twistedMorseComplexToChains hf 𝔬 L n' (((h.twistedMorseComplex hf 𝔬 L).d n n').hom x) =
      hX.twistedMorseBoundary 𝔬 L hf (h.twistedMorseComplexToChains hf 𝔬 L n x) :=
  h.twistedMorseComplexXEquiv_d_of_add_one_eq hf hn x

/-- Read among all chains, the part of degree `n` of a chain is its projection onto degree `n` of
the Morse-index grading. -/
@[simp]
theorem twistedMorseComplexToChains_ofChains (n : ℤ)
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    h.twistedMorseComplexToChains hf 𝔬 L n (h.twistedMorseComplexOfChains hf 𝔬 L n c) =
      homogeneousComponent (twistedMorseGrading f L) n c := by
  simp [twistedMorseComplexToChains, twistedMorseComplexOfChains]

/-- Taking the part of degree `n` of an element of degree `n`, read among all chains, gives the
element back. -/
@[simp]
theorem twistedMorseComplexOfChains_toChains (n : ℤ)
    (x : (h.twistedMorseComplex hf 𝔬 L).X n) :
    h.twistedMorseComplexOfChains hf 𝔬 L n (h.twistedMorseComplexToChains hf 𝔬 L n x) = x :=
  h.twistedMorseComplexToChains_injective n (by
    rw [h.twistedMorseComplexToChains_ofChains,
      homogeneousComponent_apply_of_mem _ (h.twistedMorseComplexToChains_mem n x)])

/-- The part of degree `n` of an element of another degree `n'`, read among all chains, is zero. -/
theorem twistedMorseComplexOfChains_toChains_of_ne {n n' : ℤ} (hn : n ≠ n')
    (x : (h.twistedMorseComplex hf 𝔬 L).X n') :
    h.twistedMorseComplexOfChains hf 𝔬 L n (h.twistedMorseComplexToChains hf 𝔬 L n' x) = 0 :=
  h.twistedMorseComplexToChains_injective n (by
    rw [h.twistedMorseComplexToChains_ofChains,
      homogeneousComponent_apply_of_mem_ne _ (h.twistedMorseComplexToChains_mem n' x) (Ne.symm hn),
      map_zero])

/-- The part of degree `n` of a chain supported at a single critical point whose Morse index is not
`-n` is zero. -/
theorem twistedMorseComplexOfChains_single_of_ne [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
    {n : ℤ} {p : criticalPoints 𝓘(ℝ, E) f} (hp : (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) ≠ -n)
    (a : L.obj (FundamentalGroupoid.mk (p : M))) :
    h.twistedMorseComplexOfChains hf 𝔬 L n (Pi.single p a) = 0 := by
  refine h.twistedMorseComplexToChains_injective n ?_
  rw [h.twistedMorseComplexToChains_ofChains, map_zero]
  funext q
  rw [homogeneousComponent_twistedMorseGrading_apply]
  split_ifs with hq
  · exact Pi.single_eq_of_ne (M := fun p : criticalPoints 𝓘(ℝ, E) f ↦
      L.obj (FundamentalGroupoid.mk (p : M))) (fun h : q = p ↦ hp (h ▸ hq)) a
  · rfl

/-- The differential of the Morse complex with coefficients in `L` on the part of degree `n` of a
chain is the part of degree `n + 1` of its twisted boundary. -/
theorem twistedMorseComplex_d_twistedMorseComplexOfChains {n n' : ℤ} (hn : n + 1 = n')
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    ((h.twistedMorseComplex hf 𝔬 L).d n n').hom (h.twistedMorseComplexOfChains hf 𝔬 L n c) =
      h.twistedMorseComplexOfChains hf 𝔬 L n' (hX.twistedMorseBoundary 𝔬 L hf c) := by
  subst hn
  refine h.twistedMorseComplexToChains_injective (n + 1) ?_
  rw [h.twistedMorseComplexToChains_d rfl, h.twistedMorseComplexToChains_ofChains,
    h.twistedMorseComplexToChains_ofChains]
  simpa only [homogeneousComponent_apply] using
    (isHomogeneous_twistedMorseBoundary hf).map_decompose n c

/-- In degree `n`, multiplying the value of a chain at each critical point `p` by the parity sign
`(-1) ^ ind p` multiplies its part of degree `n` by `(-1) ^ n`. -/
theorem twistedMorseComplexOfChains_neg_one_pow_smul (n : ℤ)
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    h.twistedMorseComplexOfChains hf 𝔬 L n
        (fun p ↦ (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f p • c p) =
      n.negOnePow • h.twistedMorseComplexOfChains hf 𝔬 L n c := by
  refine h.twistedMorseComplexToChains_injective n ?_
  rw [h.twistedMorseComplexToChains_ofChains, Units.smul_def, map_zsmul,
    h.twistedMorseComplexToChains_ofChains]
  funext p
  simp only [homogeneousComponent_twistedMorseGrading_apply, Pi.smul_apply]
  split_ifs with hp
  · rw [← Int.coe_negOnePow_natCast, hp, Int.negOnePow_neg]
  · rw [smul_zero]

/-! ### A single critical point of a given index -/

/-- Reading a chain of degree `n` at the only critical point `p` of Morse index `-n` is
bijective. -/
private theorem bijective_proj_comp_twistedMorseComplexToChains {n : ℤ}
    {p : criticalPoints 𝓘(ℝ, E) f} (hp : (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = -n)
    (huniq : ∀ q : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f q : ℤ) = -n → q = p) :
    Function.Bijective (LinearMap.proj (R := R) (φ := fun q : criticalPoints 𝓘(ℝ, E) f ↦
      L.obj (FundamentalGroupoid.mk (q : M))) p ∘ₗ h.twistedMorseComplexToChains hf 𝔬 L n) := by
  classical
  refine ⟨fun x y hxy ↦ h.twistedMorseComplexToChains_injective n (funext fun q ↦ ?_),
    fun a ↦ ⟨h.twistedMorseComplexOfChains hf 𝔬 L n (Pi.single p a), ?_⟩⟩
  · by_cases hq : (manifoldMorseIndex 𝓘(ℝ, E) f q : ℤ) = -n
    · exact huniq q hq ▸ hxy
    · rw [mem_twistedMorseGrading_iff.1 (h.twistedMorseComplexToChains_mem n x) q hq,
        mem_twistedMorseGrading_iff.1 (h.twistedMorseComplexToChains_mem n y) q hq]
  · rw [LinearMap.comp_apply, h.twistedMorseComplexToChains_ofChains, LinearMap.proj_apply,
      homogeneousComponent_twistedMorseGrading_apply]
    simp [hp]

variable (hf 𝔬 L) in
/-- **The term of the Morse complex at the only critical point of an index.** If `p` is the only
critical point of Morse index `-n`, the term of degree `n` of the Morse complex with coefficients
in `L` is the fibre `L(p)`: a chain supported on the critical points of index `-n` is its value at
`p`. -/
noncomputable def twistedMorseComplexXEquivFiber {n : ℤ} {p : criticalPoints 𝓘(ℝ, E) f}
    (hp : (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = -n)
    (huniq : ∀ q : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f q : ℤ) = -n → q = p) :
    (h.twistedMorseComplex hf 𝔬 L).X n ≃ₗ[R] L.obj (FundamentalGroupoid.mk (p : M)) :=
  LinearEquiv.ofBijective _ (h.bijective_proj_comp_twistedMorseComplexToChains hp huniq)

/-- The identification of the term of degree `n` with the fibre at the only critical point `p` of
Morse index `-n` reads a chain at `p`. -/
@[simp]
theorem twistedMorseComplexXEquivFiber_apply {n : ℤ} {p : criticalPoints 𝓘(ℝ, E) f}
    (hp : (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = -n)
    (huniq : ∀ q : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f q : ℤ) = -n → q = p)
    (x : (h.twistedMorseComplex hf 𝔬 L).X n) :
    h.twistedMorseComplexXEquivFiber hf 𝔬 L hp huniq x =
      h.twistedMorseComplexToChains hf 𝔬 L n x p :=
  (rfl)

/-- The inverse of the identification of the term of degree `n` with the fibre at the only critical
point `p` of Morse index `-n` sends `a` to the chain with value `a` at `p`. -/
@[simp]
theorem twistedMorseComplexXEquivFiber_symm_apply [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
    {n : ℤ} {p : criticalPoints 𝓘(ℝ, E) f} (hp : (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = -n)
    (huniq : ∀ q : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f q : ℤ) = -n → q = p)
    (a : L.obj (FundamentalGroupoid.mk (p : M))) :
    (h.twistedMorseComplexXEquivFiber hf 𝔬 L hp huniq).symm a =
      h.twistedMorseComplexOfChains hf 𝔬 L n (Pi.single p a) := by
  rw [LinearEquiv.symm_apply_eq, twistedMorseComplexXEquivFiber_apply,
    h.twistedMorseComplexToChains_ofChains, homogeneousComponent_twistedMorseGrading_apply]
  simp [hp]

/-- **The differential between two critical points alone in their indices.** If `p` is the only
critical point of Morse index `-n` and `q` the only one of index `-n'`, with `n + 1 = n'`, then
under the identifications of the terms of degrees `n` and `n'` with the fibres `L(p)` and `L(q)`,
the differential of the Morse complex with coefficients in `L` is the component
`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundaryMap` of the twisted boundary from `p` to
`q`. -/
theorem twistedMorseComplexXEquivFiber_d {n n' : ℤ} (hn : n + 1 = n')
    {p q : criticalPoints 𝓘(ℝ, E) f} (hp : (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = -n)
    (hpuniq : ∀ r : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f r : ℤ) = -n → r = p)
    (hq : (manifoldMorseIndex 𝓘(ℝ, E) f q : ℤ) = -n')
    (hquniq : ∀ r : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f r : ℤ) = -n' → r = q)
    (x : (h.twistedMorseComplex hf 𝔬 L).X n) :
    h.twistedMorseComplexXEquivFiber hf 𝔬 L hq hquniq
        (((h.twistedMorseComplex hf 𝔬 L).d n n').hom x) =
      hX.twistedMorseBoundaryMap 𝔬 L p q
        (h.twistedMorseComplexXEquivFiber hf 𝔬 L hp hpuniq x) := by
  rw [twistedMorseComplexXEquivFiber_apply, twistedMorseComplexXEquivFiber_apply,
    h.twistedMorseComplexToChains_d hn, twistedMorseBoundary_apply]
  refine finsum_eq_single _ p fun r hr ↦ ?_
  rw [mem_twistedMorseGrading_iff.1 (h.twistedMorseComplexToChains_mem n x) r
    fun hr' ↦ hr (hpuniq r hr'), map_zero]

/-- If `p` is the only critical point of Morse index `-n` and `q` the only one of index `-n'`,
with `n + 1 = n'`, then the cycles of degree `n` of the Morse complex with coefficients in `L` are,
in the fibre `L(p)`, the kernel of the component of the twisted boundary from `p` to `q`. -/
theorem map_ker_d_twistedMorseComplexXEquivFiber {n n' : ℤ} (hn : n + 1 = n')
    {p q : criticalPoints 𝓘(ℝ, E) f} (hp : (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = -n)
    (hpuniq : ∀ r : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f r : ℤ) = -n → r = p)
    (hq : (manifoldMorseIndex 𝓘(ℝ, E) f q : ℤ) = -n')
    (hquniq : ∀ r : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f r : ℤ) = -n' → r = q) :
    (LinearMap.ker ((h.twistedMorseComplex hf 𝔬 L).d n n').hom).map
        (h.twistedMorseComplexXEquivFiber hf 𝔬 L hp hpuniq : _ →ₗ[R] _) =
      LinearMap.ker (hX.twistedMorseBoundaryMap 𝔬 L p q) := by
  ext v
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker,
    LinearEquiv.coe_toLinearMap,
    ← (h.twistedMorseComplexXEquivFiber hf 𝔬 L hq hquniq).map_eq_zero_iff,
    h.twistedMorseComplexXEquivFiber_d hn hp hpuniq hq hquniq, LinearEquiv.apply_symm_apply]

/-- If `p` is the only critical point of Morse index `-n` and `q` the only one of index `-n'`,
with `n + 1 = n'`, then the boundaries of degree `n'` of the Morse complex with coefficients in `L`
are, in the fibre `L(q)`, the image of the component of the twisted boundary from `p` to `q`. -/
theorem map_range_d_twistedMorseComplexXEquivFiber {n n' : ℤ} (hn : n + 1 = n')
    {p q : criticalPoints 𝓘(ℝ, E) f} (hp : (manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) = -n)
    (hpuniq : ∀ r : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f r : ℤ) = -n → r = p)
    (hq : (manifoldMorseIndex 𝓘(ℝ, E) f q : ℤ) = -n')
    (hquniq : ∀ r : criticalPoints 𝓘(ℝ, E) f, (manifoldMorseIndex 𝓘(ℝ, E) f r : ℤ) = -n' → r = q) :
    (LinearMap.range ((h.twistedMorseComplex hf 𝔬 L).d n n').hom).map
        (h.twistedMorseComplexXEquivFiber hf 𝔬 L hq hquniq : _ →ₗ[R] _) =
      LinearMap.range (hX.twistedMorseBoundaryMap 𝔬 L p q) := by
  rw [← LinearMap.range_comp]
  have hd : (h.twistedMorseComplexXEquivFiber hf 𝔬 L hq hquniq : _ →ₗ[R] _) ∘ₗ
      ((h.twistedMorseComplex hf 𝔬 L).d n n').hom =
        hX.twistedMorseBoundaryMap 𝔬 L p q ∘ₗ
          (h.twistedMorseComplexXEquivFiber hf 𝔬 L hp hpuniq : _ →ₗ[R] _) :=
    LinearMap.ext (h.twistedMorseComplexXEquivFiber_d hn hp hpuniq hq hquniq)
  rw [hd, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- **The terms of the Morse complex with coefficients in a projective local system are
projective.** If every fibre of `L` is a projective module, then so is each term of the Morse
complex with coefficients in `L`: it is a direct summand, through `twistedMorseComplexToChains` and
`twistedMorseComplexOfChains`, of the product of the fibres at the finitely many critical points. -/
instance projective_twistedMorseComplex_X [∀ x, Module.Projective R (L.obj x)] (n : ℤ) :
    Module.Projective R ((h.twistedMorseComplex hf 𝔬 L).X n) :=
  have := hf.finite_criticalPoints.to_subtype
  .of_split (h.twistedMorseComplexToChains hf 𝔬 L n) (h.twistedMorseComplexOfChains hf 𝔬 L n)
    (LinearMap.ext (h.twistedMorseComplexOfChains_toChains n))

/-! ### Functoriality in the local system -/

variable (hf) {K : LocalCoefficientSystem.{u, v, w} R (TopCat.of M)}

variable (𝔬) in
/-- **The cochain map of a morphism of local systems.** A morphism `η : L ⟶ K` of local systems,
applied at every critical point, is a cochain map from the Morse complex with coefficients in `L`
to the Morse complex with coefficients in `K`. -/
noncomputable def twistedMorseComplexMap (η : L ⟶ K) :
    h.twistedMorseComplex hf 𝔬 L ⟶ h.twistedMorseComplex hf 𝔬 K :=
  gradedCochainComplexHom
    (LinearMap.piMap
      fun p : criticalPoints 𝓘(ℝ, E) f ↦ (η.app (FundamentalGroupoid.mk (p : M))).hom)
    (LinearMap.isHomogeneous_def.2 fun n c hc ↦ by
      simp only [add_zero, mem_twistedMorseGrading_iff] at hc ⊢
      intro p hp
      simp only [LinearMap.coe_piMap, Pi.map_apply, hc p hp, map_zero])
    fun _ c ↦ twistedMorseBoundary_piMap hf η c

/-- Under `twistedMorseComplexXEquiv`, the cochain map of a morphism of local systems applies the
morphism at every critical point. -/
@[simp]
theorem twistedMorseComplexXEquiv_twistedMorseComplexMap_f (η : L ⟶ K) (n : ℤ)
    (c : (h.twistedMorseComplex hf 𝔬 L).X n) (p : criticalPoints 𝓘(ℝ, E) f) :
    (h.twistedMorseComplexXEquiv hf 𝔬 K n (((h.twistedMorseComplexMap hf 𝔬 η).f n).hom c) :
        (q : criticalPoints 𝓘(ℝ, E) f) → K.obj (FundamentalGroupoid.mk (q : M))) p =
      η.app (FundamentalGroupoid.mk (p : M))
        ((h.twistedMorseComplexXEquiv hf 𝔬 L n c :
          (q : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (q : M))) p) := by
  unfold twistedMorseComplexXEquiv twistedMorseComplexMap twistedMorseComplex
  -- The component is the restriction of `LinearMap.piMap` to the grading submodules.
  exact congrFun (gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ n c) p

/-- The cochain map of the identity of a local system is the identity. -/
@[simp]
theorem twistedMorseComplexMap_id :
    h.twistedMorseComplexMap hf 𝔬 (𝟙 L) = 𝟙 _ :=
  h.twistedMorseComplex_hom_ext hf fun n c ↦ funext fun p ↦ by
    simp only [twistedMorseComplexXEquiv_twistedMorseComplexMap_f, HomologicalComplex.id_f,
      ModuleCat.hom_id, LinearMap.id_apply, NatTrans.id_app]

/-- The cochain maps of morphisms of local systems compose. -/
@[reassoc]
theorem twistedMorseComplexMap_comp {K' : LocalCoefficientSystem.{u, v, w} R (TopCat.of M)}
    (η : L ⟶ K) (η' : K ⟶ K') :
    h.twistedMorseComplexMap hf 𝔬 (η ≫ η') =
      h.twistedMorseComplexMap hf 𝔬 η ≫ h.twistedMorseComplexMap hf 𝔬 η' :=
  h.twistedMorseComplex_hom_ext hf fun n c ↦ funext fun p ↦ by
    simp only [twistedMorseComplexXEquiv_twistedMorseComplexMap_f, HomologicalComplex.comp_f,
      ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.comp_app]

variable (𝔬) in
/-- **Isomorphic local systems give isomorphic Morse complexes.** An isomorphism of local systems
`L ≅ K`, applied at every critical point, is an isomorphism of the Morse complexes with
coefficients in `L` and in `K`. -/
noncomputable def twistedMorseComplexIso (e : L ≅ K) :
    h.twistedMorseComplex hf 𝔬 L ≅ h.twistedMorseComplex hf 𝔬 K where
  hom := h.twistedMorseComplexMap hf 𝔬 e.hom
  inv := h.twistedMorseComplexMap hf 𝔬 e.inv
  hom_inv_id := by
    rw [← h.twistedMorseComplexMap_comp, e.hom_inv_id, h.twistedMorseComplexMap_id]
  inv_hom_id := by
    rw [← h.twistedMorseComplexMap_comp, e.inv_hom_id, h.twistedMorseComplexMap_id]

@[simp]
theorem twistedMorseComplexIso_hom (e : L ≅ K) :
    (h.twistedMorseComplexIso hf 𝔬 e).hom = h.twistedMorseComplexMap hf 𝔬 e.hom :=
  (rfl)

@[simp]
theorem twistedMorseComplexIso_inv (e : L ≅ K) :
    (h.twistedMorseComplexIso hf 𝔬 e).inv = h.twistedMorseComplexMap hf 𝔬 e.inv :=
  (rfl)

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
