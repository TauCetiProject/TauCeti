/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.ChainComplex
public import TauCeti.Geometry.Manifold.Morse.Boundary.Opposite
public import TauCeti.Algebra.Homology.Kronecker
import TauCeti.Algebra.Category.ModuleCat.Injective.Semisimple
import TauCeti.Algebra.Homology.CochainComplex.Antidiagonal
import TauCeti.Geometry.Manifold.Morse.Boundary.Duality
import TauCeti.Data.Finsupp.MapDomain

/-!
# The mod-two Morse cochain complex and duality for the opposite function

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `n` and `X` a
Morse–Smale pseudo-gradient adapted to `f`. The **mod-two Morse cochain complex**
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCochainComplex`) is the cochain complex
`Hom(CM_*(f), 𝔽₂)` of linear forms on the mod-two Morse chains, with differential `δa = a ∘ ∂`,
Mathlib's `ChainComplex.linearYonedaObj` of the Morse chain complex. Its cohomology is the mod-two
Morse cohomology of `(f, X)`. A cochain of degree `i` extends by zero to a linear form on all
Morse chains (`IsMorseSmale.morseCochainExtension`), and a linear form on all Morse chains
restricts to a cochain of each degree (`IsMorseSmale.morseCochainRestriction`); since the total
Morse boundary lowers the index by exactly one, both intertwine the coboundary with
precomposition by the total Morse boundary. Since `𝔽₂` is a field, the Kronecker pairing
identifies the Morse cohomology with the dual of the mod-two Morse homology
(`IsMorseSmale.morseCohomologyEquiv`), so the two have the same dimension in each degree.

The opposite function `-f`, with the pseudo-gradient `-X`, has the same critical points, with
Morse indices `n - ind_f`, and the trajectories of `-X` are those of `X` run backwards
(`TauCeti.Geometry.Manifold.Morse.Boundary.Opposite`). Reading a cochain of `f` in degree `i` as
the chain of `-f` with the same values on the critical points
(`IsMorseSmale.morseCochainToNegChain`) identifies the cochain module of `f` in degree `i` with the
chain module of `-f` in degree `k` whenever `i + k = n`
(`IsMorseSmale.bijective_morseCochainToNegChain`). There it inverts the identification of chains
of `-f` with cochains of `f` of `TauCeti.Geometry.Manifold.Morse.Boundary.Duality`, built on the
index reversal `TauCeti.IsMorse.criticalPointsIndexNegEquiv`
(`IsMorseSmale.toDual_domLCongr_morseCochainToNegChain`), so the transposition identity
`IsMorseSmale.toDual_comp_morseBoundaryAt_neg` shows that it carries the Morse coboundary of `f`
to the Morse boundary of `-f` (`IsMorseSmale.morseCochainToNegChain_d_comp`). Hence the Morse
cohomology of `f` in degree `i` is isomorphic to the Morse homology of `-f` in degree `n - i`
(`IsMorseSmale.morseCohomologyEquivNegHomology`, an instance of
`CochainComplex.homologyIsoOfAntidiagonal`): the Morse complex of `-f` is the dual of the Morse
complex of `f`, reindexed by `k ↦ n - k`. This refines the equality of dimensions
`IsMorseSmale.finrank_homology_morseComplex_neg` of
`TauCeti.Geometry.Manifold.Morse.Boundary.Duality`, proved there by rank–nullity, to an explicit
isomorphism with the Morse cohomology of `f`. This comparison of `-f` with `f` needs no
orientation of `M`; with integral coefficients it also involves the orientations of the unstable
manifolds.

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `morseCochainComplex`: the mod-two Morse cochain complex, with
  `morseCochainComplex_d_hom_hom_apply` evaluating the coboundary `δa = a ∘ ∂` on a chain.
* `morseCochainExtension`: a cochain of degree `i` extended by zero to a linear form on all Morse
  chains, with `morseCochainExtension_d`: the extension of `δa` is the extension of `a` composed
  with the total Morse boundary.
* `morseCochainRestriction`: a linear form on all Morse chains restricted to a cochain of degree
  `n`, with `morseCochainComplex_d_morseCochainRestriction`: the coboundary of a restriction is the
  restriction of the composite with the total Morse boundary, and
  `morseCochainExtension_morseCochainRestriction`: extension by zero undoes restriction on forms
  vanishing off index `n`.
* `morseCochainExtension_comp_morseBoundary_eq_zero_iff`: a cochain is a cocycle exactly when its
  extension by zero vanishes on boundaries, and
  `morseCochainRestriction_comp_morseBoundary_mem_range`: the restriction of a form composed with
  the total Morse boundary is a coboundary.
* `morseCohomologyEquiv`: the Kronecker pairing identifies the Morse cohomology in degree `i` with
  the dual of the Morse homology in degree `i` (`morseCohomologyEquiv_apply`).
* `finrank_homology_morseCochainComplex`: the Morse cohomology and homology have the same
  dimension in each degree.
* `isZero_homology_morseCochainComplex_of_finrank_lt`: the Morse cohomology vanishes above the
  dimension.
* `morseCochainToNegChain`: a cochain of `f` read as a chain of `-f`.
* `toDual_domLCongr_morseCochainToNegChain`: in complementary degrees it inverts the
  identification of chains of `-f` with cochains of `f` of `toDual_comp_morseBoundaryAt_neg`.
* `bijective_morseCochainToNegChain`: in complementary degrees it is an isomorphism.
* `morseCochainToNegChain_d_comp`, `morseCochainComplex_d_comp_ofHom`: it carries the Morse
  coboundary of `f` to the Morse boundary of `-f`.
* `morseCohomologyEquivNegHomology`: the Morse cohomology of `f` in degree `i` is the Morse homology
  of `-f` in degree `k`, for `i + k = n`; `morseCohomologyEquivNegHomology_homologyπ` computes it
  on the class of a cocycle.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 5 (the Morse complex of `-f` is the dual complex,
  and Poincaré duality).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the Morse complex and Poincaré duality).
-/

public section

universe u

open CategoryTheory Limits Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)

/-! ### The Morse cochain complex -/

/-- **The mod-two Morse cochain complex.** The cochain complex of `ZMod 2`-vector spaces whose term
in degree `i` is the space of linear forms on the mod-two Morse chains of index `i`, with
differential `δa = a ∘ ∂` given by precomposition with the Morse boundary. Its cohomology is the
mod-two Morse cohomology of `f` and the pseudo-gradient. The coefficients `ULift (ZMod 2)` are
`ZMod 2` lifted to the universe of `M`, in which the Morse chains live. -/
-- The body is exposed so that the terms of the complex compute to spaces of linear forms on the
-- Morse chains, which the statements of `morseCochainComplex_X` and `morseCochainComplex_d_apply`
-- need.
@[expose]
noncomputable def morseCochainComplex : CochainComplex (ModuleCat (ZMod 2)) ℕ :=
  (h.morseComplex hf).linearYonedaObj (ZMod 2) (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))

/-- The term of the Morse cochain complex in degree `i` is the space of linear forms on the Morse
chains of index `i`. -/
@[simp]
theorem morseCochainComplex_X (i : ℕ) :
    (h.morseCochainComplex hf).X i = ModuleCat.of (ZMod 2)
      ((h.morseComplex hf).X i ⟶ ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) :=
  (rfl)

/-- The Morse coboundary of a cochain `a` of index `i` is `a ∘ ∂`, its composite with the Morse
boundary from index `i + 1`. -/
@[simp]
theorem morseCochainComplex_d_apply (i : ℕ)
    (a : (h.morseComplex hf).X i ⟶ ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) :
    (h.morseCochainComplex hf).d i (i + 1) a = (h.morseComplex hf).d (i + 1) i ≫ a :=
  (rfl)

/-- The Morse coboundary of a cochain `a` of index `i`, evaluated on a chain `c` of index `i + 1`,
is the value of `a` on the graded Morse boundary of `c`. -/
@[simp]
theorem morseCochainComplex_d_hom_hom_apply (i : ℕ) (a : (h.morseCochainComplex hf).X i)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i + 1} →₀ ZMod 2) :
    (((h.morseCochainComplex hf).d i (i + 1)).hom a).hom c = a.hom (h.morseBoundaryAt hf i c) := by
  -- `erw`: `morseCochainComplex_d_apply` and `morseComplex_d_apply` apply morphisms through the
  -- concrete-category coercion, and the cochain `a` is an element of a term of the complex rather
  -- than syntactically a morphism, so the rewrites only match up to unfolding these coercions.
  erw [h.morseCochainComplex_d_apply hf i a, ConcreteCategory.comp_apply, morseComplex_d_apply]

/-- **Morse cohomology is dual to Morse homology.** The Kronecker pairing identifies the mod-two
Morse cohomology in degree `i` with the space of linear forms on the mod-two Morse homology in
degree `i`. -/
noncomputable def morseCohomologyEquiv (i : ℕ) :
    (h.morseCochainComplex hf).homology i ≃ₗ[ZMod 2]
      ((h.morseComplex hf).homology i ⟶ ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) :=
  ChainComplex.kroneckerEquiv (ZMod 2) (h.morseComplex hf)
    (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) i

/-- The identification of Morse cohomology with the dual of Morse homology is the Kronecker
pairing. -/
@[simp]
theorem morseCohomologyEquiv_apply (i : ℕ) (x : (h.morseCochainComplex hf).homology i) :
    h.morseCohomologyEquiv hf i x =
      ChainComplex.kronecker (ZMod 2) (h.morseComplex hf)
        (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) i x :=
  ChainComplex.kroneckerEquiv_apply _ x

/-- The mod-two Morse cohomology is finite-dimensional. -/
instance finite_homology_morseCochainComplex (i : ℕ) :
    Module.Finite (ZMod 2) ((h.morseCochainComplex hf).homology i) :=
  Module.Finite.equiv ((h.morseCohomologyEquiv hf i).trans ModuleCat.homLinearEquiv).symm

/-- **The mod-two Morse cohomology and homology have the same dimension** in each degree. -/
theorem finrank_homology_morseCochainComplex (i : ℕ) :
    finrank (ZMod 2) ((h.morseCochainComplex hf).homology i) =
      finrank (ZMod 2) ((h.morseComplex hf).homology i) := by
  rw [((h.morseCohomologyEquiv hf i).trans (ModuleCat.homLinearEquiv.trans
    (LinearEquiv.congrRight ULift.moduleEquiv))).finrank_eq]
  exact Subspace.dual_finrank_eq

/-- The mod-two Morse cohomology vanishes above the dimension of `M`: it is dual to the Morse
homology, which vanishes there. -/
theorem isZero_homology_morseCochainComplex_of_finrank_lt {i : ℕ} (hi : finrank ℝ E < i) :
    IsZero ((h.morseCochainComplex hf).homology i) := by
  have : Subsingleton ((h.morseComplex hf).homology i ⟶
      ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) :=
    ⟨fun _ _ ↦ (h.isZero_homology_morseComplex_of_finrank_lt hf hi).eq_of_src _ _⟩
  have : Subsingleton ((h.morseCochainComplex hf).homology i) :=
    (h.morseCohomologyEquiv hf i).toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-! ### Cochains as linear forms on all Morse chains -/

/-- **A Morse cochain as a linear form on all Morse chains.** A mod-two Morse cochain of degree `i`
extended by zero to a linear form on all mod-two Morse chains: its value on a chain is its value on
the part of index `i` of the chain (`morseCochainExtension_apply`). -/
noncomputable def morseCochainExtension (i : ℕ) :
    (h.morseCochainComplex hf).X i →ₗ[ZMod 2]
      ((criticalPoints 𝓘(ℝ, E) f →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) where
  toFun a := ULift.moduleEquiv.toLinearMap ∘ₗ a.hom ∘ₗ
    Finsupp.lsubtypeDomain {p : criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f p = i}
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of the extension by zero of a cochain `a` of degree `i` on a chain `c` is the value
of `a` on the part of index `i` of `c`. -/
theorem morseCochainExtension_apply (i : ℕ) (a : (h.morseCochainComplex hf).X i)
    (c : criticalPoints 𝓘(ℝ, E) f →₀ ZMod 2) :
    h.morseCochainExtension hf i a c =
      (a.hom (c.subtypeDomain fun p : criticalPoints 𝓘(ℝ, E) f ↦
        manifoldMorseIndex 𝓘(ℝ, E) f p = i)).down := by
  unfold morseCochainExtension
  rfl

/-- The extension by zero of a cochain `a` of degree `i` takes at a critical point `q` of index `i`
the value of `a` at `q`. -/
@[simp]
theorem morseCochainExtension_single_of_eq (i : ℕ) (a : (h.morseCochainComplex hf).X i)
    {q : criticalPoints 𝓘(ℝ, E) f} (hq : manifoldMorseIndex 𝓘(ℝ, E) f q = i) :
    h.morseCochainExtension hf i a (Finsupp.single q 1) =
      (a.hom (Finsupp.single ⟨q, hq⟩ 1)).down := by
  rw [morseCochainExtension_apply, Finsupp.subtypeDomain_single_of_pos
    (p := fun x : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f x = i) hq]

/-- The extension by zero of a cochain of degree `i` vanishes at the critical points of index other
than `i`. -/
@[simp]
theorem morseCochainExtension_single_of_ne (i : ℕ) (a : (h.morseCochainComplex hf).X i)
    {q : criticalPoints 𝓘(ℝ, E) f} (hq : manifoldMorseIndex 𝓘(ℝ, E) f q ≠ i) :
    h.morseCochainExtension hf i a (Finsupp.single q 1) = 0 := by
  rw [morseCochainExtension_apply, Finsupp.subtypeDomain_single_of_neg
    (p := fun x : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f x = i) hq]
  exact congrArg ULift.down (map_zero a.hom)

/-- A linear form on all mod-two Morse chains restricted to the chains of index `n`, as a Morse
cochain of degree `n`. -/
noncomputable def morseCochainRestriction (n : ℕ) :
    ((criticalPoints 𝓘(ℝ, E) f →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2]
      (h.morseCochainComplex hf).X n where
  toFun φ := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ φ ∘ₗ
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) Subtype.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of the restriction of a linear form `φ` on a chain `c` of index `n` is the value of
`φ` on `c` read as a chain on all critical points. -/
@[simp]
theorem morseCochainRestriction_hom_apply (n : ℕ)
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ZMod 2) :
    ((h.morseCochainRestriction hf n φ).hom c).down = φ (c.mapDomain Subtype.val) := by
  unfold morseCochainRestriction
  rfl

/-- **Restriction undoes extension by zero.** Restricting to the chains of index `i` the extension
by zero of a cochain `a` of degree `i` gives back `a`. -/
@[simp]
theorem morseCochainRestriction_morseCochainExtension (i : ℕ) (a : (h.morseCochainComplex hf).X i) :
    h.morseCochainRestriction hf i (h.morseCochainExtension hf i a) = a := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (c : {p : criticalPoints 𝓘(ℝ, E) f //
    manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ZMod 2) ↦ ULift.ext ?_)
  rw [morseCochainRestriction_hom_apply, morseCochainExtension_apply,
    Finsupp.subtypeDomain_mapDomain_subtype]

/-- **Extension by zero undoes restriction on forms of a single degree.** A linear form `φ` on all
Morse chains which vanishes at the critical points of index other than `n` is the extension by zero
of its restriction to the chains of index `n`. -/
theorem morseCochainExtension_morseCochainRestriction (n : ℕ)
    {φ : (criticalPoints 𝓘(ℝ, E) f →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2}
    (hφ : ∀ p : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p ≠ n →
      φ (Finsupp.single p 1) = 0) :
    h.morseCochainExtension hf n (h.morseCochainRestriction hf n φ) = φ := by
  ext p
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f p = n
  · rw [morseCochainExtension_single_of_eq _ _ _ _ hp, morseCochainRestriction_hom_apply,
      Finsupp.mapDomain_single]
  · rw [morseCochainExtension_single_of_ne _ _ _ _ hp, hφ p hp]

/-- **Restricting to index zero kills boundaries.** The restriction to the chains of index `0` of
a linear form composed with the total Morse boundary vanishes, since chains of index `0` are
cycles (`morseBoundary_mapDomain_eq_zero_of_index_zero`). -/
@[simp]
theorem morseCochainRestriction_zero_comp_morseBoundary
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    h.morseCochainRestriction hf 0 (φ ∘ₗ h.morseBoundary hf) = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (c : {p : criticalPoints 𝓘(ℝ, E) f //
    manifoldMorseIndex 𝓘(ℝ, E) f p = 0} →₀ ZMod 2) ↦ ULift.ext ?_)
  rw [morseCochainRestriction_hom_apply, LinearMap.comp_apply,
    h.morseBoundary_mapDomain_eq_zero_of_index_zero hf c, map_zero]
  -- The zero on the right is the zero of the cochain group `(morseCochainComplex hf).X 0`, which
  -- is only definitionally the zero of the `ModuleCat` hom-set `ModuleCat.Hom _ (ULift (ZMod 2))`.
  -- So `ModuleCat.hom_zero` does not fire syntactically (nor does `simp`), and unfolding through
  -- the hom-set and `ULift` wrappers by `rfl` is needed to close `0 = (0.hom c).down`.
  rfl

/-- **Extension by zero and the coboundary.** The extension by zero of the coboundary `δa = a ∘ ∂`
of a cochain `a` is the extension of `a` composed with the total mod-two Morse boundary. -/
theorem morseCochainExtension_d (i : ℕ) (a : (h.morseCochainComplex hf).X i) :
    h.morseCochainExtension hf (i + 1) (((h.morseCochainComplex hf).d i (i + 1)).hom a) =
      h.morseCochainExtension hf i a ∘ₗ h.morseBoundary hf := by
  refine LinearMap.ext fun c ↦ ?_
  rw [LinearMap.comp_apply, morseCochainExtension_apply, morseCochainExtension_apply,
    morseCochainComplex_d_hom_hom_apply, morseBoundaryAt_subtypeDomain]

/-- The coboundary of the restriction of a linear form `φ` is the restriction of `φ` composed with
the total Morse boundary. -/
theorem morseCochainComplex_d_morseCochainRestriction (n : ℕ)
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ((h.morseCochainComplex hf).d n (n + 1)).hom (h.morseCochainRestriction hf n φ) =
      h.morseCochainRestriction hf (n + 1) (φ ∘ₗ h.morseBoundary hf) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (c : {p : criticalPoints 𝓘(ℝ, E) f //
    manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1} →₀ ZMod 2) ↦ ULift.ext ?_)
  rw [morseCochainComplex_d_hom_hom_apply, morseCochainRestriction_hom_apply,
    morseCochainRestriction_hom_apply, LinearMap.comp_apply, mapDomain_morseBoundaryAt]

/-- **Cocycles extend to forms vanishing on boundaries.** The extension by zero of a cochain `a`
vanishes on boundaries exactly when `a` is a cocycle. -/
theorem morseCochainExtension_comp_morseBoundary_eq_zero_iff {i : ℕ}
    (a : (h.morseCochainComplex hf).X i) :
    h.morseCochainExtension hf i a ∘ₗ h.morseBoundary hf = 0 ↔
      ((h.morseCochainComplex hf).d i (i + 1)).hom a = 0 := by
  rw [← morseCochainExtension_d]
  exact ⟨fun h0 ↦ by rw [← h.morseCochainRestriction_morseCochainExtension hf (i + 1)
    (((h.morseCochainComplex hf).d i (i + 1)).hom a), h0, map_zero], fun h0 ↦ by rw [h0, map_zero]⟩

/-- **Restrictions of forms composed with the boundary are coboundaries.** The restriction to the
chains of index `n` of a linear form composed with the total Morse boundary is the coboundary of a
cochain of degree `n - 1`; for `n = 0` it vanishes. -/
theorem morseCochainRestriction_comp_morseBoundary_mem_range (n : ℕ)
    (φ : (criticalPoints 𝓘(ℝ, E) f →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    h.morseCochainRestriction hf n (φ ∘ₗ h.morseBoundary hf) ∈
      LinearMap.range ((h.morseCochainComplex hf).d (n - 1) n).hom := by
  rcases n with _ | n
  · rw [morseCochainRestriction_zero_comp_morseBoundary]
    exact Submodule.zero_mem _
  · exact ⟨h.morseCochainRestriction hf n φ, h.morseCochainComplex_d_morseCochainRestriction hf n φ⟩

/-! ### Cochains of `f` as chains of `-f` -/

/-- **A cochain of `f` read as a chain of `-f`.** The coefficient at a critical point `q` of index
`k` for `-f` of the chain associated with a cochain `a` of `f` of index `i` is the value of `a` on
`q` when `q` has index `i` for `f`, and `0` otherwise. When `i + k = n` every critical point of
index `k` for `-f` has index `i` for `f`, and this is an isomorphism
(`IsMorseSmale.bijective_morseCochainToNegChain`); otherwise it is zero
(`IsMorseSmale.morseCochainToNegChain_eq_zero`). -/
noncomputable def morseCochainToNegChain (i k : ℕ) :
    ((h.morseComplex hf).X i ⟶ ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) →ₗ[ZMod 2]
      ({q : criticalPoints 𝓘(ℝ, E) (-f) // manifoldMorseIndex 𝓘(ℝ, E) (-f) q = k} →₀ ZMod 2) :=
  haveI := hf.neg.finite_criticalPoints.to_subtype
  { toFun a := Finsupp.equivFunOnFinite.symm fun q ↦
      if hq : manifoldMorseIndex 𝓘(ℝ, E) f q.val = i then
        (a (Finsupp.single ⟨⟨q.val.val, by simpa using q.val.property⟩, hq⟩ 1)).down
      else 0
    map_add' a b := by
      ext q
      by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f q.val = i
      -- The sum of two morphisms of modules acts as the sum of the underlying functions. The
      -- chain `Finsupp.single _ 1` is a term of the Morse complex only after unfolding
      -- `morseComplex`, so `simp` cannot apply `Pi.add_apply` to it and we apply it by hand.
      · simp only [ModuleCat.hom_add, LinearMap.coe_add, Finsupp.equivFunOnFinite_symm_apply_apply,
          Finsupp.coe_add, Finsupp.coe_equivFunOnFinite_symm, Pi.add_apply, hq, dite_true]
        exact (congrArg ULift.down (Pi.add_apply (⇑a.hom) (⇑b.hom) _)).trans ULift.add_down
      · simp [hq]
    map_smul' c a := by
      ext q
      by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f q.val = i
      -- A scalar multiple of a morphism of modules acts as the multiple of the function; as for
      -- `map_add'`, `Pi.smul_apply` is applied by hand.
      · simp only [ModuleCat.hom_smul, LinearMap.coe_smul,
          Finsupp.equivFunOnFinite_symm_apply_apply, RingHom.id_apply, Finsupp.coe_smul,
          Finsupp.coe_equivFunOnFinite_symm, Pi.smul_apply, smul_eq_mul, hq, dite_true]
        exact (congrArg ULift.down (Pi.smul_apply c (⇑a.hom) _)).trans (ULift.smul_down _ c)
      · simp [hq] }

/-- The coefficient at `q` of the chain of `-f` associated with a cochain `a` of `f` of index `i`
is the value of `a` on `q` if `q` has index `i` for `f`, and `0` otherwise. -/
@[simp]
theorem morseCochainToNegChain_apply {i k : ℕ}
    (a : (h.morseComplex hf).X i ⟶ ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))
    (q : {q : criticalPoints 𝓘(ℝ, E) (-f) // manifoldMorseIndex 𝓘(ℝ, E) (-f) q = k}) :
    h.morseCochainToNegChain hf i k a q =
      if hq : manifoldMorseIndex 𝓘(ℝ, E) f q.val = i then
        (a (Finsupp.single ⟨⟨q.val.val, by simpa using q.val.property⟩, hq⟩ 1)).down
      else 0 :=
  (rfl)

/-- When `i + k = n`, the coefficient at `q` of the chain of `-f` associated with a cochain `a` of
`f` of index `i` is the value of `a` on `q`. -/
theorem morseCochainToNegChain_apply_of_add_eq {i k : ℕ} (hik : i + k = finrank ℝ E)
    (a : (h.morseComplex hf).X i ⟶ ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))
    (q : {q : criticalPoints 𝓘(ℝ, E) (-f) // manifoldMorseIndex 𝓘(ℝ, E) (-f) q = k}) :
    h.morseCochainToNegChain hf i k a q =
      (a (Finsupp.single (hf.criticalPointsIndexNegEquiv ((add_comm k i).trans hik) q)
        1)).down := by
  rw [morseCochainToNegChain_apply]
  split_ifs with hq
  · -- Both are `q`, read as a critical point of index `i` for `f`.
    congr 3
    ext
    simp
  · exact absurd
      (by simpa using (hf.criticalPointsIndexNegEquiv ((add_comm k i).trans hik) q).property) hq

/-- Outside complementary degrees, a cochain of `f` gives the zero chain of `-f`: no critical
point has index `k` for `-f` and index `i` for `f` unless `i + k = n`. -/
theorem morseCochainToNegChain_eq_zero {i k : ℕ} (hik : i + k ≠ finrank ℝ E) :
    h.morseCochainToNegChain hf i k = 0 := by
  ext a q
  rw [morseCochainToNegChain_apply]
  split_ifs with hq
  · have := (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        (by simpa using q.val.property)).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    exact absurd (by rw [← this, q.property, hq, add_comm]) hik
  · rfl

/-- In complementary degrees `i + k = n`, the chain of `-f` associated with a cochain `a` of `f` of
index `i` is sent back to `a`, with values in `ZMod 2`, by the identification of chains of `-f` with
cochains of `f` of `IsMorseSmale.toDual_comp_morseBoundaryAt_neg`. -/
theorem toDual_domLCongr_morseCochainToNegChain [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
    {i k : ℕ} (hik : i + k = finrank ℝ E)
    (a : (h.morseComplex hf).X i ⟶ ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) :
    Finsupp.basisSingleOne.toDual (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2)
        (hf.criticalPointsIndexNegEquiv ((add_comm k i).trans hik))
        (h.morseCochainToNegChain hf i k a)) =
      (ULift.moduleEquiv (R := ZMod 2) (M := ZMod 2)).toLinearMap ∘ₗ a.hom := by
  refine Finsupp.basisSingleOne.ext fun p ↦ ?_
  refine (Basis.toDual_apply_left _ _ _).trans ?_
  -- The right side is the value of `a` at `p`. In the statement the source of `a` is written as
  -- the Morse chains rather than as the term of the Morse complex, which agree by definition.
  change _ = (a (Finsupp.single p 1)).down
  simp [morseCochainToNegChain_apply_of_add_eq h hf hik]

/-- **Cochains of `f` are chains of `-f`.** In complementary degrees `i + k = n`, reading a cochain
of `f` of index `i` as a chain of `-f` of index `k` is an isomorphism. -/
theorem bijective_morseCochainToNegChain {i k : ℕ} (hik : i + k = finrank ℝ E) :
    Function.Bijective (h.morseCochainToNegChain hf i k) := by
  classical
  have := hf.finite_criticalPoints.to_subtype
  -- It is the composite of the linear equivalence from cochains to linear forms with values in
  -- `ZMod 2` and the inverse of the identification of `toDual_comp_morseBoundaryAt_neg`.
  let e := (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2)
    (hf.criticalPointsIndexNegEquiv ((add_comm k i).trans hik))).trans
      Finsupp.basisSingleOne.toDualEquiv
  let ψ : ((h.morseComplex hf).X i ⟶ ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) ≃ₗ[ZMod 2]
      ((h.morseComplex hf).X i →ₗ[ZMod 2] ZMod 2) :=
    ModuleCat.homLinearEquiv.trans (LinearEquiv.congrRight ULift.moduleEquiv)
  have he : ⇑(h.morseCochainToNegChain hf i k) = e.symm ∘ ψ :=
    funext fun a ↦ e.eq_symm_apply.2 (h.toDual_domLCongr_morseCochainToNegChain hf hik a)
  rw [he]
  exact e.symm.bijective.comp ψ.bijective

/-- **The coboundary of `f` is the boundary of `-f`.** Reading cochains of `f` as chains of `-f`
carries the Morse coboundary `a ↦ a ∘ ∂` of `f` from index `i` to index `i + 1` to the mod-two
Morse boundary of `-f` from index `k + 1` to index `k`. Both count, modulo two, the trajectories of
`X` between critical points of index `i + 1` and `i` for `f`. -/
theorem morseCochainToNegChain_d_comp (i k : ℕ)
    (a : (h.morseComplex hf).X i ⟶ ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) :
    h.morseCochainToNegChain hf (i + 1) k ((h.morseComplex hf).d (i + 1) i ≫ a) =
      (h.neg hf).morseBoundaryAt hf.neg k (h.morseCochainToNegChain hf i (k + 1) a) := by
  by_cases hik : i + (k + 1) = finrank ℝ E
  · classical
    -- Send both sides to the cochains of `f` of index `i + 1`, where the boundary of `-f` is the
    -- dual map of the boundary of `f` (`toDual_comp_morseBoundaryAt_neg`).
    refine (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2)
      (hf.criticalPointsIndexNegEquiv (j := k) (k := i + 1) (by omega))).injective
      (Finsupp.basisSingleOne.toDual_injective ?_)
    have key := LinearMap.congr_fun (h.toDual_comp_morseBoundaryAt_neg hf (j := k) (n := i)
      (by omega)) (h.morseCochainToNegChain hf i (k + 1) a)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at key
    rw [key, h.toDual_domLCongr_morseCochainToNegChain hf (by omega),
      h.toDual_domLCongr_morseCochainToNegChain hf (by omega)]
    refine LinearMap.ext fun c ↦ ?_
    -- Both sides are the value of `a` on the boundary of `c`; as in
    -- `toDual_domLCongr_morseCochainToNegChain`, the source of `a` is written in two ways that
    -- agree by definition.
    change (((h.morseComplex hf).d (i + 1) i ≫ a) c).down = (a (h.morseBoundaryAt hf i c)).down
    rw [ModuleCat.comp_apply]
    exact congrArg (fun x ↦ (a x).down) (h.morseComplex_d_apply hf i c)
  · -- Outside complementary degrees both sides vanish.
    rw [h.morseCochainToNegChain_eq_zero hf (by omega), h.morseCochainToNegChain_eq_zero hf hik,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- **Reading cochains of `f` as chains of `-f` commutes with the differentials.** It intertwines
the coboundary of the Morse cochain complex of `f` from index `i` to index `i + 1` with the
differential of the Morse chain complex of `-f` from index `k + 1` to index `k`. The maps are
bijective only in complementary degrees (`IsMorseSmale.bijective_morseCochainToNegChain`). -/
theorem morseCochainComplex_d_comp_ofHom (i k : ℕ) :
    (h.morseCochainComplex hf).d i (i + 1) ≫
        ModuleCat.ofHom (h.morseCochainToNegChain hf (i + 1) k) =
      ModuleCat.ofHom (h.morseCochainToNegChain hf i (k + 1)) ≫
        ((h.neg hf).morseComplex hf.neg).d (k + 1) k := by
  rw [(h.neg hf).morseComplex_d hf.neg]
  ext a : 2
  exact h.morseCochainToNegChain_d_comp hf i k a

/-! ### Morse cohomology of `f` is Morse homology of `-f` -/

/-- **Morse cohomology of `f` is Morse homology of `-f`.** For `i + k = n`, reading cochains of `f`
as chains of `-f` identifies the mod-two Morse cohomology of `f` in degree `i` with the mod-two
Morse homology of `-f`, for the pseudo-gradient `-X`, in degree `k`. -/
noncomputable def morseCohomologyEquivNegHomology {i k : ℕ} (hik : i + k = finrank ℝ E) :
    (h.morseCochainComplex hf).homology i ≃ₗ[ZMod 2]
      ((h.neg hf).morseComplex hf.neg).homology k :=
  ((h.morseCochainComplex hf).homologyIsoOfAntidiagonal ((h.neg hf).morseComplex hf.neg)
    (fun i k ↦ ModuleCat.ofHom (h.morseCochainToNegChain hf i k))
    (h.morseCochainComplex_d_comp_ofHom hf)
    (fun _ _ hik ↦
      (ConcreteCategory.isIso_iff_bijective _).2 (h.bijective_morseCochainToNegChain hf hik))
    (by
      -- The cochains of `f` of index `n + 1` vanish, since its chains of index `n + 1` do.
      rw [ModuleCat.isZero_iff_subsingleton]
      exact ⟨fun a b ↦ (h.isZero_morseComplex_X_of_finrank_lt hf (by omega)).eq_of_src a b⟩)
    ((h.neg hf).isZero_morseComplex_X_of_finrank_lt hf.neg (by omega)) hik).toLinearEquiv

/-- A cocycle of `f` of index `i`, read as a chain of `-f` of index `k`, is a cycle of `-f`. -/
theorem iCycles_comp_ofHom_morseCochainToNegChain_comp_d (i k : ℕ) :
    ((h.morseCochainComplex hf).iCycles i ≫ ModuleCat.ofHom (h.morseCochainToNegChain hf i k)) ≫
      ((h.neg hf).morseComplex hf.neg).d k (k - 1) = 0 :=
  (h.morseCochainComplex hf).iCycles_comp_comp_d_of_comm ((h.neg hf).morseComplex hf.neg)
    (fun i k ↦ ModuleCat.ofHom (h.morseCochainToNegChain hf i k))
    (h.morseCochainComplex_d_comp_ofHom hf) i k

/-- **The identification of Morse cohomology of `f` with Morse homology of `-f` on classes.** For
`i + k = n`, it sends the class of a cocycle of `f` to the class of the same cocycle read as a
cycle of `-f`. -/
theorem morseCohomologyEquivNegHomology_homologyπ {i k : ℕ} (hik : i + k = finrank ℝ E)
    (x : (h.morseCochainComplex hf).cycles i) :
    h.morseCohomologyEquivNegHomology hf hik ((h.morseCochainComplex hf).homologyπ i x) =
      ((h.neg hf).morseComplex hf.neg).homologyπ k
        (((h.neg hf).morseComplex hf.neg).liftCycles
          ((h.morseCochainComplex hf).iCycles i ≫
            ModuleCat.ofHom (h.morseCochainToNegChain hf i k))
          (k - 1) (by rcases k with _ | k <;> simp)
          (h.iCycles_comp_ofHom_morseCochainToNegChain_comp_d hf i k) x) := by
  rw [morseCohomologyEquivNegHomology, Iso.toLinearEquiv_apply, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (CochainComplex.homologyπ_comp_homologyIsoOfAntidiagonal_hom
    _ _ _ _ _ _ _ hik) x

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
