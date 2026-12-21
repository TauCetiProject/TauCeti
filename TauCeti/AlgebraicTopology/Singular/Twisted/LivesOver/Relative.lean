/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LivesOver.Relative
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.OpenEmbedding

/-!
# Classes with local coefficients living over the fundamental class of a base with boundary

Let `p : E → M` be a map to a manifold `M` with boundary `∂M`, for instance the projection of a
fibration, and let `K` be a local coefficient system on `E`. Barraud, Damian, Humilière and Oancea
say that a class `α ∈ Hₖ(E, ∂E)`, `∂E = p⁻¹(∂M)`, **lives over the fundamental class** of `M` if its
image under the shriek map of the inclusion of an interior point `b` is nonzero (their
Definition 2.3 and Example 2.4). Over a base which is not orientable this only makes sense with the
coefficients `K = p*or_M` pulled back from the orientation local system of the base, since such a
base has a fundamental class only in `Hₙ(M, ∂M; or_M)`. This file gives the notion with arbitrary
local coefficients, combining the twisted notion for a closed base
(`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`) with the untwisted one for a base with
boundary (`TauCeti.LivesOverFundamentalClassRel`).

The interior of the base is any subset `U` of `M`, and `Hₖ(E, ∂E; K)` is the relative twisted
homology `Hₖ(E, E ∖ p⁻¹(U); K)`, written `K.twistedLocalHomology (p ⁻¹' U) k` as for local
homology. A class `α` of it **lives over the fundamental class at `b ∈ U`, relative to `U`**
(`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClassRel`) if its restriction
`Hₖ(E, E ∖ p⁻¹(U); K) → Hₖ(E, E ∖ p⁻¹(b); K)`
(`TauCeti.LocalCoefficientSystem.twistedHomologyComplRestriction`) is nonzero.

* **The closed case.** The image in `Hₖ(E, E ∖ p⁻¹(U); K)` of a class `α ∈ Hₖ(E; K)` lives over the
  fundamental class relative to `U` exactly when `α` lives over the fundamental class
  (`TauCeti.LocalCoefficientSystem.livesOverFundamentalClassRel_twistedHomologyπ_iff`). Shrinking
  the interior does not change the notion
  (`livesOverFundamentalClassRel_twistedHomologyComplRestriction_iff`, in the namespace
  `TauCeti.LocalCoefficientSystem`).
* **Change of coefficients.** If the image of `α` under a morphism of local systems lives over the
  fundamental class, so does `α`
  (`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClassRel.of_twistedHomologyCoefficientMap`),
  and an isomorphism of local systems preserves and reflects living over the fundamental class
  (`livesOverFundamentalClassRel_twistedHomologyCoefficientMap_iff`, in the namespace
  `TauCeti.LocalCoefficientSystem`).
* **Maps over the base.** For `σ : E ⟶ E'` with `p' ∘ σ = p`, if the image of
  `α ∈ Hₖ(E, E ∖ p⁻¹(U); σ*K')` in `Hₖ(E', E' ∖ p'⁻¹(U); K')`
  (`TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap`) lives over the fundamental class, so
  does `α`
  (`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClassRel.of_twistedLocalHomologyMap`);
  in particular `α` does when its image in the base does
  (`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClassRel.of_twistedLocalHomologyMap_proj`).
* **Constant coefficients.** For a constant system with fibre `N`, twisted homology is ordinary
  homology with coefficients in `N`, and under this identification the notion is the untwisted
  `TauCeti.LivesOverFundamentalClassRel`
  (`TauCeti.LocalCoefficientSystem.livesOverFundamentalClassRel_constantFunctor_iff`).

The hypotheses of Theorems L and M of Barraud–Damian–Humilière–Oancea concern classes of
`H_*(W, ∂W)` living over the fundamental class of a domain `W`; when `W` is not orientable they are
classes of this twisted form.

## Main definitions

* `TauCeti.LocalCoefficientSystem.LivesOverFundamentalClassRel`: a class of
  `Hₖ(E, E ∖ p⁻¹(U); K)` lives over the fundamental class at `b ∈ U`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3, Example 2.4).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H, homology with local coefficients and the orientation local system.
-/

public section

noncomputable section

open CategoryTheory Set

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {E : TopCat.{v}} {M : Type*}

section LivesOverRel

variable (K : LocalCoefficientSystem.{u, v, max v w} R E)

/-- A class `α ∈ Hₖ(E, E ∖ p⁻¹(U); K)` with coefficients in a local system `K` **lives over the
fundamental class** of `M` at a point `b` of `U`, relative to `U`, for a map `p : E → M`, if its
restriction `Hₖ(E, E ∖ p⁻¹(U); K) → Hₖ(E, E ∖ p⁻¹(b); K)` to the fibre over `b` is nonzero.

For a manifold `M` with boundary `∂M` and interior `U = M ∖ ∂M`, the source is `Hₖ(E, ∂E; K)` with
`∂E = p⁻¹(∂M)`. With `K` the pullback of the orientation local system of the base, this is
Definition 2.3 of Barraud–Damian–Humilière–Oancea for a base with boundary which need not be
orientable. For `α` coming from `Hₖ(E; K)` it is
`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`
(`TauCeti.LocalCoefficientSystem.livesOverFundamentalClassRel_twistedHomologyπ_iff`), and for a
constant system it is `TauCeti.LivesOverFundamentalClassRel`
(`TauCeti.LocalCoefficientSystem.livesOverFundamentalClassRel_constantFunctor_iff`). -/
def LivesOverFundamentalClassRel (p : E → M) {U : Set M} {b : M} (hb : b ∈ U) {k : ℕ}
    (α : K.twistedLocalHomology (p ⁻¹' U) k) : Prop :=
  (K.twistedHomologyComplRestriction (preimage_mono (singleton_subset_iff.2 hb)) k).hom α ≠ 0

theorem livesOverFundamentalClassRel_iff (p : E → M) {U : Set M} {b : M} (hb : b ∈ U) {k : ℕ}
    (α : K.twistedLocalHomology (p ⁻¹' U) k) :
    K.LivesOverFundamentalClassRel p hb α ↔
      (K.twistedHomologyComplRestriction (preimage_mono (singleton_subset_iff.2 hb)) k).hom α ≠
        0 :=
  Iff.rfl

/-- The zero class does not live over the fundamental class. -/
@[simp]
theorem not_livesOverFundamentalClassRel_zero (p : E → M) {U : Set M} {b : M} (hb : b ∈ U)
    (k : ℕ) : ¬K.LivesOverFundamentalClassRel p hb (0 : K.twistedLocalHomology (p ⁻¹' U) k) :=
  fun h ↦ h (map_zero _)

variable {K} in
/-- A class lives over the fundamental class at `b` if one of its scalar multiples does. -/
theorem LivesOverFundamentalClassRel.of_smul {p : E → M} {U : Set M} {b : M} {hb : b ∈ U} {k : ℕ}
    {α : K.twistedLocalHomology (p ⁻¹' U) k} (c : R)
    (h : K.LivesOverFundamentalClassRel p hb (c • α)) : K.LivesOverFundamentalClassRel p hb α :=
  fun h' ↦ h (by rw [map_smul, h', smul_zero])

/-- **The closed case.** The image of a class `α ∈ Hₖ(E; K)` in `Hₖ(E, E ∖ p⁻¹(U); K)` lives over
the fundamental class at `b ∈ U` relative to `U` exactly when `α` lives over the fundamental class
at `b`: restricting the image of `α` to the fibre over `b` is localizing `α` at that fibre. -/
@[simp]
theorem livesOverFundamentalClassRel_twistedHomologyπ_iff (p : E → M) {U : Set M} {b : M}
    (hb : b ∈ U) {k : ℕ} (α : K.twistedHomology k) :
    K.LivesOverFundamentalClassRel p hb
        (((TopPair.ofSubset ((p ⁻¹' U)ᶜ : Set E)).twistedHomologyπ K k).hom α) ↔
      K.LivesOverFundamentalClass p b α := by
  rw [livesOverFundamentalClassRel_iff, livesOverFundamentalClass_iff, ← ModuleCat.comp_apply,
    twistedHomologyπ_comp_twistedHomologyComplRestriction]

/-- **Living over the fundamental class does not depend on the interior.** For `V ⊆ U` and
`b ∈ V`, the restriction of `α ∈ Hₖ(E, E ∖ p⁻¹(U); K)` to `Hₖ(E, E ∖ p⁻¹(V); K)` lives over the
fundamental class at `b` relative to `V` exactly when `α` does relative to `U`. -/
@[simp]
theorem livesOverFundamentalClassRel_twistedHomologyComplRestriction_iff (p : E → M)
    {U V : Set M} (hVU : V ⊆ U) {b : M} (hb : b ∈ V) {k : ℕ}
    (α : K.twistedLocalHomology (p ⁻¹' U) k) :
    K.LivesOverFundamentalClassRel p hb
        ((K.twistedHomologyComplRestriction (preimage_mono hVU) k).hom α) ↔
      K.LivesOverFundamentalClassRel p (hVU hb) α := by
  rw [livesOverFundamentalClassRel_iff, livesOverFundamentalClassRel_iff, ← ModuleCat.comp_apply,
    twistedHomologyComplRestriction_comp]

variable {K} in
/-- **Classes living over the fundamental class pull back along morphisms of coefficients.** If
the image of `α ∈ Hₖ(E, E ∖ p⁻¹(U); K)` under a morphism `η : K ⟶ K'` of local systems lives over
the fundamental class at `b`, then so does `α`. -/
theorem LivesOverFundamentalClassRel.of_twistedHomologyCoefficientMap
    {K' : LocalCoefficientSystem.{u, v, max v w} R E} (η : K ⟶ K') {p : E → M} {U : Set M}
    {b : M} {hb : b ∈ U} {k : ℕ} {α : K.twistedLocalHomology (p ⁻¹' U) k}
    (h : K'.LivesOverFundamentalClassRel p hb
      (((TopPair.ofSubset ((p ⁻¹' U)ᶜ : Set E)).twistedHomologyCoefficientMap η k).hom α)) :
    K.LivesOverFundamentalClassRel p hb α := by
  intro h'
  apply h
  rw [← ModuleCat.comp_apply, ← twistedHomologyComplRestriction_naturality_coefficient,
    ModuleCat.comp_apply, h', map_zero]

variable {K} in
/-- **Living over the fundamental class is invariant under isomorphisms of coefficients**: for an
isomorphism `e : K ≅ K'` of local systems on `E`, the image of `α ∈ Hₖ(E, E ∖ p⁻¹(U); K)` under `e`
lives over the fundamental class at `b` exactly when `α` does. -/
theorem livesOverFundamentalClassRel_twistedHomologyCoefficientMap_iff
    {K' : LocalCoefficientSystem.{u, v, max v w} R E} (e : K ≅ K') {p : E → M} {U : Set M}
    {b : M} (hb : b ∈ U) {k : ℕ} (α : K.twistedLocalHomology (p ⁻¹' U) k) :
    K'.LivesOverFundamentalClassRel p hb
        (((TopPair.ofSubset ((p ⁻¹' U)ᶜ : Set E)).twistedHomologyCoefficientMap e.hom k).hom α) ↔
      K.LivesOverFundamentalClassRel p hb α := by
  rw [livesOverFundamentalClassRel_iff, livesOverFundamentalClassRel_iff, ← ModuleCat.comp_apply,
    ← twistedHomologyComplRestriction_naturality_coefficient, ModuleCat.comp_apply]
  rw [← TopPair.twistedHomologyCoefficientIso_hom]
  exact not_congr ((TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyCoefficientIso e
    k).toLinearEquiv.map_eq_zero_iff

/-- **Classes living over the fundamental class pull back along maps over the base.** If
`σ : E ⟶ E'` satisfies `p' ∘ σ = p`, `K'` is a local system on `E'` and the image
`σ_* α ∈ Hₖ(E', E' ∖ p'⁻¹(U); K')` lives over the fundamental class at `b` for `p'`, then
`α ∈ Hₖ(E, E ∖ p⁻¹(U); σ*K')` lives over the fundamental class at `b` for `p`. -/
theorem LivesOverFundamentalClassRel.of_twistedLocalHomologyMap {E' : TopCat.{v}} (σ : E ⟶ E')
    {p : E → M} {p' : E' → M} (h : p' ∘ σ = p) {U : Set M} {b : M} {hb : b ∈ U}
    {K' : LocalCoefficientSystem.{u, v, max v w} R E'} {k : ℕ}
    {α : ((pullback σ.hom).obj K').twistedLocalHomology (p ⁻¹' U) k}
    (hα : K'.LivesOverFundamentalClassRel p' hb
      ((K'.twistedLocalHomologyMap σ (by rw [← preimage_comp, h]) k).hom α)) :
    ((pullback σ.hom).obj K').LivesOverFundamentalClassRel p hb α := by
  intro h'
  apply hα
  have hb' : σ ⁻¹' (p' ⁻¹' {b}) ⊆ p ⁻¹' {b} := by rw [← preimage_comp, h]
  rw [← ModuleCat.comp_apply, twistedLocalHomologyMap_comp_twistedHomologyComplRestriction,
    ← twistedHomologyComplRestriction_comp_twistedLocalHomologyMap K' σ
      (preimage_mono (singleton_subset_iff.2 hb)) hb', ModuleCat.comp_apply, h', map_zero]

/-- **Detection on the base.** For `p : E ⟶ B` and a local system `L` on `B`, a class
`α ∈ Hₖ(E, E ∖ p⁻¹(U); p*L)` lives over the fundamental class at `b ∈ U` as soon as its image
`p_* α ∈ Hₖ(B, B ∖ U; L)` lives over the fundamental class at `b` for the identity of `B`. -/
theorem LivesOverFundamentalClassRel.of_twistedLocalHomologyMap_proj {B : TopCat.{v}} (p : E ⟶ B)
    {U : Set B} {b : B} {hb : b ∈ U} {L : LocalCoefficientSystem.{u, v, max v w} R B} {k : ℕ}
    {α : ((pullback p.hom).obj L).twistedLocalHomology (p ⁻¹' U) k}
    (hα : L.LivesOverFundamentalClassRel id hb ((L.twistedLocalHomologyMap p subset_rfl k).hom α)) :
    ((pullback p.hom).obj L).LivesOverFundamentalClassRel p hb α :=
  .of_twistedLocalHomologyMap p (Function.id_comp _) hα

end LivesOverRel

section Constant

/-- **With constant coefficients, living over the fundamental class relative to the interior is the
untwisted notion.** For the constant local system with fibre `N` on `E`, a class `α` of
`Hₖ(E, E ∖ p⁻¹(U); N)` lives over the fundamental class at `b ∈ U` exactly when its image in
ordinary relative homology with coefficients in `N`
(`TauCeti.TopPair.twistedHomologyConstantIso`) does, in the sense of
`TauCeti.LivesOverFundamentalClassRel`. -/
theorem livesOverFundamentalClassRel_constantFunctor_iff (N : ModuleCat.{v} R) (p : E → M)
    {U : Set M} {b : M} (hb : b ∈ U) {k : ℕ}
    (α : ((constantFunctor E).obj N).twistedLocalHomology (p ⁻¹' U) k) :
    ((constantFunctor E).obj N).LivesOverFundamentalClassRel p hb α ↔
      TauCeti.LivesOverFundamentalClassRel N p hb
        (((TopPair.ofSubset ((p ⁻¹' U)ᶜ : Set E)).twistedHomologyConstantIso N k).hom.hom α) := by
  have h := congrArg (fun φ ↦ φ.hom α)
    (twistedHomologyComplRestriction_comp_twistedHomologyConstantIso_hom N
      (preimage_mono (f := p) (singleton_subset_iff.2 hb)) k)
  rw [TauCeti.livesOverFundamentalClassRel_iff, localHomologyRestriction_def]
  -- The untwisted restriction is stated on `TopCat.of E`, which is `E` only up to unfolding, so
  -- the two sides are compared as terms rather than by rewriting.
  exact ((TopPair.ofSubset ((p ⁻¹' {b})ᶜ : Set E)).twistedHomologyConstantIso N
    k).toLinearEquiv.map_ne_zero_iff.symm.trans (Iff.of_eq (congrArg (· ≠ 0) h))

end Constant

end TauCeti.LocalCoefficientSystem
