/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Transfer.Sign
public import TauCeti.AlgebraicTopology.Singular.Twisted.LivesOver

/-!
# Living over the fundamental class, read on a covering space

Let `p : E ⟶ B` be a covering map and `q : B → M` a map, for instance the identity of a manifold
`B`. A class `β ∈ Hₖ(B; L)` lives over the fundamental class of `M` at `b` when its localization
`Hₖ(B; L) → Hₖ(B, B ∖ q⁻¹(b); L)` at the fibre is nonzero
(`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`).

For the permutation local system `L = R[p⁻¹ x]` of `p`, the twisted homology of `B` is the
singular homology of `E` (`IsCoveringMap.singularHomologyPermutationIso`), and relative to the
complement of a set `A ⊆ B` it is the relative homology of `(E, p⁻¹ A)`
(`IsCoveringMap.singularPairHomologyPermutationIso`), compatibly with the maps from absolute to
relative homology. So `β` lives over the fundamental class at `b` exactly when its reading on the
cover lives over the fundamental class at `b` for `q ∘ p` (`TauCeti.LivesOverFundamentalClass`),
that is has a nonzero image in `Hₖ(E, E ∖ p⁻¹(q⁻¹(b)); R)`
(`IsCoveringMap.livesOverFundamentalClass_permutationLocalSystem_iff`).

For an involution `σ` of `E` over `B`, a class of `B` twisted by the sign local system of `σ` is
read on the cover through the permutation local system
(`IsCoveringMap.signHomologyToCover`). Localization commutes with this change of coefficients, so
the class lives over the fundamental class at `b` as soon as its reading on the cover does for
`q ∘ p`
(`IsCoveringMap.livesOverFundamentalClass_signLocalSystem_of_signHomologyToCover`). This is
how the twisted top class of a nonorientable manifold is seen to live over its fundamental class:
on the cover it becomes an untwisted class, detected by local homology at a single point over `b`.

## Main results

* `IsCoveringMap.livesOverFundamentalClass_permutationLocalSystem_iff`: a class with permutation
  coefficients lives over the fundamental class exactly when its reading on the cover does.
* `IsCoveringMap.livesOverFundamentalClass_signLocalSystem_of_signHomologyToCover`: a class
  with sign coefficients lives over the fundamental class when its reading on the cover does.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H, the local system of a covering space.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3).
-/

public section

noncomputable section

open CategoryTheory TauCeti.LocalCoefficientSystem

universe u

namespace IsCoveringMap

variable {E B : TopCat.{u}} {p : E ⟶ B} (hp : IsCoveringMap p) (R : Type u) [Ring R]
  {M : Type*} (q : B → M) (b : M)

/-- **Living over the fundamental class with permutation coefficients, read on the cover.** For a
covering map `p : E ⟶ B` and a map `q : B → M`, a class `β ∈ Hₖ(B; R[p⁻¹ x])` lives over the
fundamental class at `b` exactly when the corresponding class of `Hₖ(E; R)` lives over the
fundamental class at `b` for `q ∘ p`, that is has a nonzero image in the relative homology
`Hₖ(E, E ∖ p⁻¹(q⁻¹(b)); R)`. -/
theorem livesOverFundamentalClass_permutationLocalSystem_iff {k : ℕ}
    (β : twistedHomology (hp.permutationLocalSystem R) k) :
    (hp.permutationLocalSystem R).LivesOverFundamentalClass q b β ↔
      TauCeti.LivesOverFundamentalClass (ModuleCat.of R R) (q ∘ p) b
        ((hp.singularHomologyPermutationIso R k).inv.hom β) := by
  -- The localization of `β` is the relative comparison applied to the relative image on the
  -- cover, and the relative comparison is injective.
  have hβ : (hp.singularHomologyPermutationIso R k).hom.hom
      ((hp.singularHomologyPermutationIso R k).inv.hom β) = β :=
    Iso.inv_hom_id_apply (hp.singularHomologyPermutationIso R k) β
  have h : ((hp.permutationLocalSystem R).fiberLocalization q b k).hom β =
      (hp.singularPairHomologyPermutationIso R (q ⁻¹' {b})ᶜ k).hom.hom
        (((TopPair.ofSubset (p ⁻¹' (q ⁻¹' {b})ᶜ)).singularHomologyπ (ModuleCat.of R R) k).hom
          ((hp.singularHomologyPermutationIso R k).inv.hom β)) :=
    -- This is the naturality square `singularHomologyπ_comp_singularPairHomologyPermutationIso_hom`
    -- applied to the class. It is applied with `congrArg` because `rw` and `simp` cannot split its
    -- composites here: the relative twisted homology is spelled over the pair `ofSubset A`, whose
    -- underlying space is `B` only after unfolding, so these terms are not type-correct at the
    -- transparency at which rewriting matches.
    (congrArg _ hβ.symm).trans (congrArg (fun φ ↦ φ.hom ((hp.singularHomologyPermutationIso R
      k).inv.hom β)) (hp.singularHomologyπ_comp_singularPairHomologyPermutationIso_hom R
        (q ⁻¹' {b})ᶜ k)).symm
  rw [livesOverFundamentalClass_iff, h, TauCeti.livesOverFundamentalClass_iff]
  exact (hp.singularPairHomologyPermutationIso R (q ⁻¹' {b})ᶜ k).toLinearEquiv.map_ne_zero_iff

variable {σ : C(E, E)} (hσ : ⇑p ∘ ⇑σ = ⇑p) (hfin : ∀ b, Finite (p ⁻¹' {b}))

/-- **A class with sign coefficients lives over the fundamental class if its reading on the cover
does.** For a covering map `p : E ⟶ B` with finite fibres, an involution `σ` over `B` and a map
`q : B → M`, a class `α ∈ Hₖ(B; sign)` lives over the fundamental class at `b` as soon as its
reading `IsCoveringMap.signHomologyToCover` on the cover lives over the fundamental class at `b`
for `q ∘ p`, that is has a nonzero image in the relative homology `Hₖ(E, E ∖ p⁻¹(q⁻¹(b)); R)`. -/
theorem livesOverFundamentalClass_signLocalSystem_of_signHomologyToCover {k : ℕ}
    {α : twistedHomology (hp.signLocalSystem R σ hσ) k}
    (h : TauCeti.LivesOverFundamentalClass (ModuleCat.of R R) (q ∘ p) b
      ((hp.signHomologyToCover R hσ hfin k).hom α)) :
    (hp.signLocalSystem R σ hσ).LivesOverFundamentalClass q b α :=
  LivesOverFundamentalClass.of_twistedHomologyCoefficientMap
    (hp.signLocalSystemToPermutation R hσ hfin)
    ((hp.livesOverFundamentalClass_permutationLocalSystem_iff R q b _).2 <| by
      rwa [signHomologyToCover_def, ModuleCat.comp_apply] at h)

end IsCoveringMap
