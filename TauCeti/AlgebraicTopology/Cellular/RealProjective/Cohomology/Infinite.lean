/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Cohomology.Ring
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Infinite

/-!
# The mod `2` cohomology ring of infinite real projective space

The infinite real projective space `RP∞` is the rank-one infinite Grassmannian
`TauCeti.infiniteGrassmannian ℝ 1`, the colimit in `TopCat` of the finite projective spaces along
the inclusions `RPⁿ ⊆ RPⁿ⁺¹`, with its final topology. This file computes its mod `2` cohomology
ring (Hatcher, Theorem 3.19):

`H*(RP∞; 𝔽₂) ≅ 𝔽₂[a]`, `|a| = 1`

(`TauCeti.RealProjectiveSpace.Infinite.singularCohomologyAlgEquiv`), where `a` is the nonzero class
of `H¹(RP∞; 𝔽₂)`. This is the class whose pullbacks along classifying maps are the first
Stiefel–Whitney classes of real line bundles.

## The argument

The stage `RPᴺ → RP∞` (`TauCeti.RealProjectiveSpace.toInfiniteGrassmannian`) is `N`-connected
(`TauCeti.RealProjectiveSpace.isNConnected_toInfiniteGrassmannian`). Indeed the inclusion
`RPᵐ → RPᵐ⁺¹` is the inclusion of the `m`-skeleton, hence `m`-connected
(`TauCeti.RealProjectiveSpace.isNConnected_inclusion`), and in a sequential colimit of `T1` spaces
along closed embeddings every compact set lies in a finite stage, so the stage `N` is as connected
as the maps after it (`TauCeti.TopCat.isNConnected_ι_app_of_isColimit`). So restriction from `RP∞`
to `RPᴺ` is an isomorphism on `Hᵈ` for `d < N` and injective for `d = N`, with any coefficients
(`TauCeti.RealProjectiveSpace.isIso_singularCohomologyMap_toInfiniteGrassmannian`,
`TauCeti.RealProjectiveSpace.mono_singularCohomologyMap_toInfiniteGrassmannian`).

With the truncated polynomial ring `H*(RPᴺ; 𝔽₂) ≅ 𝔽₂[a] / (a ^ (N + 1))`
(`TauCeti.RealProjectiveSpace.singularCohomologyAlgEquiv`), this gives:

* every group `Hᵈ(RP∞; 𝔽₂)` is one-dimensional, like `Hᵈ(RPᵈ⁺¹; 𝔽₂)`
  (`TauCeti.RealProjectiveSpace.Infinite.finrank_modTwoCohomology`);
* for a nonzero class `a ∈ H¹(RP∞; 𝔽₂)` every power `aᵈ` is nonzero, since it restricts to the
  nonzero power `aᵈ` of the restriction of `a` to `RPᵈ`
  (`TauCeti.RealProjectiveSpace.Infinite.of_one_pow_ne_zero`), so `aᵈ` spans `Hᵈ(RP∞; 𝔽₂)` and
  evaluation of polynomials at `a` is bijective.

## Main results

* `TauCeti.RealProjectiveSpace.isIso_singularCohomologyMap_toInfiniteGrassmannian`,
  `TauCeti.RealProjectiveSpace.mono_singularCohomologyMap_toInfiniteGrassmannian`: restriction from
  `RP∞` to `RPᴺ` is an isomorphism below degree `N` and injective in degree `N`.
* `TauCeti.RealProjectiveSpace.Infinite.finrank_modTwoCohomology`: `Hᵈ(RP∞; 𝔽₂) ≅ 𝔽₂`.
* `TauCeti.RealProjectiveSpace.Infinite.span_singleton_eq_top_iff`: a class spans `H¹(RP∞; 𝔽₂)`
  exactly when it is nonzero.
* `TauCeti.RealProjectiveSpace.Infinite.generator`,
  `TauCeti.RealProjectiveSpace.Infinite.eq_generator_iff`: the generator `a`, the unique nonzero
  class of `H¹(RP∞; 𝔽₂)`.
* `TauCeti.RealProjectiveSpace.Infinite.singularCohomologyMap_generator_ne_zero`: it restricts to a
  nonzero class on `RPᴺ` for `N ≥ 1`.
* `TauCeti.RealProjectiveSpace.Infinite.of_one_pow_ne_zero`: its powers are all nonzero.
* `TauCeti.RealProjectiveSpace.Infinite.singularCohomologyAlgEquiv`:
  `𝔽₂[X] ≃ₐ[𝔽₂] H*(RP∞; 𝔽₂)`, sending `X` to `a`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, Theorem 3.19, and Section 4.1, Corollary 4.12.
* J. Milnor and J. Stasheff, *Characteristic Classes*, §5 and Lemma 4.3.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum Polynomial Module

namespace TauCeti.RealProjectiveSpace

/-- **Restriction from `RP∞` to `RPᴺ` is an isomorphism on cohomology below degree `N`**: for every
coefficient ring `R`, every `R`-module `M` and every `m < N`, the stage `RPᴺ → RP∞` induces an
isomorphism `Hᵐ(RP∞; M) → Hᵐ(RPᴺ; M)`. -/
theorem isIso_singularCohomologyMap_toInfiniteGrassmannian {N : ℕ} (R : Type) [Ring R]
    (k : Type*) [Ring k] [Linear k (ModuleCat.{0} R)] (M : ModuleCat.{0} R) {m : ℕ} (hm : m < N) :
    IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (TopCat.ofHom (toInfiniteGrassmannian N)) m) :=
  (isNConnected_toInfiniteGrassmannian N).isIso_singularCohomologyMap R k M hm

/-- **Restriction from `RP∞` to `RPᴺ` is injective on cohomology up to degree `N`**: for every
coefficient ring `R`, every `R`-module `M` and every `m ≤ N`, the stage `RPᴺ → RP∞` induces a
monomorphism `Hᵐ(RP∞; M) → Hᵐ(RPᴺ; M)`. -/
theorem mono_singularCohomologyMap_toInfiniteGrassmannian {N : ℕ} (R : Type) [Ring R]
    (k : Type*) [Ring k] [Linear k (ModuleCat.{0} R)] (M : ModuleCat.{0} R) {m : ℕ} (hm : m ≤ N) :
    Mono (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (TopCat.ofHom (toInfiniteGrassmannian N)) m) :=
  (isNConnected_toInfiniteGrassmannian N).mono_singularCohomologyMap R k M hm

namespace Infinite

/-! ### The mod `2` cohomology of `RP∞` -/

/-- The cohomology `Hᵈ(RP∞; 𝔽₂)` of infinite real projective space `RP∞`, the rank-one infinite
Grassmannian of `ℝ`, with coefficients in `𝔽₂`, as a type: the graded piece of degree `d` of the
mod `2` cohomology ring `⨁ d, Hᵈ(RP∞; 𝔽₂)` (`TopCat.singularCohomologyGRing`). -/
abbrev ModTwoCohomology (d : ℕ) : Type :=
  (TopCat.of (infiniteGrassmannian ℝ 1)).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
    (𝟙_ (ModuleCat.{0} (ZMod 2))) d

/-- The pullback `Hᵈ(RP∞; 𝔽₂) → Hᵈ(RPᴺ; 𝔽₂)` along the stage `RPᴺ → RP∞`. -/
private abbrev restrict (N d : ℕ) :
    ModTwoCohomology d → RealProjectiveSpace.ModTwoCohomology N d :=
  TopCat.singularCohomologyMap (TopCat.ofHom (toInfiniteGrassmannian N)) d

/-- Restriction to `RPᴺ` is injective on `Hᵈ(-; 𝔽₂)` for `d ≤ N`. The unit `𝟙_` of
`ModuleCat (ZMod 2)` is by definition `ModuleCat.of (ZMod 2) (ZMod 2)`. -/
private theorem injective_restrict {N d : ℕ} (hd : d ≤ N) : Function.Injective (restrict N d) :=
  (ModuleCat.mono_iff_injective _).1
    (mono_singularCohomologyMap_toInfiniteGrassmannian (ZMod 2) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) hd)

/-- Restriction to `RPᴺ` is an isomorphism `Hᵈ(RP∞; 𝔽₂) ≃ Hᵈ(RPᴺ; 𝔽₂)` for `d < N`. -/
private def restrictLinearEquiv {N d : ℕ} (hd : d < N) :
    ModTwoCohomology d ≃ₗ[ZMod 2] RealProjectiveSpace.ModTwoCohomology N d :=
  haveI := isIso_singularCohomologyMap_toInfiniteGrassmannian (N := N) (ZMod 2) (ZMod 2)
    (𝟙_ (ModuleCat.{0} (ZMod 2))) hd
  (asIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2)
    (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (TopCat.ofHom (toInfiniteGrassmannian N)) d)).toLinearEquiv

/-- **Every cohomology group of `RP∞` with coefficients in `𝔽₂` is one-dimensional**: restriction
identifies `Hᵈ(RP∞; 𝔽₂)` with `Hᵈ(RPᵈ⁺¹; 𝔽₂) ≅ 𝔽₂`. -/
theorem finrank_modTwoCohomology (d : ℕ) : finrank (ZMod 2) (ModTwoCohomology d) = 1 :=
  (restrictLinearEquiv d.lt_succ_self).finrank_eq.trans
    (RealProjectiveSpace.finrank_modTwoCohomology d.le_succ)

/-- A class `a ∈ H¹(RP∞; 𝔽₂)` spans this one-dimensional group exactly when it is nonzero. -/
theorem span_singleton_eq_top_iff {a : ModTwoCohomology 1} :
    Submodule.span (ZMod 2) {a} = ⊤ ↔ a ≠ 0 :=
  span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one (finrank_modTwoCohomology 1) a

/-- The group `H¹(RP∞; 𝔽₂)` has a nonzero class. -/
theorem exists_ne_zero : ∃ a : ModTwoCohomology 1, a ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos (R := ZMod 2)
    ((finrank_modTwoCohomology 1).symm ▸ Nat.one_pos)
  exact exists_ne 0

/-- **The generator `a ∈ H¹(RP∞; 𝔽₂)`**: the nonzero class of this one-dimensional group, which is
unique (`TauCeti.RealProjectiveSpace.Infinite.eq_generator_iff`). Its pullbacks along classifying
maps are the first Stiefel–Whitney classes of real line bundles. -/
def generator : ModTwoCohomology 1 :=
  exists_ne_zero.choose

theorem generator_ne_zero : generator ≠ 0 :=
  exists_ne_zero.choose_spec

theorem span_generator : Submodule.span (ZMod 2) {generator} = ⊤ :=
  span_singleton_eq_top_iff.2 generator_ne_zero

/-- **`H¹(RP∞; 𝔽₂)` has a single nonzero class**: a class is the generator exactly when it is
nonzero. -/
theorem eq_generator_iff {a : ModTwoCohomology 1} : a = generator ↔ a ≠ 0 := by
  refine ⟨fun h ↦ h ▸ generator_ne_zero, fun ha ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' generator generator_ne_zero).1
    (finrank_modTwoCohomology 1) a
  have hc : c ≠ 0 := by rintro rfl; exact ha (zero_smul _ _)
  fin_cases c
  · exact absurd rfl hc
  · exact one_smul _ _

/-- **The generator of `H¹(RP∞; 𝔽₂)` restricts to a nonzero class on `RPᴺ`** for `N ≥ 1`, since
restriction along the stage `RPᴺ → RP∞` is injective on `H¹`. -/
theorem singularCohomologyMap_generator_ne_zero {N : ℕ} (hN : N ≠ 0) :
    TopCat.singularCohomologyMap (TopCat.ofHom (toInfiniteGrassmannian N)) 1 generator ≠ 0 :=
  fun h ↦ generator_ne_zero (injective_restrict (Nat.one_le_iff_ne_zero.2 hN)
    (h.trans (map_zero _).symm))

/-- **The powers of the generator of `H¹(RP∞; 𝔽₂)` are all nonzero.** For a class `a` spanning
`H¹(RP∞; 𝔽₂)`, that is, the nonzero class, every power `aᵈ` in the mod `2` cohomology ring of
`RP∞` is nonzero: it restricts to the nonzero power `aᵈ` of the restriction of `a` to `RPᵈ⁺¹`. -/
theorem of_one_pow_ne_zero {a : ModTwoCohomology 1} (ha : Submodule.span (ZMod 2) {a} = ⊤)
    (d : ℕ) : DirectSum.of ModTwoCohomology 1 a ^ d ≠ 0 := by
  have ha' : restrict (d + 1) 1 a ≠ 0 := fun h ↦ span_singleton_eq_top_iff.1 ha
    (injective_restrict (by omega) (h.trans (map_zero _).symm))
  have hpow := RealProjectiveSpace.of_one_pow_ne_zero
    ((RealProjectiveSpace.span_singleton_eq_top_iff (by omega)).2 ha') d.le_succ
  refine fun h ↦ hpow ?_
  rw [← TopCat.singularCohomologyAlgHom_of, ← map_pow, h, map_zero]

/-! ### The cohomology ring -/

/-- The polynomials in a class `a` spanning `H¹(RP∞; 𝔽₂)` exhaust the cohomology ring: every class
of degree `d` is a multiple of `aᵈ`. -/
theorem surjective_aeval_of_one {a : ModTwoCohomology 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) :
    Function.Surjective (aeval (R := ZMod 2) (DirectSum.of ModTwoCohomology 1 a)) :=
  DirectSum.surjective_aeval_of_one fun d ↦
    (span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one (finrank_modTwoCohomology d) _).2
      (of_one_pow_apply_ne_zero (of_one_pow_ne_zero ha d))

/-- There are no relations among the powers of a class `a` spanning `H¹(RP∞; 𝔽₂)`: evaluation of
polynomials at `a` is injective. -/
theorem injective_aeval_of_one {a : ModTwoCohomology 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) :
    Function.Injective (aeval (R := ZMod 2) (DirectSum.of ModTwoCohomology 1 a)) :=
  DirectSum.injective_aeval_of_one fun d ↦
    smul_left_injective _ (of_one_pow_apply_ne_zero (of_one_pow_ne_zero ha d))

/-- **The mod `2` cohomology ring of `RP∞` is a polynomial ring** (Hatcher, Theorem 3.19): for a
class `a` spanning `H¹(RP∞; 𝔽₂)`, that is, its nonzero class, evaluating polynomials at `a` is an
isomorphism of `𝔽₂`-algebras `𝔽₂[X] ≃ H*(RP∞; 𝔽₂)`. -/
def singularCohomologyAlgEquiv {a : ModTwoCohomology 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) :
    (ZMod 2)[X] ≃ₐ[ZMod 2] ⨁ d, ModTwoCohomology d :=
  DirectSum.polynomialAlgEquiv (surjective_aeval_of_one ha) fun d ↦
    smul_left_injective _ (of_one_pow_apply_ne_zero (of_one_pow_ne_zero ha d))

/-- The isomorphism `𝔽₂[X] ≃ H*(RP∞; 𝔽₂)` evaluates a polynomial at `a`. -/
@[simp]
theorem singularCohomologyAlgEquiv_apply {a : ModTwoCohomology 1}
    (ha : Submodule.span (ZMod 2) {a} = ⊤) (p : (ZMod 2)[X]) :
    singularCohomologyAlgEquiv ha p = aeval (DirectSum.of ModTwoCohomology 1 a) p :=
  DirectSum.polynomialAlgEquiv_apply _ _ p

end Infinite

end TauCeti.RealProjectiveSpace
