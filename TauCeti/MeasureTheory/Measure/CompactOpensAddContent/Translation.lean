/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.MeasureTheory.Measure.CompactOpensAddContent.Pushforward
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.Algebra.Group.CompactOpens

/-!
# Translation of distributions and invariant distributions

Let a group `G` act on a topological space `X` by homeomorphisms, for instance a locally profinite
group acting continuously on a locally profinite set. Then `G` acts on the finitely additive
functions on the compact open subsets of `X` by translation, `(g • μ)(K) = μ(g⁻¹ • K)`
(`TauCeti.compactOpensAddContentRep`); this sends the Dirac function `δ_x` to `δ_{g • x}`, and on
a Hausdorff space it is the pushforward along the homeomorphism `x ↦ g • x`.

Under the identification of finitely additive functions with distributions
(`TauCeti.CompactOpensAddContent.equivDual`), translation is the dual of the translation
representation `(g • h)(x) = h(g⁻¹ • x)` of `G` on the test functions
(`TauCeti.compactlySupportedRep`), that is `(g • L)(h) = L(x ↦ h(g • x))`
(`TauCeti.equivDual_compactOpensAddContentRep`). Hence the invariant distributions, the invariants
of the dual representation, are exactly the `R`-valued finitely additive functions with
`μ(g • K) = μ(K)` for all `g` and `K` (`TauCeti.equivDual_mem_invariants_iff` together with
`TauCeti.mem_invariants_compactOpensAddContentRep_iff`). Pushforward along a `G`-equivariant
proper map commutes with translation, so it carries invariant distributions to invariant
distributions (`TauCeti.CompactOpensAddContent.pushforward_mem_invariants`).

## Main definitions

* `TauCeti.compactOpensAddContentRep R G A X`: the translation representation of `G` on the
  `A`-valued finitely additive functions on the compact open subsets of `X`.

## Main results

* `TauCeti.mem_invariants_compactOpensAddContentRep_iff`: `μ` is invariant exactly when
  `μ(g • K) = μ(K)` for all `g` and `K`.
* `TauCeti.compactOpensAddContentRep_dirac`: translating `δ_x` by `g` gives `δ_{g • x}`.
* `TauCeti.compactOpensAddContentRep_apply_eq_pushforward`: translation by `g` is the pushforward
  along `x ↦ g • x`.
* `TauCeti.CompactOpensAddContent.pushforward_compactOpensAddContentRep`: pushforward along an
  equivariant cocompact map commutes with translation.
* `TauCeti.equivDual_compactOpensAddContentRep`, `TauCeti.equivDual_mem_invariants_iff`,
  `TauCeti.map_equivDual_invariants`: translation of distributions is the dual of the translation
  of test functions, and invariant distributions are invariant finitely additive functions.

## References

* D. Hansen, T. Kaletha and J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), Example 4.2.5, p. 27.
-/

public section

open TopologicalSpace LocallyConstant
open scoped Pointwise

namespace TauCeti

variable (R G A X : Type*) [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

section Semiring

variable [Semiring R] [AddCommMonoid A] [Module R A]

/-- **The translation representation** of `G` on the `A`-valued finitely additive functions on
the compact open subsets of `X`: `(g • μ)(K) = μ(g⁻¹ • K)`. For `A = R` on a Hausdorff space, it
corresponds under `CompactOpensAddContent.equivDual` to the dual of `compactlySupportedRep`
(`TauCeti.equivDual_compactOpensAddContentRep`). -/
def compactOpensAddContentRep : Representation R G (CompactOpensAddContent A X) where
  toFun g :=
    { toFun μ :=
        { toFun K := μ (g⁻¹ • K)
          map_bot' := by simp
          map_sup' K L h := by
            rw [CompactOpens.smul_sup]
            exact μ.apply_sup (by simpa [Set.disjoint_smul_set] using h) }
      map_add' _ _ := CompactOpensAddContent.ext fun _ ↦ by simp
      map_smul' _ _ := CompactOpensAddContent.ext fun _ ↦ by simp }
  map_one' := LinearMap.ext fun _ ↦ CompactOpensAddContent.ext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ CompactOpensAddContent.ext fun _ ↦ by simp [mul_smul]

variable {R G A X}

@[simp]
theorem compactOpensAddContentRep_apply_apply (g : G) (μ : CompactOpensAddContent A X)
    (K : CompactOpens X) : compactOpensAddContentRep R G A X g μ K = μ (g⁻¹ • K) :=
  (rfl)

/-- Translating the Dirac function `δ_x` by `g` gives `δ_{g • x}`. -/
@[simp]
theorem compactOpensAddContentRep_dirac {A : Type*} [AddCommMonoidWithOne A] [Module R A] (g : G)
    (x : X) :
    compactOpensAddContentRep R G A X g (CompactOpensAddContent.dirac A x) =
      CompactOpensAddContent.dirac A (g • x) := by
  ext K
  by_cases hx : g • x ∈ K <;> simp [hx, CompactOpens.mem_smul_iff_inv_smul_mem]

/-- On a Hausdorff space, translation by `g` is the pushforward along the homeomorphism
`x ↦ g • x`. -/
theorem compactOpensAddContentRep_apply_eq_pushforward [T2Space X] (g : G)
    (μ : CompactOpensAddContent A X) :
    compactOpensAddContentRep R G A X g μ =
      μ.pushforward (Homeomorph.smul g : X ≃ₜ X).toCocompactMap :=
  CompactOpensAddContent.ext fun K ↦ by
    rw [compactOpensAddContentRep_apply_apply, CompactOpensAddContent.pushforward_apply]
    exact congrArg μ (SetLike.ext fun x ↦ by simp [CompactOpens.mem_smul_iff_inv_smul_mem])

/-- Pushforward along a `G`-equivariant cocompact map commutes with translation. -/
theorem CompactOpensAddContent.pushforward_compactOpensAddContentRep {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y]
    {f : CocompactMap X Y} (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (g : G)
    (μ : CompactOpensAddContent A X) :
    pushforward f (compactOpensAddContentRep R G A X g μ) =
      compactOpensAddContentRep R G A Y g (pushforward f μ) :=
  ext fun K ↦ by
    simp only [pushforward_apply, compactOpensAddContentRep_apply_apply]
    exact congrArg μ (SetLike.ext fun x ↦ by
      simp [CompactOpens.mem_smul_iff_inv_smul_mem, hf])

end Semiring

section CommSemiring

variable {R G X} [CommSemiring R]

/-- **Translation of distributions.** On a Hausdorff space, the identification of finitely additive
functions with distributions intertwines translation with the dual of the translation
representation on test functions: `(g • L)(h) = L(x ↦ h(g • x))`. -/
theorem equivDual_compactOpensAddContentRep [T2Space X] (g : G)
    (μ : CompactOpensAddContent R X) :
    CompactOpensAddContent.equivDual R X (compactOpensAddContentRep R G R X g μ) =
      (compactlySupportedRep R G X R).dual g (CompactOpensAddContent.equivDual R X μ) := by
  rw [compactOpensAddContentRep_apply_eq_pushforward, CompactOpensAddContent.equivDual_pushforward]
  -- Both sides evaluate `μ` on a test function: `h ∘ (g • ·)`, written in two ways.
  refine LinearMap.ext fun h ↦ congrArg (CompactOpensAddContent.equivDual R X μ) ?_
  ext x
  simp

end CommSemiring

section CommRing

variable {R G A X} [CommRing R] [AddCommGroup A] [Module R A]

/-- A finitely additive function is invariant under translation exactly when `μ(g • K) = μ(K)`
for every `g` and every compact open set `K`. -/
theorem mem_invariants_compactOpensAddContentRep_iff {μ : CompactOpensAddContent A X} :
    μ ∈ (compactOpensAddContentRep R G A X).invariants ↔ ∀ (g : G) (K : CompactOpens X),
      μ (g • K) = μ K := by
  simp only [Representation.mem_invariants, CompactOpensAddContent.ext_iff,
    compactOpensAddContentRep_apply_apply]
  exact ⟨fun h g K ↦ by simpa using h g⁻¹ K, fun h g K ↦ h g⁻¹ K⟩

/-- **Invariant distributions.** On a Hausdorff space, the distribution of a finitely additive
function `μ` is invariant under translation exactly when `μ` is. -/
theorem equivDual_mem_invariants_iff [T2Space X] (μ : CompactOpensAddContent R X) :
    CompactOpensAddContent.equivDual R X μ ∈ (compactlySupportedRep R G X R).dual.invariants ↔
      μ ∈ (compactOpensAddContentRep R G R X).invariants := by
  simp only [Representation.mem_invariants, ← equivDual_compactOpensAddContentRep,
    (CompactOpensAddContent.equivDual R X).injective.eq_iff]

variable (R G X) in
/-- On a Hausdorff space, the identification of finitely additive functions with distributions
carries the translation-invariant finitely additive functions onto the invariant distributions. -/
theorem map_equivDual_invariants [T2Space X] :
    (compactOpensAddContentRep R G R X).invariants.map
        (CompactOpensAddContent.equivDual R X : CompactOpensAddContent R X →ₗ[R] _) =
      (compactlySupportedRep R G X R).dual.invariants := by
  ext L
  simpa [Submodule.map_equiv_eq_comap_symm] using
    (equivDual_mem_invariants_iff (G := G) ((CompactOpensAddContent.equivDual R X).symm L)).symm

/-- Pushforward along a `G`-equivariant cocompact map carries invariant finitely additive functions,
that is invariant distributions, to invariant ones. -/
theorem CompactOpensAddContent.pushforward_mem_invariants {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] {f : CocompactMap X Y}
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) {μ : CompactOpensAddContent A X}
    (hμ : μ ∈ (compactOpensAddContentRep R G A X).invariants) :
    pushforward f μ ∈ (compactOpensAddContentRep R G A Y).invariants := fun g ↦ by
  rw [← pushforward_compactOpensAddContentRep hf, hμ g]

end CommRing

end TauCeti
