/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Cohomology.Ring
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Grassmannian
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Colimit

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

* `TauCeti.RealProjectiveSpace.isNConnected_toInfiniteGrassmannian`: the stage `RPᴺ → RP∞` is
  `N`-connected.
* `TauCeti.RealProjectiveSpace.isIso_singularCohomologyMap_toInfiniteGrassmannian`,
  `TauCeti.RealProjectiveSpace.mono_singularCohomologyMap_toInfiniteGrassmannian`: restriction from
  `RP∞` to `RPᴺ` is an isomorphism below degree `N` and injective in degree `N`.
* `TauCeti.RealProjectiveSpace.Infinite.finrank_modTwoCohomology`: `Hᵈ(RP∞; 𝔽₂) ≅ 𝔽₂`.
* `TauCeti.RealProjectiveSpace.Infinite.span_singleton_eq_top_iff`: a class spans `H¹(RP∞; 𝔽₂)`
  exactly when it is nonzero.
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

/-! ### Connectivity of the stages -/

/-- **The stage `RPᴺ → RP∞` is `N`-connected.** The finite Grassmannians `Gr₁(ℝᵐ⁺¹) ≅ RPᵐ` form a
sequence along the inclusions of skeleta, which are `m`-connected, and `RP∞` is its colimit along
closed embeddings. -/
theorem isNConnected_toInfiniteGrassmannian (N : ℕ) :
    (toInfiniteGrassmannian N).IsNConnected N := by
  have hc := infiniteGrassmannian.isColimit ℝ 1
  have hι (m : ℕ) : Topology.IsEmbedding ((infiniteGrassmannian.cocone ℝ 1).ι.app m) :=
    finiteGrassmannian.isClosedEmbedding_toInfinite.isEmbedding
  -- From `Gr₁(ℝᴺ⁺¹)` on, the one-step maps of the sequence are the inclusions `RPᵐ → RPᵐ⁺¹`, read
  -- through the homeomorphisms `RPᵐ ≃ₜ Gr₁(ℝᵐ⁺¹)`.
  have hF (m : ℕ) (hm : N + 1 ≤ m) :
      ((infiniteGrassmannian.diagram ℝ 1).map (homOfLE m.le_succ)).hom.IsNConnected N := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    have hsq : (homeomorphFiniteGrassmannian (m + 1)).toContinuousMap.comp (inclusion m) =
        ((infiniteGrassmannian.diagram ℝ 1).map (homOfLE (m + 1).le_succ)).hom.comp
          (homeomorphFiniteGrassmannian m).toContinuousMap :=
      ContinuousMap.ext fun p ↦ (homeomorphFiniteGrassmannian_inclusion m p).trans
        ((finiteGrassmannian.ambientInclusion_succ _).symm.trans
          (infiniteGrassmannian.diagram_map_apply 1 (homOfLE (m + 1).le_succ) _).symm)
    exact ((homeomorphFiniteGrassmannian m).isWeakHomotopyEquivalence.isNConnected_iff_of_comp_eq
      (homeomorphFiniteGrassmannian (m + 1)).isWeakHomotopyEquivalence hsq).2
      ((isNConnected_inclusion m).mono (by omega))
  have : ∀ m, T1Space ((infiniteGrassmannian.diagram ℝ 1).obj m) := fun m ↦
    inferInstanceAs (T1Space (finiteGrassmannian ℝ 1 m))
  have hstage := TopCat.isNConnected_ι_app_of_isColimit hc hι hF
  -- The stage `RPᴺ → RP∞` is the stage `Gr₁(ℝᴺ⁺¹) → RP∞` after the homeomorphism.
  have heq : toInfiniteGrassmannian N = ((infiniteGrassmannian.cocone ℝ 1).ι.app (N + 1)).hom.comp
      (homeomorphFiniteGrassmannian N).toContinuousMap :=
    ContinuousMap.ext fun p ↦ (toInfiniteGrassmannian_apply N p).trans
      (infiniteGrassmannian.cocone_ι_app_apply 1 (N + 1) _).symm
  rw [heq]
  exact ((homeomorphFiniteGrassmannian N).isWeakHomotopyEquivalence.isNConnected_comp_iff').2
    hstage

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
theorem finrank_modTwoCohomology (d : ℕ) : finrank (ZMod 2) (ModTwoCohomology d) = 1 := by
  rw [(restrictLinearEquiv (N := d + 1) d.lt_succ_self).finrank_eq]
  have := finrank_singularCohomology_of_two_eq_zero (N := d + 1) (k := ZMod 2) (by decide) d
  rwa [ite_eq_left_iff.2 (fun h ↦ absurd d.le_succ h)] at this

/-- A class `a ∈ H¹(RP∞; 𝔽₂)` spans this one-dimensional group exactly when it is nonzero. -/
theorem span_singleton_eq_top_iff {a : ModTwoCohomology 1} :
    Submodule.span (ZMod 2) {a} = ⊤ ↔ a ≠ 0 :=
  span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one (finrank_modTwoCohomology 1) a

/-- The group `H¹(RP∞; 𝔽₂)` has a nonzero class. -/
theorem exists_ne_zero : ∃ a : ModTwoCohomology 1, a ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos (R := ZMod 2)
    ((finrank_modTwoCohomology 1).symm ▸ Nat.one_pos)
  exact exists_ne 0

/-- Pulling back along the stage `RPᴺ → RP∞` carries the `d`-th power of a degree-one class to the
`d`-th power of its restriction. -/
private theorem singularCohomologyAlgHom_of_one_pow (N : ℕ) (a : ModTwoCohomology 1) (d : ℕ) :
    TopCat.singularCohomologyAlgHom (TopCat.ofHom (toInfiniteGrassmannian N))
        (DirectSum.of ModTwoCohomology 1 a ^ d) =
      DirectSum.of (RealProjectiveSpace.ModTwoCohomology N) 1 (restrict N 1 a) ^ d := by
  rw [map_pow, TopCat.singularCohomologyAlgHom_of]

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
  rw [← singularCohomologyAlgHom_of_one_pow, h, map_zero]

/-- The component of degree `d` of the power `aᵈ` of a spanning class is nonzero. -/
private theorem of_one_pow_apply_ne_zero {a : ModTwoCohomology 1}
    (ha : Submodule.span (ZMod 2) {a} = ⊤) (d : ℕ) :
    (DirectSum.of ModTwoCohomology 1 a ^ d) d ≠ 0 := fun h0 ↦
  of_one_pow_ne_zero ha d (by rw [of_one_pow_eq_of_apply, h0, map_zero])

/-! ### The cohomology ring -/

/-- The polynomials in a class `a` spanning `H¹(RP∞; 𝔽₂)` exhaust the cohomology ring: every class
of degree `d` is a multiple of `aᵈ`. -/
theorem surjective_aeval_of_one {a : ModTwoCohomology 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) :
    Function.Surjective (aeval (R := ZMod 2) (DirectSum.of ModTwoCohomology 1 a)) := by
  intro y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of d g =>
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ZMod 2) _
      (of_one_pow_apply_ne_zero ha d)).1 (finrank_modTwoCohomology d) g
    exact ⟨c • X ^ d, by rw [map_smul, aeval_X_pow, DirectSum.of_smul, ← of_one_pow_eq_of_apply]⟩
  | add y z hy hz =>
    obtain ⟨p, rfl⟩ := hy
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p + q, map_add _ _ _⟩

/-- There are no relations among the powers of a class `a` spanning `H¹(RP∞; 𝔽₂)`: evaluation of
polynomials at `a` is injective. -/
theorem injective_aeval_of_one {a : ModTwoCohomology 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) :
    Function.Injective (aeval (R := ZMod 2) (DirectSum.of ModTwoCohomology 1 a)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  -- Reading off the component of degree `d` of `∑ i, pᵢ • aⁱ = 0` gives `p_d • aᵈ = 0`.
  ext d
  have hc := congrArg (fun x ↦ x d) hp
  simp only [aeval_eq_sum_range, DirectSum.sum_apply, DirectSum.smul_apply,
    DirectSum.zero_apply] at hc
  rw [coeff_zero]
  by_cases hd : d ≤ p.natDegree
  · rw [Finset.sum_eq_single d (fun i _ hi ↦ by
        rw [of_one_pow_eq_of_apply a i, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi), smul_zero])
      (fun h ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hd)) h)] at hc
    exact (smul_eq_zero.1 hc).resolve_right (of_one_pow_apply_ne_zero ha d)
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- **The mod `2` cohomology ring of `RP∞` is a polynomial ring** (Hatcher, Theorem 3.19): for a
class `a` spanning `H¹(RP∞; 𝔽₂)`, that is, its nonzero class, evaluating polynomials at `a` is an
isomorphism of `𝔽₂`-algebras `𝔽₂[X] ≃ H*(RP∞; 𝔽₂)`. -/
def singularCohomologyAlgEquiv {a : ModTwoCohomology 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) :
    (ZMod 2)[X] ≃ₐ[ZMod 2] ⨁ d, ModTwoCohomology d :=
  AlgEquiv.ofBijective _ ⟨injective_aeval_of_one ha, surjective_aeval_of_one ha⟩

/-- The isomorphism `𝔽₂[X] ≃ H*(RP∞; 𝔽₂)` evaluates a polynomial at `a`. -/
@[simp]
theorem singularCohomologyAlgEquiv_apply {a : ModTwoCohomology 1}
    (ha : Submodule.span (ZMod 2) {a} = ⊤) (p : (ZMod 2)[X]) :
    singularCohomologyAlgEquiv ha p = aeval (DirectSum.of ModTwoCohomology 1 a) p :=
  (rfl)

end Infinite

end TauCeti.RealProjectiveSpace
