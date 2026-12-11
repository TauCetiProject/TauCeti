/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LivesOver
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.RelativeFundamentalClass
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Classes living over the fundamental class of a base with boundary

Let `p : E → B` be a map to a manifold `B` with boundary `∂B`, for instance the projection of a
fibration `F ↪ E → B`, and write `∂E = p⁻¹(∂B)`. Barraud, Damian, Humilière and Oancea say that a
class `α ∈ Hₖ(E, ∂E)` **lives over the fundamental class** of `B` if its image under the shriek map
`Hₖ(E, ∂E) → Hₖ₋ₙ(F_b)` of the inclusion of an interior point `b` is nonzero (their Definition 2.3
and Example 2.4, for a base with boundary). As for a closed base
(`TauCeti.LivesOverFundamentalClass`), the shriek map is the restriction to the homology of `E`
relative to the complement of the fibre over `b`, followed by an identification of that group with
`Hₖ₋ₙ(F_b)`, and being nonzero does not depend on the identification.

Here the interior of the base is any subset `U` of `M`, and `Hₖ(E, ∂E)` is the relative homology
`Hₖ(E, E ∖ p⁻¹(U))`, written `localHomology R (p ⁻¹' U) k` as for local homology. For a compact
manifold `X` with collared boundary and interior `ι : M → X`, `U = range ι` and `E ∖ p⁻¹(U)` is
`p⁻¹(∂X)`. A class `α` **lives over the fundamental class at `b ∈ U`, relative to `U`**
(`TauCeti.LivesOverFundamentalClassRel`) if its restriction
`Hₖ(E, E ∖ p⁻¹(U)) → Hₖ(E, E ∖ p⁻¹(b))` is nonzero.

* **The closed case.** The image in `Hₖ(E, E ∖ p⁻¹(U))` of a class `α ∈ Hₖ(E)` lives over the
  fundamental class relative to `U` exactly when `α` lives over the fundamental class
  (`TauCeti.livesOverFundamentalClassRel_singularHomologyπ_iff`). Shrinking the interior does not
  change the notion (`TauCeti.livesOverFundamentalClassRel_localHomologyRestriction_iff`).
* **Naturality.** A map `σ : E → E'` over `M` is a map of pairs
  `(E, E ∖ p⁻¹(U)) → (E', E' ∖ p'⁻¹(U))`, so if `σ_* α` lives over the fundamental class, so does
  `α` (`TauCeti.LivesOverFundamentalClassRel.of_localHomologyMap`), and the converse holds when
  `σ` has a left inverse over `M`
  (`TauCeti.livesOverFundamentalClassRel_localHomologyMap_iff_of_comp_eq_id`) or is a fibre homotopy
  equivalence (`TauCeti.FiberHomotopyEquiv.livesOverFundamentalClassRel_localHomologyMap_iff`).
  Taking `σ = p`, a class lives over the fundamental class as soon as its image in
  `Hₖ(X, X ∖ U)` restricts to a nonzero local class at `b`
  (`TauCeti.LivesOverFundamentalClassRel.of_localHomologyRestriction_localHomologyMap_ne_zero`).
* **Relative fundamental classes.** For a compact manifold `X` whose interior is oriented, a class
  of `Hₙ(E, E ∖ p⁻¹(U); ℤ)` whose image in `Hₙ(X, ∂X; ℤ)` is `d • [X, ∂X]` with `d ≠ 0` lives over
  the fundamental class at every interior point
  (`TauCeti.HomologicalOrientation.livesOverFundamentalClassRel_of_localHomologyMap_eq_zsmul`). For
  the identity, `d • [X, ∂X]` lives over the fundamental class exactly when `d ≠ 0`
  (`TauCeti.HomologicalOrientation.livesOverFundamentalClassRel_id_zsmul_fundamentalClassRel_iff`).
  No orientation is needed over a ring such as `ZMod 2`: a class whose image in `Hₙ(X, ∂X; K)`
  generates the local homology at an interior point lives over the fundamental class there
  (`TauCeti.livesOverFundamentalClassRel_of_span_localHomologyRestriction_eq_top`). So the mod `2`
  fundamental class relative to the boundary
  (`TauCeti.existsUnique_span_localHomologyRestriction_range_eq_top`) lives over the fundamental
  class at every interior point
  (`TauCeti.livesOverFundamentalClassRel_id_of_span_localHomologyRestriction_eq_top`).
* **The trivial fibration.** Restricting the relative cross product `α × β` of
  `α ∈ Hᵢ(E, E ∖ p⁻¹(U))` with `β ∈ Hⱼ(Y)` to the fibre of `p ∘ fst : E × Y → M` over `b` is the
  relative cross product of the restriction of `α` with `β`
  (`TauCeti.localHomologyRestriction_singularHomologyCrossRel_tmul`). So if `α × β` lives over the
  fundamental class, so does `α`, and `β ≠ 0`; over a field the converse holds
  (`TauCeti.livesOverFundamentalClassRel_singularHomologyCrossRel_iff_of_field`). Over the
  integers, `[X, ∂X] × β` lives over the fundamental class of `X` at an interior point exactly when
  `β ≠ 0`
  (`livesOverFundamentalClassRel_singularHomologyCrossRel_fundamentalClassRel_iff` in namespace
  `TauCeti.HomologicalOrientation`). This is the check of the trivial fibration `X × Y → X` for a
  base with boundary.

The hypotheses of Theorem M of Barraud–Damian–Humilière–Oancea, a class of `H_*(W, ∂W)` of a
Liouville domain `W` with nonzero image under the shriek map of a point, are of this form once the
DG Morse homology of `(W, ∂W)` with coefficients in the chains on the fibre of a fibration is
identified with the homology of `(E, ∂E)`.

## Main definitions

* `TauCeti.LivesOverFundamentalClassRel`: a class of `Hₖ(E, E ∖ p⁻¹(U))` lives over the
  fundamental class at `b ∈ U`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3, Example 2.4) and
  §6 (Theorem 6.4).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3, the
  fundamental class of a compact manifold with boundary.
-/

public section

noncomputable section

open CategoryTheory Limits Set MonoidalCategory Topology

universe w

namespace TauCeti

section LivesOverRel

variable {Λ : Type*} [Ring Λ] (R : ModuleCat.{w} Λ)
  {E E' : Type w} {M : Type*} [TopologicalSpace E] [TopologicalSpace E']

/-- A class `α ∈ Hₖ(E, E ∖ p⁻¹(U))` **lives over the fundamental class** of `M` at a point `b` of
`U`, relative to `U`, for a map `p : E → M`, if its restriction
`Hₖ(E, E ∖ p⁻¹(U)) → Hₖ(E, E ∖ p⁻¹(b))` to the fibre over `b` is nonzero.

For a manifold `M` with boundary `∂M` and interior `U = M ∖ ∂M`, the source is `Hₖ(E, ∂E)` with
`∂E = p⁻¹(∂M)`, and for a fibration over an `n`-manifold the target is identified with
`Hₖ₋ₙ(p⁻¹(b))`, so this is Definition 2.3 of Barraud–Damian–Humilière–Oancea for a base with
boundary and the local system of chains on the fibre. For `α` coming from `Hₖ(E)` it is
`TauCeti.LivesOverFundamentalClass` (`TauCeti.livesOverFundamentalClassRel_singularHomologyπ_iff`).
-/
def LivesOverFundamentalClassRel (p : E → M) {U : Set M} {b : M} (hb : b ∈ U) {k : ℕ}
    (α : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)) : Prop :=
  localHomologyRestriction R (preimage_mono (singleton_subset_iff.2 hb)) k α ≠ 0

theorem livesOverFundamentalClassRel_iff (p : E → M) {U : Set M} {b : M} (hb : b ∈ U) {k : ℕ}
    (α : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)) :
    LivesOverFundamentalClassRel R p hb α ↔
      localHomologyRestriction R (preimage_mono (singleton_subset_iff.2 hb)) k α ≠ 0 :=
  Iff.rfl

/-- The zero class does not live over the fundamental class. -/
@[simp]
theorem not_livesOverFundamentalClassRel_zero (p : E → M) {U : Set M} {b : M} (hb : b ∈ U)
    (k : ℕ) :
    ¬LivesOverFundamentalClassRel R p hb (0 : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)) :=
  fun h ↦ h (map_zero _)

/-- A class lives over the fundamental class at `b` if one of its scalar multiples does. -/
theorem LivesOverFundamentalClassRel.of_smul {p : E → M} {U : Set M} {b : M} {hb : b ∈ U} {k : ℕ}
    {α : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)} (c : Λ)
    (h : LivesOverFundamentalClassRel R p hb (c • α)) : LivesOverFundamentalClassRel R p hb α :=
  fun h' ↦ h (by rw [map_smul, h', smul_zero])

/-- **The closed case.** The image of a class `α ∈ Hₖ(E)` in `Hₖ(E, E ∖ p⁻¹(U))` lives over the
fundamental class at `b ∈ U` relative to `U` exactly when `α` lives over the fundamental class at
`b`: restricting the image of `α` to the fibre over `b` is localizing `α` at that fibre. -/
@[simp]
theorem livesOverFundamentalClassRel_singularHomologyπ_iff (p : E → M) {U : Set M} {b : M}
    (hb : b ∈ U) {k : ℕ} (α : ((TopCat.toSSet.obj (TopCat.of E)).homology R k : ModuleCat.{w} Λ)) :
    -- The source of `singularHomologyπ` is named as the homology of `E` itself, its `simp` normal
    -- form (`TopPair.toSSetPair_obj_right`), so that this lemma is in `simp` normal form.
    LivesOverFundamentalClassRel R p hb
        (ConcreteCategory.hom (X := (TopCat.toSSet.obj (TopCat.of E)).homology R k)
          ((TopPair.ofSubset ((p ⁻¹' U)ᶜ : Set (TopCat.of E))).singularHomologyπ R k) α) ↔
      LivesOverFundamentalClass R p b α := by
  -- Restricting after the quotient map to `Hₖ(E, E ∖ p⁻¹(U))` is the quotient map to
  -- `Hₖ(E, E ∖ p⁻¹(b))`, which is the localization at the fibre.
  rw [livesOverFundamentalClassRel_iff, livesOverFundamentalClass_iff]
  exact Iff.of_eq (congrArg (· ≠ 0) (congrArg (fun φ ↦ ModuleCat.Hom.hom φ α)
    (singularHomologyπ_localHomologyRestriction R
      (preimage_mono (f := p) (singleton_subset_iff.2 hb)) k)))

/-- **Living over the fundamental class does not depend on the interior.** For `V ⊆ U` and
`b ∈ V`, the restriction of `α ∈ Hₖ(E, E ∖ p⁻¹(U))` to `Hₖ(E, E ∖ p⁻¹(V))` lives over the
fundamental class at `b` relative to `V` exactly when `α` does relative to `U`. -/
@[simp]
theorem livesOverFundamentalClassRel_localHomologyRestriction_iff (p : E → M) {U V : Set M}
    (hVU : V ⊆ U) {b : M} (hb : b ∈ V) {k : ℕ}
    (α : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)) :
    LivesOverFundamentalClassRel R p hb (localHomologyRestriction R (preimage_mono hVU) k α) ↔
      LivesOverFundamentalClassRel R p (hVU hb) α := by
  rw [livesOverFundamentalClassRel_iff, livesOverFundamentalClassRel_iff,
    localHomologyRestriction_comp_apply]

/-- **Classes living over the fundamental class pull back along maps over the base.** If
`σ : E → E'` satisfies `p' ∘ σ = p` and the image `σ_* α ∈ Hₖ(E', E' ∖ p'⁻¹(U))` lives over the
fundamental class at `b` for `p'`, then `α` lives over the fundamental class at `b` for `p`. -/
theorem LivesOverFundamentalClassRel.of_localHomologyMap (σ : C(E, E')) {p : E → M}
    {p' : E' → M} (h : p' ∘ σ = p) {U : Set M} {b : M} {hb : b ∈ U} {k : ℕ}
    {α : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)}
    (hα : LivesOverFundamentalClassRel R p' hb
      (localHomologyMap R σ (by rw [← preimage_comp, h]) k α)) :
    LivesOverFundamentalClassRel R p hb α := by
  intro h'
  apply hα
  have hb' : σ ⁻¹' (p' ⁻¹' {b}) ⊆ p ⁻¹' {b} := by rw [← preimage_comp, h]
  rw [← ConcreteCategory.comp_apply, localHomologyMap_comp_localHomologyRestriction,
    ← localHomologyRestriction_comp_localHomologyMap R σ
      (preimage_mono (singleton_subset_iff.2 hb)) hb', ConcreteCategory.comp_apply, h', map_zero]

/-- **Detection on the base.** For `p : E → X`, a class `α ∈ Hₖ(E, E ∖ p⁻¹(U))` lives over the
fundamental class at `b ∈ U` as soon as its image in `Hₖ(X, X ∖ U)` restricts to a nonzero class of
the local homology `Hₖ(X, X ∖ {b})`. -/
theorem LivesOverFundamentalClassRel.of_localHomologyRestriction_localHomologyMap_ne_zero
    {X : Type w} [TopologicalSpace X] (p : C(E, X)) {U : Set X} {b : X} (hb : b ∈ U) {k : ℕ}
    {α : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)}
    (hα : localHomologyRestriction R (singleton_subset_iff.2 hb) k
      (localHomologyMap R p subset_rfl k α) ≠ 0) :
    LivesOverFundamentalClassRel R p hb α :=
  -- This is the case `p' = id` of `of_localHomologyMap`: `hα` is the relative notion for the
  -- identity of `X`, since `id ⁻¹' s` is `s` by definition (`Set.preimage_id`).
  LivesOverFundamentalClassRel.of_localHomologyMap R p (p' := id) rfl hα

/-- **Classes living over the fundamental class push forward along maps over the base with a
left inverse over the base.** If `σ : E → E'` and `τ : E' → E` satisfy `τ ∘ σ = id`,
`p' ∘ σ = p` and `p ∘ τ = p'`, for instance a homeomorphism over `M` and its inverse, then
`σ_* α` lives over the fundamental class at `b` for `p'` exactly when `α` does for `p`. -/
theorem livesOverFundamentalClassRel_localHomologyMap_iff_of_comp_eq_id (σ : C(E, E'))
    (τ : C(E', E)) (hτ : τ.comp σ = ContinuousMap.id E) {p : E → M} {p' : E' → M}
    (h : p' ∘ σ = p) (h' : p ∘ τ = p') {U : Set M} {b : M} {hb : b ∈ U} {k : ℕ}
    {α : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)} :
    LivesOverFundamentalClassRel R p' hb
        (localHomologyMap R σ (by rw [← preimage_comp, h]) k α) ↔
      LivesOverFundamentalClassRel R p hb α := by
  refine ⟨fun hα ↦ hα.of_localHomologyMap R σ h, fun hα ↦ ?_⟩
  -- `τ_* σ_* α = α`, so `α` is the image of `σ_* α` under a map over `M`.
  have key : localHomologyMap R τ (by rw [← preimage_comp, h']) k
      (localHomologyMap R σ (by rw [← preimage_comp, h]) k α) = α := by
    rw [← ConcreteCategory.comp_apply, localHomologyMap_comp, localHomologyMap_eq_id R hτ,
      ModuleCat.id_apply]
  exact LivesOverFundamentalClassRel.of_localHomologyMap R τ h' (by rwa [key])

/-- **A fibre homotopy equivalence preserves and reflects living over the fundamental class.**
For a fibre homotopy equivalence `Φ` from `p : E → M` to `q : E' → M`, the image under `Φ` of a
class `α ∈ Hₖ(E, E ∖ p⁻¹(U))` lives over the fundamental class at `b` for `q` exactly when `α`
does for `p`. The homotopies are through maps over `M`, hence through maps of pairs. -/
theorem FiberHomotopyEquiv.livesOverFundamentalClassRel_localHomologyMap_iff [TopologicalSpace M]
    {p : C(E, M)} {q : C(E', M)} (Φ : FiberHomotopyEquiv p q) {U : Set M} {b : M} {hb : b ∈ U}
    {k : ℕ} {α : (localHomology R (p ⁻¹' U) k : ModuleCat.{w} Λ)} :
    LivesOverFundamentalClassRel R q hb
        (localHomologyMap R Φ.toFun
          (by rw [← preimage_comp, ← ContinuousMap.coe_comp, Φ.comp_toFun]) k α) ↔
      LivesOverFundamentalClassRel R p hb α := by
  refine ⟨fun hα ↦ hα.of_localHomologyMap R Φ.toFun (congrArg DFunLike.coe Φ.comp_toFun),
    fun hα ↦ ?_⟩
  -- The composite `Φ⁻¹ ∘ Φ` is homotopic to the identity through maps over `M`, which keep every
  -- point outside `p⁻¹(U)` outside it, so it acts trivially on `Hₖ(E, E ∖ p⁻¹(U))`.
  have hinv : Φ.invFun ⁻¹' (p ⁻¹' U) ⊆ q ⁻¹' U := by
    rw [← preimage_comp, ← ContinuousMap.coe_comp, Φ.comp_invFun]
  have key : localHomologyMap R Φ.invFun hinv k
      (localHomologyMap R Φ.toFun
        (by rw [← preimage_comp, ← ContinuousMap.coe_comp, Φ.comp_toFun]) k α) = α := by
    obtain ⟨H⟩ := Φ.left_inv
    rw [← ConcreteCategory.comp_apply, localHomologyMap_comp,
      localHomologyMap_eq_of_homotopy R H.toHomotopy (S := p ⁻¹' U) (T := p ⁻¹' U)
        (fun τ y hy hH ↦ hy (by rwa [mem_preimage, ← apply_homotopyWith H τ y]))
        _ fun _ hy ↦ hy]
    exact ConcreteCategory.congr_hom (localHomologyMap_eq_id R rfl _ k) α
  exact LivesOverFundamentalClassRel.of_localHomologyMap R Φ.invFun
    (congrArg DFunLike.coe Φ.comp_invFun) (key.symm ▸ hα)

end LivesOverRel

section FundamentalClass

variable {X M : Type w} [TopologicalSpace X] [TopologicalSpace M] {ι : M → X} [T1Space X]
  [T1Space M] {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V M] {n : ℕ} (hn : Module.finrank ℝ V = n) (hι : IsOpenEmbedding ι)
  {E : Type w} [TopologicalSpace E] (K : Type w) [Ring K] [Nontrivial K]

include hn hι in
/-- **A generator of the local homology lives over the fundamental class.** Let `ι : M → X` be an
open embedding of an `n`-manifold, the interior of `X`. With coefficients in a nontrivial ring `K`,
a class `γ ∈ Hₙ(X, X ∖ ι(M); K)` whose restriction to `ι x` generates the local homology lives
over the fundamental class at `ι x`, for the identity of `X`. No orientation is involved: with
coefficients in `ZMod 2`, this applies at every interior point to the mod `2` fundamental class of
`X` relative to its boundary (`TauCeti.existsUnique_span_localHomologyRestriction_range_eq_top`). -/
theorem livesOverFundamentalClassRel_id_of_span_localHomologyRestriction_eq_top (x : M)
    {γ : (localHomology (ModuleCat.of K K) (range ι) n : ModuleCat.{w} K)}
    (hγ : (K ∙ localHomologyRestriction (ModuleCat.of K K)
      (singleton_subset_iff.2 (mem_range_self x)) n γ) = ⊤) :
    LivesOverFundamentalClassRel (ModuleCat.of K K) (id : X → X) (mem_range_self x) γ := by
  intro h₀
  -- The local homology at `ι x` is a copy of `K`, so it has a nonzero element, which a generator
  -- equal to zero would kill.
  let e := ((localHomologyIsoOfIsOpenEmbedding (ModuleCat.of K K) hι x n).toLinearEquiv).symm.trans
    (localHomologySingletonLinearEquiv (ModuleCat.of K K) hn (LinearEquiv.refl K K) x)
  have h₁ :
      e.symm 1 ∈ (K ∙ (0 : (localHomology (ModuleCat.of K K) {ι x} n : ModuleCat.{w} K))) := by
    rw [← h₀, hγ]
    exact Submodule.mem_top
  rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at h₁
  exact one_ne_zero (e.symm.map_eq_zero_iff.1 h₁)

include hn hι in
/-- **Classes over a generator of the local homology live over the fundamental class.** Let
`ι : M → X` be an open embedding of an `n`-manifold, the interior of `X`, and let `p : E → X`.
With coefficients in a nontrivial ring `K`, a class `α ∈ Hₙ(E, E ∖ p⁻¹(ι(M)); K)` whose image in
`Hₙ(X, X ∖ ι(M); K)` restricts at `ι x` to a generator of the local homology lives over the
fundamental class at `ι x`. With coefficients in `ZMod 2`, this applies to every class whose image
is the mod `2` fundamental class of `X` relative to its boundary. -/
theorem livesOverFundamentalClassRel_of_span_localHomologyRestriction_eq_top (p : C(E, X))
    (x : M) {α : (localHomology (ModuleCat.of K K) (p ⁻¹' range ι) n : ModuleCat.{w} K)}
    (hα : (K ∙ localHomologyRestriction (ModuleCat.of K K)
      (singleton_subset_iff.2 (mem_range_self x)) n
        (localHomologyMap (ModuleCat.of K K) p subset_rfl n α)) = ⊤) :
    LivesOverFundamentalClassRel (ModuleCat.of K K) p (mem_range_self x) α :=
  LivesOverFundamentalClassRel.of_localHomologyRestriction_localHomologyMap_ne_zero _ p
    (mem_range_self x)
    (livesOverFundamentalClassRel_id_of_span_localHomologyRestriction_eq_top hn hι K x hα)

end FundamentalClass

namespace HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [ChartedSpace V M] {n : ℕ}
  (o : HomologicalOrientation M V n) (hn : Module.finrank ℝ V = n) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f) {E : Type} [TopologicalSpace E]

/-- **Classes over a nonzero multiple of the relative fundamental class.** Let `X` be a compact
manifold with collared boundary whose interior `ι : M → X` is oriented, and let `p : E → X`. If
the image of `α ∈ Hₙ(E, E ∖ p⁻¹(ι(M)); ℤ)` in `Hₙ(X, ∂X; ℤ)` is `d • [X, ∂X]` with `d ≠ 0`, then
`α` lives over the fundamental class at every interior point. -/
theorem livesOverFundamentalClassRel_of_localHomologyMap_eq_zsmul (p : C(E, X))
    {α : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) (p ⁻¹' range ι) n}
    {d : ℤ} (hα : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) p subset_rfl n α =
      d • o.fundamentalClassRel hn hι hιf hf) (hd : d ≠ 0) (x : M) :
    LivesOverFundamentalClassRel (ModuleCat.of ℤ (ULift.{0} ℤ)) p (mem_range_self x) α :=
  LivesOverFundamentalClassRel.of_localHomologyRestriction_localHomologyMap_ne_zero _ p
    (mem_range_self x) <| by
      rw [hα]
      exact
        (o.localHomologyRestriction_zsmul_fundamentalClassRel_eq_zero_iff hn hι hιf hf d x).not.2 hd

/-- **Multiples of the relative fundamental class.** For the identity of a compact manifold `X`
with collared boundary and oriented interior `ι : M → X`, the multiple `d • [X, ∂X]` lives over
the fundamental class at an interior point exactly when `d ≠ 0`. -/
@[simp]
theorem livesOverFundamentalClassRel_id_zsmul_fundamentalClassRel_iff (d : ℤ) (x : M) :
    LivesOverFundamentalClassRel (ModuleCat.of ℤ (ULift.{0} ℤ)) (id : X → X) (mem_range_self x)
      (d • o.fundamentalClassRel hn hι hιf hf) ↔ d ≠ 0 :=
  (o.localHomologyRestriction_zsmul_fundamentalClassRel_eq_zero_iff hn hι hιf hf d x).not

/-- The relative fundamental class `[X, ∂X]` lives over itself at every interior point. -/
@[simp]
theorem livesOverFundamentalClassRel_id_fundamentalClassRel (x : M) :
    LivesOverFundamentalClassRel (ModuleCat.of ℤ (ULift.{0} ℤ)) (id : X → X) (mem_range_self x)
      (o.fundamentalClassRel hn hι hιf hf) := by
  simpa using (o.livesOverFundamentalClassRel_id_zsmul_fundamentalClassRel_iff hn hι hιf hf 1 x).2
    one_ne_zero

end HomologicalOrientation

section Cross

variable {k : Type w} [CommRing k] (R S : ModuleCat.{w} k) {E Y M : Type w} [TopologicalSpace E]
  [TopologicalSpace Y]

/-- **Restricting a relative cross product to the fibre.** For `p : E → M` and a space `Y`, the
fibre of `p ∘ fst : E × Y → M` over `b` is `p⁻¹(b) × Y`. Restricting the relative cross product of
`α ∈ Hᵢ(E, E ∖ p⁻¹(U); R)` and `β ∈ Hⱼ(Y; S)` to this fibre gives the relative cross product of the
restriction of `α` to `p⁻¹(b)` with `β`. -/
theorem localHomologyRestriction_singularHomologyCrossRel_tmul (p : E → M) {U : Set M} {b : M}
    (hb : b ∈ U) {i j n : ℕ} (h : i + j = n)
    (α : (localHomology R (p ⁻¹' U) i : ModuleCat.{w} k))
    (β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)) :
    localHomologyRestriction (R ⊗ S) (preimage_mono (singleton_subset_iff.2 hb)) n
        ((TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' U)ᶜ R S i j n h).hom
          (α ⊗ₜ β)) =
      (TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' {b})ᶜ R S i j n h).hom
        (localHomologyRestriction R (preimage_mono (singleton_subset_iff.2 hb)) i α ⊗ₜ β) := by
  have hsub : p ⁻¹' {b} ⊆ p ⁻¹' U := preimage_mono (singleton_subset_iff.2 hb)
  have hnat := singularHomologyCrossRel_localHomologyMap_tmul R S (ContinuousMap.id E)
    (S' := p ⁻¹' U) (T := p ⁻¹' {b}) (fun _ hz ↦ hsub hz) h α β
  -- On the left, the map induced by the identity of `E` is the restriction; on the right,
  -- `id × id` is the identity of `E × Y`, so its map is the restriction along `p⁻¹(b) × Y`.
  have hA := ConcreteCategory.congr_hom ((localHomologyMap_congr (R ⊗ S)
    (show (ContinuousMap.id E).prodMap (ContinuousMap.id Y) = ContinuousMap.id (E × Y) from
      ContinuousMap.ext fun _ ↦ rfl) (S := Prod.fst ⁻¹' (p ⁻¹' U))
      (T := Prod.fst ⁻¹' (p ⁻¹' {b})) (fun _ hz ↦ hsub hz) n).trans
    (localHomologyMap_id (R ⊗ S) _ n))
    ((TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' U)ᶜ R S i j n h).hom
      (α ⊗ₜ β))
  have hB := ConcreteCategory.congr_hom
    (localHomologyMap_id R (S := p ⁻¹' U) (T := p ⁻¹' {b}) (fun _ hz ↦ hsub hz) i) α
  exact hA.symm.trans (hnat.symm.trans (congrArg (fun a ↦
    (TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' {b})ᶜ R S i j n h).hom
      (a ⊗ₜ β)) hB))

/-- If the relative cross product `α × β` lives over the fundamental class at `b` for
`p ∘ fst : E × Y → M`, then `α` lives over the fundamental class at `b` for `p`. -/
theorem LivesOverFundamentalClassRel.of_singularHomologyCrossRel {p : E → M} {U : Set M} {b : M}
    {hb : b ∈ U} {i j n : ℕ} (h : i + j = n)
    {α : (localHomology R (p ⁻¹' U) i : ModuleCat.{w} k)}
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)}
    (hαβ : LivesOverFundamentalClassRel (R ⊗ S) (p ∘ Prod.fst) hb
      ((TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' U)ᶜ R S i j n h).hom
        (α ⊗ₜ β))) :
    LivesOverFundamentalClassRel R p hb α := by
  intro hα
  -- `hαβ` restricts along `(p ∘ fst)⁻¹' {b}`, which is `fst⁻¹' (p⁻¹' {b})` by definition
  -- (`Set.preimage_comp`), the subset in `localHomologyRestriction_singularHomologyCrossRel_tmul`.
  refine hαβ ((localHomologyRestriction_singularHomologyCrossRel_tmul R S p hb h α β).trans ?_)
  rw [hα]
  -- The tensor product of `ModuleCat` is not syntactically `TensorProduct`, so `simp` does not
  -- apply `TensorProduct.zero_tmul` here.
  exact (congrArg _ (TensorProduct.zero_tmul _ _)).trans (map_zero _)

/-- If the relative cross product `α × β` lives over the fundamental class at `b` for
`p ∘ fst : E × Y → M`, then `β ≠ 0`. -/
theorem LivesOverFundamentalClassRel.right_ne_zero_of_singularHomologyCrossRel {p : E → M}
    {U : Set M} {b : M} {hb : b ∈ U} {i j n : ℕ} (h : i + j = n)
    {α : (localHomology R (p ⁻¹' U) i : ModuleCat.{w} k)}
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)}
    (hαβ : LivesOverFundamentalClassRel (R ⊗ S) (p ∘ Prod.fst) hb
      ((TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' U)ᶜ R S i j n h).hom
        (α ⊗ₜ β))) :
    β ≠ 0 := by
  rintro rfl
  -- As in `of_singularHomologyCrossRel`, `(p ∘ fst)⁻¹' {b}` is `fst⁻¹' (p⁻¹' {b})` by definition.
  exact hαβ ((localHomologyRestriction_singularHomologyCrossRel_tmul R S p hb h α 0).trans <|
    (congrArg _ (TensorProduct.tmul_zero _ _)).trans (map_zero _))

/-- **Relative cross products living over the fundamental class.** The relative cross product
`α × β ∈ Hₙ(E × Y, (E ∖ p⁻¹(U)) × Y; R ⊗ S)` lives over the fundamental class at `b` for
`p ∘ fst : E × Y → M` if and only if `α` lives over the fundamental class at `b` for `p` and
`β ≠ 0`, provided the relative cross product along the fibre is injective and the two homology
modules are projective over a ring without zero divisors. This holds for all coefficient modules
over a field, by the relative Künneth theorem (`TopCat.mono_singularHomologyCrossRel`).

This is not a `simp` lemma: the target of the relative cross product contains the preimage of a
complement, which `simp` rewrites with `Set.preimage_compl`, so no statement of it is in `simp`
normal form. -/
theorem livesOverFundamentalClassRel_singularHomologyCrossRel_iff [NoZeroDivisors k] {p : E → M}
    {U : Set M} {b : M} {hb : b ∈ U} {i j n : ℕ} (h : i + j = n)
    [Module.Projective k (localHomology R (p ⁻¹' {b}) i : ModuleCat.{w} k)]
    [Module.Projective k
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) j).obj S).obj (TopCat.of Y) :
        ModuleCat.{w} k)]
    [Mono (TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' {b})ᶜ R S i j n h)]
    {α : (localHomology R (p ⁻¹' U) i : ModuleCat.{w} k)}
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} k)} :
    LivesOverFundamentalClassRel (R ⊗ S) (p ∘ Prod.fst) hb
        ((TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' U)ᶜ R S i j n h).hom
          (α ⊗ₜ β)) ↔
      LivesOverFundamentalClassRel R p hb α ∧ β ≠ 0 := by
  refine ⟨fun hαβ ↦ ⟨hαβ.of_singularHomologyCrossRel R S h,
    hαβ.right_ne_zero_of_singularHomologyCrossRel R S h⟩, fun ⟨hα, hβ⟩ ↦ ?_⟩
  have hinj := (ModuleCat.mono_iff_injective
    (TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' {b})ᶜ R S i j n h)).1
      inferInstance
  -- As in `of_singularHomologyCrossRel`, `(p ∘ fst)⁻¹' {b}` is `fst⁻¹' (p⁻¹' {b})` by definition.
  exact fun h₀ ↦ (map_ne_zero_iff _ hinj).2 (tmul_ne_zero hα hβ)
    ((localHomologyRestriction_singularHomologyCrossRel_tmul R S p hb h α β).symm.trans h₀)

/-- Over a field, the relative cross product `α × β ∈ Hₙ(E × Y, (E ∖ p⁻¹(U)) × Y; R ⊗ S)` lives
over the fundamental class at `b` for `p ∘ fst : E × Y → M` if and only if `α` lives over the
fundamental class at `b` for `p` and `β ≠ 0`. -/
theorem livesOverFundamentalClassRel_singularHomologyCrossRel_iff_of_field {K : Type w} [Field K]
    (R S : ModuleCat.{w} K) {p : E → M} {U : Set M} {b : M} {hb : b ∈ U} {i j n : ℕ}
    (h : i + j = n) {α : (localHomology R (p ⁻¹' U) i : ModuleCat.{w} K)}
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology S j : ModuleCat.{w} K)} :
    LivesOverFundamentalClassRel (R ⊗ S) (p ∘ Prod.fst) hb
        ((TopCat.singularHomologyCrossRel (TopCat.of E) (TopCat.of Y) (p ⁻¹' U)ᶜ R S i j n h).hom
          (α ⊗ₜ β)) ↔
      LivesOverFundamentalClassRel R p hb α ∧ β ≠ 0 :=
  -- Over a field all chain modules are semisimple, so their cycles split off; the instance is
  -- passed explicitly since synthesizing it through the singular chain complexes times out.
  have := @TopCat.mono_singularHomologyCrossRel K _ (TopCat.of E) (TopCat.of Y) (p ⁻¹' {b})ᶜ R S
    (fun _ ↦ HomologicalComplex.isSplitMono_iCycles_of_isSemisimpleModule _ _)
    (fun _ ↦ HomologicalComplex.isSplitMono_iCycles_of_isSemisimpleModule _ _) i j n h
  livesOverFundamentalClassRel_singularHomologyCrossRel_iff R S h

end Cross

namespace HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [ChartedSpace V M] {n : ℕ}
  (o : HomologicalOrientation M V n) (hn : Module.finrank ℝ V = n) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f) {Y : Type} [TopologicalSpace Y]

/-- **The trivial fibration over a base with boundary.** Let `X` be a compact manifold with
collared boundary whose interior `ι : M → X` is oriented, and let `β ∈ Hₖ(Y; ℤ)`. The relative
cross product `[X, ∂X] × β ∈ Hₙ₊ₖ(X × Y, ∂X × Y; ℤ)` lives over the fundamental class of `X` at an
interior point, for the projection `X × Y → X`, exactly when `β ≠ 0`. -/
theorem livesOverFundamentalClassRel_singularHomologyCrossRel_fundamentalClassRel_iff (x : M)
    {k m : ℕ} (h : n + k = m)
    {β : ((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) k :
      ModuleCat.{0} ℤ)} :
    LivesOverFundamentalClassRel (ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ))
        ((id : X → X) ∘ Prod.fst) (mem_range_self x)
        ((TopCat.singularHomologyCrossRel (TopCat.of X) (TopCat.of Y) (range ι)ᶜ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) n k m h).hom
            (o.fundamentalClassRel hn hι hιf hf ⊗ₜ β)) ↔
      β ≠ 0 := by
  refine ⟨fun hβ ↦ hβ.right_ne_zero_of_singularHomologyCrossRel _ _ h, fun hβ h₀ ↦ ?_⟩
  -- Restricting to the fibre over `ι x` gives the relative cross product of the image of the local
  -- orientation at `x` with `β`.
  have e := localHomologyRestriction_singularHomologyCrossRel_tmul (ModuleCat.of ℤ (ULift.{0} ℤ))
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (id : X → X) (mem_range_self x) h
    (o.fundamentalClassRel hn hι hιf hf) β
  -- For `p = id`, the sets `id ⁻¹' s` in `e` and `e'` are `s` by definition (`Set.preimage_id`),
  -- and `(id ∘ fst)⁻¹' {ι x}` in `h₀` is `fst⁻¹' (id ⁻¹' {ι x})` (`Set.preimage_comp`), so `e`
  -- and `h₀` compose and `e'` is the restriction of `[X, ∂X]` to the local homology at `ι x`.
  have e' : localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
      (preimage_mono (f := (id : X → X)) (singleton_subset_iff.2 (mem_range_self x))) n
        (o.fundamentalClassRel hn hι hιf hf) =
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hι x n).hom (o x).val :=
    o.localHomologyRestriction_fundamentalClassRel hn hι hιf hf x
  refine o.singularHomologyCrossRel_localHomologyIsoOfIsOpenEmbedding_hom_ne_zero hn hι x h hβ ?_
  rw [← e']
  exact e.symm.trans h₀

end HomologicalOrientation

end TauCeti
