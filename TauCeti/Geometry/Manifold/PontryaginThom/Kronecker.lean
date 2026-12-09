/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.Geometry.Manifold.PontryaginThom.FundamentalClass

/-!
# Evaluating the class pulled back by a Pontryagin–Thom collapse

Let `τ : S × V → M` be a framed tube around `f : S → M` (`TauCeti.IsFramedTube`), with `S` compact
and `M` Hausdorff. Let `c : M → V⁺` be its collapse, `o` a class of `H_{p+1}(V, V ∖ 0)` and `u` a
class of `Hᵖ⁺¹(V⁺, V⁺ ∖ 0)`. If the image of a class `z ∈ H_{p+q+1}(M)` relative to the complement
of the core is the image under the tube of `o × x` for a class `x ∈ H_q(S)`, the convention "fibre
followed by core", then capping `z` with the class `c^* u` pulled back by the collapse gives
`⟨u, o⟩ • f_* x` (`TauCeti.IsFramedTube.singularCap_pontryaginThomCollapse`). This file reads the
same statement through the Kronecker pairing of `c^* u` with homology classes of `M`.

For a class `φ ∈ H^q(M)`,

`⟨c^* u, z ⌢ φ⟩ = (-1)^((p + 1) q) ⟨u, o⟩ ⟨φ, f_* x⟩`

(`TauCeti.IsFramedTube.singularKronecker_pontryaginThomCollapse_singularCap`): exchanging the two
classes of the pairing, `⟨c^* u, z ⌢ φ⟩ = (-1)^((p + 1) q) ⟨φ, z ⌢ c^* u⟩`
(`TopCat.singularCap_comp_singularKronecker_gradedComm`, from the cup–cap relation and graded
commutativity of the cup product), brings it to the cap formula.

When `S` is a compact manifold of dimension `q`, `V` has dimension `p + 1` and `o` generates
`H_{p+1}(V, V ∖ 0)`, the class `y` of the core in the orientation convention of Barraud, Damian,
Humilière and Oancea, "core followed by fibre" (their Remark 9.2.4), differs from `x` by the same
sign
(`TauCeti.IsFramedTube.shriek_eq_neg_one_pow_smul_of_singularHomologyToLocalHomology_eq`), and the
two signs cancel:

`⟨c^* u, z ⌢ φ⟩ = ⟨u, o⟩ ⟨φ, f_* y⟩`

(`singularKronecker_pontryaginThomCollapse_singularCap_of_singularHomologyToLocalHomology_eq`).
When capping with `z` is a bijection `D`, as capping with the fundamental class `[M]` of a closed
oriented manifold is (Poincaré duality), this evaluates `c^* u` on every class `w` of degree
`p + 1`: `⟨c^* u, w⟩ = ⟨u, o⟩ ⟨D⁻¹ w, f_* y⟩`
(`TauCeti.IsFramedTube.singularKronecker_pontryaginThomCollapse_of_bijective`). For `⟨u, o⟩ = 1`,
`z = [M]` and `y = [N]` this is `⟨c^* u, w⟩ = ⟨D_M⁻¹ w, i_*[N]⟩`, the cohomological reading of the
cap formula `[M] ⌢ c^* u = (-1)^((p + 1) q) i_*[N]`: the sign there is the one that graded
commutativity of the cup product removes.

## Main results

All in the namespace `TauCeti.IsFramedTube`:

* `singularKronecker_pontryaginThomCollapse_singularCap`:
  `⟨c^* u, z ⌢ φ⟩ = (-1)^((p + 1) q) ⟨u, o⟩ ⟨φ, f_* x⟩` for the class `x` of the convention
  "fibre followed by core".
* `singularKronecker_pontryaginThomCollapse_singularCap_of_singularHomologyToLocalHomology_eq`:
  `⟨c^* u, z ⌢ φ⟩ = ⟨u, o⟩ ⟨φ, f_* y⟩` for the class `y` of the convention "core followed by fibre".
* `singularKronecker_pontryaginThomCollapse_of_bijective`:
  `⟨c^* u, w⟩ = ⟨u, o⟩ ⟨D⁻¹ w, f_* y⟩` when capping with `z` is a bijection `D`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (the cup–cap relation `ψ(σ ⌢ φ) = (φ ⌣ ψ)(σ)` and Poincaré duality) and Section 3.2,
  Theorem 3.11 (graded commutativity).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Remarks 9.2.4 and 9.2.5.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Set
open Module (finrank)

universe w

namespace TauCeti

namespace IsFramedTube

variable {S M : Type w} [TopologicalSpace S] [TopologicalSpace M] {f : S → M} [CompactSpace S]
  [T2Space M] {k : Type w} [CommRing k] {L : ModuleCat.{w} k} {p q : ℕ}

section FibreFirst

variable {V : Type w} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V]
  [ContinuousAdd V] {τ : S × V → M} {R : ModuleCat.{w} k}

/-- **Evaluating the class pulled back by a Pontryagin–Thom collapse.** Let `τ : S × V → M` be a
framed tube around `f : S → M`, with compact `S` and Hausdorff `M`, `c : M → V⁺` its collapse, and
`u ∈ Hᵖ⁺¹(V⁺, V⁺ ∖ 0)`. Suppose that the image in `Hₚ₊q₊₁(M, M ∖ f(S))` of a class
`z ∈ Hₚ₊q₊₁(M)` is the image under the tube of the relative cross product `o × x` of
`o ∈ Hₚ₊₁(V, V ∖ 0)` and `x ∈ H_q(S)`, the convention "fibre followed by core". Then for every
class `φ ∈ H^q(M)`, evaluating `c^* u` on the cap product `z ⌢ φ` gives
`⟨c^* u, z ⌢ φ⟩ = (-1)^((p + 1) q) ⟨u, o⟩ ⟨φ, f_* x⟩`, where `⟨u, o⟩` is the Kronecker pairing of
the restriction of `u` to `(V, V ∖ 0)` with `o`. -/
theorem singularKronecker_pontryaginThomCollapse_singularCap (h : IsFramedTube f τ)
    (u : (onePointThomPair V).singularCohomology R k (𝟙_ (ModuleCat.{w} k)) (p + 1))
    (o : ((TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularHomology R (p + 1) :
      ModuleCat.{w} k))
    (x : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj L).obj (TopCat.of S))
    (z : ((singularHomologyFunctor (ModuleCat.{w} k) (p + q + 1)).obj (R ⊗ L)).obj (TopCat.of M))
    (hz : (TopPair.ofSubset (X := TopCat.of M) (range f)ᶜ).singularHomologyπ (R ⊗ L) (p + q + 1) z =
      TopPair.singularHomologyMap h.tubePairMap (R ⊗ L) (p + q + 1)
        (TopCat.singularHomologyCrossRel (TopCat.of V) (TopCat.of S) {(0 : V)}ᶜ R L (p + 1) q
          (p + q + 1) (by omega) (o ⊗ₜ x)))
    (φ : (TopCat.of M).singularCohomology L k (𝟙_ (ModuleCat.{w} k)) q) :
    ((TopCat.of M).singularKronecker k (p + 1)
        (TopCat.singularCohomologyMap (TopCat.ofHom (pontryaginThomCollapseMap h.isOpenEmbedding))
          (p + 1) ((onePointThomPair V).singularCohomologyπ R k (𝟙_ _) (p + 1) u))
        ((TopCat.of M).singularCap k (β_ R L).hom (λ_ R).hom q (p + 1) (p + q + 1) (by omega)
          φ z) : k) =
      (-1) ^ ((p + 1) * q) *
        ((TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularKronecker k (p + 1)
          (TopPair.singularCohomologyMap (onePointThomPairIncl V) (p + 1) u) o : k) *
        ((TopCat.of M).singularKronecker k q φ
          (((singularHomologyFunctor (ModuleCat.{w} k) q).obj L).map
            (TopCat.ofHom ⟨f, h.continuous⟩) x) : k) := by
  -- `⟨c^* u, z ⌢ φ⟩ = (-1)^((p + 1) q) ⟨φ, z ⌢ c^* u⟩`, to which the cap formula applies
  have hswap := ConcreteCategory.congr_hom
    ((TopCat.of M).singularCap_comp_singularKronecker_gradedComm k (Category.id_comp _)
      (p := p + 1) (q := q) (n := p + q + 1) (by omega) (by omega)
      (TopCat.singularCohomologyMap (TopCat.ofHom (pontryaginThomCollapseMap h.isOpenEmbedding))
        (p + 1) ((onePointThomPair V).singularCohomologyπ R k (𝟙_ _) (p + 1) u)) φ) z
  rw [ConcreteCategory.comp_apply] at hswap
  rw [hswap]
  simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply, ConcreteCategory.comp_apply]
  rw [h.singularCap_pontryaginThomCollapse u o x z hz, map_smul, smul_eq_mul, zsmul_eq_mul]
  push_cast
  ring

end FibreFirst

section CoreFirst

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] {τ : S × V → M} {E : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S] (L)

/-- **Evaluating the class pulled back by a Pontryagin–Thom collapse, in the orientation convention
"core followed by fibre".** Let `τ : S × V → M` be a framed tube around `f`, with `S` a compact
manifold of dimension `q`, `M` Hausdorff and `V` of dimension `p + 1`, let `c : M → V⁺` be its
collapse, `o` a generator of `H_{p+1}(V, V ∖ 0; k)` and `u ∈ Hᵖ⁺¹(V⁺, V⁺ ∖ 0; k)`. Let
`y ∈ H_q(S; L)` be related to `z ∈ H_{p+q+1}(M; k ⊗ L)` by the convention "core followed by fibre":
at every point `s` of `S`, the image of `z` in the local homology at `f s` is the image under the
tube of `y × o`. Then for every class `φ ∈ H^q(M)`,
`⟨c^* u, z ⌢ φ⟩ = ⟨u, o⟩ ⟨φ, f_* y⟩`, with no sign. -/
theorem singularKronecker_pontryaginThomCollapse_singularCap_of_singularHomologyToLocalHomology_eq
    (h : IsFramedTube f τ) (hr : finrank ℝ V = p + 1) (hS : finrank ℝ E = q)
    {o : (TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularHomology
      (C := ModuleCat.{w} k) (𝟙_ _) (p + 1)} (ho : Submodule.span k {o} = ⊤)
    (u : (onePointThomPair V).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))
      (p + 1))
    {z : ((singularHomologyFunctor (ModuleCat.{w} k) (p + q + 1)).obj
      (𝟙_ (ModuleCat.{w} k) ⊗ L)).obj (TopCat.of M)}
    {y : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj L).obj (TopCat.of S)}
    (hy : ∀ s : S, singularHomologyToLocalHomology (𝟙_ (ModuleCat.{w} k) ⊗ L) (f s) (p + q + 1) z =
      (h.localCross L s q (p + 1) (p + q + 1) (by omega)).hom
          (singularHomologyToLocalHomology L s q y ⊗ₜ o))
    (φ : (TopCat.of M).singularCohomology L k (𝟙_ (ModuleCat.{w} k)) q) :
    ((TopCat.of M).singularKronecker k (p + 1)
        (TopCat.singularCohomologyMap (TopCat.ofHom (pontryaginThomCollapseMap h.isOpenEmbedding))
          (p + 1) ((onePointThomPair V).singularCohomologyπ (𝟙_ (ModuleCat.{w} k)) k (𝟙_ _) (p + 1)
            u))
        ((TopCat.of M).singularCap k (β_ (𝟙_ (ModuleCat.{w} k)) L).hom
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom q (p + 1) (p + q + 1) (by omega) φ z) : k) =
      ((TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularKronecker k (p + 1)
          (TopPair.singularCohomologyMap (onePointThomPairIncl V) (p + 1) u) o : k) *
        ((TopCat.of M).singularKronecker k q φ
          (((singularHomologyFunctor (ModuleCat.{w} k) q).obj L).map
            (TopCat.ofHom ⟨f, h.continuous⟩) y) : k) := by
  -- In the convention "fibre followed by core" the class of the core is the shriek class, which
  -- is `(-1)^((p + 1) q) • y`; the two signs cancel.
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hr
  have hx := h.singularHomologyπ_eq_shriek L h.isClosed_range hr o ho q (p + q + 1) (by omega) z
  have hsq : (-1 : k) ^ ((p + 1) * q) * (-1) ^ ((p + 1) * q) = 1 := by
    rw [← mul_pow]
    simp
  rw [h.singularKronecker_pontryaginThomCollapse_singularCap u o _ z hx φ,
    h.shriek_eq_neg_one_pow_smul_of_singularHomologyToLocalHomology_eq L hr hS ho hy, map_smul,
    map_smul, smul_eq_mul]
  linear_combination
    ((TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularKronecker k (p + 1)
          (TopPair.singularCohomologyMap (onePointThomPairIncl V) (p + 1) u) o : k) *
      ((TopCat.of M).singularKronecker k q φ
          (((singularHomologyFunctor (ModuleCat.{w} k) q).obj L).map
            (TopCat.ofHom ⟨f, h.continuous⟩) y) : k) * hsq

/-- **The Pontryagin–Thom collapse through Poincaré duality.** In the setting of
`singularKronecker_pontryaginThomCollapse_singularCap_of_singularHomologyToLocalHomology_eq`,
suppose that capping with `z` is a bijection `D : H^q(M) → H_{p+1}(M; k)`, as capping with the
fundamental class of a closed oriented manifold is (Poincaré duality). Then for every class
`w ∈ H_{p+1}(M; k)`, `⟨c^* u, w⟩ = ⟨u, o⟩ ⟨D⁻¹ w, f_* y⟩`. For the fundamental classes `z = [M]`,
`y = [N]` and `⟨u, o⟩ = 1` this is `⟨c^* u, w⟩ = ⟨D_M⁻¹ w, i_*[N]⟩`. -/
theorem singularKronecker_pontryaginThomCollapse_of_bijective
    (h : IsFramedTube f τ) (hr : finrank ℝ V = p + 1) (hS : finrank ℝ E = q)
    {o : (TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularHomology
      (C := ModuleCat.{w} k) (𝟙_ _) (p + 1)} (ho : Submodule.span k {o} = ⊤)
    (u : (onePointThomPair V).singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))
      (p + 1))
    {z : ((singularHomologyFunctor (ModuleCat.{w} k) (p + q + 1)).obj
      (𝟙_ (ModuleCat.{w} k) ⊗ L)).obj (TopCat.of M)}
    {y : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj L).obj (TopCat.of S)}
    (hy : ∀ s : S, singularHomologyToLocalHomology (𝟙_ (ModuleCat.{w} k) ⊗ L) (f s) (p + q + 1) z =
      (h.localCross L s q (p + 1) (p + q + 1) (by omega)).hom
          (singularHomologyToLocalHomology L s q y ⊗ₜ o))
    (hD : Function.Bijective fun φ : (TopCat.of M).singularCohomology L k
        (𝟙_ (ModuleCat.{w} k)) q ↦
      (TopCat.of M).singularCap k (β_ (𝟙_ (ModuleCat.{w} k)) L).hom
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom q (p + 1) (p + q + 1) (by omega) φ z)
    (w : ((singularHomologyFunctor (ModuleCat.{w} k) (p + 1)).obj (𝟙_ (ModuleCat.{w} k))).obj
      (TopCat.of M)) :
    ((TopCat.of M).singularKronecker k (p + 1)
        (TopCat.singularCohomologyMap (TopCat.ofHom (pontryaginThomCollapseMap h.isOpenEmbedding))
          (p + 1) ((onePointThomPair V).singularCohomologyπ (𝟙_ (ModuleCat.{w} k)) k (𝟙_ _) (p + 1)
            u)) w : k) =
      ((TopPair.ofSubset (X := TopCat.of V) {(0 : V)}ᶜ).singularKronecker k (p + 1)
          (TopPair.singularCohomologyMap (onePointThomPairIncl V) (p + 1) u) o : k) *
        ((TopCat.of M).singularKronecker k q ((Equiv.ofBijective _ hD).symm w)
          (((singularHomologyFunctor (ModuleCat.{w} k) q).obj L).map
            (TopCat.ofHom ⟨f, h.continuous⟩) y) : k) := by
  conv_lhs => rw [← Equiv.ofBijective_apply_symm_apply _ hD w]
  exact h.singularKronecker_pontryaginThomCollapse_singularCap_of_singularHomologyToLocalHomology_eq
    L hr hS ho u hy _

end CoreFirst

end IsFramedTube

end TauCeti
