/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.Ring
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Infinite

/-!
# The cohomology ring of infinite complex projective space

The infinite complex projective space `CP∞` is the rank-one infinite Grassmannian
`TauCeti.infiniteGrassmannian ℂ 1`, the colimit in `TopCat` of the finite projective spaces along
the inclusions `CPⁿ ⊆ CPⁿ⁺¹`, with its final topology. Let `K` be a commutative ring. This file
computes the cohomology of `CP∞` with coefficients in `K` (Hatcher, Theorem 3.19): it vanishes in
odd degrees (`TauCeti.ComplexProjectiveSpace.Infinite.isZero_singularCohomology_of_odd`), and the
even cohomology ring `⨁ i, H²ⁱ(CP∞; K)` (`TopCat.evenSingularCohomologyGCommRing`) is a
polynomial ring on any generator `c` of `H²(CP∞; K)`:

`H*(CP∞; K) ≅ K[X]`,  `X ↦ c`

(`TauCeti.ComplexProjectiveSpace.Infinite.evenSingularCohomologyAlgEquiv`). With `K = ℤ` this is
`H*(CP∞; ℤ) = ℤ[h]` with `|h| = 2`, for either generator `h` of `H²(CP∞; ℤ) ≅ ℤ`. Since `CP∞`
classifies complex line bundles, this is the ring of their universal characteristic classes.

## The argument

The stage `CPᴺ → CP∞` (`TauCeti.ComplexProjectiveSpace.toInfiniteGrassmannian`) is
`(2N + 1)`-connected (`TauCeti.ComplexProjectiveSpace.isNConnected_toInfiniteGrassmannian`). So
restriction from `CP∞` to `CPᴺ` is an isomorphism on `Hᵐ` for `m ≤ 2N` and injective for
`m = 2N + 1`, with any coefficients
(`TauCeti.ComplexProjectiveSpace.isIso_singularCohomologyMap_toInfiniteGrassmannian`,
`TauCeti.ComplexProjectiveSpace.mono_singularCohomologyMap_toInfiniteGrassmannian`).
Restriction is a ring homomorphism, so it carries the cup power `cⁱ` to the cup power of the
restriction of `c`. To study `cⁱ`, restrict to `CPⁱ⁺¹`: there `c` restricts to a generator of `H²`,
and by the truncated polynomial ring `H*(CPⁱ⁺¹; K) ≅ K[X] / (X ^ (i + 2))`
(`TauCeti.ComplexProjectiveSpace.evenSingularCohomologyAlgEquiv`) its `i`-th power is a basis of
`H²ⁱ(CPⁱ⁺¹; K) ≅ K`. Hence `cⁱ` is a basis of `H²ⁱ(CP∞; K)`, for every `i`, and evaluation of
polynomials at `c` is bijective.

## Main results

* `TauCeti.ComplexProjectiveSpace.isIso_singularCohomologyMap_toInfiniteGrassmannian`,
  `TauCeti.ComplexProjectiveSpace.mono_singularCohomologyMap_toInfiniteGrassmannian`: restriction
  from `CP∞` to `CPᴺ` is an isomorphism up to degree `2N` and injective in degree `2N + 1`.
* `TauCeti.ComplexProjectiveSpace.Infinite.isZero_singularCohomology_of_odd`:
  `Hᵐ(CP∞; k, M) = 0` for odd `m`.
* `TauCeti.ComplexProjectiveSpace.Infinite.singularCohomologyEquivSelf`:
  `H²ⁱ(CP∞; k, M) ≃ M` for every `i`.
* `span_singularCohomologyMap_toInfiniteGrassmannian_eq_top_iff`, in the namespace
  `TauCeti.ComplexProjectiveSpace.Infinite`: a class generates `H²(CP∞; K)` exactly when its
  restriction to `CPᴺ`, `N ≥ 1`, generates `H²(CPᴺ; K)`.
* `TauCeti.ComplexProjectiveSpace.Infinite.span_singularCohomologyPow_eq_top`,
  `TauCeti.ComplexProjectiveSpace.Infinite.smul_left_injective_singularCohomologyPow`: for a
  generator `c` of `H²(CP∞; K)`, the cup power `cⁱ` is a basis of `H²ⁱ(CP∞; K)` for every `i`.
* `TauCeti.ComplexProjectiveSpace.Infinite.evenSingularCohomologyAlgEquiv`:
  `K[X] ≃ₐ[K] ⨁ i, H²ⁱ(CP∞; K)`, sending `X` to `c`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, Theorem 3.19, and Section 4.1, Corollary 4.12.
* J. Milnor and J. Stasheff, *Characteristic Classes*, §14 (the cohomology of `CP∞`).
* The argument is that of the real analogue
  `TauCeti.AlgebraicTopology.Cellular.RealProjective.Cohomology.Infinite` (`H*(RP∞; 𝔽₂) ≅ 𝔽₂[a]`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Polynomial
open scoped DirectSum

namespace TauCeti.ComplexProjectiveSpace

/-- **Restriction from `CP∞` to `CPᴺ` is an isomorphism on cohomology up to degree `2N`**: for every
coefficient ring `R`, every `R`-module `M` and every `m ≤ 2N`, the stage `CPᴺ → CP∞` induces an
isomorphism `Hᵐ(CP∞; M) → Hᵐ(CPᴺ; M)`. -/
theorem isIso_singularCohomologyMap_toInfiniteGrassmannian {N : ℕ} (R : Type) [Ring R]
    (k : Type*) [Ring k] [Linear k (ModuleCat.{0} R)] (M : ModuleCat.{0} R) {m : ℕ}
    (hm : m ≤ 2 * N) :
    IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (TopCat.ofHom (toInfiniteGrassmannian N)) m) :=
  (isNConnected_toInfiniteGrassmannian N).isIso_singularCohomologyMap R k M (by omega)

/-- **Restriction from `CP∞` to `CPᴺ` is injective on cohomology up to degree `2N + 1`**: for every
coefficient ring `R`, every `R`-module `M` and every `m ≤ 2N + 1`, the stage `CPᴺ → CP∞` induces a
monomorphism `Hᵐ(CP∞; M) → Hᵐ(CPᴺ; M)`. -/
theorem mono_singularCohomologyMap_toInfiniteGrassmannian {N : ℕ} (R : Type) [Ring R]
    (k : Type*) [Ring k] [Linear k (ModuleCat.{0} R)] (M : ModuleCat.{0} R) {m : ℕ}
    (hm : m ≤ 2 * N + 1) :
    Mono (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (TopCat.ofHom (toInfiniteGrassmannian N)) m) :=
  (isNConnected_toInfiniteGrassmannian N).mono_singularCohomologyMap R k M hm

namespace Infinite

/-! ### The additive cohomology of `CP∞` -/

section Additive

variable (k : Type) [CommRing k] (M : ModuleCat.{0} k)

/-- **The odd-degree cohomology of `CP∞` vanishes**: `Hᵐ(CP∞; k, M) = 0` for odd `m`, for every
commutative ring `k` and every `k`-module `M`, since restriction identifies it with
`Hᵐ(CPᵐ; k, M) = 0`. -/
theorem isZero_singularCohomology_of_odd {m : ℕ} (hm : Odd m) :
    IsZero ((TopCat.of (infiniteGrassmannian ℂ 1)).singularCohomology (ModuleCat.of k k) k M m) :=
  haveI := isIso_singularCohomologyMap_toInfiniteGrassmannian (N := m) (m := m) k k M (by omega)
  (ComplexProjectiveSpace.isZero_singularCohomology_of_odd (n := m) (ModuleCat.of k k) M hm).of_iso
    (asIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M)
      (TopCat.ofHom (toInfiniteGrassmannian m)) m))

/-- **The even-degree cohomology of `CP∞`.** For every `i`, `H²ⁱ(CP∞; k, M) ≃ₗ[k] M`: restrict to
`CPⁱ` (`TauCeti.ComplexProjectiveSpace.isIso_singularCohomologyMap_toInfiniteGrassmannian`) and
evaluate there (`TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf`). -/
def singularCohomologyEquivSelf (i : ℕ) :
    (TopCat.of (infiniteGrassmannian ℂ 1)).singularCohomology (ModuleCat.of k k) k M (2 * i) ≃ₗ[k]
      M :=
  haveI := isIso_singularCohomologyMap_toInfiniteGrassmannian (N := i) k k M le_rfl
  LinearEquiv.ofBijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := M)
      (TopCat.ofHom (toInfiniteGrassmannian i)) (2 * i)).hom
    (ConcreteCategory.bijective_of_isIso _) ≪≫ₗ
    ComplexProjectiveSpace.singularCohomologyEquivSelf k M le_rfl

/-- `TauCeti.ComplexProjectiveSpace.Infinite.singularCohomologyEquivSelf` restricts a class to
`CPⁱ` and evaluates it there. -/
@[simp]
theorem singularCohomologyEquivSelf_apply (i : ℕ)
    (x : (TopCat.of (infiniteGrassmannian ℂ 1)).singularCohomology (ModuleCat.of k k) k M
      (2 * i)) :
    singularCohomologyEquivSelf k M i x = ComplexProjectiveSpace.singularCohomologyEquivSelf k M
      le_rfl (TopCat.singularCohomologyMap (TopCat.ofHom (toInfiniteGrassmannian i)) (2 * i)
        x) := by
  simp only [singularCohomologyEquivSelf, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]

end Additive

/-! ### The cohomology ring of `CP∞` -/

variable {K : Type} [CommRing K]

local notation "H" K:max i:max => TopCat.singularCohomology (𝟙_ (ModuleCat K)) K
  (𝟙_ (ModuleCat K)) (TopCat.of (infiniteGrassmannian ℂ 1)) (2 * i)

/-- Restriction to `CPᴺ` as a linear isomorphism `H²ⁱ(CP∞; K) ≃ H²ⁱ(CPᴺ; K)`, for `i ≤ N`. -/
private def restrictLinearEquiv {N i : ℕ} (hi : i ≤ N) :
    H K i ≃ₗ[K] TopCat.singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K))
      (TopCat.of (ComplexProjectiveSpace N)) (2 * i) :=
  haveI := isIso_singularCohomologyMap_toInfiniteGrassmannian (N := N) (m := 2 * i) K K
    (𝟙_ (ModuleCat K)) (by omega)
  (asIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat K)) (k := K) (M := 𝟙_ (ModuleCat K))
    (TopCat.ofHom (toInfiniteGrassmannian N)) (2 * i))).toLinearEquiv

private theorem restrictLinearEquiv_apply {N i : ℕ} (hi : i ≤ N) (x : H K i) :
    restrictLinearEquiv hi x =
      TopCat.singularCohomologyMap (TopCat.ofHom (toInfiniteGrassmannian N)) (2 * i) x :=
  rfl

/-- **The generators of `H²(CP∞; K)` are detected on `CPᴺ`**: for `N ≥ 1`, a class generates
`H²(CP∞; K)` exactly when its restriction to `CPᴺ` generates `H²(CPᴺ; K)`. With `N = 1` and
`TauCeti.ComplexProjectiveSpace.span_singleton_eq_top_iff_isUnit`, a class is a generator exactly
when its evaluation on the generator of `H₂(CP¹; K)` is a unit. -/
theorem span_singularCohomologyMap_toInfiniteGrassmannian_eq_top_iff {N : ℕ} (hN : 1 ≤ N)
    {c : H K 1} :
    Submodule.span K {(TopCat.singularCohomologyMap (TopCat.ofHom (toInfiniteGrassmannian N))
      (2 * 1) c)} = ⊤ ↔ Submodule.span K {c} = ⊤ :=
  (restrictLinearEquiv (i := 1) hN).span_singleton_apply_eq_top_iff

/-- **`H²(CP∞; K)` is generated by a single class**, for instance by any class restricting to a
generator of `H²(CP¹; K)`. -/
theorem exists_span_singleton_eq_top : ∃ c : H K 1, Submodule.span K {c} = ⊤ := by
  obtain ⟨c, hc⟩ := ComplexProjectiveSpace.exists_span_singleton_eq_top (K := K) (n := 1) 1
  refine ⟨(restrictLinearEquiv (i := 1) le_rfl).symm c,
    (span_singularCohomologyMap_toInfiniteGrassmannian_eq_top_iff le_rfl).1 ?_⟩
  rwa [← restrictLinearEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Restriction to `CPⁱ⁺¹` carries the cup power `cⁱ` to the cup power of the restriction of `c`,
which generates `H²(CPⁱ⁺¹; K)` when `c` generates `H²(CP∞; K)`. -/
private theorem restrict_singularCohomologyPow {c : H K 1} (hc : Submodule.span K {c} = ⊤)
    (i : ℕ) :
    ∃ c' : TopCat.singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K))
        (TopCat.of (ComplexProjectiveSpace (i + 1))) (2 * 1),
      Submodule.span K {c'} = ⊤ ∧
      TopCat.singularCohomologyMap (TopCat.ofHom (toInfiniteGrassmannian (i + 1))) (2 * i)
        (TopCat.singularCohomologyPow c i (mul_comm i 2)) =
        TopCat.singularCohomologyPow c' i (mul_comm i 2) :=
  ⟨_, (span_singularCohomologyMap_toInfiniteGrassmannian_eq_top_iff (by omega)).2 hc,
    TopCat.singularCohomologyMap_singularCohomologyPow _ c i _⟩

/-- **The cup powers of a generator of `H²(CP∞; K)` span the even cohomology.** If `c` spans
`H²(CP∞; K)`, then the cup power `cⁱ` (`TopCat.singularCohomologyPow`) spans `H²ⁱ(CP∞; K)` for
every `i`. -/
theorem span_singularCohomologyPow_eq_top {c : H K 1} (hc : Submodule.span K {c} = ⊤) (i : ℕ) :
    Submodule.span K {TopCat.singularCohomologyPow c i (mul_comm i 2)} = ⊤ := by
  obtain ⟨c', hc', h⟩ := restrict_singularCohomologyPow hc i
  rw [← (restrictLinearEquiv (N := i + 1) (i := i) (by omega)).span_singleton_apply_eq_top_iff,
    restrictLinearEquiv_apply, h]
  exact ComplexProjectiveSpace.span_singularCohomologyPow_eq_top hc' i

/-- **The cup powers of a generator of `H²(CP∞; K)` are free.** If `c` spans `H²(CP∞; K)`, then
`r ↦ r • cⁱ` is injective for the cup power `cⁱ` (`TopCat.singularCohomologyPow`), for every `i`,
so `cⁱ` is a basis of `H²ⁱ(CP∞; K) ≅ K`. -/
theorem smul_left_injective_singularCohomologyPow {c : H K 1} (hc : Submodule.span K {c} = ⊤)
    (i : ℕ) :
    Function.Injective fun r : K ↦ r • TopCat.singularCohomologyPow c i (mul_comm i 2) := by
  obtain ⟨c', hc', h⟩ := restrict_singularCohomologyPow hc i
  intro r r' hr
  refine ComplexProjectiveSpace.smul_left_injective_singularCohomologyPow hc' (i := i)
    (by omega) ?_
  have := congrArg (restrictLinearEquiv (N := i + 1) (i := i) (by omega)) hr
  simpa only [map_smul, restrictLinearEquiv_apply, h] using this

/-- **The powers of a generator of `H²(CP∞; K)` span the even cohomology**, as classes of the even
cohomology ring: if `c` spans `H²(CP∞; K)`, then `cⁱ` spans `H²ⁱ(CP∞; K)` for every `i`. -/
theorem span_of_one_pow_apply_eq_top {c : H K 1} (hc : Submodule.span K {c} = ⊤) (i : ℕ) :
    Submodule.span K {(DirectSum.of (fun i ↦ (H K i : Type)) 1 c ^ i) i} = ⊤ := by
  have := span_singularCohomologyPow_eq_top hc i
  rwa [TopCat.singularCohomologyPow_eq_of_one_pow_apply] at this

/-- **The powers of a generator of `H²(CP∞; K)` are free**, as classes of the even cohomology ring:
if `c` spans `H²(CP∞; K)`, then `r ↦ r • cⁱ` is injective for every `i`. -/
theorem smul_left_injective_of_one_pow_apply {c : H K 1} (hc : Submodule.span K {c} = ⊤)
    (i : ℕ) :
    Function.Injective fun r : K ↦ r • (DirectSum.of (fun i ↦ (H K i : Type)) 1 c ^ i) i := by
  have := smul_left_injective_singularCohomologyPow hc i
  rwa [TopCat.singularCohomologyPow_eq_of_one_pow_apply] at this

/-- **The powers of a generator of `H²(CP∞; K)` are all nonzero**, over a nontrivial ring: unlike
on `CPⁿ`, no power of a generator vanishes. -/
theorem of_one_pow_ne_zero [Nontrivial K] {c : H K 1} (hc : Submodule.span K {c} = ⊤) (d : ℕ) :
    DirectSum.of (fun i ↦ (H K i : Type)) 1 c ^ d ≠ 0 := fun h ↦
  one_ne_zero (smul_left_injective_of_one_pow_apply hc d (by simp [h]))

/-- The polynomials in a generator `c` of `H²(CP∞; K)` exhaust the even cohomology ring. -/
theorem surjective_aeval_of_one {c : H K 1} (hc : Submodule.span K {c} = ⊤) :
    Function.Surjective (aeval (R := K) (DirectSum.of (fun i ↦ (H K i : Type)) 1 c)) :=
  DirectSum.surjective_aeval_of_one (span_of_one_pow_apply_eq_top hc)

/-- There are no relations among the powers of a generator `c` of `H²(CP∞; K)`: evaluation of
polynomials at `c` is injective. -/
theorem injective_aeval_of_one {c : H K 1} (hc : Submodule.span K {c} = ⊤) :
    Function.Injective (aeval (R := K) (DirectSum.of (fun i ↦ (H K i : Type)) 1 c)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext d
  rw [coeff_zero]
  exact DirectSum.coeff_eq_zero_of_aeval_of_one_eq_zero_of_injective hp
    (smul_left_injective_of_one_pow_apply hc d)

/-- **The cohomology ring of infinite complex projective space is a polynomial ring**
(Hatcher, Theorem 3.19): for a class `c` spanning `H²(CP∞; K)`, evaluating polynomials at `c` is
an isomorphism of `K`-algebras `K[X] ≃ ⨁ i, H²ⁱ(CP∞; K)`. With `K = ℤ` this is
`H*(CP∞; ℤ) = ℤ[c]`; the odd cohomology vanishes
(`TauCeti.ComplexProjectiveSpace.Infinite.isZero_singularCohomology_of_odd`). -/
def evenSingularCohomologyAlgEquiv {c : H K 1} (hc : Submodule.span K {c} = ⊤) :
    K[X] ≃ₐ[K] ⨁ i, (H K i : Type) :=
  AlgEquiv.ofBijective _ ⟨injective_aeval_of_one hc, surjective_aeval_of_one hc⟩

/-- The isomorphism `K[X] ≃ H*(CP∞; K)` evaluates a polynomial at `c`. -/
@[simp]
theorem evenSingularCohomologyAlgEquiv_apply {c : H K 1} (hc : Submodule.span K {c} = ⊤)
    (p : K[X]) :
    evenSingularCohomologyAlgEquiv hc p = aeval (DirectSum.of (fun i ↦ (H K i : Type)) 1 c) p :=
  (rfl)

end Infinite

end TauCeti.ComplexProjectiveSpace
