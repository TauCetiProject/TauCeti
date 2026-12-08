/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Pow
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.LineSphereBundle
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.Thom.Gysin
public import TauCeti.Topology.VectorBundle.Thom.Isomorphism

/-!
# The cohomology ring of complex projective space

Let `K` be a commutative ring. The cohomology of `CPⁿ` with coefficients in `K` is `K` in the
degrees `0, 2, …, 2n` and zero otherwise
(`TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf`,
`TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd`), so all of it lies in the even
cohomology ring `⨁ i, H²ⁱ(CPⁿ; K)` (`TopCat.evenSingularCohomologyGCommRing`), a commutative
`K`-algebra graded by `i`. This file computes its products: for every class `c` spanning
`H²(CPⁿ; K)` (one exists: `TauCeti.ComplexProjectiveSpace.exists_span_singleton_eq_top`), the cup
power `cⁱ` is a basis of `H²ⁱ(CPⁿ; K)` for `i ≤ n`
(`TauCeti.ComplexProjectiveSpace.span_of_one_pow_apply_eq_top`,
`TauCeti.ComplexProjectiveSpace.smul_left_injective_of_one_pow_apply`), and `cⁿ⁺¹ = 0`
(`TauCeti.ComplexProjectiveSpace.of_one_pow_eq_zero_of_lt`). So the
cohomology ring is a truncated polynomial ring (Hatcher, Theorem 3.12):

`H*(CPⁿ; K) ≅ K[X] / (X ^ (n + 1))`,  `X ↦ c`

(`TauCeti.ComplexProjectiveSpace.evenSingularCohomologyAlgEquiv`). With `K = ℤ` this is
`ℤ[c] / (cⁿ⁺¹)`; the finite models `BTₙ = (CPⁿ)^ι` of the classifying space of a torus are
products of these spaces.

## The argument

The products come from the **Gysin sequence** of the Hopf line `L = S²ⁿ⁺¹ ×_{U(1)} ℂ → CPⁿ`, a
complex line bundle whose unit sphere bundle is the Hopf sphere: `x ↦ [x, 1]` is a homeomorphism
`S²ⁿ⁺¹ ≃ S(L)` over the Hopf projection
(`TauCeti.ComplexProjectiveSpace.hopfLineSphereBundleHomeomorph`). The complex orientation of `L`
gives a Thom class `u` with coefficients in `K`
(`TauCeti.VectorBundleOrientation.exists_isThomClass`), whose Thom map is bijective because `CPⁿ`
is compact (`TauCeti.bijective_thomMap_of_compactSpace`). For its Euler class `e ∈ H²(CPⁿ; K)`
the Gysin sequence (`TauCeti.exact_singularCup_eulerClass_singularCohomologyMap_sphereBundleProj`)

`H²ⁱ(CPⁿ; K) ⟶ H²ⁱ⁺²(CPⁿ; K) ⟶ H²ⁱ⁺²(S²ⁿ⁺¹; K)`,  `a ↦ a ⌣ e`,

is exact, and the last group vanishes, since a sphere of odd dimension has no cohomology in
positive even degrees. So `a ↦ a ⌣ e` is onto `H²ⁱ⁺²(CPⁿ; K)` for every `i`. Starting from the
unit class, which spans `H⁰` of the path-connected space `CPⁿ`, every class of degree `2i` is a
multiple of `eⁱ`. In particular the Euler class of every Thom class of the Hopf line spans
`H²(CPⁿ; K)` (`TauCeti.ComplexProjectiveSpace.span_eulerClass_eq_top`). A class `c` spanning
`H²(CPⁿ; K)` is a multiple of `e` and conversely, so the powers of `c` span as well. Since
`H²ⁱ(CPⁿ; K) ≅ K` for `i ≤ n`, a spanning class there is a basis. Above the dimension the
cohomology vanishes, so `cⁿ⁺¹ = 0`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 3.12 (the cohomology ring of `CPⁿ`) and Section 4.D (the Gysin sequence).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §12 (the Gysin sequence).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module MonoidalCategory Polynomial
open scoped DirectSum

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- The unit sphere bundle of the Hopf line, a sphere of dimension `2n + 1`, has no cohomology in
positive even degrees. -/
private theorem isZero_singularCohomology_hopfLineSphereBundle (K : Type) [CommRing K]
    (M : ModuleCat.{0} K) {m : ℕ} (hm : Even m) (hm₀ : m ≠ 0) :
    IsZero (TopCat.singularCohomology (ModuleCat.of K K) K M
      (TopCat.of (sphereBundle ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ))) m) :=
  ContinuousMap.HomotopyEquiv.isZero_singularCohomology_of_sphere_of_ne K M
    (hopfLineSphereBundleHomeomorph n).symm.toHomotopyEquiv (n := 2 * n + 1)
    (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]; ring)
    hm₀ (by rintro rfl; exact Nat.not_even_two_mul_add_one n hm)

variable {K : Type} [CommRing K]

local notation "H" K:max n:max i:max => TopCat.singularCohomology (𝟙_ (ModuleCat K)) K
  (𝟙_ (ModuleCat K)) (TopCat.of (ComplexProjectiveSpace n)) (2 * i)

/-- **The Gysin step.** For a Thom class `u` of the Hopf line, its Euler class `e ∈ H²(CPⁿ; K)`
satisfies `H²ⁱ(CPⁿ; K) ⌣ e = H²⁽ⁱ⁺¹⁾(CPⁿ; K)` for every `i`. The class `e` is returned in the degree
`2 * 1` of the even cohomology ring, together with the transfer of spanning back to the Euler class
in its own degree `finrank ℝ ℂ`. -/
private theorem exists_forall_exists_of_mul_of_eulerClass
    {u : (thomPair ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ ℂ)}
    (hu : IsThomClass ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) u) :
    ∃ e : H K n 1, (∀ (i : ℕ) (y : H K n (i + 1)),
      ∃ a : H K n i, DirectSum.of (fun i ↦ (H K n i : Type)) i a * DirectSum.of _ 1 e =
        DirectSum.of _ (i + 1) y) ∧
      (Submodule.span K {e} = ⊤ → Submodule.span K {(eulerClass (ModuleCat.of K K) K
        (ModuleCat.of K K) ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (finrank ℝ ℂ) u)} =
          ⊤) := by
  -- Read the algebraic structure of the fibres through their normed structure, the form in which
  -- the Gysin sequence of the sphere bundle takes it.
  let _ (b : ComplexProjectiveSpace n) :
      AddCommGroup (AssociatedBundle Circle (MapFiber (mk n)) ℂ b) :=
    SeminormedAddCommGroup.toAddCommGroup
  let _ (b : ComplexProjectiveSpace n) :
      Module ℝ (AssociatedBundle Circle (MapFiber (mk n)) ℂ b) := NormedSpace.toModule
  -- Restate the claim for Thom classes read with these fibres.
  suffices key : ∀ u : (thomPair ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ ℂ),
      IsThomClass ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) u →
      ∃ e : H K n 1, (∀ (i : ℕ) (y : H K n (i + 1)),
        ∃ a : H K n i, DirectSum.of (fun i ↦ (H K n i : Type)) i a * DirectSum.of _ 1 e =
          DirectSum.of _ (i + 1) y) ∧
        (Submodule.span K {e} = ⊤ → Submodule.span K {(eulerClass (ModuleCat.of K K) K
          (ModuleCat.of K K) ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (finrank ℝ ℂ) u)} = ⊤)
    from key u hu
  clear hu u
  intro u hu
  -- In the Gysin sequence `H²ⁱ(CPⁿ) ⟶ H²ⁱ⁺²(CPⁿ) ⟶ H²ⁱ⁺²(S²ⁿ⁺¹)` of the sphere bundle, whose first
  -- map is `a ↦ a ⌣ e`, the last group vanishes.
  have hex := fun i (h : 2 * i + finrank ℝ ℂ = 2 * (i + 1)) ↦
    exact_singularCup_eulerClass_singularCohomologyMap_sphereBundleProj ℂ
      (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (𝟙_ (ModuleCat.{0} K))
      ContinuousFiberNorm.continuous_norm h u
      (bijective_thomMap_of_compactSpace _ (2 * i) (2 * (i + 1)) h hu).2
  generalize eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) ℂ
    (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (finrank ℝ ℂ) u = e at hex ⊢
  clear hu u
  -- Read `e`, of degree `finrank ℝ ℂ = 2`, as a class of the degree `2 * 1` of the summand of index
  -- one of the even cohomology ring.
  have hd : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  revert e hex
  generalize finrank ℝ ℂ = d at hd ⊢
  subst hd
  intro e hex
  refine ⟨e, fun i y ↦ ?_, id⟩
  have hZ := isZero_singularCohomology_hopfLineSphereBundle (n := n) K (𝟙_ (ModuleCat.{0} K))
    (m := 2 * (i + 1)) (even_two_mul _) (by omega)
  have := ModuleCat.isZero_iff_subsingleton.1 hZ
  obtain ⟨a, ha⟩ := (hex i (by omega) y).1 (Subsingleton.elim _ _)
  refine ⟨a, ?_⟩
  rw [TopCat.of_mul_of_evenSingularCohomology, ← ha, LinearMap.flip_apply, unitors_equal]

/-- If cupping with `e ∈ H²(CPⁿ; K)` maps `H²ⁱ(CPⁿ; K)` onto `H²⁽ⁱ⁺¹⁾(CPⁿ; K)` for every `i`, the
powers of `e` span every even degree. -/
private theorem span_of_one_pow_apply_eq_top_of_forall_exists {e : H K n 1} :
    (∀ (i : ℕ) (y : H K n (i + 1)),
      ∃ a : H K n i, DirectSum.of (fun i ↦ (H K n i : Type)) i a * DirectSum.of _ 1 e =
        DirectSum.of _ (i + 1) y) →
    ∀ i, Submodule.span K {(DirectSum.of (fun i ↦ (H K n i : Type)) 1 e ^ i) i} = ⊤ := by
  intro he i
  -- Every class of degree `2 i` is `r • eⁱ`, by induction on `i`.
  have key : ∀ i (y : H K n i), ∃ r : K,
      DirectSum.of (fun i ↦ (H K n i : Type)) i y = r • DirectSum.of _ 1 e ^ i := by
    intro i
    induction i with
    | zero =>
      intro y
      obtain ⟨x₀⟩ := (inferInstance : PathConnectedSpace (ComplexProjectiveSpace n)).nonempty
      have h0 := eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne x₀ y
      refine ⟨singularCohomologyZeroEval x₀ y, ?_⟩
      rw [pow_zero, TopCat.one_evenSingularCohomology, ← DirectSum.of_smul]
      exact congrArg (DirectSum.of (fun i ↦ (H K n i : Type)) 0) h0
    | succ i ih =>
      intro y
      obtain ⟨a, ha⟩ := he i y
      obtain ⟨r, hr⟩ := ih a
      refine ⟨r, ?_⟩
      rw [← ha, hr, pow_succ, smul_mul_assoc]
  refine eq_top_iff.2 fun y _ ↦ Submodule.mem_span_singleton.2 ?_
  obtain ⟨r, hr⟩ := key i y
  refine ⟨r, ?_⟩
  rw [← DirectSum.smul_apply, ← hr, DirectSum.of_eq_same]

/-- **The Euler class of the Hopf line spans `H²(CPⁿ; K)`**: for every Thom class `u` of the Hopf
line `S²ⁿ⁺¹ ×_{U(1)} ℂ → CPⁿ` with coefficients in `K`, its Euler class, of degree
`finrank ℝ ℂ = 2`, generates the cohomology of `CPⁿ` in that degree. -/
theorem span_eulerClass_eq_top
    {u : (thomPair ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ ℂ)}
    (hu : IsThomClass ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ) u) :
    Submodule.span K {(eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) ℂ
      (AssociatedBundle Circle (MapFiber (mk n)) ℂ) (finrank ℝ ℂ) u)} = ⊤ := by
  obtain ⟨e, he, hspan⟩ := exists_forall_exists_of_mul_of_eulerClass hu
  exact hspan (by simpa using span_of_one_pow_apply_eq_top_of_forall_exists he 1)

/-- Some class `e ∈ H²(CPⁿ; K)`, the Euler class of the Hopf line, has powers spanning every even
degree. -/
private theorem exists_forall_span_of_one_pow_apply_eq_top :
    ∃ e : H K n 1, ∀ i, Submodule.span K
      {(DirectSum.of (fun i ↦ (H K n i : Type)) 1 e ^ i) i} = ⊤ := by
  -- The complex orientation of the Hopf line gives it a Thom class.
  let _ (b : ComplexProjectiveSpace n) :
      AddCommGroup (AssociatedBundle Circle (MapFiber (mk n)) ℂ b) :=
    SeminormedAddCommGroup.toAddCommGroup
  let _ (b : ComplexProjectiveSpace n) :
      Module ℝ (AssociatedBundle Circle (MapFiber (mk n)) ℂ b) := NormedSpace.toModule
  let _ (b : ComplexProjectiveSpace n) :
      Module ℂ (AssociatedBundle Circle (MapFiber (mk n)) ℂ b) := NormedSpace.toModule
  obtain ⟨u, hu⟩ := VectorBundleOrientation.exists_isThomClass (F := ℂ)
    (E := AssociatedBundle Circle (MapFiber (mk n)) ℂ)
    (by simp [Complex.finrank_real_complex]) (VectorBundleOrientation.complex ℂ _) K
  obtain ⟨e, he, -⟩ := exists_forall_exists_of_mul_of_eulerClass hu
  exact ⟨e, span_of_one_pow_apply_eq_top_of_forall_exists he⟩

/-- **`H²(CPⁿ; K)` is generated by a single class.** -/
theorem exists_span_singleton_eq_top : ∃ c : H K n 1, Submodule.span K {c} = ⊤ := by
  obtain ⟨e, he⟩ := exists_forall_span_of_one_pow_apply_eq_top (n := n) (K := K)
  refine ⟨e, ?_⟩
  simpa using he 1

/-- **The powers of a generator of `H²(CPⁿ; K)` span the even cohomology.** If `c` spans
`H²(CPⁿ; K)`, then `cⁱ` spans `H²ⁱ(CPⁿ; K)` for every `i`. -/
theorem span_of_one_pow_apply_eq_top {c : H K n 1} (hc : Submodule.span K {c} = ⊤) (i : ℕ) :
    Submodule.span K {(DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ i) i} = ⊤ := by
  obtain ⟨e, he⟩ := exists_forall_span_of_one_pow_apply_eq_top (n := n) (K := K)
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (hc ▸ Submodule.mem_top : e ∈ _)
  refine eq_top_iff.2 ((he i).symm.le.trans (Submodule.span_singleton_le_iff_mem _ _ |>.2 ?_))
  rw [DirectSum.of_smul, _root_.smul_pow, DirectSum.smul_apply]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The cohomology `H²ⁱ(CPⁿ; K)` vanishes above the dimension, for `n < i`. -/
private theorem eq_zero_of_lt {i : ℕ} (hi : n < i) (y : H K n i) : y = 0 :=
  (ModuleCat.isZero_iff_subsingleton.1 (isZero_singularCohomology_of_lt (𝟙_ (ModuleCat K))
    (𝟙_ (ModuleCat K)) (by omega : 2 * n < 2 * i))).elim y 0

/-- **The powers of a class of `H²(CPⁿ; K)` vanish above the dimension**: `cᵈ = 0` in the even
cohomology ring for `n < d`, since `H²ᵈ(CPⁿ; K) = 0`. -/
theorem of_one_pow_eq_zero_of_lt (c : H K n 1) {d : ℕ} (hd : n < d) :
    DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ d = 0 := by
  rw [DirectSum.of_one_pow_eq_of_apply,
    eq_zero_of_lt hd ((DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ d) d), map_zero]

/-- **The powers of a generator of `H²(CPⁿ; K)` are free up to the dimension.** If `c` spans
`H²(CPⁿ; K)` and `i ≤ n`, then `r ↦ r • cⁱ` is injective, so `cⁱ` is a basis of
`H²ⁱ(CPⁿ; K) ≅ K`. -/
theorem smul_left_injective_of_one_pow_apply {c : H K n 1} (hc : Submodule.span K {c} = ⊤) {i : ℕ}
    (hi : i ≤ n) :
    Function.Injective fun r : K ↦ r • (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ i) i := by
  set x := (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ i) i
  let φ := singularCohomologyEquivSelf K (𝟙_ (ModuleCat K)) (n := n) hi
  -- `x` spans `H²ⁱ ≅ K`, so some `s` satisfies `s • φ x = 1`.
  obtain ⟨s, hs⟩ : ∃ s : K, s • φ x = 1 := by
    obtain ⟨y, hy⟩ := φ.surjective (1 : K)
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1
      ((span_of_one_pow_apply_eq_top hc i) ▸ Submodule.mem_top : y ∈ _)
    exact ⟨s, (φ.map_smul s x).symm.trans hy⟩
  intro r r' h
  have h' := congrArg (fun y ↦ s • φ y) h
  simp only [map_smul, smul_comm s, hs] at h'
  simpa using h'

/-- **The powers of a generator of `H²(CPⁿ; K)` vanish exactly above the dimension.** For a class
`c` spanning `H²(CPⁿ; K)`, over a nontrivial ring, `cᵈ = 0` in the even cohomology ring exactly
when `n < d`. -/
theorem of_one_pow_eq_zero_iff [Nontrivial K] {c : H K n 1} (hc : Submodule.span K {c} = ⊤)
    {d : ℕ} : DirectSum.of (fun i ↦ (H K n i : Type)) 1 c ^ d = 0 ↔ n < d := by
  refine ⟨fun h ↦ not_le.1 fun hd ↦ one_ne_zero (smul_left_injective_of_one_pow_apply hc hd ?_),
    of_one_pow_eq_zero_of_lt c⟩
  simp [h]

/-- The polynomials in a generator `c` of `H²(CPⁿ; K)` exhaust the even cohomology ring. -/
theorem surjective_aeval_of_one {c : H K n 1} (hc : Submodule.span K {c} = ⊤) :
    Function.Surjective (aeval (R := K) (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c)) :=
  DirectSum.surjective_aeval_of_one (span_of_one_pow_apply_eq_top hc)

/-- The relations among the powers of a generator `c` of `H²(CPⁿ; K)` are the multiples of
`cⁿ⁺¹ = 0`: the kernel of evaluation at `c` is generated by `X ^ (n + 1)`. -/
theorem ker_aeval_of_one {c : H K n 1} (hc : Submodule.span K {c} = ⊤) :
    RingHom.ker (aeval (R := K) (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c)) =
      Ideal.span {X ^ (n + 1)} :=
  DirectSum.ker_aeval_of_one (of_one_pow_eq_zero_of_lt c (Nat.lt_succ_self n)) fun _ ↦
    smul_left_injective_of_one_pow_apply hc

/-- **The cohomology ring of complex projective space is a truncated polynomial ring**: for a
class `c` spanning `H²(CPⁿ; K)`, evaluating polynomials at `c` is an isomorphism of `K`-algebras
`K[X] / (X ^ (n + 1)) ≃ ⨁ i, H²ⁱ(CPⁿ; K)`. -/
def evenSingularCohomologyAlgEquiv {c : H K n 1} (hc : Submodule.span K {c} = ⊤) :
    (K[X] ⧸ Ideal.span {(X : K[X]) ^ (n + 1)}) ≃ₐ[K] ⨁ i, (H K n i : Type) :=
  DirectSum.truncatedPolynomialAlgEquiv (surjective_aeval_of_one hc)
    (of_one_pow_eq_zero_of_lt c (Nat.lt_succ_self n)) fun _ ↦
      smul_left_injective_of_one_pow_apply hc

/-- The isomorphism `K[X] / (X ^ (n + 1)) ≃ H*(CPⁿ; K)` evaluates a polynomial at `c`. -/
@[simp]
theorem evenSingularCohomologyAlgEquiv_mk {c : H K n 1} (hc : Submodule.span K {c} = ⊤)
    (p : K[X]) :
    evenSingularCohomologyAlgEquiv hc (Ideal.Quotient.mk _ p) =
      aeval (DirectSum.of (fun i ↦ (H K n i : Type)) 1 c) p :=
  DirectSum.truncatedPolynomialAlgEquiv_mk ..

end TauCeti.ComplexProjectiveSpace
