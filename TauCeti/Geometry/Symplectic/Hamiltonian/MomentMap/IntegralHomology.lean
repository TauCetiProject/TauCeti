/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CWModel.Cohomology
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Perfect

/-!
# The integral homology and cohomology of a Hamiltonian torus manifold with isolated fixed points

Let a compact Lie group `G` act smoothly by symplectomorphisms on a compact boundaryless manifold
`M` with a nondegenerate two-form `σ` and moment map `μ`, and suppose that every fixed point of the
action is isolated. For `ξ` in the Lie algebra such that the closure of `{exp (t ξ) | t ∈ ℝ}` is
the whole group, the component `μ^ξ = ⟨μ, ξ⟩` is a Morse function whose critical points are the
fixed points, all of even Morse index (`TauCeti.SmoothTwoForm.IsMomentMap.isMorse_of_eq_top`,
`TauCeti.SmoothTwoForm.IsMomentMap.even_manifoldMorseIndex`). By Milnor's CW model, `M` is
therefore homotopy equivalent to a finite CW complex with one cell of even dimension for each fixed
point, and since no two cells have dimensions differing by one, all cellular differentials vanish
(`TauCeti.IsMorse.nonempty_singularHomology_iso_sigma_of_even`). This file reads off the singular
homology of `M`, with arbitrary coefficients and in particular integrally, by specializing the
integral consequences of the lacunary principle for Morse functions in
`TauCeti/Geometry/Manifold/Morse/CWModel/Lacunary.lean` to `μ^ξ`:

* for coefficients `R` in any abelian category with coproducts, `Hₙ(M; R)` is the coproduct of
  one copy of `R` for each fixed point at which `μ^ξ` has Morse index `n`
  (`TauCeti.SmoothTwoForm.IsMomentMap.nonempty_singularHomology_iso_sigma`);
* the integral homology `Hₙ(M; ℤ)` is the free abelian group `ℤ^F` on the set `F` of these fixed
  points (`TauCeti.SmoothTwoForm.IsMomentMap.nonempty_singularHomology_int_linearEquiv_finsupp`),
  so its rank is the number of fixed points of index `n`
  (`TauCeti.SmoothTwoForm.IsMomentMap.finrank_singularHomology_int_eq_ncard`).

For a torus, that is a compact connected abelian Lie group, such `ξ` exist, and isolated fixed
points make the homology of `M` that of a space with only even cells:

* the homology vanishes in odd degrees, for every coefficient object
  (`TauCeti.SmoothTwoForm.IsMomentMap.isZero_singularHomology_of_odd`);
* the integral homology is a finitely generated free abelian group in every degree
  (`TauCeti.SmoothTwoForm.IsMomentMap.free_singularHomology_int`,
  `TauCeti.SmoothTwoForm.IsMomentMap.finite_singularHomology_int`);
* its rank is the Betti number over every division ring
  (`TauCeti.SmoothTwoForm.IsMomentMap.finrank_singularHomology_int_eq_bettiNumber`).

Since the integral homology is free in every degree, the universal coefficient theorem computes the
cohomology, through the integral cohomology results for Morse functions in
`TauCeti/Geometry/Manifold/Morse/CWModel/Cohomology.lean`:

* for every abelian group `A`, `Hⁿ(M; A)` is the group `A^F` of functions on the set `F` of fixed
  points at which `μ^ξ` has Morse index `n`
  (`TauCeti.SmoothTwoForm.IsMomentMap.nonempty_singularCohomology_int_linearEquiv_pi`), so the rank
  of `Hⁿ(M; ℤ)` is the number of these fixed points
  (`TauCeti.SmoothTwoForm.IsMomentMap.finrank_singularCohomology_int_eq_ncard`);
* for a torus, `Hⁿ(M; A)` vanishes in odd degrees
  (`TauCeti.SmoothTwoForm.IsMomentMap.isZero_singularCohomology_int_of_odd`), it is free when `A` is
  free and finitely generated when `A` is
  (`TauCeti.SmoothTwoForm.IsMomentMap.free_singularCohomology_int`,
  `TauCeti.SmoothTwoForm.IsMomentMap.finite_singularCohomology_int`), and the rank of `Hⁿ(M; ℤ)` is
  the Betti number over every division ring
  (`TauCeti.SmoothTwoForm.IsMomentMap.finrank_singularCohomology_int_eq_bettiNumber`).

The same holds over an arbitrary commutative ring `k` in the universe of `M`, with coefficients in
the monoidal unit of `k`-modules, the form used by the Leray–Hirsch theorem:

* `Hₙ(M; k)` is the free `k`-module on the fixed points of index `n`
  (`TauCeti.SmoothTwoForm.IsMomentMap.nonempty_singularHomology_linearEquiv_finsupp`), so it is
  free, finitely generated and projective
  (`TauCeti.SmoothTwoForm.IsMomentMap.free_singularHomology`,
  `TauCeti.SmoothTwoForm.IsMomentMap.finite_singularHomology`,
  `TauCeti.SmoothTwoForm.IsMomentMap.projective_singularHomology`);
* for every `k`-module `A`, `Hⁿ(M; k, A)` is the module `A^F` of functions on these fixed points
  (`TauCeti.SmoothTwoForm.IsMomentMap.nonempty_singularCohomology_linearEquiv_pi`), and it vanishes
  in odd degrees (`TauCeti.SmoothTwoForm.IsMomentMap.isZero_singularCohomology_of_odd_of_eq_top`,
  and `TauCeti.SmoothTwoForm.IsMomentMap.isZero_singularCohomology_of_odd` for a torus).

The integral coefficients are the integers lifted to the universe of `M`, as for the singular
homology of a space in an arbitrary universe. These conclusions use the isolation of the fixed
points: a trivial action on a symplectic two-torus has one fixed component, but `H₁` and `H¹` have
rank two.
Closedness of `σ` and equivariance of `μ` are not used.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, § 27.1 and Homework 21.
* F. C. Kirwan, *Cohomology of quotients in symplectic and algebraic geometry*, Mathematical Notes
  31, Princeton University Press, 1984, § 5.
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.5 (the CW model).
-/

public section

open AlgebraicTopology CategoryTheory Limits Module Set Topology
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ξ : GroupLieAlgebra I G}
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
  (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
    σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)

include h hσ hσG

/-- No two critical points of a moment map component have Morse indices differing by one: all of
them are even. -/
private theorem forall_manifoldMorseIndex_ne_add_one :
    ∀ x ∈ criticalPoints I' (fun y ↦ μ y ξ), ∀ y ∈ criticalPoints I' (fun y ↦ μ y ξ),
      manifoldMorseIndex I' (fun y ↦ μ y ξ) x ≠ manifoldMorseIndex I' (fun y ↦ μ y ξ) y + 1 :=
  forall_manifoldMorseIndex_ne_add_one_of_even fun _ hp ↦ h.even_manifoldMorseIndex hσ hσG hp

/-! ### Generic components -/

/-- **The homology of a Hamiltonian manifold with isolated fixed points.** For a compact Lie
group acting smoothly by symplectomorphisms of a compact manifold, with moment map `μ`, all of
whose fixed points are isolated, and for `ξ` such that the closure of `{exp (t ξ) | t ∈ ℝ}` is the
whole group, `Hₙ(M; R)` is the coproduct of one copy of `R` for each fixed point at which `μ^ξ` has
Morse index `n`, for coefficients `R` in any abelian category with coproducts. -/
theorem nonempty_singularHomology_iso_sigma (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (n : ℕ) :
    Nonempty (((singularHomologyFunctor A n).obj R).obj (TopCat.of M) ≅
      ∐ fun _ : ↥{p ∈ MulAction.fixedPoints G M |
        manifoldMorseIndex I' (fun y ↦ μ y ξ) p = n} ↦ R) := by
  rw [← h.criticalPoints_eq_fixedPoints_of_eq_top hσ hξ]
  exact (h.isMorse_of_eq_top hσ hξ hiso).nonempty_singularHomology_iso_sigma_of_even
    (fun _ hp ↦ h.even_manifoldMorseIndex hσ hσG hp) R n

/-- **Integral homology is free on the fixed points.** For a compact Lie group acting smoothly by
symplectomorphisms of a compact manifold, with moment map `μ`, all of whose fixed points are
isolated, and for `ξ` such that the closure of `{exp (t ξ) | t ∈ ℝ}` is the whole group, the
integral homology `Hₙ(M; ℤ)` is the free abelian group on the fixed points at which `μ^ξ` has Morse
index `n`. -/
theorem nonempty_singularHomology_int_linearEquiv_finsupp
    (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (n : ℕ) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) ≃ₗ[ℤ]
      (↥{p ∈ MulAction.fixedPoints G M | manifoldMorseIndex I' (fun y ↦ μ y ξ) p = n} →₀ ℤ)) := by
  rw [← h.criticalPoints_eq_fixedPoints_of_eq_top hσ hξ]
  exact (h.isMorse_of_eq_top hσ hξ hiso)
    |>.nonempty_singularHomology_int_linearEquiv_finsupp_of_forall_ne_add_one
    (h.forall_manifoldMorseIndex_ne_add_one hσ hσG) n

/-- **The rank of integral homology counts fixed points.** For a compact Lie group acting smoothly
by symplectomorphisms of a compact manifold, with moment map `μ`, all of whose fixed points are
isolated, and for `ξ` such that the closure of `{exp (t ξ) | t ∈ ℝ}` is the whole group, the rank
of `Hₙ(M; ℤ)` is the number of fixed points at which `μ^ξ` has Morse index `n`. -/
theorem finrank_singularHomology_int_eq_ncard (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (n : ℕ) :
    finrank ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) =
      {p ∈ MulAction.fixedPoints G M | manifoldMorseIndex I' (fun y ↦ μ y ξ) p = n}.ncard := by
  rw [← h.criticalPoints_eq_fixedPoints_of_eq_top hσ hξ]
  exact (h.isMorse_of_eq_top hσ hξ hiso).finrank_singularHomology_int_eq_ncard_of_forall_ne_add_one
    (h.forall_manifoldMorseIndex_ne_add_one hσ hσG) n

/-! ### Torus actions -/

section Torus

variable [IsMulCommutative G] [PreconnectedSpace G]

/-- **Odd homology vanishes.** For a torus acting smoothly by symplectomorphisms of a compact
manifold, with a moment map and isolated fixed points, the homology of the manifold vanishes in
odd degrees, for coefficients in any abelian category with coproducts. -/
theorem isZero_singularHomology_of_odd
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) {n : ℕ}
    (hn : Odd n) : IsZero (((singularHomologyFunctor A n).obj R).obj (TopCat.of M)) := by
  obtain ⟨ξ, hξ⟩ := (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).nonempty
  exact (h.isMorse_of_eq_top hσ hξ hiso).isZero_singularHomology_of_odd
    (fun _ hp ↦ h.even_manifoldMorseIndex hσ hσG hp) R hn

/-- **Integral homology is free.** For a torus acting smoothly by symplectomorphisms of a compact
manifold, with a moment map and isolated fixed points, the integral homology of the manifold is a
free abelian group in every degree. -/
theorem free_singularHomology_int
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (n : ℕ) :
    Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) := by
  obtain ⟨ξ, hξ⟩ := (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).nonempty
  exact (h.isMorse_of_eq_top hσ hξ hiso).free_singularHomology_int_of_forall_ne_add_one
    (h.forall_manifoldMorseIndex_ne_add_one hσ hσG) n

/-- **Integral homology is finitely generated.** For a torus acting smoothly by symplectomorphisms
of a compact manifold, with a moment map and isolated fixed points, the integral homology of the
manifold is finitely generated in every degree. -/
theorem finite_singularHomology_int
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (n : ℕ) :
    Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) := by
  obtain ⟨ξ, hξ⟩ := (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).nonempty
  exact (h.isMorse_of_eq_top hσ hξ hiso).finite_singularHomology_int_of_forall_ne_add_one
    (h.forall_manifoldMorseIndex_ne_add_one hσ hσG) n

/-- **Integral ranks are Betti numbers.** For a torus acting smoothly by symplectomorphisms of a
compact manifold, with a moment map and isolated fixed points, the rank of the integral homology in
each degree is the Betti number over every division ring `k`. -/
theorem finrank_singularHomology_int_eq_bettiNumber
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (k : Type u) [DivisionRing k] (n : ℕ) :
    finrank ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) = bettiNumber k M n := by
  obtain ⟨ξ, hξ⟩ := (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).nonempty
  rw [h.finrank_singularHomology_int_eq_ncard hσ hσG hξ hiso,
    h.bettiNumber_eq_ncard hσ hσG k hξ hiso]

end Torus

/-! ### Integral cohomology -/

section Cohomology

/-- **Cohomology is a product over the fixed points.** For a compact Lie group acting smoothly by
symplectomorphisms of a compact manifold, with moment map `μ`, all of whose fixed points are
isolated, and for `ξ` such that the closure of `{exp (t ξ) | t ∈ ℝ}` is the whole group, the
cohomology `Hⁿ(M; A)` with coefficients in an abelian group `A` is the group `A^F` of functions on
the set `F` of fixed points at which `μ^ξ` has Morse index `n`. -/
theorem nonempty_singularCohomology_int_linearEquiv_pi (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (A : Type u) [AddCommGroup A] (n : ℕ) :
    Nonempty ((TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
        (ModuleCat.of ℤ A) n ≃ₗ[ℤ]
      (↥{p ∈ MulAction.fixedPoints G M | manifoldMorseIndex I' (fun y ↦ μ y ξ) p = n} → A)) := by
  rw [← h.criticalPoints_eq_fixedPoints_of_eq_top hσ hξ]
  exact (h.isMorse_of_eq_top hσ hξ hiso)
    |>.nonempty_singularCohomology_int_linearEquiv_pi_of_forall_ne_add_one
    (h.forall_manifoldMorseIndex_ne_add_one hσ hσG) A n

/-- **The rank of integral cohomology counts fixed points.** For a compact Lie group acting
smoothly by symplectomorphisms of a compact manifold, with moment map `μ`, all of whose fixed points
are isolated, and for `ξ` such that the closure of `{exp (t ξ) | t ∈ ℝ}` is the whole group, the
rank of `Hⁿ(M; ℤ)` is the number of fixed points at which `μ^ξ` has Morse index `n`. -/
theorem finrank_singularCohomology_int_eq_ncard (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (n : ℕ) :
    finrank ℤ ((TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{u} ℤ)) n) =
      {p ∈ MulAction.fixedPoints G M | manifoldMorseIndex I' (fun y ↦ μ y ξ) p = n}.ncard := by
  rw [← h.criticalPoints_eq_fixedPoints_of_eq_top hσ hξ]
  exact (h.isMorse_of_eq_top hσ hξ hiso)
    |>.finrank_singularCohomology_int_eq_ncard_of_forall_ne_add_one
    (h.forall_manifoldMorseIndex_ne_add_one hσ hσG) n

section Torus

variable [IsMulCommutative G] [PreconnectedSpace G]

/-- **Odd cohomology vanishes.** For a torus acting smoothly by symplectomorphisms of a compact
manifold, with a moment map and isolated fixed points, the cohomology `Hⁿ(M; A)` vanishes in odd
degrees `n`, for every abelian group `A` of coefficients. -/
theorem isZero_singularCohomology_int_of_odd
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (A : Type u) [AddCommGroup A] {n : ℕ} (hn : Odd n) :
    IsZero ((TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ A) n) := by
  obtain ⟨ξ, hξ⟩ := (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).nonempty
  exact (h.isMorse_of_eq_top hσ hξ hiso).isZero_singularCohomology_int_of_odd
    (fun _ hp ↦ h.even_manifoldMorseIndex hσ hσG hp) A hn

/-- **Cohomology is free.** For a torus acting smoothly by symplectomorphisms of a compact manifold,
with a moment map and isolated fixed points, the cohomology `Hⁿ(M; A)` is a free abelian group in
every degree when `A` is free; in particular the integral cohomology is free. -/
theorem free_singularCohomology_int
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (A : Type u) [AddCommGroup A] [Module.Free ℤ A] (n : ℕ) :
    Module.Free ℤ ((TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ A) n) := by
  obtain ⟨ξ, hξ⟩ := (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).nonempty
  exact (h.isMorse_of_eq_top hσ hξ hiso).free_singularCohomology_int_of_forall_ne_add_one
    (h.forall_manifoldMorseIndex_ne_add_one hσ hσG) A n

/-- **Cohomology is finitely generated.** For a torus acting smoothly by symplectomorphisms of a
compact manifold, with a moment map and isolated fixed points, the cohomology `Hⁿ(M; A)` is a
finitely generated abelian group in every degree when `A` is finitely generated. -/
theorem finite_singularCohomology_int
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (A : Type u) [AddCommGroup A] [Module.Finite ℤ A] (n : ℕ) :
    Module.Finite ℤ ((TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ A) n) := by
  obtain ⟨ξ, hξ⟩ := (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).nonempty
  exact (h.isMorse_of_eq_top hσ hξ hiso).finite_singularCohomology_int_of_forall_ne_add_one
    (h.forall_manifoldMorseIndex_ne_add_one hσ hσG) A n

/-- **Integral cohomology ranks are Betti numbers.** For a torus acting smoothly by
symplectomorphisms of a compact manifold, with a moment map and isolated fixed points, the rank of
the integral cohomology in each degree is the Betti number over every division ring `k`. -/
theorem finrank_singularCohomology_int_eq_bettiNumber
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (k : Type u) [DivisionRing k] (n : ℕ) :
    finrank ℤ ((TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ)) n) = bettiNumber k M n := by
  obtain ⟨ξ, hξ⟩ := (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).nonempty
  rw [h.finrank_singularCohomology_int_eq_ncard hσ hσG hξ hiso,
    h.bettiNumber_eq_ncard hσ hσG k hξ hiso]

end Torus

end Cohomology

/-! ### Homology and cohomology over a commutative ring -/

section CommRing

open MonoidalCategory

variable {k : Type u} [CommRing k]

variable (k) in
/-- **Homology is free on the fixed points.** For a compact Lie group acting smoothly by
symplectomorphisms of a compact manifold, with moment map `μ`, all of whose fixed points are
isolated, and for `ξ` such that the closure of `{exp (t ξ) | t ∈ ℝ}` is the whole group, the
homology `Hₙ(M; k)` over a commutative ring `k` is the free `k`-module on the fixed points at which
`μ^ξ` has Morse index `n`. -/
theorem nonempty_singularHomology_linearEquiv_finsupp (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (n : ℕ) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ (ModuleCat.{u} k))).obj
        (TopCat.of M) ≃ₗ[k]
      (↥{p ∈ MulAction.fixedPoints G M | manifoldMorseIndex I' (fun y ↦ μ y ξ) p = n} →₀ k)) := by
  obtain ⟨e⟩ := h.nonempty_singularHomology_iso_sigma hσ hσG hξ hiso (𝟙_ (ModuleCat.{u} k)) n
  exact ⟨e.toLinearEquiv ≪≫ₗ ModuleCat.coprodLinearEquivFinsupp _ _⟩

variable (k) in
/-- **Homology is free.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsMomentMap.nonempty_singularHomology_linearEquiv_finsupp`, the homology
`Hₙ(M; k)` is a free `k`-module in every degree. -/
theorem free_singularHomology (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (n : ℕ) :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj
      (𝟙_ (ModuleCat.{u} k))).obj (TopCat.of M)) :=
  .of_equiv (h.nonempty_singularHomology_linearEquiv_finsupp hσ hσG k hξ hiso n).some.symm

variable (k) in
/-- **Homology is finitely generated.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsMomentMap.nonempty_singularHomology_linearEquiv_finsupp`, the homology
`Hₙ(M; k)` is a finitely generated `k`-module in every degree, there being finitely many fixed
points of each index. -/
theorem finite_singularHomology (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (n : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj
      (𝟙_ (ModuleCat.{u} k))).obj (TopCat.of M)) := by
  have := h.finite_fixedPoints_manifoldMorseIndex_eq hσ hξ hiso n
  exact .equiv (h.nonempty_singularHomology_linearEquiv_finsupp hσ hσG k hξ hiso n).some.symm

variable (k) in
/-- **Homology is projective.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsMomentMap.nonempty_singularHomology_linearEquiv_finsupp`, the homology
`Hₙ(M; k)` is a projective `k`-module in every degree, being free
(`TauCeti.SmoothTwoForm.IsMomentMap.free_singularHomology`). -/
theorem projective_singularHomology (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (n : ℕ) :
    Projective (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ (ModuleCat.{u} k))).obj
      (TopCat.of M)) := by
  have := h.free_singularHomology hσ hσG k hξ hiso n
  infer_instance

/-- **Cohomology is a product over the fixed points.** For a compact Lie group acting smoothly by
symplectomorphisms of a compact manifold, with moment map `μ`, all of whose fixed points are
isolated, and for `ξ` such that the closure of `{exp (t ξ) | t ∈ ℝ}` is the whole group, the
cohomology `Hⁿ(M; k, A)` over a commutative ring `k`, with coefficients in a `k`-module `A`, is the
module `A^F` of functions on the set `F` of fixed points at which `μ^ξ` has Morse index `n`. -/
theorem nonempty_singularCohomology_linearEquiv_pi (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (A : ModuleCat.{u} k) (n : ℕ) :
    Nonempty ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{u} k)) k A n ≃ₗ[k]
      (↥{p ∈ MulAction.fixedPoints G M | manifoldMorseIndex I' (fun y ↦ μ y ξ) p = n} → A)) := by
  have := h.projective_singularHomology hσ hσG k hξ hiso
  obtain ⟨e⟩ := h.nonempty_singularHomology_linearEquiv_finsupp hσ hσG k hξ hiso n
  exact ⟨(TopCat.of M).singularKroneckerLinearEquivOfProjectiveHomology _ A n ≪≫ₗ
    e.arrowCongr (LinearEquiv.refl k A) ≪≫ₗ (Finsupp.llift A k k _).symm⟩

/-- **Odd cohomology vanishes.** For a compact Lie group acting smoothly by symplectomorphisms of a
compact manifold, with moment map `μ`, all of whose fixed points are isolated, and for `ξ` such
that the closure of `{exp (t ξ) | t ∈ ℝ}` is the whole group, the cohomology `Hⁿ(M; k, A)`
vanishes in odd degrees `n`, over every commutative ring `k` and for every `k`-module `A`: all
fixed points have even index. -/
theorem isZero_singularCohomology_of_odd_of_eq_top
    (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (A : ModuleCat.{u} k) {n : ℕ} (hn : Odd n) :
    IsZero ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{u} k)) k A n) :=
  TopCat.isZero_singularCohomology_of_projective_homology_lt _ _
    (fun j _ ↦ h.projective_singularHomology hσ hσG k hξ hiso j)
    ((h.isMorse_of_eq_top hσ hξ hiso).isZero_singularHomology_of_odd
      (fun _ hp ↦ h.even_manifoldMorseIndex hσ hσG hp) _ hn)

/-- **Odd cohomology of a torus manifold vanishes.** For a torus acting smoothly by
symplectomorphisms of a compact manifold, with a moment map and isolated fixed points, the
cohomology `Hⁿ(M; k, A)` vanishes in odd degrees `n`, over every commutative ring `k` and for every
`k`-module `A`. -/
theorem isZero_singularCohomology_of_odd [IsMulCommutative G] [PreconnectedSpace G]
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (A : ModuleCat.{u} k) {n : ℕ} (hn : Odd n) :
    IsZero ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{u} k)) k A n) := by
  obtain ⟨ξ, hξ⟩ := (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).nonempty
  exact h.isZero_singularCohomology_of_odd_of_eq_top hσ hσG hξ hiso A hn

end CommRing

end TauCeti.SmoothTwoForm.IsMomentMap
