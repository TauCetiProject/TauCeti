/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.Ring
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiniteCover
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
public import TauCeti.Topology.VectorBundle.Projectivization.Basic

/-!
# The Leray–Hirsch theorem for bundles with fibre `CPᴺ`

Let `K` be a commutative ring, let `p : E ⟶ B` be a map with fibre the complex projective space
`CPᴺ`, trivial over the members of a finite open cover of `B`, and let `c ∈ H²(E; K)` be a class
whose restriction to every fibre `p⁻¹(x)` spans `H²(p⁻¹(x); K) ≅ K`. Then every class of `E` is
uniquely a sum `∑_{i ≤ N} p^* b_i ⌣ cⁱ` with `b_i ∈ H^{n - 2i}(B; K)`: the Leray–Hirsch map of the
classes `1, c, …, cᴺ`, one class `cⁱ` in each degree `2 i ≤ 2 N`, is bijective in every degree
(`TopCat.lerayHirsch_singularCohomologyPow_bijective_of_trivializations_complexProjectiveSpace`).
So `H*(E; K)` is a free module over `H*(B; K)` on `1, c, …, cᴺ` (Hatcher, *Algebraic Topology*,
Theorem 4D.1, and *Vector Bundles and K-Theory*, §3.1).

This is the case of the general theorem `TopCat.lerayHirsch_bijective_of_trivializations` in which
the classes are the cup powers of a single class of degree two. Its fibre hypothesis holds by the
computation of the cohomology ring of `CPᴺ` with coefficients in `K`,
`H*(CPᴺ; K) = K[c] / (c^(N + 1))`
(`TauCeti.ComplexProjectiveSpace.evenSingularCohomologyAlgEquiv`). On the fibre over a point `x`
the powers of the restriction of `c` are the restrictions of the powers `cⁱ`, since pullback is a
ring homomorphism of cohomology rings (`TopCat.singularCohomologyMap_singularCohomologyPow`), and
they are the powers in the even cohomology ring
(`TopCat.singularCohomologyPow_eq_of_one_pow_apply`). For `i ≤ N` the power `cⁱ` of a generator
spans `H²ⁱ(CPᴺ; K) ≅ K` (`TauCeti.ComplexProjectiveSpace.span_of_one_pow_apply_eq_top`) and
`r ↦ r • cⁱ` is injective (`TauCeti.ComplexProjectiveSpace.smul_left_injective_of_one_pow_apply`),
so `cⁱ` is a basis; every other cohomology group of `CPᴺ` vanishes, in odd degrees and above `2 N`,
and is indexed by no class. The homology of `CPᴺ` is `K` in the degrees `0, 2, …, 2 N` and zero
otherwise, so it is finitely generated and projective
(`TauCeti.ComplexProjectiveSpace.finite_singularHomology`,
`TauCeti.ComplexProjectiveSpace.projective_singularHomology`), which are the finiteness hypotheses
of the general theorem; no Noetherian or field hypothesis on `K` is needed.

In particular the pullback `p^* : Hⁿ(B; K) → Hⁿ(E; K)` is injective, as the Leray–Hirsch map on the
summand of `c⁰ = 1`
(`TopCat.injective_singularCohomologyMap_of_trivializations_complexProjectiveSpace`).

For the complex projectivization `P(E)` (`TauCeti.ProjectiveBundle`) of a complex vector bundle `E`
of rank `N + 1` with Hermitian fibre metrics over a compact base, the fibres are `CPᴺ` and finitely
many trivializations cover, so both statements hold for every class `c ∈ H²(P(E); K)` restricting
to a generator on the fibres
(`TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyPow_bijective_complex`,
`TauCeti.ProjectiveBundle.injective_singularCohomologyMap_projHom_complex`). With `c` the first
Chern class of the tautological line bundle, this is the basis `1, c, …, cᴺ` of `H*(P(E); K)` over
`H*(B; K)` from which the Chern classes of `E` are read off (Hatcher, *Vector Bundles and
K-Theory*, §3.1); that class is not constructed here, and the theorems apply to any class
restricting to a generator on the fibres.

## Main results

* `TopCat.lerayHirsch_singularCohomologyPow_bijective_of_trivializations_complexProjectiveSpace`:
  the Leray–Hirsch theorem for a bundle with fibre `CPᴺ` and a finite trivializing cover, with the
  classes `1, c, …, cᴺ`.
* `TopCat.injective_singularCohomologyMap_of_trivializations_complexProjectiveSpace`: pullback to
  such a bundle is injective.
* `TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyPow_bijective_complex`,
  `TauCeti.ProjectiveBundle.injective_singularCohomologyMap_projHom_complex`: the same for the
  complex projectivization of a vector bundle over a compact base.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.D, Theorem 4D.1 (the Leray–Hirsch theorem), and Section 3.2, Theorem 3.12 (the
  cohomology ring of `CPⁿ`).
* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (Chern classes through the projective bundle).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory DirectSum Module

namespace TopCat

open TauCeti

variable {K : Type} [CommRing K] {N : ℕ}

/-- **The powers of a generator of `H²(CPᴺ; K)` are a basis of each cohomology group.** If `b`
spans `H²(CPᴺ; K)`, then in every degree `d` the powers `bⁱ` with `i ≤ N` and `2 i = d` (one class
if `d` is even and at most `2 N`, none otherwise) are linearly independent and span `Hᵈ(CPᴺ; K)`. -/
private theorem linearIndependent_singularCohomologyPow_and_top_le_span
    {b : (TopCat.of (ComplexProjectiveSpace N)).singularCohomology (𝟙_ (ModuleCat.{0} K)) K
      (𝟙_ (ModuleCat.{0} K)) 2}
    (hb : Submodule.span K {b} = ⊤) (d : ℕ) :
    LinearIndependent K (fun i : {i : ℕ // i ≤ N ∧ 2 * i = d} ↦
        singularCohomologyPow b i.val ((mul_comm _ _).trans i.property.2)) ∧
      ⊤ ≤ Submodule.span K (Set.range fun i : {i : ℕ // i ≤ N ∧ 2 * i = d} ↦
        singularCohomologyPow b i.val ((mul_comm _ _).trans i.property.2)) := by
  by_cases hd : ∃ i, i ≤ N ∧ 2 * i = d
  · obtain ⟨i, hiN, rfl⟩ := hd
    have : Subsingleton {j : ℕ // j ≤ N ∧ 2 * j = 2 * i} :=
      ⟨fun x y ↦ Subtype.ext (by have := x.property.2; have := y.property.2; omega)⟩
    have hpow := singularCohomologyPow_eq_of_one_pow_apply b i
    refine ⟨LinearIndependent.of_subsingleton' ⟨i, hiN, rfl⟩ fun r hr ↦ ?_, ?_⟩
    · refine ComplexProjectiveSpace.smul_left_injective_of_one_pow_apply hb hiN ?_
      simp only at hr ⊢
      rw [← hpow, hr, zero_smul]
    · rw [← ComplexProjectiveSpace.span_of_one_pow_apply_eq_top hb i, ← hpow]
      exact Submodule.span_mono (Set.singleton_subset_iff.2 ⟨⟨i, hiN, rfl⟩, rfl⟩)
  · -- No power lies in degree `d`, and `Hᵈ(CPᴺ; K)` vanishes: `d` is odd or above `2 N`.
    have : IsEmpty {i : ℕ // i ≤ N ∧ 2 * i = d} := ⟨fun i ↦ hd ⟨i.val, i.property⟩⟩
    have hZ : IsZero ((TopCat.of (ComplexProjectiveSpace N)).singularCohomology
        (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) d) := by
      rcases Nat.even_or_odd d with ⟨i, rfl⟩ | hodd
      · exact ComplexProjectiveSpace.isZero_singularCohomology_of_lt _ _
          (by have : N < i := Nat.lt_of_not_le fun h ↦ hd ⟨i, h, by omega⟩; omega)
      · exact ComplexProjectiveSpace.isZero_singularCohomology_of_odd _ _ hodd
    have := ModuleCat.subsingleton_of_isZero hZ
    exact ⟨linearIndependent_empty_type, fun y _ ↦ by
      rw [Subsingleton.elim y 0]
      exact Submodule.zero_mem _⟩

variable {E B : TopCat.{0}} {p : E ⟶ B}

/-- **The Leray–Hirsch theorem for a bundle with fibre `CPᴺ`.** Let `p : E ⟶ B` have finitely many
trivializations `t i`, `i ∈ s`, with model fibre `CPᴺ`, whose base sets cover `B`, and let
`c ∈ H²(E; K)` restrict on every fibre `p⁻¹(x)` to a class spanning `H²(p⁻¹(x); K)`. Then the
Leray–Hirsch map of the classes `1, c, …, cᴺ`, one class `cⁱ` in each degree `2 i ≤ 2 N`,
`⨁_{2 i + q = n, i ≤ N} H^q(B; K) ⟶ Hⁿ(E; K)`, `(b_i) ↦ ∑ p^* b_i ⌣ cⁱ`, is bijective in every
degree `n`. -/
theorem lerayHirsch_singularCohomologyPow_bijective_of_trivializations_complexProjectiveSpace
    {κ : Type*} (s : Finset κ)
    (t : κ → Bundle.Trivialization (TopCat.of (ComplexProjectiveSpace N)) p)
    (hcover : ⋃ i ∈ s, (t i).baseSet = Set.univ)
    (c : E.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) 2)
    (hc : ∀ x, Submodule.span K {TopCat.singularCohomologyMap (p.fiberι x) 2 c} = ⊤)
    (n : ℕ) :
    Function.Bijective (lerayHirsch p n fun d (i : {i : ℕ // i ≤ N ∧ 2 * i = d}) ↦
      singularCohomologyPow c i.val ((mul_comm _ _).trans i.property.2)) := by
  refine lerayHirsch_bijective_of_trivializations _ s t hcover n
    (fun d _ ↦ ?_) (fun i _ x hx d _ ↦ ?_) n le_rfl
  · have : Module.Finite K (𝟙_ (ModuleCat.{0} K)) := inferInstanceAs (Module.Finite K K)
    infer_instance
  -- On the fibre over `x`, the class `c` restricts to a generator `b` of `H²(CPᴺ; K)`, since the
  -- fibre inclusion of `t i` is the inclusion of `p⁻¹(x)` after a homeomorphism.
  set b : (TopCat.of (ComplexProjectiveSpace N)).singularCohomology (𝟙_ (ModuleCat.{0} K)) K
      (𝟙_ (ModuleCat.{0} K)) 2 :=
    TopCat.singularCohomologyMap ((t i).fiberInclusion hx) 2 c with hb_def
  have hb : Submodule.span K {b} = ⊤ := by
    rw [hb_def, Bundle.Trivialization.fiberInclusion_eq, TopCat.singularCohomologyMap_comp,
      ConcreteCategory.comp_apply, ← Set.image_singleton, Submodule.span_image, hc x,
      Submodule.map_top, LinearMap.range_eq_top]
    exact (ConcreteCategory.bijective_of_isIso _).2
  simp only [singularCohomologyMap_singularCohomologyPow, ← hb_def]
  exact linearIndependent_singularCohomologyPow_and_top_le_span hb d

/-- **Pullback along a bundle with fibre `CPᴺ` is injective.** Under the hypotheses of
`TopCat.lerayHirsch_singularCohomologyPow_bijective_of_trivializations_complexProjectiveSpace`, the
pullback `p^* : Hⁿ(B; K) → Hⁿ(E; K)` is injective in every degree: it is the Leray–Hirsch map on the
summand of the class `c⁰ = 1`
(`TopCat.injective_singularCohomologyMap_of_injective_lerayHirsch`). -/
theorem injective_singularCohomologyMap_of_trivializations_complexProjectiveSpace {κ : Type*}
    (s : Finset κ) (t : κ → Bundle.Trivialization (TopCat.of (ComplexProjectiveSpace N)) p)
    (hcover : ⋃ i ∈ s, (t i).baseSet = Set.univ)
    (c : E.singularCohomology (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) 2)
    (hc : ∀ x, Submodule.span K {TopCat.singularCohomologyMap (p.fiberι x) 2 c} = ⊤)
    (n : ℕ) :
    Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} K))
      (k := K) (M := 𝟙_ (ModuleCat.{0} K)) p n) :=
  injective_singularCohomologyMap_of_injective_lerayHirsch p n _ ⟨0, Nat.zero_le N, rfl⟩
    (singularCohomologyPow_zero c)
    (lerayHirsch_singularCohomologyPow_bijective_of_trivializations_complexProjectiveSpace
      s t hcover c hc n).1

end TopCat

namespace TauCeti.ProjectiveBundle

open Bundle
open scoped LinearAlgebra.Projectivization

variable {K : Type} [CommRing K]
  {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℂ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [hV : Fact (finrank ℂ V = finrank ℂ F)]

/-- Over a compact base, finitely many trivializations of the complex projectivization `P(E)`
cover, and for rank `N + 1` their model fibre `ℙ ℂ V` is `CPᴺ`, through a linear isomorphism
`ℂᴺ⁺¹ ≃ V`. -/
private theorem exists_trivializations_complexProjectiveSpace [CompactSpace B] {N : ℕ}
    (hN : finrank ℂ F = N + 1) :
    ∃ (s : Finset B) (t : B → Bundle.Trivialization (TopCat.of (ComplexProjectiveSpace N))
      (projHom ℂ F E V)), ⋃ b ∈ s, (t b).baseSet = Set.univ := by
  let h : ℙ ℂ V ≃ₜ ComplexProjectiveSpace N :=
    ((ComplexProjectiveSpace.homeomorphProjectivization N).trans
      (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℂ) (E := Fin (N + 1) → ℂ) (F := V)
        (by rw [Module.finrank_fin_fun, hV.out, hN])).mapProjectivization).symm
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun b : B ↦ (trivializationAt (ℙ ℂ V) (ProjectiveBundle ℂ F E V) b).baseSet)
    (fun b ↦ (trivializationAt (ℙ ℂ V) (ProjectiveBundle ℂ F E V) b).open_baseSet)
    (fun x _ ↦ Set.mem_iUnion.2 ⟨x, mem_baseSet_trivializationAt (ℙ ℂ V) _ x⟩)
  exact ⟨s,
    fun b ↦ (trivializationAt (ℙ ℂ V) (ProjectiveBundle ℂ F E V) b).transFiberHomeomorph h,
    Set.univ_subset_iff.1 hs⟩

/-- **The Leray–Hirsch theorem for the complex projectivization of a vector bundle.** Let `E` be a
complex vector bundle of rank `N + 1` with Hermitian fibre metrics over a compact base `B`, and
`P(E)` its projectivization, with projection `π`. If `c ∈ H²(P(E); K)` restricts on every fibre
`π⁻¹(x) ≅ CPᴺ` to a class spanning `H²(π⁻¹(x); K)`, then every class of `P(E)` is uniquely a sum
`∑_{i ≤ N} π^* b_i ⌣ cⁱ` with `b_i ∈ H^{n - 2i}(B; K)`: the Leray–Hirsch map of the classes
`1, c, …, cᴺ` is bijective in every degree `n`. -/
theorem lerayHirsch_singularCohomologyPow_bijective_complex [CompactSpace B] {N : ℕ}
    (hN : finrank ℂ F = N + 1)
    (c : (TopCat.of (TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V))).singularCohomology
      (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) 2)
    (hc : ∀ x, Submodule.span K
      {TopCat.singularCohomologyMap ((projHom ℂ F E V).fiberι x) 2 c} = ⊤)
    (n : ℕ) :
    Function.Bijective (TopCat.lerayHirsch (projHom ℂ F E V) n
      fun d (i : {i : ℕ // i ≤ N ∧ 2 * i = d}) ↦
        TopCat.singularCohomologyPow c i.val ((mul_comm _ _).trans i.property.2)) := by
  obtain ⟨s, t, hcover⟩ := exists_trivializations_complexProjectiveSpace (E := E) (V := V) hN
  exact TopCat.lerayHirsch_singularCohomologyPow_bijective_of_trivializations_complexProjectiveSpace
    s t hcover c hc n

/-- **Pullback to the complex projectivization is injective.** Under the hypotheses of
`TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyPow_bijective_complex`, the pullback
`π^* : Hⁿ(B; K) → Hⁿ(P(E); K)` along the projection of `P(E)` is injective in every degree. -/
theorem injective_singularCohomologyMap_projHom_complex [CompactSpace B] {N : ℕ}
    (hN : finrank ℂ F = N + 1)
    (c : (TopCat.of (TotalSpace (ℙ ℂ V) (ProjectiveBundle ℂ F E V))).singularCohomology
      (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) 2)
    (hc : ∀ x, Submodule.span K
      {TopCat.singularCohomologyMap ((projHom ℂ F E V).fiberι x) 2 c} = ⊤)
    (n : ℕ) :
    Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} K))
      (k := K) (M := 𝟙_ (ModuleCat.{0} K)) (projHom ℂ F E V) n) := by
  obtain ⟨s, t, hcover⟩ := exists_trivializations_complexProjectiveSpace (E := E) (V := V) hN
  exact TopCat.injective_singularCohomologyMap_of_trivializations_complexProjectiveSpace s t
    hcover c hc n

end TauCeti.ProjectiveBundle
