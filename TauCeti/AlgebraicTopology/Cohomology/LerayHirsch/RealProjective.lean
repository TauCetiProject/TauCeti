/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Cohomology.Ring
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiniteCover
public import TauCeti.Topology.VectorBundle.Projectivization.Basic

/-!
# The Leray–Hirsch theorem for bundles with fibre `RPᴺ`

Let `p : E ⟶ B` be a map with fibre the real projective space `RPᴺ`, trivial over the members of
a finite open cover of `B`, and let `a ∈ H¹(E; 𝔽₂)` be a class whose restriction to every fibre
`p⁻¹(x)` spans `H¹(p⁻¹(x); 𝔽₂)`; for `N ≥ 1` this group is `𝔽₂`, and the condition says that the
restriction is the nonzero class. Then every class of `E` is uniquely a sum
`∑_{d ≤ N} p^* b_d ⌣ aᵈ` with `b_d ∈ H^{n - d}(B; 𝔽₂)`: the Leray–Hirsch map of the classes
`1, a, …, aᴺ` is bijective in every degree
(`TopCat.lerayHirsch_singularCohomologyOnePow_bijective_of_trivializations`). So `H*(E; 𝔽₂)` is a
free module over `H*(B; 𝔽₂)` on `1, a, …, aᴺ` (Hatcher, *Vector Bundles and K-Theory*, §3.1, and
*Algebraic Topology*, Theorem 4D.1).

This is the case of the general theorem `TopCat.lerayHirsch_bijective_of_trivializations` in which
the classes are the cup powers of a single class of degree one. Its fibre hypothesis holds by the
computation of the mod `2` cohomology ring of `RPᴺ`,
`H*(RPᴺ; 𝔽₂) = 𝔽₂[a] / (a^(N + 1))` (`TauCeti.RealProjectiveSpace.singularCohomologyAlgEquiv`):
on the fibre over a point `x`, the powers of the restriction of `a` are the restrictions of the
powers `aᵈ`, since pullback is a ring homomorphism of cohomology rings
(`TopCat.singularCohomologyMap_singularCohomologyOnePow`), and they are nonzero, hence span the
one-dimensional groups `Hᵈ(RPᴺ; 𝔽₂)`, for `d ≤ N`
(`TauCeti.RealProjectiveSpace.span_singularCohomologyOnePow_eq_top`), while these groups vanish for
`d > N`. The homology of `RPᴺ` is finite-dimensional in every degree, since `RPᴺ` is a finite CW
complex, which is the finiteness hypothesis of the general theorem.

In particular the pullback `p^* : Hⁿ(B; 𝔽₂) → Hⁿ(E; 𝔽₂)` is injective, as the Leray–Hirsch map on
the summand of `a⁰ = 1`
(`TopCat.injective_singularCohomologyMap_of_trivializations_realProjectiveSpace`).

For the real projectivization `P(E)` (`TauCeti.ProjectiveBundle`) of a vector bundle `E` of rank
`N + 1` with fibre inner products over a compact base, the fibres are `RPᴺ` and finitely many
trivializations cover, so both statements hold for every such class `a ∈ H¹(P(E); 𝔽₂)`
(`TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyOnePow_bijective`,
`TauCeti.ProjectiveBundle.injective_singularCohomologyMap_projHom`). With `a` the first
Stiefel–Whitney class of the tautological line bundle, this is the basis `1, a, …, aᴺ` of
`H*(P(E); 𝔽₂)` over `H*(B; 𝔽₂)` from which the Stiefel–Whitney classes of `E` are defined
(Hatcher, *Vector Bundles and K-Theory*, §3.1); that class is not constructed here, and the
theorems apply to any class restricting to the generator on the fibres.

## Main definitions

* `TauCeti.ProjectiveBundle.projHom`: the projection `P(E) → B` as a morphism of `TopCat`.

## Main results

* `TopCat.lerayHirsch_singularCohomologyOnePow_bijective_of_trivializations`: the Leray–Hirsch
  theorem for a bundle with fibre `RPᴺ` and a finite trivializing cover, with the classes
  `1, a, …, aᴺ`.
* `TopCat.injective_singularCohomologyMap_of_trivializations_realProjectiveSpace`: pullback to such
  a bundle is injective.
* `TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyOnePow_bijective`,
  `TauCeti.ProjectiveBundle.injective_singularCohomologyMap_projHom`: the same for the real
  projectivization of a vector bundle over a compact base.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.D, Theorem 4D.1 (the Leray–Hirsch theorem), and Section 3.2, Theorem 3.12 (the
  cohomology ring of `RPᴺ`).
* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (Stiefel–Whitney classes through the projective bundle).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum Module

namespace TopCat

open TauCeti

variable {E B : TopCat.{0}} {p : E ⟶ B} {N : ℕ}

/-- **The Leray–Hirsch theorem for a bundle with fibre `RPᴺ`.** Let `p : E ⟶ B` have finitely many
trivializations `t i`, `i ∈ s`, with model fibre `RPᴺ`, whose base sets cover `B`, and let
`a ∈ H¹(E; 𝔽₂)` restrict on every fibre `p⁻¹(x)` to a class spanning `H¹(p⁻¹(x); 𝔽₂)`. Then the
Leray–Hirsch map of the classes `1, a, …, aᴺ`, one class `aᵈ` in each degree `d ≤ N`,
`⨁_{d ≤ N} H^{n - d}(B; 𝔽₂) ⟶ Hⁿ(E; 𝔽₂)`, `(b_d) ↦ ∑ p^* b_d ⌣ aᵈ`, is bijective in every degree
`n`. -/
theorem lerayHirsch_singularCohomologyOnePow_bijective_of_trivializations {κ : Type*}
    (s : Finset κ) (t : κ → Bundle.Trivialization (TopCat.of (RealProjectiveSpace N)) p)
    (hcover : ⋃ i ∈ s, (t i).baseSet = Set.univ)
    (a : E.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) 1)
    (ha : ∀ x, Submodule.span (ZMod 2) {TopCat.singularCohomologyMap (p.fiberι x) 1 a} = ⊤)
    (n : ℕ) :
    Function.Bijective (lerayHirsch p n
      fun d (_ : {_u : Unit // d ≤ N}) ↦ singularCohomologyOnePow a d) := by
  refine lerayHirsch_bijective_of_trivializations _ s t hcover n
    (fun d _ ↦ finite_singularHomology_of_finiteCWType (RealProjectiveSpace N) _ d)
    (fun i _ x hx d _ ↦ ?_) n le_rfl
  -- On the fibre over `x`, the class `a` restricts to a generator `b` of `H¹(RPᴺ; 𝔽₂)`, since the
  -- fibre inclusion of `t i` is the inclusion of `p⁻¹(x)` after a homeomorphism.
  set b : RealProjectiveSpace.ModTwoCohomology N 1 :=
    TopCat.singularCohomologyMap ((t i).fiberInclusion hx) 1 a with hb_def
  have hb : Submodule.span (ZMod 2) {b} = ⊤ := by
    let g := (isoOfHomeo (X := p.fiber x) (Y := TopCat.of (RealProjectiveSpace N))
      ((t i).preimageSingletonHomeomorph hx)).inv
    have hg : (t i).fiberInclusion hx = g ≫ p.fiberι x := by
      ext f
      rw [Bundle.Trivialization.fiberInclusion_apply, ConcreteCategory.comp_apply,
        Hom.fiberι_apply]
      exact (congrArg Subtype.val ((t i).preimageSingletonHomeomorph_symm_apply hx f)).symm
    rw [hb_def, hg, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply,
      ← Set.image_singleton, Submodule.span_image, ha x, Submodule.map_top,
      LinearMap.range_eq_top]
    exact (ConcreteCategory.bijective_of_isIso _).2
  simp only [singularCohomologyMap_singularCohomologyOnePow, ← hb_def]
  by_cases hd : d ≤ N
  · have : Nonempty {_u : Unit // d ≤ N} := ⟨⟨(), hd⟩⟩
    refine ⟨(linearIndependent_subsingleton_index_iff _).2 fun _ ↦
      RealProjectiveSpace.singularCohomologyOnePow_ne_zero hb hd, ?_⟩
    rw [Set.range_const, RealProjectiveSpace.span_singularCohomologyOnePow_eq_top hb hd]
  · have : IsEmpty {_u : Unit // d ≤ N} := ⟨fun u ↦ hd u.property⟩
    have := RealProjectiveSpace.subsingleton_singularCohomology_of_lt (N := N) (k := ZMod 2)
      (.inl (by decide)) (ModuleCat.of (ZMod 2) (ZMod 2)) (Nat.lt_of_not_le hd)
    exact ⟨linearIndependent_empty_type, fun y _ ↦ by
      rw [Subsingleton.elim y 0]; exact Submodule.zero_mem _⟩

/-- **Pullback along a bundle with fibre `RPᴺ` is injective.** Under the hypotheses of
`TopCat.lerayHirsch_singularCohomologyOnePow_bijective_of_trivializations`, the pullback
`p^* : Hⁿ(B; 𝔽₂) → Hⁿ(E; 𝔽₂)` is injective in every degree: it is the Leray–Hirsch map on the
summand of the class `a⁰ = 1`. -/
theorem injective_singularCohomologyMap_of_trivializations_realProjectiveSpace {κ : Type*}
    (s : Finset κ) (t : κ → Bundle.Trivialization (TopCat.of (RealProjectiveSpace N)) p)
    (hcover : ⋃ i ∈ s, (t i).baseSet = Set.univ)
    (a : E.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) 1)
    (ha : ∀ x, Submodule.span (ZMod 2) {TopCat.singularCohomologyMap (p.fiberι x) 1 a} = ⊤)
    (n : ℕ) :
    Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2)))
      (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) p n) := by
  have hp (b : B.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) n) :
      TopCat.singularCohomologyMap p n b = lerayHirsch p n
        (fun d (_ : {_u : Unit // d ≤ N}) ↦ singularCohomologyOnePow a d)
        (DirectSum.lof (ZMod 2) _
          (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, {_u : Unit // pq.val.1 ≤ N} ↦
            B.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
              (𝟙_ (ModuleCat.{0} (ZMod 2))) j.1.val.2)
          ⟨⟨(0, n), zero_add n⟩, ⟨(), Nat.zero_le N⟩⟩ b) := by
    rw [lerayHirsch_lof, singularCohomologyOnePow_zero, singularCup_singularCohomologyZeroOne_right]
  intro b b' h
  rw [hp, hp] at h
  have h' := (lerayHirsch_singularCohomologyOnePow_bijective_of_trivializations s t hcover a ha
    n).1 h
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at h'
  exact DirectSum.of_injective
    (ι := Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, {_u : Unit // pq.val.1 ≤ N}) _ h'

end TopCat

namespace TauCeti.ProjectiveBundle

open Bundle
open scoped LinearAlgebra.Projectivization

section Proj

variable (𝕜 : Type) [RCLike 𝕜] {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] (E : B → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F]
  (V : Type) [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [FiniteDimensional 𝕜 V] [Fact (finrank 𝕜 V = finrank 𝕜 F)]

/-- The projection `P(E) → B` of the projectivization of a vector bundle, as a morphism of
`TopCat`. -/
abbrev projHom :
    TopCat.of (TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) ⟶ TopCat.of B :=
  TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)⟩

end Proj

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [hV : Fact (finrank ℝ V = finrank ℝ F)]

/-- Over a compact base, finitely many trivializations of `P(E)` cover, and for rank `N + 1` their
model fibre `ℙ ℝ V` is `RPᴺ`, through a linear isomorphism `V ≃ ℝᴺ⁺¹`. -/
private theorem exists_trivializations [CompactSpace B] {N : ℕ} (hN : finrank ℝ F = N + 1) :
    ∃ (s : Finset B) (t : B → Bundle.Trivialization (TopCat.of (RealProjectiveSpace N))
      (projHom ℝ F E V)), ⋃ b ∈ s, (t b).baseSet = Set.univ := by
  let h : ℙ ℝ V ≃ₜ RealProjectiveSpace N :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := V) (F := Fin (N + 1) → ℝ)
      (by rw [hV.out, hN, Module.finrank_fin_fun])).mapProjectivization.trans
        (RealProjectiveSpace.homeomorphProjectivization N).symm
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun b : B ↦ (trivializationAt (ℙ ℝ V) (ProjectiveBundle ℝ F E V) b).baseSet)
    (fun b ↦ (trivializationAt (ℙ ℝ V) (ProjectiveBundle ℝ F E V) b).open_baseSet)
    (fun x _ ↦ Set.mem_iUnion.2 ⟨x, mem_baseSet_trivializationAt (ℙ ℝ V) _ x⟩)
  exact ⟨s,
    fun b ↦ (trivializationAt (ℙ ℝ V) (ProjectiveBundle ℝ F E V) b).transFiberHomeomorph h,
    Set.univ_subset_iff.1 hs⟩

/-- **The Leray–Hirsch theorem for the real projectivization of a vector bundle.** Let `E` be a real
vector bundle of rank `N + 1` with fibre inner products over a compact base `B`, and `P(E)` its
projectivization, with projection `π`. If `a ∈ H¹(P(E); 𝔽₂)` restricts on every fibre
`π⁻¹(x) ≅ RPᴺ` to a class spanning `H¹(π⁻¹(x); 𝔽₂)`, then every class of `P(E)` is uniquely a sum
`∑_{d ≤ N} π^* b_d ⌣ aᵈ` with `b_d ∈ H^{n - d}(B; 𝔽₂)`: the Leray–Hirsch map of the classes
`1, a, …, aᴺ` is bijective in every degree `n`. -/
theorem lerayHirsch_singularCohomologyOnePow_bijective [CompactSpace B] {N : ℕ}
    (hN : finrank ℝ F = N + 1)
    (a : (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) 1)
    (ha : ∀ x, Submodule.span (ZMod 2)
      {TopCat.singularCohomologyMap ((projHom ℝ F E V).fiberι x) 1 a} = ⊤)
    (n : ℕ) :
    Function.Bijective (TopCat.lerayHirsch (projHom ℝ F E V) n
      fun d (_ : {_u : Unit // d ≤ N}) ↦ TopCat.singularCohomologyOnePow a d) := by
  obtain ⟨s, t, hcover⟩ := exists_trivializations (E := E) (V := V) hN
  exact TopCat.lerayHirsch_singularCohomologyOnePow_bijective_of_trivializations s t hcover a ha n

/-- **Pullback to the real projectivization is injective.** Under the hypotheses of
`TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyOnePow_bijective`, the pullback
`π^* : Hⁿ(B; 𝔽₂) → Hⁿ(P(E); 𝔽₂)` along the projection of `P(E)` is injective in every degree. -/
theorem injective_singularCohomologyMap_projHom [CompactSpace B] {N : ℕ}
    (hN : finrank ℝ F = N + 1)
    (a : (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) 1)
    (ha : ∀ x, Submodule.span (ZMod 2)
      {TopCat.singularCohomologyMap ((projHom ℝ F E V).fiberι x) 1 a} = ⊤)
    (n : ℕ) :
    Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2)))
      (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (projHom ℝ F E V) n) := by
  obtain ⟨s, t, hcover⟩ := exists_trivializations (E := E) (V := V) hN
  exact TopCat.injective_singularCohomologyMap_of_trivializations_realProjectiveSpace s t hcover a
    ha n

end TauCeti.ProjectiveBundle
