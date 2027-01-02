/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.CuspForm
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.HarishChandra
public import TauCeti.RepresentationTheory.Automorphic.SquareIntegrable.Growth
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.ModularCharacter
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.VolumeGrowth
import TauCeti.RingTheory.DedekindDomain.Countable
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact

/-!
# Square integrable cuspidal functions are cusp forms

Let `G` be a connected reductive group over a number field `K`, and `K_∞` a maximal compact subgroup
of `∏_w G(K_w)` satisfying the condition below. Let `f` be a smooth function of finite level on
`G(K) \ G(𝔸_K)` which is finite under `K_∞` and under the centre of the enveloping algebra, and
which has a unitary central character under a central subgroup `A` of `G(𝔸_K)`. If `|f|` is in
`Lᵖ(G(K) A \ G(𝔸_K))` for some `1 ≤ p ≤ ∞`, then `f` has moderate growth, so it is an automorphic
form. If moreover the constant terms of `f` along the maximal proper parabolic subgroups vanish,
then `f` is a cusp form. The case `p = 2` says that a square integrable cuspidal function is a cusp
form, and the case `p = ∞` that a bounded one is.

The condition on `A` is that the Harish-Chandra map `H_G : G(𝔸_K) → a_G`, given by
`⟨H_G(a), ψ⟩ = log ‖ψ(a)‖` for the rational characters `ψ` of `G`
(`TauCeti.AdelicPoints.harishChandra`), restricts to a proper map on `A`. It is meant for `A = A_∞`,
the identity component of the group of real points of the largest central torus of `Res_{K/ℚ} G`
that is split over `ℚ`. This is `TauCeti.AdelicPoints.splitComponent`, and it satisfies the
condition because `H_G` restricts to an isomorphism of topological groups from it to `a_G`
(`TauCeti.AdelicPoints.splitComponentEquiv`). The condition also holds for `A = 1`, and then the
quotient is `G(K) \ G(𝔸_K)`. It fails for the group of all adelic points of the centre if the
subgroup of its elements of norm one is not compact.

Both theorems also assume that `K_∞` is the fixed subgroup of a Cartan involution of `∏_w G(K_w)`
with a compatible invariant form, given as a `TauCeti.Lie.ReductiveCartanDatum`. This is a
hypothesis on `G` and `K_∞`: the existence of such a datum is not derived here from the reductivity
of `G`.

The results use no reduction theory. The converse, that cusp forms are bounded and square integrable
modulo `A_∞`, does, and is not proved here.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.mem_automorphicForms_of_memLp`: functions in `Lᵖ` modulo
  `A` that are finite under `K_∞` and the centre of the enveloping algebra are automorphic forms.
* `TauCeti.AdelicPoints.AutomorphicData.mem_cuspForms_of_memLp`: if their constant terms vanish,
  they are cusp forms.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4, p. 196.
-/

public section

noncomputable section

open IsDedekindDomain MeasureTheory MulAction NumberField TauCeti.CommHopfAlgCat
open TauCeti.UniversalEnvelopingAlgebra TauCeti.GlobalNumberFields
open scoped ContDiff ENNReal Manifold NNReal NumberField.InfinitePlace.Completion TensorProduct

universe u

namespace TauCeti.AdelicPoints.AutomorphicData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type u} [Field K] [NumberField K] {G : FiniteTypeCommHopfAlgCat.{u, u} K}
  [Algebra.Smooth K G] {d : AutomorphicData K G}

local notation "I" => infinitePointsModel K G
local notation "Γ" => rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G
local notation "φ" => infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G

variable [MeasurableSpace (∀ w, InfiniteLocalPoints K G w)]
  [BorelSpace (∀ w, InfiniteLocalPoints K G w)] [MeasurableSpace (FiniteAdelicPoints (𝓞 K) K G)]
  [BorelSpace (FiniteAdelicPoints (𝓞 K) K G)]
  {A Δ : Subgroup ((∀ w, InfiniteLocalPoints K G w) × FiniteAdelicPoints (𝓞 K) K G)}
  {χ : Δ →* Circle}
  {ρ : Measure (orbitRel.Quotient Δ
    ((∀ w, InfiniteLocalPoints K G w) × FiniteAdelicPoints (𝓞 K) K G))} [NeZero ρ]
  [SMulInvariantMeasure ((∀ w, InfiniteLocalPoints K G w) × FiniteAdelicPoints (𝓞 K) K G)ᵐᵒᵖ
    (orbitRel.Quotient Δ ((∀ w, InfiniteLocalPoints K G w) × FiniteAdelicPoints (𝓞 K) K G)) ρ]
  {f : smoothFunctions K G} {p : ℝ≥0∞}

/-- **Functions in `Lᵖ` modulo a central subgroup are automorphic forms.** Let `G` be connected
reductive over the number field `K`. Suppose that `K_∞` is the fixed subgroup of a Cartan involution
of `∏_w G(K_w)` with a compatible invariant form, given by the datum `C`. Let `A` be a central
subgroup of `G(𝔸_K)` on which the Harish-Chandra map `H_G`, the logarithm of the idele norms of the
rational characters of `G`, is proper, and let `ρ` be a nonzero right invariant measure on
`G(K) A \ G(𝔸_K)`. Let `f` be a smooth function of finite level on `G(K) \ G(𝔸_K)` with a unitary
character under `A`, finite under `K_∞` and the centre of the enveloping algebra. If `|f|` is in
`Lᵖ(ρ)` for some `1 ≤ p ≤ ∞`, then `f` is an automorphic form. -/
theorem mem_automorphicForms_of_memLp (hG : reductiveCommHopfAlgProperty K G)
    (C : Lie.ReductiveCartanDatum I (∀ w, InfiniteLocalPoints K G w))
    (hC : C.fixedSubgroup = d.compactSubgroupAtInfinity)
    (hA : A ≤ Subgroup.center ((∀ w, InfiniteLocalPoints K G w) × FiniteAdelicPoints (𝓞 K) K G))
    (hAproper : IsProperMap fun a : A ↦ harishChandra K G ((φ).symm a))
    (hΔ : Δ = Γ ⊔ A) (hχ : ∀ γ : Δ, γ.val ∈ Γ → χ γ = 1)
    (hf : f ∈ adelicSmoothFunctions.leftEquivariant I (Circle.toUnits.comp χ))
    (hfK : Representation.IsGFinite ((adelicSmoothFunctions.rightTranslate I
      (∀ w, InfiniteLocalPoints K G w) (FiniteAdelicPoints (𝓞 K) K G)).comp
        ((MonoidHom.inl _ _).comp d.compactSubgroupAtInfinity.subtype)) f)
    (hfZ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ w, InfiniteLocalPoints K G w)) f)
    (hp : 1 ≤ p)
    (hfp : MemLp (fun q : orbitRel.Quotient Δ
      ((∀ w, InfiniteLocalPoints K G w) × FiniteAdelicPoints (𝓞 K) K G) ↦ ‖f.val q.out‖) p ρ) :
    f ∈ d.automorphicForms := by
  rw [mem_automorphicForms, ← hC, ← coe_groupHeight]
  rw [← hC] at hfK
  -- The Harish-Chandra map in the coordinates `∏_w G(K_w) × G(𝔸_{K,f})`. It is trivial on `G(K)`.
  let π := (harishChandra K G).comp (φ).symm.toMonoidHom
  have hπ_apply (g) : π g = harishChandra K G ((φ).symm g) := by simp [π]
  have hπ : Continuous π := (continuous_harishChandra K G).comp (φ).symm.continuous
  have hΓπ : Γ ≤ π.ker := by
    intro g hg
    rw [← SetLike.mem_coe, coe_rationalSubgroupOfInfinitePlacesFinite] at hg
    obtain ⟨_, ⟨γ, rfl⟩, rfl⟩ := hg
    rw [MonoidHom.mem_ker, hπ_apply, ContinuousMulEquiv.symm_apply_apply, harishChandra_diagonal]
  -- `G(𝔸_{K,f})` is unimodular.
  have hfin : (Measure.haar : Measure (FiniteAdelicPoints (𝓞 K) K G)).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_modularCharacter_eq_one _ <| DFunLike.congr_fun <|
      modularCharacter_finiteAdelicPoints_eq_one hG
  exact adelicSmoothFunctions.isAutomorphicForm_of_memLp_of_eq_sup C Measure.haar hΔ hA
    d.hasIntegrableInvPow_groupHeight_comp_rationalSubgroupOfInfinitePlacesFinite
    hπ hΓπ (by simpa only [hπ_apply] using hAproper) hχ hf hfK hfZ hp hfp

/-- **Square integrable cuspidal functions are cusp forms.** Under the hypotheses of
`mem_automorphicForms_of_memLp`, including the Cartan datum `C` with fixed subgroup `K_∞`, suppose
that the constant term of `f` along every maximal proper parabolic subgroup of `G` over `K`
vanishes. Then `f` is a cusp form. The hypothesis that `|f|` is in `Lᵖ(ρ)` says for `p = 2` that
`f` is square integrable on `G(K) A \ G(𝔸_K)`, and for `p = ∞` that `f` is bounded. -/
theorem mem_cuspForms_of_memLp (hG : reductiveCommHopfAlgProperty K G)
    (C : Lie.ReductiveCartanDatum I (∀ w, InfiniteLocalPoints K G w))
    (hC : C.fixedSubgroup = d.compactSubgroupAtInfinity)
    (hA : A ≤ Subgroup.center ((∀ w, InfiniteLocalPoints K G w) × FiniteAdelicPoints (𝓞 K) K G))
    (hAproper : IsProperMap fun a : A ↦ harishChandra K G ((φ).symm a))
    (hΔ : Δ = Γ ⊔ A) (hχ : ∀ γ : Δ, γ.val ∈ Γ → χ γ = 1)
    (hf : f ∈ adelicSmoothFunctions.leftEquivariant I (Circle.toUnits.comp χ))
    (hfK : Representation.IsGFinite ((adelicSmoothFunctions.rightTranslate I
      (∀ w, InfiniteLocalPoints K G w) (FiniteAdelicPoints (𝓞 K) K G)).comp
        ((MonoidHom.inl _ _).comp d.compactSubgroupAtInfinity.subtype)) f)
    (hfZ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ w, InfiniteLocalPoints K G w)) f)
    (hp : 1 ≤ p)
    (hfp : MemLp (fun q : orbitRel.Quotient Δ
      ((∀ w, InfiniteLocalPoints K G w) × FiniteAdelicPoints (𝓞 K) K G) ↦ ‖f.val q.out‖) p ρ)
    (hcusp : ∀ P : HopfIdeal K G, HopfIdeal.IsMaximalParabolic K G.obj P →
      constantTerm (V := ℂ) P (fun x ↦ f.val (φ x)) = 0) :
    f ∈ d.cuspForms := by
  refine (mem_cuspForms_iff_forall_isMaximalParabolic_constantTerm_eq_zero hG).2 ⟨?_, hcusp⟩
  rw [← compactSubgroupAtInfinity_def, ← mem_automorphicForms]
  exact mem_automorphicForms_of_memLp hG C hC hA hAproper hΔ hχ hf hfK hfZ hp hfp

end TauCeti.AdelicPoints.AutomorphicData
