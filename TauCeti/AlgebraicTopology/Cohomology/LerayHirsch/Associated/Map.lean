/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Associated
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Topology.FiberBundle.Associated.Map
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

/-!
# The Leray–Hirsch theorem and maps of associated bundles

Let `P` be a principal `G`-bundle with path-connected total space over a compact base `B`, and let
`k` be a field over which the homology of `B` is finite-dimensional in degrees up to `m`. For a
space `F` with a continuous action of `G` whose homology is finite-dimensional in degrees up to
`m`, suppose that restriction `Hᵈ(P ×_G F; k) → Hᵈ(F; k)` to one fibre is surjective for `d ≤ m`.
The Leray–Hirsch theorem then gives the Betti number

`bₘ(P ×_G F) = ∑_{i + q = m} bᵢ(B) b_q(F)`

(`TauCeti.AssociatedBundle.bettiNumber_totalSpace_eq_sum_of_surjective`).

The classes that generate the cohomology of `P ×_G F` over that of `B` may come from a larger
space. Let `j : F → F'` be a continuous equivariant map such that the restriction
`Hᵈ(P ×_G F'; k) → Hᵈ(F; k)` along `v ↦ [p₀, j v]` is surjective for `d ≤ m`. Then the pullback
`Hᵐ(P ×_G F'; k) → Hᵐ(P ×_G F; k)` along `[p, v] ↦ [p, j v]` is surjective
(`TauCeti.AssociatedBundle.surjective_singularCohomologyMap_totalSpaceMap`): the classes
`∑ π^* aᵢ ⌣ eᵢ` that exhaust the target are restrictions of classes of the same form.
In that situation restriction `Hᵈ(P ×_G F) → Hᵈ(F)` to the fibre is surjective too, since the
restriction along `v ↦ [p₀, j v]` factors through it
(`TauCeti.AssociatedBundle.surjective_singularCohomologyMap_fiberInclusion_of_comp`, for arbitrary
coefficients and with no hypothesis on the base).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 4D.1 (Leray–Hirsch).
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Module MonoidalCategory

universe w

namespace TauCeti.AssociatedBundle

variable {G : Type*} {B F F' : Type w} [TopologicalSpace B] [CompactSpace B] [Group G]
  [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [PathConnectedSpace (TotalSpace G P)]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
  [TopologicalSpace F'] [MulAction G F'] [ContinuousSMul G F']
  {k : Type w} [Field k] {m : ℕ}
  (hF : ∀ d ≤ m, Module.Finite k
    (((singularHomologyFunctor (ModuleCat.{w} k) d).obj (ModuleCat.of k k)).obj (TopCat.of F)))
  (p₀ : TotalSpace G P)

local notation "Hk[" q ", " X "]" => TopCat.singularCohomology (𝟙_ (ModuleCat k)) k
  (𝟙_ (ModuleCat k)) (TopCat.of X) q

omit [CompactSpace B] [PathConnectedSpace (TotalSpace G P)] in
/-- **Fibre classes that extend along `j` extend to the bundle of the source.** If restriction
`Hⁿ(P ×_G F') → Hⁿ(F)` along `v ↦ [p₀, j v]` is surjective, then so is restriction
`Hⁿ(P ×_G F) → Hⁿ(F)` along `v ↦ [p₀, v]`: the former factors through the latter. -/
theorem surjective_singularCohomologyMap_fiberInclusion_of_comp {C : Type*} [Category C]
    [Limits.HasCoproducts.{w} C] [Abelian C] {R : C} {k' : Type*} [Ring k'] [Linear k' C] {N : C}
    {n : ℕ} (j : F →[G] F') (hj : Continuous j)
    (h : Function.Surjective (TopCat.singularCohomologyMap (R := R) (k := k') (M := N)
      (TopCat.ofHom ((fiberInclusion G F' p₀).comp ⟨j, hj⟩)) n)) :
    Function.Surjective (TopCat.singularCohomologyMap (R := R) (k := k') (M := N)
      (TopCat.ofHom (fiberInclusion G F p₀)) n) := by
  have hcomp : (fiberInclusion G F' p₀).comp ⟨j, hj⟩ =
      ContinuousMap.comp ⟨totalSpaceMap j, continuous_totalSpaceMap j hj⟩
        (fiberInclusion G F p₀) := ContinuousMap.ext fun v ↦ by simp
  rw [hcomp, TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp] at h
  exact Function.Surjective.of_comp h

include hF

/-- If the classes of `F` extend to `P ×_G F'`, then classes of `P ×_G F'` indexed by bases of the
cohomology of `F` pull back to classes of `P ×_G F` satisfying the Leray–Hirsch theorem. -/
private theorem exists_lerayHirsch_bijective (j : F →[G] F') (hj : Continuous j)
    (h : ∀ d ≤ m, Function.Surjective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k))
      (k := k) (M := 𝟙_ (ModuleCat.{w} k))
      (TopCat.ofHom ((fiberInclusion G F' p₀).comp ⟨j, hj⟩)) d)) :
    ∃ e : ∀ d, Fin (finrank k Hk[d, F]) → Hk[d, TotalSpace F' (AssociatedBundle G P F')],
      Function.Bijective (TopCat.lerayHirsch (projHom G P F) m fun d i ↦
        TopCat.singularCohomologyMap (TopCat.ofHom ⟨totalSpaceMap (P := P) j,
          continuous_totalSpaceMap j hj⟩) d (e d i)) := by
  classical
  have hfin (d : ℕ) (hd : d ≤ m) : Module.Finite k Hk[d, F] :=
    ((TopCat.of F).finite_singularCohomology_iff d).2 (hF d hd)
  let e (d : ℕ) (i : Fin (finrank k Hk[d, F])) :
      Hk[d, TotalSpace F' (AssociatedBundle G P F')] :=
    if hd : d ≤ m then
      haveI := hfin d hd
      Function.surjInv (h d hd) (finBasis k Hk[d, F] i)
    else 0
  have hcomp : TopCat.ofHom (fiberInclusion G F p₀) ≫
      TopCat.ofHom ⟨totalSpaceMap (P := P) j, continuous_totalSpaceMap j hj⟩ =
        TopCat.ofHom ((fiberInclusion G F' p₀).comp ⟨j, hj⟩) := TopCat.ext fun v ↦ by
    simp
  refine ⟨e, lerayHirsch_bijective_of_fiberInclusion (P := P) m hF _ p₀ (fun d hd ↦ ?_) m le_rfl⟩
  have := hfin d hd
  have he (i : Fin (finrank k Hk[d, F])) :
      TopCat.singularCohomologyMap (TopCat.ofHom (fiberInclusion G F p₀)) d
        (TopCat.singularCohomologyMap (TopCat.ofHom ⟨totalSpaceMap (P := P) j,
          continuous_totalSpaceMap j hj⟩) d (e d i)) = finBasis k Hk[d, F] i := by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hcomp]
    simp only [e, hd, ↓reduceDIte]
    exact Function.surjInv_eq (h d hd) _
  simp only [he]
  exact ⟨(finBasis k Hk[d, F]).linearIndependent, (finBasis k Hk[d, F]).span_eq.ge⟩

/-- **The pullback along a map of model fibres is surjective when the fibre classes extend to the
larger bundle.** Let `P` be a principal `G`-bundle with path-connected total space over a compact
base, let `j : F → F'` be a continuous equivariant map, and let `k` be a field over which the
homology of `F` is finite-dimensional in degrees up to `m`. If the restriction
`Hᵈ(P ×_G F'; k) → Hᵈ(F; k)` along `v ↦ [p₀, j v]` is surjective for every `d ≤ m`, then the
pullback `Hᵐ(P ×_G F'; k) → Hᵐ(P ×_G F; k)` along `[p, v] ↦ [p, j v]` is surjective. -/
theorem surjective_singularCohomologyMap_totalSpaceMap (j : F →[G] F') (hj : Continuous j)
    (h : ∀ d ≤ m, Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k)
      (TopCat.ofHom ((fiberInclusion G F' p₀).comp ⟨j, hj⟩)) d)) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k)
      (TopCat.ofHom ⟨totalSpaceMap (P := P) j, continuous_totalSpaceMap j hj⟩) m) := by
  -- The coefficients `ModuleCat.of k k` are `𝟙_ (ModuleCat k)` by definition, as the Leray–Hirsch
  -- statements expect.
  obtain ⟨e, he⟩ := exists_lerayHirsch_bijective hF p₀ j hj h
  intro y
  obtain ⟨x, rfl⟩ := he.2 y
  have hφ : TopCat.ofHom ⟨totalSpaceMap (P := P) j, continuous_totalSpaceMap j hj⟩ ≫
      projHom G P F' = projHom G P F ≫ 𝟙 _ := TopCat.ext fun z ↦ totalSpaceMap_proj j z
  have key := TopCat.singularCohomologyMap_lerayHirsch (n := m) (e := e) _ (𝟙 _) hφ x
  simp only [TopCat.singularCohomologyMap_id, ModuleCat.hom_id, DirectSum.lmap_id,
    LinearMap.id_apply] at key
  exact ⟨_, key⟩

/-- **The Betti numbers of an associated bundle whose fibre classes extend.** Let `P` be a principal
`G`-bundle with path-connected total space over a compact base `B`, and let `k` be a field over
which the homology of `B` and that of `F` are finite-dimensional in degrees up to `m`. If
restriction `Hᵈ(P ×_G F; k) → Hᵈ(F; k)` along the fibre inclusion `v ↦ [p₀, v]` is surjective for
every `d ≤ m`, then `bₘ(P ×_G F) = ∑_{i + q = m} bᵢ(B) b_q(F)`. -/
theorem bettiNumber_totalSpace_eq_sum_of_surjective
    (hB : ∀ d ≤ m, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{w} k) d).obj (ModuleCat.of k k)).obj (TopCat.of B)))
    (h : ∀ d ≤ m, Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k) (TopCat.ofHom (fiberInclusion G F p₀)) d)) :
    bettiNumber k (TotalSpace F (AssociatedBundle G P F)) m =
      ∑ x ∈ Finset.antidiagonal m, bettiNumber k B x.1 * bettiNumber k F x.2 := by
  -- The coefficients `ModuleCat.of k k` are `𝟙_ (ModuleCat k)` by definition, as the Leray–Hirsch
  -- statements expect.
  obtain ⟨e, he⟩ := exists_lerayHirsch_bijective hF p₀ (MulActionHom.id G) continuous_id h
  have (q : {x : ℕ × ℕ // x.1 + x.2 = m}) : Module.Finite k Hk[q.val.2, B] :=
    ((TopCat.of B).finite_singularCohomology_iff _).2 (hB _ (by have := q.property; omega))
  have hdim := (LinearEquiv.ofBijective _ he).finrank_eq
  let _ : Fintype {x : ℕ × ℕ // x.1 + x.2 = m} :=
    Fintype.subtype (Finset.antidiagonal m) fun _ ↦ Finset.mem_antidiagonal
  rw [finrank_directSum, Fintype.sum_sigma] at hdim
  rw [← finrank_singularCohomology_eq_bettiNumber, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.sum_subtype (p := fun x : ℕ × ℕ ↦ x.1 + x.2 = m) _ fun _ ↦ Finset.mem_antidiagonal]
  refine hdim.symm.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
  refine (Fin.sum_const _ (finrank k Hk[x.val.2, B])).trans ?_
  rw [smul_eq_mul, mul_comm, Prod.fst_swap, Prod.snd_swap]
  exact congrArg₂ _ (finrank_singularCohomology_eq_bettiNumber B _)
    (finrank_singularCohomology_eq_bettiNumber F _)

end TauCeti.AssociatedBundle
