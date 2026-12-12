/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.DiagramAutomorphism.Root.Basic
import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.NonSimplyLaced
import TauCeti.LinearAlgebra.RootSystem.OrbitSum.FixedWeylGroup
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.DiagramAutomorphism.Orbit

/-!
# Root vectors fixed by a pinned diagram automorphism

Let `σ` be a symmetry of the Dynkin diagram of a valid Dynkin type, `ρ` the permutation of the
roots it induces (`TauCeti.DynkinType.diagramRootPerm`), and `τ` the pinned diagram automorphism of
the rational Lie algebra (`TauCeti.DynkinType.diagramLieEquiv`). It acts on the named Chevalley
root vectors by `τ e_α = ε_α e_{ρ α}` with signs `ε_α = ±1`
(`TauCeti.DynkinType.chevalleyDiagramSign`). The signs depend on the Chevalley system, except at
the roots fixed by `ρ`, where `ε_α` is the eigenvalue of `τ` on the root space of `α`.

This file proves that this eigenvalue is `1` whenever the nodes of each cycle of `σ` are pairwise
non-adjacent in the Dynkin diagram: then `τ` fixes the root vector of every root fixed by `ρ`.
The hypothesis holds for every diagram symmetry of a valid Dynkin type except the chain reversal
of type `A₂ₙ` (`TauCeti.DynkinType.cartanMatrix_eq_zero_of_sameCycle_or_eq_A_even`), and it cannot
be dropped: in type `A₂` the chain reversal exchanges `e_{α₁}` and `e_{α₂}`, so it negates their
bracket, which spans the root space of the fixed root `α₁ + α₂`.

Applied to the powers of `σ`, the theorem shows that the signs of `σ` multiply to one along every
orbit of `ρ`. This is the sign condition in the description of the twisted root groups of the
graph-twisted groups of types `²A₂ₙ₋₁`, `²Dₙ`, `³D₄` and `²E₆`: the root group of a `ρ`-orbit of
length `k` is parametrized by the solutions of `a ^ q ^ k = a`, with no sign.

The proof follows the folding of the root system by `σ`. For a simple root `αᵢ`, the simple roots
of the `σ`-orbit of `i` are pairwise orthogonal, so their Weyl automorphisms commute
(`TauCeti.weylAut_comm`), and their product commutes with `τ`, which permutes the factors. This
product carries `e_γ` to `± e_{s γ}`, for `s` the block reflection of the orbit
(`RootPairing.simpleOrbitWeyl`), so it carries root vectors fixed by `τ` to root vectors fixed by
`τ`. Every root fixed by `ρ` is obtained from a simple root fixed by `σ`, whose root vector `τ`
fixes, by a product of block reflections
(`RootPairing.exists_weylGroup_comm_and_mem_support_of_isPos`,
`RootPairing.fixedWeylGroup_eq_closure_simpleOrbitWeyl`).

## Main results

* `TauCeti.DynkinType.diagramLieEquiv_chevalleySystem_eq_self_iff`: `τ` fixes `e_α` if and only if
  `ρ α = α` and `ε_α = 1`.
* `TauCeti.DynkinType.diagramLieEquiv_chevalleySystem_eq_self_of_diagramRootPerm_eq`: if the nodes
  of each cycle of `σ` are pairwise non-adjacent, `τ` fixes the root vector of every root fixed by
  `ρ`.
* `TauCeti.DynkinType.chevalleyDiagramSign_eq_one_of_diagramRootPerm_eq`: the sign of such a `σ` at
  a root fixed by `ρ` is one.
* `TauCeti.DynkinType.prod_range_chevalleyDiagramSign_iterate_eq_one_of_iterate_eq`: the signs of
  such a `σ` multiply to one along `n` steps of the orbit of a root fixed by `ρ ^ n`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
* R. W. Carter, *Simple Groups of Lie Type*, Proposition 12.2.3 and §13.6.
* J. R. Stembridge, *Folding by automorphisms*, note of 20 August 2008, Claims 3 and 4.
-/

public section

namespace TauCeti.DynkinType

open LieAlgebra LieModule

noncomputable section

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)}

/-! ## Root vectors fixed by the diagram automorphism -/

/-- **Root vectors fixed by a pinned diagram automorphism.** The diagram automorphism of `σ` fixes
the named root vector `e_α` if and only if the root permutation of `σ` fixes `α` and the sign of
`σ` at `α` is one. -/
theorem diagramLieEquiv_chevalleySystem_eq_self_iff (hσ : σ ∈ t.diagramSymmetry)
    {α : Fin t.numRoots} :
    t.diagramLieEquiv ht hσ (t.chevalleySystem ht α) = t.chevalleySystem ht α ↔
      t.diagramRootPerm ht hσ α = α ∧ t.chevalleyDiagramSign ht hσ α = 1 := by
  refine ⟨fun h => ?_, fun ⟨hα, hε⟩ => ?_⟩
  · rw [diagramLieEquiv_chevalleySystem] at h
    have hα := (t.eq_of_chevalleySystem_eq_smul ht
      ((Int.cast_smul_eq_zsmul ℚ _ _).trans h).symm).symm
    refine ⟨hα, ((eq_chevalleyDiagramSign_iff ht hσ).mpr ?_).symm⟩
    rw [diagramLieEquiv_chevalleySystem, h, hα, Units.val_one, one_zsmul]
  · rw [diagramLieEquiv_chevalleySystem, hα, hε, Units.val_one, one_zsmul]

/-! ## Products of Weyl automorphisms -/

/-- The Weyl automorphism of the `sl₂` triple of the root `α` in the named Chevalley system, as a
linear endomorphism of the pinned Lie algebra. -/
private def weylEnd (α : Fin t.numRoots) : Module.End ℚ (t.lieAlgebra ht) :=
  (weylAut (t.isSl2Triple_chevalleySystem ht α)
    (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero
    (t.isNilpotent_ad_chevalleySystem ht _).exists_pow_apply_eq_zero).toLinearEquiv

private theorem weylEnd_apply (α : Fin t.numRoots) (x : t.lieAlgebra ht) :
    weylEnd ht α x = weylAut (t.isSl2Triple_chevalleySystem ht α)
      (t.isNilpotent_ad_chevalleySystem ht α).exists_pow_apply_eq_zero
      (t.isNilpotent_ad_chevalleySystem ht _).exists_pow_apply_eq_zero x := by
  rfl

/-- The Weyl automorphisms of two roots `α` and `β` commute when none of `α ± β` is a root or
zero. -/
private theorem commute_weylEnd {α β : Fin t.numRoots}
    (hadd : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (hadd₀ : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ≠ 0)
    (hsub : (t.simplyConnectedRootDatum ht).root α - (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (hsub₀ : (t.simplyConnectedRootDatum ht).root α - (t.simplyConnectedRootDatum ht).root β ≠ 0) :
    Commute (weylEnd ht α) (weylEnd ht β) := by
  have hneg (γ : Fin t.numRoots) : (t.simplyConnectedRootDatum ht).root
      ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) =
        -(t.simplyConnectedRootDatum ht).root γ := RootPairing.root_reflectionPerm_self _ γ
  have hnot {x : Fin t.rank → ℤ} (hx : x ∉ Set.range (t.simplyConnectedRootDatum ht).root) :
      -x ∉ Set.range (t.simplyConnectedRootDatum ht).root :=
    fun h => hx ((t.simplyConnectedRootDatum ht).neg_mem_range_root_iff.mp h)
  refine LinearMap.ext fun x => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, weylEnd_apply, weylEnd_apply, weylEnd_apply,
    weylEnd_apply]
  apply weylAut_comm
  · exact lie_chevalleySystem_eq_zero (by rwa [add_comm]) (by rwa [add_comm])
  · refine lie_chevalleySystem_eq_zero ?_ ?_
    · rw [hneg, ← sub_eq_add_neg, ← neg_sub]
      exact hnot hsub
    · rwa [hneg, ← sub_eq_add_neg, ← neg_sub, neg_ne_zero]
  · refine lie_chevalleySystem_eq_zero ?_ ?_
    · rwa [hneg, neg_add_eq_sub]
    · rwa [hneg, neg_add_eq_sub]
  · refine lie_chevalleySystem_eq_zero ?_ ?_
    · rw [hneg, hneg, ← neg_add, add_comm]
      exact hnot hadd
    · rwa [hneg, hneg, ← neg_add, add_comm, neg_ne_zero]

/-- A product of Weyl automorphisms of roots carries each named root vector to a named root vector
up to sign, permuting the roots by the product of the corresponding reflections. -/
private theorem exists_prod_weylEnd_chevalleySystem (l : List (Fin t.numRoots))
    (γ : Fin t.numRoots) :
    ∃ ε : ℤˣ, (l.map (weylEnd ht)).prod (t.chevalleySystem ht γ) =
      (ε : ℤ) • t.chevalleySystem ht
        ((l.map (t.simplyConnectedRootDatum ht).reflectionPerm).prod γ) := by
  induction l with
  | nil => exact ⟨1, by simp⟩
  | cons α l ih =>
    obtain ⟨ε, hε⟩ := ih
    refine ⟨ε * t.chevalleyWeylSign ht α
      ((l.map (t.simplyConnectedRootDatum ht).reflectionPerm).prod γ), ?_⟩
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, hε, map_zsmul, weylEnd_apply,
      t.weylAut_chevalleySystem ht α, smul_smul, Units.val_mul, List.map_cons, List.prod_cons,
      Equiv.Perm.mul_apply]

variable (hσ : σ ∈ t.diagramSymmetry)

/-- A pinned diagram automorphism conjugates the Weyl automorphism of a root at which its sign is
one to the Weyl automorphism of the permuted root. -/
private theorem diagramLieEquiv_weylEnd {α : Fin t.numRoots}
    (hα : t.chevalleyDiagramSign ht hσ α = 1) (x : t.lieAlgebra ht) :
    t.diagramLieEquiv ht hσ (weylEnd ht α x) =
      weylEnd ht (t.diagramRootPerm ht hσ α) (t.diagramLieEquiv ht hσ x) := by
  have hp := (t.diagramAut ht hσ).toHom.indexEquiv_reflectionPerm α α
  simp only [diagramAut_indexEquiv] at hp
  rw [weylEnd_apply, weylEnd_apply]
  refine (t.diagramLieEquiv ht hσ).toLieHom.map_weylAut_of_eq _ _ _ _ _ _ ?_ ?_ x
  · rw [LieEquiv.coe_toLieHom, diagramLieEquiv_chevalleySystem, hα, Units.val_one, one_zsmul]
  · rw [LieEquiv.coe_toLieHom, diagramLieEquiv_chevalleySystem,
      chevalleyDiagramSign_reflectionPerm_self, hα, Units.val_one, one_zsmul, hp]

/-- A pinned diagram automorphism conjugates a product of Weyl automorphisms of roots at which its
sign is one to the product of the Weyl automorphisms of the permuted roots. -/
private theorem diagramLieEquiv_prod_weylEnd {l : List (Fin t.numRoots)}
    (hl : ∀ α ∈ l, t.chevalleyDiagramSign ht hσ α = 1) (x : t.lieAlgebra ht) :
    t.diagramLieEquiv ht hσ ((l.map (weylEnd ht)).prod x) =
      ((l.map (t.diagramRootPerm ht hσ)).map (weylEnd ht)).prod (t.diagramLieEquiv ht hσ x) := by
  induction l generalizing x with
  | nil => simp
  | cons α l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      diagramLieEquiv_weylEnd ht hσ (hl α List.mem_cons_self),
      ih fun β hβ => hl β (List.mem_cons_of_mem α hβ), List.map_cons, List.map_cons,
      List.prod_cons, mul_apply_eq_comp]

/-- **Block reflections preserve the fixed root vectors.** Let `l` be a list of distinct roots,
mapped into itself by the root permutation of `σ`, at which the sign of `σ` is one, and such that
no sum or difference of two distinct roots of `l` is a root or zero. If the diagram automorphism
of `σ` fixes the root vector `e_γ`, it fixes the root vector of the image of `γ` under the product
of the reflections in the roots of `l`. -/
private theorem diagramLieEquiv_chevalleySystem_prod_reflectionPerm {l : List (Fin t.numRoots)}
    (hnodup : l.Nodup) (hρ : ∀ α ∈ l, t.diagramRootPerm ht hσ α ∈ l)
    (hl : ∀ α ∈ l, t.chevalleyDiagramSign ht hσ α = 1)
    (hcomm : {α | α ∈ l}.Pairwise fun α β => Commute (weylEnd ht α) (weylEnd ht β))
    {γ : Fin t.numRoots}
    (hγ : t.diagramLieEquiv ht hσ (t.chevalleySystem ht γ) = t.chevalleySystem ht γ) :
    t.diagramLieEquiv ht hσ (t.chevalleySystem ht
        ((l.map (t.simplyConnectedRootDatum ht).reflectionPerm).prod γ)) =
      t.chevalleySystem ht ((l.map (t.simplyConnectedRootDatum ht).reflectionPerm).prod γ) := by
  -- The root permutation permutes the commuting factors, so the product commutes with `τ`.
  have hperm : (l.map (t.diagramRootPerm ht hσ)).Perm l :=
    (List.subperm_of_subset (hnodup.map (t.diagramRootPerm ht hσ).injective) fun α hα => by
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
      exact hρ β hβ).perm_of_length_le (by rw [List.length_map])
  have hprod : ((l.map (t.diagramRootPerm ht hσ)).map (weylEnd ht)).prod =
      (l.map (weylEnd ht)).prod :=
    (hperm.map _).prod_eq' (List.pairwise_map.mpr
      ((hperm.nodup_iff.mpr hnodup).pairwise_of_set_pairwise fun α hα β hβ hne =>
        hcomm (hperm.mem_iff.mp hα) (hperm.mem_iff.mp hβ) hne))
  have hfix := diagramLieEquiv_prod_weylEnd ht hσ hl (t.chevalleySystem ht γ)
  rw [hprod, hγ] at hfix
  -- The product carries `e_γ` to the root vector of the reflected root, up to a sign.
  obtain ⟨ε, hε⟩ := exists_prod_weylEnd_chevalleySystem ht l γ
  rw [hε, map_zsmul] at hfix
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa only [Units.val_one, one_zsmul] using hfix
  · simpa only [Units.val_neg, Units.val_one, neg_zsmul, one_zsmul, neg_inj] using hfix

/-! ## Roots fixed by the root permutation -/

variable (horth : ∀ i j, σ.SameCycle i j → i ≠ j → t.cartanMatrix i j = 0)
include horth

/-- The block reflection of an orbit of simple roots carries a root whose root vector is fixed by
the diagram automorphism to a root whose root vector is fixed. -/
private theorem diagramLieEquiv_chevalleySystem_simpleOrbitWeyl
    (hfold : ∀ i ∈ (t.rationalBase ht).support,
      ∀ j ∈ (t.rationalRootSystem ht).orbitIndices (rationalDiagramAut ht hσ) i, i ≠ j →
        (t.rationalRootSystem ht).pairing i j = 0)
    {i : Fin t.numRoots} (hi : i ∈ (t.rationalBase ht).support) {γ : Fin t.numRoots}
    (hγ : t.diagramLieEquiv ht hσ (t.chevalleySystem ht γ) = t.chevalleySystem ht γ) :
    t.diagramLieEquiv ht hσ (t.chevalleySystem ht ((t.rationalRootSystem ht).weylGroupToPerm
        ((t.rationalRootSystem ht).simpleOrbitWeyl (t.rationalBase ht) (rationalDiagramAut ht hσ)
          hfold hi) γ)) =
      t.chevalleySystem ht ((t.rationalRootSystem ht).weylGroupToPerm
        ((t.rationalRootSystem ht).simpleOrbitWeyl (t.rationalBase ht) (rationalDiagramAut ht hσ)
          hfold hi) γ) := by
  have hmem (α : Fin t.numRoots) :
      α ∈ ((t.rationalRootSystem ht).orbitIndices (rationalDiagramAut ht hσ) i).toList ↔
        (t.diagramRootPerm ht hσ).SameCycle i α := by
    rw [Finset.mem_toList, RootPairing.mem_orbitIndices, rationalDiagramAut_indexEquiv]
  rw [RootPairing.simpleOrbitWeyl_def, RootPairing.weylGroupToPerm_orthogonalProd,
    reflectionPerm_rationalRootSystem]
  refine diagramLieEquiv_chevalleySystem_prod_reflectionPerm ht hσ (Finset.nodup_toList _)
    (fun α hα => (hmem _).mpr ((hmem α).mp hα).apply_right) (fun α hα => ?_)
    (fun α hα β hβ hne => ?_) hγ
  · -- The roots of the orbit are simple, so the sign is one.
    obtain ⟨a, rfl⟩ := exists_simpleIndex_eq_of_mem_support
      ((t.rationalBase ht).orbitIndices_subset_support
        (fun _ => rationalDiagramAut_indexEquiv_mem_support ht hσ) hi (Finset.mem_toList.mp hα))
    exact chevalleyDiagramSign_simpleIndex ht hσ a
  · -- Two distinct roots of the orbit are strongly orthogonal.
    have hsame : (t.diagramRootPerm ht hσ).SameCycle α β :=
      ((hmem α).mp hα).symm.trans ((hmem β).mp hβ)
    exact commute_weylEnd ht (root_add_root_notMem_range_root_of_sameCycle ht hσ horth hsame)
      (root_add_root_ne_zero_of_sameCycle ht hσ hsame)
      (root_sub_root_notMem_range_root_of_sameCycle ht hσ hsame)
      (sub_ne_zero.mpr ((t.simplyConnectedRootDatum ht).root.injective.ne hne))

/-- A Weyl group element commuting with the diagram symmetry is a product of block reflections, so
it preserves the set of roots whose root vector is fixed by the diagram automorphism. -/
private theorem diagramLieEquiv_chevalleySystem_weylGroupToPerm_iff
    {w : (t.rationalRootSystem ht).weylGroup}
    (hw : w ∈ (t.rationalRootSystem ht).fixedWeylGroup (rationalDiagramAut ht hσ))
    (γ : Fin t.numRoots) :
    t.diagramLieEquiv ht hσ (t.chevalleySystem ht γ) = t.chevalleySystem ht γ ↔
      t.diagramLieEquiv ht hσ (t.chevalleySystem ht
          ((t.rationalRootSystem ht).weylGroupToPerm w γ)) =
        t.chevalleySystem ht ((t.rationalRootSystem ht).weylGroupToPerm w γ) := by
  have hfold : ∀ i ∈ (t.rationalBase ht).support,
      ∀ j ∈ (t.rationalRootSystem ht).orbitIndices (rationalDiagramAut ht hσ) i, i ≠ j →
        (t.rationalRootSystem ht).pairing i j = 0 :=
    fun _ hi _ => pairing_rationalRootSystem_eq_zero_of_mem_orbitIndices ht hσ horth hi
  rw [(t.rationalRootSystem ht).fixedWeylGroup_eq_closure_simpleOrbitWeyl (t.rationalBase ht)
    (rationalDiagramAut ht hσ) hfold fun _ => rationalDiagramAut_indexEquiv_mem_support ht hσ]
    at hw
  induction hw using Subgroup.closure_induction generalizing γ with
  | mem v hv =>
    obtain ⟨j, rfl⟩ := hv
    refine ⟨diagramLieEquiv_chevalleySystem_simpleOrbitWeyl ht hσ horth hfold j.property,
      fun h => ?_⟩
    have h' := diagramLieEquiv_chevalleySystem_simpleOrbitWeyl ht hσ horth hfold j.property h
    rwa [← Equiv.Perm.mul_apply, ← map_mul, RootPairing.simpleOrbitWeyl_mul_self, map_one,
      Equiv.Perm.one_apply] at h'
  | one => rw [map_one, Equiv.Perm.one_apply]
  | mul u v _ _ hu hv =>
    rw [map_mul, Equiv.Perm.mul_apply]
    exact (hv γ).trans (hu _)
  | inv u _ hu =>
    have h := hu ((t.rationalRootSystem ht).weylGroupToPerm u⁻¹ γ)
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at h
    exact h.symm

/-- A pinned diagram automorphism whose node cycles are pairwise non-adjacent fixes the root
vector of every positive root fixed by its root permutation, in a simply laced type. -/
private theorem diagramLieEquiv_chevalleySystem_of_isPos (hsl : t.IsSimplyLaced)
    {α : Fin t.numRoots} (hpos : (t.rationalBase ht).IsPos α)
    (hα : t.diagramRootPerm ht hσ α = α) :
    t.diagramLieEquiv ht hσ (t.chevalleySystem ht α) = t.chevalleySystem ht α := by
  -- The root is the image of a simple root under a Weyl group element commuting with `σ`.
  obtain ⟨w, hw, i, hi, rfl⟩ :=
    (t.rationalRootSystem ht).exists_weylGroup_comm_and_mem_support_of_isPos (t.rationalBase ht)
      (rationalDiagramAut ht hσ)
      (((hasCartanType_rationalRootSystem t ht).isSimplyLaced_iff_of_valid ht).mpr hsl)
      (fun _ => rationalDiagramAut_indexEquiv_mem_support ht hσ)
      (fun _ hi _ => pairing_rationalRootSystem_eq_zero_of_mem_orbitIndices ht hσ horth hi) hpos
  -- That simple root is fixed by the root permutation, so its root vector is fixed.
  have hi' : t.diagramRootPerm ht hσ i = i := by
    have h := RootPairing.Equiv.indexEquiv_comm_of_commute (Commute.symm hw) i
    rw [rationalDiagramAut_indexEquiv, ← RootPairing.weylGroupToPerm_apply, hα,
      RootPairing.weylGroupToPerm_apply] at h
    exact ((w : (t.rationalRootSystem ht).Aut).indexEquiv.injective h).symm
  obtain ⟨a, rfl⟩ := exists_simpleIndex_eq_of_mem_support hi
  exact (diagramLieEquiv_chevalleySystem_weylGroupToPerm_iff ht hσ horth
    (RootPairing.mem_fixedWeylGroup_iff.mpr hw) _).mp
      ((diagramLieEquiv_chevalleySystem_eq_self_iff ht hσ).mpr
        ⟨hi', chevalleyDiagramSign_simpleIndex ht hσ a⟩)

/-- **A pinned diagram automorphism fixes the root vectors of the fixed roots.** If the nodes of
each cycle of the diagram symmetry `σ` are pairwise non-adjacent, the diagram automorphism of `σ`
fixes the named root vector `e_α` of every root `α` fixed by the root permutation of `σ`. This
fails for the chain reversal in type `A₂`, which negates the root vector of `α₁ + α₂`. -/
theorem diagramLieEquiv_chevalleySystem_eq_self_of_diagramRootPerm_eq {α : Fin t.numRoots}
    (hα : t.diagramRootPerm ht hσ α = α) :
    t.diagramLieEquiv ht hσ (t.chevalleySystem ht α) = t.chevalleySystem ht α := by
  by_cases hsl : t.IsSimplyLaced
  swap
  · -- Outside the simply laced types the only diagram symmetry is the identity.
    obtain rfl : σ = 1 := by
      simpa only [diagramSymmetry_eq_bot_of_not_isSimplyLaced hsl, Subgroup.mem_bot] using hσ
    rw [diagramLieEquiv_one, LieEquiv.refl_apply]
  by_cases hpos : (t.rationalBase ht).IsPos α
  · exact diagramLieEquiv_chevalleySystem_of_isPos ht hσ horth hsl hpos hα
  · -- The root vector of `-α` is fixed, and the sign agrees at opposite roots.
    have hneg : (t.rationalBase ht).IsPos ((t.simplyConnectedRootDatum ht).reflectionPerm α α) := by
      rw [← reflectionPerm_rationalRootSystem]
      exact (RootPairing.Base.IsPos.or_neg (t.rationalBase ht) α).resolve_left hpos
    have hp := (t.diagramAut ht hσ).toHom.indexEquiv_reflectionPerm α α
    simp only [diagramAut_indexEquiv, hα] at hp
    have h := (diagramLieEquiv_chevalleySystem_eq_self_iff ht hσ).mp
      (diagramLieEquiv_chevalleySystem_of_isPos ht hσ horth hsl hneg hp)
    rw [chevalleyDiagramSign_reflectionPerm_self] at h
    exact (diagramLieEquiv_chevalleySystem_eq_self_iff ht hσ).mpr ⟨hα, h.2⟩

/-- **The sign of a diagram symmetry at a fixed root is one.** If the nodes of each cycle of the
diagram symmetry `σ` are pairwise non-adjacent, then `chevalleyDiagramSign` is one at every root
fixed by the root permutation of `σ`. -/
theorem chevalleyDiagramSign_eq_one_of_diagramRootPerm_eq {α : Fin t.numRoots}
    (hα : t.diagramRootPerm ht hσ α = α) : t.chevalleyDiagramSign ht hσ α = 1 :=
  ((diagramLieEquiv_chevalleySystem_eq_self_iff ht hσ).mp
    (diagramLieEquiv_chevalleySystem_eq_self_of_diagramRootPerm_eq ht hσ horth hα)).2

/-- **The signs of a diagram symmetry multiply to one along an orbit of roots.** If the nodes of
each cycle of the diagram symmetry `σ` are pairwise non-adjacent and `n` steps of the root
permutation of `σ` return the root `α` to itself, then the signs of `σ` at the first `n` roots of
the orbit of `α` multiply to one. Here `σ ^ n` need not be the identity. -/
theorem prod_range_chevalleyDiagramSign_iterate_eq_one_of_iterate_eq {n : ℕ}
    {α : Fin t.numRoots} (hα : (⇑(t.diagramRootPerm ht hσ))^[n] α = α) :
    ∏ i ∈ Finset.range n,
      t.chevalleyDiagramSign ht hσ ((⇑(t.diagramRootPerm ht hσ))^[i] α) = 1 := by
  rw [← chevalleyDiagramSign_pow]
  refine chevalleyDiagramSign_eq_one_of_diagramRootPerm_eq ht (t.diagramSymmetry.pow_mem hσ n)
    (fun i j hij => horth i j hij.of_pow) ?_
  rw [diagramRootPerm_pow, ← Equiv.Perm.iterate_eq_pow]
  exact hα

end

end TauCeti.DynkinType
