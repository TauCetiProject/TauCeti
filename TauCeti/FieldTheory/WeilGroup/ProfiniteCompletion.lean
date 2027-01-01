/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.WeilGroup.Topology
import TauCeti.FieldTheory.Finite.SepClosedSubfield
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.FieldTheory.KrullTopology
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.GroupTheory.CrossedCocycle.DenseExtension
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Degree
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# The Galois group as the profinite completion of the Weil group

Let `k` be a finite field, `F` a field over `k` with finitely many constants, for instance the
function field of a curve over `k`, and `E` a normal extension of `F` whose field of constants is
separably closed, for instance a separable closure. The topology of the Weil group `W` of `E / F` is
finer than the subspace topology of `Gal(E/F)`. This file proves that the two have the same open
subgroups of finite index. In other words, `Gal(E/F)` is the profinite completion of `W` with
respect to its open subgroups of finite index, and every continuous homomorphism from `W` to a
profinite group extends to `Gal(E/F)`.

The point is that the degree of an element of `W` close to `1` in `Gal(E/F)` is divisible by any
given integer. This needs that `k` has extensions of all degrees in `E`. If the constants of `E` are
the union of the extensions of `k` of degree `2 ^ i`, then the degree extends to a homomorphism from
`Gal(E/F)` to the `2`-adic integers, and the elements of `W` of degree divisible by `3` form an open
subgroup of index `3` that is dense in `Gal(E/F)`.

## Main results

* `TauCeti.WeilGroup.exists_openSubgroup_comap_toGal_eq`: an open subgroup of finite index in the
  Weil group is the preimage of an open subgroup of `Gal(E/F)`.
* `TauCeti.WeilGroup.exists_fixingSubgroup_comap_toGal_eq`: it is the Weil group of `E / M` for a
  finite separable extension `M / F` in `E`.
* `TauCeti.WeilGroup.exists_continuous_comp_toGal_eq`: a continuous homomorphism from the Weil group
  to a profinite group extends to `Gal(E/F)`.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and `L`-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Amer. Math. Soc., 1979, Section 1.
-/

public section

open SemidirectProduct Topology

namespace TauCeti

variable (k : Type*) {F E : Type*} [Field k] [Fintype k] [Field F] [Field E] [Algebra F E]
  [Algebra k E] [IsSepClosed (algebraicClosure k E)]

/-- **The Weil degree is divisible near the identity.** If the constants of `E` are separably
closed, then for every `n ≠ 0` all Weil degrees of elements of `Gal(E/F)` close to `1` are divisible
by `n`. -/
theorem exists_mem_nhds_one_forall_hasWeilDegree_dvd {n : ℕ} (hn : n ≠ 0) :
    ∃ V ∈ 𝓝 (1 : Gal(E/F)), ∀ τ ∈ V, ∀ m, HasWeilDegree k τ m → (n : ℤ) ∣ m.toAdd := by
  obtain ⟨S, hS, h⟩ := exists_finite_forall_frobeniusAlgEquivOfAlgebraic_zpow_dvd k
    (algebraicClosure k E) hn
  refine ⟨⋂ c ∈ S, {τ | τ c = c}, (Filter.biInter_mem hS).2 fun c _ ↦ ?_, fun τ hτ m hm ↦ ?_⟩
  · have hc : IsIntegral F (c : E) :=
      (mem_algebraicClosure_iff'.1 c.property).map_of_finite (RingHom.id E)
    exact (hc.isLocallyConstant_apply.isOpen_fiber _).mem_nhds (by simp)
  · rw [← Int.dvd_neg]
    refine h _ fun c hc ↦ Subtype.ext ?_
    rw [← hasWeilDegree_def.1 hm c]
    exact Set.mem_iInter₂.1 hτ c hc

namespace WeilGroup

variable {k}

/-- An open subgroup of finite index in the Weil group contains the preimage of a neighbourhood of
`1` in `Gal(E/F)`. This is the hypothesis of the extension theorems for dense homomorphisms, such as
`TauCeti.CrossedCocycle.exists_continuous_comap_eq_of_denseRange`. -/
theorem exists_mem_nhds_one_preimage_toGal_subset {U : Subgroup (WeilGroup k F E)}
    (hU : IsOpen (U : Set (WeilGroup k F E))) [U.FiniteIndex] :
    ∃ V ∈ 𝓝 (1 : Gal(E/F)), toGal k F E ⁻¹' V ⊆ U := by
  obtain ⟨V, hV⟩ := (isEmbedding_toGal_prod_degree k F E).isInducing.exists_openSubgroup_comap_le
    (fun n hn ↦ by
      obtain ⟨V, hV, h⟩ := exists_mem_nhds_one_forall_hasWeilDegree_dvd (F := F) (E := E) k hn
      exact ⟨V, hV, fun w hw ↦ h _ hw _ (hasWeilDegree_degree w)⟩) hU
  exact ⟨V, V.mem_nhds_one, hV⟩

variable [Normal F E]

/-- **Open subgroups of finite index in the Weil group** are preimages of open subgroups of
`Gal(E/F)`. -/
theorem exists_openSubgroup_comap_toGal_eq {U : Subgroup (WeilGroup k F E)}
    (hU : IsOpen (U : Set (WeilGroup k F E))) [U.FiniteIndex] :
    ∃ V : OpenSubgroup Gal(E/F), V.toSubgroup.comap (toGal k F E) = U := by
  obtain ⟨V, hV, hVU⟩ := exists_mem_nhds_one_preimage_toGal_subset hU
  -- If `N` is an open normal subgroup contained in `V`, then `U` is the preimage of `N * U`.
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
    (mem_interior_iff_mem_nhds.2 hV)
  refine ⟨⟨N.toSubgroup ⊔ U.map (toGal k F E), Subgroup.isOpen_mono le_sup_left N.isOpen⟩,
    le_antisymm (fun w hw ↦ ?_) fun w hw ↦ Subgroup.mem_sup_right ⟨w, hw, rfl⟩⟩
  obtain ⟨n, hn, _, ⟨u, hu, rfl⟩, h⟩ := Subgroup.mem_sup_of_normal_left.1 hw
  have hn' : toGal k F E (w * u⁻¹) = n := by simp [← h]
  have hwu : w * u⁻¹ ∈ U := hVU (Set.mem_preimage.2 (interior_subset (hN (hn' ▸ hn))))
  simpa using mul_mem hwu hu

/-- **Open subgroups of finite index in the Weil group are Weil groups of finite extensions**: such
a subgroup consists of the elements that fix a finite separable extension `M` of `F` in `E`. -/
theorem exists_fixingSubgroup_comap_toGal_eq {U : Subgroup (WeilGroup k F E)}
    (hU : IsOpen (U : Set (WeilGroup k F E))) [U.FiniteIndex] :
    ∃ M : IntermediateField F E, FiniteDimensional F M ∧ Algebra.IsSeparable F M ∧
      M.fixingSubgroup.comap (toGal k F E) = U := by
  obtain ⟨V, hV⟩ := exists_openSubgroup_comap_toGal_eq hU
  -- `M` is the separable part of the fixed field of `V`. It lies in that of every finite extension
  -- whose fixing subgroup is contained in `V`.
  obtain ⟨N, hN, -, hNV⟩ := (krullTopology_mem_nhds_one_iff_of_normal F E _).1 V.mem_nhds_one
  have hMN : .fixedField V.toSubgroup ⊓ separableClosure F E ≤ N := by
    refine le_trans ?_ (inf_le_left : N ⊓ separableClosure F E ≤ N)
    rw [← IntermediateField.fixedField_fixingSubgroup_inf_separableClosure
      (inf_le_right : N ⊓ separableClosure F E ≤ _),
      IntermediateField.fixingSubgroup_inf_separableClosure]
    exact inf_le_inf_right _ (IntermediateField.fixedField_le hNV)
  refine ⟨.fixedField V.toSubgroup ⊓ separableClosure F E,
    Module.Finite.of_injective (IntermediateField.inclusion hMN).toLinearMap
      (IntermediateField.inclusion hMN).injective,
    (le_separableClosure_iff F E _).1 inf_le_right, ?_⟩
  rw [IntermediateField.fixingSubgroup_inf_separableClosure, fixingSubgroup_fixedField V.isClosed,
    hV]

/-- **Extension to the Galois group.** A continuous homomorphism from the Weil group to a profinite
group is the restriction of a continuous homomorphism from `Gal(E/F)`. -/
theorem exists_continuous_comp_toGal_eq [Algebra k F] [IsScalarTower k F E]
    [FiniteDimensional k (algebraicClosure k F)] {P : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    {φ : WeilGroup k F E →* P} (hφ : Continuous φ) :
    ∃ Φ : Gal(E/F) →* P, Continuous Φ ∧ Φ.comp (toGal k F E) = φ := by
  -- Homomorphisms are crossed cocycles for the trivial action.
  have : IsTopologicalGroup (P ⋊[(1 : Gal(E/F) →* MulAut P)] Gal(E/F)) :=
    isTopologicalGroup_of_continuous_action continuous_snd
  let c : CrossedCocycle ((1 : Gal(E/F) →* MulAut P).comp (toGal k F E)) :=
    (CrossedCocycle.equivMonoidHom.symm φ).comapOfEq (.id _) (by simp)
  have hc (w : WeilGroup k F E) : c w = φ w := by simp [c]
  obtain ⟨c', hc', h⟩ := CrossedCocycle.exists_continuous_comap_eq_of_denseRange (c := c)
    (denseRange_toGal k F E) (fun _ hU _ ↦ exists_mem_nhds_one_preimage_toGal_subset hU)
    (hφ.congr fun w ↦ (hc w).symm) isCompact_univ
    (isTotallyDisconnected_of_totallyDisconnectedSpace _) fun _ ↦ Set.mem_univ _
  refine ⟨CrossedCocycle.equivMonoidHom c', hc'.congr fun σ ↦ by simp, MonoidHom.ext fun w ↦ ?_⟩
  have hw := DFunLike.congr_fun h w
  rw [CrossedCocycle.comap_apply, hc] at hw
  simpa using hw

end WeilGroup

end TauCeti
