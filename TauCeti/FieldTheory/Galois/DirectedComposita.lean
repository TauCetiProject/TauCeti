/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.FieldTheory.Galois.SimpleComposita
import Mathlib.Algebra.Algebra.Subalgebra.Directed

/-!
# Galois groups of directed composita

Let `K i` be a family of normal subextensions of `Ω / k`. Restriction to the members embeds the
Galois group of the compositum `⨆ i, K i` into `∏ i, Gal(K i / k)`
(`IntermediateField.restrictNormalHomISupPi_injective`), and its image consists of families that
are compatible under restriction: if `K i ≤ K j`, restricting the `j`-th component to `K i` gives
the `i`-th one. When the family is directed, every compatible family is attained: the compositum
is then the union of the `K i`, and a compatible family glues to an automorphism of it.

This identifies the Galois group of a directed union of normal extensions, such as an increasing
tower of ray class fields, with the inverse limit of the Galois groups of its members.

## Main results

* `IntermediateField.exists_restrictNormalHomISupPi_eq`: over a directed family, every family of
  automorphisms compatible under restriction is the restriction of an automorphism of the
  compositum.
* `IntermediateField.exists_restrictNormalHomISupPi_eq_of_monotone`: the same for an increasing
  family over a directed preorder, where compatibility is only asked along the order.
* `IntermediateField.mem_range_restrictNormalHomISupPi_iff`: over a directed family, the image of
  restriction consists exactly of the compatible families.
* `IntermediateField.hasBasis_nhds_one_ker_restrictNormalHomISupPi`: for a directed family of
  finite-dimensional members, the kernels of restriction to the members form a basis of
  neighbourhoods of the identity, so that the Krull topology is the inverse-limit topology.
* `IntermediateField.restrictNormalHom_inclusion_restrictNormalHom_inclusion`: restriction along
  inclusions of intermediate fields is transitive.
-/

public section

namespace IntermediateField

variable {k Ω ι : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **Restriction along inclusions is transitive**: for normal subextensions `E ≤ F ≤ G` of
`Ω / k`, restricting from `G` to `F` and then to `E` is restricting from `G` to `E`. -/
theorem restrictNormalHom_inclusion_restrictNormalHom_inclusion {E F G : IntermediateField k Ω}
    [Normal k E] [Normal k F] (hEF : E ≤ F) (hFG : F ≤ G) (σ : Gal(G/k)) :
    (inclusion hEF).restrictNormalHom ((inclusion hFG).restrictNormalHom σ) =
      (inclusion (hEF.trans hFG)).restrictNormalHom σ := by
  rw [AlgHom.restrictNormalHom_restrictNormalHom]
  congr 2

variable {K : ι → IntermediateField k Ω} [∀ i, Normal k (K i)]

/-- The restrictions of an automorphism of the compositum `⨆ i, K i` to its members are
compatible under restriction between members. -/
theorem restrictNormalHom_inclusion_restrictNormalHomISupPi (τ : Gal(↥(⨆ i, K i)/k))
    {i j : ι} (h : K i ≤ K j) :
    (inclusion h).restrictNormalHom (restrictNormalHomISupPi K τ j) =
      restrictNormalHomISupPi K τ i := by
  rw [restrictNormalHomISupPi_apply, restrictNormalHomISupPi_apply,
    restrictNormalHom_inclusion_restrictNormalHom_inclusion]

/-- **Compatible automorphisms of a directed family glue.** If the normal subextensions `K i` of
`Ω / k` form a directed family, a family of automorphisms `σ i` of the `K i` that is compatible
under restriction is the family of restrictions of an automorphism of the compositum
`⨆ i, K i`. -/
theorem exists_restrictNormalHomISupPi_eq (dir : Directed (· ≤ ·) K) {σ : ∀ i, Gal(K i/k)}
    (hσ : ∀ i j (h : K i ≤ K j), (inclusion h).restrictNormalHom (σ j) = σ i) :
    ∃ τ : Gal(↥(⨆ i, K i)/k), restrictNormalHomISupPi K τ = σ := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, funext isEmptyElim⟩
  -- The embeddings `K i → Ω` given by the `σ i` agree on overlaps, so they glue to an embedding
  -- of the directed union `⨆ i, K i`, which lands in `⨆ i, K i`.
  let f (i : ι) : (K i).toSubalgebra →ₐ[k] Ω := (K i).val.comp (σ i : K i →ₐ[k] K i)
  have hf (i j : ι) (h : (K i).toSubalgebra ≤ (K j).toSubalgebra) :
      f i = (f j).comp (Subalgebra.inclusion h) := by
    ext x
    have hx := (inclusion (E := K i) (F := K j) h).restrictNormalHom_commutes (σ j) x
    rw [hσ i j h] at hx
    exact congrArg Subtype.val hx
  have hdir : Directed (· ≤ ·) fun i ↦ (K i).toSubalgebra :=
    dir.mono_comp _ fun _ _ h ↦ h
  let F := Subalgebra.iSupLift (fun i ↦ (K i).toSubalgebra) hdir f hf (⨆ i, K i).toSubalgebra
    (toSubalgebra_iSup_of_directed dir).le
  have hF (x : ↥(⨆ i, K i)) : F x ∈ (⨆ i, K i).toSubalgebra := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by rw [← coe_iSup_of_directed dir]; exact x.property)
    have hFx : F x = f i ⟨x, hi⟩ :=
      Subalgebra.iSupLift_of_mem (fun i ↦ (K i).toSubalgebra) (dir := hdir) (hf := hf) x hi
    rw [hFx]
    exact le_iSup K i (σ i ⟨x, hi⟩).property
  let φ : ↥(⨆ i, K i) →ₐ[k] ↥(⨆ i, K i) := F.codRestrict (⨆ i, K i).toSubalgebra hF
  refine ⟨AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ), funext fun i ↦ ?_⟩
  rw [restrictNormalHomISupPi_apply, AlgHom.restrictNormalHom_eq_iff]
  intro x
  apply Subtype.ext
  exact Subalgebra.iSupLift_mk (fun i ↦ (K i).toSubalgebra) (dir := hdir) (hf := hf) x _

/-- **The Galois group of a directed compositum is the inverse limit of its members'.** For a
directed family of normal subextensions `K i` of `Ω / k`, a family of automorphisms of the `K i`
is the family of restrictions of an automorphism of `⨆ i, K i` exactly when it is compatible
under restriction. -/
theorem mem_range_restrictNormalHomISupPi_iff (dir : Directed (· ≤ ·) K)
    {σ : ∀ i, Gal(K i/k)} :
    σ ∈ (restrictNormalHomISupPi K).range ↔
      ∀ i j (h : K i ≤ K j), (inclusion h).restrictNormalHom (σ j) = σ i := by
  refine ⟨?_, fun hσ ↦ exists_restrictNormalHomISupPi_eq dir hσ⟩
  rintro ⟨τ, rfl⟩ i j h
  exact restrictNormalHom_inclusion_restrictNormalHomISupPi τ h

/-- **Compatible automorphisms of an increasing family glue.** For a monotone family of normal
subextensions `K i` of `Ω / k` over a directed preorder, a family of automorphisms `σ i` of the
`K i` such that `σ j` restricts to `σ i` whenever `i ≤ j` is the family of restrictions of an
automorphism of the compositum `⨆ i, K i`. -/
theorem exists_restrictNormalHomISupPi_eq_of_monotone [Preorder ι] [IsDirected ι (· ≤ ·)]
    (hK : Monotone K) {σ : ∀ i, Gal(K i/k)}
    (hσ : ∀ ⦃i j⦄ (h : i ≤ j), (inclusion (hK h)).restrictNormalHom (σ j) = σ i) :
    ∃ τ : Gal(↥(⨆ i, K i)/k), restrictNormalHomISupPi K τ = σ := by
  refine exists_restrictNormalHomISupPi_eq hK.directed_le fun i j h ↦ ?_
  -- Compare both `σ i` and `σ j` with the restrictions of `σ l` for a common upper bound `l`.
  obtain ⟨l, hil, hjl⟩ := directed_of (· ≤ ·) i j
  rw [← hσ hil, ← hσ hjl, restrictNormalHom_inclusion_restrictNormalHom_inclusion]

open Topology in
/-- **The Krull topology of a directed compositum is the inverse-limit topology.** For a directed
family of finite-dimensional normal subextensions `K i` of `Ω / k`, the kernels of restriction to
the members form a basis of neighbourhoods of the identity in `Gal((⨆ i, K i) / k)`. -/
theorem hasBasis_nhds_one_ker_restrictNormalHomISupPi [Nonempty ι] [∀ i, FiniteDimensional k (K i)]
    (dir : Directed (· ≤ ·) K) :
    (𝓝 (1 : Gal(↥(⨆ i, K i)/k))).HasBasis (fun _ : ι ↦ True)
      fun i ↦ ((inclusion (le_iSup K i)).restrictNormalHom.ker : Set Gal(↥(⨆ i, K i)/k)) := by
  -- The kernel of restriction to `K i` fixes the image `R i` of `K i` in the compositum, and
  -- every finite-dimensional subextension of the compositum lies in some `R i`.
  let R (i : ι) : IntermediateField k ↥(⨆ i, K i) := (inclusion (le_iSup K i)).fieldRange
  have hR (i : ι) : FiniteDimensional k (R i) :=
    Module.Finite.equiv (inclusion (le_iSup K i)).equivFieldRange.toLinearEquiv
  refine ⟨fun s ↦ ?_⟩
  simp_rw [krullTopology_mem_nhds_one_iff, AlgHom.ker_restrictNormalHom, true_and]
  refine ⟨fun ⟨E, hE, hEs⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨R i, hR i, hi⟩⟩
  -- `E` is a compact element of the lattice of subspaces, below the directed union of the `R i`.
  have hcomp : IsCompactElement (Subalgebra.toSubmodule E.toSubalgebra) :=
    (Submodule.fg_iff_compact _).mp (Module.Finite.iff_fg.mp hE)
  have hdirR : DirectedOn (· ≤ ·)
      (Set.range fun i ↦ Subalgebra.toSubmodule (R i).toSubalgebra) := by
    have hmono {i j : ι} (hij : K i ≤ K j) : R i ≤ R j := by
      rintro _ ⟨y, rfl⟩
      exact ⟨inclusion hij y, rfl⟩
    refine directedOn_range.mpr fun i j ↦ ?_
    obtain ⟨l, hil, hjl⟩ := dir i j
    exact ⟨l, fun x hx ↦ hmono hil hx, fun x hx ↦ hmono hjl hx⟩
  have hle : Subalgebra.toSubmodule E.toSubalgebra ≤
      sSup (Set.range fun i ↦ Subalgebra.toSubmodule (R i).toSubalgebra) := fun x _ ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
      (by rw [← coe_iSup_of_directed dir]; exact x.property : (x : Ω) ∈ ⋃ i, (K i : Set Ω))
    rw [sSup_range]
    exact Submodule.mem_iSup_of_mem i ⟨⟨x, hi⟩, rfl⟩
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).mp hcomp _
    (Set.range_nonempty _) hdirR hle
  exact ⟨j, (SetLike.coe_subset_coe.mpr (fixingSubgroup_antitone fun x hx ↦ hj hx)).trans hEs⟩

end IntermediateField
