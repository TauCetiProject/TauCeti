/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Quotient
public import TauCeti.Topology.Algebra.Group.Tower
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.KrullTopology
import Mathlib.Algebra.AlgebraicCard
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Order.PartialSups
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The Galois group of an increasing union as the limit of a tower

Let `K₀ ≤ K₁ ≤ K₂ ≤ ⋯` be normal subextensions of a field extension `Ω / k` with union `Ω`. The
restriction maps make the groups `Gal(Kₙ/k)` a tower of groups, and `Gal(Ω/k)` with its Krull
topology is the limit of this tower. If `k` is countable, for instance a number field, and `Ω / k`
is Galois, there is such a sequence in which every `Kₙ / k` is finite.

So a tower of topological groups `Gₙ` over the groups `Gal(Kₙ/k)` gives a continuous homomorphism
from the limit of the `Gₙ` to `Gal(Ω/k)`, whose range is dense if every `Gₙ → Gal(Kₙ/k)` is
surjective. The global Weil group of a number field and its map to the absolute Galois group are of
this form: there `Gₙ` is the relative Weil group of `Kₙ / k`.

## Main definitions

* `IntermediateField.galoisGroupTower`: the tower of the groups `Gal(Kₙ/k)`.
* `IntermediateField.galoisGroupEquivLim`: the isomorphism of topological groups from `Gal(Ω/k)`
  to the limit of this tower.
* `TauCeti.GroupTower.Hom.limToGaloisGroup`: the continuous homomorphism to `Gal(Ω/k)` from the
  limit of a tower over the groups `Gal(Kₙ/k)`.

## Main statements

* `TauCeti.GroupTower.Hom.denseRange_limToGaloisGroup`: this homomorphism has dense range if the
  tower has surjective transition maps and maps onto the groups `Gal(Kₙ/k)`.
* `FiniteGaloisIntermediateField.exists_orderHom_iSup_eq_top`: a Galois extension of a countable
  field is the union of an increasing sequence of finite Galois subextensions.

## References

* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1, for the Weil group as such a limit.
-/

public section

open TauCeti

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

namespace IntermediateField

variable (K : ℕ → IntermediateField k Ω) [∀ n, Normal k (K n)] (hK : Monotone K)

/-- The tower of the Galois groups `Gal(Kₙ/k)` of an increasing sequence of normal subextensions
of `Ω / k`, with the restriction maps as transition maps. -/
noncomputable def galoisGroupTower : GroupTower fun n ↦ Gal(K n/k) :=
  fun n ↦ (inclusion (hK n.le_succ)).restrictNormalHom

theorem galoisGroupTower_def (n : ℕ) :
    galoisGroupTower K hK n = (inclusion (hK n.le_succ)).restrictNormalHom :=
  (rfl)

/-- The composite transition maps of the tower of Galois groups are the restriction maps. -/
@[simp]
theorem transition_galoisGroupTower {m n : ℕ} (h : m ≤ n) :
    (galoisGroupTower K hK).transition h = (inclusion (hK h)).restrictNormalHom := by
  induction n, h using Nat.le_induction with
  | base =>
    ext σ x
    simp [← (inclusion_injective (hK le_rfl)).eq_iff]
  | succ n h ih =>
    ext1 σ
    rw [GroupTower.transition_succ _ h, ih, MonoidHom.comp_apply, galoisGroupTower_def,
      restrictNormalHom_inclusion_restrictNormalHom_inclusion]

/-- The transition maps of the tower of Galois groups are surjective. -/
theorem galoisGroupTower_surjective (n : ℕ) : Function.Surjective (galoisGroupTower K hK n) :=
  AlgHom.restrictNormalHom_surjective _

/-- The transition maps of the tower of Galois groups are continuous. -/
theorem continuous_galoisGroupTower (n : ℕ) : Continuous (galoisGroupTower K hK n) :=
  (AlgHom.isQuotientMap_restrictNormalHom _).continuous

/-- The homomorphism from `Gal(Ω/k)` to the limit of the tower of the groups `Gal(Kₙ/k)`. -/
private noncomputable def galoisGroupToLim : Gal(Ω/k) →* (galoisGroupTower K hK).lim :=
  GroupTower.lift _ (fun n ↦ AlgEquiv.restrictNormalHom (K n)) fun n σ ↦
    restrictNormalHom_inclusion (hK n.le_succ) σ

private theorem proj_galoisGroupToLim (σ : Gal(Ω/k)) (n : ℕ) :
    (galoisGroupTower K hK).proj n (galoisGroupToLim K hK σ) =
      AlgEquiv.restrictNormalHom (K n) σ :=
  (GroupTower.proj_apply _ n _).trans (GroupTower.coe_lift_apply _ _ _ σ n)

private theorem continuous_galoisGroupToLim : Continuous (galoisGroupToLim K hK) :=
  GroupTower.continuous_lift _ _ _ fun n ↦ InfiniteGalois.restrictNormalHom_continuous (K n)

variable {K}

private theorem galoisGroupToLim_injective (h : ⨆ n, K n = ⊤) :
    Function.Injective (galoisGroupToLim K hK) := by
  refine (injective_iff_map_eq_one _).mpr fun σ hσ ↦ AlgEquiv.ext fun x ↦ ?_
  obtain ⟨n, hn⟩ := (mem_iSup_of_directed hK.directed_le).mp (h ▸ mem_top : x ∈ ⨆ n, K n)
  have hσn := proj_galoisGroupToLim K hK σ n
  rw [hσ, map_one, eq_comm, ← MonoidHom.mem_ker, restrictNormalHom_ker] at hσn
  exact hσn ⟨x, hn⟩

private theorem galoisGroupToLim_bijective (h : ⨆ n, K n = ⊤) :
    Function.Bijective (galoisGroupToLim K hK) := by
  have : Normal k Ω := Normal.of_algEquiv (h := h ▸ normal_iSup k Ω K) topEquiv
  -- The range is dense, because `Gal(Ω/k) → Gal(Kₙ/k)` is surjective, and it is compact.
  have hd : DenseRange (galoisGroupToLim K hK) :=
    GroupTower.denseRange_of_denseRange_proj _ (continuous_galoisGroupTower K hK) fun n ↦ by
      simp_rw [proj_galoisGroupToLim]
      exact (AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := K n) Ω).denseRange
  have hc := (isCompact_range (continuous_galoisGroupToLim K hK)).isClosed
  exact ⟨galoisGroupToLim_injective hK h,
    Set.range_eq_univ.mp (hc.closure_eq.symm.trans hd.closure_range)⟩

/-- **The Galois group of an increasing union is the limit of the Galois groups.** If normal
subextensions `K₀ ≤ K₁ ≤ ⋯` of a field extension `Ω / k` have union `Ω`, restriction to the `Kₙ`
is an isomorphism of topological groups from `Gal(Ω/k)` to the limit of the tower of the groups
`Gal(Kₙ/k)`. -/
noncomputable def galoisGroupEquivLim (h : ⨆ n, K n = ⊤) :
    Gal(Ω/k) ≃ₜ* (galoisGroupTower K hK).lim :=
  have : Normal k Ω := Normal.of_algEquiv (h := h ▸ normal_iSup k Ω K) topEquiv
  let e := MulEquiv.ofBijective _ (galoisGroupToLim_bijective hK h)
  have hc : Continuous e := continuous_galoisGroupToLim K hK
  { e with
    continuous_toFun := hc
    continuous_invFun := hc.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) }

@[simp]
theorem coe_galoisGroupEquivLim_apply (h : ⨆ n, K n = ⊤) (σ : Gal(Ω/k)) (n : ℕ) :
    (galoisGroupEquivLim hK h σ : ∀ n, Gal(K n/k)) n = AlgEquiv.restrictNormalHom (K n) σ :=
  (GroupTower.proj_apply _ n _).symm.trans (proj_galoisGroupToLim K hK σ n)

@[simp]
theorem restrictNormalHom_galoisGroupEquivLim_symm_apply (h : ⨆ n, K n = ⊤)
    (g : (galoisGroupTower K hK).lim) (n : ℕ) :
    AlgEquiv.restrictNormalHom (K n) ((galoisGroupEquivLim hK h).symm g) =
      (g : ∀ n, Gal(K n/k)) n := by
  rw [← coe_galoisGroupEquivLim_apply hK h, ContinuousMulEquiv.apply_symm_apply]

end IntermediateField

namespace TauCeti.GroupTower.Hom

variable {K : ℕ → IntermediateField k Ω} [∀ n, Normal k (K n)] {hK : Monotone K}
  {G : ℕ → Type*} [∀ n, Group (G n)] [∀ n, TopologicalSpace (G n)] {r : GroupTower G}

/-- Let `K₀ ≤ K₁ ≤ ⋯` be normal subextensions of `Ω / k` with union `Ω`. A morphism `f` from a tower
of topological groups `Gₙ` to the tower of the groups `Gal(Kₙ/k)`, with continuous components,
induces a continuous homomorphism from the limit of the `Gₙ` to `Gal(Ω/k)`. -/
noncomputable def limToGaloisGroup (f : Hom r (IntermediateField.galoisGroupTower K hK))
    (hf : ∀ n, Continuous (f.app n)) (h : ⨆ n, K n = ⊤) : r.lim →ₜ* Gal(Ω/k) :=
  (IntermediateField.galoisGroupEquivLim hK h).symm.toContinuousMonoidHom.comp
    ⟨f.limMap, f.continuous_limMap hf⟩

variable (f : Hom r (IntermediateField.galoisGroupTower K hK)) (hf : ∀ n, Continuous (f.app n))
  (h : ⨆ n, K n = ⊤)

/-- The restriction to `Kₙ` of the image of `g` in `Gal(Ω/k)` is the image of the `n`-th coordinate
of `g`. -/
@[simp]
theorem restrictNormalHom_limToGaloisGroup (g : r.lim) (n : ℕ) :
    AlgEquiv.restrictNormalHom (K n) (f.limToGaloisGroup hf h g) =
      f.app n ((g : ∀ n, G n) n) :=
  (IntermediateField.restrictNormalHom_galoisGroupEquivLim_symm_apply hK h _ n).trans
    (f.coe_limMap_apply g n)

/-- The kernel of the homomorphism to `Gal(Ω/k)` consists of the families whose coordinates are in
the kernels of the homomorphisms to the groups `Gal(Kₙ/k)`. -/
theorem mem_ker_limToGaloisGroup_iff {g : r.lim} :
    g ∈ (f.limToGaloisGroup hf h : r.lim →* Gal(Ω/k)).ker ↔
      ∀ n, r.proj n g ∈ (f.app n).ker := by
  rw [← f.mem_ker_limMap_iff, MonoidHom.mem_ker, MonoidHom.mem_ker]
  exact (IntermediateField.galoisGroupEquivLim hK h).symm.map_eq_one_iff

/-- **The homomorphism from the limit of a tower to `Gal(Ω/k)` has dense range** if the tower has
surjective transition maps and its groups map onto the groups `Gal(Kₙ/k)`. -/
theorem denseRange_limToGaloisGroup (hr : ∀ n, Function.Surjective (r n))
    (hs : ∀ n, Function.Surjective (f.app n)) : DenseRange (f.limToGaloisGroup hf h) :=
  (IntermediateField.galoisGroupEquivLim hK h).symm.surjective.denseRange.comp
    (f.denseRange_limMap hr (IntermediateField.continuous_galoisGroupTower K hK)
      fun n ↦ (hs n).denseRange)
    (IntermediateField.galoisGroupEquivLim hK h).symm.continuous

end TauCeti.GroupTower.Hom

/-- **A Galois extension of a countable field is the union of an increasing sequence of finite
Galois subextensions.** -/
theorem FiniteGaloisIntermediateField.exists_orderHom_iSup_eq_top (k Ω : Type*) [Field k]
    [Field Ω] [Algebra k Ω] [Countable k] [IsGalois k Ω] :
    ∃ K : ℕ →o FiniteGaloisIntermediateField k Ω,
      ⨆ n, (K n : IntermediateField k Ω) = ⊤ := by
  have : Countable Ω := Set.countable_univ_iff.mp <|
    (Algebraic.countable k Ω).mono fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨e, he⟩ := exists_surjective_nat Ω
  refine ⟨partialSups fun n ↦ adjoin k {e n}, eq_top_iff.mpr fun x _ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := he x
  exact le_iSup (fun n ↦ (partialSups (fun n ↦ adjoin k {e n}) n : IntermediateField k Ω)) n
    (le_partialSups (fun n ↦ adjoin k {e n}) n (subset_adjoin k {e n} rfl))
