/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid.Defs
public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.NumberTheory.HeckeRing.Basic
public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.GroupTheory.Commensurable
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Subgroups commensurated by the whole group

A subgroup `U` of a group `G` commensurated by every element of `G` is the same as a Hecke triple
`IsHeckeTriple (⊤ : Submonoid G) U U`. The basic sources of such subgroups are the compact
open subgroups of a topological group (`IsHeckeTriple.top_of_isCompact_of_isOpen`), the normal
subgroups (`IsHeckeTriple.top_of_normal`) and the finite subgroups
(`IsHeckeTriple.top_of_finite`). For such `U` the point stabilizers of `G ⧸ U` have finite
orbits (`TauCeti.FiniteStabilizerOrbits.of_isHeckeTriple`), so the Hecke algebra of level
`U` (`TauCeti.HeckeAlgebraLevel`) is an algebra.

## Main results

* `IsHeckeTriple.top_of_isCosetSystem`: finite coset systems for a family of double cosets
  covering the group imply commensurability.
* `IsHeckeTriple.top_of_isCompact_of_isOpen`: a compact open subgroup of a topological group is
  commensurated by the whole group.
* `IsHeckeTriple.top_of_isCompact_of_isOpen_of_isCompact_of_isOpen` allows two different
  compact open levels.
  Both results only require separate continuity of multiplication.
* `IsHeckeTriple.of_le_normalizer`: a subgroup and a monoid containing it that normalizes it form a
  Hecke pair.
* `IsHeckeTriple.top_of_normal`, `IsHeckeTriple.top_of_finite`: a normal subgroup and a finite
  subgroup are commensurated by the whole group.
* `IsHeckeTriple.finite_decompQuotient_top`: for `U` commensurated by `G`, the decomposition
  quotient `DecompQuotient U U g` is finite at every `g : G`.
* `TauCeti.FiniteStabilizerOrbits.of_isHeckeTriple`: for `U` commensurated by `G`, the point
  stabilizers of `G ⧸ U` have finite orbits.
-/

public section

open MulAction DoubleCoset

/-- Every subgroup forms a Hecke pair with its commensurator, the largest possible ambient
monoid for this level. -/
instance Subgroup.isHeckeTriple_commensurator {G : Type*} [Group G] (H : Subgroup G) :
    IsHeckeTriple (Subgroup.Commensurable.commensurator H).toSubmonoid H H :=
  .of_diagonal (Subgroup.le_commensurator H) le_rfl

/-- If a family of double cosets covers the group and each admits a finite coset system,
the whole group commensurates `K`. -/
theorem IsHeckeTriple.top_of_isCosetSystem {G : Type*} [Group G] {K : Subgroup G}
    {J : Type*} (γ : J → G) (hγ : ∀ g, ∃ j, g ∈ doubleCoset (γ j) K K)
    {ι : J → Type*} [∀ j, Finite (ι j)] {r : ∀ j, ι j → G}
    (hr : ∀ j, K.IsCosetSystem K (γ j) (r j)) : IsHeckeTriple (⊤ : Submonoid G) K K := by
  refine .of_diagonal le_top ?_
  rw [Subgroup.Commensurable.commensurator_eq_top_iff.mpr ?_, Subgroup.top_toSubmonoid]
  intro g
  obtain ⟨j, hj⟩ := hγ g
  rw [← Subgroup.toConjAct_smul_eq_mulAut_conj_smul]
  exact ((Subgroup.isCosetSystem_congr_of_mem hj).mpr (hr j)).isFiniteRelIndex

/-- **A compact open subgroup and the whole group form a Hecke pair**: every element of the group
commensurates a compact open subgroup. -/
theorem IsHeckeTriple.top_of_isCompact_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {U : Subgroup G} (hc : IsCompact (U : Set G))
    (ho : IsOpen (U : Set G)) : IsHeckeTriple (⊤ : Submonoid G) U U :=
  .of_diagonal le_top (by
    rw [Subgroup.Commensurable.commensurator_eq_top_of_isCompact_of_isOpen hc ho,
      Subgroup.top_toSubmonoid])

/-- Two compact open subgroups form a Hecke triple with the whole group, allowing Hecke
operators between different levels. Separate continuity of multiplication suffices. -/
theorem IsHeckeTriple.top_of_isCompact_of_isOpen_of_isCompact_of_isOpen
    {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {U V : Subgroup G} (hUc : IsCompact (U : Set G))
    (hUo : IsOpen (U : Set G)) (hVc : IsCompact (V : Set G)) (hVo : IsOpen (V : Set G)) :
    IsHeckeTriple (⊤ : Submonoid G) U V where
  left_le := le_top
  right_le := le_top
  commensurable := .of_isCompact_of_isOpen hUc hUo hVc hVo
  le_commensurator_right :=
    (IsHeckeTriple.top_of_isCompact_of_isOpen hVc hVo).le_commensurator_right

/-- **A subgroup and a monoid normalizing it form a Hecke pair**: if `Γ ≤ Δ` and every element of
`Δ` normalizes `Γ`, then every element of `Δ` commensurates `Γ`. -/
theorem IsHeckeTriple.of_le_normalizer {G : Type*} [Group G] {Δ : Submonoid G} {Γ : Subgroup G}
    (hΓ : Γ.toSubmonoid ≤ Δ) (hΔ : Δ ≤ (Subgroup.normalizer (Γ : Set G)).toSubmonoid) :
    IsHeckeTriple Δ Γ Γ :=
  .of_diagonal hΓ fun _ hg ↦ by
    rw [Subgroup.mem_toSubmonoid, Subgroup.Commensurable.commensurator_mem_iff,
      ← Subgroup.toConjAct_smul_eq_mulAut_conj_smul,
      Subgroup.conjAct_pointwise_smul_eq_self (hΔ hg)]

/-- **A normal subgroup and the whole group form a Hecke pair.** -/
instance IsHeckeTriple.top_of_normal {G : Type*} [Group G] {N : Subgroup G} [N.Normal] :
    IsHeckeTriple (⊤ : Submonoid G) N N :=
  .of_le_normalizer le_top fun g _ ↦ Subgroup.normalizer_eq_top (H := N) ▸ Subgroup.mem_top g

/-- **A finite subgroup and the whole group form a Hecke pair.** -/
instance IsHeckeTriple.top_of_finite {G : Type*} [Group G] {U : Subgroup G} [Finite U] :
    IsHeckeTriple (⊤ : Submonoid G) U U :=
  .of_diagonal le_top <| by
    rw [Subgroup.Commensurable.commensurator_eq_top_iff.mpr fun _ ↦
      Subgroup.isFiniteRelIndex_iff_finiteIndex.2 inferInstance,
      Subgroup.top_toSubmonoid]

/-- For `U` commensurated by `G`, the decomposition quotient `DecompQuotient U U g` is finite at
every `g : G`. This restates the `IsHeckeTriple` instance, which is stated at `(x : G)` for
`x : ⊤`, at a plain `g : G`; instance search does not find it at an explicit
`⟨g, Submonoid.mem_top g⟩`, so it is taken at a variable and then applied. -/
instance IsHeckeTriple.finite_decompQuotient_top {G : Type*} [Group G] {U : Subgroup G}
    [IsHeckeTriple (⊤ : Submonoid G) U U] (g : G) : Finite (DecompQuotient U U g) :=
  have (x : (⊤ : Submonoid G)) : Finite (DecompQuotient U U x) := inferInstance
  this ⟨g, Submonoid.mem_top g⟩

namespace TauCeti

variable {G : Type*} [Group G] {U : Subgroup G}

/-- For a subgroup `U` commensurated by `G`, every orbit of a point stabilizer on `G ⧸ U` is
finite. The stabilizer of `aU` is `aUa⁻¹`, and its orbit through `bU` is the translate by `a` of
the set of left cosets of `U` in `U a⁻¹b U`, which is finite by commensurability. -/
instance FiniteStabilizerOrbits.of_isHeckeTriple [IsHeckeTriple (⊤ : Submonoid G) U U] :
    FiniteStabilizerOrbits G (G ⧸ U) where
  finite_orbit x y := by
    induction x using QuotientGroup.induction_on with | H a => ?_
    induction y using QuotientGroup.induction_on with | H b => ?_
    have hfin := (Subgroup.isCosetSystem_out_mul U U (a⁻¹ * b)).finite_iff.mp inferInstance
    refine (hfin.image (a • ·)).subset ?_
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    have hsa : a⁻¹ * s * a ∈ U := by
      simpa [mul_assoc] using U.inv_mem (QuotientGroup.eq.mp (mem_stabilizer_iff.mp hs))
    refine ⟨((a⁻¹ * s * a * (a⁻¹ * b) : G) : G ⧸ U),
      ⟨_, mem_doubleCoset.mpr ⟨_, hsa, 1, U.one_mem, by simp⟩, rfl⟩, ?_⟩
    simp [mul_assoc]

end TauCeti
