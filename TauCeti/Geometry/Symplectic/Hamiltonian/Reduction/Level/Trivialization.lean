/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Slice
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Trivializations of the levels of a moment map

Let a group `G` act on a manifold `M`, let `μ : M → 𝔤*` be a map, read in the coordinates of a basis
`b` of `𝔤`, and let `U` be an open set of values. A *level trivialization* over `U` is a
`G`-equivariant smooth embedding `Θ : P × U → M` onto `μ⁻¹(U)` which carries `P × {u}` onto the
level of `μ` at `u`. It identifies `P` equivariantly with every level over `U`, so `P / G` with the
reduced spaces `μ⁻¹(c) / G` for `c` with coordinates in `U`. The action need not be free, or even
locally free, and `Θ` preserves stabilizers. If `μ` is continuous and `G` acts on `M` by
homeomorphisms, `Θ` descends to a homeomorphism from `(P / G) × U` onto the part of `M / G` over
`U`, so the reduced spaces, as topological spaces, form a trivial family over `U`. When the action
on the levels is proper and locally free, they are the coarse spaces of the reduced orbifolds.

This file sets up these trivializations. The maps which they induce on the cohomology of the reduced
spaces are compared in
`TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Level.Trivialization`, and the resulting
transport between the levels, `TauCeti.IsLevelTrivialization.transport`, is in
`TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.Chamber.Transport`.

## Main definitions

* `TauCeti.IsLevelTrivialization`: the predicate that `Θ : P × U → M` trivializes the levels of `μ`
  over `U`.
* `TauCeti.IsLevelTrivialization.orbitRelQuotientMap`: the map `(P / G) × U → M / G` induced by a
  level trivialization.

## Main results

* `TauCeti.IsLevelTrivialization.of_diffeomorph`: an equivariant diffeomorphism from `P × U` onto
  `μ⁻¹(U)` over `U` is a level trivialization.
* `TauCeti.IsLevelTrivialization.exists_equivariant_diffeomorph`: a level trivialization identifies
  `P` equivariantly with every level over `U`.
* `TauCeti.IsLevelTrivialization.exists_contMDiff_comparison`: two level trivializations over `U`
  differ by a smooth family of equivariant maps of their fibres, one for each level.
* `TauCeti.IsLevelTrivialization.isOpenEmbedding_orbitRelQuotientMap`: the induced map on orbit
  spaces is an open embedding.
-/

public section

noncomputable section

open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [MulAction G M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [MulAction G P]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H₁ P₁] [MulAction G P₁]
  {ι : Type*} [Fintype ι]
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {b : Module.Basis ι ℝ (GroupLieAlgebra I G)}
  {U : Opens (ι → ℝ)} {c : Module.Dual ℝ (GroupLieAlgebra I G)}

variable (J I' μ b U) in
/-- **Trivializations of the levels of `μ` over an open set of values.** Let `U` be an open set of
values of `μ : M → 𝔤*`, read in the coordinates of a basis `b` of `𝔤`. A map `Θ : P × U → M` is a
level trivialization when it is a `G`-equivariant smooth embedding onto `μ⁻¹(U)` which carries
`P × {u}` into the level of `μ` at `u`. -/
structure IsLevelTrivialization (Θ : P × U → M) : Prop where
  /-- The trivialization is a smooth embedding. -/
  isSmoothEmbedding : Manifold.IsSmoothEmbedding (I'.prod 𝓘(ℝ, ι → ℝ)) J ∞ Θ
  /-- The trivialization is onto the preimage of `U`. -/
  range_eq : range Θ = {x | (fun i ↦ μ x (b i)) ∈ U}
  /-- The trivialization carries the slice at `u` into the level of `μ` with coordinates `u`. -/
  apply_basis : ∀ p u i, μ (Θ (p, u)) (b i) = (u : ι → ℝ) i
  /-- The trivialization is equivariant. -/
  map_smul : ∀ (g : G) p u, Θ (g • p, u) = g • Θ (p, u)

namespace IsLevelTrivialization

variable {Θ : P × U → M} {u : U}

/-- The slice at `u` lies in the level of the covector `c` with coordinates `u`. -/
theorem apply_eq (hΘ : IsLevelTrivialization J I' μ b U Θ) (hu : ∀ i, c (b i) = (u : ι → ℝ) i)
    (p : P) : μ (Θ (p, u)) = c :=
  b.ext fun i ↦ (hΘ.apply_basis p u i).trans (hu i).symm

/-- The slice at `u` is onto the level of the covector `c` with coordinates `u`. -/
theorem range_slice (hΘ : IsLevelTrivialization J I' μ b U Θ)
    (hu : ∀ i, c (b i) = (u : ι → ℝ) i) : range (fun p ↦ Θ (p, u)) = μ ⁻¹' {c} := by
  refine Subset.antisymm (range_subset_iff.2 fun p ↦ hΘ.apply_eq hu p) fun x hx ↦ ?_
  obtain rfl : μ x = c := hx
  obtain ⟨⟨p, v⟩, rfl⟩ : x ∈ range Θ :=
    hΘ.range_eq ▸ (congrArg (· ∈ U) (funext hu)).mpr u.property
  exact ⟨p, congrArg (fun v ↦ Θ (p, v))
    (Subtype.ext (funext fun i ↦ (hu i).symm.trans (hΘ.apply_basis p v i)))⟩

/-- **Two level trivializations differ by a smooth family of equivariant maps.** If `Θ` and `Θ'` are
level trivializations over `U` with fibres `P` and `P₁`, there is a smooth map `d : P × U → P₁`,
equivariant in its first argument, with `Θ' (d (p, u), u) = Θ (p, u)`. -/
theorem exists_contMDiff_comparison (hΘ : IsLevelTrivialization J I' μ b U Θ) {Θ' : P₁ × U → M}
    (hΘ' : IsLevelTrivialization J I₁ μ b U Θ') :
    ∃ d : P × U → P₁, ContMDiff (I'.prod 𝓘(ℝ, ι → ℝ)) I₁ ∞ d ∧
      (∀ (g : G) p u, d (g • p, u) = g • d (p, u)) ∧ ∀ p u, Θ' (d (p, u), u) = Θ (p, u) := by
  obtain ⟨e, he⟩ := hΘ.isSmoothEmbedding.exists_diffeomorph_of_range_eq hΘ'.isSmoothEmbedding
    (hΘ.range_eq.trans hΘ'.range_eq.symm)
  -- `e` preserves the second coordinate, since both trivializations are over `U`.
  have he₂ (z : P × U) : (e z).2 = z.2 := Subtype.ext <| funext fun i ↦
    (hΘ'.apply_basis (e z).1 (e z).2 i).symm.trans
      ((congrArg (fun x ↦ μ x (b i)) (he z)).trans (hΘ.apply_basis z.1 z.2 i))
  refine ⟨fun z ↦ (e z).1, contMDiff_fst.comp e.contMDiff, fun g p u ↦ ?_, fun p u ↦
    (congrArg (fun v ↦ Θ' ((e (p, u)).1, v)) (he₂ (p, u))).symm.trans (he (p, u))⟩
  refine congrArg Prod.fst (hΘ'.isSmoothEmbedding.isEmbedding.injective (?_ :
    Θ' (e (g • p, u)) = Θ' (g • (e (p, u)).1, (e (p, u)).2)))
  rw [he, hΘ.map_smul, hΘ'.map_smul, ← he]

/-! ### Stabilizers and orbit spaces -/

/-- A level trivialization preserves stabilizers. -/
theorem stabilizer_apply (hΘ : IsLevelTrivialization J I' μ b U Θ) (p : P) (u : U) :
    MulAction.stabilizer G (Θ (p, u)) = MulAction.stabilizer G p :=
  MulAction.stabilizer_eq_of_injective (fun p ↦ Θ (p, u))
    (hΘ.isSmoothEmbedding.isEmbedding.injective.comp (Prod.mk_left_injective u))
    fun g ↦ hΘ.map_smul g p u

/-- The map `(P / G) × U → M / G`, `([p], u) ↦ [Θ (p, u)]`, induced by a level trivialization. For
fixed `u` it is the identification of `P / G` with the reduced space at `u`. -/
def orbitRelQuotientMap (hΘ : IsLevelTrivialization J I' μ b U Θ)
    (z : MulAction.orbitRel.Quotient G P × U) : MulAction.orbitRel.Quotient G M :=
  MulActionHom.orbitRelQuotientMap (σ := @id G) ⟨fun p ↦ Θ (p, z.2), fun g p ↦ hΘ.map_smul g p z.2⟩
    z.1

/-- The induced map sends `([p], u)` to `[Θ (p, u)]`. -/
@[simp]
theorem orbitRelQuotientMap_mk (hΘ : IsLevelTrivialization J I' μ b U Θ) (p : P) (u : U) :
    hΘ.orbitRelQuotientMap (Quotient.mk (MulAction.orbitRel G P) p, u) =
      Quotient.mk (MulAction.orbitRel G M) (Θ (p, u)) :=
  MulActionHom.orbitRelQuotientMap_mk _ p

/-- The induced map on orbit spaces is onto the orbits over `U`. -/
theorem range_orbitRelQuotientMap (hΘ : IsLevelTrivialization J I' μ b U Θ) :
    range hΘ.orbitRelQuotientMap =
      Quotient.mk (MulAction.orbitRel G M) '' {x | (fun i ↦ μ x (b i)) ∈ U} := by
  rw [← hΘ.range_eq, ← range_comp, ← (Quotient.mk_surjective.prodMap surjective_id).range_comp]
  exact congrArg range (funext fun z ↦ hΘ.orbitRelQuotientMap_mk z.1 z.2)

/-- **The reduced spaces over `U` form a trivial family.** If `μ` is continuous, the map
`(P / G) × U → M / G` induced by a level trivialization is an open embedding. With
`TauCeti.IsLevelTrivialization.range_orbitRelQuotientMap`, it is a homeomorphism from
`(P / G) × U` onto the space of orbits over `U`. The action need not be free, or even locally
free. -/
theorem isOpenEmbedding_orbitRelQuotientMap [ContinuousConstSMul G M]
    (hΘ : IsLevelTrivialization J I' μ b U Θ) (hμ : Continuous fun x i ↦ μ x (b i)) :
    Topology.IsOpenEmbedding hΘ.orbitRelQuotientMap := by
  have hΘe := hΘ.isSmoothEmbedding.isEmbedding
  have hΘo : Topology.IsOpenEmbedding Θ := ⟨hΘe, hΘ.range_eq ▸ U.isOpen.preimage hμ⟩
  obtain _ | ⟨⟨u₀⟩⟩ := isEmpty_or_nonempty U
  · exact .of_isEmpty _
  -- The action on `P` is by homeomorphisms, as `P` embeds equivariantly into `M`.
  have : ContinuousConstSMul G P :=
    (hΘe.comp (isEmbedding_prodMkLeft u₀)).isInducing.continuousConstSMul id
      fun {g p} ↦ hΘ.map_smul g p u₀
  -- `π` is the projection `P × U → (P / G) × U`, and `[Θ] ∘ π` is `Θ` followed by `M → M / G`.
  have hπ : IsOpenQuotientMap
      (Prod.map (Quotient.mk (MulAction.orbitRel G P)) id : P × U → _ × U) :=
    MulAction.isOpenQuotientMap_quotientMk.prodMap .id
  have hcomp : hΘ.orbitRelQuotientMap ∘ Prod.map (Quotient.mk (MulAction.orbitRel G P)) id =
      Quotient.mk (MulAction.orbitRel G M) ∘ Θ := funext fun z ↦ hΘ.orbitRelQuotientMap_mk z.1 z.2
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact hπ.isQuotientMap.continuous_iff.2
      (hcomp ▸ continuous_quotient_mk'.comp hΘe.continuous)
  · rintro ⟨q, u⟩ ⟨q', v⟩ h
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨p', rfl⟩ := Quotient.mk_surjective q'
    rw [orbitRelQuotientMap_mk, orbitRelQuotientMap_mk] at h
    obtain ⟨g, hg⟩ : ∃ g : G, g • Θ (p', v) = Θ (p, u) := Quotient.exact h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hΘe.injective ((hΘ.map_smul g p' v).trans hg))
    exact congrArg (·, v) (Quotient.sound ⟨g, rfl⟩)
  · exact IsOpenMap.of_comp hπ.continuous hπ.surjective
      (hcomp ▸ (isOpenMap_quotient_mk'_mul (Γ := G) (T := M)).comp hΘo.isOpenMap)

variable [IsManifold I' ∞ P] [J.Boundaryless] [I'.Boundaryless] [FiniteDimensional ℝ F]
  [IsManifold J ∞ M]

/-- **A diffeomorphism onto `μ⁻¹(U)` is a level trivialization.** An equivariant diffeomorphism from
`P × U` onto the open set `W = μ⁻¹(U)` which carries `P × {u}` into the level at `u` gives a level
trivialization, by including `W` into `M`. -/
theorem of_diffeomorph {W : Opens M} (hW : ∀ x, x ∈ W ↔ (fun i ↦ μ x (b i)) ∈ U)
    (Ψ : (P × U) ≃ₘ⟮I'.prod 𝓘(ℝ, ι → ℝ), J⟯ W) (hμ : ∀ p u i, μ (Ψ (p, u)) (b i) = (u : ι → ℝ) i)
    (hG : ∀ (g : G) p u, (Ψ (g • p, u) : M) = g • (Ψ (p, u) : M)) :
    IsLevelTrivialization J I' μ b U fun z ↦ (Ψ z : M) where
  isSmoothEmbedding := isSmoothEmbedding_subtypeVal_comp_iff.2
    (Ψ.isSmoothEmbedding_comp (by simp) Manifold.IsSmoothEmbedding.id)
  range_eq := by
    refine (Ψ.surjective.range_comp Subtype.val).trans (Subtype.range_coe.trans ?_)
    exact ext hW
  apply_basis := hμ
  map_smul := hG

/-- Every slice of a level trivialization is a smooth embedding. -/
theorem isSmoothEmbedding_slice (hΘ : IsLevelTrivialization J I' μ b U Θ) (u : U) :
    Manifold.IsSmoothEmbedding I' J ∞ fun p ↦ Θ (p, u) :=
  hΘ.isSmoothEmbedding.comp (isSmoothEmbedding_prodMkLeft u) (by simp)

/-- Reparametrizing the fibre by a `G`-equivariant diffeomorphism `e : P₁ ≃ P` turns a level
trivialization with fibre `P` into one with fibre `P₁`. The manifold `P₁` may be modelled on a
different space from `P`. -/
theorem comp_diffeomorph [FiniteDimensional ℝ E'] [I₁.Boundaryless] [IsManifold I₁ ∞ P₁]
    (hΘ : IsLevelTrivialization J I' μ b U Θ) (e : P₁ ≃ₘ⟮I₁, I'⟯ P)
    (he : ∀ (g : G) p, e (g • p) = g • e p) :
    IsLevelTrivialization J I₁ μ b U fun z : P₁ × U ↦ Θ (e z.1, z.2) where
  isSmoothEmbedding := hΘ.isSmoothEmbedding.comp
    ((e.prodCongr (Diffeomorph.refl 𝓘(ℝ, ι → ℝ) U ∞)).isSmoothEmbedding_comp (by simp)
      Manifold.IsSmoothEmbedding.id) (by simp)
  range_eq := ((e.surjective.prodMap surjective_id).range_comp Θ).trans hΘ.range_eq
  apply_basis p u i := hΘ.apply_basis (e p) u i
  map_smul g p u := by rw [he, hΘ.map_smul]

/-- **A level trivialization identifies `P` with every level over `U`.** If the level `μ⁻¹(c)` is
the image of an equivariant smooth embedding `i₁ : P₁ → M` and `c` has coordinates `u ∈ U`, there is
a `G`-equivariant diffeomorphism `e : P ≃ P₁` with `i₁ (e p) = Θ (p, u)`. The manifold `P₁` may be
modelled on a different space from `P`. -/
theorem exists_equivariant_diffeomorph (hΘ : IsLevelTrivialization J I' μ b U Θ)
    (hu : ∀ i, c (b i) = (u : ι → ℝ) i) {i₁ : P₁ → M}
    (hi₁ : Manifold.IsSmoothEmbedding I₁ J ∞ i₁)
    (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p) (hi₁μ : range i₁ = μ ⁻¹' {c}) :
    ∃ e : P ≃ₘ⟮I', I₁⟯ P₁, (∀ (g : G) p, e (g • p) = g • e p) ∧ ∀ p, i₁ (e p) = Θ (p, u) := by
  obtain ⟨e, he⟩ := (hΘ.isSmoothEmbedding_slice u).exists_diffeomorph_of_range_eq hi₁
    ((hΘ.range_slice hu).trans hi₁μ.symm)
  exact ⟨e, fun g p ↦ hi₁.isEmbedding.injective (by rw [he, hΘ.map_smul, hi₁G, he]), he⟩

end IsLevelTrivialization

end TauCeti
