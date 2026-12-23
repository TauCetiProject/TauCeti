/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Infinitesimal.Coordinates
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# Lie charts of a commutative group scheme with an action of a ring

Let `G` be a commutative group scheme over `S` with an action `ρ : O →+* End (CommGrp.mk G)` of a
ring `O`, as for abelian schemes (see `TauCeti.AlgebraicGeometry.AbelianScheme.endBaseChange`), and
`s : Spec B ⟶ S` a point. A *Lie chart* of `G` over `s` with matrices `m a` (for `a : O`) is an
open `U` of `G` with étale coordinates `z` on it, such that for every ring homomorphism `φ : B ⟶ C`
the unit point of `G` over `Spec.map φ ≫ s` factors through `U`, and on points infinitesimal for a
surjective `ψ : C ⟶ C'` whose kernel has square zero the coordinates relative to the unit `dz`
are additive, `dz (y * x) = dz y + dz x`, and the action is linear,
`dz (ρ a y) = φ (m a) *ᵥ dz y`. These are the coordinates in which the Lie algebra of `G` and the
action of `O` on it are read on points with values in square-zero extensions.

Every chart of étale coordinates around the unit point over `s` is a Lie chart with unique
matrices: by `TauCeti.GroupScheme.exists_unitCoordinates_mul_comp_eq` the coordinates of
`ρ a (y * x)` are linear forms over `B` in those of `y` and `x`, and the matrices are read off on a
universal infinitesimal point over `B ⊕ B ^ n`.

## Main definitions

* `TauCeti.GroupScheme.IsLieChart`: étale coordinates `z` on an open `U` of a commutative group
  scheme with an action `ρ` of `O`, forming a Lie chart over `s : Spec B ⟶ S` with the matrices
  `m a`.

## Main results

* `TauCeti.GroupScheme.IsLieChart.specMap_comp`: a Lie chart over `s` is a Lie chart over
  `Spec.map φ ≫ s` with the matrices `φ (m a)`.
* `TauCeti.GroupScheme.IsLieChart.unique`: the matrices of a Lie chart are unique.
* `TauCeti.GroupScheme.IsLieChart.unitCoordinates_comp_asHom_eq_of_eq_vecMulVec`: if
  `m b = vecMulVec X ξ`, then `ρ b` sends an infinitesimal point `y` to the point with coordinates
  `⟨φ ξ, dz y⟩ • φ X`.
* `TauCeti.GroupScheme.existsUnique_isLieChart_of_isEtaleCoordinates`: étale coordinates on an open
  through which the unit point over `s` factors form a Lie chart, with unique matrices.
* `TauCeti.GroupScheme.exists_isLieChart`: a commutative group scheme with an action of `O`, smooth
  of relative dimension `g`, has a Lie chart with `g` coordinates over every point with values in
  a local ring.

## References

* Compare `New.IsLieChart` and `New.exists_isLieChart` in
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/AbelianScheme/TangentCoordinates.lean
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
* M. Demazure, P. Gabriel, *Groupes algébriques*, Tome I, Chapitre II, §4 (the Lie algebra of a
  group scheme, read on points with values in dual numbers); SGA 3, Exposé II.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj

open scoped Matrix

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Over S} {C C' : CommRingCat.{u}} {ψ : C ⟶ C'} {t : Spec C ⟶ S}

/-! ### Lie charts -/

section LieChart

variable (G) [GrpObj G] [IsCommMonObj G] {O : Type*} [Semiring O]
  (ρ : O →+* End (CommGrp.mk G)) {n : Type u} [Fintype n] {B : CommRingCat.{u}}

/-- **Lie charts.** Let `G` be a commutative group scheme over `S` with an action
`ρ : O →+* End (CommGrp.mk G)` of a semiring `O`, and `s : Spec B ⟶ S`. Regular functions `z` on
an open `U` of `G` form a *Lie chart* over `s` with the matrices `m a` (for `a : O`) if the `z i`
are étale coordinates on `U`, and for every ring homomorphism `φ : B ⟶ C` the unit point over
`Spec.map φ ≫ s` factors through `U`, and on points infinitesimal for a surjective
`ψ : C ⟶ C'` whose kernel has square zero, the coordinates relative to the unit `dz` satisfy
`dz (y * x) = dz y + dz x` and `dz (ρ a y) = φ (m a) *ᵥ dz y`. Only the endomorphisms `ρ a` of
`G` enter; commutativity of `G` is needed only to form the endomorphism ring
`End (CommGrp.mk G)`. -/
structure IsLieChart (s : Spec B ⟶ S) (U : G.left.Opens) (z : n → Γ(G.left, U))
    (m : O → Matrix n n B) : Prop where
  /-- The `z i` are étale coordinates on `U`. -/
  isEtaleCoordinates : G.hom.IsEtaleCoordinates U z
  /-- The unit point over `Spec.map φ ≫ s` factors through `U`. -/
  preimage_one_eq_top ⦃C : CommRingCat.{u}⦄ (φ : B ⟶ C) :
    (1 : Over.mk (Spec.map φ ≫ s) ⟶ G).left ⁻¹ᵁ U = ⊤
  /-- The coordinates relative to the unit are additive on points infinitesimal for `ψ`, for `ψ`
  surjective with square-zero kernel. -/
  unitCoordinates_mul ⦃C C' : CommRingCat.{u}⦄ (φ : B ⟶ C) (ψ : C ⟶ C') :
    Function.Surjective ψ → RingHom.ker ψ.hom ^ 2 = ⊥ →
      ∀ y ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s),
        ∀ x ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s),
          unitCoordinates z (y * x) = unitCoordinates z y + unitCoordinates z x
  /-- The action of `a : O` on the coordinates of points infinitesimal for `ψ` is the matrix
  `φ (m a)`, for `ψ` surjective with square-zero kernel. -/
  unitCoordinates_comp_asHom ⦃C C' : CommRingCat.{u}⦄ (φ : B ⟶ C) (ψ : C ⟶ C') :
    Function.Surjective ψ → RingHom.ker ψ.hom ^ 2 = ⊥ →
      ∀ y ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s), ∀ a : O,
        unitCoordinates z (y ≫ (ρ a).asHom.hom.hom.hom) = (m a).map φ *ᵥ unitCoordinates z y

variable {G ρ}

/-- **Base change of Lie charts.** A Lie chart over `s : Spec B ⟶ S` with the matrices `m a` is a
Lie chart over `Spec.map φ ≫ s` with the matrices `φ (m a)`, for every `φ : B ⟶ C`. -/
theorem IsLieChart.specMap_comp {s : Spec B ⟶ S} {U : G.left.Opens} {z : n → Γ(G.left, U)}
    {m : O → Matrix n n B} (h : IsLieChart G ρ s U z m) (φ : B ⟶ C) :
    IsLieChart G ρ (Spec.map φ ≫ s) U z fun a ↦ (m a).map φ where
  isEtaleCoordinates := h.isEtaleCoordinates
  preimage_one_eq_top D φ' := by
    have := h.preimage_one_eq_top (φ ≫ φ')
    rwa [Spec.map_comp_assoc] at this
  unitCoordinates_mul D D' φ' ψ hψ hker := by
    have := h.unitCoordinates_mul (φ ≫ φ') ψ hψ hker
    rwa [Spec.map_comp_assoc] at this
  unitCoordinates_comp_asHom D D' φ' ψ hψ hker y hy a := by
    have := h.unitCoordinates_comp_asHom (φ ≫ φ') ψ hψ hker
    rw [Spec.map_comp_assoc] at this
    rw [this y hy a, Matrix.map_map]
    simp

/-- **Uniqueness of the matrices of a Lie chart.** Two Lie charts with the same coordinates have
the same matrices: they are read off on a universal infinitesimal point over `B ⊕ B ^ n`, whose
coordinates are the basis vectors. -/
theorem IsLieChart.unique {s : Spec B ⟶ S} {U : G.left.Opens} {z : n → Γ(G.left, U)}
    {m m' : O → Matrix n n B} (h : IsLieChart G ρ s U z m) (h' : IsLieChart G ρ s U z m') :
    m = m' := by
  classical
  let ε := CommRingCat.ofHom (TrivSqZeroExt.inlHom B (n → B))
  let π := CommRingCat.ofHom (TrivSqZeroExt.fstHom B B (n → B) : TrivSqZeroExt B (n → B) →+* B)
  have hπ : Function.Surjective π := TrivSqZeroExt.fst_surjective
  have hπker : RingHom.ker π.hom ^ 2 = ⊥ := by
    rw [CommRingCat.hom_ofHom]; exact TrivSqZeroExt.kerIdeal_sq B _
  obtain ⟨Y, hY, hYz⟩ := (existsUnique_mem_infinitesimalPoints_unitCoordinates_eq
    h.isEtaleCoordinates hπ hπker (h.preimage_one_eq_top ε)
    (fun i ↦ TrivSqZeroExt.inr (Pi.single i 1)) fun i ↦ by simp [π, RingHom.mem_ker]).exists
  funext a
  ext i k
  have e := congrFun ((h.unitCoordinates_comp_asHom ε π hπ hπker Y hY a).symm.trans
    (h'.unitCoordinates_comp_asHom ε π hπ hπker Y hY a)) i
  rw [hYz] at e
  simpa [ε, Matrix.mulVec, dotProduct, TrivSqZeroExt.snd_sum, TrivSqZeroExt.inl_mul_inr,
    Finset.sum_apply, Pi.single_apply] using congrArg (fun e ↦ e.snd k) e

/-- **The action of a rank-one matrix.** For a Lie chart over `s` whose matrix `m b` is the outer
product `vecMulVec X ξ`, `ρ b` sends a point `y` infinitesimal for a surjective `ψ` with square-zero
kernel to the point with coordinates `⟨φ ξ, dz y⟩ • φ X`. -/
theorem IsLieChart.unitCoordinates_comp_asHom_eq_of_eq_vecMulVec {s : Spec B ⟶ S}
    {U : G.left.Opens} {z : n → Γ(G.left, U)} {m : O → Matrix n n B} (h : IsLieChart G ρ s U z m)
    {X ξ : n → B} {b : O} (hm : m b = Matrix.vecMulVec X ξ) (φ : B ⟶ C)
    (hψ : Function.Surjective ψ) (hker : RingHom.ker ψ.hom ^ 2 = ⊥)
    {y : Over.mk (Spec.map φ ≫ s) ⟶ G}
    (hy : y ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s)) :
    unitCoordinates z (y ≫ (ρ b).asHom.hom.hom.hom) =
      ((φ.hom ∘ ξ) ⬝ᵥ unitCoordinates z y) • (φ.hom ∘ X) := by
  have hmap : (Matrix.vecMulVec X ξ).map φ = Matrix.vecMulVec (φ.hom ∘ X) (φ.hom ∘ ξ) := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  rw [h.unitCoordinates_comp_asHom φ ψ hψ hker y hy b, hm, hmap, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul]

end LieChart

/-! ### Existence of Lie charts -/

section Existence

variable {n : Type u} [Fintype n] {B : CommRingCat.{u}}

/-- **Étale coordinates around the unit are a Lie chart.** Let `G` be a commutative group scheme
over `S` with an action `ρ : O →+* End (CommGrp.mk G)` of a semiring `O`, and let `z` be étale
coordinates on an open `U` of `G` through which the unit point over `s : Spec B ⟶ S` factors.
There are unique matrices `m a` over `B` such that `z` is a Lie chart over `s` with the matrices
`m a`. -/
theorem existsUnique_isLieChart_of_isEtaleCoordinates (G : Over S) [GrpObj G] [IsCommMonObj G]
    {O : Type*} [Semiring O] (ρ : O →+* End (CommGrp.mk G)) {s : Spec B ⟶ S}
    {U : G.left.Opens} {z : n → Γ(G.left, U)} (hz : G.hom.IsEtaleCoordinates U z)
    (h₁ : (1 : Over.mk s ⟶ G).left ⁻¹ᵁ U = ⊤) :
    ∃! m : O → Matrix n n B, IsLieChart G ρ s U z m := by
  obtain ⟨b, hb⟩ := exists_unitCoordinates_mul_comp_eq hz h₁ (𝟙 G)
  choose c hc using fun a : O ↦ exists_unitCoordinates_mul_comp_eq hz h₁ (ρ a).asHom.hom.hom.hom
  have hchart : IsLieChart G ρ s U z fun a ↦ Matrix.of fun i j ↦ c a i (Sum.inl j) := by
    refine ⟨hz, fun C φ ↦ preimage_one_left_eq_top_of_hom
      (Over.homMk (U := Over.mk (Spec.map φ ≫ s)) (V := Over.mk s) (Spec.map φ) rfl) h₁, ?_, ?_⟩
    · -- The linear form for `f = 𝟙` at `(y, x)` is the sum of those at `(y, 1)` and `(1, x)`.
      intro C C' φ ψ hψ hker y hy x hx
      have h₁ := hb φ ψ hψ hker y hy x hx
      have h₂ := hb φ ψ hψ hker y hy 1 (one_mem _)
      have h₃ := hb φ ψ hψ hker 1 (one_mem _) x hx
      simp only [Category.comp_id, _root_.mul_one, _root_.one_mul, unitCoordinates_one] at h₁ h₂ h₃
      funext i
      rw [congrFun h₁ i, Pi.add_apply, congrFun h₂ i, congrFun h₃ i]
      simp [Fintype.sum_sum_type]
    · -- Take `x = 1`: only the coefficients of the coordinates of `y` remain.
      intro C C' φ ψ hψ hker y hy a
      have h := hc a φ ψ hψ hker y hy 1 (one_mem _)
      simp only [_root_.mul_one, unitCoordinates_one] at h
      rw [h]
      funext i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  exact ⟨_, hchart, fun m' h' ↦ h'.unique hchart⟩

/-- **Existence of Lie charts.** Let `G` be a commutative group scheme over `S`, smooth of
relative dimension `g`, with an action `ρ : O →+* End (CommGrp.mk G)` of a semiring `O`, and
`s : Spec B ⟶ S` a point with values in a local ring `B`. There are an affine open `U` of `G`,
regular functions `z₁, …, z_g` on `U` and matrices `m a` over `B` forming a Lie chart over `s`; by
`TauCeti.GroupScheme.IsLieChart.specMap_comp` they form a Lie chart over every
`Spec.map φ ≫ s` with the matrices `φ (m a)`. -/
theorem exists_isLieChart (G : Over S) [GrpObj G] [IsCommMonObj G] {O : Type*} [Semiring O]
    (ρ : O →+* End (CommGrp.mk G)) (g : ℕ) [SmoothOfRelativeDimension g G.hom]
    [IsLocalRing B] (s : Spec B ⟶ S) :
    ∃ (U : G.left.Opens) (z : ULift.{u} (Fin g) → Γ(G.left, U))
      (m : O → Matrix (ULift.{u} (Fin g)) (ULift.{u} (Fin g)) B),
        IsAffineOpen U ∧ IsLieChart G ρ s U z m := by
  obtain ⟨U, z, hUa, hx, hz⟩ := SmoothOfRelativeDimension.exists_isEtaleCoordinates G.hom g
    ((1 : Over.mk s ⟶ G).left (IsLocalRing.closedPoint B))
  obtain ⟨m, hm, -⟩ := existsUnique_isLieChart_of_isEtaleCoordinates G ρ hz
    (Scheme.preimage_eq_top_of_closedPoint_mem _ hx)
  exact ⟨U, z, m, hUa, hm⟩

end Existence

end TauCeti.GroupScheme
