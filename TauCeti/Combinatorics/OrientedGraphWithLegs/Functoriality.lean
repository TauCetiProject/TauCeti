/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.OrientedGraphWithLegs.CompactlySupportedCohomology
public import TauCeti.Combinatorics.OrientedGraphWithLegs.Hom
public import TauCeti.Combinatorics.OrientedGraphWithLegs.OrdinaryCohomology
public import TauCeti.LinearAlgebra.Finsupp.TendstoCofinite

/-!
# Functoriality of the cohomology of oriented graphs with legs

Let `f : G.Hom G'` be a morphism of oriented graphs with legs.

* The ordinary cohomology groups `H0` and `H1` are contravariant along every morphism: a vertex
  cochain or an edge cochain on `G'` pulls back to `G` by precomposition with `f`
  (`Hom.H0Map`, `Hom.H1Map`).
* The compactly supported groups `H0c` and `H1c` are contravariant along proper morphisms, for
  which precomposition preserves finite support (`Hom.H0cMap`, `Hom.H1cMap`).
* The dual `H1cDual` of compactly supported first cohomology is covariant along proper morphisms:
  an edge cochain `φ` on `G` is pushed forward to the cochain whose value at an edge `a'` of `G'` is
  the sum of `φ` over the edges above `a'` (`Hom.H1cDualMap`). The pushforward is the transpose
  of the pullback of compactly supported cochains, which makes it commute with the dual
  coboundaries (`Hom.dualCoboundary_mapDomain`), and over a commutative ring it corresponds to
  precomposition with `Hom.H1cMap` under `H1cDualEquivLinearMap`
  (`Hom.H1cDualEquivLinearMap_H1cDualMap`).

Each of these maps respects identities and composition.

See Colmez, Dospinescu and Nizioł, *Cohomologie des courbes analytiques p-adiques*, §1.2.
-/

public section

namespace TauCeti.OrientedGraphWithLegs

open Filter.TendstoCofinite

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace Hom

variable {G : OrientedGraphWithLegs.{u₁, v₁}} {G' : OrientedGraphWithLegs.{u₂, v₂}}
  {G'' : OrientedGraphWithLegs.{u₃, v₃}} (f : G.Hom G') (g : G'.Hom G'')

section Ordinary

variable (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M]

/-- The ordinary coboundary commutes with pullback along a morphism. -/
theorem coboundary_comp_funLeft :
    G.coboundary R M ∘ₗ LinearMap.funLeft R M f.vertex =
      LinearMap.funLeft R M f.compactEdge ∘ₗ G'.coboundary R M := by
  ext c e
  simp

/-- Pullback of degree-zero cohomology along a morphism: a vertex cochain on `G'` that is constant
along every relatively compact edge stays so after precomposition with the vertex map. -/
noncomputable def H0Map : G'.H0 R M →ₗ[R] G.H0 R M :=
  (LinearMap.funLeft R M f.vertex).restrict fun c hc ↦ by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, coboundary_comp_funLeft, LinearMap.comp_apply,
      LinearMap.mem_ker.mp hc, map_zero]

/-- The pullback of a degree-zero class is its precomposition with the vertex map. -/
@[simp]
theorem coe_H0Map_apply (c : G'.H0 R M) :
    (f.H0Map R M c : G.Vertex → M) = (c : G'.Vertex → M) ∘ f.vertex := by
  ext v
  simp [H0Map, LinearMap.funLeft_apply]

@[simp]
theorem H0Map_id : (Hom.id G).H0Map R M = LinearMap.id := by
  ext c v
  simp

theorem H0Map_comp : (g.comp f).H0Map R M = f.H0Map R M ∘ₗ g.H0Map R M := by
  ext c v
  simp

end Ordinary

section Ordinary

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- Pullback of degree-one cohomology along a morphism, induced by precomposing cochains on the
relatively compact edges with the map on relatively compact edges. -/
noncomputable def H1Map : G'.H1 R M →ₗ[R] G.H1 R M :=
  (G'.coboundary R M).range.mapQ (G.coboundary R M).range
    (LinearMap.funLeft R M f.compactEdge) <| by
      rintro _ ⟨c, rfl⟩
      exact ⟨LinearMap.funLeft R M f.vertex c,
        LinearMap.congr_fun (coboundary_comp_funLeft f R M) c⟩

/-- The pullback of the class of a cochain is the class of its precomposition with the map on
relatively compact edges. -/
@[simp]
theorem H1Map_mk (c : G'.compactEdges → M) :
    f.H1Map R M (Submodule.Quotient.mk c) = Submodule.Quotient.mk (c ∘ f.compactEdge) := by
  rw [H1Map, Submodule.mapQ_apply]
  exact congrArg _ (funext fun e ↦ LinearMap.funLeft_apply (R := R) (M := M) f.compactEdge c e)

@[simp]
theorem H1Map_id : (Hom.id G).H1Map R M = LinearMap.id := by
  ext c
  simp [Function.comp_def]

theorem H1Map_comp : (g.comp f).H1Map R M = f.H1Map R M ∘ₗ g.H1Map R M := by
  ext c
  simp [Function.comp_def]

end Ordinary

section CompactSupport

variable (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M]
variable (h : G.LocallyFiniteNonLoop) (h' : G'.LocallyFiniteNonLoop)
  (h'' : G''.LocallyFiniteNonLoop) [f.IsProper] [g.IsProper]

/-- The compactly supported coboundary commutes with pullback along a proper morphism. -/
theorem compactlySupportedCoboundary_comp_lcomapDomain :
    G.compactlySupportedCoboundary R M h ∘ₗ lcomapDomain R M f.vertex =
      lcomapDomain R M f.edge ∘ₗ G'.compactlySupportedCoboundary R M h' := by
  refine LinearMap.ext fun c ↦ Finsupp.ext fun e ↦ ?_
  simp only [LinearMap.comp_apply, compactlySupportedCoboundary_apply, lcomapDomain_apply,
    map_src?, map_tgt?]
  cases G.src? e <;> cases G.tgt? e <;> simp

/-- Pointwise form of `compactlySupportedCoboundary_comp_lcomapDomain`. -/
theorem compactlySupportedCoboundary_lcomapDomain (c : G'.Vertex →₀ M) :
    G.compactlySupportedCoboundary R M h (lcomapDomain R M f.vertex c) =
      lcomapDomain R M f.edge (G'.compactlySupportedCoboundary R M h' c) :=
  LinearMap.congr_fun (compactlySupportedCoboundary_comp_lcomapDomain f R M h h') c

/-- Pullback of degree-zero compactly supported cohomology along a proper morphism. -/
noncomputable def H0cMap : G'.H0c R M h' →ₗ[R] G.H0c R M h :=
  (lcomapDomain R M f.vertex).restrict fun c hc ↦ by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply,
      compactlySupportedCoboundary_comp_lcomapDomain f R M h h', LinearMap.comp_apply,
      LinearMap.mem_ker.mp hc, map_zero]

/-- The pullback of a compactly supported degree-zero class is its precomposition with the vertex
map. -/
@[simp]
theorem coe_H0cMap_apply (c : G'.H0c R M h') :
    (f.H0cMap R M h h' c : G.Vertex →₀ M) = lcomapDomain R M f.vertex (c : G'.Vertex →₀ M) := by
  simp [H0cMap]

@[simp]
theorem H0cMap_id : (Hom.id G).H0cMap R M h h = LinearMap.id := by
  ext c v
  simp

theorem H0cMap_comp :
    (g.comp f).H0cMap R M h h'' = f.H0cMap R M h h' ∘ₗ g.H0cMap R M h' h'' := by
  ext c v
  simp

end CompactSupport

section CompactSupport

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
variable (h : G.LocallyFiniteNonLoop) (h' : G'.LocallyFiniteNonLoop)
  (h'' : G''.LocallyFiniteNonLoop) [f.IsProper] [g.IsProper]

/-- Pullback of degree-one compactly supported cohomology along a proper morphism, induced by
precomposing finitely supported edge cochains with the map on edges. -/
noncomputable def H1cMap : G'.H1c R M h' →ₗ[R] G.H1c R M h :=
  (G'.compactlySupportedCoboundary R M h').range.mapQ
    (G.compactlySupportedCoboundary R M h).range (lcomapDomain R M f.edge) <| by
      rintro _ ⟨c, rfl⟩
      exact ⟨lcomapDomain R M f.vertex c,
        LinearMap.congr_fun (compactlySupportedCoboundary_comp_lcomapDomain f R M h h') c⟩

/-- The pullback of the class of a finitely supported edge cochain is the class of its
precomposition with the map on edges. -/
@[simp]
theorem H1cMap_mk (c : G'.Edge →₀ M) :
    f.H1cMap R M h h' (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (lcomapDomain R M f.edge c) := by
  simp [H1cMap]

@[simp]
theorem H1cMap_id : (Hom.id G).H1cMap R M h h = LinearMap.id := by
  refine LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun c ↦ ?_
  rw [H1cMap_mk, LinearMap.id_apply]
  congr 1
  ext e
  simp

theorem H1cMap_comp :
    (g.comp f).H1cMap R M h h'' = f.H1cMap R M h h' ∘ₗ g.H1cMap R M h' h'' := by
  refine LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun c ↦ ?_
  rw [LinearMap.comp_apply, H1cMap_mk, H1cMap_mk, H1cMap_mk]
  congr 1
  ext e
  simp

end CompactSupport

section Dual

variable (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M]
variable (h : G.LocallyFiniteNonLoop) (h' : G'.LocallyFiniteNonLoop)
  (h'' : G''.LocallyFiniteNonLoop) [f.IsProper] [g.IsProper]

/-- Pushing an edge cochain forward along a proper morphism, by summing over the edges above each
edge, commutes with the dual coboundaries. -/
theorem dualCoboundary_mapDomain (φ : G.Edge → M) :
    G'.dualCoboundary R M h' (mapDomain f.edge φ) =
      mapDomain f.vertex (G.dualCoboundary R M h φ) := by
  -- The dual coboundaries do not depend on the scalars, so we may work over `ℤ`.
  have hG : G.dualCoboundary R M h φ = G.dualCoboundary ℤ M h φ := by
    ext v
    simp
  have hG' : G'.dualCoboundary R M h' (mapDomain f.edge φ) =
      G'.dualCoboundary ℤ M h' (mapDomain f.edge φ) := by
    ext v'
    simp
  rw [hG, hG']
  ext v'
  -- Both sides are pairings with the basis cochain at `v'`. The pushforward is the transpose of
  -- the pullback, the dual coboundaries are minus the transposes of the compactly supported
  -- coboundaries, and these commute with the pullback.
  calc G'.dualCoboundary ℤ M h' (mapDomain f.edge φ) v'
      _ = -Finsupp.linearCombination ℤ φ
            (lcomapDomain ℤ ℤ f.edge (G'.compactlySupportedCoboundary ℤ ℤ h' (.single v' 1))) := by
        rw [dualCoboundary_apply_eq_neg_linearCombination, linearCombination_mapDomain]
      _ = -Finsupp.linearCombination ℤ φ
            (G.compactlySupportedCoboundary ℤ ℤ h (lcomapDomain ℤ ℤ f.vertex (.single v' 1))) := by
        rw [compactlySupportedCoboundary_lcomapDomain f ℤ ℤ h h']
      _ = mapDomain f.vertex (G.dualCoboundary ℤ M h φ) v' := by
        rw [linearCombination_compactlySupportedCoboundary, neg_neg, ← linearCombination_mapDomain,
          Finsupp.linearCombination_single, one_smul]

/-- Pushforward of the dual of compactly supported first cohomology along a proper morphism: an
edge cochain with zero divergence is sent to the cochain whose value at an edge of `G'` is the sum
of its values over the edges above it. -/
noncomputable def H1cDualMap : G.H1cDual R M h →ₗ[R] G'.H1cDual R M h' :=
  (lmapDomain R M f.edge).restrict fun φ hφ ↦ by
    rw [LinearMap.mem_ker, lmapDomain_apply, dualCoboundary_mapDomain f R M h h',
      LinearMap.mem_ker.mp hφ]
    ext v'
    simp [mapDomain_apply]

/-- The pushforward of a cochain with zero divergence is the sum over the fibres of the edge map. -/
@[simp]
theorem coe_H1cDualMap_apply (φ : G.H1cDual R M h) :
    (f.H1cDualMap R M h h' φ : G'.Edge → M) = mapDomain f.edge (φ : G.Edge → M) := by
  simp [H1cDualMap]

@[simp]
theorem H1cDualMap_id : (Hom.id G).H1cDualMap R M h h = LinearMap.id := by
  ext φ e
  simp only [coe_H1cDualMap_apply, LinearMap.id_coe, id_eq]
  exact congrFun (mapDomain_id (φ : G.Edge → M)) e

theorem H1cDualMap_comp :
    (g.comp f).H1cDualMap R M h h'' = g.H1cDualMap R M h' h'' ∘ₗ f.H1cDualMap R M h h' := by
  ext φ e
  simp only [coe_H1cDualMap_apply, LinearMap.coe_comp, Function.comp_apply]
  exact congrFun (mapDomain_comp g.edge f.edge (φ : G.Edge → M)) e

end Dual

section LinearDual

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
variable (h : G.LocallyFiniteNonLoop) (h' : G'.LocallyFiniteNonLoop) [f.IsProper]

/-- Under the identification of `H1cDual` with the linear dual of `H1c`, the pushforward along a
proper morphism is precomposition with the pullback on `H1c`. -/
theorem H1cDualEquivLinearMap_H1cDualMap (φ : G.H1cDual R M h) :
    G'.H1cDualEquivLinearMap R M h' (f.H1cDualMap R M h h' φ) =
      G.H1cDualEquivLinearMap R M h φ ∘ₗ f.H1cMap R R h h' := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun c ↦ ?_)
  simp [linearCombination_mapDomain]

end LinearDual

end Hom

end TauCeti.OrientedGraphWithLegs
