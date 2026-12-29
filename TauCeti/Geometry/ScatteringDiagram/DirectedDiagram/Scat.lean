/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Completion
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.TransportClass
-- Quotient representatives compute when different universe bounds give the same index universe.
import all TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.TransportClass
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Uniqueness

/-!
# Classes of outgoing scattering completions

Completing a diagram of full affine hyperplanes gives a well-defined transport class.
The class is invariant under reindexing and compatible with coefficient maps, truncation,
and affine coordinate changes.

The construction uses `DirectedDiagram.TransportEquiv` and the outgoing completion theorems
`DirectedDiagram.exists_outgoingCompletion` and `DirectedDiagram.outgoingCompletion_unique`.
See T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
[arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), Theorem 2.6.
-/

public section

namespace TauCeti.DirectedDiagram

noncomputable section

-- The class universe is independent of the ambient lattices and Lie algebra. For `scat` it
-- must contain the initial index type and the correction index supplied by existence.
universe a b c u v

variable {Γ : Type u} {V : Type v} {Λ R L : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}

variable {ι : Type a} {κ : Type b}

/-- The transport class of an outgoing completion of a diagram of full affine hyperplanes. -/
def scat.{w} [Module.Free ℤ Γ] (D : DirectedDiagram (d := d) h H ι)
    (hfull : D.HasFullHyperplaneWalls) :
    TransportClass.{_, _, _, _, _, max w a u v} d h H :=
  let hex := D.exists_outgoingCompletion hfull
  hex.choose_spec.choose_spec.1.consistent.transportClass.{_, _, _, _, _, _, max w u v}

/-- Any outgoing completion represents the class `scat`. -/
theorem scat_eq_transportClass.{w} [Module.Free ℤ Γ] {D : DirectedDiagram (d := d) h H ι}
    {E : DirectedDiagram (d := d) h H (ι ⊕ κ)}
    (hfull : D.HasFullHyperplaneWalls)
    (hE : D.IsOutgoingCompletion E) :
    D.scat.{_, _, _, _, _, _, max w b} hfull =
      hE.consistent.transportClass.{_, _, _, _, _, _, max w u v} := by
  let hex := D.exists_outgoingCompletion hfull
  have hF := hex.choose_spec.choose_spec.1
  apply (transportClass_eq_iff.{_, _, _, _, _, _, _, max w u v a b}
    hF.consistent hE.consistent).mpr
  exact hex.choose_spec.choose.outgoingCompletion_unique E
    (fun j => (hF.wall_inl j).trans (hE.wall_inl j).symm)
    hF.consistent hE.consistent (fun _ j _ => hF.outgoing j) (fun _ j _ => hE.outgoing j)

/-- Reindexing the initial walls preserves the outgoing completion class. -/
theorem scat_reindex.{w} [Module.Free ℤ Γ] {D : DirectedDiagram (d := d) h H ι}
    (hfull : D.HasFullHyperplaneWalls) (e : κ ≃ ι) :
    (D.reindex e).scat.{_, _, _, _, _, _, max w a} (hfull.reindex e) =
      D.scat.{_, _, _, _, _, _, max w b} hfull := by
  obtain ⟨η, E, hE, -⟩ := D.exists_outgoingCompletion hfull
  let e' := e.sumCongr (Equiv.refl η)
  have hE' : (D.reindex e).IsOutgoingCompletion (E.reindex e') :=
    { wall_inl := fun j => by
        simpa only [reindex_wall, e', Equiv.sumCongr_apply, Sum.map_inl] using hE.wall_inl (e j)
      outgoing := fun j => by
        simpa only [reindex_wall, e', Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply] using
          hE.outgoing j
      consistent := (E.isConsistent_reindex_iff e').mpr hE.consistent }
  exact (scat_eq_transportClass.{_, _, _, _, _, _, _, max w a} (hfull.reindex e) hE').trans
    ((hE.consistent.reindex_transportClass.{_, _, _, _, _, _, _, max w u v} e').trans
      (scat_eq_transportClass.{_, _, _, _, _, _, _, max w b} hfull hE).symm)

/-- The order-`k` completion classes agree when active initial supports, coorientations and
projected labels match at each index. Indices inactive on both sides impose no condition. -/
theorem level_scat_eq_of_wall_data.{w} [Module.Free ℤ Γ]
    (D E : DirectedDiagram (d := d) h H ι) (k : ℕ)
    (hD : D.HasFullHyperplaneWalls)
    (hE : E.HasFullHyperplaneWalls)
    (hdata : ∀ j, j ∈ D.active k ∨ j ∈ E.active k →
      (D.wall j).support = (E.wall j).support ∧
      (∃ r : ℝ, 0 < r ∧ h.realCharacter (E.wall j).normal =
        r • h.realCharacter (D.wall j).normal) ∧
      CompletedGroup.projection k (D.wall j).label = CompletedGroup.projection k (E.wall j).label) :
    (D.scat.{_, _, _, _, _, _, max w u v} hD).level k =
      (E.scat.{_, _, _, _, _, _, max w u v} hE).level k := by
  obtain ⟨κ, C, hC, -⟩ := D.exists_outgoingCompletion hD
  obtain ⟨μ, F, hF, -⟩ := E.exists_outgoingCompletion hE
  rw [scat_eq_transportClass.{_, _, _, _, _, _, _, w} hD hC,
    scat_eq_transportClass.{_, _, _, _, _, _, _, w} hE hF]
  refine (level_transportClass_eq_iff.{_, _, _, _, _, _, _, max w u v a}
    hC.consistent hF.consistent k).mpr
    (C.levelTransportEquiv_of_outgoingCompletion F k ?_ (C.isConsistent_iff.mp hC.consistent k)
      (F.isConsistent_iff.mp hF.consistent k) (fun j _ => hC.outgoing j) (fun j _ => hF.outgoing j))
  intro j hj
  rw [hC.wall_inl, hF.wall_inl]
  apply hdata j
  simpa only [C.mem_active, F.mem_active, D.mem_active, E.mem_active,
    hC.wall_inl, hF.wall_inl] using hj

section Coefficients

variable {L' : Type*} [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  {ℳ : Γ → Submodule R L'} [GradedLieAlgebra ℳ] [IsPositiveGrading d ℳ]
  {H' : DirectedWallSpaces ρ ℳ} (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
  (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m)

/-- Completing commutes with fixed-degree coefficient maps, including maps that kill
some wall labels. -/
theorem map_scat.{w} [Module.Free ℤ Γ] (D : DirectedDiagram (d := d) h H ι)
    (hfull : D.HasFullHyperplaneWalls) :
    (D.scat.{_, _, _, _, _, _, w} hfull).map f hf = (D.map f hf).scat.{_, _, _, _, _, _, w}
      (hfull.map f hf) := by
  obtain ⟨κ, E, hE, -⟩ := D.exists_outgoingCompletion hfull
  have hs := scat_eq_transportClass.{_, _, _, _, _, _, _, w} hfull hE
  refine (congrArg (fun q => TransportClass.map f hf q) hs).trans
    ((hE.consistent.map_transportClass f hf).trans ?_)
  symm
  exact scat_eq_transportClass.{_, _, _, _, _, _, _, w}
    (hfull.map f hf) (hE.map f hf)

end Coefficients

section Truncation

/-- A completion projected to the quotient by the degree ideal represents the completion of
the truncated input. -/
theorem truncate_scat.{w} [Module.Free ℤ Γ] (D : DirectedDiagram (d := d) h H ι) (k : ℕ)
    (hfull : D.HasFullHyperplaneWalls) :
    (D.scat.{_, _, _, _, _, _, w} hfull).truncate k =
      (D.truncate k).scat.{_, _, _, _, _, _, w} (hfull.truncate k) := by
  simpa only [TransportClass.truncate_def, truncate_def] using
    map_scat.{_, _, _, _, _, _, _, w} (GradedLieHom.truncation d ℒ k)
      (fun _ _ _ => H.truncation_mem_truncated_wall d k) D hfull

end Truncation

section Affine

variable {Γ' : Type b} {V' : Type c} {Λ' L' : Type*}
  [AddCommGroup Γ'] [DecidableEq Γ'] [AddCommGroup Λ']
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
  [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {ρ' : Γ' →+ Λ'} {ℳ : Γ' → Submodule R L'} {d' : PositiveDegrees Γ'}
  [GradedLieAlgebra ℳ] [IsPositiveGrading d' ℳ]
  {i' : Λ' →+ V'} {h' : Toric.IsIntegralLattice i'} {H' : DirectedWallSpaces ρ' ℳ}
  (e : Toric.IntegralAffineEquiv h h') (F : DirectedWallSpaces.CoordinateChange d d' H H')
  (hF : F.tangentEquiv = e.latticeEquiv)

/-- Completing commutes with affine coordinate changes. The two classes use a common wall-index
universe, and `TransportClass.level_image` computes their finite-order comparison. -/
theorem image_scat.{w} [Module.Free ℤ Γ]
    (D : DirectedDiagram (d := d) h H ι)
    (hfull : D.HasFullHyperplaneWalls) :
    letI : Module.Free ℤ Γ' := Module.Free.of_equiv F.degreeEquiv.toIntLinearEquiv
    (D.scat.{_, _, _, _, _, _, max w b c} hfull).image e F hF =
      (D.image e F hF).scat.{_, _, _, _, _, _, max w u v}
      (hfull.image e F hF) := by
  let _ : Module.Free ℤ Γ' := Module.Free.of_equiv F.degreeEquiv.toIntLinearEquiv
  obtain ⟨κ, E, hE, -⟩ := D.exists_outgoingCompletion hfull
  have hs := scat_eq_transportClass.{_, _, _, _, _, _, _, max w b c} hfull hE
  refine (congrArg (fun q => TransportClass.image e F hF q) hs).trans
    ((hE.consistent.image_transportClass e F hF).trans ?_)
  symm
  exact scat_eq_transportClass.{_, _, _, _, _, _, _, max w b c}
    (hfull.image e F hF) (hE.image e F hF)

end Affine

end

end TauCeti.DirectedDiagram
