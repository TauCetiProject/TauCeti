/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.SubspaceStabilizer
public import TauCeti.LinearAlgebra.ExteriorAlgebra.TopSubspace
public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.BaseChange
public import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Noetherian
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.ExteriorAlgebra.Subspace

/-!
# Chevalley's theorem over a principal ideal domain

Let `G` be a flat affine group scheme over a principal ideal domain `R`, and let `P` be a flat
closed subgroup scheme with finitely generated defining ideal `I`. Then `P` is the stabilizer of a
line in a representation of `G` on a finite free `R`-module, and the line is spanned by a unimodular
vector (`TauCeti.HopfIdeal.exists_comodule_mem_quotientPointsSubgroup_iff`). The stabilizer is
computed over every `R`-algebra, so the statement is compatible with every base change, in
particular with passing to the generic and to the closed fibre of a discrete valuation ring.

The proof is that over a field. Choose a finite subcomodule `W` of the regular representation that
contains generators of `I`. Then `P` is the stabilizer of `W ∩ I`. The quotient `W / (W ∩ I)` embeds
in the coordinate ring of `P`, which is flat, so it is torsion-free, hence free. Therefore `W ∩ I`
is a direct summand of `W`, of rank `d` say, and `⋀ᵈ (W ∩ I)` is a line in `⋀ᵈ W` spanned by a
unimodular vector. It has the same stabilizer as `W ∩ I`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 4.27 and Lemma 4.28, for groups over a field.
-/

public section

open scoped TensorProduct
open CategoryTheory WithConv

universe u v w

namespace TauCeti.HopfIdeal

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R}

/-- **Chevalley's theorem over a principal ideal domain.** A flat closed subgroup `P` with finitely
generated defining ideal of a flat affine group `G` over a principal ideal domain `R` is the
stabilizer of the line spanned by a unimodular vector `v` in a representation `V` of `G` that is
finite free over `R`: for every `R`-algebra `A`, a point of `G(A)` lies in `P(A)` exactly when it
maps the submodule `A v` of `A ⊗ V` onto itself. -/
theorem exists_comodule_mem_quotientPointsSubgroup_iff [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Flat R H] (I : HopfIdeal R H) (hI : I.toIdeal.FG)
    [Module.Flat R (CommHopfAlgCat.quotient H I)] :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module R V) (_ : Comodule R H V)
      (_ : Module.Free R V) (_ : Module.Finite R V) (v : V), Module.IsUnimodular R v ∧
      ∀ (A : CommAlgCat.{w} R) (g : HopfAlgebra.points (R := R) (H := H) A),
        g ∈ CommHopfAlgCat.quotientPointsSubgroup H I A ↔
          ((R ∙ v).baseChange A).map (Comodule.endOfPoint V g.ofConv) = (R ∙ v).baseChange A := by
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp hI
  obtain ⟨W, hW, hsW⟩ := Subcomodule.exists_finite_subcomodule_of_fg_of_flat (R := R) (C := H)
    (Submodule.span R s) (Submodule.fg_span hs)
  have hgen : I.toIdeal ≤ Ideal.span ((W : Set H) ∩ (I : Set H)) := by
    refine hspan.ge.trans (Ideal.span_mono fun x hx ↦ ⟨hsW (Submodule.subset_span hx), ?_⟩)
    exact hspan.le (Submodule.subset_span hx)
  let : AddCommGroup W := inferInstanceAs (AddCommGroup W.toSubmodule)
  have : Module.Finite R W := hW
  have : Module.IsTorsionFree R H := Module.Flat.isTorsionFree
  have : Module.IsTorsionFree R (CommHopfAlgCat.quotient H I) := Module.Flat.isTorsionFree
  have : Module.IsTorsionFree R W :=
    Function.Injective.moduleIsTorsionFree _ W.toSubmodule.injective_subtype fun _ _ ↦ rfl
  -- `W / (W ∩ I)` embeds in the flat coordinate ring of the subgroup, so it is free.
  let q : W →ₗ[R] CommHopfAlgCat.quotient H I :=
    (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap ∘ₗ W.toSubmodule.subtype
  have hq : LinearMap.ker q = I.definingSubspace W := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem.trans (I.mem_definingSubspace W x).symm
  have : Module.IsTorsionFree R (W ⧸ I.definingSubspace W) :=
    Function.Injective.moduleIsTorsionFree _ (LinearMap.ker_eq_bot.mp
      ((I.definingSubspace W).ker_liftQ_eq_bot q hq.ge hq.le)) (map_smul _)
  obtain ⟨n, b, s, hbs⟩ := (I.definingSubspace W).exists_basis_span_image_eq_of_free
  let := Comodule.exteriorPower R H W s.card
  let v := b.exteriorPower s.card ⟨s, rfl⟩
  have hline : LinearMap.range (_root_.exteriorPower.map s.card (I.definingSubspace W).subtype) =
      R ∙ v := by
    refine Submodule.map_injective_of_injective (⋀[R]^s.card W).injective_subtype ?_
    rw [exteriorPower.map_subtype_range_map, ← hbs, b.map_ι_span_pow_eq_span_exteriorAlgebra,
      Submodule.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ R ∙ x) (ExteriorAlgebra.basis_eq_coe_basis b ⟨s, rfl⟩)
  refine ⟨⋀[R]^s.card W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    v, Module.isUnimodular_of_apply_eq_one (f := (b.exteriorPower s.card).coord ⟨s, rfl⟩)
      (by simp [v]), fun A g ↦ ?_⟩
  rw [← hline, Comodule.map_endOfPoint_baseChange_range_exteriorPowerMap_eq_iff]
  have hWA : (I.definingSubspace W).baseChange A =
      Submodule.span A ((b.baseChange A) '' (s : Set _)) := by
    rw [← hbs, Submodule.baseChange_span, Set.image_image]
    exact congrArg _ (by ext; simp)
  rw [hWA, (b.baseChange A).map_ι_span_pow_eq_span_exteriorAlgebra s,
    ← Comodule.pointsAction_toLinearMap,
    (b.baseChange A).map_span_exteriorAlgebra_eq_iff s, ← hWA, Comodule.pointsAction_toLinearMap]
  constructor
  · exact fun hg ↦ Comodule.map_endOfPoint_eq_of_mapsTo W g g⁻¹ (mul_inv_cancel g) _
      (I.endOfPoint_mapsTo_definingSubspace_of_flat_quotient W A g hg)
      (I.endOfPoint_mapsTo_definingSubspace_of_flat_quotient W A g⁻¹ (inv_mem hg))
  · exact fun hg ↦ I.mem_quotientPointsSubgroup_of_mapsTo_definingSubspace W hgen A g
      fun x hx ↦ hg ▸ Submodule.mem_map_of_mem hx

end TauCeti.HopfIdeal
