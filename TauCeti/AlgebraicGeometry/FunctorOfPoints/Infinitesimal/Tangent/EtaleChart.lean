/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.Tangent.Polynomial
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.ResidueField
import TauCeti.RingTheory.Etale.Coordinates

/-!
# Tangent vectors in étale charts

Let `k` be a field, `F` a presheaf on the algebraic affine site of `k` and `a` an étale chart of
`F` of dimension `d`, with algebra `R` and coordinates `x₁, …, x_d`. A point `v ∈ F(k ⊕ T*)`,
for a `k`-vector space `T`, gives tangent vectors `f φ ∈ F(k[ε])`, `φ ∈ T`
(`CategoryTheory.Functor.tangentFamily`). If the base point of `v` lies in the locus of `a`,
`finrank k T = d` and `φ ↦ f φ` is injective, then every tangent vector of `F` at that base point
is one of the `f φ`. Indeed a tangent vector at the base point is determined by the `ε`-parts of
its coordinates `x₁, …, x_d`, since `R` is étale over `k[X₁, …, X_d]`; for `f φ` these are linear
and injective in `φ`, hence give a bijection `T ≃ kᵈ`.

As a consequence, a tangent polynomial `P` of two maps `c, u : W ⟶ X` at a point `y` in the locus
of a chart of `W` with `P (1) ≠ 0` forces every coincidence of `c` and `u` with values in `k[ε]`
over `y` to be constant.

## Main results

* `TauCeti.FunctorOfPoints.EtaleChart.mem_range_tangentFamily`: the tangent vectors at a point in
  the locus of a chart are the `f φ` of a point `v ∈ F(k ⊕ T*)` over it, for `finrank k T = d`
  and `φ ↦ f φ` injective.
* `TauCeti.FunctorOfPoints.IsTangentPoly.eq_map_sqZeroExtInl_of_app_eq`: a tangent polynomial
  `P` with `P (1) ≠ 0` at a point `y` in the locus of a chart makes every coincidence over `y`
  with values in `k[ε]` the constant point over `y`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
`grh/src/Lib/Cohomology/Hodge/FixedPointFormula.lean`
(`New.Variety.EtaleChart.tangent_mem_range_of_jet`,
`New.Variety.EtaleChart.mem_range_jetTangent_of_injective`,
`New.Variety.IsTangentPoly.constIfCoincident`). There a single chart covering all field
points of `W` is assumed; here one chart containing the point suffices.
-/

public section

open CategoryTheory Opposite CommAlgCat Function Module

universe u

namespace TauCeti.FunctorOfPoints

variable {k : Type u} [Field k] {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
  (a : EtaleChart F d)

/-- **Tangent vectors in a chart.** Let `v ∈ F(k ⊕ T*)`, with `finrank k T = d`, have its base
point in the locus of an étale chart `a` of dimension `d`, and let its tangent vectors
`φ ↦ f φ` be injective. Then every point of `F(k[ε])` over the base point of `v` is some `f φ`:
the coordinates of `a` identify both the `f φ` and the tangent vectors at the base point with
`kᵈ`. -/
theorem EtaleChart.mem_range_tangentFamily {T : Type u} [AddCommGroup T] [Module k T]
    (hT : finrank k T = d)
    {v : (opOp _ ⋙ F).obj (sqZeroExt (.of k k) (Dual k T))}
    (hv : (opOp _ ⋙ F).map (sqZeroExtFst _ _) v ∈ a.locus.obj (op (op (.of k k))))
    (hinj : Injective ((opOp _ ⋙ F).tangentFamily v))
    {w : F.obj (op (op (sqZeroExt (.of k k) k)))}
    (hw : F.map (sqZeroExtFst _ _).op.op w = (opOp _ ⋙ F).map (sqZeroExtFst _ _) v) :
    w ∈ Set.range ((opOp _ ⋙ F).tangentFamily v) := by
  -- `v` and `w` lie in the locus of the chart, so they come from maps `γ` and `α` out of `R`.
  obtain ⟨γ, rfl⟩ := a.mem_locus_obj_iff.1 (a.isOpenSubfunctor_locus.mem_of_map_mem_of_isNilpotent
    (sqZeroExtFst (.of k k) (Dual k T)) TrivSqZeroExt.fst_surjective
    ⟨2, TrivSqZeroExt.kerIdeal_sq k (Dual k T)⟩ hv)
  obtain ⟨α, rfl⟩ := a.mem_locus_obj_iff.1 (a.isOpenSubfunctor_locus.mem_of_map_mem_of_isNilpotent
    (sqZeroExtFst (.of k k) k) TrivSqZeroExt.fst_surjective ⟨2, TrivSqZeroExt.kerIdeal_sq k k⟩
    (by rw [hw]; exact hv))
  -- The tangent vector `f φ` comes from `g φ`; the coordinates of `g φ` are linear in `φ`.
  let g (φ : T) : a.R ⟶ sqZeroExt (.of k k) k := γ ≫ sqZeroExtMap (Dual.eval k T φ)
  have hg (φ : T) :
      (opOp _ ⋙ F).tangentFamily (F.map γ.op.op a.pt) φ = F.map (g φ).op.op a.pt := by
    rw [Functor.tangentFamily_def, Functor.comp_map, opOp_map, ← Functor.map_comp_apply, ← op_comp,
      ← op_comp]
  let L : T →ₗ[k] Fin d → k := .pi fun i ↦ (γ (a.coord i)).snd
  have hL (φ : T) (i : Fin d) : (g φ (a.coord i)).snd = L φ i := TrivSqZeroExt.snd_map _ _
  have hfst (φ : T) : g φ ≫ sqZeroExtFst _ _ = γ ≫ sqZeroExtFst _ _ := by simp [g]
  -- Maps to `k[ε]` with the same base and the same coordinates are equal.
  have hext {β β' : a.R ⟶ sqZeroExt (.of k k) k}
      (hb : β ≫ sqZeroExtFst _ _ = β' ≫ sqZeroExtFst _ _)
      (hc : ∀ i, (β (a.coord i)).snd = (β' (a.coord i)).snd) : β = β' :=
    CommAlgCat.hom_ext <| a.etale_aeval.formallyUnramified.algHom_ext_aeval
      (π := (sqZeroExtFst (.of k k) k).hom) ⟨2, TrivSqZeroExt.kerIdeal_sq k k⟩
      (congrArg CommAlgCat.Hom.hom hb) fun i ↦
        TrivSqZeroExt.ext (ConcreteCategory.congr_hom hb (a.coord i)) (hc i)
  -- `L` is injective, so `T` is finite-dimensional, and `L` is bijective, as `T` and `kᵈ` have
  -- dimension `d`.
  have hLinj : Injective L := fun φ ψ h ↦ hinj <| by
    rw [hg, hg, hext ((hfst φ).trans (hfst ψ).symm) fun i ↦ by rw [hL, hL, h]]
  have : FiniteDimensional k T := Module.Finite.of_injective L hLinj
  obtain ⟨φ, hφ⟩ := (L.injective_iff_surjective_of_finrank_eq_finrank
    (hT.trans (finrank_fin_fun k).symm)).1 hLinj fun i ↦ (α (a.coord i)).snd
  -- `α` has the base of `γ`, as the chart is injective on points, and the coordinates of `g φ`.
  have hbase : α ≫ sqZeroExtFst _ _ = γ ≫ sqZeroExtFst _ _ := a.map_injective <| by
    simp only [op_comp, Functor.map_comp_apply]
    exact hw
  refine ⟨φ, (hg φ).trans ?_⟩
  rw [hext ((hfst φ).trans hbase.symm) fun i ↦ by rw [hL, hφ]]

/-- **Coincidences in the tangent directions of a tangent polynomial are constant.** Let `P` be a
tangent polynomial of rank `d` of `c, u : W ⟶ X` at a point `y ∈ W(k)` in the locus of an étale
chart `a` of `W` of dimension `d`, with `P (1) ≠ 0`. Then every point `x ∈ W(k[ε])` over `y` with
`c x = u x` is the constant point over `y`. -/
theorem IsTangentPoly.eq_map_sqZeroExtInl_of_app_eq {W X : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u}
    {c u : W ⟶ X} (a : EtaleChart W d) {y : W.obj (op (op (.of k k)))}
    (hy : y ∈ a.locus.obj (op (op (.of k k)))) {P : Polynomial k}
    (hP : IsTangentPoly d (Functor.whiskerLeft (opOp _) c) (Functor.whiskerLeft (opOp _) u) y P)
    (hP1 : P.eval 1 ≠ 0) {x : W.obj (op (op (sqZeroExt (.of k k) k)))}
    (hx : W.map (sqZeroExtFst _ _).op.op x = y) (hcu : c.app _ x = u.app _ x) :
    x = W.map (sqZeroExtInl _ _).op.op y := by
  obtain ⟨T, _, _, _, v, A, hT, hv, hc, hu, hPt⟩ := isTangentPoly_iff.1 hP
  have hA : (1 - A).det ≠ 0 := fun h ↦ hP1 (by rw [hPt 1, one_smul, h, mul_zero])
  obtain ⟨φ, rfl⟩ := a.mem_range_tangentFamily hT (hv ▸ hy) hc.of_comp (hx.trans hv.symm)
  rw [tangentFamily_eq_of_app_eq hc hu hA hcu, hv, Functor.comp_map, opOp_map]

end TauCeti.FunctorOfPoints
