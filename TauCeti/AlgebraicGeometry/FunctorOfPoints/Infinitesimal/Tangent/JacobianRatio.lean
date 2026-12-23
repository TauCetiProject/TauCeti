/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.Tangent.Polynomial
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.LinearAlgebra.Determinant.JacobianRatio
public import TauCeti.RingTheory.Etale.Coordinates
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.DualNumber

/-!
# Jacobian ratios of tangent polynomials

Let `E → K` be a map of commutative rings, `X` a functor of points over `E`, `W` one over `K` and
`u, c : W ⟶ X|_K` two maps. At a `K`-point `w` of `W`, a Jacobian ratio of `u, c` for a parameter
`t ∈ K` is the determinant of a matrix `N` with `t du (v) - dc (v) = N (du (v) - dc (v))`, read in
the coordinates of a chart of `X` containing `c w`, for the tangent vectors `v` of `W` at `w` whose
images lie in that chart. Over a field `K`, let `P` be a tangent polynomial of rank `d` of
`(c, u)` at `w` with `P (1) ≠ 0`, and let `w` lie in a chart of `W` with `d` coordinates. Then
`P (t) / P (1)` is a Jacobian ratio, and the coincidences of `u, c` with values in `K[ε]` over `w`
are constant. Without the chart of `W`, every Jacobian ratio is `P (t) / P (1)` as soon as `c w`
lies in a chart of `X`, for instance when `X` has an atlas. These ratios are the local terms of
the fixed point formula in Hodge cohomology.

## Main definitions

* `TauCeti.FunctorOfPoints.EtaleChart.tangentCoord`: the `ε`-parts of the coordinates of a chart
  at a `K[ε]`-point.
* `TauCeti.FunctorOfPoints.HasJacobianRatio u c d t n w`: `n` is a Jacobian ratio of `u, c` at
  `w` for the parameter `t`, in every chart of `X` with `d` coordinates containing `c w`
  (unfolded by `TauCeti.FunctorOfPoints.hasJacobianRatio_iff`).

## Main results

* `TauCeti.FunctorOfPoints.IsTangentPoly.hasJacobianRatio_eval_div`: if `w` lies in a chart of `W`
  with `d` coordinates, a tangent polynomial `P` of rank `d` with `P (1) ≠ 0` gives the Jacobian
  ratio `P (t) / P (1)`.
* `TauCeti.FunctorOfPoints.IsTangentPoly.eq_eval_div_of_hasJacobianRatio`: every Jacobian ratio
  is `P (t) / P (1)` once `c w` lies in a chart of `X`; this does not need a chart of `W`.
* `TauCeti.FunctorOfPoints.IsTangentPoly.existsUnique_hasJacobianRatio`: if `X` has an atlas of
  dimension `d` and `w` lies in a chart of `W` with `d` coordinates, the Jacobian ratio exists and
  is unique.
* `TauCeti.FunctorOfPoints.IsTangentPoly.eq_map_sqZeroExtInl_of_app_eq`: if `w` lies in a chart of
  `W` with `d` coordinates, the `K[ε]`-coincidences over `w` are constant.
* `TauCeti.FunctorOfPoints.EtaleChart.exists_tangentFamily_eq`: in a chart with `d` coordinates,
  the tangent vectors of a jet over a `d`-dimensional space with pairwise distinct tangent vectors
  are all the tangent vectors at its base point.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/Cohomology/Hodge/FixedPointFormula.lean` (declarations `New.Variety.HasJacobianRatio`,
  `New.Variety.IsTangentPoly.hasJacobianRatio_eval_div`,
  `New.Variety.IsTangentPoly.constIfCoincident`,
  `New.Variety.EtaleChart.mem_range_jetTangent_of_injective`,
  `New.Variety.EtaleChart.exists_linearEquiv_coordinate_jetTangent`); Apache 2.0, Copyright 2026
  Anthropic, PBC. The definitions and statements are adapted from these declarations.
-/

public section

open CategoryTheory Opposite Module _root_.TrivSqZeroExt _root_.CommAlgCat

universe u

namespace TauCeti.FunctorOfPoints

section Coordinates

variable {E K : Type u} [CommRing E] [CommRing K] [Algebra E K]
  {X : (CommAlgCat.{u} E)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}

/-- The `ε`-parts of the coordinates of a chart `A` of `X` at a `K[ε]`-point given by
`α : A.R ⟶ K[ε]`. -/
noncomputable abbrev EtaleChart.tangentCoord (A : EtaleChart X d)
    (α : A.R ⟶ (_root_.CommAlgCat.restrictScalars (algebraMap E K)).obj
      (sqZeroExt (.of K K) K)) : Fin d → K :=
  fun i ↦ (α.hom (A.coord i)).snd

/-- Two `K[ε]`-points of a chart with the same base point and the same coordinates are equal. -/
lemma EtaleChart.hom_ext_of_tangentCoord_eq (A : EtaleChart X d)
    {α β : A.R ⟶ (_root_.CommAlgCat.restrictScalars (algebraMap E K)).obj
      (sqZeroExt (.of K K) K)}
    (hfst : α ≫ (_root_.CommAlgCat.restrictScalars (algebraMap E K)).map (sqZeroExtFst _ _) =
      β ≫ (_root_.CommAlgCat.restrictScalars (algebraMap E K)).map (sqZeroExtFst _ _))
    (hcoord : A.tangentCoord α = A.tangentCoord β) : α = β :=
  -- restricting scalars keeps the underlying map `TrivSqZeroExt.fst`, whose kernel has square zero
  A.hom_ext_of_comp_eq ((_root_.CommAlgCat.restrictScalars (algebraMap E K)).map
    (sqZeroExtFst _ _)) ⟨2, by rw [Ideal.zero_eq_bot]; exact TrivSqZeroExt.kerIdeal_sq K K⟩ hfst
    fun i ↦ TrivSqZeroExt.ext
    (congrArg (fun f ↦ (_root_.CommAlgCat.Hom.hom f) (A.coord i)) hfst) (congrFun hcoord i)

section Restricted

variable {T : Type u} [AddCommGroup T] [Module K T]

/-- Let `y` be a point of `X` with values in `K ⊕ T*` (read over `E`) whose base point lies in a
chart `A`. The tangent vectors of `y` in the directions `x ∈ T` lie in the chart, and their
coordinates are `L x` for a `K`-linear map `L : T → K^d`. -/
lemma EtaleChart.exists_linearMap_tangentCoord (A : EtaleChart X d)
    (y : X.obj (op (op ((_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).obj
      (sqZeroExt (.of K K) (Dual K T))))))
    (hy : X.map ((_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).map (sqZeroExtFst _ _)).op.op y ∈
      A.locus.obj (op (op ((_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).obj (.of K K))))) :
    ∃ L : T →ₗ[K] Fin d → K, ∀ x : T,
      (∃ α : A.R ⟶ (_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).obj (sqZeroExt (.of K K) K), X.map α.op.op A.pt =
        X.map ((_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).map (sqZeroExtMap (Dual.eval K T x))).op.op y) ∧
      ∀ α : A.R ⟶ (_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).obj (sqZeroExt (.of K K) K), X.map α.op.op A.pt =
        X.map ((_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).map (sqZeroExtMap (Dual.eval K T x))).op.op y →
          A.tangentCoord α = L x := by
  -- the kernel of `fst`, with scalars restricted, consists of the elements with `fst = 0`, which
  -- are nilpotent
  obtain ⟨γ, hγ⟩ := A.mem_locus_obj_iff.1 (A.isOpenSubfunctor_locus.mem_of_map_mem
    ((_root_.CommAlgCat.restrictScalars (algebraMap E K)).map (sqZeroExtFst _ _))
    (fun a ↦ ⟨TrivSqZeroExt.inl a, rfl⟩) (fun a ha ↦ mem_nilradical.2
      (TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst.2 (by
        rw [show a.fst = 0 from RingHom.mem_ker.1 ha]
        exact IsNilpotent.zero))) hy)
  have hγx (x : T) : X.map ((_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).map (sqZeroExtMap (Dual.eval K T x))).op.op y =
      X.map (γ ≫ (_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).map (sqZeroExtMap (Dual.eval K T x))).op.op A.pt := by
    rw [← hγ, op_comp, op_comp, Functor.map_comp_apply]
  refine ⟨LinearMap.pi fun i ↦ (γ.hom (A.coord i)).snd, fun x ↦ ⟨⟨_, (hγx x).symm⟩,
    fun α hα ↦ ?_⟩⟩
  obtain rfl := A.map_injective (hα.trans (hγx x))
  funext i
  simp [EtaleChart.tangentCoord, TrivSqZeroExt.snd_map]

end Restricted

variable {W : (CommAlgCat.{u} K)ᵒᵖᵒᵖ ⥤ Type u}

/-- The base point of `(opOp _ ⋙ W).map (sqZeroExtFst _ _) v` is `W.map (sqZeroExtFst _ _).op.op`
of `v`, the same map of points read through `opOp`. -/
private lemma map_sqZeroExtFst_eq {M : Type u} [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M]
    [IsCentralScalar K M] {v : (opOp _ ⋙ W).obj (sqZeroExt (.of K K) M)}
    {w : W.obj (op (op (.of K K)))} (hvw : (opOp _ ⋙ W).map (sqZeroExtFst _ _) v = w) :
    W.map (sqZeroExtFst _ _).op.op v = w := by
  rwa [Functor.comp_map, opOp_map] at hvw

/-- Let `v ∈ W(K ⊕ T*)` lie over `w`, with `x ↦ c (f x)` injective on its tangent vectors `f x`,
and let `c w` lie in a chart `A` of `X`. Then each `c (f x)` lies in the chart, with coordinates
`L x` for an injective `K`-linear map `L : T → K^d`. -/
private lemma EtaleChart.exists_injective_tangentCoord {T : Type u} [AddCommGroup T] [Module K T]
    {c : opOp _ ⋙ W ⟶ _root_.CommAlgCat.restrictScalars (algebraMap E K) ⋙ opOp _ ⋙ X}
    {w : W.obj (op (op (.of K K)))} (v : (opOp _ ⋙ W).obj (sqZeroExt (.of K K) (Dual K T)))
    (hvw : (opOp _ ⋙ W).map (sqZeroExtFst _ _) v = w)
    (hinj : Function.Injective (c.app _ ∘ (opOp _ ⋙ W).tangentFamily v)) (A : EtaleChart X d)
    (hw : c.app (.of K K) w ∈ A.locus.obj (op (op ((_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).obj (.of K K))))) :
    ∃ L : T →ₗ[K] Fin d → K, Function.Injective L ∧ ∀ x : T,
      (∃ α : A.R ⟶ (_root_.CommAlgCat.restrictScalars (algebraMap E K)).obj
        (sqZeroExt (.of K K) K), X.map α.op.op A.pt = c.app _ ((opOp _ ⋙ W).tangentFamily v x)) ∧
      ∀ α : A.R ⟶ (_root_.CommAlgCat.restrictScalars (algebraMap E K)).obj
        (sqZeroExt (.of K K) K), X.map α.op.op A.pt = c.app _ ((opOp _ ⋙ W).tangentFamily v x) →
          A.tangentCoord α = L x := by
  have hcf (x : T) : c.app _ ((opOp _ ⋙ W).tangentFamily v x) =
      X.map ((_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).map (sqZeroExtMap (Dual.eval K T x))).op.op (c.app _ v) := by
    rw [Functor.tangentFamily_def, NatTrans.naturality_apply]
    -- `restrictScalars` does not change the underlying map `sqZeroExtMap (Dual.eval K T x)`.
    rfl
  have hb (x : T) : X.map ((_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).map (sqZeroExtFst _ _)).op.op
      (c.app _ ((opOp _ ⋙ W).tangentFamily v x)) = c.app _ w := by
    rw [← hvw, ← Functor.tangentFamily_fst v x, NatTrans.naturality_apply]
    -- As in `hcf`, both sides apply the same map `sqZeroExtFst`, with scalars restricted.
    rfl
  have hy : X.map ((_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).map (sqZeroExtFst _ _)).op.op (c.app _ v) ∈
      A.locus.obj (op (op ((_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).obj (.of K K)))) := by
    rw [← hvw, NatTrans.naturality_apply] at hw
    -- `(restrictScalars ⋙ opOp ⋙ X).map f` is `X.map (restrictScalars.map f).op.op`
    exact hw
  obtain ⟨L, hL⟩ := A.exists_linearMap_tangentCoord (c.app _ v) hy
  -- points of the chart over the tangent vectors `c (f x)` are determined by their coordinates
  have hext {x y : T} {α β : A.R ⟶ (_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).obj (sqZeroExt (.of K K) K)}
      (hα : X.map α.op.op A.pt = c.app _ ((opOp _ ⋙ W).tangentFamily v x))
      (hβ : X.map β.op.op A.pt = c.app _ ((opOp _ ⋙ W).tangentFamily v y))
      (h : A.tangentCoord α = A.tangentCoord β) : α = β :=
    A.hom_ext_of_tangentCoord_eq (A.map_injective (by
      simp only [op_comp, Functor.map_comp_apply, hα, hβ, hb])) h
  have hcoord {x : T} {α : A.R ⟶ (_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).obj (sqZeroExt (.of K K) K)}
      (hα : X.map α.op.op A.pt = c.app _ ((opOp _ ⋙ W).tangentFamily v x)) :
      A.tangentCoord α = L x :=
    (hL x).2 α (hα.trans (hcf x))
  refine ⟨L, fun x y hxy ↦ hinj ?_, fun x ↦ ⟨?_, fun α hα ↦ hcoord hα⟩⟩
  · obtain ⟨α, hα⟩ := (hL x).1
    obtain ⟨β, hβ⟩ := (hL y).1
    rw [← hcf] at hα hβ
    have := hext hα hβ (by rw [hcoord hα, hcoord hβ, hxy])
    simp only [Function.comp_apply, ← hα, ← hβ, this]
  · obtain ⟨α, hα⟩ := (hL x).1
    exact ⟨α, hα.trans (hcf x).symm⟩

/-- The local term of the fixed point formula: `n` is a Jacobian ratio of `u, c : W ⟶ X` at the
`K`-point `w` for the parameter `t`. In every chart `A` of `X` with `d` coordinates containing
`c w` there is a matrix `N` with `det N = n` and `t du (v) - dc (v) = N (du (v) - dc (v))` in the
coordinates of `A`, for every tangent vector `v` of `W` at `w` such that `u v` and `c v` lie in
`A`. If no such chart contains `c w`, every `n` qualifies; when one does and a tangent polynomial
exists, `n` is unique by `TauCeti.FunctorOfPoints.IsTangentPoly.eq_eval_div_of_hasJacobianRatio`. -/
def HasJacobianRatio
    (u c : opOp _ ⋙ W ⟶ _root_.CommAlgCat.restrictScalars (algebraMap E K) ⋙ opOp _ ⋙ X)
    (d : ℕ) (t n : K)
    (w : W.obj (op (op (.of K K)))) : Prop :=
  ∀ A : EtaleChart X d, c.app (.of K K) w ∈ A.locus.obj (op (op ((_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).obj (.of K K)))) →
    ∃ N : Matrix (Fin d) (Fin d) K, N.det = n ∧
      ∀ (v : W.obj (op (op (sqZeroExt (.of K K) K))))
        (α γ : A.R ⟶ (_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).obj (sqZeroExt (.of K K) K)),
        W.map (sqZeroExtFst _ _).op.op v = w →
        X.map α.op.op A.pt = u.app _ v → X.map γ.op.op A.pt = c.app _ v →
        t • A.tangentCoord α - A.tangentCoord γ =
          N.mulVec (A.tangentCoord α - A.tangentCoord γ)

/-- Unfolds `TauCeti.FunctorOfPoints.HasJacobianRatio`. -/
lemma hasJacobianRatio_iff
    {u c : opOp _ ⋙ W ⟶ _root_.CommAlgCat.restrictScalars (algebraMap E K) ⋙ opOp _ ⋙ X}
    {t n : K} {w : W.obj (op (op (.of K K)))} :
    HasJacobianRatio u c d t n w ↔
      ∀ A : EtaleChart X d, c.app (.of K K) w ∈ A.locus.obj
        (op (op ((_root_.CommAlgCat.restrictScalars (algebraMap E K)).obj (.of K K)))) →
      ∃ N : Matrix (Fin d) (Fin d) K, N.det = n ∧
        ∀ (v : W.obj (op (op (sqZeroExt (.of K K) K))))
          (α γ : A.R ⟶ (_root_.CommAlgCat.restrictScalars
            (algebraMap E K)).obj (sqZeroExt (.of K K) K)),
          W.map (sqZeroExtFst _ _).op.op v = w →
          X.map α.op.op A.pt = u.app _ v → X.map γ.op.op A.pt = c.app _ v →
          t • A.tangentCoord α - A.tangentCoord γ =
            N.mulVec (A.tangentCoord α - A.tangentCoord γ) :=
  Iff.rfl

end Coordinates

section Field

variable {E K : Type u} [CommRing E] [Field K] [Algebra E K]
  {X : (CommAlgCat.{u} E)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ} {W : (CommAlgCat.{u} K)ᵒᵖᵒᵖ ⥤ Type u}

/-- A chart of `W` over `K` containing the base point of a jet `v ∈ W(K ⊕ T*)` whose tangent
vectors `f x` are pairwise distinct, with `dim T = d`: every tangent vector at the base point is
some `f x`. -/
lemma EtaleChart.exists_tangentFamily_eq {T : Type u} [AddCommGroup T] [Module K T]
    (B : EtaleChart W d) [FiniteDimensional K T]
    (hT : finrank K T = d) (v : W.obj (op (op (sqZeroExt (.of K K) (Dual K T)))))
    (hv : W.map (sqZeroExtFst _ _).op.op v ∈ B.locus.obj (op (op (.of K K))))
    (hinj : Function.Injective ((opOp _ ⋙ W).tangentFamily v))
    (v' : W.obj (op (op (sqZeroExt (.of K K) K))))
    (hv' : W.map (sqZeroExtFst _ _).op.op v' = W.map (sqZeroExtFst _ _).op.op v) :
    ∃ x, (opOp _ ⋙ W).tangentFamily v x = v' := by
  have hsurj {M : Type u} [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M] :
      Function.Surjective (sqZeroExtFst (.of K K) M).hom := fun a ↦ ⟨TrivSqZeroExt.inl a, rfl⟩
  -- the kernel of `fst` consists of the elements with `fst = 0`, which are nilpotent
  have hnil {M : Type u} [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M] :
      RingHom.ker ((sqZeroExtFst (.of K K) M).hom : TrivSqZeroExt K M →+* K) ≤
        nilradical (TrivSqZeroExt K M) := fun a ha ↦ mem_nilradical.2
    (TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst.2 (by
      rw [show a.fst = 0 from RingHom.mem_ker.1 ha]
      exact IsNilpotent.zero))
  obtain ⟨γ, hγ⟩ := B.mem_locus_obj_iff.1 (B.isOpenSubfunctor_locus.mem_of_map_mem
    (sqZeroExtFst _ _) hsurj hnil hv)
  obtain ⟨β, hβ⟩ := B.mem_locus_obj_iff.1 (B.isOpenSubfunctor_locus.mem_of_map_mem
    (sqZeroExtFst _ _) hsurj hnil (hv' ▸ hv))
  -- the tangent vector in the direction `x` is given by `γ ≫ (evaluation at x)`
  have hf (x : T) : (opOp _ ⋙ W).tangentFamily v x =
      W.map (γ ≫ sqZeroExtMap (Dual.eval K T x)).op.op B.pt := by
    rw [Functor.tangentFamily_def, ← hγ, op_comp, op_comp, Functor.map_comp_apply,
      Functor.comp_map, opOp_map]
  have hbase (x : T) : (γ ≫ sqZeroExtMap (Dual.eval K T x)) ≫ sqZeroExtFst _ _ =
      γ ≫ sqZeroExtFst _ _ := by rw [Category.assoc, sqZeroExtMap_fst]
  let L : T →ₗ[K] Fin d → K := LinearMap.pi fun i ↦ (γ.hom (B.coord i)).snd
  have hL (x : T) (i : Fin d) :
      ((γ ≫ sqZeroExtMap (Dual.eval K T x)).hom (B.coord i)).snd = L x i := by
    simp [L, TrivSqZeroExt.snd_map]
  have hext {α α' : B.R ⟶ sqZeroExt (.of K K) K}
      (h1 : α ≫ sqZeroExtFst _ _ = α' ≫ sqZeroExtFst _ _)
      (h2 : ∀ i, (α.hom (B.coord i)).snd = (α'.hom (B.coord i)).snd) : α = α' :=
    B.hom_ext_of_comp_eq (sqZeroExtFst _ _)
      ⟨2, by rw [Ideal.zero_eq_bot]; exact TrivSqZeroExt.kerIdeal_sq K K⟩ h1 fun i ↦
      TrivSqZeroExt.ext (congrArg (fun f ↦ f.hom (B.coord i)) h1) (h2 i)
  have hLinj : Function.Injective L := fun x y hxy ↦ hinj <| by
    rw [hf, hf, hext ((hbase x).trans (hbase y).symm) fun i ↦ by rw [hL, hL, hxy]]
  have hLbij : Function.Bijective L :=
    ⟨hLinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hT, finrank_fin_fun])).1 hLinj⟩
  obtain ⟨x, hx⟩ := hLbij.2 fun i ↦ (β.hom (B.coord i)).snd
  -- both bases send the point of the chart to the base point of `v`
  have h1 : (γ ≫ sqZeroExtMap (Dual.eval K T x)) ≫ sqZeroExtFst _ _ = β ≫ sqZeroExtFst _ _ :=
    B.map_injective (by simp only [hbase, op_comp, Functor.map_comp_apply, hγ, hβ, hv'])
  refine ⟨x, ?_⟩
  rw [hf, ← hβ, hext h1 fun i ↦ by rw [hL, hx]]

/-- **Jacobian ratio of a tangent polynomial.** Let `P` be a tangent polynomial of rank `d` of
`c, u` at `w` with `P (1) ≠ 0`, and let `w` lie in a chart of `W` with `d` coordinates. Then
`P (t) / P (1)` is a Jacobian ratio of `u, c` at `w` for the parameter `t`. -/
theorem IsTangentPoly.hasJacobianRatio_eval_div
    {u c : opOp _ ⋙ W ⟶ _root_.CommAlgCat.restrictScalars (algebraMap E K) ⋙ opOp _ ⋙ X}
    {w : W.obj (op (op (.of K K)))} {P : Polynomial K} (hP : IsTangentPoly d c u w P)
    (B : EtaleChart W d) (hwB : w ∈ B.locus.obj (op (op (.of K K))))
    (hP1 : P.eval 1 ≠ 0) (t : K) :
    HasJacobianRatio u c d t (P.eval t / P.eval 1) w := by
  obtain ⟨T, _, _, _, v, S, hT, hvw, hinj, hu, hPe⟩ := isTangentPoly_iff.1 hP
  intro A hw
  obtain ⟨L, hLinj, hL⟩ := A.exists_injective_tangentCoord v hvw hinj hw
  have hdim : finrank K T = finrank K (Fin d → K) := by rw [hT, Module.finrank_fin_fun]
  have hS : (1 - S).det ≠ 0 := fun h ↦ hP1 (by rw [hPe 1, one_smul, h, mul_zero])
  obtain ⟨N, hN, -⟩ := LinearMap.existsUnique_comp_comp_sub_eq hLinj hdim hS (t • (L ∘ₗ S) - L)
  refine ⟨LinearMap.toMatrix' N, ?_, fun v' α γ hv' hα hγ ↦ ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact LinearMap.det_eq_eval_div_eval_one hLinj hdim hPe hP1 hN
  obtain ⟨x, rfl⟩ := B.exists_tangentFamily_eq hT v (map_sqZeroExtFst_eq hvw ▸ hwB)
    hinj.of_comp v' (hv'.trans (map_sqZeroExtFst_eq hvw).symm)
  rw [(hL x).2 γ hγ, (hL (S x)).2 α (hα.trans (hu x)), LinearMap.toMatrix'_mulVec]
  simpa using (LinearMap.congr_fun hN x).symm

/-- **The Jacobian ratio is unique.** Let `P` be a tangent polynomial of rank `d` of `c, u` at `w`
with `P (1) ≠ 0`. If `c w` lies in a chart `A` of `X` with `d` coordinates, every Jacobian ratio
of `u, c` at `w` for `t` is `P (t) / P (1)`. -/
theorem IsTangentPoly.eq_eval_div_of_hasJacobianRatio
    {u c : opOp _ ⋙ W ⟶ _root_.CommAlgCat.restrictScalars (algebraMap E K) ⋙ opOp _ ⋙ X}
    {w : W.obj (op (op (.of K K)))} {P : Polynomial K} (hP : IsTangentPoly d c u w P)
    (hP1 : P.eval 1 ≠ 0) {t n : K} (h : HasJacobianRatio u c d t n w) (A : EtaleChart X d)
    (hw : c.app (.of K K) w ∈ A.locus.obj (op (op ((_root_.CommAlgCat.restrictScalars
      (algebraMap E K)).obj (.of K K))))) :
    n = P.eval t / P.eval 1 := by
  obtain ⟨T, _, _, _, v, S, hT, hvw, hinj, hu, hPe⟩ := isTangentPoly_iff.1 hP
  obtain ⟨L, hLinj, hL⟩ := A.exists_injective_tangentCoord v hvw hinj hw
  obtain ⟨N, rfl, hN⟩ := hasJacobianRatio_iff.1 h A hw
  have hdim : finrank K T = finrank K (Fin d → K) := by rw [hT, Module.finrank_fin_fun]
  have hN' : N.mulVecLin ∘ₗ (L ∘ₗ S - L) = t • (L ∘ₗ S) - L := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨γ, hγ⟩ := (hL x).1
    obtain ⟨α, hα⟩ := (hL (S x)).1
    have h := hN ((opOp _ ⋙ W).tangentFamily v x) α γ
      ((Functor.tangentFamily_fst v x).trans hvw) (hα.trans (hu x).symm) hγ
    rw [(hL (S x)).2 α hα, (hL x).2 γ hγ] at h
    simpa [Matrix.mulVecLin_apply] using h.symm
  rw [← Matrix.det_mulVecLin N]
  exact LinearMap.det_eq_eval_div_eval_one hLinj hdim hPe hP1 hN'

/-- **Existence and uniqueness of the Jacobian ratio.** Let `X` have an atlas of dimension `d`, and
let `P` be a tangent polynomial of rank `d` of `c, u` at `w` with `P (1) ≠ 0`, where `w` lies in a
chart of `W` with `d` coordinates. Then `u, c` have exactly one Jacobian ratio at `w` for `t`; it
is `P (t) / P (1)` by `TauCeti.FunctorOfPoints.IsTangentPoly.hasJacobianRatio_eval_div`. -/
theorem IsTangentPoly.existsUnique_hasJacobianRatio (hX : HasAtlas X d)
    {u c : opOp _ ⋙ W ⟶ _root_.CommAlgCat.restrictScalars (algebraMap E K) ⋙ opOp _ ⋙ X}
    {w : W.obj (op (op (.of K K)))} {P : Polynomial K} (hP : IsTangentPoly d c u w P)
    (B : EtaleChart W d) (hwB : w ∈ B.locus.obj (op (op (.of K K)))) (hP1 : P.eval 1 ≠ 0)
    (t : K) : ∃! n, HasJacobianRatio u c d t n w := by
  refine ⟨_, hP.hasJacobianRatio_eval_div B hwB hP1 t, fun n h ↦ ?_⟩
  obtain ⟨_, -, hcover⟩ := hX.exists_finite_charts
  obtain ⟨A, -, hA⟩ := hcover _ (Field.toIsField K) (c.app (.of K K) w)
  exact hP.eq_eval_div_of_hasJacobianRatio hP1 h A hA

/-- **Coincidences over a tangent polynomial are constant.** Let `P` be a tangent polynomial of
rank `d` of `c, u` at `w` with `P (1) ≠ 0`, and let `w` lie in a chart of `W` with `d` coordinates.
Then every `K[ε]`-point `v'` of `W` over `w` with `c v' = u v'` is the constant point at `w`. -/
theorem IsTangentPoly.eq_map_sqZeroExtInl_of_app_eq {Z : CommAlgCat.{u} K ⥤ Type u}
    {u c : opOp _ ⋙ W ⟶ Z} {w : W.obj (op (op (.of K K)))} {P : Polynomial K}
    (hP : IsTangentPoly d c u w P) (B : EtaleChart W d)
    (hwB : w ∈ B.locus.obj (op (op (.of K K)))) (hP1 : P.eval 1 ≠ 0)
    {v' : W.obj (op (op (sqZeroExt (.of K K) K)))} (hv' : W.map (sqZeroExtFst _ _).op.op v' = w)
    (hcu : c.app _ v' = u.app _ v') : v' = W.map (sqZeroExtInl _ _).op.op w := by
  obtain ⟨T, _, _, _, v, S, hT, hvw, hinj, hu, hPe⟩ := isTangentPoly_iff.1 hP
  have hS : (1 - S).det ≠ 0 := fun h ↦ hP1 (by rw [hPe 1, one_smul, h, mul_zero])
  obtain ⟨x, rfl⟩ := B.exists_tangentFamily_eq hT v (map_sqZeroExtFst_eq hvw ▸ hwB)
    hinj.of_comp v' (hv'.trans (map_sqZeroExtFst_eq hvw).symm)
  rw [← hvw]
  exact tangentFamily_eq_of_app_eq hinj hu hS hcu

end Field

end TauCeti.FunctorOfPoints
