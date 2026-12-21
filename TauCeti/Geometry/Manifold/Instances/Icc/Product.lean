/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.Instances.Icc.Boundary
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Height
public import TauCeti.Topology.Homeomorph.Prod
import TauCeti.Geometry.Manifold.Boundary.SmoothMap
import TauCeti.Geometry.Manifold.ContMDiff.Pullback

/-!
# Products with a closed interval as manifolds with boundary

For a boundaryless model `J` of dimension `n`, the product model `J.prod (𝓡∂ 1)` on
`Y × Icc a b` is convenient for writing maps, but the boundary manifold construction
uses a single half-space model. `ModelWithCorners.prodIccBandChartedSpace` gives this second
atlas by pulling back `TauCeti.scalarRegularBandChartedSpace` for the height on `Y × ℝ`.
In particular the inward coordinate is in slot zero, not the last slot.

Compose with the identity diffeomorphism `J.prodIccBandDiffeomorph` or its inverse to
check smoothness componentwise in the product model while working with the half-space
atlas. `J.prodIccBandBoundaryDiffeomorph` identifies the boundary manifold with `Y ⊕ Y`,
with the lower face on the left, and `J.prodIccBandBoundaryDiffeomorphProd` identifies it with
`Y` times the two endpoints of `[a, b]`.
-/

public section

noncomputable section

open Module Set TauCeti
open scoped Manifold ContDiff Topology Fact.Manifold

namespace ModelWithCorners

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) [J.Boundaryless] [FiniteDimensional ℝ E]
  (Y : Type*) [TopologicalSpace Y] [ChartedSpace H Y] {n : ℕ} (hn : finrank ℝ E = n)
  (a b : ℝ) [hab : Fact (a < b)] {k : ℕ∞ω}

/-- The half-space atlas on `Y × [a,b]` transported by `Homeomorph.Set.preimageSnd`
from the regular band of `Prod.snd`. Use as a local instance alongside the usual product atlas. -/
@[instance_reducible]
def prodIccBandChartedSpace : ChartedSpace (EuclideanHalfSpace (n + 1)) (Y × Icc a b) :=
  letI := scalarRegularBandChartedSpace (M := Y × ℝ) (contMDiff_snd (I := J) (J := 𝓘(ℝ)))
    (finrank_prod_ring hn) (isRegularValue_snd a) (isRegularValue_snd b) hab.out
  (Homeomorph.Set.preimageSnd (X := Y) (Icc a b)).symm.pullbackChartedSpace

/-- The half-space atlas is the pullback of the regular-band atlas by the map
`(y, t) ↦ ⟨(y, ↑t), t.property⟩`. -/
theorem prodIccBandChartedSpace_eq :
    letI := scalarRegularBandChartedSpace (M := Y × ℝ) (contMDiff_snd (I := J) (J := 𝓘(ℝ)))
      (finrank_prod_ring hn) (isRegularValue_snd a) (isRegularValue_snd b) hab.out
    J.prodIccBandChartedSpace Y hn a b =
      (Homeomorph.Set.preimageSnd (X := Y) (Icc a b)).symm.pullbackChartedSpace := (rfl)

/-- The product with a closed interval is a manifold with boundary in the transported atlas. -/
theorem isManifold_prodIccBand [IsManifold J k Y] :
    letI := J.prodIccBandChartedSpace Y hn a b
    IsManifold (𝓡∂ (n + 1)) k (Y × Icc a b) := by
  by_cases hk : k = 0
  · subst k; infer_instance
  rw [prodIccBandChartedSpace_eq]
  refine (Homeomorph.Set.preimageSnd (X := Y) (Icc a b)).symm.pullback_isManifold
    (𝓡∂ (n + 1)) k (cM := ?_) (manifoldM := ?_)
  exact isManifold_scalarRegularBand (finrank_prod_ring hn)
    (isRegularValue_snd (I := J) (M := Y) a) (isRegularValue_snd b)
    (ENat.one_le_iff_ne_zero_withTop.mpr hk) contMDiff_snd hab.out

/-- The identity on points in both directions. Composition transfers `C^k` smoothness
between the transported half-space atlas and Mathlib's product structure, even before
establishing smooth compatibility of the charts of `Y`. -/
def prodIccBandDiffeomorph :
    letI := J.prodIccBandChartedSpace Y hn a b
    (Y × Icc a b) ≃ₘ^k⟮𝓡∂ (n + 1), J.prod (𝓡∂ 1)⟯ Y × Icc a b := by
  letI := scalarRegularBandChartedSpace (M := Y × ℝ) (contMDiff_snd (I := J) (J := 𝓘(ℝ)))
    (finrank_prod_ring hn) (isRegularValue_snd a) (isRegularValue_snd b) hab.out
  let e := Homeomorph.Set.preimageSnd (X := Y) (Icc a b)
  letI := J.prodIccBandChartedSpace Y hn a b
  refine { Equiv.refl _ with contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · rw [prodIccBandChartedSpace_eq]
    have hv := (contMDiff_subtypeVal_comp_scalarRegularBand_snd_iff (I := J) hn hab.out).mpr
      (e.symm.contMDiff_pullbackChartedSpace (I := 𝓡∂ (n + 1)) (n := k))
    rw [Homeomorph.Set.subtypeVal_comp_preimageSnd_symm] at hv
    exact hv.fst.prodMk (contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨continuous_snd, hv.snd⟩)
  · rw [prodIccBandChartedSpace_eq]
    apply e.symm.contMDiff_pullbackChartedSpace_right_iff.mpr
    rw [Equiv.refl_symm, Equiv.coe_refl, Function.comp_id]
    apply (contMDiff_subtypeVal_comp_scalarRegularBand_snd_iff (I := J) hn hab.out).mp
    rw [Homeomorph.Set.subtypeVal_comp_preimageSnd_symm]
    exact contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

@[simp]
theorem coe_prodIccBandDiffeomorph :
    ⇑(J.prodIccBandDiffeomorph Y hn a b (k := k)) = id := (rfl)

@[simp]
theorem coe_prodIccBandDiffeomorph_symm :
    letI := J.prodIccBandChartedSpace Y hn a b
    ⇑(J.prodIccBandDiffeomorph Y hn a b (k := k)).symm = id := (rfl)

/-- The two ends form the whole boundary for the transported half-space atlas, even
without differentiability assumptions on `Y`. Here `⊥` and `⊤` are the heights `a` and `b`. -/
theorem boundary_prodIccBand :
    letI := J.prodIccBandChartedSpace Y hn a b
    (𝓡∂ (n + 1)).boundary (Y × Icc a b) = univ ×ˢ ({⊥, ⊤} : Set (Icc a b)) := by
  let := J.prodIccBandChartedSpace Y hn a b
  refine Eq.trans ?_ (boundary_product (M := Y) J)
  ext x
  exact (OpenPartialHomeomorph.refl _).isBoundaryPoint_iff (𝓡∂ (n + 1)) (J.prod (𝓡∂ 1))
    (by rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hn])
    (x := x) (mem_univ _)

/-- A point of the cylinder lies on its boundary exactly at an endpoint height. -/
@[simp]
theorem mem_boundary_prodIccBand (x : Y × Icc a b) :
    letI := J.prodIccBandChartedSpace Y hn a b
    x ∈ (𝓡∂ (n + 1)).boundary (Y × Icc a b) ↔ x.2 = ⊥ ∨ x.2 = ⊤ := by
  simp [J.boundary_prodIccBand Y hn a b]

private def prodIccBandBoundaryEquiv :
    letI := J.prodIccBandChartedSpace Y hn a b
    (Y ⊕ Y) ≃ ↥((𝓡∂ (n + 1)).boundary (Y × Icc a b)) := by
  classical
  letI := J.prodIccBandChartedSpace Y hn a b
  let face (t : Icc a b) := (Prod.snd ⁻¹' {t} : Set (Y × Icc a b))
  let proj (t : Icc a b) : face t ≃ Y :=
    (Homeomorph.Set.preimageSnd {t}).toEquiv.trans (Equiv.prodUnique _ _)
  have hne : (⊥ : Icc a b) ≠ ⊤ := ne_of_apply_ne Subtype.val (by simp [hab.out.ne])
  have hd : Disjoint (face ⊥) (face ⊤) := (Set.disjoint_singleton.mpr hne).preimage Prod.snd
  let B := (𝓡∂ (n + 1)).boundary (Y × Icc a b)
  let ends : B ≃ ↥(face ⊥ ∪ face ⊤) := Equiv.subtypeEquivRight (J.mem_boundary_prodIccBand Y hn a b)
  exact ((ends.trans (Equiv.Set.union hd)).trans ((proj ⊥).sumCongr (proj ⊤))).symm

-- On either summand, `prodUnique.symm` pairs `y` with the unique endpoint in the
-- singleton. `preimageSnd.symm`, `union.symm` and `ends.symm` just repackage that pair.
private theorem prodIccBandBoundaryEquiv_inl (y : Y) :
    J.prodIccBandBoundaryEquiv Y hn a b (.inl y) =
      ⟨(y, ⊥), (J.mem_boundary_prodIccBand Y hn a b _).mpr (.inl rfl)⟩ := (rfl)

private theorem prodIccBandBoundaryEquiv_inr (y : Y) :
    J.prodIccBandBoundaryEquiv Y hn a b (.inr y) =
      ⟨(y, ⊤), (J.mem_boundary_prodIccBand Y hn a b _).mpr (.inr rfl)⟩ := (rfl)

private theorem prodIccBandBoundaryEquiv_symm_apply :
    letI := J.prodIccBandChartedSpace Y hn a b
    ∀ x : (𝓡∂ (n + 1)).boundary (Y × Icc a b),
      (J.prodIccBandBoundaryEquiv Y hn a b).symm x =
        if x.val.2 = ⊥ then .inl x.val.1 else .inr x.val.1 := by
  classical
  intro x
  rw [Equiv.symm_apply_eq]
  split
  · rename_i h
    rw [prodIccBandBoundaryEquiv_inl]
    exact Subtype.ext (Prod.ext rfl h)
  · rename_i h
    have ht := ((J.mem_boundary_prodIccBand Y hn a b _).mp x.property).resolve_left h
    rw [prodIccBandBoundaryEquiv_inr]
    exact Subtype.ext (Prod.ext rfl ht)

/-- The two endpoint inclusions into the induced boundary manifold, lower end first.
The inverse projects to `Y` in the summand selected by the endpoint height. -/
def prodIccBandBoundaryDiffeomorph :
    letI := J.prodIccBandChartedSpace Y hn a b
    (Y ⊕ Y) ≃ₘ^k⟮J, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary (Y × Icc a b)) := by
  letI := J.prodIccBandChartedSpace Y hn a b
  have hb := J.mem_boundary_prodIccBand Y hn a b
  let B := (𝓡∂ (n + 1)).boundary (Y × Icc a b)
  let D := J.prodIccBandDiffeomorph Y hn a b (k := k)
  refine { J.prodIccBandBoundaryEquiv Y hn a b with contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · have hs (t : Icc a b) : ContMDiff J (𝓡∂ (n + 1)) k (fun y : Y ↦ (y, t)) := by
      simpa only [D, coe_prodIccBandDiffeomorph_symm, Function.id_comp, id_eq] using
        D.symm.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := t)))
    refine ContMDiff.congr (f := Sum.elim (fun y ↦ (⟨(y, ⊥), (hb _).mpr (.inl rfl)⟩ : B))
      (fun y ↦ (⟨(y, ⊤), (hb _).mpr (.inr rfl)⟩ : B))) ?_ ?_
    · exact (contMDiff_iff_comp_subtypeVal_boundary.mpr (hs ⊥)).sumElim
        (contMDiff_iff_comp_subtypeVal_boundary.mpr (hs ⊤))
    · rintro (y | y)
      · exact J.prodIccBandBoundaryEquiv_inl Y hn a b y
      · exact J.prodIccBandBoundaryEquiv_inr Y hn a b y
  · have hf : ContMDiff (𝓡∂ (n + 1)) J k (@Prod.fst Y (Icc a b)) := by
      simpa only [D, coe_prodIccBandDiffeomorph, id_eq] using D.contMDiff.fst
    let L : Set B := {x | x.val.2 = ⊥}
    have hL : IsClopen L := by
      refine ⟨isClosed_eq continuous_subtypeVal.snd continuous_const, isClosed_compl_iff.mp ?_⟩
      have hc : Lᶜ = {x : B | x.val.2 = ⊤} := by
        ext x
        refine ⟨((hb _).mp x.property).resolve_left, fun h ↦ ne_of_eq_of_ne h ?_⟩
        exact ne_of_apply_ne Subtype.val (by simp [hab.out.ne'])
      rw [hc]
      exact isClosed_eq continuous_subtypeVal.snd continuous_const
    have hp := hf.comp_subtypeVal_boundary
    refine ((ContMDiff.inl.comp hp).piecewise (s := L) (ContMDiff.inr.comp hp)
      (by simp [hL.frontier_eq])).congr fun x ↦ ?_
    simp [prodIccBandBoundaryEquiv_symm_apply, Set.piecewise, L]

/-- The left summand is the lower face, at height `a`. -/
@[simp]
theorem prodIccBandBoundaryDiffeomorph_inl (y : Y) :
    J.prodIccBandBoundaryDiffeomorph Y hn a b (k := k) (.inl y) =
      ⟨(y, ⊥), (J.mem_boundary_prodIccBand Y hn a b _).mpr (.inl rfl)⟩ :=
  J.prodIccBandBoundaryEquiv_inl Y hn a b y

/-- The right summand is the upper face, at height `b`. -/
@[simp]
theorem prodIccBandBoundaryDiffeomorph_inr (y : Y) :
    J.prodIccBandBoundaryDiffeomorph Y hn a b (k := k) (.inr y) =
      ⟨(y, ⊤), (J.mem_boundary_prodIccBand Y hn a b _).mpr (.inr rfl)⟩ :=
  J.prodIccBandBoundaryEquiv_inr Y hn a b y

/-- The inverse sends a boundary point to the summand specified by its height. -/
theorem prodIccBandBoundaryDiffeomorph_symm_apply :
    letI := J.prodIccBandChartedSpace Y hn a b
    ∀ x : (𝓡∂ (n + 1)).boundary (Y × Icc a b),
      (J.prodIccBandBoundaryDiffeomorph Y hn a b (k := k)).symm x =
        if x.val.2 = ⊥ then .inl x.val.1 else .inr x.val.1 :=
  J.prodIccBandBoundaryEquiv_symm_apply Y hn a b

@[simp]
theorem prodIccBandBoundaryDiffeomorph_symm_bot (y : Y) :
    letI := J.prodIccBandChartedSpace Y hn a b
    ∀ h, (J.prodIccBandBoundaryDiffeomorph Y hn a b (k := k)).symm ⟨(y, ⊥), h⟩ = .inl y := by
  intro _
  simpa only [prodIccBandBoundaryDiffeomorph_inl] using
    (J.prodIccBandBoundaryDiffeomorph Y hn a b (k := k)).symm_apply_apply (.inl y)

@[simp]
theorem prodIccBandBoundaryDiffeomorph_symm_top (y : Y) :
    letI := J.prodIccBandChartedSpace Y hn a b
    ∀ h, (J.prodIccBandBoundaryDiffeomorph Y hn a b (k := k)).symm ⟨(y, ⊤), h⟩ = .inr y := by
  intro _
  simpa only [prodIccBandBoundaryDiffeomorph_inr] using
    (J.prodIccBandBoundaryDiffeomorph Y hn a b (k := k)).symm_apply_apply (.inr y)

/-- The boundary of the cylinder `Y × [a, b]` is `Y` times the boundary `{⊥, ⊤}` of `[a, b]`:
the point `(y, z)` of a face corresponds to the pair of `y` and the endpoint `z`. -/
def prodIccBandBoundaryDiffeomorphProd :
    letI := J.prodIccBandChartedSpace Y hn a b
    ↥((𝓡∂ (n + 1)).boundary (Y × Icc a b)) ≃ₘ^k⟮𝓡 n, J.prod (𝓡 0)⟯
      Y × ↥((𝓡∂ (0 + 1)).boundary (Icc a b)) :=
  letI := J.prodIccBandChartedSpace Y hn a b
  { toFun q := ((q : Y × Icc a b).1, ⟨(q : Y × Icc a b).2,
      (mem_boundary_Icc_iff _).2 ((J.mem_boundary_prodIccBand Y hn a b _).1 q.property)⟩)
    invFun p := ⟨(p.1, p.2),
      (J.mem_boundary_prodIccBand Y hn a b _).2 ((mem_boundary_Icc_iff _).1 p.2.property)⟩
    left_inv _ := rfl
    right_inv _ := rfl
    contMDiff_toFun := by
      have hf : ContMDiff (𝓡∂ (n + 1)) J k (@Prod.fst Y (Icc a b)) := by
        simpa only [coe_prodIccBandDiffeomorph, id_eq] using
          (J.prodIccBandDiffeomorph Y hn a b (k := k)).contMDiff.fst
      refine hf.comp_subtypeVal_boundary.prodMk ?_
      -- On each face, the endpoint coordinate is constant.
      let β := J.prodIccBandBoundaryDiffeomorph Y hn a b (k := k)
      refine ((contMDiff_const (c := (⟨⊥, (mem_boundary_Icc_iff _).2 (.inl rfl)⟩ :
          ↥((𝓡∂ (0 + 1)).boundary (Icc a b))))).sumElim
        (contMDiff_const (c := ⟨⊤, (mem_boundary_Icc_iff _).2 (.inr rfl)⟩))).comp
          β.symm.contMDiff |>.congr fun q ↦ ?_
      obtain ⟨y | y, rfl⟩ := β.surjective q <;> simp [β]
    contMDiff_invFun := by
      refine contMDiff_iff_comp_subtypeVal_boundary.2 (ContMDiff.congr
        ((J.prodIccBandDiffeomorph Y hn a b (k := k)).symm.contMDiff.comp
          (contMDiff_fst.prodMk ((isSmoothEmbedding_subtypeVal_boundary (n := 0) (k := k)
            (Icc a b)).contMDiff.comp contMDiff_snd))) fun _ ↦ ?_)
      simp }

/-- The boundary diffeomorphism `∂(Y × [a, b]) ≅ Y × ∂[a, b]` keeps the `Y` coordinate. -/
@[simp]
theorem fst_prodIccBandBoundaryDiffeomorphProd_apply :
    letI := J.prodIccBandChartedSpace Y hn a b
    ∀ q : (𝓡∂ (n + 1)).boundary (Y × Icc a b),
      (J.prodIccBandBoundaryDiffeomorphProd Y hn a b (k := k) q).1 = (q : Y × Icc a b).1 :=
  fun _ ↦ (rfl)

/-- The boundary diffeomorphism `∂(Y × [a, b]) ≅ Y × ∂[a, b]` keeps the endpoint coordinate. -/
@[simp]
theorem coe_snd_prodIccBandBoundaryDiffeomorphProd_apply :
    letI := J.prodIccBandChartedSpace Y hn a b
    ∀ q : (𝓡∂ (n + 1)).boundary (Y × Icc a b),
      ((J.prodIccBandBoundaryDiffeomorphProd Y hn a b (k := k) q).2 : Icc a b) =
        (q : Y × Icc a b).2 :=
  fun _ ↦ (rfl)

/-- The inverse of `∂(Y × [a, b]) ≅ Y × ∂[a, b]` pairs a point of `Y` with an endpoint. -/
@[simp]
theorem coe_prodIccBandBoundaryDiffeomorphProd_symm_apply
    (p : Y × ↥((𝓡∂ (0 + 1)).boundary (Icc a b))) :
    letI := J.prodIccBandChartedSpace Y hn a b
    ((J.prodIccBandBoundaryDiffeomorphProd Y hn a b (k := k)).symm p : Y × Icc a b) =
      (p.1, (p.2 : Icc a b)) :=
  (rfl)

end ModelWithCorners
