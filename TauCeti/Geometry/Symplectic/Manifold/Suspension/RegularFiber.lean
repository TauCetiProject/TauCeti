/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Leaf
public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
import TauCeti.Geometry.Manifold.Diffeomorph.Prod
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Circle fibres of horizontal surfaces in a symplectic suspension

Write a smooth map into the suspension as `u = (s, y) : C → (ℝ / ℤ) × Y_φ`. If its tangent images
are the horizontal planes `span(∂_s, T)`, then `s` is a submersion and on every regular fibre
`s⁻¹(a)` the differential of `y` has image exactly the line spanned by the time field `T`.
These assertions are local and do not require compactness or injectivity. For immersed
pseudoholomorphic curves of zero vertical area the tangent hypothesis is supplied by
`TauCeti.SmoothMappingTorus.range_mfderiv_eq_suspensionHorizontalSubspace`.

For a compact connected embedded horizontal surface, each such fibre parametrizes the
primitive closed orbit, with its least period. The orbit-torus factorization of
`TauCeti.Geometry.Symplectic.Manifold.Suspension.Leaf` and
`TauCeti.RegularFiber.diffeomorphOfProd` give the identification for the preferred
regular-fibre atlas on the actual level set in `C`. Translation in the independent circle
recovers the entire surface from any one fibre and lifts uniquely to a smooth free
circle action on the source.
-/

public section

noncomputable section

open Function Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C]
  [ChartedSpace H' C] {u : C → UnitAddCircle × SmoothMappingTorus φ}

section Projection

variable (hH : ∀ c, (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c).range =
    suspensionHorizontalSubspace φ (u c))

include hH in
/-- Every value of the independent circle coordinate is regular if the tangent images
are horizontal planes. No smoothness beyond the tangent hypothesis is needed. -/
theorem isRegularValue_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace (a : UnitAddCircle) :
    IsRegularValue I' 𝓘(ℝ) (fun c ↦ (u c).1) a := by
  refine isRegularValue_iff.2 fun c _ ↦ isRegularPoint_iff.2 fun b ↦ ?_
  by_cases hb : b = 0
  · exact ⟨0, (map_zero _).trans hb.symm⟩
  have hm : (Manifold.tangentSpaceProdEquiv (u c)).symm (b, 0) ∈
      (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c).range := by
    rw [hH, mem_suspensionHorizontalSubspace_iff, ContinuousLinearEquiv.apply_symm_apply]
    exact Submodule.zero_mem _
  obtain ⟨v, hv⟩ := hm
  rw [Manifold.tangentSpaceProdEquiv_symm_apply] at hv
  have hfst := congrArg Prod.fst hv
  have hd : MDifferentiableAt I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c := by
    by_contra hn
    rw [mfderiv_zero_of_not_mdifferentiableAt hn] at hfst
    exact hb hfst.symm
  exact ⟨v, (hd.mfderiv_fst_apply v).trans hfst⟩

variable [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ C]

include hH in
/-- The independent circle coordinate of a map with horizontal tangent planes is a
submersion as soon as this coordinate is smooth. -/
theorem isSubmersion_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace
    (hs : ContMDiff I' 𝓘(ℝ) ∞ (fun c ↦ (u c).1)) :
    Manifold.IsSubmersion I' 𝓘(ℝ) ∞ (fun c ↦ (u c).1) :=
  (hs.isSubmersionOfComplement_of_surjective_mfderiv (by simp) fun c ↦ isRegularPoint_iff.1
    ((isRegularValue_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace hH _).isRegularPoint
      (x := c) rfl)).isSubmersion

variable (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u)

include hu hH in
/-- On a fibre of the independent circle coordinate, the mapping torus component has
tangent image exactly the span of the time field. In particular the restriction has
constant rank one when the time field is nowhere zero. -/
theorem range_mfderiv_snd_regularFiber_eq_span_timeVectorField (a : UnitAddCircle) :
    letI := regularFiberChartedSpace (by simp) hu.fst BoundarylessManifold.isInteriorPoint
      (isRegularValue_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace hH a)
    ∀ z : {c : C // (u c).1 = a},
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ) (𝓘(ℝ).prod I)
        ((fun c ↦ (u c).2) ∘ Subtype.val) z).range =
          ℝ ∙ timeVectorField φ (u z.val).2 := by
  have hr := isRegularValue_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace hH a
  let := regularFiberChartedSpace (by simp) hu.fst BoundarylessManifold.isInteriorPoint hr
  have hi := isSmoothEmbedding_coe_regularFiber (by simp) hu.fst
    BoundarylessManifold.isInteriorPoint hr
  intro z
  have hd := (hu z.val).mdifferentiableAt (by simp)
  have hker := range_mfderiv_coe_regularFiber (by simp) hu.fst
    BoundarylessManifold.isInteriorPoint hr z
  rw [mfderiv_comp z (hu.snd.mdifferentiableAt (by simp))
      (hi.contMDiff.mdifferentiableAt (by simp)),
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, hker]
  ext v
  constructor
  · rintro ⟨w, -, rfl⟩
    exact mfderiv_snd_comp_mem_span_of_mem_suspensionHorizontalSubspace hd
      ((hH _).le (LinearMap.mem_range_self _ w))
  · intro hv
    have hm : (Manifold.tangentSpaceProdEquiv (u z.val)).symm ((0 : ℝ), v) ∈
        (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u z.val).range := by
      rw [hH, mem_suspensionHorizontalSubspace_iff, ContinuousLinearEquiv.apply_symm_apply]
      exact hv
    obtain ⟨w, hw⟩ := hm
    rw [Manifold.tangentSpaceProdEquiv_symm_apply] at hw
    exact ⟨w, LinearMap.mem_ker.2 ((hd.mfderiv_fst_apply w).trans (congrArg Prod.fst hw)),
      (hd.mfderiv_snd_apply w).trans (congrArg Prod.snd hw)⟩

include hH in
/-- The mapping torus component embeds each fibre of an embedded horizontal surface.
This holds even for noncompact or disconnected surfaces. -/
theorem isSmoothEmbedding_snd_regularFiber_of_range_mfderiv_eq_suspensionHorizontalSubspace
    [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (he : Manifold.IsSmoothEmbedding I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (a : UnitAddCircle) :
    letI := regularFiberChartedSpace (by simp) he.contMDiff.fst BoundarylessManifold.isInteriorPoint
      (isRegularValue_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace hH a)
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ) (𝓘(ℝ).prod I) ∞
      (fun z : {z : C // (u z).1 = a} ↦ (u z.val).2) := by
  have hr := isRegularValue_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace hH a
  let := regularFiberChartedSpace (by simp) he.contMDiff.fst BoundarylessManifold.isInteriorPoint hr
  have := isManifold_regularFiber (by simp) he.contMDiff.fst BoundarylessManifold.isInteriorPoint hr
  have hi := isSmoothEmbedding_coe_regularFiber (by simp) he.contMDiff.fst
    BoundarylessManifold.isInteriorPoint hr
  -- Inserting the fixed coordinate recovers the composite of the two embeddings.
  have hj : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞
      (fun y : SmoothMappingTorus φ ↦ (a, y)) := contMDiff_const.prodMk contMDiff_id
  have hcomp : (fun y ↦ (a, y)) ∘ (fun z : {z : C // (u z).1 = a} ↦ (u z.val).2) =
      u ∘ Subtype.val := funext fun z ↦ Prod.ext z.property.symm rfl
  have h := he.comp hi (by simp)
  rw [← hcomp] at h
  have hs := he.contMDiff.snd.comp hi.contMDiff
  exact ⟨hs.isImmersion_of_isImmersion_comp (by simp)
    (fun _ ↦ hj.mdifferentiableAt (by simp)) h.isImmersion,
    Topology.IsEmbedding.of_comp hs.continuous hj.continuous h.isEmbedding⟩

end Projection

variable [IsManifold I ∞ M]

/-- The horizontal space has dimension two at every point, independently of the dimension
of the fibre manifold. -/
@[simp]
theorem finrank_suspensionHorizontalSubspace (φ : M ≃ₘ⟮I, I⟯ M)
    (q : UnitAddCircle × SmoothMappingTorus φ) :
    finrank ℝ (suspensionHorizontalSubspace φ q) = 2 := by
  let e := (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).toLinearEquiv
  have h : suspensionHorizontalSubspace φ q =
      ((⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ) q.1)).prod (ℝ ∙ timeVectorField φ q.2)).comap
        e.toLinearMap := by
    ext v
    simp only [mem_suspensionHorizontalSubspace_iff, Submodule.mem_comap, Submodule.mem_prod,
      Submodule.mem_top, true_and, LinearEquiv.coe_toLinearMap, e,
      ContinuousLinearEquiv.coe_toLinearEquiv]
  rw [h, (e.ofSubmodule' _).finrank_eq, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod,
    finrank_top, finrank_tangentSpace, finrank_self, finrank_span_singleton
      (timeVectorField_ne_zero φ q.2)]

section Embedded

variable (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u)
  (hH : ∀ c, (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c).range =
    suspensionHorizontalSubspace φ (u c))
  (hinj : ∀ c, Injective (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c))
  (hu₁ : Injective u) {c : C} {t : ℝ} {x : M} {d : ℕ}

include hH hinj in
private theorem finrank_eq_two_of_horizontal (c : C) : finrank ℝ E' = 2 := by
  rw [← finrank_tangentSpace (I := I') c, ← LinearMap.finrank_range_of_inj (hinj c),
    hH, finrank_suspensionHorizontalSubspace]

variable [I'.Boundaryless] [IsManifold I' ∞ C] [CompactSpace C] [ConnectedSpace C]

variable [I.Boundaryless] [FiniteDimensional ℝ E]

include hu hH hinj hu₁

/-- A compact connected embedded horizontal surface has unique circle coordinates once
the reference orbit point is fixed. The second coordinate measures flow time from
`[0,x]`, modulo the least period of `x`. -/
theorem existsUnique_diffeomorph_orbitTorus_comp_eq_of_range_mfderiv_eq_suspensionHorizontalSubspace
    [Fact (0 < (d : ℝ))] (hx : IsPeriodicPt φ d x) (hc : (u c).2 = mk φ t x)
    (hd : minimalPeriod φ x = d) :
    ∃! Φ : C ≃ₘ⟮I', 𝓘(ℝ).prod 𝓘(ℝ)⟯ UnitAddCircle × AddCircle (d : ℝ),
      orbitTorus φ hx ∘ Φ = u := by
  have h₂ := finrank_eq_two_of_horizontal hH hinj c
  obtain ⟨v, hv, hsurj, heq⟩ :=
    exists_isLocalDiffeomorph_orbitTorus_comp_eq_of_mfderiv_mem_suspensionHorizontalSubspace
      h₂ hu (fun z w ↦ (hH z).le (LinearMap.mem_range_self _ w)) hc hx hd hinj
  have hvinj : Injective v := Injective.of_comp (f := orbitTorus φ hx) (by rw [heq]; exact hu₁)
  have hb : Bijective v := ⟨hvinj, hsurj⟩
  have hΦ : orbitTorus φ hx ∘ hv.diffeomorphOfBijective hb = u := by
    rw [hv.coe_diffeomorphOfBijective, heq]
  refine ⟨hv.diffeomorphOfBijective hb, hΦ, fun Φ' hΦ' ↦ Diffeomorph.ext fun z ↦ ?_⟩
  exact (injective_orbitTorus_iff hx).2 hd (congrFun (hΦ'.trans hΦ.symm) z)

variable [FiniteDimensional ℝ E']

/-- **The circle fibre of an embedded horizontal surface.** For any circle coordinate `a`,
there is a unique diffeomorphism from the regular fibre to the circle of length `d` which
identifies its mapping torus component with the primitive closed orbit through `[0,x]`. -/
theorem existsUnique_diffeomorph_regularFiber_closedOrbit
    [Fact (0 < (d : ℝ))] (hx : IsPeriodicPt φ d x) (hc : (u c).2 = mk φ t x)
    (hd : minimalPeriod φ x = d) (a : UnitAddCircle) :
    letI := regularFiberChartedSpace (by simp) hu.fst BoundarylessManifold.isInteriorPoint
      (isRegularValue_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace hH a)
    ∃! e : {z : C // (u z).1 = a} ≃ₘ⟮𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ), 𝓘(ℝ)⟯
        AddCircle (d : ℝ), ∀ z, closedOrbit φ hx (e z) = (u z.val).2 := by
  obtain ⟨Φ, hΦ, -⟩ :=
    existsUnique_diffeomorph_orbitTorus_comp_eq_of_range_mfderiv_eq_suspensionHorizontalSubspace
      hu hH hinj hu₁ hx hc hd
  let σ := Diffeomorph.prodComm 𝓘(ℝ) 𝓘(ℝ) UnitAddCircle (AddCircle (d : ℝ)) ∞
  let r := Diffeomorph.refl 𝓘(ℝ) UnitAddCircle ∞
  have hfst : r ∘ (fun c ↦ (u c).1) = Prod.snd ∘ Φ.trans σ := by
    rw [← hΦ]
    simp only [r, σ, Diffeomorph.coe_refl, id_eq, Diffeomorph.coe_trans,
      Diffeomorph.coe_prodComm, comp_def, orbitTorus_apply, Prod.snd_swap]
  have hr := isRegularValue_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace hH a
  let := regularFiberChartedSpace (by simp) hu.fst BoundarylessManifold.isInteriorPoint hr
  let e := RegularFiber.diffeomorphOfProd (by simp) hu.fst BoundarylessManifold.isInteriorPoint
    hr (Φ.trans σ) r hfst
  have he (z : {z : C // (u z).1 = a}) : closedOrbit φ hx (e z) = (u z.val).2 := by
    have hz := congrArg Prod.snd (congrFun hΦ z.val)
    simp only [comp_apply, orbitTorus_apply] at hz
    simpa only [e, RegularFiber.diffeomorphOfProd_apply, Diffeomorph.coe_trans, comp_apply,
      σ, Diffeomorph.coe_prodComm, Prod.fst_swap] using hz
  refine ⟨e, he, fun e' he' ↦ Diffeomorph.ext fun z ↦ ?_⟩
  exact (injective_closedOrbit_iff hx).2 hd ((he' z).trans (he z).symm)

/-- A compact connected embedded horizontal surface is the product of the independent
circle with its fibre over any `a`. The diffeomorphism is uniquely characterized by translating
the circle coordinate from `a` to `s` while fixing the mapping torus coordinate. -/
theorem existsUnique_diffeomorph_prod_regularFiber_of_range_mfderiv_eq_suspensionHorizontalSubspace
    (a : UnitAddCircle) :
    letI := regularFiberChartedSpace (by simp) hu.fst BoundarylessManifold.isInteriorPoint
      (isRegularValue_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace hH a)
    ∃! Ψ : (UnitAddCircle × {z : C // (u z).1 = a}) ≃ₘ⟮
        𝓘(ℝ).prod 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ), I'⟯ C,
      ∀ s z, u (Ψ (s, z)) = (s, (u z.val).2) := by
  obtain ⟨c⟩ := ‹ConnectedSpace C›.toNonempty
  obtain ⟨⟨t, x⟩, hc⟩ := uncurry_mk_surjective φ (u c).2
  have hp := minimalPeriod_pos_of_mfderiv_mem_suspensionHorizontalSubspace
    (finrank_eq_two_of_horizontal hH hinj c).ge
    (hu.mdifferentiable (by simp)) (fun z w ↦ (hH z).le (LinearMap.mem_range_self _ w))
    hinj (x := x) (t := t) hc.symm
  have : Fact (0 < (minimalPeriod φ x : ℝ)) := ⟨Nat.cast_pos.2 hp⟩
  obtain ⟨Φ, hΦ, -⟩ :=
    existsUnique_diffeomorph_orbitTorus_comp_eq_of_range_mfderiv_eq_suspensionHorizontalSubspace
      hu hH hinj hu₁ (isPeriodicPt_minimalPeriod φ x) (t := t) hc.symm rfl
  have hr := isRegularValue_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace hH a
  let := regularFiberChartedSpace (by simp) hu.fst BoundarylessManifold.isInteriorPoint hr
  obtain ⟨e, he, -⟩ := existsUnique_diffeomorph_regularFiber_closedOrbit hu hH hinj hu₁
    (isPeriodicPt_minimalPeriod φ x) (t := t) hc.symm rfl a
  let Ψ := ((Diffeomorph.refl 𝓘(ℝ) UnitAddCircle ∞).prodCongrOfModels e).trans Φ.symm
  have hΨ (s : UnitAddCircle) (z : {z : C // (u z).1 = a}) :
      u (Ψ (s, z)) = (s, (u z.val).2) := by
    rw [← he z, ← congrFun hΦ (Ψ (s, z))]
    simp only [Ψ, Diffeomorph.coe_trans, comp_apply, Φ.apply_symm_apply,
      Diffeomorph.coe_prodCongrOfModels, Diffeomorph.coe_refl, Prod.map_apply, id_eq,
      orbitTorus_apply]
  refine ⟨Ψ, hΨ, fun Ψ' hΨ' ↦ Diffeomorph.ext ?_⟩
  rintro ⟨s, z⟩
  exact hu₁ ((hΨ' s z).trans (hΨ s z).symm)

omit [FiniteDimensional ℝ E'] in
/-- Translation on the independent circle lifts uniquely to a smooth free circle action
on an embedded horizontal surface. Thus the action preserves the image of the surface. -/
theorem existsUnique_addAction_of_range_mfderiv_eq_suspensionHorizontalSubspace :
    ∃! ρ : AddAction UnitAddCircle C, letI := ρ
      ContMDiffVAdd 𝓘(ℝ) I' ∞ UnitAddCircle C ∧ IsCancelVAdd UnitAddCircle C ∧
        ∀ s : UnitAddCircle, ∀ c, u (s +ᵥ c) = (s + (u c).1, (u c).2) := by
  have : FiniteDimensional ℝ E' := .of_finrank_eq_succ
    (finrank_eq_two_of_horizontal hH hinj (Classical.arbitrary C))
  have hr := isRegularValue_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace hH 0
  let := regularFiberChartedSpace (by simp) hu.fst BoundarylessManifold.isInteriorPoint hr
  obtain ⟨Ψ, hΨ, -⟩ :=
    existsUnique_diffeomorph_prod_regularFiber_of_range_mfderiv_eq_suspensionHorizontalSubspace
      hu hH hinj hu₁ 0
  let A (s : UnitAddCircle) (c : C) := Ψ (s + (Ψ.symm c).1, (Ψ.symm c).2)
  have hA (s : UnitAddCircle) (c : C) : u (A s c) = (s + (u c).1, (u c).2) := by
    have hc := hΨ (Ψ.symm c).1 (Ψ.symm c).2
    rw [Prod.mk.eta, Ψ.apply_symm_apply] at hc
    exact (hΨ _ _).trans (congrArg (fun p ↦ (s + p.1, p.2)) hc.symm)
  have hzero (c : C) : A 0 c = c := hu₁ (by simp only [hA, zero_add])
  have hadd (s t : UnitAddCircle) (c : C) : A (s + t) c = A s (A t c) :=
    hu₁ (by simp only [hA, add_assoc])
  let ρ : AddAction UnitAddCircle C :=
    { vadd := A, zero_vadd := hzero, add_vadd := hadd }
  have hsm : ContMDiff (𝓘(ℝ).prod I') I' ∞ (fun p : UnitAddCircle × C ↦ A p.1 p.2) := by
    have h := Ψ.symm.contMDiff.comp (contMDiff_snd (I := 𝓘(ℝ)) (M := UnitAddCircle))
    exact Ψ.contMDiff.comp ((contMDiff_fst.add h.fst).prodMk h.snd)
  refine ⟨ρ, ⟨⟨hsm⟩, ?_, hA⟩, fun ρ' hρ' ↦ ?_⟩
  · refine { right_cancel' := fun s t c h ↦ ?_ }
    have he : u (A s c) = u (A t c) := congrArg u h
    rw [hA, hA] at he
    exact add_right_cancel (congrArg Prod.fst he)
  · exact AddAction.ext (funext₂ fun s c ↦ hu₁ ((hρ'.2.2 s c).trans (hA s c).symm))

end Embedded

end TauCeti.SmoothMappingTorus
