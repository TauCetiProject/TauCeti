/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Leaf
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Flow
public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
import TauCeti.Dynamics.Flow.Conjugacy
import TauCeti.Geometry.Manifold.Diffeomorph.Prod
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Manifold.VectorField.AddCircle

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

The suspension flow restricts to each such fibre. Its **time flow**
(`TauCeti.SmoothMappingTorus.horizontalFiberFlow`) is the unique flow `ψ` on the fibre for which
`y (ψ τ z)` is the time-`τ` image of `y z` under the suspension flow. It is jointly smooth, and it
is the flow of the **time field** of the fibre
(`TauCeti.SmoothMappingTorus.horizontalFiberTimeField`), which `y` carries to the suspension field
`T` and which therefore vanishes nowhere. In a circle coordinate `e` of the fibre in which `y`
reads as the primitive closed orbit, the time flow is translation: `e (ψ τ z) = e z + τ`. A point
returns under the time flow exactly at the periods of its image under the suspension flow, so the
least period of the time flow is positive and is the least period `d` of the periodic points of
`φ` on the closed orbit.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354 (holomorphic curves in `ℝ × Y_φ` on which `ω_φ`
  vanishes).
* Eleny-Nicoleta Ionel and Thomas H. Parker, *Gromov invariants and symplectic maps*,
  Mathematische Annalen 314 (1999), 127–158 (pseudoholomorphic tori over periodic orbits in
  `S¹ × Y_φ`).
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
private theorem mfderiv_mem_suspensionHorizontalSubspace_of_range_eq
    (c : C) (w : TangentSpace I' c) :
    mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c w ∈ suspensionHorizontalSubspace φ (u c) :=
  (hH c).le (LinearMap.mem_range_self _ w)

private theorem exists_mfderiv_fst_snd_of_horizontal {c : C}
    (hc : (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c).range =
      suspensionHorizontalSubspace φ (u c))
    (b : TangentSpace 𝓘(ℝ) (u c).1) {v : TangentSpace (𝓘(ℝ).prod I) (u c).2}
    (hv : v ∈ ℝ ∙ timeVectorField φ (u c).2) :
    ∃ w, mfderiv I' 𝓘(ℝ) (fun z ↦ (u z).1) c w = b ∧
      mfderiv I' (𝓘(ℝ).prod I) (fun z ↦ (u z).2) c w = v := by
  have hm : (Manifold.tangentSpaceProdEquiv (u c)).symm (b, v) ∈
      (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c).range := by
    rw [hc, mem_suspensionHorizontalSubspace_iff, ContinuousLinearEquiv.apply_symm_apply]
    exact hv
  obtain ⟨w, hw⟩ := hm
  rw [Manifold.tangentSpaceProdEquiv_symm_apply] at hw
  by_cases hd : MDifferentiableAt I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c
  · exact ⟨w, (hd.mfderiv_fst_apply w).trans (congrArg Prod.fst hw),
      (hd.mfderiv_snd_apply w).trans (congrArg Prod.snd hw)⟩
  · rw [mfderiv_zero_of_not_mdifferentiableAt hd] at hw
    exact ⟨0, (map_zero _).trans (congrArg Prod.fst hw), (map_zero _).trans (congrArg Prod.snd hw)⟩

include hH in
/-- Every value of the independent circle coordinate is regular if the tangent images
are horizontal planes. No smoothness beyond the tangent hypothesis is needed. -/
theorem isRegularValue_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace (a : UnitAddCircle) :
    IsRegularValue I' 𝓘(ℝ) (fun c ↦ (u c).1) a := by
  refine isRegularValue_iff.2 fun c _ ↦ isRegularPoint_iff.2 fun b ↦ ?_
  obtain ⟨w, hw, -⟩ := exists_mfderiv_fst_snd_of_horizontal (hH c) b (Submodule.zero_mem _)
  exact ⟨w, hw⟩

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

/-- The preferred regular-fibre atlas on the level set of the independent circle coordinate
of a smooth map with horizontal tangent planes. -/
abbrev horizontalFiberChartedSpace (a : UnitAddCircle) :
    ChartedSpace (Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ) {c : C // (u c).1 = a} :=
  regularFiberChartedSpace (by simp) hu.fst BoundarylessManifold.isInteriorPoint
    (isRegularValue_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace hH a)

include hu hH in
/-- On a fibre of the independent circle coordinate, the mapping torus component has
tangent image exactly the span of the time field. In particular the restriction has
constant rank one when the time field is nowhere zero. -/
theorem range_mfderiv_snd_regularFiber_eq_span_timeVectorField (a : UnitAddCircle) :
    letI := horizontalFiberChartedSpace hH hu a
    ∀ z : {c : C // (u c).1 = a},
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ) (𝓘(ℝ).prod I)
        ((fun c ↦ (u c).2) ∘ Subtype.val) z).range =
          ℝ ∙ timeVectorField φ (u z.val).2 := by
  have hr := isRegularValue_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace hH a
  let := horizontalFiberChartedSpace hH hu a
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
      (mfderiv_mem_suspensionHorizontalSubspace_of_range_eq hH _ w)
  · intro hv
    obtain ⟨w, hw, hw'⟩ := exists_mfderiv_fst_snd_of_horizontal (hH z.val) 0 hv
    exact ⟨w, LinearMap.mem_ker.2 hw, hw'⟩

include hH in
/-- The mapping torus component embeds each fibre of an embedded horizontal surface.
This holds even for noncompact or disconnected surfaces. -/
theorem isSmoothEmbedding_snd_regularFiber_of_range_mfderiv_eq_suspensionHorizontalSubspace
    [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (he : Manifold.IsSmoothEmbedding I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u) (a : UnitAddCircle) :
    letI := horizontalFiberChartedSpace hH he.contMDiff a
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ) (𝓘(ℝ).prod I) ∞
      (fun z : {z : C // (u z).1 = a} ↦ (u z.val).2) := by
  have hr := isRegularValue_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace hH a
  let := horizontalFiberChartedSpace hH he.contMDiff a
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

include hu hH hinj in
/-- The orbit of the mapping torus component of a compact connected immersed horizontal surface
is closed. -/
private theorem minimalPeriod_pos_of_snd_eq (hc : (u c).2 = mk φ t x) : 0 < minimalPeriod φ x :=
  minimalPeriod_pos_of_mfderiv_mem_suspensionHorizontalSubspace
    (finrank_eq_two_of_horizontal hH hinj c).ge (hu.mdifferentiable (by simp))
    (mfderiv_mem_suspensionHorizontalSubspace_of_range_eq hH) hinj hc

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
      h₂ hu (mfderiv_mem_suspensionHorizontalSubspace_of_range_eq hH) hc hx hd hinj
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
    letI := horizontalFiberChartedSpace hH hu a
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
  let := horizontalFiberChartedSpace hH hu a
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
    letI := horizontalFiberChartedSpace hH hu a
    ∃! Ψ : (UnitAddCircle × {z : C // (u z).1 = a}) ≃ₘ⟮
        𝓘(ℝ).prod 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ), I'⟯ C,
      ∀ s z, u (Ψ (s, z)) = (s, (u z.val).2) := by
  obtain ⟨c⟩ := ‹ConnectedSpace C›.toNonempty
  obtain ⟨⟨t, x⟩, hc⟩ := uncurry_mk_surjective φ (u c).2
  have hp := minimalPeriod_pos_of_snd_eq hu hH hinj hc.symm
  have : Fact (0 < (minimalPeriod φ x : ℝ)) := ⟨Nat.cast_pos.2 hp⟩
  obtain ⟨Φ, hΦ, -⟩ :=
    existsUnique_diffeomorph_orbitTorus_comp_eq_of_range_mfderiv_eq_suspensionHorizontalSubspace
      hu hH hinj hu₁ (isPeriodicPt_minimalPeriod φ x) (t := t) hc.symm rfl
  let := horizontalFiberChartedSpace hH hu a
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
  let := horizontalFiberChartedSpace hH hu 0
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

/-! ### The time flow on a regular fibre -/

section FiberFlow

variable (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u)
  (hH : ∀ c, (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c).range =
    suspensionHorizontalSubspace φ (u c))
  (hinj : ∀ c, Injective (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c))
  (hu₁ : Injective u) {a : UnitAddCircle} {t : ℝ} {x : M} {d : ℕ}

omit [T2Space M] [LocallyCompactSpace M] [TopologicalSpace C] [IsManifold I ∞ M] in
/-- The mapping torus component is injective on each fibre of the independent circle
coordinate of an injective map. -/
private theorem injective_snd_regularFiber (hu₁ : Injective u) (a : UnitAddCircle) :
    Injective fun z : {z : C // (u z).1 = a} ↦ (u z.val).2 :=
  fun z z' h ↦ Subtype.ext (hu₁ (Prod.ext (z.property.trans z'.property.symm) h))

variable [I'.Boundaryless] [IsManifold I' ∞ C] [CompactSpace C] [ConnectedSpace C]
  [I.Boundaryless] [FiniteDimensional ℝ E]

include hu hH hinj hu₁

/-- Each fibre has a circle coordinate `e` in which the mapping torus component is the primitive
closed orbit through a point `x` of positive least period. -/
private theorem exists_diffeomorph_regularFiber_closedOrbit [FiniteDimensional ℝ E']
    (a : UnitAddCircle) :
    letI := horizontalFiberChartedSpace hH hu a
    ∃ (x : M) (hx : 0 < minimalPeriod φ x),
      letI : Fact (0 < (minimalPeriod φ x : ℝ)) := ⟨Nat.cast_pos.2 hx⟩
      ∃ e : {z : C // (u z).1 = a} ≃ₘ⟮𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ), 𝓘(ℝ)⟯
          AddCircle (minimalPeriod φ x : ℝ),
        ∀ z, closedOrbit φ (isPeriodicPt_minimalPeriod φ x) (e z) = (u z.val).2 := by
  obtain ⟨c⟩ := ‹ConnectedSpace C›.toNonempty
  obtain ⟨⟨t, x⟩, hc⟩ := uncurry_mk_surjective φ (u c).2
  have hx := minimalPeriod_pos_of_snd_eq hu hH hinj hc.symm
  have : Fact (0 < (minimalPeriod φ x : ℝ)) := ⟨Nat.cast_pos.2 hx⟩
  obtain ⟨e, he, -⟩ := existsUnique_diffeomorph_regularFiber_closedOrbit hu hH hinj hu₁
    (isPeriodicPt_minimalPeriod φ x) (t := t) hc.symm rfl a
  exact ⟨x, hx, e, he⟩

private theorem existsUnique_flow_snd_regularFiber (a : UnitAddCircle) :
    ∃! ψ : Flow ℝ {z : C // (u z).1 = a}, ∀ τ z, (u (ψ τ z).val).2 = flow φ τ (u z.val).2 := by
  have : FiniteDimensional ℝ E' := .of_finrank_eq_succ
    (finrank_eq_two_of_horizontal hH hinj (Classical.arbitrary C))
  let := horizontalFiberChartedSpace hH hu a
  obtain ⟨x, hx, e, he⟩ := exists_diffeomorph_regularFiber_closedOrbit hu hH hinj hu₁ a
  have : Fact (0 < (minimalPeriod φ x : ℝ)) := ⟨Nat.cast_pos.2 hx⟩
  -- Translation of the circle coordinate `e` is the suspension flow on the closed orbit.
  let ψ := e.toHomeomorph.symm.conjFlow (AddCircle.translationFlow _)
  have hψ (τ : ℝ) (z : {z : C // (u z).1 = a}) : (u (ψ τ z).val).2 = flow φ τ (u z.val).2 := by
    rw [← he, ← he z, flow_closedOrbit]
    simp [ψ]
  exact ⟨ψ, hψ, fun ψ' hψ' ↦ Flow.ext fun τ z ↦
    injective_snd_regularFiber hu₁ a ((hψ' τ z).trans (hψ τ z).symm)⟩

/-- **The time flow on a regular fibre.** Let `u = (s, y)` be a compact connected embedded
surface in `(ℝ / ℤ) × Y_φ` with horizontal tangent planes. The suspension flow preserves the image
of `y` on the fibre `s⁻¹(a)`, and this is the flow `ψ` on that fibre with `y (ψ τ z)` the time-`τ`
image of `y z` (`TauCeti.SmoothMappingTorus.snd_horizontalFiberFlow_apply`); it is the only such
flow (`TauCeti.SmoothMappingTorus.eq_horizontalFiberFlow`). -/
def horizontalFiberFlow (a : UnitAddCircle) : Flow ℝ {z : C // (u z).1 = a} :=
  (existsUnique_flow_snd_regularFiber hu hH hinj hu₁ a).exists.choose

/-- The mapping torus component intertwines the time flow on a regular fibre with the suspension
flow. -/
@[simp]
theorem snd_horizontalFiberFlow_apply (τ : ℝ) (z : {z : C // (u z).1 = a}) :
    (u (horizontalFiberFlow hu hH hinj hu₁ a τ z).val).2 = flow φ τ (u z.val).2 :=
  (existsUnique_flow_snd_regularFiber hu hH hinj hu₁ a).exists.choose_spec τ z

/-- The time flow on a regular fibre is the only flow on the fibre that the mapping torus
component intertwines with the suspension flow. -/
theorem eq_horizontalFiberFlow {ψ : Flow ℝ {z : C // (u z).1 = a}}
    (hψ : ∀ τ z, (u (ψ τ z).val).2 = flow φ τ (u z.val).2) :
    ψ = horizontalFiberFlow hu hH hinj hu₁ a :=
  (existsUnique_flow_snd_regularFiber hu hH hinj hu₁ a).unique hψ
    (snd_horizontalFiberFlow_apply hu hH hinj hu₁)

/-- **The time flow is translation in the circle coordinates of the fibre.** If `e` identifies the
fibre with the circle `ℝ / dℤ` so that the primitive closed orbit `γ` of least period `d` reads
`γ (e z) = (u z).2`, as the diffeomorphism of
`TauCeti.SmoothMappingTorus.existsUnique_diffeomorph_regularFiber_closedOrbit` does, then
`e (ψ τ z) = e z + τ`. -/
theorem apply_horizontalFiberFlow_eq_add (hx : IsPeriodicPt φ d x) (hd : minimalPeriod φ x = d)
    {e : {z : C // (u z).1 = a} → AddCircle (d : ℝ)}
    (he : ∀ z, closedOrbit φ hx (e z) = (u z.val).2) (τ : ℝ) (z : {z : C // (u z).1 = a}) :
    e (horizontalFiberFlow hu hH hinj hu₁ a τ z) = e z + τ :=
  (injective_closedOrbit_iff hx).2 hd (by
    rw [he, snd_horizontalFiberFlow_apply, ← he z, flow_closedOrbit])

/-- A point of a regular fibre returns under the time flow exactly at the periods of its image
under the suspension flow. These are the integer multiples of the least period of `x` when
`(u z).2 = [t, x]` (`TauCeti.SmoothMappingTorus.periods_flow_mk`). -/
@[simp]
theorem periods_horizontalFiberFlow (z : {z : C // (u z).1 = a}) :
    (horizontalFiberFlow hu hH hinj hu₁ a).periods z = (flow φ).periods (u z.val).2 := by
  ext τ
  rw [Flow.mem_periods, Flow.mem_periods, ← snd_horizontalFiberFlow_apply hu hH hinj hu₁]
  exact (injective_snd_regularFiber hu₁ a).eq_iff.symm

/-- The least period of a point of a regular fibre under the time flow is that of its image under
the suspension flow, the least period of `x` when `(u z).2 = [t, x]`
(`TauCeti.SmoothMappingTorus.minimalPeriod_flow_mk`). -/
@[simp]
theorem minimalPeriod_horizontalFiberFlow (z : {z : C // (u z).1 = a}) :
    (horizontalFiberFlow hu hH hinj hu₁ a).minimalPeriod z =
      (flow φ).minimalPeriod (u z.val).2 := by
  obtain ⟨⟨t, x⟩, hz⟩ := uncurry_mk_surjective φ (u z.val).2
  rw [← hz, uncurry_apply_pair, minimalPeriod_flow_mk]
  refine Flow.minimalPeriod_eq_of_periods_eq_zmultiples _ ?_ (Nat.cast_nonneg _)
  rw [periods_horizontalFiberFlow, ← hz, uncurry_apply_pair, periods_flow_mk]

/-- **The time flow on a regular fibre has a positive least period**, a positive integer by
`TauCeti.SmoothMappingTorus.minimalPeriod_horizontalFiberFlow` and
`TauCeti.SmoothMappingTorus.minimalPeriod_flow_mk`. -/
theorem minimalPeriod_horizontalFiberFlow_pos (z : {z : C // (u z).1 = a}) :
    0 < (horizontalFiberFlow hu hH hinj hu₁ a).minimalPeriod z := by
  obtain ⟨⟨t, x⟩, hz⟩ := uncurry_mk_surjective φ (u z.val).2
  rw [minimalPeriod_horizontalFiberFlow, ← hz, uncurry_apply_pair, minimalPeriod_flow_mk]
  exact Nat.cast_pos.2 (minimalPeriod_pos_of_snd_eq hu hH hinj hz.symm)

variable [FiniteDimensional ℝ E']

/-- The time flow on a regular fibre is jointly smooth in time and point, for the regular-fibre
atlas of the fibre. -/
theorem contMDiff_horizontalFiberFlow (a : UnitAddCircle) :
    letI := horizontalFiberChartedSpace hH hu a
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ))
      𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ) ∞
      (uncurry (horizontalFiberFlow hu hH hinj hu₁ a)) := by
  let := horizontalFiberChartedSpace hH hu a
  obtain ⟨x, hx, e, he⟩ := exists_diffeomorph_regularFiber_closedOrbit hu hH hinj hu₁ a
  have : Fact (0 < (minimalPeriod φ x : ℝ)) := ⟨Nat.cast_pos.2 hx⟩
  have h : uncurry (horizontalFiberFlow hu hH hinj hu₁ a) = fun p ↦ e.symm (e p.2 + p.1) :=
    funext fun p ↦ by
      rw [uncurry_apply_pair, ← apply_horizontalFiberFlow_eq_add hu hH hinj hu₁ _ rfl he,
        e.symm_apply_apply]
  rw [h]
  exact e.symm.contMDiff.comp ((e.contMDiff.comp contMDiff_snd).add
    ((AddCircle.contMDiff_coe _ ∞).comp contMDiff_fst))

/-- **The time field on a regular fibre**: the velocity at time zero of the time flow on the
fibre, for its regular-fibre atlas. The mapping torus component carries it to the suspension field
`T` (`TauCeti.SmoothMappingTorus.mfderiv_snd_horizontalFiberTimeField`), and the time flow is its
flow (`TauCeti.SmoothMappingTorus.isMIntegralCurve_horizontalFiberFlow`). -/
def horizontalFiberTimeField (a : UnitAddCircle) :
    letI := horizontalFiberChartedSpace hH hu a
    (z : {z : C // (u z).1 = a}) → TangentSpace 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ) z :=
  letI := horizontalFiberChartedSpace hH hu a
  fun z ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ)
    (fun τ ↦ horizontalFiberFlow hu hH hinj hu₁ a τ z) 0 (1 : ℝ)

/-- The time field at `z` is the velocity at time zero of the orbit of `z` under the time flow. -/
theorem horizontalFiberTimeField_def (z : {z : C // (u z).1 = a}) :
    letI := horizontalFiberChartedSpace hH hu a
    horizontalFiberTimeField hu hH hinj hu₁ a z =
      mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ)
        (fun τ ↦ horizontalFiberFlow hu hH hinj hu₁ a τ z) 0 (1 : ℝ) :=
  (rfl)

/-- A differentiable map on a regular fibre sends the time field to the velocity at time zero of
its composite with the time flow. -/
private theorem mfderiv_apply_horizontalFiberTimeField {F G N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N]
    [ChartedSpace G N] (z : {z : C // (u z).1 = a}) {f : {z : C // (u z).1 = a} → N}
    (hf : letI := horizontalFiberChartedSpace hH hu a
      MDifferentiableAt 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ) J f z) :
    letI := horizontalFiberChartedSpace hH hu a
    mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ) J f z
        (horizontalFiberTimeField hu hH hinj hu₁ a z) =
      mfderiv 𝓘(ℝ) J (fun τ ↦ f (horizontalFiberFlow hu hH hinj hu₁ a τ z)) 0 (1 : ℝ) := by
  let := horizontalFiberChartedSpace hH hu a
  have hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ)
      (fun τ ↦ horizontalFiberFlow hu hH hinj hu₁ a τ z) 0 :=
    ((contMDiff_horizontalFiberFlow hu hH hinj hu₁ a).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have h0 : horizontalFiberFlow hu hH hinj hu₁ a 0 z = z := Flow.map_zero_apply _ z
  rw [← h0] at hf
  have key := mfderiv_comp_apply (0 : ℝ) hf hγ (1 : ℝ)
  rw [h0] at key
  exact key.symm

/-- The mapping torus component carries the time field on a regular fibre to the suspension field
`T`. -/
theorem mfderiv_snd_horizontalFiberTimeField (z : {z : C // (u z).1 = a}) :
    letI := horizontalFiberChartedSpace hH hu a
    mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ) (𝓘(ℝ).prod I) (fun z ↦ (u z.val).2) z
        (horizontalFiberTimeField hu hH hinj hu₁ a z) =
      timeVectorField φ (u z.val).2 := by
  let := horizontalFiberChartedSpace hH hu a
  have hi := isSmoothEmbedding_coe_regularFiber (by simp) hu.fst
    BoundarylessManifold.isInteriorPoint
    (isRegularValue_fst_of_range_mfderiv_eq_suspensionHorizontalSubspace hH a)
  rw [mfderiv_apply_horizontalFiberTimeField hu hH hinj hu₁ z (f := fun z ↦ (u z.val).2)
    ((hu.snd.comp hi.contMDiff).mdifferentiableAt (by simp))]
  exact (congrArg (fun g ↦ mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) g 0 (1 : ℝ))
    (funext (snd_horizontalFiberFlow_apply hu hH hinj hu₁ · z))).trans
    (timeVectorField_def φ _).symm

/-- The time field on a regular fibre vanishes nowhere. -/
theorem horizontalFiberTimeField_ne_zero (z : {z : C // (u z).1 = a}) :
    horizontalFiberTimeField hu hH hinj hu₁ a z ≠ 0 := fun h ↦
  timeVectorField_ne_zero φ (u z.val).2 (by
    rw [← mfderiv_snd_horizontalFiberTimeField hu hH hinj hu₁ z, h, map_zero])

/-- **The time flow on a regular fibre is the flow of the time field**: its orbits are integral
curves of `TauCeti.SmoothMappingTorus.horizontalFiberTimeField`, defined for all time. -/
theorem isMIntegralCurve_horizontalFiberFlow (z : {z : C // (u z).1 = a}) :
    letI := horizontalFiberChartedSpace hH hu a
    IsMIntegralCurve (fun τ ↦ horizontalFiberFlow hu hH hinj hu₁ a τ z)
      (horizontalFiberTimeField hu hH hinj hu₁ a) := by
  let := horizontalFiberChartedSpace hH hu a
  obtain ⟨x, hx, e, he⟩ := exists_diffeomorph_regularFiber_closedOrbit hu hH hinj hu₁ a
  have : Fact (0 < (minimalPeriod φ x : ℝ)) := ⟨Nat.cast_pos.2 hx⟩
  -- In the circle coordinate `e`, the time flow is translation and the time field is `∂_t`.
  have he' (w : {z : C // (u z).1 = a}) :
      (fun τ ↦ e (horizontalFiberFlow hu hH hinj hu₁ a τ w)) =
        fun τ ↦ AddCircle.translationFlow _ τ (e w) :=
    funext fun τ ↦ (apply_horizontalFiberFlow_eq_add hu hH hinj hu₁ _ rfl he τ w).trans
      (AddCircle.translationFlow_apply _ τ (e w)).symm
  have hXY (w : {z : C // (u z).1 = a}) :
      mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ ℝ) → ℝ) 𝓘(ℝ) e w
          (horizontalFiberTimeField hu hH hinj hu₁ a w) =
        AddCircle.timeVectorField _ (e w) := by
    rw [mfderiv_apply_horizontalFiberTimeField hu hH hinj hu₁ w (e.mdifferentiable (by simp) w),
      he', (AddCircle.isMIntegralCurve_translationFlow _ (e w) 0).mfderiv]
    -- Both sides are the unit vector `1` of the tangent line of the circle.
    rw [AddCircle.timeVectorField_apply, AddCircle.timeVectorField_apply]
    exact one_smul ℝ (1 : ℝ)
  rw [isMIntegralCurve_iff_isMIntegralCurveOn, ← e.isMIntegralCurveOn_comp_iff (by simp) hXY,
    comp_def, he', ← isMIntegralCurve_iff_isMIntegralCurveOn]
  exact AddCircle.isMIntegralCurve_translationFlow _ (e z)

end FiberFlow

end TauCeti.SmoothMappingTorus
