/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelDomain
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Biholomorphism
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Biholomorphisms of the Siegel domain as elements of `U(1, q)`

Let `e` be a unitary splitting of the coordinates of the complex unit ball into a horizontal
vector and a last coordinate, so that `w ↦ siegelCayley (e w)` maps the ball onto the Siegel
domain. By Cartan's classification of the biholomorphisms of the ball
(`TauCeti.Matrix.indefiniteUnitaryGroup.exists_eqOn_ballMap_of_invOn`), every biholomorphism of
the Siegel domain is induced by an element of `U(1, q)`, unique up to a unit scalar. If it is the
restriction of a homeomorphism of the ambient space, the two maps still correspond on the closed
ball, where the pole goes to infinity; in particular the element of `U(1, q)` fixes the pole.

A group acting on the Siegel domain by biholomorphisms therefore has a projective unitary
representation, `TauCeti.Matrix.indefiniteUnitaryGroup.projectiveOfSiegelAction`, which is
injective when the action is faithful.

## Main definitions

* `TauCeti.siegelPole`: the boundary point which the Cayley transform in the coordinates `e` sends
  to infinity.
* `TauCeti.Matrix.indefiniteUnitaryGroup.projectiveOfSiegelAction`: the homomorphism to
  `PU(1, q)` of a group acting on the Siegel domain by biholomorphisms.

## Main results

* `TauCeti.Matrix.indefiniteUnitaryGroup.exists_siegelCayley_ballMap_eq`: existence.
* `TauCeti.Matrix.indefiniteUnitaryGroup.mk_eq_mk_of_siegelCayley_ballMap_eq`: uniqueness in
  `PU(1, q)`.
* `TauCeti.Matrix.indefiniteUnitaryGroup.siegelCayleyOnePoint_ballMap_eq`: the extension to the
  closed ball.
* `TauCeti.Matrix.indefiniteUnitaryGroup.mk_eq_projectiveOfSiegelAction_iff`: the representatives
  of the image of an element, and
  `TauCeti.Matrix.indefiniteUnitaryGroup.projectiveOfSiegelAction_injective`: faithfulness.
* `TauCeti.Matrix.indefiniteUnitaryGroup.projectiveOfSiegelAction_smul_siegelPole`: the image of a
  group acting by homeomorphisms of the ambient space fixes the pole.
* `TauCeti.exists_siegelPole_eq`: every boundary point is the pole of a unitary splitting.
* `TauCeti.finiteDimensional_of_unitarySplitting`, `TauCeti.finrank_add_one_of_unitarySplitting`:
  the dimension of the horizontal space of a unitary splitting.
-/

public section

open Matrix Matrix.GeneralLinearGroup Metric Set WithLp

namespace TauCeti.Matrix.indefiniteUnitaryGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {q : Type*} [Fintype q] (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))

/-- The coordinates `e` map the open ball into the source of the Cayley transform. -/
theorem apply_mem_siegelCayley_source {w : EuclideanSpace ℂ q} (hw : w ∈ ball 0 1) :
    e w ∈ siegelCayley.source :=
  ball_subset_siegelCayley_source (by simpa using hw)

/-- The Cayley transform in the coordinates `e` maps the open ball into the Siegel domain. -/
theorem siegelCayley_apply_mem_siegelDomain {w : EuclideanSpace ℂ q} (hw : w ∈ ball 0 1) :
    siegelCayley (e w) ∈ siegelDomain E :=
  (siegelCayley_isImage_ball.apply_mem_iff (apply_mem_siegelCayley_source e hw)).2
    (by simpa using hw)

/-- The Cayley transform in the coordinates `e` is injective on the open ball. -/
theorem injOn_siegelCayley_comp : InjOn (fun w ↦ siegelCayley (e w)) (ball 0 1) :=
  fun _ hx _ hy h ↦ e.injective (siegelCayley.injOn (apply_mem_siegelCayley_source e hx)
    (apply_mem_siegelCayley_source e hy) h)

/-- A map of the ambient space of the Siegel domain, conjugated back to the ball. -/
private noncomputable def conjugate (f : E × ℂ → E × ℂ) (w : EuclideanSpace ℂ q) :=
  e.symm (siegelCayley.symm (f (siegelCayley (e w))))

variable {f f' : E × ℂ → E × ℂ}

private theorem mapsTo_conjugate (hf : MapsTo f (siegelDomain E) (siegelDomain E)) :
    MapsTo (conjugate e f) (ball 0 1) (ball 0 1) := by
  intro w hw
  have hn := hf (siegelCayley_apply_mem_siegelDomain e hw)
  simpa only [conjugate, mem_ball_zero_iff, LinearIsometryEquiv.norm_map] using
    (siegelCayley_isImage_ball.symm_apply_mem_iff
      (siegelDomain_subset_siegelCayley_target hn)).2 hn

private theorem siegelCayley_conjugate (hf : MapsTo f (siegelDomain E) (siegelDomain E))
    {w : EuclideanSpace ℂ q} (hw : w ∈ ball 0 1) :
    siegelCayley (e (conjugate e f w)) = f (siegelCayley (e w)) := by
  rw [conjugate, e.apply_symm_apply, siegelCayley.right_inv
    (siegelDomain_subset_siegelCayley_target (hf (siegelCayley_apply_mem_siegelDomain e hw)))]

private theorem differentiableOn_conjugate (hf : MapsTo f (siegelDomain E) (siegelDomain E))
    (hd : DifferentiableOn ℂ f (siegelDomain E)) :
    DifferentiableOn ℂ (conjugate e f) (ball 0 1) := by
  intro w hw
  have hw' := siegelCayley_apply_mem_siegelDomain e hw
  have h := analyticOnNhd_siegelCayley _ (apply_mem_siegelCayley_source e hw)
  have h' := analyticOnNhd_siegelCayley_symm _ (siegelDomain_subset_siegelCayley_target (hf hw'))
  apply DifferentiableAt.differentiableWithinAt
  exact e.symm.toContinuousLinearEquiv.differentiableAt.comp w
    (h'.differentiableAt.comp w ((hd.differentiableAt (isOpen_siegelDomain.mem_nhds hw')).comp w
      (h.differentiableAt.comp w e.toContinuousLinearEquiv.differentiableAt)))

private theorem leftInvOn_conjugate (hf : MapsTo f (siegelDomain E) (siegelDomain E))
    (hf' : MapsTo f' (siegelDomain E) (siegelDomain E)) (h : LeftInvOn f' f (siegelDomain E)) :
    LeftInvOn (conjugate e f') (conjugate e f) (ball 0 1) := by
  intro w hw
  have hm := mapsTo_conjugate e hf hw
  apply injOn_siegelCayley_comp e (mapsTo_conjugate e hf' hm) hw
  simp only [siegelCayley_conjugate e hf' hm, siegelCayley_conjugate e hf hw,
    h (siegelCayley_apply_mem_siegelDomain e hw)]

variable [DecidableEq q]

/-- **Every biholomorphism of the Siegel domain is induced by an element of `U(1, q)`**: if `f`
restricts to a biholomorphism of the Siegel domain with inverse `f'`, there is `g ∈ U(1, q)` whose
fractional linear map corresponds to `f` under the Cayley transform. -/
theorem exists_siegelCayley_ballMap_eq (hd : DifferentiableOn ℂ f (siegelDomain E))
    (hd' : DifferentiableOn ℂ f' (siegelDomain E))
    (hf : MapsTo f (siegelDomain E) (siegelDomain E))
    (hf' : MapsTo f' (siegelDomain E) (siegelDomain E))
    (hinv : InvOn f' f (siegelDomain E) (siegelDomain E)) :
    ∃ g : indefiniteUnitaryGroup (Fin 1) q ℂ, ∀ w ∈ ball 0 1,
      siegelCayley (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) w)) = f (siegelCayley (e w)) := by
  obtain ⟨g, hg⟩ := exists_eqOn_ballMap_of_invOn (differentiableOn_conjugate e hf hd)
    (differentiableOn_conjugate e hf' hd') (mapsTo_conjugate e hf) (mapsTo_conjugate e hf')
    ⟨leftInvOn_conjugate e hf hf' hinv.1, leftInvOn_conjugate e hf' hf hinv.2⟩
  exact ⟨g, fun w hw ↦ by rw [← hg hw, siegelCayley_conjugate e hf hw]⟩

/-- Two elements of `U(1, q)` inducing the same map of the Siegel domain have the same class in
`PU(1, q)`. -/
theorem mk_eq_mk_of_siegelCayley_ballMap_eq {g h : indefiniteUnitaryGroup (Fin 1) q ℂ}
    (hgh : ∀ w ∈ ball 0 1, siegelCayley (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) w)) =
      siegelCayley (e (ballMap (h : GL (Fin 1 ⊕ q) ℂ) w))) :
    (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = h :=
  eqOn_ballMap_ball_iff.mp fun w hw ↦ injOn_siegelCayley_comp e
    (mapsTo_ballMap_ball g.property hw) (mapsTo_ballMap_ball h.property hw) (hgh w hw)

/-- **The correspondence on the closed ball.** If `g ∈ U(1, q)` corresponds on the open ball to a
homeomorphism `f` of the ambient space of the Siegel domain, it does so on the closed ball, for the
Cayley transform with values in the one-point compactification and the extension of `f` fixing
infinity. -/
theorem siegelCayleyOnePoint_ballMap_eq {g : indefiniteUnitaryGroup (Fin 1) q ℂ}
    (f : E × ℂ ≃ₜ E × ℂ) (hg : ∀ w ∈ ball 0 1,
      siegelCayley (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) w)) = f (siegelCayley (e w)))
    {w : EuclideanSpace ℂ q} (hw : w ∈ closedBall 0 1) :
    siegelCayleyOnePoint (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) w)) =
      OnePoint.map f (siegelCayleyOnePoint (e w)) := by
  let C := fun w ↦ siegelCayleyOnePoint (e w)
  have hC : ContinuousOn C (closedBall 0 1) :=
    continuousOn_siegelCayleyOnePoint.comp e.continuous.continuousOn (by simp [MapsTo])
  have hcoe {x} (hx : x ∈ ball 0 1) : C x = ↑(siegelCayley (e x)) :=
    siegelCayleyOnePoint_of_ne fun h ↦
      (mem_siegelCayley_source.mp (apply_mem_siegelCayley_source e hx)) (by simp [h])
  let A := f.onePointCongr
  have h : EqOn (C ∘ ballMap (g : GL (Fin 1 ⊕ q) ℂ)) (A ∘ C) (ball 0 1) := by
    intro x hx
    rw [Function.comp_apply, Function.comp_apply, hcoe (mapsTo_ballMap_ball g.property hx),
      hcoe hx, hg x hx]
    simp only [A, Homeomorph.onePointCongr_apply, OnePoint.map_some]
  have : FiniteDimensional ℂ (E × ℂ) :=
    (e.toLinearEquiv.trans (prodContinuousLinearEquiv 2 ℂ E ℂ).toLinearEquiv).finiteDimensional
  have := FiniteDimensional.proper ℂ (E × ℂ)
  exact h.of_subset_closure (hC.comp (continuousOn_ballMap_closedBall g.property)
    (mapsTo_ballMap_closedBall g.property)) (A.continuous.comp_continuousOn hC)
    ball_subset_closedBall (by rw [closure_ball _ one_ne_zero]) hw

section Action

variable {G : Type*} [Group G] [MulAction G (E × ℂ)]

private theorem exists_lift (hd : ∀ g : G, DifferentiableOn ℂ (fun p ↦ g • p) (siegelDomain E))
    (hm : ∀ g : G, MapsTo (fun p ↦ g • p) (siegelDomain E) (siegelDomain E)) (g : G) :
    ∃ γ : indefiniteUnitaryGroup (Fin 1) q ℂ, ∀ w ∈ ball 0 1,
      siegelCayley (e (ballMap (γ : GL (Fin 1 ⊕ q) ℂ) w)) = g • siegelCayley (e w) :=
  exists_siegelCayley_ballMap_eq e (hd g) (hd g⁻¹) (hm g) (hm g⁻¹)
    ⟨fun p _ ↦ inv_smul_smul g p, fun p _ ↦ smul_inv_smul g p⟩

/-- **The projective unitary representation of a group of biholomorphisms of the Siegel domain.**
If `G` acts on `E × ℂ` preserving the Siegel domain and each element acts holomorphically on it,
each element corresponds under the Cayley transform in the coordinates `e` to an element of
`U(1, q)` (`exists_siegelCayley_ballMap_eq`), whose class in `PU(1, q)` is unique
(`mk_eq_projectiveOfSiegelAction_iff`). -/
noncomputable def projectiveOfSiegelAction
    (hd : ∀ g : G, DifferentiableOn ℂ (fun p ↦ g • p) (siegelDomain E))
    (hm : ∀ g : G, MapsTo (fun p ↦ g • p) (siegelDomain E) (siegelDomain E)) :
    G →* ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ :=
  MonoidHom.mk' (fun g ↦ ↑(exists_lift e hd hm g).choose) fun g h ↦ by
    rw [← QuotientGroup.mk_mul]
    refine mk_eq_mk_of_siegelCayley_ballMap_eq e fun w hw ↦ ?_
    have hh := (exists_lift e hd hm h).choose.property
    rw [(exists_lift e hd hm (g * h)).choose_spec w hw, Subgroup.coe_mul,
      ballMap_mul_of_mem hh (mem_ball_zero_iff.mp hw).le,
      (exists_lift e hd hm g).choose_spec _ (mapsTo_ballMap_ball hh hw),
      (exists_lift e hd hm h).choose_spec w hw, mul_smul]

/-- An element of `U(1, q)` represents the image of `g` exactly when its fractional linear map
corresponds to the action of `g` on the Siegel domain. -/
theorem mk_eq_projectiveOfSiegelAction_iff
    (hd : ∀ g : G, DifferentiableOn ℂ (fun p ↦ g • p) (siegelDomain E))
    (hm : ∀ g : G, MapsTo (fun p ↦ g • p) (siegelDomain E) (siegelDomain E))
    (γ : indefiniteUnitaryGroup (Fin 1) q ℂ) (g : G) :
    (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = projectiveOfSiegelAction e hd hm g ↔
      ∀ w ∈ ball 0 1, siegelCayley (e (ballMap (γ : GL (Fin 1 ⊕ q) ℂ) w)) =
        g • siegelCayley (e w) := by
  rw [projectiveOfSiegelAction, MonoidHom.mk'_apply]
  constructor
  · intro h w hw
    rw [eqOn_ballMap_ball_iff.2 h hw, (exists_lift e hd hm g).choose_spec w hw]
  · intro h
    exact mk_eq_mk_of_siegelCayley_ballMap_eq e fun w hw ↦ by
      rw [h w hw, (exists_lift e hd hm g).choose_spec w hw]

/-- The Cayley transform intertwines the action of `G` on the ball, through
`TauCeti.Matrix.indefiniteUnitaryGroup.projectiveOfSiegelAction`, with its action on the Siegel
domain. -/
theorem siegelCayley_projectiveOfSiegelAction_smul
    (hd : ∀ g : G, DifferentiableOn ℂ (fun p ↦ g • p) (siegelDomain E))
    (hm : ∀ g : G, MapsTo (fun p ↦ g • p) (siegelDomain E) (siegelDomain E))
    (g : G) (w : ball (0 : EuclideanSpace ℂ q) 1) :
    siegelCayley (e (projectiveOfSiegelAction e hd hm g • w : ball (0 : EuclideanSpace ℂ q) 1)) =
      g • siegelCayley (e w) := by
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (projectiveOfSiegelAction e hd hm g)
  rw [← hγ, ProjectiveIndefiniteUnitaryGroup.coe_mk_smul_ball]
  exact (mk_eq_projectiveOfSiegelAction_iff e hd hm γ g).1 hγ w w.property

/-- The projective unitary representation of a group acting faithfully on the Siegel domain is
injective. -/
theorem projectiveOfSiegelAction_injective
    (hd : ∀ g : G, DifferentiableOn ℂ (fun p ↦ g • p) (siegelDomain E))
    (hm : ∀ g : G, MapsTo (fun p ↦ g • p) (siegelDomain E) (siegelDomain E))
    (hG : ∀ g : G, (∀ p ∈ siegelDomain E, g • p = p) → g = 1) :
    Function.Injective (projectiveOfSiegelAction e hd hm) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  refine hG g fun p hp ↦ ?_
  have h := (mk_eq_projectiveOfSiegelAction_iff e hd hm 1 g).1 (by rw [hg, QuotientGroup.mk_one])
  obtain ⟨w, hw, rfl⟩ := siegelCayley_image_ball.ge hp
  simpa [-siegelCayley_apply] using (h (e.symm w) (by simpa using hw)).symm

end Action

end TauCeti.Matrix.indefiniteUnitaryGroup

namespace TauCeti

open Matrix Matrix.indefiniteUnitaryGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {q : Type*} [Fintype q] (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))

/-- The **pole** of a unitary splitting `e` of the coordinates of the ball: the boundary point
which the Cayley transform in the coordinates `e` sends to infinity. -/
noncomputable def siegelPole : sphere (0 : EuclideanSpace ℂ q) 1 :=
  ⟨e.symm (toLp 2 (0, 1)), by simp⟩

theorem coe_siegelPole : (siegelPole e : EuclideanSpace ℂ q) = e.symm (toLp 2 (0, 1)) := (rfl)

@[simp]
theorem apply_siegelPole : e (siegelPole e : EuclideanSpace ℂ q) = toLp 2 (0, 1) := by
  rw [coe_siegelPole, e.apply_symm_apply]

/-- **A group acting on the Siegel domain fixes the pole**: if it acts by biholomorphisms of the
domain which are restrictions of homeomorphisms of the ambient space, its image in `PU(1, q)` fixes
the boundary point sent to infinity. -/
@[simp]
theorem Matrix.indefiniteUnitaryGroup.projectiveOfSiegelAction_smul_siegelPole [DecidableEq q]
    {G : Type*} [Group G] [MulAction G (E × ℂ)] [ContinuousConstSMul G (E × ℂ)]
    (hd : ∀ g : G, DifferentiableOn ℂ (fun p ↦ g • p) (siegelDomain E))
    (hm : ∀ g : G, MapsTo (fun p ↦ g • p) (siegelDomain E) (siegelDomain E)) (g : G) :
    projectiveOfSiegelAction e hd hm g • siegelPole e = siegelPole e := by
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (projectiveOfSiegelAction e hd hm g)
  have h := siegelCayleyOnePoint_ballMap_eq e (Homeomorph.smul g)
    ((mk_eq_projectiveOfSiegelAction_iff e hd hm γ g).1 hγ)
    (sphere_subset_closedBall (siegelPole e).property)
  rw [← hγ, ← MulAction.mem_stabilizer_iff,
    ProjectiveIndefiniteUnitaryGroup.mk_mem_stabilizer_sphere_iff]
  rw [apply_siegelPole, siegelCayleyOnePoint_toLp_zero_one, OnePoint.map_infty] at h
  by_contra hne
  rw [siegelCayleyOnePoint_of_ne fun h' ↦ hne (e.injective (by rw [h', apply_siegelPole]))] at h
  exact OnePoint.coe_ne_infty _ h

include e in
/-- The horizontal space of a unitary splitting of the coordinates of the ball is
finite-dimensional. -/
theorem finiteDimensional_of_unitarySplitting : FiniteDimensional ℂ E :=
  have : FiniteDimensional ℂ (E × ℂ) :=
    (e.toLinearEquiv.trans (prodContinuousLinearEquiv 2 ℂ E ℂ).toLinearEquiv).finiteDimensional
  Module.Finite.of_surjective (LinearMap.fst ℂ E ℂ) LinearMap.fst_surjective

include e in
/-- The horizontal space of a unitary splitting of the coordinates of the ball has dimension one
less than the ball. -/
theorem finrank_add_one_of_unitarySplitting : Module.finrank ℂ E + 1 = Fintype.card q := by
  have := finiteDimensional_of_unitarySplitting e
  rw [← finrank_euclideanSpace (𝕜 := ℂ),
    (e.toLinearEquiv.trans (prodContinuousLinearEquiv 2 ℂ E ℂ).toLinearEquiv).finrank_eq,
    Module.finrank_prod, Module.finrank_self]

/-- **Every boundary point is the pole of a unitary splitting** of the coordinates of the ball,
with horizontal space the orthogonal complement of its span. -/
theorem exists_siegelPole_eq (b : sphere (0 : EuclideanSpace ℂ q) 1) :
    ∃ e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 ((ℂ ∙ (b : EuclideanSpace ℂ q))ᗮ × ℂ),
      siegelPole e = b := by
  let L := LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℂ) (b : EuclideanSpace ℂ q)
    (norm_eq_of_mem_sphere b)
  refine ⟨((LinearIsometryEquiv.withLpProdCongr 2 (.refl ℂ _) L).trans
    ((LinearIsometryEquiv.withLpProdComm 2 ℂ _ _).trans
      (ℂ ∙ (b : EuclideanSpace ℂ q)).orthogonalDecomposition.symm)).symm, Subtype.ext ?_⟩
  rw [coe_siegelPole, LinearIsometryEquiv.symm_symm]
  simp [L]

end TauCeti
