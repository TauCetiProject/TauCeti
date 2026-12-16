/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Descent
public import TauCeti.Geometry.Symplectic.Lagrangian.Fibration
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Action–angle coordinates on a Lagrangian fibration

Suppose the actions of a local diffeomorphism `Φ : M → T*Tⁿ` are `a ∘ π` for a Lagrangian
fibration `π : M → B`. At each point of its image, `da` is invertible. Indeed, the action map
is a submersion, and the base has half the dimension of `M`. The dimensions of both model
spaces are finite as soon as `M` is nonempty
(`Manifold.IsSubmersionAt.finiteDimensional_of_actionAngle`).

Write `θ` for the torus projection and `κ` for the covering map
`TauCeti.CotangentBundle.actionAngleCover`. Fibre coverage is independent of symplecticity
of `Φ`. The map `y ↦ (π y, θ(Φ y))` is a local
diffeomorphism, so the angles on each fibre form an open subset of the torus. For a nonempty
compact fibre this subset is also closed and nonempty, hence the whole torus. Thus two nonempty
compact fibres with the same actions have images meeting in a point and coincide if `Φ` is
injective. If `π` is surjective with compact fibres, fibrewise injectivity suffices for the
product map to be a diffeomorphism, because angles and actions determine a covector
(`TauCeti.CotangentBundle.ext_torusActions`). For a symplectic chart the zero angles `(b, 0)`
then give a Lagrangian section, since `κ(0, ·)` pulls the canonical form back to zero
(`TauCeti.CotangentBundle.mpullback_actionAngleCover_zero_comp_symplecticForm`).

## Main results

In the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration`:

* `bijective_mfderiv_of_actionAngle` gives invertibility of the differential at each point
  of the image of `π`.
* `isLocalDiffeomorph_prodMk_proj_of_actionAngle` gives local product coordinates without
  assuming compactness of the fibres, injectivity of `Φ` or preservation of the symplectic form.
* `exists_apply_eq_actionAngleCover_of_actionAngle` gives coverage of every nonempty compact
  fibre, and `injOn_of_actionAngle` separates points in the image when `Φ` is injective and
  all fibres are compact.

For surjective Lagrangian fibrations with compact fibres we also prove the following.

* `exists_diffeomorph_prod_of_actionAngle`: a chart injective on fibres gives a diffeomorphism
  `M ≃ B × Tⁿ` over `B`.
* `injective_of_actionAngle` and `isOpenEmbedding_of_actionAngle`: the actions of an injective
  chart embed the base as an open set.
* `isOpen_range_and_exists_contMDiffOn_apply_eq_of_actionAngle`: the actions identify the base
  with the open set `a(B)`, with smooth inverse `c ↦ π(Φ⁻¹(κ(0, c)))`.
* `exists_lagrangian_section_of_actionAngle`: the zero angles give a smooth Lagrangian section.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Sections 1–2 (the integral affine structure of the actions, and the obstructions to
  global action–angle coordinates).
* R. Sjamaar, *Hans Duistermaat's contributions to Poisson geometry*, Bull. Braz. Math. Soc.
  (N.S.) 42 (2011), 783–803, arXiv:1110.5627, pp. 6–10 (Duistermaat's criterion for action–angle
  coordinates on `B × Tⁿ` with a locally diffeomorphic action map).
-/

public section

noncomputable section

open Bundle (TotalSpace)
open Function Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open CotangentBundle

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)] {a : B → ι → ℝ}
  {Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}

variable (hΦ : IsLocalDiffeomorph I
    ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ)
  (hΦσ : SmoothForm.mpullback Φ hΦ.contMDiff
    (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) =
      σ)
  (hΦa : ∀ y, torusActions p (Φ y) = a (π y))

/-! ### The differential of the actions -/

include hΦ hΦa in
/-- **The differential of the actions is invertible.** If the actions of a local diffeomorphism
factor through a Lagrangian fibration, then `da_b` is bijective at every point in its image.
The action map is a submersion and `B` has half the dimension of `M`. -/
theorem IsLagrangianFibration.bijective_mfderiv_of_actionAngle (h : hσ.IsLagrangianFibration J π)
    (b : B) (hb : b ∈ range π) : Bijective (mfderiv J 𝓘(ℝ, ι → ℝ) a b) := by
  obtain ⟨y, rfl⟩ := hb
  have : Nonempty M := ⟨y⟩
  obtain ⟨_, _⟩ := (h.isSubmersion.isSubmersionAt y).finiteDimensional_of_actionAngle p (hΦ y)
  have hreg : IsRegularPoint J 𝓘(ℝ, ι → ℝ) a (π y) := by
    rw [← (h.isSubmersion.isSubmersionAt y).isRegularPoint_comp_iff (by simp),
      ← torusActions_comp_eq_of_actionAngle p hΦa,
      (hΦ y).isRegularPoint_comp_iff (by simp), isRegularPoint_iff]
    exact surjective_mfderiv_torusActions p (Φ y)
  have hE := (hΦ y).finrank_eq (by simp)
  rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq, ← h.two_mul_finrank] at hE
  have hF : Module.finrank ℝ F = Module.finrank ℝ (ι → ℝ) := by omega
  exact ⟨(isRegularPoint_iff_injective_mfderiv hF).1 hreg, isRegularPoint_iff.1 hreg⟩

/-! ### Local coordinates given by the base point and the angles -/

namespace IsLagrangianFibration

include hΦ hΦa

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- A tangent vector killed by `dπ` and by the differential of the angles `y ↦ θ(Φ y)` is zero:
its image under `dΦ` pairs to zero with every vector under the canonical form. -/
private theorem eq_zero_of_mfderiv_eq_zero_of_actionAngle {y : M} {v : TangentSpace I y}
    (hπ : MDifferentiableAt I J π y) (ha : MDifferentiableAt J 𝓘(ℝ, ι → ℝ) a (π y))
    (hv₁ : mfderiv I J π y v = 0)
    (hv₂ : mfderiv I (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (fun y ↦ (Φ y).proj) y v = 0) :
    v = 0 := by
  have hΦy := (hΦ.contMDiff y).mdifferentiableAt (by simp)
  have hdθ : mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) TotalSpace.proj (Φ y)
      (mfderiv I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) Φ y v) =
        (0 : ι → ℝ) := by
    rw [← mfderiv_comp_apply y
      ((Bundle.contMDiff_proj (n := ∞) _ (Φ y)).mdifferentiableAt (by simp)) hΦy]
    exact hv₂
  have hdI : mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
      𝓘(ℝ, ι → ℝ) (torusActions p) (Φ y)
      (mfderiv I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) Φ y v) =
        (0 : ι → ℝ) := by
    rw [← mfderiv_comp_apply y
        ((contMDiff_torusActions (ι := ι) p _).mdifferentiableAt (by simp)) hΦy,
      torusActions_comp_eq_of_actionAngle p hΦa,
      mfderiv_comp_apply y ha hπ, hv₁, map_zero]
    -- The zero tangent vector of `ℝ^ι` is the zero of `ℝ^ι`.
    rfl
  refine (injective_iff_map_eq_zero _).1 ((hΦ y).isInvertible_mfderiv (by simp)).injective v ?_
  refine SmoothTwoForm.isNondegenerate_iff_separatingLeft.1
    isSymplectic_symplecticForm.isNondegenerate _ _ fun w ↦ ?_
  rw [eval₂_symplecticForm_eq_dotProduct_sub, hdθ, hdI]
  simp [dotProduct]

variable [IsManifold J ∞ B]

/-- The base point and the angles, `y ↦ (π y, θ(Φ y))`, form a local diffeomorphism
`M → B × Tⁿ`. -/
theorem isLocalDiffeomorph_prodMk_proj_of_actionAngle
    (h : hσ.IsLagrangianFibration J π) :
    IsLocalDiffeomorph I (J.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) ∞
      fun y ↦ (π y, (Φ y).proj) := by
  have hθ : ContMDiff I (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ fun y ↦ (Φ y).proj :=
    (Bundle.contMDiff_proj _).comp hΦ.contMDiff
  intro y
  have : Nonempty M := ⟨y⟩
  obtain ⟨_, _⟩ := (h.isSubmersion.isSubmersionAt y).finiteDimensional_of_actionAngle p (hΦ y)
  have hda := h.bijective_mfderiv_of_actionAngle p hΦ hΦa (π y) ⟨y, rfl⟩
  refine isLocalDiffeomorphAt_of_injective_mfderiv (h.contMDiff.prodMk hθ).contMDiffOn isOpen_univ
    (mem_univ y) BoundarylessManifold.isInteriorPoint (by simp)
    ((injective_iff_map_eq_zero _).2 fun v hv ↦ ?_) ?_
  · rw [mfderiv_prodMk (h.mdifferentiableAt y) ((hθ y).mdifferentiableAt (by simp))] at hv
    exact eq_zero_of_mfderiv_eq_zero_of_actionAngle p hΦ hΦa (h.mdifferentiableAt y)
      (isRegularPoint_iff.2 hda.2).mdifferentiableAt (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  · -- `M` has dimension `2 dim B`, and `dim B = |ι|` since `da` is invertible.
    have hF := (LinearEquiv.ofBijective _ hda).finrank_eq
    -- The tangent spaces of `B` and `ℝ^ι` are their model spaces.
    change Module.finrank ℝ F = Module.finrank ℝ (ι → ℝ) at hF
    have hE := h.two_mul_finrank
    rw [Module.finrank_prod]
    omega

variable (hL : hσ.IsLagrangianFibration J π)

include hL

/-- The angles attained over a nonempty compact fibre form a nonempty clopen subset of the
connected torus. Openness follows by slicing the open image of the local product coordinates. -/
private theorem image_proj_eq_univ_of_actionAngle (b : B) (hb : b ∈ range π)
    (hc : IsCompact (π ⁻¹' {b})) :
    (fun y ↦ (Φ y).proj) '' (π ⁻¹' {b}) = univ := by
  have hloc := hL.isLocalDiffeomorph_prodMk_proj_of_actionAngle p hΦ hΦa
  have hθ := continuous_snd.comp hloc.contMDiff.continuous
  refine IsClopen.eq_univ ⟨(hc.image hθ).isClosed, ?_⟩ ?_
  · have heq : (fun y ↦ (Φ y).proj) '' (π ⁻¹' {b}) =
        Prod.mk b ⁻¹' range (fun y ↦ (π y, (Φ y).proj)) := by
      ext θ
      simp
    rw [heq]
    exact hloc.isOpenMap.isOpen_range.preimage (continuous_const.prodMk continuous_id)
  · obtain ⟨x, hx⟩ := hb
    exact ⟨_, x, hx, rfl⟩

/-- **The fibre fills the torus of its actions.** If the actions of a local diffeomorphism are
`a ∘ π`, then every point `κ(θ, a(b))` is attained over `b` whenever its fibre is nonempty and
compact. No preservation of the symplectic form is required. -/
theorem exists_apply_eq_actionAngleCover_of_actionAngle (b : B) (hb : b ∈ range π)
    (hc : IsCompact (π ⁻¹' {b})) (θ : ι → ℝ) :
    ∃ y, π y = b ∧ Φ y = actionAngleCover p (θ, a b) := by
  obtain ⟨y, hy, hθ⟩ := Set.eq_univ_iff_forall.1
    (hL.image_proj_eq_univ_of_actionAngle p hΦ hΦa b hb hc) (actionAngleCover p (θ, a b)).proj
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
  refine ⟨y, hy, ext_torusActions p hθ ?_⟩
  rw [hΦa, hy, torusActions_actionAngleCover]

variable (hsurj : Surjective π) (hc : ∀ b, IsCompact (π ⁻¹' {b}))

include hc

include hsurj in
/-- **Fibrewise injective coordinates trivialise the fibration.** Suppose that `π` is surjective
with compact fibres. If the local diffeomorphism `Φ` has actions `a ∘ π` and is injective on each
fibre, then the base point and the angles give a diffeomorphism `M ≃ B × Tⁿ` over `B`. -/
theorem exists_diffeomorph_prod_of_actionAngle (hΦi : ∀ b, InjOn Φ (π ⁻¹' {b})) :
    ∃ Ψ : M ≃ₘ⟮I, J.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))⟯ B × (ι → AddCircle p),
      ∀ y, Ψ y = (π y, (Φ y).proj) := by
  have hbij : Bijective fun y ↦ (π y, (Φ y).proj) := by
    refine ⟨fun y y' hyy' ↦ ?_, fun ⟨b, θ⟩ ↦ ?_⟩
    · obtain ⟨hπ, hθy⟩ := Prod.mk.inj hyy'
      exact hΦi (π y') hπ rfl (ext_torusActions p hθy (by rw [hΦa, hΦa, hπ]))
    · obtain ⟨y, hy, hθ⟩ := Set.eq_univ_iff_forall.1
        (hL.image_proj_eq_univ_of_actionAngle p hΦ hΦa b (hsurj b) (hc b)) θ
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
      exact ⟨y, Prod.ext hy hθ⟩
  have hloc := hL.isLocalDiffeomorph_prodMk_proj_of_actionAngle p hΦ hΦa
  exact ⟨hloc.diffeomorphOfBijective hbij,
    fun y ↦ by rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective]⟩

/-! ### Injective actions -/

/-- If the local diffeomorphism `Φ` is injective, its actions separate points in the image of `π`.
Two nonempty compact fibres with the same actions both attain the same point with zero angles. -/
theorem injOn_of_actionAngle (hΦi : Injective Φ) : InjOn a (range π) := by
  intro b hb b' hb' hbb'
  obtain ⟨y, hy, hθ⟩ :=
    hL.exists_apply_eq_actionAngleCover_of_actionAngle p hΦ hΦa b hb (hc b) 0
  obtain ⟨y', hy', hθ'⟩ :=
    hL.exists_apply_eq_actionAngleCover_of_actionAngle p hΦ hΦa b' hb' (hc b') 0
  rw [hbb'] at hθ
  rw [← hy, hΦi (hθ.trans hθ'.symm), hy']

include hsurj

/-- On a surjective Lagrangian fibration with compact fibres, an injective local diffeomorphism
with actions `a ∘ π` has injective actions on the entire base. -/
theorem injective_of_actionAngle (hΦi : Injective Φ) : Injective a :=
  fun _ _ ↦ hL.injOn_of_actionAngle p hΦ hΦa hc hΦi (hsurj _) (hsurj _)

/-- The actions of an injective local diffeomorphism embed the base as an open subset of
action space. -/
theorem isOpenEmbedding_of_actionAngle (hΦi : Injective Φ) : Topology.IsOpenEmbedding a :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hL.isSubmersion.contMDiff_of_actionAngle p hΦa hsurj hΦ.contMDiff).continuous
    (hL.injective_of_actionAngle p hΦ hΦa hsurj hc hΦi)
    (isOpenMap_of_actionAngle p hΦa hL.contMDiff.continuous hsurj hΦ.isOpenMap)

/-- **The actions identify the base with an open set of actions.** For an injective local
diffeomorphism `Φ` with actions `a ∘ π`, the set `a(B)` is open and the map `c ↦ π(Φ⁻¹(κ(0, c)))` is
smooth on `a(B)` and inverts `a`. -/
theorem isOpen_range_and_exists_contMDiffOn_apply_eq_of_actionAngle [Nonempty M]
    (hΦi : Injective Φ) :
    IsOpen (range a) ∧
      ∃ e : (ι → ℝ) → B, ContMDiffOn 𝓘(ℝ, ι → ℝ) J ∞ e (range a) ∧ ∀ b, e (a b) = b := by
  set k : (ι → ℝ) → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p) :=
    fun c ↦ actionAngleCover p ((0 : ι → ℝ), c)
  have hk : ContMDiff 𝓘(ℝ, ι → ℝ)
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ k :=
    (contMDiff_actionAngleCover p).comp (contMDiff_const.prodMk_space contMDiff_id)
  have hopen := hL.isOpenEmbedding_of_actionAngle p hΦ hΦa hsurj hc hΦi
  -- The zero angles over every action value lie in the image of `Φ`.
  refine ⟨hopen.isOpen_range, π ∘ invFunOn Φ univ ∘ k, ?_, fun b ↦ ?_⟩
  · refine hL.contMDiff.comp_contMDiffOn
      ((IsLocalDiffeomorphOn.contMDiffOn_invFunOn (hΦ.isLocalDiffeomorphOn univ) isOpen_univ
        hΦi.injOn).comp hk.contMDiffOn ?_)
    rintro _ ⟨b, rfl⟩
    obtain ⟨y, -, hy⟩ :=
      hL.exists_apply_eq_actionAngleCover_of_actionAngle p hΦ hΦa b (hsurj b) (hc b) 0
    exact ⟨y, mem_univ _, hy⟩
  · -- `Φ⁻¹(κ(0, a b))` is the point with zero angles over `b`.
    obtain ⟨y, hyb, hy⟩ :=
      hL.exists_apply_eq_actionAngleCover_of_actionAngle p hΦ hΦa b (hsurj b) (hc b) 0
    have hinv : invFunOn Φ univ (k (a b)) = y :=
      hΦi ((invFunOn_eq ⟨y, mem_univ _, hy⟩).trans hy.symm)
    simp only [Function.comp_apply, hinv, hyb]

/-! ### A Lagrangian section -/

include hΦσ in
/-- **Action–angle coordinates give a Lagrangian section.** For action–angle coordinates `Φ` with
actions `a ∘ π`, injective on every fibre of `π`, the zero angles `θ = 0` define a smooth section
`s` of `π`, `Φ(s(b)) = κ(0, a(b))`, and `s^* σ = 0` because `κ(0, ·)` pulls the canonical form back
to zero. -/
theorem exists_lagrangian_section_of_actionAngle (hΦi : ∀ b, InjOn Φ (π ⁻¹' {b})) :
    ∃ (s : B → M) (hsm : ContMDiff J I ∞ s),
      (∀ b, π (s b) = b ∧ Φ (s b) = actionAngleCover p ((0 : ι → ℝ), a b)) ∧
      SmoothForm.mpullback s hsm σ = 0 := by
  have ha := hL.isSubmersion.contMDiff_of_actionAngle p hΦa hsurj hΦ.contMDiff
  obtain ⟨Ψ, hΨ⟩ := hL.exists_diffeomorph_prod_of_actionAngle p hΦ hΦa hsurj hc hΦi
  -- The section of zero angles is `s(b) = Ψ⁻¹(b, 0)`, smooth since `Ψ` is a diffeomorphism.
  set s : B → M := fun b ↦ Ψ.symm (b, 0)
  have hsm : ContMDiff J I ∞ s := Ψ.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hΨs (b : B) : π (s b) = b ∧ (Φ (s b)).proj = 0 := by
    have hb := hΨ (s b)
    rw [Diffeomorph.apply_symm_apply] at hb
    exact ⟨(congrArg Prod.fst hb).symm, (congrArg Prod.snd hb).symm⟩
  -- The covector `Φ(s(b))` has zero angles and actions `a(b)`.
  have hΦs (b : B) : Φ (s b) = actionAngleCover p ((0 : ι → ℝ), a b) := by
    refine ext_torusActions p ?_ (by rw [hΦa, (hΨs b).1, torusActions_actionAngleCover])
    rw [(hΨs b).2, proj_actionAngleCover]
    funext
    simp
  refine ⟨s, hsm, fun b ↦ ⟨(hΨs b).1, hΦs b⟩, ?_⟩
  -- `Φ ∘ s = κ(0, a(·))`, so `s^* σ` is the pullback of `ω` along the zero angles.
  rw [← hΦσ, SmoothForm.mpullback_mpullback_of_comp_eq hsm hΦ.contMDiff
    (contMDiff_const.prodMk_space ha) (contMDiff_actionAngleCover p) (funext hΦs),
    SmoothForm.mpullback_mpullback]
  exact mpullback_actionAngleCover_zero_comp_symplecticForm p ha

end IsLagrangianFibration

end TauCeti.SmoothTwoForm.IsNondegenerate
