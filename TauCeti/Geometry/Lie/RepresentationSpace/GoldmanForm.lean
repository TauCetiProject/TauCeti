/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan.PolyakovWiegmann
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup.CupPairing

/-!
# Goldman's two-form of a family of representations of a surface group

Let `π = ⟨a₁, b₁, …, a_g, b_g | [a₁, b₁] ⋯ [a_g, b_g]⟩`, with `[a, b] = a⁻¹ b⁻¹ a b`, be the
fundamental group of the closed orientable surface of genus `g`, let `G` be a Lie group with Lie
algebra `𝔤`, and let `B` be a symmetric `Ad`-invariant bilinear form on `𝔤`. Let `f : M → Hom(π, G)`
be a family of representations parametrized by a manifold `M` and smooth in the sense that
`x ↦ f x γ` is smooth for every `γ ∈ π`. This file attaches to `f` a closed two-form on `M`
(`TauCeti.Lie.goldmanForm`), which at a point `x` is the cup product pairing on
`Z¹(π; 𝔤_Ad (f x))`.

For `γ`, `δ ∈ π` let `P(γ, δ) = B(ev_γ^* θ ∧ ev_δ^* θ_R)` be the Polyakov–Wiegmann two-form
(`TauCeti.Lie.polyakovWiegmannForm`) of the evaluations of `f` at `γ` and `δ`. Evaluating `P` on the
fundamental class of the surface, in the form of the bar two-chain of the presentation used for
`Representation.orientableCupPairing`, gives

`Ω = ½ ∑ᵢ (P(p₂, aᵢ) - P(p₁, aᵢ) + P(p₃, bᵢ) - P(p₂, bᵢ))`,

with `p₁ = q aᵢ⁻¹`, `p₂ = q aᵢ⁻¹ bᵢ⁻¹`, `p₃ = q aᵢ⁻¹ bᵢ⁻¹ aᵢ` and `q` the product of the first
`i - 1` handles.

* **`Ω` is closed** (`TauCeti.Lie.isClosed_goldmanForm`). For the Cartan three-form `χ` of `B`, the
  Polyakov–Wiegmann formula is `d P(γ, δ) = χ(γ) + χ(δ) - χ(γ δ)` with `χ(γ) = ev_γ^* χ`. In the sum
  over one handle only `χ(q) - χ(q [aᵢ, bᵢ])` survives, so `2 dΩ` telescopes to `χ(1) - χ(r)`. Both
  terms agree, as the relator `r` is trivial in `π`.
* **`Ω` is the cup product** (`TauCeti.Lie.goldmanForm_apply`). A tangent vector `v` at `x` gives
  the one-cocycle `c_v(γ) = d(ev_γ)(v) · f x γ⁻¹` with values in `𝔤_Ad (f x)`. Since
  `P(γ, δ)(v, w)` is the antisymmetrization in `v` and `w` of `B(c_v γ, Ad(f x γ) c_w δ)`, which is
  the cup product of `c_v` and `c_w` on the bar chain `[γ | δ]`, the value `Ω(v, w)` is the cup
  product pairing of `c_v` and `c_w`.

The form is natural in `M` (`TauCeti.Lie.mpullback_goldmanForm`) and does not change when the family
is conjugated by an element of `G` (`TauCeti.Lie.goldmanForm_conjAct_smul`).

## Main definitions

* `TauCeti.Lie.goldmanForm B hf`: the two-form of a smooth family `f` of representations.

## Main results

* `TauCeti.Lie.isClosed_goldmanForm`: the form is closed.
* `TauCeti.Lie.goldmanForm_apply`: its value is the cup product pairing
  `Representation.orientableCocyclesPairing` of cocycles.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225.
* Y. Karshon, *An algebraic proof for the symplectic structure of moduli space*, Proceedings of the
  American Mathematical Society 116 (1992), 591–605.
* A. Weinstein, *The symplectic structure on moduli space*, in The Floer Memorial Volume, Progress
  in Mathematics 133, Birkhäuser, 1995, 627–635.
-/

public section

noncomputable section

open TauCeti.SurfaceGroup
open FreeGroup (of)
open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 1 M]
  {g : ℕ} {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {f : M → SurfaceGroup.Orientable g 0 →* G}

variable (B) in
/-- The Polyakov–Wiegmann two-form of the evaluations of a family of representations at two elements
of `S⁺(g, 0)`. -/
private def evalForm (hf : ∀ γ, ContMDiff IM I ∞ fun x ↦ f x γ)
    (γ δ : SurfaceGroup.Orientable g 0) : SmoothForm IM M ℝ 2 :=
  polyakovWiegmannForm B (hf γ) (hf δ)

variable (B) in
/-- **Goldman's two-form** of a family `f` of representations of the closed surface group
`S⁺(g, 0)` in a Lie group `G`, parametrized by a manifold `M`, whose evaluations `x ↦ f x γ` are
smooth, for a bilinear form `B` on the Lie algebra of `G`. It is half the evaluation of the
Polyakov–Wiegmann two-forms `P(γ, δ) = B(ev_γ^* θ ∧ ev_δ^* θ_R)` on the fundamental class of the
surface (`TauCeti.Lie.goldmanForm_def`). For `B` symmetric and `Ad`-invariant it is the cup product
pairing of one-cocycles (`TauCeti.Lie.goldmanForm_apply`). It depends on the presentation of
`S⁺(g, 0)` through the orientation of the surface. -/
def goldmanForm (hf : ∀ γ, ContMDiff IM I ∞ fun x ↦ f x γ) : SmoothForm IM M ℝ 2 :=
  (2 : ℝ)⁻¹ • ∑ i : Fin g,
    let q := PresentedGroup.mk {orientableRelator g 0} (orientableHandlePrefix g i)
    let a := SurfaceGroup.Orientable.a g 0 i
    let b := SurfaceGroup.Orientable.b g 0 i
    (evalForm B hf (q * a⁻¹ * b⁻¹) a - evalForm B hf (q * a⁻¹) a +
      (evalForm B hf (q * a⁻¹ * b⁻¹ * a) b - evalForm B hf (q * a⁻¹ * b⁻¹) b))

/-- The defining formula of Goldman's two-form, with `q` the product of the handles before the
`i`-th one. -/
theorem goldmanForm_def (hf : ∀ γ, ContMDiff IM I ∞ fun x ↦ f x γ) :
    goldmanForm B hf = (2 : ℝ)⁻¹ • ∑ i : Fin g,
      let q := PresentedGroup.mk {orientableRelator g 0} (orientableHandlePrefix g i)
      let a := SurfaceGroup.Orientable.a g 0 i
      let b := SurfaceGroup.Orientable.b g 0 i
      (polyakovWiegmannForm B (hf (q * a⁻¹ * b⁻¹)) (hf a) -
          polyakovWiegmannForm B (hf (q * a⁻¹)) (hf a) +
        (polyakovWiegmannForm B (hf (q * a⁻¹ * b⁻¹ * a)) (hf b) -
          polyakovWiegmannForm B (hf (q * a⁻¹ * b⁻¹)) (hf b))) :=
  (rfl)

/-- **Naturality of Goldman's two-form**: the pullback along `φ : N → M` of the two-form of a family
`f` is the two-form of `f ∘ φ`. -/
theorem mpullback_goldmanForm {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
    (hf : ∀ γ, ContMDiff IM I ∞ fun x ↦ f x γ) {φ : N → M} (hφ : ContMDiff IN IM ∞ φ) :
    SmoothForm.mpullback φ hφ (goldmanForm B hf) =
      goldmanForm B (f := f ∘ φ) fun γ ↦ (hf γ).comp hφ := by
  have h (γ δ : SurfaceGroup.Orientable g 0) :
      SmoothForm.mpullback φ hφ (evalForm B hf γ δ) =
        evalForm B (f := f ∘ φ) (fun γ ↦ (hf γ).comp hφ) γ δ :=
    mpullback_polyakovWiegmannForm _ _ hφ
  simp only [goldmanForm, map_smul, map_sum, map_add, map_sub, h]

/-- **Goldman's two-form is conjugation invariant**: conjugating every representation of the family
by one element of `G` does not change it. -/
theorem goldmanForm_conjAct_smul
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hf : ∀ γ, ContMDiff IM I ∞ fun x ↦ f x γ) (k : ConjAct G)
    (hf' : ∀ γ, ContMDiff IM I ∞ fun x ↦ (k • f x) γ) :
    goldmanForm B (f := fun x ↦ k • f x) hf' = goldmanForm B hf := by
  have h (γ δ : SurfaceGroup.Orientable g 0) :
      evalForm B (f := fun x ↦ k • f x) hf' γ δ = evalForm B hf γ δ :=
    polyakovWiegmannForm_conj hB (hf _) (hf _) (ConjAct.ofConjAct k) _ _
  simp only [goldmanForm, h]

/-- **Goldman's two-form is closed**, for a symmetric `Ad`-invariant form `B`. -/
theorem isClosed_goldmanForm [IsManifold IM 2 M]
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B) (hBs : B.IsSymm)
    (hf : ∀ γ, ContMDiff IM I ∞ fun x ↦ f x γ) : (goldmanForm B hf).IsClosed := by
  let χ (γ : SurfaceGroup.Orientable g 0) : SmoothForm IM M ℝ 3 :=
    SmoothForm.mpullback _ (hf γ) (cartanThreeForm B hB)
  have hd (γ δ : SurfaceGroup.Orientable g 0) :
      mextDerivₗ IM 2 (evalForm B hf γ δ) = χ γ + χ δ - χ (γ * δ) := by
    refine (mextDerivₗ_polyakovWiegmannForm hB hBs _ _).trans (congrArg (χ γ + χ δ - ·) ?_)
    exact SmoothForm.mpullback_congr _ _ (funext fun y ↦ (map_mul (f y) γ δ).symm) _
  -- The increments of `χ` across the handles cancel, since the relator is trivial in `S⁺(g, 0)`.
  have hsum :=
    sum_orientableHandlePrefix_sub fun w ↦ χ (PresentedGroup.mk {orientableRelator g 0} w)
  rw [PresentedGroup.one_of_mem (Set.mem_singleton _), map_one, sub_self] at hsum
  simp only [map_mul, map_inv] at hsum
  have h : mextDerivₗ IM 2 (goldmanForm B hf) = (2 : ℝ)⁻¹ • -0 := by
    rw [goldmanForm, map_smul, map_sum, ← hsum, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [map_add, map_sub, hd, inv_mul_cancel_right]
    rw [SurfaceGroup.Orientable.a_def, SurfaceGroup.Orientable.b_def]
    simp only [PresentedGroup.of]
    abel
  rw [neg_zero, smul_zero] at h
  rwa [SmoothForm.isClosed_def, ← mextDerivₗ_apply, ZeroMemClass.coe_eq_zero]

end Form

/-! ### The value as a cup product -/

section CupProduct

-- The cup product pairing is defined for a group and coefficients in `Type`.
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 1 M]
  {g : ℕ} {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {f : M → SurfaceGroup.Orientable g 0 →* G}

/-- **Goldman's two-form is the cup product pairing.** Let `c` and `c'` be the one-cocycles
`γ ↦ d(ev_γ)(v) · f x γ⁻¹` and `γ ↦ d(ev_γ)(w) · f x γ⁻¹` of two tangent vectors `v`, `w` at `x`.
Then the value at `(v, w)` of the two-form of the family `f` is the cup product of `c` and `c'`,
paired through `B` and evaluated on the fundamental class of the surface. -/
theorem goldmanForm_apply (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hBs : B.IsSymm) (hf : ∀ γ, ContMDiff IM I ∞ fun x ↦ f x γ) (x : M) (v w : TangentSpace IM x)
    (c c' : groupCohomology.cocycles₁ (Rep.of ((adjointRepresentation ℝ I G).comp (f x))))
    (hc : ∀ γ, c γ = (mulRightInvariantVectorFieldEquiv I (f x γ)).symm
      (mfderiv IM I (fun y ↦ f y γ) x v))
    (hc' : ∀ γ, c' γ = (mulRightInvariantVectorFieldEquiv I (f x γ)).symm
      (mfderiv IM I (fun y ↦ f y γ) x w)) :
    (goldmanForm B hf).val x ![v, w] =
      _root_.Representation.orientableCocyclesPairing
        ((adjointRepresentation ℝ I G).comp (f x)) B c c' := by
  let ρ : _root_.Representation ℝ (SurfaceGroup.Orientable g 0) (GroupLieAlgebra I G) :=
    (adjointRepresentation ℝ I G).comp (f x)
  let Ω := _root_.Representation.orientableCocyclesPairing ρ B
  have heval (γ δ : SurfaceGroup.Orientable g 0) : (evalForm B hf γ δ).val x ![v, w] =
      B (c γ) (ρ γ (c' δ)) - B (c' γ) (ρ γ (c δ)) := by
    simp only [hc, hc', ρ, MonoidHom.comp_apply, adjointRepresentation_apply]
    exact polyakovWiegmannForm_apply_eq_mulRightInvariantVectorFieldEquiv_symm hB _ _ x v w
  have hsymm : Ω c' c = -Ω c c' := by
    have hflip : B.flip = B := LinearMap.BilinForm.isSymm_iff_flip.1 hBs
    refine (_root_.Representation.orientableCocyclesPairing_swap (hB.comp (f x)) c c').trans ?_
    rw [hflip]
  have h2 : 2 * (goldmanForm B hf).val x ![v, w] = Ω c c' - Ω c' c := by
    simp only [Ω, goldmanForm, _root_.Representation.orientableCocyclesPairing_apply,
      _root_.Representation.orientableCupPairing_apply,
      _root_.Representation.foxMap_cocyclesEvalOf, _root_.Representation.cocyclesEvalOf_apply]
    rw [← Finset.sum_sub_distrib]
    simp only [Submodule.coe_smul, Submodule.coe_sum, Submodule.coe_add, Submodule.coe_sub,
      Pi.smul_apply, Finset.sum_apply, Pi.add_apply, Pi.sub_apply, _root_.smul_apply,
      _root_.sum_apply, _root_.add_apply, _root_.sub_apply, heval, smul_eq_mul]
    rw [mul_inv_cancel_left₀ two_ne_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [SurfaceGroup.Orientable.a_def, SurfaceGroup.Orientable.b_def, PresentedGroup.of,
      map_mul, map_inv, MonoidHom.comp_apply]
    ring
  change _ = Ω c c'
  linarith

end CupProduct

end TauCeti.Lie
