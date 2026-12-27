/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.Operator
public import TauCeti.Topology.VectorBundle.FiberCast
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.Comp
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback

/-!
# The action of a deck group on a pulled-back bundle and its Cauchy–Riemann operators

Let a group `Γ` act on a manifold `M`, and let `φ : M → N` be invariant, `φ (g • x) = φ x`; for
instance `Γ` is a group of deck transformations of a branched cover `φ`. Let `V` be a bundle over
`N`, and let `W` be a bundle over `M` with isomorphisms `Ψ x : W x ≃ V (φ x)` onto the pullback
`φ*V`. The case `W = φ*V` is `Ψ x = 1`; for a multiple cover `u = v ∘ φ` of a pseudoholomorphic
curve, `W` is the generalized normal bundle of `u` and `V` that of `v`. The fibres of `W` over
`g⁻¹ • x` and `x` are both `V (φ x)`, so `Γ` acts on sections of `W` by `η ↦ η ∘ g⁻¹`
(`TauCeti.deckSectionRepresentation`) and on `W`-valued one-forms by `θ ↦ θ ∘ d(g⁻¹)`
(`TauCeti.deckFormRepresentation`). The fibres are identified by
`TauCeti.deckFiberEquiv : W (g⁻¹ • x) ≃ W x`.

If `Γ` acts by pseudoholomorphic maps, `φ` is pseudoholomorphic, and `D'` is an operator on `W`
which corresponds under `Ψ` to the pullback `φ*D` of a real Cauchy–Riemann operator `D` on `V`, then
`D'` commutes with the two actions, on every section differentiable at the point
(`TauCeti.apply_deckSectionRepresentation_of_eq_cauchyRiemannOperatorPullback`).

The sections pulled back from `V` are invariant (`TauCeti.deckSectionRepresentation_symm_comp`).
Conversely, when `Γ` is transitive on the fibres of `φ`, every invariant section is pulled back from
a section of `V`
(`TauCeti.exists_forall_eq_symm_of_deckSectionRepresentation_eq`).

## Main definitions

* `TauCeti.deckFiberEquiv`: the identification of the fibres of `W` over `g⁻¹ • x` and `x`.
* `TauCeti.deckSectionRepresentation`, `TauCeti.deckFormRepresentation`: the actions on sections and
  on one-forms.

## Main results

* `TauCeti.contMDiff_deckSectionRepresentation`, `TauCeti.contMDiff_deckFormRepresentation`,
  `TauCeti.mdifferentiableAt_deckSectionRepresentation`: the actions preserve smoothness.
* `TauCeti.isZeroOneForm_deckFormRepresentation`: the action preserves forms of type `(0,1)`.
* `TauCeti.apply_deckSectionRepresentation_of_eq_cauchyRiemannOperatorPullback`: equivariance.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §3 (numbering of arXiv:1609.09867v7).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E E' H H' M N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {V : N → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℂ (V y)] [∀ y, TopologicalSpace (V y)]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] [∀ x, TopologicalSpace (W x)]
  {Γ : Type*} [Group Γ] [MulAction Γ M]

/-! ### The fibre maps -/

section Fiber

variable {φ : M → N} (hφ : ∀ (g : Γ) (x : M), φ (g • x) = φ x) (Ψ : ∀ x, W x ≃L[ℂ] (φ *ᵖ V) x)

/-- The identification of the fibres over `g⁻¹ • x` and `x` of a bundle `W` isomorphic to the
pullback of `V` along an invariant map `φ`: both are identified with `V (φ x)`. -/
def deckFiberEquiv (g : Γ) (x : M) : W (g⁻¹ • x) ≃L[ℂ] W x :=
  (Ψ (g⁻¹ • x)).trans ((fiberCast (R := ℂ) (E := V) (hφ g⁻¹ x)).trans (Ψ x).symm)

/-- Read in `V`, the fibre map `TauCeti.deckFiberEquiv` is the identification of the fibres of `V`
over the equal points `φ (g⁻¹ • x)` and `φ x`. -/
@[simp]
theorem apply_deckFiberEquiv (g : Γ) (x : M) (w : W (g⁻¹ • x)) :
    Ψ x (deckFiberEquiv hφ Ψ g x w) = fiberCast (R := ℂ) (E := V) (hφ g⁻¹ x) (Ψ (g⁻¹ • x) w) :=
  (Ψ x).apply_symm_apply _

private theorem deckFiberEquiv_one (s : ∀ x, W x) (x : M) :
    deckFiberEquiv hφ Ψ 1 x (s ((1 : Γ)⁻¹ • x)) = s x := by
  apply (Ψ x).injective
  rw [apply_deckFiberEquiv]
  have hx : (1 : Γ)⁻¹ • x = x := by rw [inv_one, one_smul]
  exact fiberCast_apply_section_comp (E := V) (f := φ) hx _ fun x ↦ Ψ x (s x)

private theorem deckFiberEquiv_mul (g h : Γ) (s : ∀ x, W x) (x : M) :
    deckFiberEquiv hφ Ψ (g * h) x (s ((g * h)⁻¹ • x)) =
      deckFiberEquiv hφ Ψ g x (deckFiberEquiv hφ Ψ h (g⁻¹ • x) (s (h⁻¹ • g⁻¹ • x))) := by
  apply (Ψ x).injective
  rw [apply_deckFiberEquiv, apply_deckFiberEquiv, apply_deckFiberEquiv]
  have hx : (g * h)⁻¹ • x = h⁻¹ • g⁻¹ • x := by rw [mul_inv_rev, mul_smul]
  -- Both sides are the value at `h⁻¹ • g⁻¹ • x`, read in `V (φ x)`.
  have h₁ := fiberCast_apply_section_comp (R := ℂ) (E := V) (f := φ) hx (by rw [hx])
    fun x ↦ Ψ x (s x)
  refine Eq.trans ?_ (congrArg (fiberCast (R := ℂ) (E := V) (hφ g⁻¹ x))
    (congrArg (fiberCast (R := ℂ) (E := V) (hφ h⁻¹ (g⁻¹ • x))) h₁))
  exact ((DFunLike.congr_fun (fiberCast_trans _ _) _).trans
    (DFunLike.congr_fun (fiberCast_trans _ _) _)).symm

end Fiber

/-! ### The action on sections -/

section Section

variable [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  {φ : M → N} (hφ : ∀ (g : Γ) (x : M), φ (g • x) = φ x) (Ψ : ∀ x, W x ≃L[ℂ] (φ *ᵖ V) x)

/-- **The deck action on sections**: the action `η ↦ η ∘ g⁻¹` of `Γ` on the sections of a bundle
`W` isomorphic to the pullback of `V` along an invariant map `φ`, with the fibres over `g⁻¹ • x` and
`x` identified by `TauCeti.deckFiberEquiv`. It is by complex linear maps, and is recorded as a
representation over `ℝ` because Cauchy–Riemann operators are only real linear. -/
def deckSectionRepresentation : Representation ℝ Γ (∀ x, W x) where
  toFun g :=
    { toFun := fun s x ↦ deckFiberEquiv hφ Ψ g x (s (g⁻¹ • x))
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun c _ ↦ funext fun x ↦
        ((deckFiberEquiv hφ Ψ g x : W (g⁻¹ • x) →L[ℂ] W x).restrictScalars ℝ).map_smul c _ }
  map_one' := LinearMap.ext fun s ↦ funext fun x ↦ deckFiberEquiv_one hφ Ψ s x
  map_mul' g h := LinearMap.ext fun s ↦ funext fun x ↦ deckFiberEquiv_mul hφ Ψ g h s x

@[simp]
theorem deckSectionRepresentation_apply (g : Γ) (s : ∀ x, W x) (x : M) :
    deckSectionRepresentation hφ Ψ g s x = deckFiberEquiv hφ Ψ g x (s (g⁻¹ • x)) :=
  (rfl)

/-- The deck action is linear over the functions on `M`, which `g` moves to `f ∘ g⁻¹`. -/
theorem deckSectionRepresentation_smul (g : Γ) (f : M → ℝ) (s : ∀ x, W x) :
    deckSectionRepresentation hφ Ψ g (f • s) =
      (fun x ↦ f (g⁻¹ • x)) • deckSectionRepresentation hφ Ψ g s := by
  funext x
  exact ((deckFiberEquiv hφ Ψ g x : W (g⁻¹ • x) →L[ℂ] W x).restrictScalars ℝ).map_smul _ _

/-- **Sections pulled back from the base are invariant** under the deck action. -/
theorem deckSectionRepresentation_symm_comp (g : Γ) (t : ∀ y, V y) :
    deckSectionRepresentation hφ Ψ g (fun x ↦ (Ψ x).symm (t (φ x))) =
      fun x ↦ (Ψ x).symm (t (φ x)) := by
  funext x
  apply (Ψ x).injective
  rw [deckSectionRepresentation_apply, apply_deckFiberEquiv]
  exact ((congrArg (fiberCast (R := ℂ) (E := V) (hφ g⁻¹ x))
    ((Ψ (g⁻¹ • x)).apply_symm_apply _)).trans (fiberCast_apply_section (hφ g⁻¹ x) t)).trans
      ((Ψ x).apply_symm_apply _).symm

/-- **Invariant sections descend.** If `Γ` is transitive on the fibres of `φ`, a section of `W`
fixed by the deck action is pulled back from a section of `V`. -/
theorem exists_forall_eq_symm_of_deckSectionRepresentation_eq
    (hΓ : ∀ x y, φ x = φ y → ∃ g : Γ, g • x = y) {s : ∀ x, W x}
    (h : ∀ g : Γ, deckSectionRepresentation hφ Ψ g s = s) :
    ∃ t : ∀ y, V y, ∀ x, s x = (Ψ x).symm (t (φ x)) := by
  classical
  refine ⟨fun y ↦ if hy : ∃ x, φ x = y then
    fiberCast (R := ℂ) (E := V) hy.choose_spec (Ψ hy.choose (s hy.choose)) else 0, fun x ↦ ?_⟩
  have hy : ∃ x', φ x' = φ x := ⟨x, rfl⟩
  obtain ⟨g, hg⟩ := hΓ hy.choose x hy.choose_spec
  have hx : g⁻¹ • x = hy.choose := inv_smul_eq_iff.2 hg.symm
  have hsx := congrArg (Ψ x) (congrFun (h g) x)
  rw [deckSectionRepresentation_apply, apply_deckFiberEquiv] at hsx
  -- The values of `s` at the equal points `g⁻¹ • x` and `hy.choose` agree in `V (φ x)`.
  have hc := fiberCast_apply_section_comp (R := ℂ) (E := V) (f := φ) hx (by rw [hx])
    fun x ↦ Ψ x (s x)
  refine (Ψ x).injective (hsx.symm.trans (Eq.trans ?_ ((Ψ x).apply_symm_apply _).symm))
  beta_reduce
  rw [dite_eq_left hy, ← hc]
  exact (DFunLike.congr_fun (fiberCast_trans _ _) _).symm

end Section

/-! ### The action on one-forms -/

variable [TopologicalSpace M] [ChartedSpace H M]

section Form

variable [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)]
  {φ : M → N} (hφ : ∀ (g : Γ) (x : M), φ (g • x) = φ x) (Ψ : ∀ x, W x ≃L[ℂ] (φ *ᵖ V) x)

variable (I) in
/-- **The deck action on one-forms**: the action `θ ↦ θ ∘ d(g⁻¹)` of `Γ` on `W`-valued one-forms,
with the fibres over `g⁻¹ • x` and `x` identified by `TauCeti.deckFiberEquiv`. -/
def deckFormRepresentation [ContMDiffConstSMul I ∞ Γ M] :
    Representation ℝ Γ (∀ x, TangentSpace I x →L[ℝ] W x) where
  toFun g :=
    { toFun := fun θ x ↦ ((deckFiberEquiv hφ Ψ g x : W (g⁻¹ • x) →L[ℂ] W x).restrictScalars ℝ) ∘L
        (θ (g⁻¹ • x)) ∘L (mfderiv I I (fun y : M ↦ g⁻¹ • y) x)
      map_add' := fun _ _ ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦
        (deckFiberEquiv hφ Ψ g x).map_add _ _
      map_smul' := fun c _ ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦
        ((deckFiberEquiv hφ Ψ g x : W (g⁻¹ • x) →L[ℂ] W x).restrictScalars ℝ).map_smul c _ }
  map_one' := by
    refine LinearMap.ext fun θ ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
    -- The tangent spaces at `(1 : Γ)⁻¹ • x` and `x` are compared as the model space `E`:
    -- `TangentSpace I y` is `E` by definition, for every `y`.
    have hd : @Eq (E →L[ℝ] E) (mfderiv I I (fun y : M ↦ (1 : Γ)⁻¹ • y) x)
        (ContinuousLinearMap.id ℝ E) :=
      (mfderiv_congr (f' := id) (funext fun y ↦ by rw [inv_one, one_smul, id])).trans mfderiv_id
    -- Evaluate the form on the constant vector `v` of the model space, by the same unfolding.
    exact (congrArg (fun T : E →L[ℝ] E ↦
      deckFiberEquiv hφ Ψ 1 x (θ ((1 : Γ)⁻¹ • x) (T v))) hd).trans
        (deckFiberEquiv_one hφ Ψ (fun y ↦ θ y (v : E)) x)
  map_mul' g h := by
    refine LinearMap.ext fun θ ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
    have hd := ContMDiffConstSMul.mfderiv_const_smul_comp (I := I) (n := ∞) (by simp) h⁻¹ g⁻¹ x rfl
      (mul_inv_rev g h).symm v
    -- The vector `d((g * h)⁻¹) v`, tangent at `(g * h)⁻¹ • x`, is treated as a constant element of
    -- the model space `E`, on which `θ y` is evaluated for every `y`. This is allowed because
    -- `TangentSpace I y` is `E` by definition; the last step rewrites this element of `E`.
    refine (deckFiberEquiv_mul hφ Ψ g h
      (fun y ↦ θ y (mfderiv I I (fun y : M ↦ (g * h)⁻¹ • y) x v : E)) x).trans ?_
    exact congrArg (fun w : E ↦ deckFiberEquiv hφ Ψ g x
      (deckFiberEquiv hφ Ψ h (g⁻¹ • x) (θ (h⁻¹ • g⁻¹ • x) w))) hd.symm

variable [ContMDiffConstSMul I ∞ Γ M]

@[simp]
theorem deckFormRepresentation_apply (g : Γ) (θ : ∀ x, TangentSpace I x →L[ℝ] W x) (x : M)
    (v : TangentSpace I x) :
    deckFormRepresentation I hφ Ψ g θ x v =
      deckFiberEquiv hφ Ψ g x (θ (g⁻¹ • x) (mfderiv I I (fun y : M ↦ g⁻¹ • y) x v)) :=
  (rfl)

/-- The deck action on one-forms is linear over the functions on `M`, which `g` moves to
`f ∘ g⁻¹`. -/
theorem deckFormRepresentation_smul (g : Γ) (f : M → ℝ) (θ : ∀ x, TangentSpace I x →L[ℝ] W x) :
    deckFormRepresentation I hφ Ψ g (f • θ) =
      (fun x ↦ f (g⁻¹ • x)) • deckFormRepresentation I hφ Ψ g θ := by
  funext x
  ext v
  exact ((deckFiberEquiv hφ Ψ g x : W (g⁻¹ • x) →L[ℂ] W x).restrictScalars ℝ).map_smul _ _

/-- If `g⁻¹` acts pseudoholomorphically, the deck action of `g` preserves forms of type `(0,1)`. -/
theorem isZeroOneForm_deckFormRepresentation [IsManifold I ∞ M]
    {j : SmoothAlmostComplexStructure I M} {g : Γ}
    (hg : IsPseudoholomorphic j j fun x : M ↦ g⁻¹ • x)
    {θ : ∀ x, TangentSpace I x →L[ℝ] W x} {x : M} (hθ : j.IsZeroOneForm (θ (g⁻¹ • x))) :
    j.IsZeroOneForm (deckFormRepresentation I hφ Ψ g θ x) := by
  rw [SmoothAlmostComplexStructure.isZeroOneForm_iff] at hθ ⊢
  intro v
  rw [deckFormRepresentation_apply, deckFormRepresentation_apply,
    (hg.isPseudoholomorphicAt x).mfderiv_apply_commute, hθ, map_neg, map_smul]

end Form

/-! ### Smoothness and equivariance -/

variable [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [∀ y, Module ℝ (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [∀ y, IsScalarTower ℝ ℂ (V y)] [VectorBundle ℝ F V]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [∀ x, Module ℝ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [VectorBundle ℝ F W]
  [ContMDiffConstSMul I ∞ Γ M] {φ : C^∞⟮I, M; J, N⟯}
  (hφ : ∀ (g : Γ) (x : M), φ (g • x) = φ x) {Ψ : ∀ x, W x ≃L[ℂ] ((φ : M → N) *ᵖ V) x}
  (hΨ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞ fun x ↦
    TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] ((φ : M → N) *ᵖ V) x) x
      ((Ψ x).restrictScalars' ℝ : W x →L[ℝ] ((φ : M → N) *ᵖ V) x))

include hΨ

omit [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
/-- The deck action takes smooth sections to smooth sections. -/
theorem contMDiff_deckSectionRepresentation [CompleteSpace F] {n : ℕ∞ω} (hn : n ≤ ∞) (g : Γ)
    {s : ∀ x, W x} (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) n fun x ↦ TotalSpace.mk' F x (s x)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) n fun x ↦
      TotalSpace.mk' F x (deckSectionRepresentation hφ Ψ g s x) := by
  -- Read in `V` along `φ`, the moved section is the original one composed with `g⁻¹`.
  have h₁ : ContMDiff I (I.prod 𝓘(ℝ, F)) n fun x ↦
      TotalSpace.mk' F (E := (φ : M → N) *ᵖ V) x (Ψ x (s x)) := by
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_restrictScalars'] using
      (hΨ.of_le hn).clm_bundle_apply hs
  have h₂ := ((Pullback.contMDiff_mk_iff φ (φ.contMDiff.of_le hn)).1 h₁).comp
    ((contMDiff_const_smul (I := I) (n := ∞) g⁻¹).of_le hn)
  have h₃ : ContMDiff I (I.prod 𝓘(ℝ, F)) n fun x ↦
      TotalSpace.mk' F (E := (φ : M → N) *ᵖ V) x
        (Ψ x (deckSectionRepresentation hφ Ψ g s x)) := by
    refine (Pullback.contMDiff_mk_iff φ (φ.contMDiff.of_le hn)).2 (h₂.congr fun x ↦ ?_)
    rw [deckSectionRepresentation_apply, apply_deckFiberEquiv]
    exact mk_fiberCast (R := ℂ) (E := V) (hφ g⁻¹ x) _
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_restrictScalars'_symm,
    ContinuousLinearEquiv.symm_apply_apply] using
      (hΨ.of_le hn).clm_bundle_equiv_symm.clm_bundle_apply h₃

omit [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
/-- The deck action takes smooth one-forms to smooth one-forms. -/
theorem contMDiff_deckFormRepresentation [CompleteSpace F] [T2Space M] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F W I] (g : Γ)
    {θ : ∀ x, TangentSpace I x →L[ℝ] W x}
    (hθ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞ fun x ↦ TotalSpace.mk' (E →L[ℝ] F) x (θ x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞ fun x ↦
      TotalSpace.mk' (E →L[ℝ] F) x (deckFormRepresentation I hφ Ψ g θ x) := by
  refine (Manifold.contMDiff_hom_iff _).2 fun X hX ↦ ?_
  -- On a vector field `X`, the moved form is the moved section `θ Y`, for `Y` the image of `X`
  -- under `g⁻¹`. The value of `Y` at `y` is a tangent vector at `g⁻¹ • g • y`; it is read as one at
  -- the equal point `y` through the model space, since `TangentSpace I _` is `E` by definition.
  let Y (y : M) : TangentSpace I y :=
    (mfderiv I I (fun z : M ↦ g⁻¹ • z) (g • y) (X (g • y)) : E)
  have hY : ContMDiff I I.tangent ∞ fun y ↦ (⟨y, Y y⟩ : TangentBundle I M) := by
    have hg (g : Γ) : ContMDiff I I ∞ fun y : M ↦ g • y := contMDiff_const_smul g
    refine (((hg g⁻¹).contMDiff_tangentMap (by simp)).comp (hX.comp (hg g))).congr fun y ↦ ?_
    -- The base points are equal, and the vectors are the same element of `E`: the two tangent
    -- spaces, at equal but not syntactically equal points, both unfold to `E`.
    exact TotalSpace.ext (inv_smul_smul g y).symm HEq.rfl
  refine (contMDiff_deckSectionRepresentation hφ hΨ le_rfl g (hθ.clm_bundle_apply hY)).congr
    fun x ↦ congrArg (TotalSpace.mk' F x) ?_
  rw [deckFormRepresentation_apply, deckSectionRepresentation_apply]
  -- Again the tangent vectors at `g⁻¹ • x` and `g⁻¹ • g • g⁻¹ • x` are compared in `E`.
  exact congrArg (fun w : E ↦ deckFiberEquiv hφ Ψ g x (θ (g⁻¹ • x) w))
    (congrArg (fun z ↦ (mfderiv I I (fun z : M ↦ g⁻¹ • z) z (X z) : E)) (smul_inv_smul g x)).symm

omit [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
/-- If `s` is differentiable at `g⁻¹ • x`, its image under the deck action of `g` is differentiable
at `x`. -/
theorem mdifferentiableAt_deckSectionRepresentation [CompleteSpace F] (g : Γ) {s : ∀ x, W x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) (g⁻¹ • x)) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F x (deckSectionRepresentation hφ Ψ g s x)) x := by
  have h₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ V) x (Ψ x (s x))) (g⁻¹ • x) := by
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_restrictScalars'] using
      ((hΨ (g⁻¹ • x)).mdifferentiableAt (by simp)).clm_bundle_apply hs
  have h₂ : MDifferentiableAt I (J.prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F (φ x) (Ψ x (s x))) (g⁻¹ • x) :=
    (Pullback.mdifferentiableAt_lift φ (φ.contMDiff.mdifferentiableAt (by simp))).comp _ h₁
  have h₃ := h₂.comp x
    (((contMDiff_const_smul (I := I) (n := ∞) g⁻¹) x).mdifferentiableAt (by simp))
  refine (funext fun y ↦ congrArg (TotalSpace.mk' F y) ((Ψ y).symm_apply_apply _).symm) ▸
    hΨ.mdifferentiableAt_clm_bundle_symm_apply (by simp)
      (σ := fun y ↦ Ψ y (deckSectionRepresentation hφ Ψ g s y))
      (Manifold.mdifferentiableAt_pullback_of_mdifferentiableAt φ (h₃.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ ?_)))
  dsimp only [Function.comp_apply]
  rw [deckSectionRepresentation_apply, apply_deckFiberEquiv]
  exact mk_fiberCast (R := ℂ) (E := V) (hφ g⁻¹ y) _

/-- **Cauchy–Riemann operators pulled back along an invariant map commute with the deck action.**
Let `Γ` act on `M` by pseudoholomorphic maps, let `φ : M → N` be pseudoholomorphic and invariant,
and let `D'` be an operator on `W ≅ φ*V` which corresponds to the pullback `φ*D` of a real
Cauchy–Riemann operator `D` on `V`. Then `D' (g η) = g (D' η)` at `x`, for the actions
`g η = η ∘ g⁻¹` on sections and `g θ = θ ∘ d(g⁻¹)` on forms and every section `η` differentiable at
`g⁻¹ • x`. -/
theorem apply_deckSectionRepresentation_of_eq_cauchyRiemannOperatorPullback
    [IsManifold I ∞ M] [∀ y, ContinuousSMul ℂ (V y)] [ContMDiffVectorBundle ∞ F V J]
    {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure J N}
    {D : (Π y : N, V y) → Π y : N, TangentSpace J y →L[ℝ] V y}
    (hD : IsRealCauchyRiemannOperator F j' D) (hφj : IsPseudoholomorphic j j' φ)
    {D' : (Π x : M, W x) → Π x : M, TangentSpace I x →L[ℝ] W x}
    (hD' : ∀ (s : Π x, W x) (x : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) x →
        ∀ v : TangentSpace I x, Ψ x (D' s x v) =
          cauchyRiemannOperatorPullback F j φ D (fun y ↦ Ψ y (s y)) x v)
    {g : Γ} (hg : IsPseudoholomorphic j j fun x : M ↦ g⁻¹ • x) {s : ∀ x, W x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) (g⁻¹ • x)) :
    D' (deckSectionRepresentation hφ Ψ g s) x = deckFormRepresentation I hφ Ψ g (D' s) x := by
  have := FiniteDimensional.completeSpace ℝ F
  ext v
  apply (Ψ x).injective
  rw [hD' _ x (mdifferentiableAt_deckSectionRepresentation hφ hΨ g hs),
    deckFormRepresentation_apply, apply_deckFiberEquiv, hD' s _ hs]
  have hΨs : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ V) x (Ψ x (s x))) (g⁻¹ • x) := by
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_restrictScalars'] using
      ((hΨ (g⁻¹ • x)).mdifferentiableAt (by simp)).clm_bundle_apply hs
  let a : C^∞⟮I, M; I, M⟯ := ⟨fun x ↦ g⁻¹ • x, contMDiff_const_smul g⁻¹⟩
  refine Eq.trans ?_ (hD.cauchyRiemannOperatorPullback_fiberCast_apply (a := a) (φ' := φ) hφj hg
    (hφ g⁻¹) hΨs v)
  exact congrArg (fun t : Π y, ((φ : M → N) *ᵖ V) y ↦
    cauchyRiemannOperatorPullback F j φ D t x v)
    (funext fun y ↦ apply_deckFiberEquiv hφ Ψ g y (s (g⁻¹ • y)))

end TauCeti
