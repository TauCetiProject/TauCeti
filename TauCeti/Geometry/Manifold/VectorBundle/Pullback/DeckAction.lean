/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Diffeomorph
public import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
public import TauCeti.Topology.VectorBundle.FiberCast
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback

/-!
# The action of a deck group on the sections and one-forms of a pulled-back bundle

Let a group `Γ` act on a manifold `M`, and let `φ : M → N` be invariant, `φ (g • x) = φ x`; for
instance `Γ` is a group of deck transformations of a branched cover `φ`. Let `V` be a vector bundle
over `N`, and let `W` be a bundle over `M` with isomorphisms `Ψ x : W x ≃ V (φ x)` onto the
pullback `φ*V`. The case `W = φ*V` is `Ψ x = 1`. The fibres of `W` over `g⁻¹ • x` and `x` are both
identified with `V (φ x)`, so `Γ` acts on sections of `W` by `η ↦ η ∘ g⁻¹`
(`TauCeti.deckSectionRepresentation`) and on `W`-valued one-forms by `θ ↦ θ ∘ d(g⁻¹)`
(`TauCeti.deckFormRepresentation`). The fibres are identified by
`TauCeti.deckFiberEquiv : W (g⁻¹ • x) ≃ W x`.

The fibre maps and the action on sections are linear over any semiring (commutative for the action)
over which the isomorphisms `Ψ x` are, and the action on one-forms is over any nontrivially normed
field `𝕜`. To let `Γ` act on the real-linear one-forms with values in complex bundles, as for real
Cauchy–Riemann operators, use the isomorphisms `(Ψ x).restrictScalars' ℝ`; the fibre maps stay
complex linear by `TauCeti.deckFiberEquiv_restrictScalars'`.

For the regularity statements `V` and `W` are vector bundles over `𝕜` with the same complete model
fibre, and `φ`, `Ψ` and the action of `Γ` have the regularity stated in each of them. The regularity
of one-forms also needs `𝕜` to be complete and `M` to be a `C¹` manifold with finite-dimensional
model space.

The sections pulled back from `V` are invariant (`TauCeti.deckSectionRepresentation_symm_comp`).
Conversely, when `Γ` is transitive on the fibres of `φ`, every invariant section is pulled back from
a section of `V`
(`TauCeti.exists_forall_eq_symm_of_deckSectionRepresentation_eq`).

## Main definitions

* `TauCeti.deckFiberEquiv`: the identification of the fibres of `W` over `g⁻¹ • x` and `x`.
* `TauCeti.deckSectionRepresentation`, `TauCeti.deckFormRepresentation`: the actions on sections and
  on one-forms.

## Main results

* `TauCeti.contMDiffAt_deckFiberEquiv`: the fibre maps preserve families of vectors which are `Cⁿ`
  at a point.
* `TauCeti.contMDiffAt_deckSectionRepresentation`, `TauCeti.contMDiffAt_deckFormRepresentation`,
  `TauCeti.mdifferentiableAt_deckSectionRepresentation`: when the action and `φ` are `Cⁿ`, and `Ψ`
  is `Cⁿ` at `g⁻¹ • x` and at `x`, the action of `g` takes a section which is `Cⁿ` at `g⁻¹ • x` to
  one which is `Cⁿ` at `x`, and, for `n ≠ 0`, the same holds for differentiability; when moreover
  the action is `Cᵐ` and `n + 1 ≤ m`, the same holds for `Cⁿ` forms. So, when `Ψ` is `Cⁿ`
  everywhere, the actions preserve `Cⁿ` sections and forms
  (`TauCeti.contMDiff_deckSectionRepresentation`, `TauCeti.contMDiff_deckFormRepresentation`).
* `TauCeti.isSmoothSectionMap_deckSectionRepresentation`,
  `TauCeti.isSmoothSectionMap_deckFormRepresentation`: over `ℝ`, when `φ`, `Ψ` and the action of `Γ`
  are smooth, the actions are by smooth maps of sections, for one-forms if the model space of `M` is
  finite-dimensional.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §3 (numbering of arXiv:1609.09867v7).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E E' H H' M N F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E']
  [TopologicalSpace H] [TopologicalSpace H']
  {V : N → Type*} [∀ y, AddCommGroup (V y)] [∀ y, TopologicalSpace (V y)]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, TopologicalSpace (W x)]
  {Γ : Type*} [Group Γ] [MulAction Γ M]

/-! ### The fibre maps -/

section Fiber

variable {R : Type*} [Semiring R] [∀ y, Module R (V y)] [∀ x, Module R (W x)]
  {φ : M → N} (hφ : ∀ (g : Γ) (x : M), φ (g • x) = φ x) (Ψ : ∀ x, W x ≃L[R] (φ *ᵖ V) x)

/-- The identification of the fibres over `g⁻¹ • x` and `x` of a bundle `W` isomorphic to the
pullback of `V` along an invariant map `φ`: both are identified with `V (φ x)`. -/
def deckFiberEquiv (g : Γ) (x : M) : W (g⁻¹ • x) ≃L[R] W x :=
  (Ψ (g⁻¹ • x)).trans ((fiberCast (R := R) (E := V) (hφ g⁻¹ x)).trans (Ψ x).symm)

/-- Read in `V`, the fibre map `TauCeti.deckFiberEquiv` is the identification of the fibres of `V`
over the equal points `φ (g⁻¹ • x)` and `φ x`. -/
@[simp]
theorem apply_deckFiberEquiv (g : Γ) (x : M) (w : W (g⁻¹ • x)) :
    Ψ x (deckFiberEquiv hφ Ψ g x w) = fiberCast (R := R) (E := V) (hφ g⁻¹ x) (Ψ (g⁻¹ • x) w) :=
  (Ψ x).apply_symm_apply _

/-- Restricting the scalars of the isomorphisms `Ψ x` restricts the scalars of the fibre maps
`TauCeti.deckFiberEquiv`. -/
theorem deckFiberEquiv_restrictScalars' (S : Type*) [Semiring S] [∀ y, Module S (V y)]
    [∀ x, Module S (W x)] [∀ x, LinearMap.CompatibleSMul (W x) ((φ *ᵖ V) x) S R]
    [∀ x y, LinearMap.CompatibleSMul (W x) (W y) S R] (g : Γ) (x : M) :
    deckFiberEquiv hφ (fun x ↦ (Ψ x).restrictScalars' S) g x =
      (deckFiberEquiv hφ Ψ g x).restrictScalars' S := by
  ext w
  apply (Ψ x).injective
  have h := apply_deckFiberEquiv hφ (fun x ↦ (Ψ x).restrictScalars' S) g x w
  simp only [ContinuousLinearEquiv.coe_restrictScalars'] at h ⊢
  rw [h, apply_deckFiberEquiv]
  exact (fiberCast_apply (E := V) _ _).trans (fiberCast_apply (E := V) _ _).symm

private theorem deckFiberEquiv_one (s : ∀ x, W x) (x : M) :
    deckFiberEquiv hφ Ψ 1 x (s ((1 : Γ)⁻¹ • x)) = s x := by
  apply (Ψ x).injective
  rw [apply_deckFiberEquiv]
  have hx : (1 : Γ)⁻¹ • x = x := by rw [inv_one, one_smul]
  exact fiberCast_apply_section_comp (R := R) (E := V) (f := φ) hx _ fun x ↦ Ψ x (s x)

private theorem deckFiberEquiv_mul (g h : Γ) (s : ∀ x, W x) (x : M) :
    deckFiberEquiv hφ Ψ (g * h) x (s ((g * h)⁻¹ • x)) =
      deckFiberEquiv hφ Ψ g x (deckFiberEquiv hφ Ψ h (g⁻¹ • x) (s (h⁻¹ • g⁻¹ • x))) := by
  apply (Ψ x).injective
  rw [apply_deckFiberEquiv, apply_deckFiberEquiv, apply_deckFiberEquiv]
  have hx : (g * h)⁻¹ • x = h⁻¹ • g⁻¹ • x := by rw [mul_inv_rev, mul_smul]
  -- Both sides are the value at `h⁻¹ • g⁻¹ • x`, read in `V (φ x)`.
  have h₁ := fiberCast_apply_section_comp (R := R) (E := V) (f := φ) hx (by rw [hx])
    fun x ↦ Ψ x (s x)
  refine Eq.trans ?_ (congrArg (fiberCast (R := R) (E := V) (hφ g⁻¹ x))
    (congrArg (fiberCast (R := R) (E := V) (hφ h⁻¹ (g⁻¹ • x))) h₁))
  exact ((DFunLike.congr_fun (fiberCast_trans _ _) _).trans
    (DFunLike.congr_fun (fiberCast_trans _ _) _)).symm

end Fiber

/-! ### The action on sections -/

section Section

variable {R : Type*} [CommSemiring R] [∀ y, Module R (V y)] [∀ x, Module R (W x)]
  {φ : M → N} (hφ : ∀ (g : Γ) (x : M), φ (g • x) = φ x) (Ψ : ∀ x, W x ≃L[R] (φ *ᵖ V) x)

/-- **The deck action on sections**: the action `η ↦ η ∘ g⁻¹` of `Γ` on the sections of a bundle
`W` isomorphic to the pullback of `V` along an invariant map `φ`, with the fibres over `g⁻¹ • x` and
`x` identified by `TauCeti.deckFiberEquiv`. -/
def deckSectionRepresentation : Representation R Γ (∀ x, W x) where
  toFun g :=
    { toFun := fun s x ↦ deckFiberEquiv hφ Ψ g x (s (g⁻¹ • x))
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun c _ ↦ funext fun x ↦ (deckFiberEquiv hφ Ψ g x).map_smul c _ }
  map_one' := LinearMap.ext fun s ↦ funext fun x ↦ deckFiberEquiv_one hφ Ψ s x
  map_mul' g h := LinearMap.ext fun s ↦ funext fun x ↦ deckFiberEquiv_mul hφ Ψ g h s x

@[simp]
theorem deckSectionRepresentation_apply (g : Γ) (s : ∀ x, W x) (x : M) :
    deckSectionRepresentation hφ Ψ g s x = deckFiberEquiv hφ Ψ g x (s (g⁻¹ • x)) :=
  (rfl)

/-- The deck action is linear over the functions on `M`, which `g` moves to `f ∘ g⁻¹`. -/
theorem deckSectionRepresentation_smul (g : Γ) (f : M → R) (s : ∀ x, W x) :
    deckSectionRepresentation hφ Ψ g (f • s) =
      (fun x ↦ f (g⁻¹ • x)) • deckSectionRepresentation hφ Ψ g s := by
  funext x
  simp only [deckSectionRepresentation_apply, Pi.smul_apply']
  exact (deckFiberEquiv hφ Ψ g x).map_smul _ _

/-- **Sections pulled back from the base are invariant** under the deck action. -/
theorem deckSectionRepresentation_symm_comp (g : Γ) (t : ∀ y, V y) :
    deckSectionRepresentation hφ Ψ g (fun x ↦ (Ψ x).symm (t (φ x))) =
      fun x ↦ (Ψ x).symm (t (φ x)) := by
  funext x
  apply (Ψ x).injective
  rw [deckSectionRepresentation_apply, apply_deckFiberEquiv]
  exact ((congrArg (fiberCast (R := R) (E := V) (hφ g⁻¹ x))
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
    fiberCast (R := R) (E := V) hy.choose_spec (Ψ hy.choose (s hy.choose)) else 0, fun x ↦ ?_⟩
  have hy : ∃ x', φ x' = φ x := ⟨x, rfl⟩
  obtain ⟨g, hg⟩ := hΓ hy.choose x hy.choose_spec
  have hx : g⁻¹ • x = hy.choose := inv_smul_eq_iff.2 hg.symm
  have hsx := congrArg (Ψ x) (congrFun (h g) x)
  rw [deckSectionRepresentation_apply, apply_deckFiberEquiv] at hsx
  -- The values of `s` at the equal points `g⁻¹ • x` and `hy.choose` agree in `V (φ x)`.
  have hc := fiberCast_apply_section_comp (R := R) (E := V) (f := φ) hx (by rw [hx])
    fun x ↦ Ψ x (s x)
  refine (Ψ x).injective (hsx.symm.trans (Eq.trans ?_ ((Ψ x).apply_symm_apply _).symm))
  beta_reduce
  rw [dite_eq_left hy, ← hc]
  exact (DFunLike.congr_fun (fiberCast_trans _ _) _).symm

end Section

/-! ### The action on one-forms -/

section Form

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [∀ y, Module 𝕜 (V y)] [∀ x, Module 𝕜 (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousConstSMul 𝕜 (W x)]
  {φ : M → N} (hφ : ∀ (g : Γ) (x : M), φ (g • x) = φ x) (Ψ : ∀ x, W x ≃L[𝕜] (φ *ᵖ V) x)

variable (I) in
/-- **The deck action on one-forms**: the action `θ ↦ θ ∘ d(g⁻¹)` of `Γ` on `W`-valued one-forms,
with the fibres over `g⁻¹ • x` and `x` identified by `TauCeti.deckFiberEquiv`, for an action by
`C¹` maps. -/
def deckFormRepresentation [ContMDiffConstSMul I 1 Γ M] :
    Representation 𝕜 Γ (∀ x, TangentSpace I x →L[𝕜] W x) where
  toFun g :=
    { toFun := fun θ x ↦ (deckFiberEquiv hφ Ψ g x : W (g⁻¹ • x) →L[𝕜] W x) ∘L
        (θ (g⁻¹ • x)) ∘L (mfderiv I I (fun y : M ↦ g⁻¹ • y) x)
      map_add' := fun _ _ ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦
        (deckFiberEquiv hφ Ψ g x).map_add _ _
      map_smul' := fun c _ ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦
        (deckFiberEquiv hφ Ψ g x).map_smul c _ }
  map_one' := by
    refine LinearMap.ext fun θ ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
    -- The tangent spaces at `(1 : Γ)⁻¹ • x` and `x` are compared as the model space `E`:
    -- `TangentSpace I y` is `E` by definition, for every `y`.
    have hd : @Eq (E →L[𝕜] E) (mfderiv I I (fun y : M ↦ (1 : Γ)⁻¹ • y) x)
        (ContinuousLinearMap.id 𝕜 E) :=
      (mfderiv_congr (f' := id) (funext fun y ↦ by rw [inv_one, one_smul, id])).trans mfderiv_id
    -- Evaluate the form on the constant vector `v` of the model space, by the same unfolding.
    exact (congrArg (fun T : E →L[𝕜] E ↦
      deckFiberEquiv hφ Ψ 1 x (θ ((1 : Γ)⁻¹ • x) (T v))) hd).trans
        (deckFiberEquiv_one hφ Ψ (fun y ↦ θ y (v : E)) x)
  map_mul' g h := by
    refine LinearMap.ext fun θ ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
    have hd := ContMDiffConstSMul.mfderiv_const_smul_comp (I := I) (n := 1) (by simp) h⁻¹ g⁻¹ x rfl
      (mul_inv_rev g h).symm v
    -- The vector `d((g * h)⁻¹) v`, tangent at `(g * h)⁻¹ • x`, is treated as a constant element of
    -- the model space `E`, on which `θ y` is evaluated for every `y`. This is allowed because
    -- `TangentSpace I y` is `E` by definition; the last step rewrites this element of `E`.
    refine (deckFiberEquiv_mul hφ Ψ g h
      (fun y ↦ θ y (mfderiv I I (fun y : M ↦ (g * h)⁻¹ • y) x v : E)) x).trans ?_
    exact congrArg (fun w : E ↦ deckFiberEquiv hφ Ψ g x
      (deckFiberEquiv hφ Ψ h (g⁻¹ • x) (θ (h⁻¹ • g⁻¹ • x) w))) hd.symm

variable [ContMDiffConstSMul I 1 Γ M]

@[simp]
theorem deckFormRepresentation_apply (g : Γ) (θ : ∀ x, TangentSpace I x →L[𝕜] W x) (x : M)
    (v : TangentSpace I x) :
    deckFormRepresentation I hφ Ψ g θ x v =
      deckFiberEquiv hφ Ψ g x (θ (g⁻¹ • x) (mfderiv I I (fun y : M ↦ g⁻¹ • y) x v)) :=
  (rfl)

/-- The deck action on one-forms is linear over the functions on `M`, which `g` moves to
`f ∘ g⁻¹`. -/
theorem deckFormRepresentation_smul (g : Γ) (f : M → 𝕜) (θ : ∀ x, TangentSpace I x →L[𝕜] W x) :
    deckFormRepresentation I hφ Ψ g (f • θ) =
      (fun x ↦ f (g⁻¹ • x)) • deckFormRepresentation I hφ Ψ g θ := by
  funext x
  ext v
  simp only [deckFormRepresentation_apply, Pi.smul_apply', _root_.smul_apply]
  exact (deckFiberEquiv hφ Ψ g x).map_smul _ _

end Form

/-! ### Smoothness -/

variable [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H' N] [NormedAddCommGroup F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [∀ y, IsTopologicalAddGroup (V y)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [∀ x, IsTopologicalAddGroup (W x)]

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 E']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'}
  [NormedSpace 𝕜 F]
  [∀ y, Module 𝕜 (V y)] [∀ y, ContinuousSMul 𝕜 (V y)] [VectorBundle 𝕜 F V]
  [∀ x, Module 𝕜 (W x)] [∀ x, ContinuousSMul 𝕜 (W x)] [VectorBundle 𝕜 F W]
  [ChartedSpace H M] {n : ℕ∞ω} [ContMDiffConstSMul I n Γ M] {φ : C^n⟮I, M; J, N⟯}
  (hφ : ∀ (g : Γ) (x : M), φ (g • x) = φ x) {Ψ : ∀ x, W x ≃L[𝕜] ((φ : M → N) *ᵖ V) x}

/-- The fibre maps `TauCeti.deckFiberEquiv` preserve `Cⁿ` regularity at a point: if `b` is a map to
`M` which is `Cⁿ` at `p₀`, and `w p` is a vector over `g⁻¹ • b p` depending `Cⁿ` on `p` at `p₀`,
then its image over `b p` is `Cⁿ` in `p` at `p₀`. The action of `Γ` and the map `φ` are assumed `Cⁿ`
as well, the isomorphism `Ψ` is assumed `Cⁿ` at `g⁻¹ • b p₀` and at `b p₀`, and the model fibre is
assumed complete. -/
theorem contMDiffAt_deckFiberEquiv [CompleteSpace F] {E'' H'' P : Type*} [NormedAddCommGroup E'']
    [NormedSpace 𝕜 E''] [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E'' H''}
    [TopologicalSpace P] [ChartedSpace H'' P] (g : Γ) {b : P → M} {p₀ : P}
    (hΨ₁ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] F)) n (fun x ↦
      TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ W x →L[𝕜] ((φ : M → N) *ᵖ V) x) x
        (Ψ x : W x →L[𝕜] ((φ : M → N) *ᵖ V) x)) (g⁻¹ • b p₀))
    (hΨ₂ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] F)) n (fun x ↦
      TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ W x →L[𝕜] ((φ : M → N) *ᵖ V) x) x
        (Ψ x : W x →L[𝕜] ((φ : M → N) *ᵖ V) x)) (b p₀))
    (hb : ContMDiffAt K I n b p₀) {w : ∀ p, W (g⁻¹ • b p)}
    (hw : ContMDiffAt K (I.prod 𝓘(𝕜, F)) n (fun p ↦ TotalSpace.mk' F (g⁻¹ • b p) (w p)) p₀) :
    ContMDiffAt K (I.prod 𝓘(𝕜, F)) n (fun p ↦
      TotalSpace.mk' F (b p) (deckFiberEquiv hφ Ψ g (b p) (w p))) p₀ := by
  have hgb : ContMDiffAt K I n (fun p ↦ g⁻¹ • b p) p₀ :=
    (contMDiff_const_smul (I := I) (n := n) g⁻¹).contMDiffAt.comp p₀ hb
  -- Read in `V` along `φ`, the image is the original vector.
  have h₁ := (hΨ₁.comp p₀ hgb).clm_bundle_apply hw
  simp only [ContinuousLinearEquiv.coe_coe] at h₁
  have h₂ := (Pullback.contMDiffAt_lift φ φ.contMDiff.contMDiffAt).comp p₀ h₁
  have h₃ : ContMDiffAt K (I.prod 𝓘(𝕜, F)) n (fun p ↦
      TotalSpace.mk' F (E := (φ : M → N) *ᵖ V) (b p)
        (Ψ (b p) (deckFiberEquiv hφ Ψ g (b p) (w p)))) p₀ := by
    refine (Pullback.contMDiffAt_iff φ φ.contMDiff.contMDiffAt).2
      ⟨hb, h₂.congr_of_eventuallyEq (.of_forall fun p ↦ ?_)⟩
    dsimp only [Function.comp_apply]
    rw [apply_deckFiberEquiv]
    exact mk_fiberCast (R := 𝕜) (E := V) (hφ g⁻¹ (b p)) _
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
    (hΨ₂.clm_bundle_equiv_symm.comp p₀ hb).clm_bundle_apply h₃

/-- If a section is `Cⁿ` at `g⁻¹ • x`, its image under the deck action of `g` is `Cⁿ` at `x`, when
the action and `φ` are `Cⁿ` and `Ψ` is `Cⁿ` at these two points. -/
theorem contMDiffAt_deckSectionRepresentation [CompleteSpace F] (g : Γ) {x : M}
    (hΨ₁ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] F)) n (fun x ↦
      TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ W x →L[𝕜] ((φ : M → N) *ᵖ V) x) x
        (Ψ x : W x →L[𝕜] ((φ : M → N) *ᵖ V) x)) (g⁻¹ • x))
    (hΨ₂ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] F)) n (fun x ↦
      TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ W x →L[𝕜] ((φ : M → N) *ᵖ V) x) x
        (Ψ x : W x →L[𝕜] ((φ : M → N) *ᵖ V) x)) x)
    {s : ∀ x, W x}
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) (g⁻¹ • x)) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun x ↦
      TotalSpace.mk' F x (deckSectionRepresentation hφ Ψ g s x)) x :=
  contMDiffAt_deckFiberEquiv hφ g hΨ₁ hΨ₂ contMDiffAt_id
    (hs.comp x (contMDiff_const_smul (I := I) (n := n) g⁻¹).contMDiffAt)

omit [ContMDiffConstSMul I n Γ M] in
/-- If a one-form is `Cⁿ` at `g⁻¹ • x`, its image under the deck action of `g` is `Cⁿ` at `x` when
`φ` is `Cⁿ`, `Ψ` is `Cⁿ` at these two points and `Γ` acts by `Cᵐ` maps with `n + 1 ≤ m`: one
derivative of the action of `g⁻¹` is used. The scalar field is assumed complete and the model space
of `M` finite-dimensional. -/
theorem contMDiffAt_deckFormRepresentation [ContMDiffConstSMul I 1 Γ M] {m : ℕ∞ω}
    [ContMDiffConstSMul I m Γ M] [CompleteSpace 𝕜] [CompleteSpace F]
    [FiniteDimensional 𝕜 E] [IsManifold I 1 M]
    (hnm : n + 1 ≤ m) (g : Γ) {x : M}
    (hΨ₁ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] F)) n (fun x ↦
      TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ W x →L[𝕜] ((φ : M → N) *ᵖ V) x) x
        (Ψ x : W x →L[𝕜] ((φ : M → N) *ᵖ V) x)) (g⁻¹ • x))
    (hΨ₂ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] F)) n (fun x ↦
      TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ W x →L[𝕜] ((φ : M → N) *ᵖ V) x) x
        (Ψ x : W x →L[𝕜] ((φ : M → N) *ᵖ V) x)) x)
    {θ : ∀ x, TangentSpace I x →L[𝕜] W x}
    (hθ : ContMDiffAt I (I.prod 𝓘(𝕜, E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (E →L[𝕜] F) x (θ x)) (g⁻¹ • x)) :
    ContMDiffAt I (I.prod 𝓘(𝕜, E →L[𝕜] F)) n (fun x ↦
      TotalSpace.mk' (E →L[𝕜] F) x (deckFormRepresentation I hφ Ψ g θ x)) x := by
  have : ContMDiffConstSMul I n Γ M := .of_le (le_self_add.trans hnm)
  -- On the tangent bundle, the moved form is `θ` composed with the tangent map of `g⁻¹`, followed
  -- by the fibre maps.
  refine (contMDiffAt_hom_bundle_iff _ x).2 fun v ↦ contMDiffAt_deckFiberEquiv hφ g hΨ₁ hΨ₂
    (contMDiff_proj (TangentSpace I)).contMDiffAt ?_
  exact ((contMDiffAt_hom_bundle_iff θ (g⁻¹ • x)).1 hθ
    (mfderiv I I (fun y : M ↦ g⁻¹ • y) x v)).comp (⟨x, v⟩ : TangentBundle I M)
      ((contMDiff_const_smul (I := I) (n := m) g⁻¹).contMDiff_tangentMap hnm).contMDiffAt

/-- If `s` is differentiable at `g⁻¹ • x`, its image under the deck action of `g` is differentiable
at `x`, when for some `n ≠ 0` the action and `φ` are `Cⁿ` and `Ψ` is `Cⁿ` at these two points. -/
theorem mdifferentiableAt_deckSectionRepresentation [CompleteSpace F] (hn : n ≠ 0) (g : Γ)
    {x : M}
    (hΨ₁ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] F)) n (fun x ↦
      TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ W x →L[𝕜] ((φ : M → N) *ᵖ V) x) x
        (Ψ x : W x →L[𝕜] ((φ : M → N) *ᵖ V) x)) (g⁻¹ • x))
    (hΨ₂ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] F)) n (fun x ↦
      TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ W x →L[𝕜] ((φ : M → N) *ᵖ V) x) x
        (Ψ x : W x →L[𝕜] ((φ : M → N) *ᵖ V) x)) x)
    {s : ∀ x, W x}
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun x ↦ TotalSpace.mk' F x (s x)) (g⁻¹ • x)) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun x ↦ TotalSpace.mk' F x (deckSectionRepresentation hφ Ψ g s x)) x := by
  let a : C^n⟮I, M; I, M⟯ := ⟨fun y ↦ g⁻¹ • y, contMDiff_const_smul g⁻¹⟩
  have hs' : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun y ↦ TotalSpace.mk' F (E := (a : M → M) *ᵖ W) y (s (g⁻¹ • y))) x :=
    Manifold.mdifferentiableAt_pullback_of_mdifferentiableAt a
      (hs.comp x (a.contMDiff.mdifferentiable hn x))
  -- The fibre maps are `Cⁿ` along the projection of the pullback of `W` along `g⁻¹`; compose them
  -- with the section `y ↦ s (g⁻¹ • y)` of this pullback.
  exact ((contMDiffAt_deckFiberEquiv hφ g (b := TotalSpace.proj)
    (w := fun p : TotalSpace F ((a : M → M) *ᵖ W) ↦ p.snd)
    (p₀ := TotalSpace.mk' F x (s (g⁻¹ • x))) hΨ₁ hΨ₂ (contMDiffAt_proj _)
    (Pullback.contMDiffAt_lift a a.contMDiff.contMDiffAt)).mdifferentiableAt hn).comp x hs'

variable (hΨ : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] F)) n fun x ↦
    TotalSpace.mk' (F →L[𝕜] F) (E := fun x ↦ W x →L[𝕜] ((φ : M → N) *ᵖ V) x) x
      (Ψ x : W x →L[𝕜] ((φ : M → N) *ᵖ V) x))

include hΨ

/-- If `φ`, the isomorphism `Ψ` and the action of `Γ` are `Cⁿ`, the fibre maps
`TauCeti.deckFiberEquiv` carry `Cⁿ` families of vectors, over a `Cⁿ` map `b` to `M`, to `Cⁿ`
families. -/
theorem contMDiff_deckFiberEquiv [CompleteSpace F] {E'' H'' P : Type*} [NormedAddCommGroup E'']
    [NormedSpace 𝕜 E''] [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E'' H''}
    [TopologicalSpace P] [ChartedSpace H'' P] (g : Γ) {b : P → M}
    (hb : ContMDiff K I n b) {w : ∀ p, W (g⁻¹ • b p)}
    (hw : ContMDiff K (I.prod 𝓘(𝕜, F)) n fun p ↦ TotalSpace.mk' F (g⁻¹ • b p) (w p)) :
    ContMDiff K (I.prod 𝓘(𝕜, F)) n fun p ↦
      TotalSpace.mk' F (b p) (deckFiberEquiv hφ Ψ g (b p) (w p)) :=
  fun p ↦ contMDiffAt_deckFiberEquiv hφ g (hΨ _) (hΨ _) (hb p) (hw p)

/-- If `φ`, the isomorphism `Ψ` and the action of `Γ` are `Cⁿ`, the deck action takes `Cⁿ` sections
to `Cⁿ` sections. -/
theorem contMDiff_deckSectionRepresentation [CompleteSpace F] (g : Γ) {s : ∀ x, W x}
    (hs : ContMDiff I (I.prod 𝓘(𝕜, F)) n fun x ↦ TotalSpace.mk' F x (s x)) :
    ContMDiff I (I.prod 𝓘(𝕜, F)) n fun x ↦
      TotalSpace.mk' F x (deckSectionRepresentation hφ Ψ g s x) :=
  fun _ ↦ contMDiffAt_deckSectionRepresentation hφ g (hΨ _) (hΨ _) (hs _)

omit [ContMDiffConstSMul I n Γ M] in
/-- If `φ` and the isomorphism `Ψ` are `Cⁿ` and `Γ` acts by `Cᵐ` maps with `n + 1 ≤ m`, the deck
action takes `Cⁿ` one-forms to `Cⁿ` one-forms. The scalar field is assumed complete and the model
space of `M` finite-dimensional. -/
theorem contMDiff_deckFormRepresentation [ContMDiffConstSMul I 1 Γ M] {m : ℕ∞ω}
    [ContMDiffConstSMul I m Γ M] [CompleteSpace 𝕜] [CompleteSpace F]
    [FiniteDimensional 𝕜 E] [IsManifold I 1 M]
    (hnm : n + 1 ≤ m) (g : Γ) {θ : ∀ x, TangentSpace I x →L[𝕜] W x}
    (hθ : ContMDiff I (I.prod 𝓘(𝕜, E →L[𝕜] F)) n fun x ↦ TotalSpace.mk' (E →L[𝕜] F) x (θ x)) :
    ContMDiff I (I.prod 𝓘(𝕜, E →L[𝕜] F)) n fun x ↦
      TotalSpace.mk' (E →L[𝕜] F) x (deckFormRepresentation I hφ Ψ g θ x) :=
  fun _ ↦ contMDiffAt_deckFormRepresentation hφ hnm g (hΨ _) (hΨ _) (hθ _)

end Smooth

/-! ### The actions as smooth maps of sections -/

section SmoothSectionMap

variable [NormedSpace ℝ E] [NormedSpace ℝ E'] {J : ModelWithCorners ℝ E' H'}
  [NormedSpace ℝ F]
  [∀ y, Module ℝ (V y)] [∀ y, ContinuousSMul ℝ (V y)] [VectorBundle ℝ F V]
  [∀ x, Module ℝ (W x)] [∀ x, ContinuousSMul ℝ (W x)] [VectorBundle ℝ F W]
  [ChartedSpace E M] [ContMDiffConstSMul 𝓘(ℝ, E) ∞ Γ M] [CompleteSpace F]
  {φ : C^∞⟮𝓘(ℝ, E), M; J, N⟯}
  (hφ : ∀ (g : Γ) (x : M), φ (g • x) = φ x) {Ψ : ∀ x, W x ≃L[ℝ] ((φ : M → N) *ᵖ V) x}
  (hΨ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℝ] F)) ∞ fun x ↦
    TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] ((φ : M → N) *ᵖ V) x) x
      (Ψ x : W x →L[ℝ] ((φ : M → N) *ᵖ V) x))

include hΨ

/-- If `φ`, the isomorphism `Ψ` and the action of `Γ` are smooth, the deck action of `g` on sections
is a smooth map of sections covering `x ↦ g⁻¹ • x`. -/
theorem isSmoothSectionMap_deckSectionRepresentation (g : Γ) :
    IsSmoothSectionMap E F F (fun x : M ↦ g⁻¹ • x) (deckSectionRepresentation hφ Ψ g) where
  map_smul_fun f s := deckSectionRepresentation_smul hφ Ψ g f s
  contMDiff_apply s := contMDiff_deckSectionRepresentation hφ hΨ g s.contMDiff

/-- If `φ`, the isomorphism `Ψ` and the action of `Γ` are smooth and the model space of `M` is
finite-dimensional, the deck action of `g` on one-forms is a smooth map of sections covering
`x ↦ g⁻¹ • x`. -/
theorem isSmoothSectionMap_deckFormRepresentation [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, E) 1 M] (g : Γ) :
    IsSmoothSectionMap E (E →L[ℝ] F) (E →L[ℝ] F) (fun x : M ↦ g⁻¹ • x)
      (deckFormRepresentation 𝓘(ℝ, E) hφ Ψ g) where
  map_smul_fun f θ := deckFormRepresentation_smul hφ Ψ g f θ
  contMDiff_apply θ := contMDiff_deckFormRepresentation (m := ∞) hφ hΨ (by simp) g θ.contMDiff

end SmoothSectionMap

end TauCeti
