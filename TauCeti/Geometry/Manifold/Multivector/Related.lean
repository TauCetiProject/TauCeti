/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Multivector.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap.Comp
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Hom

/-!
# Related multivector fields

Let `φ : M → N` be a smooth map. A multivector field `P` on `M` and a multivector field `Q` of the
same degree on `N` are *`φ`-related*, `TauCeti.MultivectorField.IsRelated φ P Q`, when
`φ_* P_x = Q_{φ(x)}` for every `x`: evaluating `Q_{φ(x)}` on covectors of `N` evaluates `P_x` on
their pullbacks along `dφ_x`. In degree one, for finite-dimensional manifolds, this is the usual
relation `dφ_x (X x) = Y (φ x)` of vector fields
(`TauCeti.MultivectorField.isRelated_degreeOneEquiv_symm_iff`). In degree two it is the pointwise
condition for `φ` to be a Poisson map, see `TauCeti.Geometry.Manifold.Multivector.Poisson.Map`.

A multivector field cannot be pushed forward along a general smooth map, but along a local
diffeomorphism `φ` it can be pulled back: `TauCeti.MultivectorField.mpullback Q φ hφ` is the unique
multivector field on `M` that is `φ`-related to `Q`
(`TauCeti.MultivectorField.isRelated_iff_eq_mpullback`). For the inclusion of an open subset this is
the restriction of `Q` (`TauCeti.MultivectorField.restrict`), which has the same values as `Q`
(`TauCeti.MultivectorField.restrict_apply`).

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), §2.3, Definition 2.13 and
  Proposition 2.15.
-/

public section

noncomputable section

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.MultivectorField

variable {E H M E' H' N E'' H'' L : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace L] [ChartedSpace H'' L] [IsManifold K 1 L]
  {k : ℕ}

/-! ### Pushing multivectors forward along a family of maps -/

/-- **Pushing a multivector field forward along a family of maps is smooth.** Let `f z : M → N` be a
family of maps, jointly smooth at `(z₀, a z₀)` in the parameter `z` and the point, and let `a` be
smooth at `z₀`. Then the pushforwards `(f z)_* P_{a z}`, which are multivectors at `f z (a z)`, are
smooth at `z₀`. -/
theorem contMDiffAt_pushforward {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    [IsManifold IX 1 X] (P : MultivectorField I M k) {a : X → M} {f : X → M → N} {z₀ : X}
    (hf : ContMDiffAt (IX.prod I) J ∞ (Function.uncurry f) (z₀, a z₀))
    (ha : ContMDiffAt IX I ∞ a z₀) :
    ContMDiffAt IX (J.prod 𝓘(ℝ, (E' →L[ℝ] ℝ) [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' ((E' →L[ℝ] ℝ) [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun y : N ↦ (TangentSpace J y →L[ℝ] ℝ) [⋀^Fin k]→L[ℝ] ℝ) (f z (a z))
        ((P (a z)).compContinuousLinearMap
          (ContinuousLinearMap.precomp ℝ (mfderiv I J (f z) (a z))))) z₀ := by
  have hfa : ContMDiffAt IX J ∞ (fun z ↦ f z (a z)) z₀ :=
    hf.comp z₀ (contMDiffAt_id.prodMk ha)
  -- The differentials are smooth in tangent coordinates, hence so is precomposition with them.
  have hd := (hf.mfderiv f a ha (m := ∞) (by simp)).clm_precomp (F₃ := ℝ)
  refine ContMDiffAt.compContinuousLinearMap_bundle
    (V₁ := fun y : N ↦ TangentSpace J y →L[ℝ] ℝ) (V₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
    (P.contMDiff.contMDiffAt.comp z₀ ha) hfa (hd.congr_of_eventuallyEq (.of_forall fun z ↦ ?_))
  simp only [inTangentCoordinates]
  exact ContinuousLinearMap.inCoordinates_precomp _ _ _ _ (mfderiv I J (f z) (a z))

/-! ### Related multivector fields -/

/-- Multivector fields `P` on `M` and `Q` on `N` are **related** by a smooth map `φ : M → N` when
`φ_* P_x = Q_{φ(x)}` for every `x`: evaluating `Q` at `φ x` on covectors `α₁, …, α_k` of `N`
evaluates `P` at `x` on the pullbacks `α₁ ∘ dφ_x, …, α_k ∘ dφ_x`. -/
def IsRelated (φ : C^∞⟮I, M; J, N⟯) (P : MultivectorField I M k) (Q : MultivectorField J N k) :
    Prop :=
  ∀ (x : M) (α : Fin k → (TangentSpace J (φ x) →L[ℝ] ℝ)),
    P x (fun i ↦ α i ∘L mfderiv I J φ x) = Q (φ x) α

variable {φ : C^∞⟮I, M; J, N⟯} {P P₁ P₂ : MultivectorField I M k} {Q Q₁ Q₂ : MultivectorField J N k}

/-- `P` and `Q` are `φ`-related when `Q` at `φ x` evaluates covectors of `N` as `P` at `x` evaluates
their pullbacks along `dφ_x`. -/
theorem isRelated_iff : IsRelated φ P Q ↔
    ∀ (x : M) (α : Fin k → (TangentSpace J (φ x) →L[ℝ] ℝ)),
      P x (fun i ↦ α i ∘L mfderiv I J φ x) = Q (φ x) α :=
  Iff.rfl

/-- Relatedness by `φ`, stated for a function `f` equal to the coercion of `φ`. This is the form to
use for bundled maps, such as projections, when the derivative and the base point should be
expressed with the underlying function `f` rather than the coercion of `φ`. -/
theorem isRelated_iff_of_coe_eq {f : M → N} (hf : ⇑φ = f) : IsRelated φ P Q ↔
    ∀ (x : M) (α : Fin k → (TangentSpace J (f x) →L[ℝ] ℝ)),
      P x (fun i ↦ α i ∘L mfderiv I J f x) = Q (f x) α := by
  subst hf
  exact isRelated_iff

/-- Two multivector fields on `M` are related by the identity exactly when they are equal. -/
@[simp]
theorem isRelated_id_iff : IsRelated (.id : C^∞⟮I, M; I, M⟯) P₁ P₂ ↔ P₁ = P₂ := by
  simp only [isRelated_iff, ContMDiffMap.coe_id, mfderiv_id, id_eq]
  exact ⟨fun h ↦ by ext x α; exact h x α, by rintro rfl _ _; rfl⟩

/-- Relatedness composes: if `φ` relates `P` to `Q` and `ψ` relates `Q` to `R`, then `ψ ∘ φ`
relates `P` to `R`. -/
theorem IsRelated.comp {ψ : C^∞⟮J, N; K, L⟯} {R : MultivectorField K L k} (hψ : IsRelated ψ Q R)
    (hφ : IsRelated φ P Q) : IsRelated (ψ.comp φ) P R := by
  rw [isRelated_iff] at *
  intro x α
  rw [ContMDiffMap.mfderiv_comp (by simp)]
  exact (hφ x fun i ↦ α i ∘L mfderiv J K ψ (φ x)).trans (hψ (φ x) α)

/-- The zero multivector fields are related by every smooth map. -/
theorem isRelated_zero (φ : C^∞⟮I, M; J, N⟯) :
    IsRelated φ (0 : MultivectorField I M k) (0 : MultivectorField J N k) :=
  isRelated_iff.2 fun x α ↦ by simp

/-- Sums of related multivector fields are related. -/
theorem IsRelated.add (h₁ : IsRelated φ P₁ Q₁) (h₂ : IsRelated φ P₂ Q₂) :
    IsRelated φ (P₁ + P₂) (Q₁ + Q₂) := by
  rw [isRelated_iff] at *
  intro x α
  simp [h₁ x α, h₂ x α]

/-- Multiplying `Q` by a smooth function `u` on `N` multiplies a `φ`-related `P` by `u ∘ φ`. -/
theorem IsRelated.smul (h : IsRelated φ P Q) (u : C^∞⟮J, N; ℝ⟯) :
    IsRelated φ (u.comp φ • P) (u • Q) := by
  rw [isRelated_iff] at *
  intro x α
  simp [h x α]

/-- Multiplying related multivector fields by the same real number keeps them related. -/
theorem IsRelated.const_smul (h : IsRelated φ P Q) (c : ℝ) : IsRelated φ (c • P) (c • Q) := by
  rw [isRelated_iff] at *
  intro x α
  simp [h x α]

/-- Wedge products of related multivector fields are related. -/
theorem IsRelated.wedge {l : ℕ} {P' : MultivectorField I M l} {Q' : MultivectorField J N l}
    (h : IsRelated φ P Q) (h' : IsRelated φ P' Q') : IsRelated φ (P.wedge P') (Q.wedge Q') := by
  rw [isRelated_iff] at *
  intro x α
  simp only [ContMDiffSection.wedge_apply_sum, h, h']

/-- Changing the sign of both multivector fields does not change whether they are related. -/
@[simp]
theorem isRelated_neg_neg_iff : IsRelated φ (-P) (-Q) ↔ IsRelated φ P Q := by
  simp [isRelated_iff]

/-- A surjective map relates a multivector field to at most one multivector field. -/
theorem IsRelated.eq_of_surjective (h₁ : IsRelated φ P Q₁) (h₂ : IsRelated φ P Q₂)
    (hφ : Function.Surjective φ) : Q₁ = Q₂ := by
  ext y α
  obtain ⟨x, rfl⟩ := hφ y
  exact (h₁ x α).symm.trans (h₂ x α)

/-- In degree one, for finite-dimensional manifolds, relatedness is the usual relation
`dφ_x (X x) = Y (φ x)` of vector fields. -/
theorem isRelated_degreeOneEquiv_symm_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {Y : Cₛ^∞⟮J; E', (TangentSpace J : N → Type _)⟯} :
    IsRelated φ ((degreeOneEquiv I M).symm X) ((degreeOneEquiv J N).symm Y) ↔
      ∀ x, mfderiv I J φ x (X x) = Y (φ x) := by
  simp only [isRelated_iff, degreeOneEquiv_symm_apply, ContinuousLinearMap.comp_apply]
  refine ⟨fun h x ↦ ?_, fun h x α ↦ congrArg (α 0) (h x)⟩
  have : SeparatingDual ℝ (TangentSpace J (φ x)) := inferInstanceAs (SeparatingDual ℝ E')
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun β ↦ h x fun _ ↦ β

/-! ### Pulling multivector fields back along local diffeomorphisms -/

section MPullback

omit [IsManifold I 1 M] in
/-- Two pushforwards of an alternating map along linear maps to tangent spaces at the same point
agree when the linear maps do. -/
private theorem mk_compContinuousLinearMap_precomp_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {x x' : M} (h : x = x') (q : (V →L[ℝ] ℝ) [⋀^Fin k]→L[ℝ] ℝ)
    {A : V →L[ℝ] TangentSpace I x} {A' : V →L[ℝ] TangentSpace I x'}
    (hA : ∀ v, (A v : E) = A' v) :
    (TotalSpace.mk' ((E →L[ℝ] ℝ) [⋀^Fin k]→L[ℝ] ℝ) x
        (q.compContinuousLinearMap (ContinuousLinearMap.precomp ℝ A)) :
      TotalSpace _ fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin k]→L[ℝ] ℝ) =
      TotalSpace.mk' _ x' (q.compContinuousLinearMap (ContinuousLinearMap.precomp ℝ A')) := by
  subst h
  rw [show A = A' from ContinuousLinearMap.ext hA]

/-- The pullback of a multivector field `Q` on `N` along a local diffeomorphism `φ : M → N`: at `x`
it evaluates covectors `α₁, …, α_k` as `Q` at `φ x` evaluates `α₁ ∘ (dφ_x)⁻¹, …, α_k ∘ (dφ_x)⁻¹`.
It is the only multivector field on `M` that is `φ`-related to `Q`, see
`TauCeti.MultivectorField.isRelated_iff_eq_mpullback`. -/
def mpullback (Q : MultivectorField J N k) (φ : C^∞⟮I, M; J, N⟯) (hφ : IsLocalDiffeomorph I J ∞ φ) :
    MultivectorField I M k where
  toFun x := (Q (φ x)).compContinuousLinearMap (ContinuousLinearMap.precomp ℝ
    (((hφ x).mfderivToContinuousLinearEquiv (by simp)).symm :
      TangentSpace J (φ x) →L[ℝ] TangentSpace I x))
  contMDiff_toFun x₀ := by
    have hU := (hφ x₀).localInverse.open_target.mem_nhds (hφ x₀).localInverse_mem_target
    have hs : ContMDiffAt (I.prod J) I ∞
        (Function.uncurry fun (_ : M) (y : N) ↦ (hφ x₀).localInverse y) (x₀, φ x₀) :=
      (hφ x₀).contMDiffAt_localInverse.comp (x₀, φ x₀) contMDiffAt_snd
    -- Near `x₀` the pullback is the pushforward along a local inverse of `φ`.
    refine (Q.contMDiffAt_pushforward hs φ.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hU] with x hx
    have hx' : (hφ x₀).localInverse (φ x) = x := (hφ x₀).localInverse_left_inv hx
    refine mk_compContinuousLinearMap_precomp_eq hx'.symm (Q (φ x)) fun v ↦ ?_
    exact (hφ x).mfderivToContinuousLinearEquiv_symm_apply (by simp)
      (hφ x₀).eqOn_localInverse_symm hx v

variable (hφ : IsLocalDiffeomorph I J ∞ φ)

/-- The pullback of `Q` evaluates covectors of `M` at `x` as `Q` at `φ x` evaluates their
compositions with `(dφ_x)⁻¹`. -/
theorem mpullback_apply (x : M) (α : Fin k → (TangentSpace I x →L[ℝ] ℝ)) :
    Q.mpullback φ hφ x α = Q (φ x) (fun i ↦ α i ∘L
      (((hφ x).mfderivToContinuousLinearEquiv (by simp)).symm :
        TangentSpace J (φ x) →L[ℝ] TangentSpace I x)) :=
  (rfl)

/-- A local diffeomorphism relates the pullback of `Q` to `Q`. -/
theorem isRelated_mpullback (Q : MultivectorField J N k) : IsRelated φ (Q.mpullback φ hφ) Q :=
  isRelated_iff.2 fun x α ↦ by
    rw [mpullback_apply]
    congr 1
    funext i
    ext v
    exact congrArg (α i)
      ((hφ x).mfderiv_mfderivToContinuousLinearEquiv_symm_apply (by simp) v)

/-- For a local diffeomorphism `φ`, the pullback of `Q` is the only multivector field that is
`φ`-related to `Q`. -/
theorem isRelated_iff_eq_mpullback : IsRelated φ P Q ↔ P = Q.mpullback φ hφ := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact isRelated_mpullback hφ Q⟩
  ext x α
  rw [mpullback_apply, ← h]
  congr 1
  funext i
  ext v
  exact (congrArg (α i)
    ((hφ x).mfderivToContinuousLinearEquiv_symm_mfderiv_apply (by simp) v)).symm

/-- If a diffeomorphism relates `P` to `Q`, its inverse relates `Q` to `P`. -/
theorem IsRelated.symm {Φ : M ≃ₘ⟮I, J⟯ N} (h : IsRelated Φ.toContMDiffMap P Q) :
    IsRelated Φ.symm.toContMDiffMap Q P := by
  -- The pullback `Q'` of `P` along `Φ⁻¹` is related to `Q` by `Φ ∘ Φ⁻¹ = id`, so `Q' = Q`.
  have hQ := isRelated_mpullback (φ := Φ.symm.toContMDiffMap) Φ.symm.isLocalDiffeomorph P
  have hid : Φ.toContMDiffMap.comp Φ.symm.toContMDiffMap = ContMDiffMap.id :=
    ContMDiffMap.ext fun y ↦ Φ.apply_symm_apply y
  have := h.comp hQ
  rw [hid, isRelated_id_iff] at this
  rwa [this] at hQ

/-- A diffeomorphism relates `P` to `Q` exactly when its inverse relates `Q` to `P`. -/
theorem isRelated_symm_iff (Φ : M ≃ₘ⟮I, J⟯ N) :
    IsRelated Φ.symm.toContMDiffMap Q P ↔ IsRelated Φ.toContMDiffMap P Q :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- The restriction of a multivector field on `M` to an open subset `U`. -/
def restrict (P : MultivectorField I M k) (U : TopologicalSpace.Opens M) :
    MultivectorField I U k :=
  P.mpullback ⟨Subtype.val, contMDiff_subtypeVal⟩ isLocalDiffeomorph_subtype_val

/-- The restriction to an open subset is the pullback along its inclusion. -/
theorem restrict_def (P : MultivectorField I M k) (U : TopologicalSpace.Opens M) :
    P.restrict U = P.mpullback (⟨Subtype.val, contMDiff_subtypeVal⟩ : C^∞⟮I, U; I, M⟯)
      isLocalDiffeomorph_subtype_val :=
  (rfl)

/-- The inclusion of an open subset `U` relates the restriction of `P` to `P`. -/
theorem isRelated_restrict (P : MultivectorField I M k) (U : TopologicalSpace.Opens M) :
    IsRelated (⟨Subtype.val, contMDiff_subtypeVal⟩ : C^∞⟮I, U; I, M⟯) (P.restrict U) P :=
  isRelated_mpullback _ P

/-- The restriction of `P` to an open subset `U` has the same values as `P`: the tangent spaces of
`U` and `M` at a point `x` of `U` are the same, see `TauCeti.Manifold.tangentSpaceOpenEquiv`. -/
@[simp]
theorem restrict_apply (P : MultivectorField I M k) (U : TopologicalSpace.Opens M) (x : U)
    (α : Fin k → (TangentSpace I x →L[ℝ] ℝ)) : P.restrict U x α = P x α := by
  refine Eq.trans (congrArg _ (funext fun i ↦ ?_)) (isRelated_iff.1 (P.isRelated_restrict U) x α)
  ext v
  exact (congrArg (α i) (Manifold.mfderiv_subtype_val_apply x v)).symm

end MPullback

end TauCeti.MultivectorField
