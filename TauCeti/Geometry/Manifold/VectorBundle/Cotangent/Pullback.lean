/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Rel
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Relation
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Pulling back sets of covectors

For a `C^n` map `f : X → Y`, the pullback of a subset of `T*Y` consists of all covectors
`(x, η ∘ D f(x))` with `(f x, η)` in the subset. This is the inverse image under the
cotangent relation `TauCeti.CotangentBundle.cotangentRel` of `f`. In particular, a nonzero
covector can pull back to zero. The pullback of a set invariant under a scalar is invariant under it
(`ContMDiffMap.smul_mem_covectorPullback`), and the pullback of `Γ` contains no zero covector if no
covector of `Γ` pulls back to zero (`ContMDiffMap.ne_zero_of_mem_covectorPullback`).

At points where `f` is not differentiable, `mfderiv` is zero. For `n ≠ 0`, the chain rule
gives `ContMDiffMap.covectorPullback_comp`. If every covector of a set `Γ`
over the image of `g ∘ f` pulls back nontrivially, then every covector of `g.covectorPullback Γ`
over the image of `f` pulls back nontrivially along `f`
(`ContMDiffMap.comp_mfderiv_ne_zero_of_comp`). Nonzero covectors pull back nontrivially along a
map whose differential is surjective (`ContMDiffMap.comp_mfderiv_ne_zero_of_surjective`), and
precomposing with such a map preserves nonvanishing of pullbacks
(`ContMDiffMap.comp_mfderiv_comp_ne_zero_of_surjective`).
-/

public section

noncomputable section

open Bundle Function
open scoped Manifold ContDiff

namespace ContMDiffMap

open TauCeti (CotangentBundle)
open TauCeti.CotangentBundle (cotangentRel cotangentRel_iff cotangentRel_id_iff
  cotangentRel_comp_iff)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H X E' H' Y : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y]
  {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E'' H''} [TopologicalSpace Z]
  [ChartedSpace H'' Z]

variable {n : ℕ∞ω} (f : C^n⟮I, X; J, Y⟯)

/-- The **pullback of a set `Γ` of covectors** along `f`: the covectors `η ∘ D f(x)` at the points
`x` of `X`, for the covectors `η ∈ Γ` at `f x`. This set may contain zero covectors. -/
def covectorPullback (Γ : Set (CotangentBundle J Y)) : Set (CotangentBundle I X) :=
  SetRel.preimage (Set.ofPred (uncurry (cotangentRel I J f))) Γ

/-- Pulling back a set of covectors takes its preimage under the cotangent relation. -/
theorem covectorPullback_def (Γ : Set (CotangentBundle J Y)) :
    f.covectorPullback Γ = SetRel.preimage (Set.ofPred (uncurry (cotangentRel I J f))) Γ :=
  (rfl)

variable {f}

@[simp]
theorem mem_covectorPullback {Γ : Set (CotangentBundle J Y)} {p : CotangentBundle I X} :
    p ∈ f.covectorPullback Γ ↔ ∃ η : TangentSpace J (f p.proj) →L[𝕜] 𝕜,
      TotalSpace.mk (f p.proj) η ∈ Γ ∧ η ∘L mfderiv I J f p.proj = p.snd := by
  rw [covectorPullback_def, SetRel.mem_preimage]
  simp only [Set.mem_ofPred_eq, uncurry_apply_pair, cotangentRel_iff]
  constructor
  · rintro ⟨⟨y, η⟩, hη, rfl, h⟩
    exact ⟨η, hη, h.symm⟩
  · rintro ⟨η, hη, h⟩
    exact ⟨⟨_, η⟩, hη, rfl, h.symm⟩

/-- Pulling covectors back is monotone. -/
theorem covectorPullback_mono {Γ Γ' : Set (CotangentBundle J Y)} (h : Γ ⊆ Γ') :
    f.covectorPullback Γ ⊆ f.covectorPullback Γ' := by
  simp only [covectorPullback_def]
  exact SetRel.preimage_mono h

/-- If the scalar `c` maps `Γ` into itself, it maps the pullback of `Γ` into itself. In particular
the pullback of a cone of covectors is a cone. -/
theorem smul_mem_covectorPullback {Γ : Set (CotangentBundle J Y)} {c : 𝕜}
    (hc : ∀ q ∈ Γ, TotalSpace.mk q.proj (c • q.snd) ∈ Γ) {p : CotangentBundle I X}
    (hp : p ∈ f.covectorPullback Γ) : TotalSpace.mk p.proj (c • p.snd) ∈ f.covectorPullback Γ := by
  obtain ⟨η, hη, hηp⟩ := mem_covectorPullback.1 hp
  exact mem_covectorPullback.2 ⟨c • η, hc _ hη, by rw [← hηp, ContinuousLinearMap.smul_comp]⟩

/-- If every covector of `Γ` at a point `f x` pulls back nontrivially to `x`, the pullback of `Γ`
contains no zero covector. -/
theorem ne_zero_of_mem_covectorPullback {Γ : Set (CotangentBundle J Y)}
    (hN : ∀ q ∈ Γ, ∀ x, f x = q.proj → q.snd ∘L mfderiv I J f x ≠ 0) {p : CotangentBundle I X}
    (hp : p ∈ f.covectorPullback Γ) : p.snd ≠ 0 := by
  obtain ⟨η, hη, hηp⟩ := mem_covectorPullback.1 hp
  exact hηp ▸ hN _ hη p.proj rfl

/-- Pulling covectors back along the identity does not change them. -/
@[simp]
theorem covectorPullback_id (Γ : Set (CotangentBundle J Y)) :
    (ContMDiffMap.id : C^n⟮J, Y; J, Y⟯).covectorPullback Γ = Γ := by
  rw [covectorPullback_def, ContMDiffMap.coe_id]
  refine Eq.trans ?_ (SetRel.preimage_id Γ)
  congr 1
  ext ⟨p, q⟩
  rw [SetRel.mem_id, Set.mem_ofPred_eq, uncurry_apply_pair, cotangentRel_id_iff]

/-- Nonzero covectors pull back nontrivially along a map whose differential is surjective
everywhere, for instance the identity. -/
theorem comp_mfderiv_ne_zero_of_surjective (hf : ∀ x, Surjective (mfderiv I J f x))
    {Γ : Set (CotangentBundle J Y)} (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0) :
    ∀ p ∈ Γ, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0 :=
  fun p hp x _ ↦ (hf x).clm_comp_ne_zero (hΓ0 p hp)

/-- **Pulling covectors back is functorial**: pulling back along `g ∘ f` is pulling back along `g`
and then along `f`, since `η ∘ D (g ∘ f)(x) = (η ∘ D g(f x)) ∘ D f(x)`. -/
theorem covectorPullback_comp (hn : n ≠ 0) (g : C^n⟮J, Y; K, Z⟯) (f : C^n⟮I, X; J, Y⟯)
    (Γ : Set (CotangentBundle K Z)) :
    (g.comp f).covectorPullback Γ = f.covectorPullback (g.covectorPullback Γ) := by
  simp only [covectorPullback_def]
  rw [← SetRel.preimage_comp, ContMDiffMap.coe_comp]
  congr 1
  ext ⟨p, q⟩
  simp only [SetRel.mem_comp, Set.mem_ofPred_eq, uncurry_apply_pair, Relation.Comp,
    cotangentRel_comp_iff I J K p q (f.contMDiff.mdifferentiableAt hn)
      (g.contMDiff.mdifferentiableAt hn)]

/-- If every covector in `Γ` over `g (f x)` pulls back nontrivially along `g ∘ f` at `x`,
then every covector in `g.covectorPullback Γ` over `f x` pulls back nontrivially along `f`
at `x`. -/
theorem comp_mfderiv_ne_zero_of_comp (hn : n ≠ 0) (g : C^n⟮J, Y; K, Z⟯) (f : C^n⟮I, X; J, Y⟯)
    {Γ : Set (CotangentBundle K Z)}
    (hgf : ∀ p ∈ Γ, ∀ x, g.comp f x = p.proj → p.snd ∘L mfderiv I K (g.comp f) x ≠ 0) :
    ∀ p ∈ g.covectorPullback Γ, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0 := by
  rintro ⟨y, ζ⟩ hp x rfl h0
  -- `(x, ζ ∘ D f(x))` lies in `f^* (g^* Γ) = (g ∘ f)^* Γ`.
  have hmem : (TotalSpace.mk x (ζ ∘L mfderiv I J f x) : CotangentBundle I X) ∈
      (g.comp f).covectorPullback Γ := by
    rw [covectorPullback_comp hn, mem_covectorPullback]
    exact ⟨ζ, hp, rfl⟩
  -- Its witness `η` is a covector of `Γ` with `η ∘ D (g ∘ f)(x) = 0`.
  obtain ⟨η, hη, hηp⟩ := mem_covectorPullback.mp hmem
  exact hgf _ hη x rfl (hηp.trans h0)

/-- If every covector in `Γ` over `g y` pulls back nontrivially along `g` at `y` and `f` has
surjective differential everywhere, then every covector in `Γ` over `g (f x)` pulls back
nontrivially along `g ∘ f` at `x`. This holds even for `n = 0` because the nonzero pullbacks
force differentiability at the points in question. -/
theorem comp_mfderiv_comp_ne_zero_of_surjective (g : C^n⟮J, Y; K, Z⟯) (f : C^n⟮I, X; J, Y⟯)
    (hfsurj : ∀ x, Surjective (mfderiv I J f x)) {Γ : Set (CotangentBundle K Z)}
    (hg : ∀ p ∈ Γ, ∀ y, g y = p.proj → p.snd ∘L mfderiv J K g y ≠ 0) :
    ∀ p ∈ Γ, ∀ x, g.comp f x = p.proj → p.snd ∘L mfderiv I K (g.comp f) x ≠ 0 := by
  rintro ⟨z, η⟩ hp x hx
  rw [ContMDiffMap.comp_apply] at hx
  obtain rfl : g (f x) = z := hx
  have hη := hg _ hp (f x) rfl
  have hηf := (hfsurj x).clm_comp_ne_zero hη
  have hdf : MDifferentiableAt I J f x := by
    by_contra h
    exact hηf (by rw [mfderiv_zero_of_not_mdifferentiableAt h, ContinuousLinearMap.comp_zero])
  have hdg : MDifferentiableAt J K g (f x) := by
    by_contra h
    exact hη (by rw [mfderiv_zero_of_not_mdifferentiableAt h, ContinuousLinearMap.comp_zero])
  rw [ContMDiffMap.coe_comp, _root_.mfderiv_comp x hdg hdf,
    ← ContinuousLinearMap.comp_assoc]
  exact hηf

end ContMDiffMap
