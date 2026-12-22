/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.PathClass
public import TauCeti.Geometry.Manifold.Diffeomorph.Family
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Diffeotopies along paths in smooth families of diffeomorphisms

Let `f p : M ≃ₘ^n⟮J, J⟯ M`, `p ∈ P`, be a family of `C^n` diffeomorphisms, `1 ≤ n`, of a
boundaryless manifold `M`, which is jointly `C^n` in `(p, x)`, over a boundaryless parameter
manifold `P` (both modelled on complete spaces), and let `γ : [0, 1] → P` be
a `C^n` path starting at a parameter where `f` is the identity. Then the motion
`(t, x) ↦ f (γ t) x` is a diffeotopy of `M` (`TauCeti.Diffeotopy.exists_apply_eq_of_contMDiff`).

The point is the inverse: a diffeotopy is a level-preserving diffeomorphism of `[0, 1] × M`, and
its inverse `(t, y) ↦ (f (γ t))⁻¹ y` is jointly smooth because the inverses of a jointly smooth
family of diffeomorphisms form a jointly smooth family (`Diffeomorph.contMDiff_symm_family`).
Smoothness of each slice `(f (γ t))⁻¹` separately would not be enough. Paths in a family of
diffeomorphisms produced by the inverse function theorem, for instance by
`TauCeti.eventually_exists_diffeomorph_coe_eq` over an open set of parameters, thereby become
diffeotopies.

In the same way, a square `γ : [0, 1] × [0, 1] → P` of parameters gives the homotopy
`((x, t), s) ↦ f (γ (t, s)) x` between the diffeotopies along its edges `s = 0` and `s = 1`, as
soon as its edge `t = 0` stays where `f` is the identity and its edge `t = 1` where `f` is the
common final diffeomorphism (`TauCeti.Diffeotopy.isHomotopy_of_contMDiff`). If the family takes
its values in a subgroup `S` along the square, this is a homotopy through `S`
(`TauCeti.Diffeotopy.homotopicWith_of_contMDiff`).
In particular, if a family `f (a, u)` over `B × ℝ`, `B ⊇ [0, 1]`, takes its values in `S` and is
the identity on the axes `a = 0` and `u = 0`, then its edge `t ↦ f (1, t)` is homotopic through `S`
to its edge `t ↦ f (t, 1)` (`TauCeti.Diffeotopy.homotopicWith_of_contMDiff_of_apply_eq_self`).

## Main results

* `TauCeti.Diffeotopy.exists_apply_eq_of_contMDiff`: a path in a jointly smooth family of
  diffeomorphisms, starting at the identity, is a diffeotopy.
* `TauCeti.Diffeotopy.isHomotopy_of_contMDiff`, `TauCeti.Diffeotopy.homotopicWith_of_contMDiff`: a
  square in a jointly smooth family of diffeomorphisms is a homotopy of diffeotopies fixing both
  time ends, through `S` when the family takes values in `S` along the square.
* `TauCeti.Diffeotopy.homotopicWith_of_contMDiff_of_apply_eq_self`: a family over `B × ℝ` in `S`
  which is the identity on both axes joins its edge `a = 1` to its edge `u = 1` through `S`.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 8, §8.1 (isotopies and diffeotopies).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

namespace Diffeotopy

variable {E H M E' H' P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P] {n : ℕ∞ω}
  [IsManifold I' n P] [IsManifold J n M] [BoundarylessManifold I' P] [BoundarylessManifold J M]

/-- **A path in a smooth family of diffeomorphisms is a diffeotopy.** Let `M` and the parameter
manifold `P` be boundaryless, modelled on complete spaces, and let `f p`, `p ∈ P`, be
diffeomorphisms of `M` such that `(p, x) ↦ f p x` is `C^n`, `1 ≤ n`, and let `γ : [0, 1] → P` be a
`C^n` path with `f (γ 0)` the identity. Then there is a `C^n` diffeotopy of `M` whose motion is
`(t, x) ↦ f (γ t) x`. -/
theorem exists_apply_eq_of_contMDiff (f : P → M ≃ₘ^n⟮J, J⟯ M)
    (hf : ContMDiff (I'.prod J) J n fun z : P × M ↦ f z.1 z.2) (hn : 1 ≤ n)
    {γ : unitInterval → P} (hγ : ContMDiff (𝓡∂ 1) I' n γ) (hγ₀ : ∀ x, f (γ 0) x = x) :
    ∃ Φ : Diffeotopy J n M, ∀ p, Φ p = f (γ p.1) p.2 := by
  -- The level-preserving map and its inverse are the family and its inverse family along `γ`.
  have hpath : ContMDiff ((𝓡∂ 1).prod J) (I'.prod J) n fun p : unitInterval × M ↦ (γ p.1, p.2) :=
    (hγ.comp contMDiff_fst).prodMk contMDiff_snd
  let e : (unitInterval × M) ≃ₘ^n⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯ unitInterval × M :=
    { toEquiv := Equiv.prodCongrRight fun t ↦ (f (γ t)).toEquiv
      contMDiff_toFun := contMDiff_fst.prodMk (hf.comp hpath)
      contMDiff_invFun :=
        contMDiff_fst.prodMk ((Diffeomorph.contMDiff_symm_family hf hn).comp hpath) }
  exact ⟨⟨e, fun _ ↦ rfl, hγ₀⟩, fun _ ↦ rfl⟩

variable {Φ Ψ : Diffeotopy J n M}

/-- **A square in a smooth family of diffeomorphisms is a homotopy of diffeotopies.** Let `f p`,
`p ∈ P`, be diffeomorphisms of `M` such that `(p, x) ↦ f p x` is `C^n`, `1 ≤ n`, and let
`γ : [0, 1] × [0, 1] → P` be `C^n`. If the motions of `Φ` and `Ψ` are `f (γ (t, 0))` and
`f (γ (t, 1))`, `f` is the identity along the edge `t = 0` and the final diffeomorphism of `Φ`
along the edge `t = 1`, then `((x, t), s) ↦ f (γ (t, s)) x` is a homotopy from `Φ` to `Ψ` fixing
both time ends, with inverse `((x, t), s) ↦ (f (γ (t, s)))⁻¹ x` in the space variable. -/
theorem isHomotopy_of_contMDiff (f : P → M ≃ₘ^n⟮J, J⟯ M)
    (hf : ContMDiff (I'.prod J) J n fun z : P × M ↦ f z.1 z.2) (hn : 1 ≤ n)
    {γ : unitInterval × unitInterval → P} (hγ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) I' n γ)
    (hΦ : ∀ t x, Φ (t, x) = f (γ (t, 0)) x) (hΨ : ∀ t x, Ψ (t, x) = f (γ (t, 1)) x)
    (h₀ : ∀ s x, f (γ (0, s)) x = x) (h₁ : ∀ s x, f (γ (1, s)) x = Φ.final x) :
    IsHomotopy Φ Ψ (fun q ↦ f (γ (q.1.2, q.2)) q.1.1)
      (fun q ↦ (f (γ (q.1.2, q.2))).symm q.1.1) := by
  have hq : ContMDiff ((J.prod (𝓡∂ 1)).prod (𝓡∂ 1)) (I'.prod J) n
      fun q : (M × unitInterval) × unitInterval ↦ (γ (q.1.2, q.2), q.1.1) :=
    (hγ.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)).prodMk
      (contMDiff_fst.comp contMDiff_fst)
  refine isHomotopy_iff.2 ⟨hf.comp hq, fun p ↦ by
    rw [cylinderMap_apply, hΦ], fun p ↦ by rw [cylinderMap_apply, hΨ], fun x s ↦ h₀ s x,
    fun x s ↦ h₁ s x, (Diffeomorph.contMDiff_symm_family hf hn).comp hq, fun x t s ↦ ?_,
    fun x t s ↦ ?_⟩
  · exact (f (γ (t, s))).symm_apply_apply x
  · exact (f (γ (t, s))).apply_symm_apply x

/-- **A square in a smooth family of diffeomorphisms in `S` is a homotopy through `S`.** With the
hypotheses of `TauCeti.Diffeotopy.isHomotopy_of_contMDiff`, if moreover `f (γ (t, s))` lies in the
subgroup `S` for all `t` and `s`, then `Φ` and `Ψ` are homotopic through `S`. -/
theorem homotopicWith_of_contMDiff {S : Subgroup (M ≃ₘ^n⟮J, J⟯ M)} (f : P → M ≃ₘ^n⟮J, J⟯ M)
    (hf : ContMDiff (I'.prod J) J n fun z : P × M ↦ f z.1 z.2) (hn : 1 ≤ n)
    {γ : unitInterval × unitInterval → P} (hγ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) I' n γ)
    (hΦ : ∀ t x, Φ (t, x) = f (γ (t, 0)) x) (hΨ : ∀ t x, Ψ (t, x) = f (γ (t, 1)) x)
    (h₀ : ∀ s x, f (γ (0, s)) x = x) (h₁ : ∀ s x, f (γ (1, s)) x = Φ.final x)
    (hS : ∀ t s, f (γ (t, s)) ∈ S) : HomotopicWith S Φ Ψ :=
  homotopicWith_iff.2
    ⟨_, _, isHomotopy_of_contMDiff f hf hn hγ hΦ hΨ h₀ h₁, fun t s ↦ ⟨_, hS t s, rfl⟩⟩

/-- **The far edges of a family which is the identity on the axes are homotopic.** Let `B` be an
open set of reals containing `[0, 1]`, and let `f (a, u)`, `(a, u) ∈ B × ℝ`, be diffeomorphisms of
`M` in a subgroup `S`, jointly `C^n` in `((a, u), x)`, `1 ≤ n ≤ ∞`, which are the identity on the
axes `a = 0` and `u = 0`. If the motion of `Φ` is `t ↦ f (1, t)` and the motion of `Ψ` is
`t ↦ f (t, 1)`, then `Φ` and `Ψ` are homotopic through `S`. -/
theorem homotopicWith_of_contMDiff_of_apply_eq_self {S : Subgroup (M ≃ₘ^n⟮J, J⟯ M)}
    {B : TopologicalSpace.Opens ℝ} (hB : Set.Icc (0 : ℝ) 1 ⊆ B) (f : B × ℝ → M ≃ₘ^n⟮J, J⟯ M)
    (hf : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod J) J n fun z : (B × ℝ) × M ↦ f z.1 z.2)
    (hn : 1 ≤ n) (hn' : n ≤ ∞) (hfS : ∀ p, f p ∈ S)
    (hf₀ : ∀ p : B × ℝ, (p.1 : ℝ) = 0 ∨ p.2 = 0 → ∀ x, f p x = x)
    (hΦ : ∀ (t : unitInterval) x, Φ (t, x) = f (⟨1, hB unitInterval.one_mem⟩, t) x)
    (hΨ : ∀ (t : unitInterval) x, Ψ (t, x) = f (⟨t, hB t.property⟩, 1) x) :
    HomotopicWith S Φ Ψ := by
  -- Both edges are homotopic to the diagonal path `t ↦ f (t, t)`: the squares
  -- `f (1 - s + s t, t)` and `f (t, (1 - s) t + s)` keep their edge `t = 0` on the axes and their
  -- edge `t = 1` at `f (1, 1)`.
  have hval : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      fun q : unitInterval × unitInterval ↦ ((q.1 : ℝ), (q.2 : ℝ)) :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  have hmem (t s : unitInterval) : 1 - (s : ℝ) + s * t ∈ B := by
    have := unitInterval.nonneg t
    have := unitInterval.le_one t
    have := unitInterval.nonneg s
    have := unitInterval.le_one s
    exact hB ⟨by nlinarith, by nlinarith⟩
  -- The diagonal path `t ↦ f (t, t)`.
  let γ : unitInterval → B × ℝ := fun t ↦ (⟨t, hB t.property⟩, t)
  have hγ : ContMDiff (𝓡∂ 1) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ γ :=
    ((ContMDiff.subtypeVal_comp_iff B _).1 contMDiff_subtypeVal_Icc).prodMk
      contMDiff_subtypeVal_Icc
  obtain ⟨Δ, hΔ⟩ := exists_apply_eq_of_contMDiff f hf hn (hγ.of_le hn') (hf₀ _ (Or.inr rfl))
  have hΔγ (t : unitInterval) x : Δ (t, x) = f (⟨t, hB t.property⟩, t) x := hΔ (t, x)
  have hfin : Φ.final = f (⟨1, hB unitInterval.one_mem⟩, 1) :=
    _root_.Diffeomorph.ext fun x ↦ by rw [final_apply, hΦ, Set.Icc.coe_one]
  -- From `t ↦ f (1, t)` to the diagonal, through `t ↦ f (1 - s + s t, t)`.
  have h₁ : HomotopicWith S Φ Δ := by
    refine homotopicWith_of_contMDiff f hf hn
      (γ := fun q ↦ (⟨1 - q.2 + q.2 * q.1, hmem q.1 q.2⟩, q.1)) ?_ (fun t x ↦ ?_) (fun t x ↦ ?_)
      (fun s x ↦ hf₀ _ (Or.inr (by simp)) x) (fun s x ↦ ?_) fun t s ↦ hfS _
    · refine (((ContMDiff.subtypeVal_comp_iff B _).1 ?_).prodMk
        (contMDiff_fst.comp hval)).of_le hn'
      exact (contMDiff_const.sub (contMDiff_snd.comp hval)).add
        ((contMDiff_snd.comp hval).mul (contMDiff_fst.comp hval))
    · simp [hΦ]
    · simp [hΔγ]
    · simp [hfin]
  -- From the diagonal to `t ↦ f (t, 1)`, through `t ↦ f (t, (1 - s) t + s)`.
  have h₂ : HomotopicWith S Δ Ψ := by
    refine homotopicWith_of_contMDiff f hf hn
      (γ := fun q ↦ (⟨q.1, hB q.1.property⟩, (1 - q.2) * q.1 + q.2)) ?_ (fun t x ↦ ?_)
      (fun t x ↦ ?_) (fun s x ↦ hf₀ _ (Or.inl (by simp)) x) (fun s x ↦ ?_) fun t s ↦ hfS _
    · refine (((ContMDiff.subtypeVal_comp_iff B _).1 (contMDiff_fst.comp hval)).prodMk
        ?_).of_le hn'
      exact ((contMDiff_const.sub (contMDiff_snd.comp hval)).mul
        (contMDiff_fst.comp hval)).add (contMDiff_snd.comp hval)
    · simp [hΔγ]
    · simp [hΨ]
    · simp [final_apply, hΔγ]
  exact h₁.trans h₂ hn'

end Diffeotopy

end TauCeti
