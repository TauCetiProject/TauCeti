/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.AnalyticFamily
public import TauCeti.Analysis.Complex.AppellHumbert.Pullback

/-!
# Sections of a pull-back along `[c]` that are invariant under torsion translations

Let `φ` be an analytic `L`-periodic family of complex points of a reduced scheme `X` over `O` with
dense image, along which sections `s i` of `M` have theta coordinates `θ` of type `D`, and let
`f : X ⟶ X` move `φ w` to `φ (c • w)`, as multiplication by `c` does on a uniformized abelian
scheme. Along `φ`, the pulled-back sections `Λ' (s i)` have the theta coordinates `θ (c • w)` of the
datum `D` pulled back along multiplication by `c`, so every section of the pull-back `M'` has a
theta evaluation of that type. If a section `ω` of `M'` is fixed by lifts of the translations by
`c⁻¹ • l`, `l ∈ L`, that fix the pulled-back sections, its theta evaluation is `F (c • w)` for a
theta function `F` of type `D`; and `Λ' t = r • ω` as soon as `t` has theta evaluation `r • F`,
because theta evaluation along a dense family is injective on a reduced scheme.

Together with
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_mem_span_apply_eq` this shows that, over a
valuation ring, the trace over the `c`-torsion of a section of `[c]^* M` is the pull-back of a
section in the span of the coordinates: the step of AbelianSchemesWithThetaStructures 6.4 that
passes the spanning from the arc to its special fibre.

## Main results

* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.thetaEval_pullback_of_isSectionLift`: theta
  evaluation along pulled-back theta coordinates.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_mem_thetaSpace_forall_apply_eq`

## Provenance

Written for AbelianSchemesWithThetaStructures 6.4 in the ShortGRH roadmap, after
`New.ThetaObject.TorusModel.pullSections_eq_smul_of_theta` and the periodicity step of
`New.ThetaObject.TorusModel.sum_pullSections_translation_mem_map_span` in
`src/Lib/Shimura/IntegralModel/UniversalFamily.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), which evaluate along `z ↦ expMap (z / c)`;
here the evaluation is along `φ` itself, with the pulled-back datum.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.HasThetaCoordinates

open SchemePointTopology

section Pullback

variable {X X' : Scheme.{0}} {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] {L : Submodule ℤ V} {L' : Submodule ℤ V'}
  {M : X.Modules} {ι : Type*} {s : ι → Γ(M, ⊤)} {φ : V → (Spec (.of ℂ) ⟶ X)}
  {D : AppellHumbertData L} {θ : V → ι → ℂ} {f : X' ⟶ X} {M' : X'.Modules}
  {Λ' : Γ(M, ⊤) → Γ(M', ⊤)} {φ' : V' → (Spec (.of ℂ) ⟶ X')}

/-- Along the pulled-back theta coordinates, the theta evaluation of `Λ' t` at `w` is that of `t`
at `A w`, when the coordinates `θ` have no common zero. -/
theorem thetaEval_pullback_of_isSectionLift (h : HasThetaCoordinates M s φ D θ)
    (hΛ' : f.IsSectionLift M M' Λ') (A : V' →L[ℂ] V) (hA : Set.MapsTo A L' L)
    (hf : ∀ w, φ' w ≫ f = φ (A w)) (hθ : ∀ z, ∃ i, θ z i ≠ 0) (t : Γ(M, ⊤)) (w : V') :
    (h.pullback_of_isSectionLift hΛ' A hA hf).thetaEval (Λ' t) w = h.thetaEval t (A w) := by
  have h' := h.pullback_of_isSectionLift hΛ' A hA hf
  obtain ⟨κ, -, hκ⟩ := exists_thetaEval_apply_eq_mul hΛ' h h' (⇑A) hf
  obtain ⟨i, hi⟩ := hθ (A w)
  have h1 := hκ (s i) w
  rw [show h'.thetaEval (Λ' (s i)) w = θ (A w) i from h'.thetaEval_section i w,
    h.thetaEval_section] at h1
  rw [hκ, (mul_eq_right₀ hi).1 h1.symm, one_mul]

end Pullback

variable {O : Type} [CommRing O] [Algebra O ℂ] {X : Scheme.{0}} [X.Over (Spec (.of O))]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  {φ : V → Points (R := ℂ) (X ↘ Spec (.of O))} {M : X.Modules} {ι : Type*}
  {s : ι → Γ(M, ⊤)} {D : AppellHumbertData L} {θ : V → ι → ℂ}

/-- **Invariant sections of a pull-back along `[c]` are theta functions.** Let `φ` be an analytic
`L`-periodic family of complex points over `O` with dense image in a reduced `X`, along which
sections `s i` of `M` have theta coordinates `θ` of type `D`. Let `f : X ⟶ X` send `φ w` to
`φ (c • w)`, with a lift `Λ'` from `M` to `M'`, and for `l ∈ L` let `g l` send `φ w` to
`φ (w + c⁻¹ • l)`, with lifts `Ψ l` that fix every `Λ' t`. If a section `ω` of `M'` is fixed by
every `Ψ l`, there is a theta function `F` of type `D` such that `Λ' t = r • ω` whenever `t` has
theta evaluation `r • F`. -/
theorem exists_mem_thetaSpace_forall_apply_eq [IsReduced X] (hφ : ∀ z, IsAnalyticFamilyAt φ z)
    (hL : ∀ (l : L) (z : V), φ (z + l) = φ z)
    (h : HasThetaCoordinates M s (fun z ↦ (φ z).val) D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (hd : Dense (Set.range fun z ↦ (φ z).val (IsLocalRing.closedPoint ℂ))) {c : ℕ} (hc : c ≠ 0)
    {f : X ⟶ X} (hf : ∀ w, (φ w).val ≫ f = (φ ((c : ℂ) • w)).val) {M' : X.Modules}
    [SheafOfModules.isInvertible X M'] {Λ' : Γ(M, ⊤) → Γ(M', ⊤)} (hΛ' : f.IsSectionLift M M' Λ')
    {g : L → (X ⟶ X)} (hg : ∀ l w, (φ w).val ≫ g l = (φ (w + (c : ℂ)⁻¹ • (l : V))).val)
    {Ψ : L → Γ(M', ⊤) → Γ(M', ⊤)} (hΨ : ∀ l, (g l).IsSectionLift M' M' (Ψ l))
    (hΨΛ : ∀ l t, Ψ l (Λ' t) = Λ' t) {ω : Γ(M', ⊤)} (hω : ∀ l, Ψ l ω = ω) :
    ∃ F ∈ D.thetaSpace, ∀ (t : Γ(M, ⊤)) (r : O),
      h.thetaEval t = algebraMap O ℂ r • F → Λ' t = r • ω := by
  -- Along `φ`, the sections `Λ' (s i)` have the theta coordinates `θ (c • w)`, of the type of `D`
  -- pulled back along multiplication by `c`.
  set A : V →L[ℂ] V := (c : ℂ) • ContinuousLinearMap.id ℂ V
  have hAw (w : V) : A w = (c : ℂ) • w := rfl
  have hA : Set.MapsTo A L L := fun l hl ↦ by
    rw [SetLike.mem_coe, hAw, Nat.cast_smul_eq_nsmul]
    exact L.nsmul_mem hl c
  have h' := h.pullback_of_isSectionLift hΛ' A hA hf
  have hF' := thetaEval_mem_thetaSpace_of_isAnalyticFamilyAt hφ hL h' (fun w ↦ hθ (A w)) ω
  have hev := h.thetaEval_pullback_of_isSectionLift hΛ' A hA hf hθ
  have hc' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc
  have hAinv (z : V) : A ((c : ℂ)⁻¹ • z) = z := by
    rw [hAw, smul_smul, mul_inv_cancel₀ hc', one_smul]
  set F' := h'.thetaEval ω
  -- `F'` is invariant under the translations by `c⁻¹ • l`, up to the factor of `D` at `c • w`
  have hinv (l : L) (w : V) :
      F' (w + (c : ℂ)⁻¹ • (l : V)) = D.factor l (A w) * F' w := by
    obtain ⟨κ, -, hκ⟩ := exists_thetaEval_apply_eq_mul (hΨ l) h' h'
      (fun w ↦ w + (c : ℂ)⁻¹ • (l : V)) (hg l)
    obtain ⟨i, hi⟩ := hθ (A w)
    have hAl : A (w + (c : ℂ)⁻¹ • (l : V)) = A w + l := by rw [map_add, hAinv]
    have hθl := AppellHumbertData.apply_add_of_mem_thetaSpace (h.mem_thetaSpace i) l (A w)
    have h1 := hκ (Λ' (s i)) w
    rw [hΨΛ, show h'.thetaEval (Λ' (s i)) w = θ (A w) i from h'.thetaEval_section i w,
      show h'.thetaEval (Λ' (s i)) (w + (c : ℂ)⁻¹ • (l : V)) =
        θ (A (w + (c : ℂ)⁻¹ • (l : V))) i from h'.thetaEval_section i _, hAl, hθl,
      ← mul_assoc] at h1
    have hκf : κ w * D.factor l (A w) = 1 := (mul_eq_right₀ hi).1 h1.symm
    have h2 := hκ ω w
    rw [hω] at h2
    calc F' (w + (c : ℂ)⁻¹ • (l : V))
        = κ w * D.factor l (A w) * F' (w + (c : ℂ)⁻¹ • (l : V)) := by rw [hκf, one_mul]
      _ = D.factor l (A w) * (κ w * F' (w + (c : ℂ)⁻¹ • (l : V))) := by ring
      _ = D.factor l (A w) * F' w := by rw [← h2]
  refine ⟨fun z ↦ F' ((c : ℂ)⁻¹ • z), (AppellHumbertData.mem_thetaSpace_iff _).2
    ⟨(AppellHumbertData.differentiable_of_mem_thetaSpace hF').comp
      (differentiable_id.const_smul _), fun l z ↦ ?_⟩, fun t r ht ↦ ?_⟩
  · rw [smul_add, hinv, hAinv]
  · refine h'.thetaEval_injective hd (funext fun w ↦ ?_)
    rw [hev, ht, h'.thetaEval_base_smul (φ w).property, Pi.smul_apply, smul_eq_mul]
    rw [hAw, smul_smul, inv_mul_cancel₀ hc', one_smul]

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
