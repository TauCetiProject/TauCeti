/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet
import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Newton.Existence
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.SlopeSpace.Existence
import TauCeti.Analysis.Normed.Field.Completion
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.RingTheory.Valuation.ZPow

/-!
# Decent representatives of the classes in `B(G)`

Let `E` be a nonarchimedean local field of any characteristic, `Breve E` the completion of its
maximal unramified extension, with its Frobenius `σ`, and `π` a uniformizer of `E`. Let `G` be a
smooth affine group over `E`, for instance a reductive group. This file shows that every element of
Kottwitz's set `B(G)` is the class of a decent point, that is, of a `b ∈ G(Breve E)` with
`b σ(b) ⋯ σ^(r-1)(b) = l(π)` for some `r > 0` and a cocharacter `l` which `σ ^ r` fixes
(`TauCeti.IsDecentPoint`). The representative may be chosen decent of every period divisible by some
`r₀ > 0`. A decent point of period `r` is a point over the unramified extension `E_r` of degree `r`,
so `B(G)` is the union of the images of the sets `G(E_r)`.

Decent representatives are the input for the construction of the algebraic `σ`-centralizer in
`TauCeti.NumberTheory.LocalField.Unramified.SigmaCentralizer`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.exists_isDecentPoint_mul_mul_mapValue_inv`: every
  `b ∈ G(Breve E)` is `σ`-conjugate to a decent point.
* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.exists_mk_eq_and_isDecentPoint`: every class in
  `B(G)` has a representative which is decent of every period divisible by some `r₀ > 0`.
* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.exists_mk_mapValue_eq_and_isDecentPoint`: this
  representative is a point over `E_r`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.3.
* M. Rapoport, T. Zink, *Period Spaces for p-divisible Groups*, Annals of Mathematics Studies 141
  (1996), §1.7–1.9.
-/

public section

open UniformSpace ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

variable {E H : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H] [Algebra.Smooth E H]
  {π : 𝒪[E]} {ϖ : (Breve E)ˣ}

/-- **Every point is `σ`-conjugate to a decent point.** Let `G = Spec H` be a smooth affine group
over a nonarchimedean local field `E`, and let `π` be a uniformizer of `E`. For every
`b ∈ G(Breve E)` there is `g ∈ G(Breve E)` such that `g b σ(g)⁻¹` is decent for `π`. -/
theorem exists_isDecentPoint_mul_mul_mapValue_inv (hπ : Irreducible π)
    (hϖ : (ϖ : Breve E) = algebraMap E (Breve E) π) (b : WithConv (H →ₐ[E] Breve E)) :
    ∃ (g : WithConv (H →ₐ[E] Breve E)) (r : ℕ)
      (l : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)),
      IsDecentPoint (frobenius E) ϖ
        (g * b * (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E) g)⁻¹) r l := by
  -- `Breve E` is complete for a nontrivial absolute value, because `π` has norm less than `1`.
  let : NontriviallyNormedField (Unramified E) := .ofNormNeOne
    ⟨algebraMap E (Unramified E) π, by simpa using hπ.ne_zero, by
      rw [algebraicExtensionNormedField_norm_algebraMap]
      exact_mod_cast ((normalizedAbsoluteValue_lt_one_iff _).2
        (Valuation.integer.v_irreducible_lt_one hπ)).ne⟩
  have hcoe : ⇑(algebraMap (Unramified E) (Breve E)) = ((↑) : Unramified E → Breve E) := by
    ext x
    rw [Completion.algebraMap_def, Algebra.algebraMap_self, RingHom.id_apply]
  refine TauCeti.exists_isDecentPoint_mul_mul_mapValue_inv (L := Breve E) (K := Unramified E)
    (H := H) (v := valuation (Breve E)) b (hϖ ▸ AlgHomClass.commutes _ _) frobenius_valuation_eq
    (hϖ ▸ hπ.valuation_algebraMap_breve_lt_one.ne) ?_ (fun x hx ↦ ?_) ?_ ?_
  · rw [hcoe, periodicPts_frobenius]
  · rw [periodicPts_frobenius, ← isAlgebraic_iff_mem_range_coe]
    exact (hx.isIntegral.isAlgebraic).restrictScalars E
  · rw [hcoe]
    exact Completion.denseRange_coe
  · rw [hϖ]
    exact iSup_slopeSpace_semilinearEndOfPoint_eq_top hπ H b

namespace KottwitzSet

/-- **Existence of decent representatives.** Let `G = Spec H` be a smooth affine group over a
nonarchimedean local field `E`, and let `π` be a uniformizer of `E`. Every class in `B(G)` has a
representative `b` which is decent for `π` of every sufficiently divisible period: there is `r₀ > 0`
such that `b` is decent of period `r` for every positive multiple `r` of `r₀`. -/
theorem exists_mk_eq_and_isDecentPoint (hπ : Irreducible π)
    (hϖ : (ϖ : Breve E) = algebraMap E (Breve E) π) (c : KottwitzSet E H) :
    ∃ (b : WithConv (H →ₐ[E] Breve E)) (r₀ : ℕ), MonoidHom.TwistedConjClasses.mk _ b = c ∧
      0 < r₀ ∧ ∀ r, 0 < r → r₀ ∣ r → ∃ l, IsDecentPoint (frobenius E) ϖ b r l := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  obtain ⟨g, r₀, l, h⟩ := exists_isDecentPoint_mul_mul_mapValue_inv hπ hϖ b
  refine ⟨_, r₀, MonoidHom.TwistedConjClasses.mk_eq_mk_iff.2 ⟨g, rfl⟩, h.pos, ?_⟩
  rintro _ hr ⟨n, rfl⟩
  have hfix : (frobenius E ^ r₀) (ϖ : Breve E) = ϖ := hϖ ▸ AlgHomClass.commutes _ _
  exact ⟨_, h.mul_period hfix (Nat.pos_of_mul_pos_left hr)⟩

/-- **Decent representatives over unramified extensions.** Let `G = Spec H` be a smooth affine group
over a nonarchimedean local field `E`, and let `π` be a uniformizer of `E`. For every class in
`B(G)` there is `r₀ > 0` such that for every positive multiple `r` of `r₀`, the class is represented
by a point of `G(E_r)`, for the unramified extension `E_r` of `E` of degree `r`, which is decent of
period `r` for `π`. -/
theorem exists_mk_mapValue_eq_and_isDecentPoint (hπ : Irreducible π)
    (hϖ : (ϖ : Breve E) = algebraMap E (Breve E) π) (c : KottwitzSet E H) :
    ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r, 0 < r → r₀ ∣ r →
      ∃ (b₀ : WithConv (H →ₐ[E] unramifiedExtension E (AlgebraicClosure E) r))
        (l : Breve E ⊗[E] H →ₐc[Breve E] LaurentPolynomial (Breve E)),
        MonoidHom.TwistedConjClasses.mk _
            (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀) = c ∧
          IsDecentPoint (frobenius E) ϖ
            (AlgHom.mapValue (unramifiedExtensionEmbedding E r) b₀) r l := by
  obtain ⟨b, r₀, hb, hr₀, h⟩ := exists_mk_eq_and_isDecentPoint hπ hϖ c
  refine ⟨r₀, hr₀, fun r hr hdvd ↦ ?_⟩
  obtain ⟨l, hl⟩ := h r hr hdvd
  -- A decent point of period `r` is fixed by `σ ^ r`.
  obtain ⟨b₀, rfl⟩ := (AlgHom.mem_mrange_mapValue_iff_mapValue_eq
    (unramifiedExtensionEmbedding E r).injective (τ := (frobenius E ^ r : Breve E ≃ₐ[E] Breve E))
    (fixedPoints_frobenius_pow hr.ne')).2 (hl.mapValue_pow_eq_self (hϖ ▸ AlgHomClass.commutes _ _)
      fun n hn x hx ↦ (valuation (Breve E)).eq_zero_of_apply_eq_zpow_mul
        (σ := ⇑(frobenius E ^ r)) (fun y ↦ by
          rw [frobenius_eq_galAction, ← map_pow, galAction_valuation_eq])
        (hϖ ▸ hπ.valuation_algebraMap_breve_lt_one.ne) hn hx)
  exact ⟨b₀, l, hb, hl⟩

end KottwitzSet

end TauCeti.MaxUnramifiedCompletion
