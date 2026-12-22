/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ConstantTerm.Expansion
import TauCeti.MeasureTheory.Integral.AddChar
import TauCeti.NumberTheory.NumberField.Global.Adeles.Annihilator

/-!
# Sums of constant terms over classes with prescribed pairings

Let `V = (J, x)` be a hermitian space with an adelic frame over a CM field `E` containing primitive
fourth and seventh roots of unity, `deg` a degree on the coordinates with `J r r' = 0` unless
`deg r + deg r' = 0`, and `θ` a bounded form on `𝒮(V)` invariant under the rational vectors of `V`.
By
`TauCeti.FramedHermitianSpace.hasSum_constantTerm_out`, `θ(f)` is the sum of the constant terms of
`f` over the rational vectors modulo those of degree `≥ 0`.

Let `Z` be a subspace of the vectors of positive degree and `T` a rational vector. This file shows
that the constant terms at the classes `γ` with `⟨γ, z⟩ = ⟨T, z⟩` for all `z ∈ Z` have sum the mean
of `θ(ϱ(x⁻¹ a) ϱ(x⁻¹ T) f)` over the adelic points `a` of `Z` modulo the rational ones. The mean
does not involve `deg`: all degrees for which `Z` has positive degree give the same sum.

Translation by `a` multiplies the constant term at `γ` by the character `β_s(x⁻¹ γ, x⁻¹ a)²` of
`Z(𝔸) / Z(E)`. This character is trivial exactly when `γ` is orthogonal to `Z`, so the mean of the
expansion of `θ(ϱ(x⁻¹ a) f)` keeps the terms at those classes. The case of general `T` follows by
translation.

## Main results

* `TauCeti.FramedHermitianSpace.forall_adelicHeisenbergDatum_sq_eq_one_iff`: the characters
  `β_s(x⁻¹ γ, x⁻¹ a)²` of the adelic points of `Z` detect orthogonality to `Z`.
* `TauCeti.FramedHermitianSpace.constantTerm_dataHeisenbergRep`,
  `TauCeti.FramedHermitianSpace.constantTerm_algebraMap_comp_dataHeisenbergRep`: the constant terms
  of a translate of `f`.
* `TauCeti.FramedHermitianSpace.tsum_constantTerm_orthogonal_eq_subspaceMean`: the sum over the
  classes orthogonal to `Z`.
* `TauCeti.FramedHermitianSpace.tsum_constantTerm_congr_eq_subspaceMean`: the sum over the classes
  with the same pairings with `Z` as `T`.

## References

Adapted from `New.Grading.tsum_constTerm_agreesWithStringMap` and
`New.Grading.constTerm_homHeisenbergOp_formAdjoint` in `src/Lib/Weil/Periods/ConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the space
is a space of graded homomorphisms, `T` is the string map and the condition is equality with `T` at
the entries `(b, a)` with `max(grade b, 0) < grade a`; here it is equality of the pairings with an
arbitrary subspace of positive degree.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

/-! ### The characters of the adelic points of a subspace -/

section Character

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} (V : FramedHermitianSpace E s)

/-- A rational vector `γ` is orthogonal to a subspace `Z` exactly when `β_s(x⁻¹ γ, x⁻¹ a)² = 1` for
every adelic point `a` of `Z`. -/
theorem forall_adelicHeisenbergDatum_sq_eq_one_iff (t : E) (ht : t ∈ skewAdjoint E) (ht₀ : t ≠ 0)
    {Z : Submodule E (n → E)} {γ : n → E} :
    (∀ a : Z.adelicPoints, adelicHeisenbergDatum n t ht s (V.rationalVectors γ)
      (V.adelicPointsFrameCoords Z a) ^ 2 = 1) ↔ ∀ z ∈ Z, V.gramForm γ z = 0 := by
  simp only [adelicPointsFrameCoords_apply, adelicHeisenbergDatum_rationalVectors_sq_eq_one_iff,
    ContinuousAddEquiv.apply_symm_apply]
  have hz (z : n → E) : V.gramForm γ z = ∑ i, (star γ ᵥ* V.gram) i * z i := by
    rw [gramForm_apply, dotProduct_mulVec, dotProduct]
  constructor
  · intro h z hzZ
    by_contra hne
    -- The character `c ↦ ψ(2t (γ* J z) c)` of `𝔸` would be trivial.
    refine isPrimitive_adeleAddChar (K := E) (a := algebraMap E 𝔸[E] (2 * t * V.gramForm γ z))
      ((map_ne_zero _).2 (mul_ne_zero (mul_ne_zero two_ne_zero ht₀) hne)) ?_
    ext c
    have := h ⟨c • fun i ↦ algebraMap E 𝔸[E] (z i),
      Z.adelicPoints.smul_mem c (Submodule.algebraMap_comp_mem_adelicPoints hzZ)⟩
    rw [AddChar.mulShift_apply, one_apply, ← this, hz]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
    congr 3 with i
    ring
  · rintro h ⟨a, ha⟩
    let ℓ : (n → 𝔸[E]) →ₗ[𝔸[E]] 𝔸[E] :=
      Fintype.linearCombination 𝔸[E] fun i ↦ algebraMap E 𝔸[E] (2 * t * (star γ ᵥ* V.gram) i)
    have hℓ (b : n → 𝔸[E]) :
        ℓ b = ∑ i, algebraMap E 𝔸[E] (2 * t * (star γ ᵥ* V.gram) i) * b i := by
      simp only [ℓ, Fintype.linearCombination_apply, smul_eq_mul, mul_comm]
    have hker : Z.adelicPoints ≤ LinearMap.ker ℓ := Submodule.adelicPoints_le_iff.2 fun z hzZ ↦ by
      rw [LinearMap.mem_ker, hℓ]
      simp only [← map_mul, ← map_sum, mul_assoc, ← Finset.mul_sum, ← hz, h z hzZ, mul_zero,
        map_zero]
    rw [← hℓ, LinearMap.mem_ker.1 (hker ha), AddChar.map_zero_eq_one]

end Character

/-! ### Partial sums of the expansion -/

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} (V : FramedHermitianSpace E s) {deg : n → ℤ}
  {Φ : CMType E} (W : WeilData Φ) (hdeg : ∀ r r', deg r + deg r' ≠ 0 → V.gram r r' = 0)
  {θ : W.spaceOfData s →L[ℂ] ℂ}
  (hθ : ∀ γ f, θ (W.dataHeisenbergRep s (V.rationalVectors γ) f) = θ f)
  [MeasurableSpace ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)]
  [BorelSpace ((posDegreeSubspace E deg).adelicPoints ⧸ (posDegreeSubspace E deg).rationalPoints)]
  (ν : Measure ((posDegreeSubspace E deg).adelicPoints ⧸
    (posDegreeSubspace E deg).rationalPoints)) [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {Z : Submodule E (n → E)} [MeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
  [BorelSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
  (ν' : Measure (Z.adelicPoints ⧸ Z.rationalPoints))
  [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]

/-- Translating `f` by an adelic point `a` of positive degree multiplies the constant term at `w` by
`β_s(x⁻¹ w, x⁻¹ a)²`. -/
theorem constantTerm_dataHeisenbergRep {a : n → 𝔸[E]}
    (ha : a ∈ (posDegreeSubspace E deg).adelicPoints) (w : n → 𝔸[E]) (f : W.spaceOfData s) :
    V.constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν w
        (W.dataHeisenbergRep s (V.frameCoords.symm a) f) =
      adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s (V.frameCoords.symm w)
        (V.frameCoords.symm a) ^ 2 * V.constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν w f := by
  rw [constantTerm_eq_subspaceMean, constantTerm_eq_subspaceMean,
    HeisenbergDatum.Representation.apply_apply_comm, map_smul, smul_eq_mul,
    V.subspaceMean_apply_dataHeisenbergRep W _ _ ν ha]

omit [IsProbabilityMeasure ν] [ν.IsAddRightInvariant] in
/-- Translating `f` by a rational vector `T` shifts the constant terms at rational vectors by
`T`. -/
theorem constantTerm_algebraMap_comp_dataHeisenbergRep [IsFiniteMeasure ν] (γ T : n → E)
    (f : W.spaceOfData s) :
    V.constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν (algebraMap E 𝔸[E] ∘ γ)
        (W.dataHeisenbergRep s (V.rationalVectors T) f) =
      V.constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν (algebraMap E 𝔸[E] ∘ (γ + T)) f := by
  rw [constantTerm_eq_subspaceMean, constantTerm_eq_subspaceMean,
    ← rationalVectors_eq_frameCoords_symm, ← rationalVectors_eq_frameCoords_symm, map_add,
    HeisenbergDatum.Representation.apply_add_of_apply_eq_one _
      ((W.isSelfDualLattice_rationalVectors V).apply_eq_one _ _)]

include h₄ h₇ in
/-- **The sum of the constant terms over the classes orthogonal to `Z`.** Let `J r r' = 0` unless
`deg r + deg r' = 0`, let `E` contain primitive fourth and seventh roots of unity, let `θ` be
invariant under the rational vectors of `V` and let `Z` consist of vectors of positive degree. Then
the constant terms of `f` at the rational classes orthogonal to `Z`, modulo the vectors of degree
`≥ 0`, have sum the mean of `θ(ϱ(x⁻¹ a) f)` over `a ∈ Z(𝔸) / Z(E)`. -/
theorem tsum_constantTerm_orthogonal_eq_subspaceMean (hZ : Z ≤ posDegreeSubspace E deg)
    (f : W.spaceOfData s) :
    ∑' q : {q : (n → E) ⧸ nonnegDegreeSubspace E deg | ∀ z ∈ Z, V.gramForm q.out z = 0},
        V.constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν
          (algebraMap E 𝔸[E] ∘ Quotient.out q.val) f =
      V.subspaceMean W (fun _ hγ _ hη ↦ V.gramForm_eq_zero_of_mem_posDegreeSubspace
        (fun r r' h ↦ hdeg r r' h.ne') (hZ hγ) (hZ hη)) (fun γ _ ↦ hθ γ) ν' f := by
  have hiso : ∀ γ ∈ Z, ∀ η ∈ Z, V.gramForm γ η = 0 := fun _ hγ _ hη ↦
    V.gramForm_eq_zero_of_mem_posDegreeSubspace (fun r r' h ↦ hdeg r r' h.ne') (hZ hγ) (hZ hη)
  have hlat := W.isSelfDualLattice_rationalVectors V
  -- the characters `a ↦ β(x⁻¹ γ, x⁻¹ a)²` of `Z(𝔸) / Z(E)`
  let π : Z.adelicPoints ⧸ Z.rationalPoints →+ _ ⧸ V.rationalVectors.range :=
    QuotientAddGroup.map _ _ (V.adelicPointsFrameCoords Z : Z.adelicPoints →+ _) fun a ha ↦ by
      obtain ⟨z, -, hz⟩ := Submodule.mem_rationalPoints_iff.1 ha
      exact ⟨z, by simp [← hz, rationalVectors_eq_frameCoords_symm, Function.comp_def]⟩
  -- `QuotientAddGroup.map` sends the class of `a` to the class of its image by definition.
  have hπ (a : Z.adelicPoints) : π a = (V.adelicPointsFrameCoords Z a : _ ⧸ _) := rfl
  have hπc : Continuous π := QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.1
    (QuotientAddGroup.continuous_mk.comp (map_continuous (V.adelicPointsFrameCoords Z)))
  let ψ (q : (n → E) ⧸ nonnegDegreeSubspace E deg) : AddChar (Z.adelicPoints ⧸ Z.rationalPoints)
    Circle := (hlat.characterFamily q.out).compAddMonoidHom π
  have hψ (q) (a : Z.adelicPoints) : (ψ q a : ℂ) = adelicHeisenbergDatum n (W.j / 2)
      W.half_j_mem_skewAdjoint s (V.rationalVectors q.out) (V.adelicPointsFrameCoords Z a) ^ 2 := by
    rw [AddChar.compAddMonoidHom_apply, hπ, hlat.coe_characterFamily_apply_mk]
  have hψ_one (q) : ψ q = 1 ↔ ∀ z ∈ Z, V.gramForm q.out z = 0 := by
    rw [← V.forall_adelicHeisenbergDatum_sq_eq_one_iff (W.j / 2) W.half_j_mem_skewAdjoint
      (div_ne_zero W.j_ne_zero two_ne_zero)]
    simp only [← hψ, DFunLike.ext_iff, QuotientAddGroup.forall_mk, one_apply,
      Circle.coe_eq_one]
  rw [AddChar.tsum_eq_integral_tsum_smul ν' (ψ := ψ)
    (fun q ↦ ((hlat.continuous_characterFamily_apply _).comp hπc).subtypeVal.aestronglyMeasurable)
    (V.hasSum_constantTerm_out W hdeg hθ ν h₄ h₇ f).summable.norm hψ_one, subspaceMean_apply]
  -- the integrand at `a` is the expansion of `θ(ϱ(x⁻¹ a) f)`
  congr with p
  induction p using QuotientAddGroup.induction_on with | H a => ?_
  rw [V.apply_dataHeisenbergRep_out_mk W hiso (fun γ _ ↦ hθ γ),
    ← (V.hasSum_constantTerm_out W hdeg hθ ν h₄ h₇ _).tsum_eq]
  refine tsum_congr fun q ↦ ?_
  rw [V.constantTerm_dataHeisenbergRep W hdeg hθ ν (Submodule.adelicPoints_mono hZ a.property),
    hψ, smul_eq_mul, adelicPointsFrameCoords_apply, rationalVectors_eq_frameCoords_symm]

include h₄ h₇ in
/-- **The sum of the constant terms over the classes with the same pairings with `Z` as `T`.** Under
the assumptions of `tsum_constantTerm_orthogonal_eq_subspaceMean`, let `T` be a rational vector.
Then the constant terms of `f` at the rational classes `γ` with `⟨γ, z⟩ = ⟨T, z⟩` for all `z ∈ Z`
have sum the mean of `θ(ϱ(x⁻¹ a) ϱ(x⁻¹ T) f)` over `a ∈ Z(𝔸) / Z(E)`. The right side does not depend
on the degree `deg`. -/
theorem tsum_constantTerm_congr_eq_subspaceMean (hZ : Z ≤ posDegreeSubspace E deg) (T : n → E)
    (f : W.spaceOfData s) :
    ∑' q : {q : (n → E) ⧸ nonnegDegreeSubspace E deg |
        ∀ z ∈ Z, V.gramForm q.out z = V.gramForm T z},
        V.constantTerm W (fun r r' h ↦ hdeg r r' h.ne') hθ ν
          (algebraMap E 𝔸[E] ∘ Quotient.out q.val) f =
      V.subspaceMean W (fun _ hγ _ hη ↦ V.gramForm_eq_zero_of_mem_posDegreeSubspace
        (fun r r' h ↦ hdeg r r' h.ne') (hZ hγ) (hZ hη)) (fun γ _ ↦ hθ γ) ν'
        (W.dataHeisenbergRep s (V.rationalVectors T) f) := by
  rw [← V.tsum_constantTerm_orthogonal_eq_subspaceMean W hdeg hθ ν h₄ h₇ ν' hZ]
  -- `(q + [T]).out` and `q.out + T` agree modulo the vectors of degree `≥ 0`.
  have hsub (q : (n → E) ⧸ nonnegDegreeSubspace E deg) :
      (q + Submodule.Quotient.mk T).out - (q.out + T) ∈ nonnegDegreeSubspace E deg := by
    rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_out, Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_out]
  refine (((Equiv.addRight (Submodule.Quotient.mk T)).subtypeEquiv fun q ↦ ?_).tsum_eq
    fun q : {q : (n → E) ⧸ nonnegDegreeSubspace E deg |
      ∀ z ∈ Z, V.gramForm q.out z = V.gramForm T z} ↦ V.constantTerm W
        (fun r r' h ↦ hdeg r r' h.ne') hθ ν (algebraMap E 𝔸[E] ∘ Quotient.out q.val) f).symm.trans
      (tsum_congr fun q ↦ ?_)
  · refine forall₂_congr fun z hz ↦ ?_
    have h := V.gramForm_eq_zero_of_mem_nonnegDegreeSubspace_of_mem_posDegreeSubspace
      (fun r r' h ↦ hdeg r r' h.ne') (hsub q)
      (hZ hz)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_add, LinearMap.add_apply] at h
    rw [Equiv.coe_addRight, h, add_eq_right]
  · rw [V.constantTerm_algebraMap_comp_dataHeisenbergRep W hdeg hθ ν]
    refine V.constantTerm_algebraMap_comp_congr W _ hθ ν (fun r hr ↦ sub_eq_zero.1 ?_) f
    exact mem_nonnegDegreeSubspace.1 (hsub q.val) r hr

end TauCeti.FramedHermitianSpace
