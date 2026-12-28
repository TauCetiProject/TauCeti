/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ZeroTermLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Finite
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum.Torsion

/-!
# The finite zero term and the zero-term lattice

Let `E` be a CM field, `V` and `V₀` framed hermitian spaces of signs `s` and `s₀`, and
`D = (k, l, ι)` a rational isotropic splitting of `V` over `V₀` along `p`, with zero-term lattice
`D.zeroTermLattice` (`TauCeti.IsotropicSplitting.zeroTermLattice`): the `w ∈ 𝔸_f^{n₀}` for which
`ι w + k b` lies in the standard lattice `Ôⁿ` for some `b ∈ 𝔸_f^p`. It is self-dual for the
self-dual additive character of Weil data `W` of `E`.

For the finite zero term `Z_f` (`TauCeti.WeilData.finZeroTerm`) of a mixed-law family `T`,
`Z_f(vac)` is fixed by the finite Heisenberg operators of `D.zeroTermLattice`, for every `T`. If
moreover `T_0 ≠ 0`, the point is adapted to the splitting, and `E` contains primitive fourth and
seventh roots of unity, then `Z_f(vac)` is a nonzero multiple of the sum of the translates of `vac₀`
over any finite set of representatives of `D.zeroTermLattice` modulo `Ô^{n₀}`. Finally, for any
integral lift `B = ι g + k c`, `Z_f(ϱ_f(y) vac)` is `0` or a root of unity times
`ϱ_f(g Bᴴ y) Z_f(vac)`.

## Main results

* `TauCeti.IsotropicSplitting.mem_zeroTermLattice_iff_selfDualAddChar`: `D.zeroTermLattice` is
  self-dual for `W.selfDualAddChar`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.finHeisenbergOp_finZeroTerm_dataVacuum`: vectors of
  `D.zeroTermLattice` fix `Z_f(vac)`.
* `TauCeti.IsotropicSplitting.IsAdapted.exists_finZeroTerm_dataVacuum_eq_sum`: if `T_0 ≠ 0`,
  `Z_f(vac)` is a nonzero multiple of the sum over coset representatives of `D.zeroTermLattice`
  modulo `Ô^{n₀}`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.exists_finZeroTerm_finHeisenbergOp_eq_smul`: `Z_f` on a
  finite Heisenberg translate of the vacuum, through an integral lift `B = ι g + k c`.

## Provenance

Adapted from `New.Seesaw.finHeisenbergOp_zeroTermFin_vacElem`,
`New.Seesaw.mem_zeroTermLattice_iff_selfDualAddChar`, `New.Seesaw.exists_zeroTermFin_vacElem_eq_sum`
and `New.Seesaw.exists_zeroTermFin_finHeisenbergOp_eq_smul` in
`src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of
https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
(Apache 2.0, Copyright 2026 Anthropic, PBC, and
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} {W : WeilData Φ}

/-- `D.zeroTermLattice` is self-dual for `W.selfDualAddChar`. -/
theorem mem_zeroTermLattice_iff_selfDualAddChar {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
    {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} {W : WeilData Φ} {w : n₀ → 𝔸ᶠ[E]} :
    w ∈ D.zeroTermLattice ↔
      ∀ x ∈ D.zeroTermLattice, W.selfDualAddChar (star x ⬝ᵥ w) = 1 := by
  rw [mem_zeroTermLattice_iff_forall_star_dotProduct_mem]
  refine ⟨fun h x hx ↦ W.selfDualAddChar_eq_one_of_mem (h x hx), fun h x hx ↦
    (W.forall_selfDualAddChar_mul_eq_one_iff _).1 fun u hu ↦ ?_⟩
  -- The lattice is stable under `Ô`: test against `star u • x`.
  obtain ⟨b, hb⟩ := D.mem_zeroTermLattice.1 hx
  have hux : star u • x ∈ D.zeroTermLattice := by
    refine D.mem_zeroTermLattice.2 ⟨star u • b, mem_piIntegralAdeles.2 fun i ↦ ?_⟩
    rw [mulVec_smul, mulVec_smul, ← smul_add]
    exact mul_mem (star_mem_integralAdeles_iff.2 hu) (mem_piIntegralAdeles.1 hb i)
  simpa only [star_smul, star_star, smul_dotProduct, smul_eq_mul, mul_comm u] using h _ hux

variable {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
  {g : adelicUnitaryGroup E s} [DecidableEq (InfinitePlace E)]

/-- The finite Heisenberg operators of vectors in `D.zeroTermLattice` fix `Z_f(vac)`. -/
theorem IsMixedLaw.finHeisenbergOp_finZeroTerm_dataVacuum (hT : D.IsMixedLaw W T)
    {x : n₀ → 𝔸ᶠ[E]} (hx : x ∈ D.zeroTermLattice) :
    W.finHeisenbergOp s₀ x (W.finZeroTerm (T 0) g (W.dataVacuum s)) =
      W.finZeroTerm (T 0) g (W.dataVacuum s) := by
  obtain ⟨b, hb⟩ := D.mem_zeroTermLattice.1 hx
  rw [← hT.finZeroTerm_finHeisenbergOp_finFrameVector x b, finFrameVector_one_one_zero,
    W.finHeisenbergOp_dataVacuum s hb]

/-- **The finite zero term of the vacuum as a sum over coset representatives.** Let `T` have the
mixed law of `D`, `T_0 ≠ 0`, and let `g` be adapted to `t`. For any finite family `r : R → 𝔸_f^{n₀}`
of representatives of `D.zeroTermLattice` modulo `Ô^{n₀}`, there is `c ≠ 0` such that
`Z_f(vac) = c • ∑ a : R, ϱ_f(r a) vac₀`. -/
theorem IsAdapted.exists_finZeroTerm_dataVacuum_eq_sum {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t)
    (hT0 : T 0 ≠ 0) {R : Type*} [Fintype R] {r : R → n₀ → 𝔸ᶠ[E]}
    (hr_mem : ∀ a : R, r a ∈ D.zeroTermLattice)
    (hr_rep : ∀ z ∈ D.zeroTermLattice, ∃! a : R, z - r a ∈ piIntegralAdeles (𝓞 E) E n₀) :
    ∃ c ≠ (0 : ℂ), W.finZeroTerm (T 0) g (W.dataVacuum s) =
      c • ∑ a : R, W.finHeisenbergOp s₀ (r a) (W.dataVacuum s₀) := by
  obtain ⟨γ, hγ⟩ := D.exists_zeroTermLattice_eq_map h₄ h₇
  obtain ⟨C, hC⟩ := W.exists_eq_smul_dataWeilRep_ofFinite_dataVacuum h₄ h₇ (g := γ)
    (hg.finZeroTerm_mem_finitePart h₄ h₇ hT (W.dataVacuum_mem_finitePart s))
    fun x hx ↦ hT.finHeisenbergOp_finZeroTerm_dataVacuum (hγ.ge ⟨x, hx, rfl⟩)
  have hC_ne : C ≠ 0 := fun hC0 ↦
    hg.finZeroTerm_dataVacuum_ne_zero h₄ h₇ hT hT0 (by rw [hC, hC0, zero_smul])
  rw [hγ] at hr_mem hr_rep
  have hsum := W.dataWeilRep_ofFinite_dataVacuum_eq_sum (s := s₀) h₄ h₇ γ hr_mem hr_rep
  have hmul_ne : W.finMultiplier (γ : GL n₀ 𝔸ᶠ[E]) /
      ((‖W.finMultiplier (γ : GL n₀ 𝔸ᶠ[E])‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    div_ne_zero (W.finMultiplier_ne_zero _)
      (Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 (W.finMultiplier_ne_zero _))))
  exact ⟨C * (W.finMultiplier (γ : GL n₀ 𝔸ᶠ[E]) /
      ((‖W.finMultiplier (γ : GL n₀ 𝔸ᶠ[E])‖ ^ 2 : ℝ) : ℂ)),
    mul_ne_zero hC_ne hmul_ne, by rw [hC, hsum, mul_smul]⟩

/-- **The finite zero term on a translate of the vacuum.** Let `T` have the mixed law of `D`, let
`γ ∈ G_f(n₀)` and let `B = ι γ + k c` have integral entries. Then `Z_f(ϱ_f(y) vac)` is `0` or a
root of unity times `ϱ_f(γ (Bᴴ y)) (Z_f(vac))`. -/
theorem IsMixedLaw.exists_finZeroTerm_finHeisenbergOp_eq_smul (hT : D.IsMixedLaw W T)
    {γ : finiteAdelicUnitaryGroup E n₀} {c : Matrix p n₀ 𝔸ᶠ[E]} {B : Matrix n n₀ 𝔸ᶠ[E]}
    (hB : B = D.finiteSplitting.ι * ((γ : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
      D.finiteSplitting.k * c)
    (hB_int : ∀ i j, B i j ∈ integralAdeles (𝓞 E) E) (y : n → 𝔸ᶠ[E]) :
    ∃ ζ : ℂ, (ζ = 0 ∨ IsOfFinOrder ζ) ∧
      W.finZeroTerm (T 0) g (W.finHeisenbergOp s y (W.dataVacuum s)) =
        ζ • W.finHeisenbergOp s₀ (γ • (Bᴴ *ᵥ y))
          (W.finZeroTerm (T 0) g (W.dataVacuum s)) := by
  by_cases h0 : W.finZeroTerm (T 0) g (W.finHeisenbergOp s y (W.dataVacuum s)) = 0
  · exact ⟨0, Or.inl rfl, by rw [h0, zero_smul]⟩
  obtain ⟨z, hz, w, b, rfl⟩ := hT.exists_eq_finFrameVector_add_of_finZeroTerm_ne_zero h0
  have hshift := W.finHeisenbergOp_dataVacuum_eq_smul_add s (D.finFrameVector 1 1 0 w b + z)
    (neg_mem hz)
  set ζ₁ : ℂ := ((W.semichar (D.finFrameVector 1 1 0 w b + z) * W.semichar (-z) /
    W.semichar (D.finFrameVector 1 1 0 w b + z + -z) : Circle) *
    W.finiteDatum n (D.finFrameVector 1 1 0 w b + z) (-z) : ℂ)
  have hζ₁ : IsOfFinOrder ζ₁ := W.isOfFinOrder_finHeisenbergOp_scalar _ _
  have hclass : W.finZeroTerm (T 0) g
      (W.finHeisenbergOp s (D.finFrameVector 1 1 0 w b + z) (W.dataVacuum s)) =
      ζ₁ • W.finZeroTerm (T 0) g
        (W.finHeisenbergOp s (D.finFrameVector 1 1 0 w b) (W.dataVacuum s)) := by
    rw [hshift, add_neg_cancel_right, map_smul]
  rw [hT.finZeroTerm_finHeisenbergOp_finFrameVector] at hclass
  let x : n₀ → 𝔸ᶠ[E] := γ • (Bᴴ *ᵥ z)
  have hx : x ∈ D.zeroTermLattice := by
    rw [mem_zeroTermLattice_iff hB hB_int, inv_smul_smul]
    exact mem_piIntegralAdeles.2 (Matrix.mulVec_apply_mem
      (conjTranspose_apply_mem_integralAdeles hB_int) (mem_piIntegralAdeles.1 hz))
  have hsum : γ • (Bᴴ *ᵥ (D.finFrameVector 1 1 0 w b + z)) = w + x := by
    rw [mulVec_add, finFrameVector_one_one_zero,
      conjTranspose_mulVec_finiteSplitting_ι_add_k hB w b, smul_add, smul_inv_smul]
  have hcomp := W.finHeisenbergOp_finHeisenbergOp s₀ w x (W.finZeroTerm (T 0) g (W.dataVacuum s))
  rw [hT.finHeisenbergOp_finZeroTerm_dataVacuum hx] at hcomp
  set ζ₂ : ℂ := ((W.semichar w * W.semichar x / W.semichar (w + x) : Circle) *
    W.finiteDatum n₀ w x : ℂ)
  have hζ₂ : IsOfFinOrder ζ₂ := W.isOfFinOrder_finHeisenbergOp_scalar w x
  refine ⟨ζ₁ * ζ₂, Or.inr (hζ₁.mul hζ₂), ?_⟩
  rw [hclass, hsum, hcomp, smul_smul]

end IsotropicSplitting

end TauCeti
