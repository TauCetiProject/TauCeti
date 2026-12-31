/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Signed
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.Definite
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

/-!
# Short integral bases at a finite adelic point

Let `E` be a CM field with `f` infinite places, so `[E : ℚ] = 2f`, and let `G_f` be the finite
adelic unitary group of the standard form `⟨1, …, 1⟩` on `E^n`. If a positive integer `N` lies in
the different of `E`, then for every `g ∈ G_f` there is `Y ∈ GL_n(E)` with `g⁻¹ Y` integral and
`|φ(Y_ij)| ≤ f n N` for every complex embedding `φ`
(`TauCeti.finiteAdelicUnitaryGroup.exists_inv_mul_mem_integralAdeles_norm_le`).

The columns of `Y` form a short `E`-basis of `E^n` contained in the lattice `E^n ∩ g Ô^n` of the
standard space moved by `g`; they need not generate this lattice. The moved space is definite and so
has first minimum one (`TauCeti.FramedHermitianSpace.firstMinimum_eq_one_of_definite`).

This is `New.Space.exists_short_basis_stdSpace` in
`src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6)
at `bc0e48a9c6` (Apache 2.0, descended from lsernau/grh-lean). There the bound is `6 N (f n)²`.
-/

public section

open IsDedekindDomain Matrix Module NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

open FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

namespace finiteAdelicUnitaryGroup

variable {N : ℕ}

/-- **Short integral bases at a finite adelic point.** If a positive integer `N` lies in the
different of `E`, then for every `g` in the finite adelic unitary group there is `Y ∈ GL_n(E)`
with `g⁻¹ Y` integral and `|φ(Y_ij)| ≤ [E : ℚ] · n · N / 2` for every complex embedding `φ` of `E`
and all `i, j`, where `n` is the rank. -/
theorem exists_inv_mul_mem_integralAdeles_norm_le (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (g : finiteAdelicUnitaryGroup E ι) :
    ∃ Y : GL ι E,
      (∀ i j, ((↑(g⁻¹ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) * (Y : Matrix ι ι E).map
        (algebraMap E 𝔸ᶠ[E])) i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
      ∀ (φ : E →+* ℂ) (i j : ι), ‖φ (Y i j)‖ ≤ finrank ℚ E * Fintype.card ι * N / 2 := by
  -- Take a short basis of the standard space moved by `(1, g)`, which is definite.
  let W := MulOpposite.op (adelicUnitaryGroup.ofFinite E 1 g) • standard E ι
  have hframe : W.frame = (1, (g : GL ι 𝔸ᶠ[E])) := by
    simp [W, frame_smul, frame_standard, adelicUnitaryGroup.coe_ofFinite]
  obtain ⟨b, hb⟩ := W.exists_basis_mem_lattice_vectorLength_le hN hNd
  rw [firstMinimum_eq_one_of_definite, mul_one] at hb
  let Y : GL ι E := ⟨(Pi.basisFun E ι).toMatrix b, b.toMatrix (Pi.basisFun E ι),
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩
  have hY (i j : ι) : Y i j = b j i := by simp [Y, Basis.toMatrix_apply]
  refine ⟨Y, fun i j ↦ ?_, fun φ i j ↦ ?_⟩
  · -- An entry of `g⁻¹ Y` is a coordinate of `g⁻¹ b_j`, integral as `b_j ∈ Λ_W`.
    have hj := (mem_lattice_iff _).1 (hb j).1 i
    rw [hframe] at hj
    convert hj using 1
    simp [Matrix.mul_apply, mulVec, dotProduct, hY]
  · -- The coordinate of `b_j` at `φ` is bounded by the length of `b_j`.
    have h := ((PiLp.norm_apply_le (W.archCoords (b j)) (i, InfinitePlace.mk φ)).trans_eq
      (W.vectorLength_def _).symm).trans (hb j).2
    rwa [archCoords_apply_eq_embedding _ (congrArg Prod.fst hframe),
      InfinitePlace.norm_embedding_eq, InfinitePlace.apply, ← hY] at h

end finiteAdelicUnitaryGroup

end TauCeti
