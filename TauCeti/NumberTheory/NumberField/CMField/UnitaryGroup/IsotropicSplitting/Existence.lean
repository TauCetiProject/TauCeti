/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Composition
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.QuasiReflection
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Signature
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Hyperbolic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Landherr
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace

/-!
# Every isotropic frame is the frame of a splitting

Let `E` be a CM field containing primitive fourth and seventh roots of unity, and `V = (J, x)` a
hermitian space over `E` with an adelic frame of signs `s` on `n`
(`TauCeti.FramedHermitianSpace`). A left-invertible matrix `k ∈ M_{n×p}(E)` with `k* J k = 0` is
the first frame of an isotropic splitting of `V` along `p` whose core is again a space with an
adelic frame, on `|n| - 2|p|` coordinates. So the mixed models and zero terms attached to a
splitting are available for every isotropic subspace of `V` with a given basis, such as the span
of a set of coordinate vectors on which `J` vanishes.

The signs of the core are those of `s` left after removing `|p|` signs `1` and `|p|` signs `-1`;
such signs exist because `k` is isotropic
(`TauCeti.FramedHermitianSpace.card_le_card_preimage_of_isotropic`). By Landherr's theorem `V` is
isometric to the sum of `|p|` hyperbolic planes and a space with the remaining signs, and by
Witt's theorem an isometry of `V` carries the frame of this sum to `k`.

## Main results

* `TauCeti.exists_equiv_comp_eq_sumElim`: if each sign occurs at least `|p|` times in
  `s : n → ℤˣ`, then `n` is numbered by `(p ⊕ p) ⊕ Fin m` so that `s` is `1` on the first copy of
  `p` and `-1` on the second.
* `TauCeti.FramedHermitianSpace.exists_isotropicSplitting_k_eq`: a left-invertible isotropic
  matrix `k` is the first frame of a splitting of `V` over some space with an adelic frame.

## Attribution

Ported from `New.exists_equiv_hyperbolicSigns` and `New.Space.exists_splitting` in
`src/Lib/Adelic/Witt/IwasawaDecomposition.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the splitting is assembled from the
columns of one matrix; here it is the pullback of `TauCeti.IsotropicSplitting.removePlanes`.

## References

* W. Landherr, *Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper*,
  Abh. Math. Sem. Univ. Hamburg 11 (1936).
* E. Artin, *Geometric Algebra*, Interscience, 1957, Chapter III (Witt's theorem).
-/

public section

open Fintype Matrix NumberField

namespace TauCeti

open scoped Classical in
/-- **Numbering coordinates by signs.** If each sign occurs at least `|p|` times in `s : n → ℤˣ`,
then `n` is numbered by `(p ⊕ p) ⊕ Fin m`, for some `m`, so that `s` is `1` on the first copy of
`p` and `-1` on the second. -/
theorem exists_equiv_comp_eq_sumElim {n p : Type*} [Fintype n] [Fintype p] {s : n → ℤˣ}
    (h : ∀ ε : ℤˣ, card p ≤ card (s ⁻¹' {ε})) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (e : (p ⊕ p) ⊕ Fin m ≃ n),
      s ∘ e = Sum.elim (Sum.elim (1 : p → ℤˣ) (-1)) s₀ := by
  obtain ⟨f⟩ : Nonempty (p ↪ s ⁻¹' {1}) := Function.Embedding.nonempty_of_card_le (h 1)
  obtain ⟨f'⟩ : Nonempty (p ↪ s ⁻¹' {-1}) := Function.Embedding.nonempty_of_card_le (h (-1))
  have hf (i : p) : s (f i) = 1 := (f i).property
  have hf' (i : p) : s (f' i) = -1 := (f' i).property
  let φ : p ⊕ p → n := Sum.elim (fun i ↦ f i) fun i ↦ f' i
  have hφ : φ.Injective :=
    (Subtype.val_injective.comp f.injective).sumElim (Subtype.val_injective.comp f'.injective)
      fun i j hij ↦ by simpa [hf, hf'] using congrArg s hij
  let e : (p ⊕ p) ⊕ Fin (card {a : n // a ∉ Set.range φ}) ≃ n :=
    ((Equiv.ofInjective φ hφ).sumCongr (equivFin {a : n // a ∉ Set.range φ}).symm).trans
      (Equiv.sumCompl (· ∈ Set.range φ))
  refine ⟨_, fun i ↦ s (e (.inr i)), e, funext fun x ↦ ?_⟩
  rcases x with (i | i) | i <;> simp [e, φ, hf, hf']

namespace FramedHermitianSpace

variable {E n p : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p] {s : n → ℤˣ}

/-- If each sign occurs at least `|p|` times among the signs of a space `V` with an adelic frame,
then `V` splits along `p` over some space with an adelic frame. -/
private theorem exists_nonempty_isotropicSplitting {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (V : FramedHermitianSpace E s) {m : ℕ} {s₀ : Fin m → ℤˣ}
    (e : (p ⊕ p) ⊕ Fin m ≃ n) (he : s ∘ e = Sum.elim (Sum.elim (1 : p → ℤˣ) (-1)) s₀) :
    ∃ V₀ : FramedHermitianSpace E s₀, Nonempty (IsotropicSplitting V.gram V₀.gram p) := by
  obtain ⟨c, hc⟩ := IsCMField.exists_star_mul_self_eq_neg_one h₄ h₇
  obtain ⟨V₀⟩ := nonempty_of_isPrimitiveRoot h₄ h₇ s₀
  have h2 : (2 : E) ≠ 0 := two_ne_zero
  have hε : algebraMap E (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E) 2⁻¹ +
      star (algebraMap E (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E) 2⁻¹) = 1 := by
    rw [← algebraMap_star_comm, ← map_add, star_inv₀, star_ofNat, ← two_mul,
      mul_inv_cancel₀ h2, map_one]
  let H := hyperbolic p (IsCMField.coe_star_mul_self_eq_neg_one hc) hε
  obtain rfl : Sum.elim (Sum.elim (1 : p → ℤˣ) (-1)) s₀ ∘ e.symm = s := by
    rw [← he, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  -- Landherr's theorem carries `(H_p ⊕ V₀)`, renumbered along `e`, to `V`.
  obtain ⟨a, ha⟩ := exists_star_mul_gram_mul_eq h₄ h₇ ((H.sum V₀).reindex e) V
  refine ⟨V₀, ⟨(((IsotropicSplitting.removePlanes p V₀.isHermitian_gram
    V₀.isUnit_gram).reindexAmbient e).copy ?_ rfl).pullback ha (x₀ := 1) (by simp)⟩⟩
  rw [gram_reindex, gram_sum, gram_hyperbolic]

/-- **Every isotropic frame is the frame of a splitting.** Let `V` be a hermitian space over `E`
with an adelic frame, where `E` contains primitive fourth and seventh roots of unity. If the matrix
`k ∈ M_{n×p}(E)` is left invertible and isotropic, `k* J k = 0`, then there is a space `V₀` with an
adelic frame, on `|n| - 2|p|` coordinates, and an isotropic splitting of `V` over `V₀` along `p`
whose first frame is `k`. -/
theorem exists_isotropicSplitting_k_eq {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (V : FramedHermitianSpace E s) {k : Matrix n p E}
    (hk : ∃ L : Matrix p n E, L * k = 1) (hiso : kᴴ * V.gram * k = 0) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (V₀ : FramedHermitianSpace E s₀)
      (D : IsotropicSplitting V.gram V₀.gram p), D.k = k := by
  classical
  obtain ⟨m, s₀, e, he⟩ :=
    exists_equiv_comp_eq_sumElim (V.card_le_card_preimage_of_isotropic hk hiso)
  obtain ⟨V₀, ⟨D⟩⟩ := V.exists_nonempty_isotropicSplitting h₄ h₇ e he
  obtain ⟨L, hL⟩ := hk
  -- Witt's theorem gives `g ∈ U(V)` with `g k = D.k`; pull `D` back along `g`.
  obtain ⟨g, -, hg⟩ := unitaryGroupOf.exists_mem_mul_eq_of_conjTranspose_mul_mul_eq
    (TauCeti.NumberField.IsCMField.exists_star_ne_self E) V.isHermitian_gram
    (Nondegenerate.of_det_ne_zero
      ((isUnit_iff_isUnit_det _).1 V.isUnit_gram).ne_zero).separatingLeft (G := ⊤)
    (fun _ _ _ ↦ Subgroup.mem_top _) (mulVec_injective_of_mul_eq_one hL)
    (mulVec_injective_of_mul_eq_one D.kCoord_mul_k) (hiso.trans D.gram_kk.symm)
  refine ⟨m, s₀, V₀, D.pullback (mem_unitaryGroupOf_iff.1 g.property) (x₀ := 1) (by simp), ?_⟩
  rw [IsotropicSplitting.pullback_k, ← hg,
    nonsing_inv_mul_cancel_left _ _ (isUnits_det_units (g : GL n E))]

end FramedHermitianSpace

end TauCeti
