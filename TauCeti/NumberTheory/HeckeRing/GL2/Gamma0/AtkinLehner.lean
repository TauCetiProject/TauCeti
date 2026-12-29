/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.TransposeAntiInvolution
-- `mem_Gamma0_iff_dvd` and the Γ₀ unit-entry lemma, both only inside proofs.
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.ElementaryDivisors
import TauCeti.NumberTheory.HeckeRing.GL2.AntiInvolution
import TauCeti.Data.ZMod.Units
import Mathlib.Data.Nat.Prime.Int

/-!
# The Atkin-Lehner anti-involution of the `Γ₀(N)` Hecke pair

Conjugating the transpose by `w = diag(1, N)`,
```
ι(g) = w · gᵀ · w⁻¹,
```
is an anti-automorphism of `GL₂(ℚ)` preserving both the image of `Γ₀(N)` and the submonoid
`Δ₀(N)`, so it restricts to a `HeckeAntiInvolution` of the `Γ₀(N)` Hecke datum.

At level one the transpose alone already does this — that is
`HeckeRing.GLn.transposeAntiInvolution`, and it is why the `GL_n` Hecke ring is commutative.
It does **not** survive the congruence condition: transposition carries `Γ₀(N)` to `Γ⁰(N)`,
swapping which off-diagonal entry is divisible by `N`. Conjugating by `w` swaps it back, which
is exactly what the Atkin-Lehner twist buys.

On entries the map is `(a, b; N c, e) ↦ (a, c; N b, e)`: the lower-left entry stays divisible
by `N`, the determinant is unchanged, and — the point of the construction — the upper-left
entry is untouched, so the coprimality condition cutting out `Δ₀(N)` transfers with no work.
Integrality of the new upper-right entry is precisely the hypothesis `N ∣ A 1 0`.

Beyond the anti-involution itself, this file proves that `ι` preserves determinants and fixes
the double coset of every `x ∈ Δ₀(N)`. This is the hypothesis
`HeckeCosetModule.mul_comm_of_antiInvolution` takes for commutativity of `R(Γ₀(N), Δ₀(N))`
(Shimura, Proposition 3.8).

The proof needs no case analysis on the determinant: a primitive witness of determinant `m` and
its entry swap, which is primitive of the same determinant, both lie in the double coset of
`diag(1, m)` (`mem_doubleCoset_natDiagGL_of_primitive`).
Passing from a primitive witness to a general one only costs a central scalar, which the bar
fixes. Running those two steps on an arbitrary `x ∈ Δ₀(N)` — divide an integral witness by the
gcd of its entries, then put the scalar back — leaves no double coset unfixed, so Shimura's
Proposition 3.8 applies: for nonzero level `N`, `R(Γ₀(N), Δ₀(N))` is commutative over any
commutative semiring.

## Main definitions

* `HeckeRing.GL2.atkinLehnerAntiInvolution`: the anti-involution of the `Γ₀(N)` Hecke pair.
* `HeckeRing.GL2.atkinLehnerAutomorphism`: the automorphism `g ↦ ι(g⁻¹)` of the ambient group.
* `HeckeRing.GL2.commSemiringHeckeRingGamma0`: for nonzero level `N`, the resulting
  commutative-semiring structure on the Hecke ring `R(Γ₀(N), Δ₀(N))`.

## Main results

* `HeckeRing.GL2.atkinLehnerAntiInvolution_bar`: how it acts, `g ↦ w · gᵀ · w⁻¹`. The bundle
  itself is opaque, so this is the elimination rule a consumer works with.
* `HeckeRing.GL2.atkinLehnerAntiInvolution_bar_val`: its entrywise action on a `Δ₀(N)` witness.
* `HeckeRing.GL2.atkinLehnerAntiInvolution_bar_det`: it preserves the determinant.
* `HeckeRing.GL2.atkinLehnerAntiInvolution_bar_natDiagGL_const`: it fixes the scalars.
* `HeckeRing.GL2.atkinLehnerAntiInvolution_bar_mem_doubleCoset_of_primitive`: it fixes the
  double coset of a witness no prime divides entrywise, with no hypothesis on the determinant.
* `HeckeRing.GL2.atkinLehnerAntiInvolution_bar_mem_doubleCoset`: for nonzero level `N`, it fixes
  the double coset of every `x ∈ Δ₀(N)`, with no further hypothesis on `x`.
* `HeckeRing.GL2.atkinLehnerAntiInvolution_onHeckeCoset_eq_self`: equivalently, for nonzero
  level `N`, it acts as the identity on `Γ₀(N) \ Δ₀(N) / Γ₀(N)`.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  Proposition 3.8.
* Ported from the AINTLIB `LeanModularForms` project (Chris Birkbeck),
  [`HeckeRIngs/GLn/CongruenceHecke/AtkinLehner.lean`](https://github.com/CBirkbeck/AINTLIB),
  declarations `wN`, `Gamma0_AL_hom`, `Gamma0_AL_involutive`, `Gamma0_AL_map_H`,
  `Gamma0_AL_map_Δ` and `Gamma0_antiInvolution`, and — for the results added here —
  `Gamma0_AL_bar_det`, `Gamma0_AL_in_DC_primitive`, `Gamma0_AL_in_doubleCoset`,
  `Gamma0_onHeckeCoset_eq` and `instCommRing_Gamma0`, all Apache-2.0 at commit
  `2baa76f742bdb4fb8ee323fabba41203bd390e08`. The source states its own transpose equivalence
  and diagonal-matrix API; here those come from `GLn/TransposeAntiInvolution.lean` and
  `GLn/Diagonal/Basic.lean` instead, and the four-field bundle is assembled by
  `HeckeAntiInvolution.ofAmbient`. The source proves its own `Gamma0_AL_preserves_00` to see
  that the bar fixes the upper-left entry; here that is already visible in
  `atkinLehnerAntiInvolution_bar_val`, so the lemma is not reproduced. The source builds its
  central scalar by hand and proves centrality entrywise; here it is `natDiagGL` at a constant
  family, and centrality is read off `natDiagGL_const_comm`. The source's two reductions
  `Gamma0_AL_scalar_reduce` and `bar_mem_DC_of_bar_conj_mem` are used in the general form
  `HeckeRing.Commutativity` gives them, not re-proved for `Γ₀(N)`. The source builds the content
  quotient of a witness inline; here that is `exists_primitive_content_quotient`. Its
  `instCommRing_Gamma0` is a `CommRing` on the integral Hecke ring; the structure available
  here is the `CommSemiring` of `HeckeCosetModule.commSemiringOfAntiInvolution` over an
  arbitrary commutative semiring, exactly as at level one. The source's
  `Gamma0_pair_HeckeAlgebra_mul_comm` restates that instance's `mul_comm`, which
  `HeckeCosetModule.mul_comm_of_antiInvolution` already provides directly, so it is not
  reproduced.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup Subgroup HeckeRing.GLn

open scoped MatrixGroups HeckeCosetModule

namespace HeckeRing.GL2

variable (N : ℕ)

/-- `ι(g) = w · gᵀ · w⁻¹`, as a homomorphism to the opposite group. -/
private noncomputable def atkinLehnerHom : GL (Fin 2) ℚ →* (GL (Fin 2) ℚ)ᵐᵒᵖ where
  toFun g := MulOpposite.op (natDiagGL 2 ![1, N] *
    (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) g).unop *
      (natDiagGL 2 ![1, N])⁻¹)
  map_one' := by simp
  map_mul' a b := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_op, MulOpposite.unop_mul]
    have h1 : (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) (a * b)).unop =
        (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) b).unop *
          (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) a).unop := by
      simp only [map_mul, MulOpposite.unop_mul]
    rw [h1]; group

/-- **The value of `ι`**, stated once so the three consumers below and the public `bar`
lemma do not each rely on unfolding the definition. -/
@[simp] private lemma atkinLehnerHom_unop (g : GL (Fin 2) ℚ) :
    (atkinLehnerHom N g).unop =
      natDiagGL 2 ![1, N] *
        (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) g).unop *
          (natDiagGL 2 ![1, N])⁻¹ := (rfl)

/-- `ι` is involutive: transposition is, and the two conjugations by `w` cancel because
transposition fixes `w`. -/
private lemma atkinLehnerHom_involutive (g : GL (Fin 2) ℚ) :
    (atkinLehnerHom N (atkinLehnerHom N g).unop).unop = g := by
  simp only [atkinLehnerHom_unop]
  have h_tr : (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2)
      (natDiagGL 2 ![1, N] *
        (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) g).unop *
          (natDiagGL 2 ![1, N])⁻¹)).unop =
      (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2)
        (natDiagGL 2 ![1, N])⁻¹).unop *
        (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2)
          (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) g).unop).unop *
        (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2)
          (natDiagGL 2 ![1, N])).unop := by
    rw [map_mul, map_mul]
    simp only [MulOpposite.unop_mul]
    group
  have h_inv : (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2)
      (natDiagGL 2 ![1, N])⁻¹).unop =
      (natDiagGL 2 ![1, N])⁻¹ := by
    rw [map_inv, MulOpposite.unop_inv, transposeMulEquiv_natDiagGL 2 ![1, N]]
  rw [h_tr, Matrix.GeneralLinearGroup.transposeMulEquiv_transposeMulEquiv,
    transposeMulEquiv_natDiagGL 2 ![1, N], h_inv]
  group

/-- The ambient Atkin–Lehner anti-involution as an equivalence with the opposite group. -/
private noncomputable def atkinLehnerEquiv : GL (Fin 2) ℚ ≃* (GL (Fin 2) ℚ)ᵐᵒᵖ where
  toFun := atkinLehnerHom N
  invFun g := (atkinLehnerHom N g.unop).unop
  left_inv := atkinLehnerHom_involutive N
  right_inv g := by
    apply MulOpposite.unop_injective
    exact atkinLehnerHom_involutive N g.unop
  map_mul' := map_mul (atkinLehnerHom N)

/-- The entries of `ι(g)`: `(a, b; N c, e) ↦ (a, c; N b, e)`, as an integral matrix. Gives the
value lemma, the determinant lemma and the two membership proofs one spelling instead of four
copies of the literal; the public `atkinLehnerAntiInvolution_bar_val` writes the matrix out
rather than exposing this constructor. -/
private def atkinLehnerEntries (A : Matrix (Fin 2) (Fin 2) ℤ) (c : ℤ) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  !![A 0 0, c; (N : ℤ) * A 0 1, A 1 1]

/-- The integral matrix of `ι(g)`. Conjugating the transpose by `w = diag(1, N)` divides the
upper-right entry by `N` and multiplies the lower-left by `N`; the first is integral exactly
because `N ∣ A 1 0`, which is the `Δ₀(N)` shape. The two diagonal entries are untouched — in
particular the upper-left one, which is why every coprimality hypothesis about it survives.

This is the one computation both membership proofs below need, so it is done once here. -/
private lemma atkinLehnerHom_unop_val [NeZero N] (g : GL (Fin 2) ℚ)
    (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : (g : Matrix (Fin 2) (Fin 2) ℚ) = A.map (Int.cast : ℤ → ℚ))
    (c : ℤ) (hc : A 1 0 = (N : ℤ) * c) :
    (((atkinLehnerHom N g).unop : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (atkinLehnerEntries N A c).map (Int.cast : ℤ → ℚ) := by
  have hpos : ∀ i : Fin 2, 0 < (![1, N]) i := by
    intro i; fin_cases i <;> simp [NeZero.pos]
  have hNe : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hw : ((natDiagGL 2 ![1, N] : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.diagonal ![1, (N : ℚ)] := by
    rw [natDiagGL_coe 2 _ hpos]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hwinv : (((natDiagGL 2 ![1, N])⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.diagonal ![1, (N : ℚ)⁻¹] := by
    rw [Matrix.coe_units_inv, hw]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hNe]
  have hcast : ((A 1 0 : ℤ) : ℚ) = (N : ℚ) * ((c : ℤ) : ℚ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℚ) hc
  simp only [atkinLehnerHom_unop, atkinLehnerEntries, Units.val_mul, hw, hwinv,
    Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv, hA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.map_apply,
      Matrix.transpose_apply, hcast] <;>
    field_simp

/-- Conjugating the transpose by `w` swaps which off-diagonal entry carries the factor `N`, so
the determinant is unchanged. Both membership proofs need this, at different right-hand sides. -/
private lemma atkinLehnerEntries_det (A : Matrix (Fin 2) (Fin 2) ℤ) (c : ℤ)
    (hc : A 1 0 = (N : ℤ) * c) : (atkinLehnerEntries N A c).det = A.det := by
  rw [atkinLehnerEntries, Matrix.det_fin_two_of, Matrix.det_fin_two, hc]
  ring

/-- `ι` preserves the image of `Γ₀(N)`: the transported matrix again has determinant one and
lower-left entry divisible by `N`. -/
private lemma atkinLehnerHom_mem_Gamma0Image [NeZero N] (g : GL (Fin 2) ℚ)
    (hg : g ∈ Gamma0Image N) : (atkinLehnerHom N g).unop ∈ Gamma0Image N := by
  rw [mem_Gamma0Image_iff] at hg ⊢
  obtain ⟨σ, hσ_mem, rfl⟩ := hg
  rw [mem_Gamma0_iff_dvd] at hσ_mem
  obtain ⟨c, hc⟩ := hσ_mem
  set A := (σ : Matrix (Fin 2) (Fin 2) ℤ) with hA_def
  set B : Matrix (Fin 2) (Fin 2) ℤ := atkinLehnerEntries N A c with hB
  have hB_det : B.det = 1 := by rw [hB, atkinLehnerEntries_det N A c hc, hA_def, σ.property]
  refine ⟨⟨B, hB_det⟩, mem_Gamma0_iff_dvd.mpr ?_, Units.ext ?_⟩
  · simp only [hB, atkinLehnerEntries]
    exact dvd_mul_right _ _
  · rw [atkinLehnerHom_unop_val N _ A (coe_mapGL_int σ) c hc, coe_mapGL_int ⟨B, hB_det⟩]

/-- `ι` preserves `Δ₀(N)`: the determinant and the upper-left entry are unchanged, and the new
lower-left entry `N · A 0 1` is visibly divisible by `N`. -/
private lemma atkinLehnerHom_mem_Delta0 [NeZero N] (g : GL (Fin 2) ℚ) (hg : g ∈ Delta0 N) :
    (atkinLehnerHom N g).unop ∈ Delta0 N := by
  obtain ⟨A, hA, hdet, hAN, hAunit⟩ := (mem_Delta0_iff N).mp hg
  obtain ⟨c, hc⟩ := hAN
  set B : Matrix (Fin 2) (Fin 2) ℤ := atkinLehnerEntries N A c with hB
  have hval := atkinLehnerHom_unop_val N g A hA c hc
  have hB_det : B.det = A.det := by rw [hB, atkinLehnerEntries_det N A c hc]
  refine (mem_Delta0_iff N).mpr ⟨B, hval, ?_, ⟨A 0 1, by simp [hB, atkinLehnerEntries]⟩, ?_⟩
  · rw [hval, ← Int.cast_det, hB_det, Int.cast_det, ← hA]
    exact hdet
  · simpa [hB, atkinLehnerEntries] using hAunit

/-- **The Atkin-Lehner anti-involution** `g ↦ w · gᵀ · w⁻¹` of the `Γ₀(N)` Hecke pair, where
`w = diag(1, N)`.

`w` is the diagonal rescaling that repairs the transpose's failure to preserve `Γ₀(N)`. It is
**not** the Atkin-Lehner matrix of the operator `𝒲_Q`, which is `!![0, -1; N, 0]`.

Stated at the **unfolded** `(Gamma0 N).map (mapGL ℚ)`, which is where
`Gamma0/Basic.lean` puts the `IsHeckeTriple` instance. That matters and is not cosmetic:
`HeckeCosetModule.mul_comm_of_antiInvolution` asks for a `HeckeAntiInvolution Δ H` together
with `[IsHeckeTriple Δ H H]` at the *same* `H`, and instance search does not see through the
sealed `Gamma0Image` definition. Stated at `Gamma0Image N` the two do not compose at all —
the Hecke ring `𝕋 (Delta0 N) (Gamma0Image N) ℤ` does not even have a multiplication, since
that too comes from the instance. Measured both ways. -/
noncomputable def atkinLehnerAntiInvolution [NeZero N] :
    HeckeAntiInvolution (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) :=
  HeckeAntiInvolution.ofAmbient (atkinLehnerHom N) (atkinLehnerHom_involutive N)
    (fun g hg ↦ by
      rw [← Gamma0Image_def] at hg ⊢
      exact atkinLehnerHom_mem_Gamma0Image N g hg)
    (atkinLehnerHom_mem_Delta0 N)

/-- The automorphism of the ambient group sending `g` to the Atkin–Lehner bar of `g⁻¹`.

Composing two order reversals makes this multiplicative. It is the form of the Atkin–Lehner
operation used to transport left-coset multiplicities arising from right slash actions. -/
noncomputable def atkinLehnerAutomorphism : GL (Fin 2) ℚ ≃* GL (Fin 2) ℚ :=
  (MulEquiv.inv' (GL (Fin 2) ℚ)).trans (atkinLehnerEquiv N).symm

/-- The ambient automorphism is the Atkin–Lehner bar applied after inversion. -/
-- This is deliberately not a simp lemma: simp rewrites inner applications first, preventing
-- `atkinLehnerAutomorphism_involutive` from normalizing nested applications. Use `rw` when the
-- matrix entries are wanted.
lemma atkinLehnerAutomorphism_apply (x : GL (Fin 2) ℚ) :
    atkinLehnerAutomorphism N x = natDiagGL 2 ![1, N] *
      (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) x⁻¹).unop *
        (natDiagGL 2 ![1, N])⁻¹ :=
  (rfl)

/-- Coercing the ambient automorphism to a monoid hom does not change its value. -/
private lemma atkinLehnerAutomorphism_toMonoidHom_apply (x : GL (Fin 2) ℚ) :
    (atkinLehnerAutomorphism N : GL (Fin 2) ℚ →* GL (Fin 2) ℚ) x =
      atkinLehnerAutomorphism N x :=
  (rfl)

/-- The ambient Atkin–Lehner automorphism is involutive. -/
@[simp] lemma atkinLehnerAutomorphism_involutive (x : GL (Fin 2) ℚ) :
    atkinLehnerAutomorphism N (atkinLehnerAutomorphism N x) = x := by
  rw [atkinLehnerAutomorphism_apply, ← atkinLehnerHom_unop,
    atkinLehnerAutomorphism_apply, ← atkinLehnerHom_unop]
  rw [map_inv, MulOpposite.unop_inv, atkinLehnerHom_involutive, inv_inv]

/-- The ambient Atkin–Lehner automorphism is its own inverse. -/
@[simp] theorem atkinLehnerAutomorphism_symm :
    (atkinLehnerAutomorphism N).symm = atkinLehnerAutomorphism N :=
  MulEquiv.ext fun x ↦ (atkinLehnerAutomorphism N).injective <| by
    rw [(atkinLehnerAutomorphism N).apply_symm_apply, atkinLehnerAutomorphism_involutive]

/-- The ambient Atkin–Lehner automorphism preserves the image of `Γ₀(N)`. -/
@[simp] theorem atkinLehnerAutomorphism_map_Gamma0 [NeZero N] :
    ((Gamma0 N).map (mapGL ℚ)).map (atkinLehnerAutomorphism N :
        GL (Fin 2) ℚ →* GL (Fin 2) ℚ) = (Gamma0 N).map (mapGL ℚ) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [atkinLehnerAutomorphism_toMonoidHom_apply, atkinLehnerAutomorphism_apply,
      ← atkinLehnerHom_unop]
    rw [← Gamma0Image_def] at hy ⊢
    exact atkinLehnerHom_mem_Gamma0Image N y⁻¹ (inv_mem hy)
  · intro hx
    refine ⟨atkinLehnerAutomorphism N x, ?_, atkinLehnerAutomorphism_involutive N x⟩
    rw [atkinLehnerAutomorphism_apply, ← atkinLehnerHom_unop]
    rw [← Gamma0Image_def] at hx ⊢
    exact atkinLehnerHom_mem_Gamma0Image N x⁻¹ (inv_mem hx)

/-- The anti-involution acts by conjugating the transpose by `w`, unfolding the sealed
definition. -/
@[simp] lemma atkinLehnerAntiInvolution_bar [NeZero N] {x : GL (Fin 2) ℚ} (hx : x ∈ Delta0 N) :
    (atkinLehnerAntiInvolution N).bar x hx =
      natDiagGL 2 ![1, N] *
        (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) x).unop *
          (natDiagGL 2 ![1, N])⁻¹ :=
  HeckeAntiInvolution.ofAmbient_bar _ _ _ _ x hx

/-- On an inverse from `Δ₀(N)`, the ambient automorphism is the restricted Atkin–Lehner bar. -/
lemma atkinLehnerAutomorphism_inv_apply [NeZero N] {x : GL (Fin 2) ℚ}
    (hx : x ∈ Delta0 N) :
    atkinLehnerAutomorphism N x⁻¹ = (atkinLehnerAntiInvolution N).bar x hx := by
  rw [atkinLehnerAutomorphism_apply, inv_inv, atkinLehnerAntiInvolution_bar]

/-- **The entrywise action**, on the bundle: `(a, b; N c, e) ↦ (a, c; N b, e)`. This is the
form a consumer of `Δ₀(N)` elements needs; without it the entries can only be recovered by
redoing the diagonal-conjugation computation. -/
lemma atkinLehnerAntiInvolution_bar_val [NeZero N] {x : GL (Fin 2) ℚ} (hx : x ∈ Delta0 N)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : (x : Matrix (Fin 2) (Fin 2) ℚ) = A.map (Int.cast : ℤ → ℚ))
    (c : ℤ) (hc : A 1 0 = (N : ℤ) * c) :
    (((atkinLehnerAntiInvolution N).bar x hx : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (!![A 0 0, c; (N : ℤ) * A 0 1, A 1 1]).map (Int.cast : ℤ → ℚ) := by
  have hbar : ((atkinLehnerAntiInvolution N).bar x hx : GL (Fin 2) ℚ) = (atkinLehnerHom N x).unop :=
    HeckeAntiInvolution.ofAmbient_bar _ _ _ _ x hx
  rw [hbar]
  exact atkinLehnerHom_unop_val N x A hA c hc

/-- The ambient map preserves determinants: conjugation cannot change one, and neither can
transposition. Stated for every `x : GL (Fin 2) ℚ`, since nothing here needs `Δ₀(N)`. -/
private lemma atkinLehnerHom_unop_det (x : GL (Fin 2) ℚ) :
    (((atkinLehnerHom N x).unop : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det =
      (x : Matrix (Fin 2) (Fin 2) ℚ).det := by
  simp only [atkinLehnerHom, MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.unop_op,
    Units.val_mul, Matrix.det_units_conj,
    Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv, Matrix.det_transpose]

/-- **The bar preserves the determinant**, so a determinant hypothesis on `x` transfers to
`bar x` unchanged. -/
-- Deliberately not `@[simp]`: `atkinLehnerAntiInvolution_bar` is already `@[simp]` and its
-- left-hand side `bar x hx` is a strict subterm of this one's, so `simp` unfolds the bar first
-- and this lemma's left-hand side is never in normal form. Tagging it makes `lint-env` fail with
-- one new `simpNF` violation; measured, not assumed. Do not add the annotation.
lemma atkinLehnerAntiInvolution_bar_det [NeZero N] {x : GL (Fin 2) ℚ}
    (hx : x ∈ Delta0 N) :
    (((atkinLehnerAntiInvolution N).bar x hx : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ).det = (x : Matrix (Fin 2) (Fin 2) ℚ).det := by
  have hbar : ((atkinLehnerAntiInvolution N).bar x hx : GL (Fin 2) ℚ) =
      (atkinLehnerHom N x).unop :=
    HeckeAntiInvolution.ofAmbient_bar _ _ _ _ x hx
  rw [hbar]
  exact atkinLehnerHom_unop_det N x

/-- **The bar fixes the scalars**: for positive `d`, the scalar `diag(d, d)` is its own image.
Its integral witness is diagonal, and the entry swap of `atkinLehnerAntiInvolution_bar_val`
moves nothing on a diagonal matrix. -/
lemma atkinLehnerAntiInvolution_bar_natDiagGL_const [NeZero N] {d : ℕ} (hd : 0 < d)
    (hs : natDiagGL 2 (fun _ ↦ d) ∈ Delta0 N) :
    (atkinLehnerAntiInvolution N).bar _ hs = natDiagGL 2 (fun _ ↦ d) := by
  have hs_wit := natDiagGL_coe_eq_map_intCast 2 (fun _ ↦ d) fun _ ↦ hd
  apply Units.ext
  rw [atkinLehnerAntiInvolution_bar_val N hs _ hs_wit 0 (by simp), hs_wit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- **The Atkin-Lehner involution fixes the double coset of a primitive witness.** If `x ∈ Δ₀(N)`
has an integral witness `A` no prime divides entrywise, then `bar x` lies in the `Γ₀(N)`-double
coset of `x`. No hypothesis is placed on the determinant. -/
-- A primitive witness and its entry swap are both primitive of the same determinant `m`, so both
-- lie in the double coset of `diag(1, m)` (`mem_doubleCoset_natDiagGL_of_primitive`). No case
-- analysis on `m` is needed.
theorem atkinLehnerAntiInvolution_bar_mem_doubleCoset_of_primitive [NeZero N]
    (x : GL (Fin 2) ℚ) (hx : x ∈ Delta0 N) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : (x : Matrix (Fin 2) (Fin 2) ℚ) = A.map (Int.cast : ℤ → ℚ))
    (hprim : ∀ p : ℕ, p.Prime → ¬((p : ℤ) ∣ A 0 0 ∧ (p : ℤ) ∣ A 0 1 ∧ (p : ℤ) ∣ A 1 0 ∧
      (p : ℤ) ∣ A 1 1)) :
    (atkinLehnerAntiInvolution N).bar x hx ∈
      DoubleCoset.doubleCoset x ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) := by
  -- an element of `Δ₀(N)` has a unique integral witness, so the divisibility and upper-left
  -- unit conditions carried by membership are conditions on `A` itself
  obtain ⟨A₀, hA₀, hxdet, hAN, hAunit⟩ := (mem_Delta0_iff N).mp hx
  obtain rfl : A = A₀ := Matrix.map_injective Int.cast_injective (hA.symm.trans hA₀)
  have hAco : Int.gcd (A 0 0) N = 1 := Int.isUnit_intCast_iff_gcd_eq_one.mp hAunit
  have hA_det_pos : 0 < A.det := by rw [← Int.cast_pos (R := ℚ), Int.cast_det, ← hA]; exact hxdet
  obtain ⟨m, hm⟩ : ∃ m : ℕ, A.det = (m : ℤ) :=
    ⟨A.det.natAbs, (Int.natAbs_of_nonneg hA_det_pos.le).symm⟩
  have hdet_m : (x : Matrix (Fin 2) (Fin 2) ℚ).det = (m : ℚ) := by
    rw [hA, ← Int.cast_det A, hm]; norm_cast
  obtain ⟨c, hc⟩ := hAN
  rw [DoubleCoset.doubleCoset_eq_of_mem
    (mem_doubleCoset_natDiagGL_of_primitive N m x A hA ⟨c, hc⟩ hAco hdet_m hprim)]
  refine mem_doubleCoset_natDiagGL_of_primitive N m _ !![A 0 0, c; (N : ℤ) * A 0 1, A 1 1]
    (atkinLehnerAntiInvolution_bar_val N hx A hA c hc) (by simp) (by simpa using hAco)
    ((atkinLehnerAntiInvolution_bar_det N hx).trans hdet_m) ?_
  -- a prime dividing the swap entrywise divides `A 0 0`, so not `N`, and hence divides `A`
  rintro p hp ⟨h00, h01, h10, h11⟩
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one] at h00 h01 h10 h11
  have hpN : ¬(p : ℤ) ∣ N := fun hpN ↦ by
    have hu := (Int.isCoprime_iff_gcd_eq_one.mpr hAco).isUnit_of_dvd' h00 hpN
    have := hp.one_lt
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  refine hprim p hp ⟨h00, ?_, hc ▸ dvd_mul_of_dvd_right h01 _, h11⟩
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h10).resolve_left hpN

/-- **The Atkin-Lehner bar fixes every `Γ₀(N)`-double coset in `Δ₀(N)`**, for nonzero level `N`
and with no further hypothesis on `x`. This is exactly the hypothesis Shimura's commutativity
criterion takes, in the pointwise form `HeckeAntiInvolution.bar_mem_doubleCoset_self` reads it.

The bar fixes the scalars (`atkinLehnerAntiInvolution_bar_natDiagGL_const`), so
`bar_mem_doubleCoset_of_forall_primitive` reduces to a primitive witness, which
`atkinLehnerAntiInvolution_bar_mem_doubleCoset_of_primitive` settles with no hypothesis on the
determinant. -/
theorem atkinLehnerAntiInvolution_bar_mem_doubleCoset [NeZero N] (x : GL (Fin 2) ℚ)
    (hx : x ∈ Delta0 N) : (atkinLehnerAntiInvolution N).bar x hx ∈
      DoubleCoset.doubleCoset x ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) :=
  bar_mem_doubleCoset_of_forall_primitive N (atkinLehnerAntiInvolution N)
    (fun _ hd hs ↦ atkinLehnerAntiInvolution_bar_natDiagGL_const N hd hs)
    (atkinLehnerAntiInvolution_bar_mem_doubleCoset_of_primitive N) x hx

/-- **The Atkin-Lehner bar acts trivially on `Γ₀(N) \ Δ₀(N) / Γ₀(N)`**, for nonzero level `N`.
Each double coset is fixed, by `atkinLehnerAntiInvolution_bar_mem_doubleCoset` at any
representative. -/
@[simp] lemma atkinLehnerAntiInvolution_onHeckeCoset_eq_self [NeZero N]
    (D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))) :
    (atkinLehnerAntiInvolution N).onHeckeCoset D = D := by
  induction D using HeckeCoset.induction with
  | h g =>
    rw [(atkinLehnerAntiInvolution N).onHeckeCoset_mk]
    exact HeckeCoset.mk_eq_mk_of_mem
      (atkinLehnerAntiInvolution_bar_mem_doubleCoset N (g : GL (Fin 2) ℚ) g.property)

/-- **Shimura's Proposition 3.8 for `Γ₀(N)`**: for nonzero level `N`, the Hecke ring
`R(Γ₀(N), Δ₀(N))` over any commutative semiring is commutative, the Atkin-Lehner bar being an
anti-involution that fixes every double coset.

This is the level-`N` counterpart of `HeckeRing.GLn.commSemiringHeckeRing`, where transposition
alone does the same job. Not an instance, for the reason given there: the anti-involution is
data. The `@[instance_reducible]` attribute is required by Lean's class-definition
reducibility linter for any `def` of class type; it governs unfolding during instance search
and registers nothing on its own. -/
@[instance_reducible]
noncomputable def commSemiringHeckeRingGamma0 [NeZero N] (R : Type*) [CommSemiring R] :
    CommSemiring (𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) R) :=
  HeckeCosetModule.commSemiringOfAntiInvolution R (atkinLehnerAntiInvolution N)
    (atkinLehnerAntiInvolution_onHeckeCoset_eq_self N)

end HeckeRing.GL2
