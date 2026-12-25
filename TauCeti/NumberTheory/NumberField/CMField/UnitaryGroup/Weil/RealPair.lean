/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.DeterminantVector
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.TateVector
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# The real Weil action of a pair of archimedean unitary groups

Let `E` be a CM field with a CM type `Φ` and `s`, `s′` sign vectors on `n`, `n′`. A pair `(g, h)`
of the archimedean adelic unitary groups `G_∞(s) × G_∞(s′)` (`TauCeti.infiniteAdelicUnitaryGroup`)
acts on the Fock space of the signs `(w, i, j) ↦ s′_i s_j` over the infinite places `w` of `E` by
`∏_w det(h_w)^{γ_w} det(g_w)^{-γ′_w}` times the Weil operator of `z ↦ h z g⁻¹`.

It is `TauCeti.Fock.piPairWeil` over the finite type of infinite places, read through the
components of `G_∞(s)` at the places `w` taken through the embeddings `Φ_w`
(`TauCeti.CMType.unitaryAt`), as elements of the unitary groups `TauCeti.Fock.unitaryGroup s` of
the Fock model (`TauCeti.fockUnitaryAt`).

The order `(g, h) ∈ G_∞(s) × G_∞(s′)` and the signs `pairSigns s′ s` follow
`TauCeti.adelicUnitaryGroup.onHom`, so `h` acts on the rows and `g` on the columns of an
`n′ × n` matrix. In terms of `TauCeti.Fock.piPairWeil` the action of `(g, h)` is the one of the
components of `(h, g)` with weights `(γ, -γ′)`.

## Main definitions

* `TauCeti.realPairWeil`: the real Weil action of `G_∞(s) × G_∞(s′)`.

## Main results

* `TauCeti.realPairWeil_fockUnitaryEquiv_symm`: at points given by families of components, the
  action is `TauCeti.Fock.piPairWeil` of the families.
* `TauCeti.realPairWeil_mk_one_eq`: the action of the first group does not depend on the weight of
  the second.
* `TauCeti.realPairWeil_one_mk_eq`: the action of the second group does not depend on the weight
  of the first.
* `TauCeti.realPairWeil_add_left`: changing the weight of the second group by `δ` multiplies the
  action of `(x, y)` by `∏_w det(Φ_w y_w)^{δ_w}`.
* `TauCeti.continuous_realPairWeil`: the action is jointly continuous.
* `TauCeti.innerSL_realPairWeil`: the action preserves the bounded positive definite form.
* `TauCeti.Fock.HasFiniteMoments.realPairWeil`: the action preserves finite moments.
* `TauCeti.realPairWeil_piTensor`: it acts on external products place by place.
* `TauCeti.realPairWeil_polyVector_of_signBlocks`: if every component of `g` and `h` is block
  diagonal for the signs, the pair sends the polynomial vector `v_P` to a multiple of `v_{P′}`,
  for an explicit linear substitution `P′` of `P`.
* `TauCeti.realPairWeil_polyVector_of_forall_eq`: the same for definite pairs, where every pair
  `(x, y)` is block diagonal and the substitution is `X_w ↦ y_wᵀ X_w (x_w⁻¹)ᵀ`.
* `TauCeti.realPairWeil_vacuum_of_signBlocks`: such a pair multiplies the vacuum by the same scalar.
* `TauCeti.realPairWeil_detVector_eq_self`: if every component of `h` is block diagonal, `(1, h)`
  fixes the determinant vectors whose exponents match the weights.
* `TauCeti.realPairWeil_tateVector_eq_self`: for a bijective sign vector `s`, a sign-preserving
  element of `G_∞(s)` in the second factor fixes `TauCeti.Fock.tateVector s (InfinitePlace E) m` at
  weights `1 - m` and `0`.

## Attribution

Adapted from `New.realPairWeil` and `New.continuous_realPairWeil` in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
commit 72fead102f663d5c7a407964a13dc0cf9d977207, file `grh/src/Lib/Weil/DualPair/WeilAction.lean`:
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/WeilAction.lean
The source action receives families of complex unitary matrices, one for each place, directly;
here `G_∞(s)` is a subgroup of `GL_n(E_∞)`, and Tau Ceti uses the CM type `Φ` to obtain those
complex unitary matrices from the archimedean adelic inputs, through the embeddings `Φ_w`.
The order and the weights are those of the source.

`TauCeti.realPairWeil_polyVector_of_signBlocks` and `TauCeti.realPairWeil_vacuum_of_signBlocks`
are adapted from `New.realPairWeil_polyVector` in `src/Lib/Weil/DualPair/WeilAction.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from `grh-lean` above) and from `New.realPairWeil_vacVector` in the same `grh-lean` file.
The source states block diagonality of the complex components directly; here it is stated for the
components read through `Φ_w`.

`TauCeti.Fock.HasFiniteMoments.realPairWeil` is adapted from
`New.Exchange.isSchwartzVector_realPairWeil` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of the community repository, same commit.

`TauCeti.realPairWeil_detVector_eq_self` is ported from `New.realPairWeil_detVector` in
`src/Lib/SiegelWeil/Tower/TestVector.lean` of the same community repository and commit. The source
fixes the exponents and the weights; here they satisfy one equation for each place and sign.

`TauCeti.realPairWeil_tateVector_eq_self` is adapted from `New.Exchange.realPairWeil_tateVector` in
`grh/src/Lib/SiegelWeil/Tower/TestVector.lean` of `lsernau/grh-lean` (commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).

`TauCeti.realPairWeil_add_left` is adapted from `New.Exchange.realPairWeil_target_eq_smul` in
`grh/src/Lib/Weil/MixedModel/TargetZeroTerm.lean` of `lsernau/grh-lean`, same commit.
-/

public noncomputable section

open NumberField Matrix TauCeti.Fock

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (Φ : CMType E) (s : n → ℤˣ) (s' : n' → ℤˣ) (γ γ' : InfinitePlace E → ℤ)

/-- The real Weil action of `G_∞(s) × G_∞(s′)` with weights `γ`, `γ′`, the components being read
through the CM type `Φ`: the pair `(g, h)` acts by `∏_w det(h_w)^{γ_w} det(g_w)^{-γ′_w}` times
the Weil operator of `z ↦ h z g⁻¹`. -/
def realPairWeil : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s' →*
    FockSpace (blockSign (InfinitePlace E) (pairSigns s' s)) →L[ℂ]
      FockSpace (blockSign (InfinitePlace E) (pairSigns s' s)) :=
  (piPairWeil s' s (InfinitePlace E) γ (-γ')).comp
    (((MonoidHom.pi fun w ↦ fockUnitaryAt Φ w s').comp (MonoidHom.snd _ _)).prod
      ((MonoidHom.pi fun w ↦ fockUnitaryAt Φ w s).comp (MonoidHom.fst _ _)))

/-- The real Weil action of `(g, h)` is the action `TauCeti.Fock.piPairWeil` of the families of
components of `(h, g)` read through `Φ`, with weights `(γ, -γ′)`. -/
theorem realPairWeil_apply (p : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s') :
    realPairWeil Φ s s' γ γ' p = piPairWeil s' s (InfinitePlace E) γ (-γ')
      (fun w ↦ fockUnitaryAt Φ w s' p.2, fun w ↦ fockUnitaryAt Φ w s p.1) :=
  (rfl)

/-- At the points of `G_∞(s) × G_∞(s′)` with families of components `x`, `y`, the real Weil action
is `TauCeti.Fock.piPairWeil` of `(y, x)` with weights `(γ, -γ′)`. -/
theorem realPairWeil_fockUnitaryEquiv_symm (x : InfinitePlace E → unitaryGroup s)
    (y : InfinitePlace E → unitaryGroup s') :
    realPairWeil Φ s s' γ γ' ((fockUnitaryEquiv Φ s).symm x, (fockUnitaryEquiv Φ s').symm y) =
      piPairWeil s' s (InfinitePlace E) γ (-γ') (y, x) := by
  rw [realPairWeil_apply]
  congr 1
  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_) <;>
    · dsimp only
      rw [← fockUnitaryEquiv_apply, ContinuousMulEquiv.apply_symm_apply]

/-- The action of the first group alone does not depend on the weight `γ` of the second group. -/
theorem realPairWeil_mk_one_eq (δ : InfinitePlace E → ℤ) (x : infiniteAdelicUnitaryGroup E s) :
    realPairWeil Φ s s' γ γ' (x, 1) = realPairWeil Φ s s' δ γ' (x, 1) := by
  simp [realPairWeil_apply, piPairWeil_def, piPairCharacter_apply, pairCharacter_apply]

/-- The action of the second group alone does not depend on the weight `γ′` of the first group. -/
theorem realPairWeil_one_mk_eq (δ : InfinitePlace E → ℤ) (y : infiniteAdelicUnitaryGroup E s') :
    realPairWeil Φ s s' γ γ' (1, y) = realPairWeil Φ s s' γ δ (1, y) := by
  simp [realPairWeil_apply, piPairWeil_def, piPairCharacter_apply, pairCharacter_apply]

/-- **Changing the weight of the second group** multiplies the action of `(x, y)` by
`∏_w det(Φ_w y_w)^{δ_w}`: `ω_{γ + δ, γ′}(x, y) = ∏_w det(Φ_w y_w)^{δ_w} · ω_{γ, γ′}(x, y)`. -/
theorem realPairWeil_add_left (δ : InfinitePlace E → ℤ) (x : infiniteAdelicUnitaryGroup E s)
    (y : infiniteAdelicUnitaryGroup E s') :
    realPairWeil Φ s s' (γ + δ) γ' (x, y) =
      ((∏ w, Matrix.GeneralLinearGroup.det (fockUnitaryAt Φ w s' y : GL n' ℂ) ^ δ w : ℂˣ) : ℂ) •
        realPairWeil Φ s s' γ γ' (x, y) := by
  simp only [realPairWeil_apply, piPairWeil_def, piPairCharacter_apply, pairCharacter_apply,
    smul_smul, Pi.add_apply, _root_.zpow_add, ← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 3
  exact funext fun w ↦ by rw [mul_comm (_ ^ γ w), mul_assoc]

/-- The real Weil action is jointly continuous in the pair and the Fock vector. -/
@[fun_prop]
theorem continuous_realPairWeil :
    Continuous fun q : (infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s') ×
        FockSpace (blockSign (InfinitePlace E) (pairSigns s' s)) ↦
      realPairWeil Φ s s' γ γ' q.1 q.2 := by
  simp only [realPairWeil_apply]
  fun_prop

/-- The real Weil action preserves the bounded positive definite form of the Fock model. -/
@[simp]
theorem innerSL_realPairWeil
    (p : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s')
    (v w : FockSpace (blockSign (InfinitePlace E) (pairSigns s' s))) :
    ReproducingModel.innerSL (realPairWeil Φ s s' γ γ' p v) (realPairWeil Φ s s' γ γ' p w) =
      ReproducingModel.innerSL v w := by
  rw [realPairWeil_apply, innerSL_piPairWeil]

/-- The real Weil action of `G_∞(s) × G_∞(s′)` preserves finite moments. -/
theorem _root_.TauCeti.Fock.HasFiniteMoments.realPairWeil
    {v : FockSpace (blockSign (InfinitePlace E) (pairSigns s' s))} (hv : HasFiniteMoments v)
    (p : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s') :
    HasFiniteMoments (realPairWeil Φ s s' γ γ' p v) := by
  rw [realPairWeil_apply]
  exact hv.piPairWeil _ _ _ _ _ _

/-- On an external product of Fock vectors at the infinite places, the real Weil action of
`(g, h)` is the external product of the actions `TauCeti.Fock.pairWeil` of the components
`(h_w, g_w)` read through `Φ_w`, with weights `(γ_w, -γ′_w)`. -/
@[simp]
theorem realPairWeil_piTensor
    (p : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s')
    (v : InfinitePlace E → FockSpace (pairSigns s' s)) :
    realPairWeil Φ s s' γ γ' p (piTensor _ _ v) = piTensor _ _ fun w ↦
      pairWeil s' s (γ w) (-γ' w) (fockUnitaryAt Φ w s' p.2, fockUnitaryAt Φ w s p.1) (v w) := by
  simp only [realPairWeil_apply, piPairWeil_piTensor, Pi.neg_apply]

/-- **Block diagonal real points on polynomial vectors.** Let every component `x_w` of
`x ∈ G_∞(s)` and `y_w` of `y ∈ G_∞(s′)`, read through `Φ_w`, be block diagonal for the signs.
Then the real Weil action of `(x, y)` sends the Fock vector `v_P` of a polynomial `P` in the
variables `X_{w,a,b}` to `c(x, y) • v_{P′}`. Here `c(x, y)` is the product over `w` and the signs
`σ` of `det(y_w|_σ)^(γ_w - #{i : s_i = -σ}) * det(x_w|_σ)^(#{i : s′_i = -σ} - γ′_w)`, where
`|_σ` is the block of sign `σ`, and `P′` is `P` after the substitution
`X_{w,a,b} ↦ ∑_{i,j} m_{w,a,b,i,j} X_{w,i,j}` with `m = (y_w)_{ia} (x_w⁻¹)_{bj}` if
`s′_a = s_b` and `m = (y_w⁻¹)_{ai} (x_w)_{jb}` otherwise. -/
theorem realPairWeil_polyVector_of_signBlocks (x : infiniteAdelicUnitaryGroup E s)
    (y : infiniteAdelicUnitaryGroup E s')
    (hx : ∀ w i j, s i ≠ s j → ((fockUnitaryAt Φ w s x : GL n ℂ) : Matrix n n ℂ) i j = 0)
    (hy : ∀ w i j, s' i ≠ s' j → ((fockUnitaryAt Φ w s' y : GL n' ℂ) : Matrix n' n' ℂ) i j = 0)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    realPairWeil Φ s s' γ γ' (x, y) (polyVector (blockSign (InfinitePlace E) (pairSigns s' s)) P) =
      (∏ w, ∏ σ : ℤˣ,
        (((fockUnitaryAt Φ w s' y : GL n' ℂ) : Matrix n' n' ℂ).toSquareBlock s' σ).det ^
            (γ w - Fintype.card {i // s i = -σ}) *
          (((fockUnitaryAt Φ w s x : GL n ℂ) : Matrix n n ℂ).toSquareBlock s σ).det ^
            (Fintype.card {i // s' i = -σ} - γ' w)) •
        polyVector (blockSign (InfinitePlace E) (pairSigns s' s))
          (MvPolynomial.linearSubst (Matrix.of fun c d : InfinitePlace E × n' × n ↦
            if c.1 = d.1 then
              if s' c.2.1 = s c.2.2 then
                ((fockUnitaryAt Φ c.1 s' y : GL n' ℂ) : Matrix n' n' ℂ) d.2.1 c.2.1 *
                  (((fockUnitaryAt Φ c.1 s x : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ) c.2.2 d.2.2
              else (((fockUnitaryAt Φ c.1 s' y : GL n' ℂ)⁻¹ : GL n' ℂ) : Matrix n' n' ℂ)
                  c.2.1 d.2.1 *
                ((fockUnitaryAt Φ c.1 s x : GL n ℂ) : Matrix n n ℂ) d.2.2 c.2.2
            else 0) P) := by
  rw [realPairWeil_apply, piPairWeil_polyVector_of_signBlocks _ _ _ _ hy hx]
  simp only [Pi.neg_apply, neg_add_eq_sub]

/-- **Definite real points on polynomial vectors.** If all the signs `s`, `s′` are one sign `ε`,
then for `x ∈ G_∞(s)`, `y ∈ G_∞(s′)` the real Weil action of `(x, y)` sends the polynomial vector
`v_P` to `∏_w det(y_w)^{γ_w} det(x_w)^{-γ′_w} • v_{P′}`, where `P′` is `P` with the matrix `X_w` of
variables at each infinite place `w` replaced by `y_wᵀ X_w (x_w⁻¹)ᵀ`. -/
theorem realPairWeil_polyVector_of_forall_eq {ε : ℤˣ} (hs : ∀ i, s i = ε) (hs' : ∀ i, s' i = ε)
    (x : infiniteAdelicUnitaryGroup E s) (y : infiniteAdelicUnitaryGroup E s')
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    realPairWeil Φ s s' γ γ' (x, y) (polyVector (blockSign (InfinitePlace E) (pairSigns s' s)) P) =
      (∏ w, ((fockUnitaryAt Φ w s' y : GL n' ℂ) : Matrix n' n' ℂ).det ^ γ w *
        ((fockUnitaryAt Φ w s x : GL n ℂ) : Matrix n n ℂ).det ^ (-γ' w)) •
        polyVector (blockSign (InfinitePlace E) (pairSigns s' s))
          (MvPolynomial.linearSubst (Matrix.of fun c d : InfinitePlace E × n' × n ↦
            if c.1 = d.1 then
              ((fockUnitaryAt Φ c.1 s' y : GL n' ℂ) : Matrix n' n' ℂ) d.2.1 c.2.1 *
                (((fockUnitaryAt Φ c.1 s x : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ) c.2.2 d.2.2
            else 0) P) := by
  -- No component mixes the signs.
  rw [realPairWeil_polyVector_of_signBlocks Φ s s' γ γ' x y
    (fun _ i j h ↦ absurd ((hs i).trans (hs j).symm) h)
    (fun _ i j h ↦ absurd ((hs' i).trans (hs' j).symm) h)]
  congr 1
  · -- No index has the sign `-ε`, and the block of the sign `ε` is the whole matrix.
    have hcard : Fintype.card {i // s i = -ε} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun i ↦ units_ne_neg_self ε ((hs i).symm.trans i.property)⟩
    have hcard' : Fintype.card {i // s' i = -ε} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun i ↦ units_ne_neg_self ε ((hs' i).symm.trans i.property)⟩
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp only [Finset.prod_mul_distrib, prod_det_toSquareBlock_zpow_of_forall_eq _ hs,
      prod_det_toSquareBlock_zpow_of_forall_eq _ hs', hcard, hcard', Nat.cast_zero, sub_zero,
      zero_sub]
  · simp [hs, hs']

/-- **Block diagonal real points on the vacuum.** If every component of `x ∈ G_∞(s)` and
`y ∈ G_∞(s′)`, read through `Φ_w`, is block diagonal for the signs, the real Weil action of
`(x, y)` multiplies the vacuum by the scalar `c(x, y)` of
`TauCeti.realPairWeil_polyVector_of_signBlocks`. -/
theorem realPairWeil_vacuum_of_signBlocks (x : infiniteAdelicUnitaryGroup E s)
    (y : infiniteAdelicUnitaryGroup E s')
    (hx : ∀ w i j, s i ≠ s j → ((fockUnitaryAt Φ w s x : GL n ℂ) : Matrix n n ℂ) i j = 0)
    (hy : ∀ w i j, s' i ≠ s' j → ((fockUnitaryAt Φ w s' y : GL n' ℂ) : Matrix n' n' ℂ) i j = 0) :
    realPairWeil Φ s s' γ γ' (x, y) ReproducingModel.vacuum =
      (∏ w, ∏ σ : ℤˣ,
        (((fockUnitaryAt Φ w s' y : GL n' ℂ) : Matrix n' n' ℂ).toSquareBlock s' σ).det ^
            (γ w - Fintype.card {i // s i = -σ}) *
          (((fockUnitaryAt Φ w s x : GL n ℂ) : Matrix n n ℂ).toSquareBlock s σ).det ^
            (Fintype.card {i // s' i = -σ} - γ' w)) • ReproducingModel.vacuum := by
  rw [← polyVector_one, realPairWeil_polyVector_of_signBlocks Φ s s' γ γ' x y hx hy,
    map_one (MvPolynomial.linearSubst _)]

/-- **Block diagonal real points fix determinant vectors.** Let every component of `y ∈ G_∞(s′)`,
read through `Φ_w`, be block diagonal for the signs. If the exponents and the weights satisfy
`γ_w + e w (s′_r) = #{i : s_i = -s′_r}` for all `w` and `r`, the real Weil action of `(1, y)` fixes
every determinant vector with the exponents `e`. -/
theorem realPairWeil_detVector_eq_self (e : InfinitePlace E → ℤˣ → ℕ)
    (F : InfinitePlace E → Matrix n n' ℂ) (y : infiniteAdelicUnitaryGroup E s')
    (hy : ∀ w i j, s' i ≠ s' j → ((fockUnitaryAt Φ w s' y : GL n' ℂ) : Matrix n' n' ℂ) i j = 0)
    (he : ∀ w r, γ w + e w (s' r) = Fintype.card {i // s i = -s' r}) :
    realPairWeil Φ s s' γ γ' (1, y) (detVector s' s e F) = detVector s' s e F := by
  rw [realPairWeil_apply]
  simp only [map_one]
  exact piPairWeil_detVector_eq_self e F γ (-γ') (fun w ↦ fockUnitaryAt Φ w s' y) hy he

/-- **Invariance of the Tate test vector under sign-preserving real points.** If `s : n → ℤˣ`
takes each sign `±1` once and every component of `y ∈ G_∞(s)` read through `Φ_w` is block
diagonal for `s`, then `(1, y)` acting in `realPairWeil` with weights `1 - m` and `0` fixes
`TauCeti.Fock.tateVector s (InfinitePlace E) m`. -/
theorem realPairWeil_tateVector_eq_self (hs : Function.Bijective s) (m : InfinitePlace E → ℕ)
    (y : infiniteAdelicUnitaryGroup E s)
    (hy : ∀ w i j, s i ≠ s j → ((fockUnitaryAt Φ w s y : GL n ℂ) : Matrix n n ℂ) i j = 0) :
    realPairWeil Φ s s (fun w ↦ 1 - (m w : ℤ)) 0 (1, y) (tateVector s (InfinitePlace E) m) =
      tateVector s (InfinitePlace E) m := by
  simpa only [realPairWeil_apply, neg_zero, map_one, ← Pi.one_def] using
    piPairWeil_tateVector_eq_self s (InfinitePlace E) hs m (fun w ↦ fockUnitaryAt Φ w s y) hy

end TauCeti
