/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Flip
public import TauCeti.LinearAlgebra.Matrix.Kronecker.StarSwap
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum.Haar
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup

/-!
# The flip of a dual pair

For sign families `t : m → ℤˣ` and `s : n → ℤˣ`, the dual pair `G(s) × G(-t)` acts on `m × n`
matrices by `x ↦ g' x h⁻¹`, and the dual pair `G(t) × G(s)` acts on `n × m` matrices by
`y ↦ h y g⁻¹`. The flip is the weighted conjugate transpose between these two spaces:
`x ↦ ε_s xᴴ ε_t` at the infinite places and `x ↦ u xᴴ` at the finite places, where
`u = α c / star α` (`TauCeti.WeilData.flipScalar`) for a finite integral idele `c` with
`star c * c = -1`.

The flip exchanges the roles of the two members of the dual pair: it matches the space of data
of `Hom(S, V')` with that of `Hom(V, S)`, intertwining the actions of the two pairs, and carries
the rational vectors and theta functionals of one to those of the other. Here `V'` has the
infinite frame of `V` and the finite frame `star u • x_V`.

## Main definitions

* `TauCeti.WeilData.flipCoordChange`: the flip as a change of coordinates
  `W.CoordChange (pairSigns (-t) s) (pairSigns s t) (RingHom.id ℂ)`.
* `TauCeti.WeilData.flipScalar`: the finite scalar `u = α c / star α` of the flip.

## Main results

* `TauCeti.WeilData.flipCoordChange_equiv_apply`: the flip on adelic vectors.
* `TauCeti.WeilData.flipCoordChange_equiv_onHom_smul`: the flip intertwines the actions of the two
  dual pairs on adelic vectors.
* `TauCeti.WeilData.flipCoordChange_equiv_rationalVectors`: the flip carries rational vectors of
  `Hom(S, V')` to rational vectors of `Hom(V, S)`.
* `TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_flipCoordChange_map`: the
  transport of data along the flip carries theta functionals to theta functionals, up to a phase.

## Source

Ported from `src/Lib/Weil/DualPair/Flip.lean` (`New.flipIdele`, `New.flipCoords`,
`New.flipCoords_apply`, `New.weilMultiplier_onHom_swap_neg`,
`New.exists_theta_flipCoords_map_eq_mul`) of leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6` (Apache-2.0), which descends from lsernau/grh-lean.
-/

public section
noncomputable section

open IsDedekindDomain NumberField Matrix
open scoped NumberField.AdeleRing ComplexConjugate Kronecker

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  [DecidableEq (InfinitePlace E)]
  {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  (t : m → ℤˣ) (s : n → ℤˣ)

/-- The **finite scalar of the flip**, `u = α c / star α`. -/
def flipScalar (c : 𝔸ᶠ[E]) : 𝔸ᶠ[E] :=
  (W.α : 𝔸ᶠ[E]) * c * star (↑W.α⁻¹ : 𝔸ᶠ[E])

omit [DecidableEq (InfinitePlace E)] in
/-- The finite scalar of the flip is `α c / star α`. -/
theorem flipScalar_def (c : 𝔸ᶠ[E]) :
    W.flipScalar c = (W.α : 𝔸ᶠ[E]) * c * star (↑W.α⁻¹ : 𝔸ᶠ[E]) :=
  (rfl)

variable {c : 𝔸ᶠ[E]} (hc : star c * c = -1)

include hc in
omit [DecidableEq (InfinitePlace E)] in
/-- The finite scalar `u = α c / star α` of the flip satisfies `star u * u = -1`, as `c` does. -/
theorem star_flipScalar_mul_self_eq_neg_one : star (W.flipScalar c) * W.flipScalar c = -1 := by
  have h₁ : star (W.α : 𝔸ᶠ[E]) * star (↑W.α⁻¹ : 𝔸ᶠ[E]) = 1 := by
    rw [← star_mul, Units.inv_mul, star_one]
  have h₂ : (↑W.α⁻¹ : 𝔸ᶠ[E]) * W.α = 1 := Units.inv_mul _
  simp only [flipScalar_def, star_mul, star_star]
  linear_combination (star c * c) * (star (W.α : 𝔸ᶠ[E]) * star (↑W.α⁻¹ : 𝔸ᶠ[E])) * h₂ +
    (star c * c) * h₁ + hc

variable (hcO : c ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)

/-- **The flip** of a dual pair, as a change of coordinates. -/
def flipCoordChange : W.CoordChange (pairSigns (-t) s) (pairSigns s t) (RingHom.id ℂ) where
  realEquiv := Fock.pairFlipCoords s t (InfinitePlace E)
  finEquiv := mulStarSwapEquiv hc
  map_heisenbergDatum_realEquiv x y := Fock.heisenbergDatum_pairFlipCoords s t x y
  gaussian_realEquiv x := Fock.gaussian_pairFlipCoords s t x
  map_finiteDatum_finEquiv x y := by
    have h2' : star (algebraMap E 𝔸ᶠ[E] 2⁻¹) = algebraMap E 𝔸ᶠ[E] 2⁻¹ := by
      rw [← algebraMap_star_comm, star_inv₀, star_ofNat]
    rw [RingHom.id_apply, finiteDatum_apply, finiteDatum_apply, star_mulStarSwapEquiv_dotProduct,
      mul_neg, ← W.selfDualAddChar_star, star_mul, star_star, h2', mul_comm]
  finiteVacuum_finEquiv z := by
    refine W.finiteVacuum_apply_eq_of_star_dotProduct_eq_neg _ (fun x ↦ ?_) (fun x ↦ ?_) z
    · rw [star_mulStarSwapEquiv_dotProduct, neg_inj]
      exact (Matrix.star_dotProduct x x).symm
    · simp only [IsDedekindDomain.FiniteAdeleRing.mem_piIntegralAdeles, mulStarSwapEquiv_apply]
      refine ⟨fun h q ↦ ?_, fun h p ↦
        mul_mem hcO (NumberField.IsCMField.star_mem_integralAdeles_iff.2 (h _))⟩
      have hq := neg_mem
        (mul_mem hcO (NumberField.IsCMField.star_mem_integralAdeles_iff.2 (h q.swap)))
      rwa [Prod.swap_swap, star_mul, star_star, show -(c * (x q * star c)) = x q by
        linear_combination (-x q) * hc] at hq

/-- The real part of the flip is the flip of coordinates of the real dual pair. -/
@[simp]
theorem flipCoordChange_realEquiv :
    (W.flipCoordChange t s hc hcO).realEquiv = Fock.pairFlipCoords s t (InfinitePlace E) :=
  (rfl)

/-- The finite part of the flip is the scaled conjugate transpose `z ↦ c zᴴ`. -/
@[simp]
theorem flipCoordChange_finEquiv :
    (W.flipCoordChange t s hc hcO).finEquiv = mulStarSwapEquiv hc :=
  (rfl)

/-- The transport of Fock vectors along the real part of the flip is the Fock flip of the real
dual pair. -/
@[simp]
theorem flipCoordChange_realMap
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s t))) :
    (W.flipCoordChange t s hc hcO).realMap v = Fock.pairFlip s t (InfinitePlace E) v := by
  ext y
  simp

/-- The flip on adelic vectors: `x ↦ ε_s xᴴ ε_t` at the infinite places and `x ↦ u xᴴ` at the
finite places, `u = α c / star α`, in the coordinates of pairs of indices. -/
theorem flipCoordChange_equiv_apply (x : (m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) :
    (W.flipCoordChange t s hc hcO).equiv x =
      (fun p ↦ (((s p.1 * t p.2 : ℤˣ) : ℤ) : InfiniteAdeleRing E) * star (x.1 p.swap),
        fun p ↦ W.flipScalar c * star (x.2 p.swap)) := by
  conv_lhs => rw [← W.coordEquiv.apply_symm_apply x, CoordChange.equiv_coordEquiv]
  simp only [coordEquiv_symm_apply, coordEquiv_apply, flipCoordChange]
  refine Prod.ext (funext fun p ↦ funext fun w ↦ ?_) (funext fun p ↦ ?_)
  · simp only [realCoord_apply]
    rw [RingEquiv.symm_apply_eq, CMType.completionRingEquiv_apply, Fock.pairFlipCoords_apply,
      pairSigns_apply, realCoord_symm_apply]
    have hκ : (W.realScale w : ℂ) ≠ 0 := W.ofReal_realScale_ne_zero w
    rw [← Φ.infiniteAdeleToComplex_apply w
      ((((s p.1 * t p.2 : ℤˣ) : ℤ) : InfiniteAdeleRing E) * star (x.1 p.swap))]
    simp only [map_mul, map_intCast, Φ.infiniteAdeleToComplex_star]
    simp only [Φ.infiniteAdeleToComplex_apply, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    field_simp
  · simp only [finCoord_apply, finCoord_symm_apply, mulStarSwapEquiv_apply, Pi.smul_apply,
      Units.smul_def, smul_eq_mul, star_mul, flipScalar_def]
    ring

/-- **The flip intertwines the actions of the pairs on adelic vectors**: for `g ∈ G(t)`,
`h ∈ G(s)` and `g' ∈ G(-t)` with the matrices of `g`, the flip carries `x ↦ g' x h⁻¹` on `m × n`
matrices to `y ↦ h y g⁻¹` on `n × m` matrices. -/
theorem flipCoordChange_equiv_onHom_smul (g : adelicUnitaryGroup E t) (h : adelicUnitaryGroup E s)
    {g' : adelicUnitaryGroup E (-t)}
    (hg : (g' : GL m (InfiniteAdeleRing E) × GL m 𝔸ᶠ[E]) = g)
    (x : (m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) :
    (W.flipCoordChange t s hc hcO).equiv (adelicUnitaryGroup.onHom E s (-t) (h, g') • x) =
      adelicUnitaryGroup.onHom E t s (g, h) • (W.flipCoordChange t s hc hcO).equiv x := by
  rw [adelicUnitaryGroup.smul_eq_mulVec, adelicUnitaryGroup.smul_eq_mulVec,
    flipCoordChange_equiv_apply, flipCoordChange_equiv_apply, adelicUnitaryGroup.coe_onHom_fst,
    adelicUnitaryGroup.coe_onHom_snd, adelicUnitaryGroup.coe_onHom_fst,
    adelicUnitaryGroup.coe_onHom_snd, hg]
  refine Prod.ext ?_ ?_
  · simp only [Units.val_mul, Int.cast_mul]
    have hg₁ (k b : m) :
        (((g : GL m (InfiniteAdeleRing E) × GL m 𝔸ᶠ[E]).1⁻¹ : GL m _) : Matrix m m _) k b *
          ((t k : ℤ) : _) =
          star (((g : GL m (InfiniteAdeleRing E) × GL m 𝔸ᶠ[E]).1 : Matrix m m _) b k) *
            ((t b : ℤ) : InfiniteAdeleRing E) := by
      have := congrFun₂ (mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf g.property.1) k b
      simp only [diagonal_mul, mul_diagonal, Matrix.star_apply] at this
      linear_combination this
    have hh₁ (a l : n) : ((s a : ℤ) : InfiniteAdeleRing E) *
        star ((((h : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) : Matrix n n _) l a) =
          ((h : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _) a l *
            ((s l : ℤ) : InfiniteAdeleRing E) := by
      have := congrFun₂ (mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf
        ((star_mem_unitaryGroupOf_iff_of_mul_self_eq_one
          (diagonal_intCast_units_mul_self s)).2 h.property.1)) a l
      simpa [diagonal_mul, mul_diagonal, Matrix.star_apply] using this
    exact mul_star_kronecker_mulVec_swap hg₁ hh₁ x.1
  · set u := W.flipScalar c
    have hg₂ (k b : m) :
        (((g : GL m (InfiniteAdeleRing E) × GL m 𝔸ᶠ[E]).2⁻¹ : GL m _) : Matrix m m 𝔸ᶠ[E]) k b * 1 =
          star (((g : GL m (InfiniteAdeleRing E) × GL m 𝔸ᶠ[E]).2 : Matrix m m 𝔸ᶠ[E]) b k) * 1 := by
      rw [coe_inv_eq_star_of_mem_unitarySubgroup g.property.2, Matrix.star_apply]
    have hh₂ (a l : n) : u *
        star ((((h : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) : Matrix n n _) l a) =
          ((h : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n _) a l * u := by
      rw [coe_inv_eq_star_of_mem_unitarySubgroup h.property.2, Matrix.star_apply, star_star,
        mul_comm]
    simpa only [mul_one] using mul_star_kronecker_mulVec_swap hg₂ hh₂ x.2

section Rational

variable {t s} (V : FramedHermitianSpace E t) (S : FramedHermitianSpace E s)

omit [DecidableEq (InfinitePlace E)] in
/-- The infinite part of the flip of the rational vector of `γ` in `Hom(S, V')`, where `V'` has the
infinite frame of `V`, is the infinite part of the rational vector of `J_S⁻¹ γ* J_V` in
`Hom(V, S)`. -/
private theorem mul_star_inv_frame_fst_hom_mulVec_swap {t' : m → ℤˣ}
    {V' : FramedHermitianSpace E t'}
    (h_inf : V'.frame.1 = V.frame.1) (γ : m × n → E) :
    (fun p : n × m ↦ (((s p.1 * t p.2 : ℤˣ) : ℤ) : InfiniteAdeleRing E) *
        star (((((S.hom V').frame.1⁻¹ : GL (m × n) _) : Matrix (m × n) (m × n) _) *ᵥ
          (algebraMap E (InfiniteAdeleRing E) ∘ γ)) p.swap)) =
      (((V.hom S).frame.1⁻¹ : GL (n × m) _) : Matrix (n × m) (n × m) _) *ᵥ
        (algebraMap E (InfiniteAdeleRing E) ∘
          ((S.gram⁻¹ ⊗ₖ V.gramᵀ) *ᵥ fun p : n × m ↦ star (γ p.swap))) := by
  set εs := diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E))
  set εt := diagonal (fun i ↦ ((t i : ℤ) : InfiniteAdeleRing E))
  have hg (k b : m) : ((εt * V.gram.map (algebraMap E (InfiniteAdeleRing E)) *
      (V.frame.1 : Matrix m m _) : Matrix m m (InfiniteAdeleRing E))) k b *
      ((t k : ℤ) : InfiniteAdeleRing E) =
        star ((((V.frame.1⁻¹ : GL m _) : Matrix m m (InfiniteAdeleRing E))) b k) *
          ((t b : ℤ) : InfiniteAdeleRing E) := by
    have h := congrFun₂ V.star_inv_frame_fst_mul_diagonal k b
    simp only [mul_diagonal, Matrix.star_apply] at h
    simp only [Matrix.mul_assoc, εt, diagonal_mul]
    rw [h]
    linear_combination ((V.gram.map (algebraMap E (InfiniteAdeleRing E)) *
      (V.frame.1 : Matrix m m (InfiniteAdeleRing E)) : Matrix m m _)) k b *
      Int.cast_units_mul_self (R := InfiniteAdeleRing E) (t k)
  have hh (a l : n) : ((s a : ℤ) : InfiniteAdeleRing E) *
      star ((S.frame.1 : Matrix n n (InfiniteAdeleRing E)) l a) =
        ((((S.frame.1⁻¹ : GL n _) : Matrix n n _) *
          (S.gram⁻¹.map (algebraMap E (InfiniteAdeleRing E)) * εs) : Matrix n n _)) a l *
          ((s l : ℤ) : InfiniteAdeleRing E) := by
    rw [← Matrix.mul_assoc, S.inv_frame_fst_mul_inv_gram_map]
    simp only [εs, diagonal_mul, mul_diagonal, Matrix.star_apply]
    linear_combination (-((s a : ℤ) : InfiniteAdeleRing E) *
      star ((S.frame.1 : Matrix n n (InfiniteAdeleRing E)) l a)) *
        Int.cast_units_mul_self (R := InfiniteAdeleRing E) (s l)
  simp only [Units.val_mul, Int.cast_mul]
  rw [FramedHermitianSpace.coe_inv_frame_fst_hom, FramedHermitianSpace.coe_inv_frame_fst_hom, h_inf,
    mul_star_kronecker_mulVec_swap hg hh, transpose_mul, mul_kronecker_mul,
    ← mulVec_mulVec]
  congr 1
  have hv : (diagonal fun p : n × m ↦ ((s p.1 : ℤ) : InfiniteAdeleRing E) * ((t p.2 : ℤ) : _)) *ᵥ
      (fun p : n × m ↦ ((s p.1 : ℤ) : InfiniteAdeleRing E) * ((t p.2 : ℤ) : _) *
        star ((algebraMap E (InfiniteAdeleRing E) ∘ γ) p.swap)) =
      algebraMap E (InfiniteAdeleRing E) ∘ fun p : n × m ↦ star (γ p.swap) := by
    funext q
    simp only [mulVec_diagonal, Function.comp_apply, algebraMap_star_comm]
    linear_combination star (algebraMap E (InfiniteAdeleRing E) (γ q.swap)) *
      ((((t q.2 : ℤ) : InfiniteAdeleRing E)) * ((t q.2 : ℤ) : InfiniteAdeleRing E) *
        Int.cast_units_mul_self (R := InfiniteAdeleRing E) (s q.1) +
          Int.cast_units_mul_self (R := InfiniteAdeleRing E) (t q.2))
  have hR (M : Matrix (n × m) (n × m) E) (v : n × m → E) :
      algebraMap E (InfiniteAdeleRing E) ∘ (M *ᵥ v) =
        M.map (algebraMap E (InfiniteAdeleRing E)) *ᵥ (algebraMap E (InfiniteAdeleRing E) ∘ v) :=
    funext fun i ↦ RingHom.map_mulVec _ _ _ i
  rw [transpose_mul, mul_kronecker_mul, ← mulVec_mulVec, diagonal_transpose,
    diagonal_kronecker_diagonal, hv, hR, map_kronecker, transpose_map]

variable {u : 𝔸ᶠ[E]} (hu : star u * u = -1)

include hu in
omit [DecidableEq (InfinitePlace E)] in
/-- The finite part of the flip of the rational vector of `γ` in `Hom(S, V')`, scaled by `u`, where
`V'` has the finite frame `star u • x_V` and `star u * u = -1`, is the finite part of the rational
vector of `J_S⁻¹ γ* J_V` in `Hom(V, S)`. -/
private theorem mul_star_inv_frame_snd_hom_mulVec_swap {t' : m → ℤˣ}
    {V' : FramedHermitianSpace E t'}
    (h_fin : (V'.frame.2 : Matrix m m 𝔸ᶠ[E]) = star u • (V.frame.2 : Matrix m m 𝔸ᶠ[E]))
    (γ : m × n → E) :
    (fun p : n × m ↦ u * star (((((S.hom V').frame.2⁻¹ : GL (m × n) _) :
        Matrix (m × n) (m × n) _) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ γ)) p.swap)) =
      (((V.hom S).frame.2⁻¹ : GL (n × m) _) : Matrix (n × m) (n × m) _) *ᵥ
        (algebraMap E 𝔸ᶠ[E] ∘ ((S.gram⁻¹ ⊗ₖ V.gramᵀ) *ᵥ fun p : n × m ↦ star (γ p.swap))) := by
  have h_inv : ((V'.frame.2⁻¹ : GL m 𝔸ᶠ[E]) : Matrix m m 𝔸ᶠ[E]) =
      (-u) • ((V.frame.2⁻¹ : GL m 𝔸ᶠ[E]) : Matrix m m 𝔸ᶠ[E]) := by
    refine Units.inv_eq_of_mul_eq_one_left ?_
    rw [h_fin, smul_mul_smul_comm, Units.inv_mul, neg_mul, mul_comm, hu, neg_neg, one_smul]
  have hg (k b : m) : ((-star u) • (V.gram.map (algebraMap E 𝔸ᶠ[E]) *
      (V.frame.2 : Matrix m m 𝔸ᶠ[E])) : Matrix m m 𝔸ᶠ[E]) k b * 1 =
        star (((-u) • ((V.frame.2⁻¹ : GL m 𝔸ᶠ[E]) : Matrix m m 𝔸ᶠ[E])) b k) * 1 := by
    rw [← V.star_inv_frame_snd]
    simp [Matrix.star_apply]
  have hh (a l : n) : u * star ((S.frame.2 : Matrix n n 𝔸ᶠ[E]) l a) =
      ((((S.frame.2⁻¹ : GL n _) : Matrix n n _) * S.gram⁻¹.map (algebraMap E 𝔸ᶠ[E]) :
        Matrix n n _)) a l * u := by
    rw [S.inv_frame_snd_mul_inv_gram_map, Matrix.star_apply, mul_comm]
  have hR (M : Matrix (n × m) (n × m) E) (v : n × m → E) :
      algebraMap E 𝔸ᶠ[E] ∘ (M *ᵥ v) = M.map (algebraMap E 𝔸ᶠ[E]) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ v) :=
    funext fun i ↦ RingHom.map_mulVec _ _ _ i
  rw [FramedHermitianSpace.coe_inv_frame_snd_hom, FramedHermitianSpace.coe_inv_frame_snd_hom, h_inv]
  have key := mul_star_kronecker_mulVec_swap (ε := fun _ ↦ u) (δ := fun _ ↦ 1)
    (ε' := fun _ ↦ u) (δ' := fun _ ↦ 1) hg hh (algebraMap E 𝔸ᶠ[E] ∘ γ)
  simp only [mul_one] at key
  rw [key, transpose_smul, kronecker_smul, smul_mulVec, transpose_mul, mul_kronecker_mul,
    ← mulVec_mulVec, hR, map_kronecker, transpose_map, ← mulVec_smul, ← mulVec_smul]
  congr 2
  funext p
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [algebraMap_star_comm]
  linear_combination (-star (algebraMap E 𝔸ᶠ[E] (γ p.swap))) * hu

/-- **The flip matches rational vectors**: if `V'` has the infinite frame of `V` and the finite
frame `star u • x_V`, `u = α c / star α`, the flip carries the rational vector of `γ` in
`Hom(S, V')` to the rational vector of `J_S⁻¹ γ* J_V` in `Hom(V, S)`. -/
theorem flipCoordChange_equiv_rationalVectors {V' : FramedHermitianSpace E (-t)}
    (h_inf : V'.frame.1 = V.frame.1)
    (h_fin : (V'.frame.2 : Matrix m m 𝔸ᶠ[E]) =
      star (W.flipScalar c) • (V.frame.2 : Matrix m m 𝔸ᶠ[E]))
    (γ : m × n → E) :
    (W.flipCoordChange t s hc hcO).equiv ((S.hom V').rationalVectors γ) =
      (V.hom S).rationalVectors ((S.gram⁻¹ ⊗ₖ V.gramᵀ) *ᵥ fun p : n × m ↦ star (γ p.swap)) := by
  rw [flipCoordChange_equiv_apply, FramedHermitianSpace.rationalVectors_apply,
    FramedHermitianSpace.rationalVectors_apply]
  exact Prod.ext (mul_star_inv_frame_fst_hom_mulVec_swap V S h_inf γ)
    (mul_star_inv_frame_snd_hom_mulVec_swap V S (W.star_flipScalar_mul_self_eq_neg_one hc) h_fin γ)

/-- Every rational vector of `Hom(V, S)` is the flip of a rational vector of `Hom(S, V')`. -/
theorem exists_flipCoordChange_equiv_rationalVectors_eq {V' : FramedHermitianSpace E (-t)}
    (h_inf : V'.frame.1 = V.frame.1)
    (h_fin : (V'.frame.2 : Matrix m m 𝔸ᶠ[E]) =
      star (W.flipScalar c) • (V.frame.2 : Matrix m m 𝔸ᶠ[E]))
    (γ' : n × m → E) :
    ∃ γ, (W.flipCoordChange t s hc hcO).equiv ((S.hom V').rationalVectors γ) =
      (V.hom S).rationalVectors γ' := by
  set w := (S.gram ⊗ₖ V.gram⁻¹ᵀ) *ᵥ γ'
  refine ⟨fun p ↦ star (w p.swap), ?_⟩
  rw [W.flipCoordChange_equiv_rationalVectors hc hcO V S h_inf h_fin]
  congr 1
  simp only [Prod.swap_swap, star_star]
  rw [mulVec_mulVec, ← mul_kronecker_mul, ← transpose_mul,
    Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 S.isUnit_gram),
    Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 V.isUnit_gram), transpose_one,
    one_kronecker_one, one_mulVec]

end Rational

end TauCeti.WeilData

namespace TauCeti.ReproducingModel.IsThetaFunctional

open WeilData MeasureTheory

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {W : WeilData Φ}
  [DecidableEq (InfinitePlace E)] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] {t : m → ℤˣ} {s : n → ℤˣ} {V : FramedHermitianSpace E t}
  {S : FramedHermitianSpace E s} {c : 𝔸ᶠ[E]}

/-- **The flip keeps theta functionals up to a phase**: if `V'` has the infinite frame of `V` and
the finite frame `star u • x_V`, `u = α c / star α`, then for theta functionals `θ'` of
`Hom(S, V')` and `θ` of `Hom(V, S)` there is `z` with `‖z‖ = 1` and `θ'(D f) = z θ(f)` for all
data `f`, where `D` is the transport of data along the flip. -/
theorem exists_norm_eq_one_apply_flipCoordChange_map (hc : star c * c = -1)
    (hcO : c ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) {V' : FramedHermitianSpace E (-t)}
    (h_inf : V'.frame.1 = V.frame.1)
    (h_fin : (V'.frame.2 : Matrix m m 𝔸ᶠ[E]) =
      star (W.flipScalar c) • (V.frame.2 : Matrix m m 𝔸ᶠ[E]))
    {ν : Measure (((n × m → InfiniteAdeleRing E) × (n × m → 𝔸ᶠ[E])) ⧸
      (V.hom S).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {ν' : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
      (S.hom V').rationalVectors.range)} [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s t) →L[ℂ] ℂ} {θ' : W.spaceOfData (pairSigns (-t) s) →L[ℂ] ℂ}
    (hθ' : IsThetaFunctional (S.hom V').rationalVectors ν' θ')
    (hθ : IsThetaFunctional (V.hom S).rationalVectors ν θ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ f, θ' ((W.flipCoordChange t s hc hcO).map f) = z * θ f :=
  hθ'.exists_norm_eq_one_apply_coordChange_map hθ _
    (W.exists_flipCoordChange_equiv_rationalVectors_eq hc hcO V S h_inf h_fin)

end TauCeti.ReproducingModel.IsThetaFunctional
