/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Flip
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup

/-!
# The flip of a dual pair

For sign families `t : m → ℤˣ` and `s : n → ℤˣ`, the dual pair `G(s) × G(-t)` acts on `m × n`
matrices by `x ↦ g' x h⁻¹`, and the dual pair `G(t) × G(s)` acts on `n × m` matrices by
`y ↦ h y g⁻¹`. The flip is the signed adjoint between these two spaces: `x ↦ ε_s xᴴ ε_t` at the
infinite places and `x ↦ (α c / star α) xᴴ` at the finite places, for a finite integral idele `c`
with `star c * c = -1`.

## Main results

* `WeilData.flipCoordChange`: the flip as a change of coordinates
  `W.CoordChange (pairSigns (-t) s) (pairSigns s t) (RingHom.id ℂ)`.
* `WeilData.flipCoordChange_equiv`: the flip on adelic vectors.
* `WeilData.flipCoordChange_equiv_onHom_smul`: the flip intertwines the actions of the two dual
  pairs on adelic vectors.
* `WeilData.weilMultiplier_eq_of_transpose`: the adelic multiplier of a reindexed transpose.
* `WeilData.flipCoordChange_equiv_rationalVectors`: the flip carries rational vectors of
  `Hom(S, V')` to rational vectors of `Hom(V, S)`, when `V'` has the infinite frame of `V` and
  the finite frame `star u • x_V`.
* `WeilData.exists_norm_eq_one_theta_flipCoordChange_map`: the transport of data along the flip
  carries theta functionals to theta functionals, up to a phase.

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

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  [DecidableEq (InfinitePlace E)]
  {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  (t : m → ℤˣ) (s : n → ℤˣ)

omit [DecidableEq m] [DecidableEq n] in
/-- **The adjoint intertwines the actions on maps.** Over a commutative star ring, let `δ` and `ε`
be families of elements squaring to `1`, `g` an invertible `m × m` matrix and `h` an invertible
`n × n` matrix with `g⁻¹ δ = gᴴ δ` and `ε (h⁻¹)ᴴ = h ε` entrywise. Then the signed adjoint
`F x = ε xᴴ δ` of `m × n` matrices carries `x ↦ g x h⁻¹` to `y ↦ h y g⁻¹`, in the coordinates of
pairs of indices. -/
theorem _root_.TauCeti.Matrix.signedAdjoint_kronecker_mulVec {R : Type*} [CommRing R] [StarRing R]
    {δ : m → R} {ε : n → R} {g : Matrix m m R} {g' : Matrix m m R} {h h' : Matrix n n R}
    (hg : ∀ k b, g' k b * δ k = star (g b k) * δ b)
    (hh : ∀ a l, ε a * star (h' l a) = h a l * ε l) (x : m × n → R) :
    (fun p : n × m ↦ ε p.1 * δ p.2 * star (((g ⊗ₖ h'ᵀ) *ᵥ x) p.swap)) =
      (h ⊗ₖ g'ᵀ) *ᵥ fun p : n × m ↦ ε p.1 * δ p.2 * star (x p.swap) := by
  funext ⟨a, b⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, transpose_apply,
    Prod.swap_prod_mk, star_sum, star_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  linear_combination (δ b * star (g b k) * star (x (k, l))) * hh a l -
    (h a l * ε l * star (x (k, l))) * hg k b

variable {c : 𝔸ᶠ[E]} (hc : star c * c = -1)

/-- The finite part of the flip: `z ↦ ((i, j) ↦ c · conj z_{(j, i)})`, for `star c * c = -1`. -/
def flipFinEquiv : (m × n → 𝔸ᶠ[E]) ≃ₜ+ (n × m → 𝔸ᶠ[E]) :=
  ContinuousAddEquiv.mk'
    { toFun := fun z p ↦ c * star (z p.swap)
      invFun := fun z p ↦ -(c * star (z p.swap))
      left_inv := fun z ↦ funext fun p ↦ by
        simp only [Prod.swap_swap, star_mul, star_star]
        linear_combination (-z p) * hc
      right_inv := fun z ↦ funext fun p ↦ by
        simp only [Prod.swap_swap, star_neg, star_mul, star_star]
        linear_combination (-z p) * hc
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
    fun x y ↦ funext fun p ↦ by simp [mul_add]

omit [DecidableEq (InfinitePlace E)] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
@[simp]
theorem flipFinEquiv_apply (z : m × n → 𝔸ᶠ[E]) (p : n × m) :
    flipFinEquiv hc z p = c * star (z p.swap) :=
  (rfl)

omit [DecidableEq (InfinitePlace E)] [DecidableEq m] [DecidableEq n] in
/-- The finite part of the flip conjugates and negates the hermitian pairing:
`(B y)* (B x) = -conj (y* x)`. -/
theorem star_flipFinEquiv_dotProduct (x y : m × n → 𝔸ᶠ[E]) :
    star (flipFinEquiv hc y) ⬝ᵥ flipFinEquiv hc x = -star (star y ⬝ᵥ x) := by
  simp only [dotProduct, star_sum, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p ↦ ?_
  simp only [Pi.star_apply, flipFinEquiv_apply, star_mul, star_star, Equiv.prodComm_apply]
  linear_combination (y p.swap * star (x p.swap)) * hc

variable (hcO : c ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)

/-- **The flip** of a dual pair, as a change of coordinates. -/
def flipCoordChange : W.CoordChange (pairSigns (-t) s) (pairSigns s t) (RingHom.id ℂ) where
  realEquiv := Fock.pairFlipCoords s t (InfinitePlace E)
  finEquiv := flipFinEquiv hc
  map_heisenbergDatum_realEquiv x y := Fock.heisenbergDatum_pairFlipCoords s t x y
  gaussian_realEquiv x := Fock.gaussian_pairFlipCoords s t x
  map_finiteDatum_finEquiv x y := by
    have h2' : star (algebraMap E 𝔸ᶠ[E] 2⁻¹) = algebraMap E 𝔸ᶠ[E] 2⁻¹ := by
      rw [← algebraMap_star_comm, star_inv₀, star_ofNat]
    rw [RingHom.id_apply, finiteDatum_apply, finiteDatum_apply, star_flipFinEquiv_dotProduct,
      mul_neg, ← W.selfDualAddChar_star, star_mul, star_star, h2', mul_comm]
  finiteVacuum_finEquiv z := by
    refine W.finiteVacuum_apply_eq_of_star_dotProduct_eq_neg _ (fun x ↦ ?_) (fun x ↦ ?_) z
    · rw [star_flipFinEquiv_dotProduct, neg_inj]
      exact (Matrix.star_dotProduct x x).symm
    · simp only [IsDedekindDomain.FiniteAdeleRing.mem_piIntegralAdeles, flipFinEquiv_apply]
      refine ⟨fun h q ↦ ?_, fun h p ↦
        mul_mem hcO (NumberField.IsCMField.star_mem_integralAdeles_iff.2 (h _))⟩
      have hq := neg_mem
        (mul_mem hcO (NumberField.IsCMField.star_mem_integralAdeles_iff.2 (h q.swap)))
      rwa [Prod.swap_swap, star_mul, star_star, show -(c * (x q * star c)) = x q by
        linear_combination (-x q) * hc] at hq

/-- The flip on adelic vectors: `x ↦ ε_s xᴴ ε_t` at the infinite places and
`x ↦ (α c / star α) xᴴ` at the finite places, in the coordinates of pairs of indices. -/
theorem flipCoordChange_equiv (x : (m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) :
    (W.flipCoordChange t s hc hcO).equiv x =
      (fun p ↦ (((s p.1 * t p.2 : ℤˣ) : ℤ) : InfiniteAdeleRing E) * star (x.1 p.swap),
        fun p ↦ (W.α : 𝔸ᶠ[E]) * c * star (↑W.α⁻¹ : 𝔸ᶠ[E]) * star (x.2 p.swap)) := by
  conv_lhs => rw [← W.coordEquiv.apply_symm_apply x, CoordChange.equiv_coordEquiv]
  simp only [coordEquiv_symm_apply, coordEquiv_apply, flipCoordChange]
  refine Prod.ext (funext fun p ↦ funext fun w ↦ ?_) (funext fun p ↦ ?_)
  · simp only [realCoord_apply]
    rw [RingEquiv.symm_apply_eq, CMType.completionRingEquiv_apply, Fock.pairFlipCoords_apply,
      pairSigns_apply, realCoord_symm_apply]
    have hκ : (W.realScale w : ℂ) ≠ 0 := W.ofReal_realScale_ne_zero w
    -- `E_∞` is the product of the completions, so its operations are computed placewise.
    have h_w : ((((s p.1 * t p.2 : ℤˣ) : ℤ) : InfiniteAdeleRing E) * star (x.1 p.swap)) w =
        (((s p.1 * t p.2 : ℤˣ) : ℤ) : w.val.Completion) * (star (x.1 p.swap)) w := rfl
    rw [h_w, (Φ.completionEmbedding w).map_mul, map_intCast (Φ.completionEmbedding w),
      Φ.completionEmbedding_star_apply]
    simp only [map_mul, map_inv₀, Complex.conj_ofReal]
    field_simp
  · simp only [finCoord_apply, finCoord_symm_apply, flipFinEquiv_apply, Pi.smul_apply,
      Units.smul_def, smul_eq_mul, star_mul]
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
  rw [adelicUnitaryGroup.smul_eq_mulVec, adelicUnitaryGroup.smul_eq_mulVec, flipCoordChange_equiv,
    flipCoordChange_equiv, adelicUnitaryGroup.coe_onHom_fst, adelicUnitaryGroup.coe_onHom_snd,
    adelicUnitaryGroup.coe_onHom_fst, adelicUnitaryGroup.coe_onHom_snd, hg]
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
    exact Matrix.signedAdjoint_kronecker_mulVec hg₁ hh₁ x.1
  · set u := (W.α : 𝔸ᶠ[E]) * c * star (↑W.α⁻¹ : 𝔸ᶠ[E])
    have hg₂ (k b : m) :
        (((g : GL m (InfiniteAdeleRing E) × GL m 𝔸ᶠ[E]).2⁻¹ : GL m _) : Matrix m m 𝔸ᶠ[E]) k b * 1 =
          star (((g : GL m (InfiniteAdeleRing E) × GL m 𝔸ᶠ[E]).2 : Matrix m m 𝔸ᶠ[E]) b k) * 1 := by
      rw [coe_inv_eq_star_of_mem_unitarySubgroup g.property.2, Matrix.star_apply]
    have hh₂ (a l : n) : u *
        star ((((h : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) : Matrix n n _) l a) =
          ((h : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n _) a l * u := by
      rw [coe_inv_eq_star_of_mem_unitarySubgroup h.property.2, Matrix.star_apply, star_star,
        mul_comm]
    simpa only [mul_one] using Matrix.signedAdjoint_kronecker_mulVec hg₂ hh₂ x.2

omit [DecidableEq (InfinitePlace E)] in
/-- **The multiplier of a reindexed transpose**: if `e : n₁ ≃ n₂` carries the signs `σ₂` to `σ₁`
and the matrices of `k₂ ∈ G(σ₂)` are the transposes of those of `k₁ ∈ G(σ₁)` reindexed along
`e`, then `Δ(k₂) = Δ(k₁)`. -/
theorem weilMultiplier_eq_of_transpose {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {σ₁ : n₁ → ℤˣ} {σ₂ : n₂ → ℤˣ} (e : n₁ ≃ n₂)
    (hσ : ∀ i, σ₂ (e i) = σ₁ i) {k₁ : adelicUnitaryGroup E σ₁} {k₂ : adelicUnitaryGroup E σ₂}
    (h_inf : ∀ i j,
      ((k₂ : GL n₂ (InfiniteAdeleRing E) × GL n₂ 𝔸ᶠ[E]).1 : Matrix n₂ n₂ (InfiniteAdeleRing E))
          (e i) (e j) =
        ((k₁ : GL n₁ (InfiniteAdeleRing E) × GL n₁ 𝔸ᶠ[E]).1 :
          Matrix n₁ n₁ (InfiniteAdeleRing E)) j i)
    (h_fin : ∀ i j,
      ((k₂ : GL n₂ (InfiniteAdeleRing E) × GL n₂ 𝔸ᶠ[E]).2 : Matrix n₂ n₂ 𝔸ᶠ[E]) (e i) (e j) =
      ((k₁ : GL n₁ (InfiniteAdeleRing E) × GL n₁ 𝔸ᶠ[E]).2 : Matrix n₁ n₁ 𝔸ᶠ[E]) j i) :
    W.weilMultiplier k₂ = W.weilMultiplier k₁ := by
  rw [weilMultiplier_def, weilMultiplier_def]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ congrArg conj ?_
    obtain rfl : σ₂ = σ₁ ∘ e.symm :=
      funext fun j ↦ by rw [Function.comp_apply, ← hσ, e.apply_symm_apply]
    have h_mat : ((Φ.unitaryAt w (σ₁ ∘ e.symm) (adelicUnitaryGroup.infinitePart E _ k₂) :
          GL n₂ ℂ) : Matrix n₂ n₂ ℂ) =
        (((Φ.unitaryAt w σ₁ (adelicUnitaryGroup.infinitePart E σ₁ k₁) :
          GL n₁ ℂ) : Matrix n₁ n₁ ℂ))ᵀ.submatrix e.symm e.symm := by
      ext x y
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      simp [h_inf]
    rw [h_mat, Fock.det_negBlock_submatrix]
    refine (congrArg det ?_).trans (det_transpose _)
    ext x y
    simp [Fock.negBlock_apply]
  · have h_gl : (adelicUnitaryGroup.finitePart E σ₂ k₂ : GL n₂ 𝔸ᶠ[E]) =
        e.reindexGL 𝔸ᶠ[E] (GeneralLinearGroup.transposeMulEquiv n₁
          (adelicUnitaryGroup.finitePart E σ₁ k₁ : GL n₁ 𝔸ᶠ[E])).unop := by
      refine Units.ext (Matrix.ext fun x y ↦ ?_)
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      simp [h_fin]
    rw [h_gl, finMultiplier_reindexGL, finMultiplier_transpose]

section Rational

variable {t s} (V : FramedHermitianSpace E t) (S : FramedHermitianSpace E s)

omit [DecidableEq (InfinitePlace E)] in
/-- At the infinite places, `x⁻¹ J⁻¹ = diag(s) x*`. -/
theorem _root_.TauCeti.FramedHermitianSpace.inv_frame_fst_mul_inv_gram_map :
    ((S.frame.1⁻¹ : GL n (InfiniteAdeleRing E)) : Matrix n n _) * S.gram⁻¹.map (algebraMap E _) =
      diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
        star (S.frame.1 : Matrix n n (InfiniteAdeleRing E)) := by
  have h := S.inv_frame_fst_mul_inv_gram_map_mul_inv_star
  rw [← Units.coe_star, ← Matrix.coe_units_inv, ← Matrix.coe_units_inv] at h
  rw [← h, ← Units.coe_star, Units.inv_mul_cancel_right]

omit [DecidableEq (InfinitePlace E)] in
/-- At the finite places, `x⁻¹ J⁻¹ = x*`. -/
theorem _root_.TauCeti.FramedHermitianSpace.inv_frame_snd_mul_inv_gram_map :
    ((S.frame.2⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n _) * S.gram⁻¹.map (algebraMap E _) =
      star (S.frame.2 : Matrix n n 𝔸ᶠ[E]) := by
  have h := S.inv_frame_snd_mul_inv_gram_map_mul_inv_star
  rw [← Units.coe_star, ← Matrix.coe_units_inv, ← Matrix.coe_units_inv] at h
  rw [← Units.coe_star, ← Matrix.one_mul ((star S.frame.2 : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]),
    ← h, Units.inv_mul_cancel_right]

omit [DecidableEq (InfinitePlace E)] in
/-- The infinite part of the flip of a rational vector of `Hom(S, V')`, where `V'` has the
infinite frame of `V`. -/
theorem flip_inv_frame_fst_hom_mulVec {V' : FramedHermitianSpace E (-t)}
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
    Matrix.signedAdjoint_kronecker_mulVec hg hh, transpose_mul, mul_kronecker_mul,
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
/-- The finite part of the flip of a rational vector of `Hom(S, V')`, where `V'` has the finite
frame `star u • x_V` and `star u * u = -1`. -/
theorem flip_inv_frame_snd_hom_mulVec {V' : FramedHermitianSpace E (-t)}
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
  have key := Matrix.signedAdjoint_kronecker_mulVec (ε := fun _ ↦ u) (δ := fun _ ↦ 1) hg hh
    (algebraMap E 𝔸ᶠ[E] ∘ γ)
  simp only [mul_one] at key
  rw [key, transpose_smul, kronecker_smul, smul_mulVec, transpose_mul, mul_kronecker_mul,
    ← mulVec_mulVec, hR, map_kronecker, transpose_map, ← mulVec_smul, ← mulVec_smul]
  congr 2
  funext p
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [algebraMap_star_comm]
  linear_combination (-star (algebraMap E 𝔸ᶠ[E] (γ p.swap))) * hu

include hc in
omit [DecidableEq (InfinitePlace E)] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- The finite scalar `u = α c / star α` of the flip also satisfies `star u * u = -1`. -/
theorem star_flipScalar_mul_self :
    star ((W.α : 𝔸ᶠ[E]) * c * star (↑W.α⁻¹ : 𝔸ᶠ[E])) * ((W.α : 𝔸ᶠ[E]) * c * star (↑W.α⁻¹ : 𝔸ᶠ[E])) =
      -1 := by
  have h₁ : star (W.α : 𝔸ᶠ[E]) * star (↑W.α⁻¹ : 𝔸ᶠ[E]) = 1 := by
    rw [← star_mul, Units.inv_mul, star_one]
  have h₂ : (↑W.α⁻¹ : 𝔸ᶠ[E]) * W.α = 1 := Units.inv_mul _
  simp only [star_mul, star_star]
  linear_combination (star c * c) * (star (W.α : 𝔸ᶠ[E]) * star (↑W.α⁻¹ : 𝔸ᶠ[E])) * h₂ +
    (star c * c) * h₁ + hc

/-- **The flip matches rational vectors**: if `V'` has the infinite frame of `V` and the finite
frame `star u • x_V`, `u = α c / star α`, the flip carries the rational vector of `γ` in
`Hom(S, V')` to the rational vector of `J_S⁻¹ γ* J_V` in `Hom(V, S)`. -/
theorem flipCoordChange_equiv_rationalVectors {V' : FramedHermitianSpace E (-t)}
    (h_inf : V'.frame.1 = V.frame.1)
    (h_fin : (V'.frame.2 : Matrix m m 𝔸ᶠ[E]) =
      star ((W.α : 𝔸ᶠ[E]) * c * star (↑W.α⁻¹ : 𝔸ᶠ[E])) • (V.frame.2 : Matrix m m 𝔸ᶠ[E]))
    (γ : m × n → E) :
    (W.flipCoordChange t s hc hcO).equiv ((S.hom V').rationalVectors γ) =
      (V.hom S).rationalVectors ((S.gram⁻¹ ⊗ₖ V.gramᵀ) *ᵥ fun p : n × m ↦ star (γ p.swap)) := by
  rw [flipCoordChange_equiv, FramedHermitianSpace.rationalVectors_apply,
    FramedHermitianSpace.rationalVectors_apply]
  exact Prod.ext (flip_inv_frame_fst_hom_mulVec V S h_inf γ)
    (flip_inv_frame_snd_hom_mulVec V S (W.star_flipScalar_mul_self hc) h_fin γ)

/-- Every rational vector of `Hom(V, S)` is the flip of a rational vector of `Hom(S, V')`. -/
theorem exists_flipCoordChange_equiv_rationalVectors_eq {V' : FramedHermitianSpace E (-t)}
    (h_inf : V'.frame.1 = V.frame.1)
    (h_fin : (V'.frame.2 : Matrix m m 𝔸ᶠ[E]) =
      star ((W.α : 𝔸ᶠ[E]) * c * star (↑W.α⁻¹ : 𝔸ᶠ[E])) • (V.frame.2 : Matrix m m 𝔸ᶠ[E]))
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

open MeasureTheory ReproducingModel in
/-- **The flip keeps theta functionals up to a phase**: if `V'` has the infinite frame of `V` and
the finite frame `star u • x_V`, `u = α c / star α`, then for theta functionals `θ` of
`Hom(V, S)` and `θ'` of `Hom(S, V')` there is `z` with `‖z‖ = 1` and `θ'(D f) = z θ(f)` for all
data `f`, where `D` is the transport of data along the flip. -/
theorem exists_norm_eq_one_theta_flipCoordChange_map {V' : FramedHermitianSpace E (-t)}
    (h_inf : V'.frame.1 = V.frame.1)
    (h_fin : (V'.frame.2 : Matrix m m 𝔸ᶠ[E]) =
      star ((W.α : 𝔸ᶠ[E]) * c * star (↑W.α⁻¹ : 𝔸ᶠ[E])) • (V.frame.2 : Matrix m m 𝔸ᶠ[E]))
    {ν : Measure (((n × m → InfiniteAdeleRing E) × (n × m → 𝔸ᶠ[E])) ⧸
      (V.hom S).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {ν' : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
      (S.hom V').rationalVectors.range)} [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns s t) →L[ℂ] ℂ} {θ' : W.spaceOfData (pairSigns (-t) s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V.hom S).rationalVectors ν θ)
    (hθ' : IsThetaFunctional (S.hom V').rationalVectors ν' θ') :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ f, θ' ((W.flipCoordChange t s hc hcO).map f) = z * θ f := by
  set D := W.flipCoordChange t s hc hcO
  have h := hθ'.transport (σ := RingHom.id ℂ) (T := D.map)
    (a := D.equiv.symm.toAddEquiv.toAddMonoidHom) (W.isSelfDualLattice_rationalVectors _) ν
    D.equiv.symm.continuous ?_ ?_ ?_ ?_ (θ' := θ' ∘L D.map) (fun _ ↦ rfl)
  · obtain ⟨z, hz, h_eq⟩ := (hθ.isThetaFunctional_iff_exists_smul
      (W.isSelfDualLattice_rationalVectors _)).mp h
    exact ⟨z, hz, fun f ↦ by simpa using congrArg (fun L ↦ L f) h_eq⟩
  · intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨D.equiv x, by simp⟩
  · intro γ'
    obtain ⟨γ, hγ⟩ := W.exists_flipCoordChange_equiv_rationalVectors_eq hc hcO V S h_inf h_fin γ'
    exact ⟨γ, by rw [← hγ]; exact (D.equiv.symm_apply_apply _).symm⟩
  · intro x f
    rw [← W.dataHeisenbergRep_eq, ← W.dataHeisenbergRep_eq]
    simpa using D.map_dataHeisenbergRep (D.equiv.symm x) f
  · rw [← W.dataVacuum_eq, D.map_dataVacuum, W.dataVacuum_eq, innerSL_vacuum, vacuum_apply_zero]

end Rational

end TauCeti.WeilData
