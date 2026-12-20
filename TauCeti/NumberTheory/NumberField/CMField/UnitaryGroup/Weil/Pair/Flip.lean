/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Flip
public import TauCeti.Topology.Instances.Matrix.Transpose
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# The flip of a dual pair

For sign families `t : m → ℤˣ` and `s : n → ℤˣ`, the dual pair `G(s) × G(-t)` acts on `m × n`
matrices by `x ↦ g' x h⁻¹`, and the dual pair `G(t) × G(s)` acts on `n × m` matrices by
`y ↦ h y g⁻¹`. The flip is the weighted conjugate transpose between these two spaces. On adelic
vectors it is `x ↦ ε_s xᴴ ε_t` at the infinite places and `x ↦ u xᴴ` at the finite places, where
`u = α c / star α` (`TauCeti.WeilData.flipScalar`) for a unit `c` of the finite adeles that is
integral with `star c * c = -1`. In the finite model coordinates, which differ from the adelic
ones by the scaling by `α`, its finite part is `z ↦ c zᴴ` (`TauCeti.mulStarSwapEquiv`).

The flip exchanges the roles of the two members of the dual pair. On adelic vectors it intertwines
the action of `(h, g')` on `m × n` matrices with that of `(g, h)` on `n × m` matrices, whenever
`g' ∈ G(-t)` and `g ∈ G(t)` have the same infinite and finite matrices. It carries the rational
vectors of `Hom(S, V')` onto those of `Hom(V, S)`, where `V'` has the infinite frame of `V` and the
finite frame `star u • x_V`. The transport of data along the flip, from the space of data of
`Hom(V, S)` to that of `Hom(S, V')`, then carries theta functionals of `Hom(S, V')` to theta
functionals of `Hom(V, S)`, up to a phase.

## Main definitions

* `TauCeti.WeilData.flipCoordChange`: the flip as a change of coordinates
  `W.CoordChange (pairSigns (-t) s) (pairSigns s t) (RingHom.id ℂ)`.
* `TauCeti.WeilData.flipScalar`: the finite scalar `u = α c / star α` of the flip.

## Main results

* `TauCeti.WeilData.flipCoordChange_equiv_apply`,
  `TauCeti.WeilData.flipCoordChange_equiv_symm_apply`: the flip and its inverse on adelic vectors.
* `TauCeti.WeilData.flipCoordChange_equiv_onHom_smul`: the flip intertwines the action of
  `(h, g')` with that of `(g, h)`, when `g'` and `g` have the same infinite and finite matrices.
* `TauCeti.WeilData.flipCoordChange_equiv_rationalVectors`,
  `TauCeti.WeilData.map_flipCoordChange_equiv_rationalVectors_range`: if `V'` has the infinite
  frame of `V` and the finite frame `star u • x_V`, the flip carries the rational vectors of
  `Hom(S, V')` onto those of `Hom(V, S)`.
* `TauCeti.mulStarSwapEquiv_mem_piIntegralAdeles_iff`: the finite part `z ↦ c zᴴ` of the flip
  keeps the integral vectors.
* `TauCeti.ReproducingModel.IsThetaFunctional.exists_norm_eq_one_apply_flipCoordChange_map`: the
  transport of data along the flip carries theta functionals to theta functionals, up to a phase.

## Source

Ported from `src/Lib/Weil/DualPair/Flip.lean` (`New.flipIdele`, `New.flipCoords`,
`New.flipCoords_apply`, `New.exists_theta_flipCoords_map_eq_mul`) of
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache-2.0), which descends from
lsernau/grh-lean. `TauCeti.WeilData.flipCoordChange_equiv_onHom_smul` is the `h_mulVec` step of
`New.flipCoords_map_omega` in the same file, and
`TauCeti.mulStarSwapEquiv_mem_piIntegralAdeles_iff` is the field `finEquiv_mem` of
`New.flipCoords`.
-/

public section
noncomputable section

open IsDedekindDomain NumberField Matrix
open scoped NumberField.AdeleRing ComplexConjugate Kronecker

namespace TauCeti

/-- The scaled conjugate transpose `z ↦ c zᴴ` keeps the integral vectors, for an integral unit `c`
of the finite adeles of a CM field with `star c * c = -1`. It is not a `simp` lemma, since `simp`
first unfolds the membership in `piIntegralAdeles` coordinatewise. -/
theorem mulStarSwapEquiv_mem_piIntegralAdeles_iff {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {m n : Type*} {c : (𝔸ᶠ[E])ˣ} (hc : star (c : 𝔸ᶠ[E]) * c = -1)
    (hcO : (c : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) (x : m × n → 𝔸ᶠ[E]) :
    mulStarSwapEquiv c x ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E (n × m) ↔
      x ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E (m × n) := by
  have hinv : star (↑c⁻¹ : 𝔸ᶠ[E]) = -c := by
    rw [Units.inv_eq_of_mul_eq_one_left (by rw [neg_mul, hc, neg_neg] : -star (c : 𝔸ᶠ[E]) * c = 1),
      star_neg, star_star]
  simp only [FiniteAdeleRing.mem_piIntegralAdeles, mulStarSwapEquiv_apply]
  refine ⟨fun h q ↦ ?_, fun h p ↦
    mul_mem hcO (NumberField.IsCMField.star_mem_integralAdeles_iff.2 (h _))⟩
  rw [← congrFun ((mulStarSwapEquiv c).symm_apply_apply x) q, mulStarSwapEquiv_symm_apply, hinv,
    mulStarSwapEquiv_apply]
  exact mul_mem (neg_mem hcO) (NumberField.IsCMField.star_mem_integralAdeles_iff.2 (h q.swap))

namespace WeilData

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

omit [DecidableEq (InfinitePlace E)] in
/-- The finite scalar `u = α c / star α` of the flip satisfies `star u * u = -1`, as `c` does. -/
@[simp]
theorem star_flipScalar_mul_self_eq_neg_one {c : 𝔸ᶠ[E]} (hc : star c * c = -1) :
    star (W.flipScalar c) * W.flipScalar c = -1 := by
  have h₁ : star (W.α : 𝔸ᶠ[E]) * star (↑W.α⁻¹ : 𝔸ᶠ[E]) = 1 := by
    rw [← star_mul, Units.inv_mul, star_one]
  have h₂ : (↑W.α⁻¹ : 𝔸ᶠ[E]) * W.α = 1 := Units.inv_mul _
  simp only [flipScalar_def, star_mul, star_star]
  linear_combination (star c * c) * (star (W.α : 𝔸ᶠ[E]) * star (↑W.α⁻¹ : 𝔸ᶠ[E])) * h₂ +
    (star c * c) * h₁ + hc

variable {c : (𝔸ᶠ[E])ˣ} (hc : star (c : 𝔸ᶠ[E]) * c = -1)
  (hcO : (c : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)

/-- **The flip** of a dual pair, as a change of coordinates. -/
def flipCoordChange : W.CoordChange (pairSigns (-t) s) (pairSigns s t) (RingHom.id ℂ) where
  realEquiv := Fock.pairFlipCoords s t (InfinitePlace E)
  finEquiv := mulStarSwapEquiv c
  map_heisenbergDatum_realEquiv x y := Fock.heisenbergDatum_pairFlipCoords s t x y
  gaussian_realEquiv x := Fock.gaussian_pairFlipCoords s t x
  map_finiteDatum_finEquiv x y := by
    have h2' : star (algebraMap E 𝔸ᶠ[E] 2⁻¹) = algebraMap E 𝔸ᶠ[E] 2⁻¹ := by
      rw [← algebraMap_star_comm, star_inv₀, star_ofNat]
    -- `ψ₀` takes the same value at a finite adele and at the negative of its conjugate.
    have h := W.selfDualAddChar_star (algebraMap E 𝔸ᶠ[E] 2⁻¹ * star (star y ⬝ᵥ x))
    simp only [star_mul, star_star, h2'] at h
    simp only [RingHom.id_apply, finiteDatum_apply, star_mulStarSwapEquiv_dotProduct, hc,
      neg_one_mul, mul_neg, ← h, mul_comm (star y ⬝ᵥ x)]
  finiteVacuum_finEquiv z := by
    refine W.finiteVacuum_apply_eq_of_star_dotProduct_eq_neg _ (fun x ↦ ?_)
      (mulStarSwapEquiv_mem_piIntegralAdeles_iff hc hcO) z
    rw [star_mulStarSwapEquiv_dotProduct, hc, neg_one_mul, neg_inj]
    exact (Matrix.star_dotProduct x x).symm

/-- The real part of the flip is the flip of coordinates of the real dual pair. -/
@[simp]
theorem flipCoordChange_realEquiv :
    (W.flipCoordChange t s hc hcO).realEquiv = Fock.pairFlipCoords s t (InfinitePlace E) :=
  (rfl)

/-- The finite part of the flip is the scaled conjugate transpose `z ↦ c zᴴ` in the finite model
coordinates; on adelic vectors, its finite part is `x ↦ u xᴴ`, `u = α c / star α`
(`TauCeti.WeilData.flipCoordChange_equiv_apply`). -/
@[simp]
theorem flipCoordChange_finEquiv :
    (W.flipCoordChange t s hc hcO).finEquiv = mulStarSwapEquiv c :=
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
  simp only [coordEquiv_symm_apply, coordEquiv_apply, flipCoordChange_realEquiv,
    flipCoordChange_finEquiv]
  refine Prod.ext (funext fun p ↦ funext fun w ↦ ?_) (funext fun p ↦ ?_)
  · simp only [realCoord_apply]
    rw [RingEquiv.symm_apply_eq, CMType.completionRingEquiv_apply, Fock.pairFlipCoords_apply,
      pairSigns_apply, realCoord_symm_apply]
    have hκ : (W.realScale w : ℂ) ≠ 0 := W.ofReal_realScale_ne_zero w
    simp only [← Φ.infiniteAdeleToComplex_apply, map_mul, map_intCast,
      Φ.infiniteAdeleToComplex_star, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    field_simp
  · simp only [finCoord_apply, finCoord_symm_apply, mulStarSwapEquiv_apply, Pi.smul_apply,
      Units.smul_def, smul_eq_mul, star_mul, flipScalar_def]
    ring

/-- The inverse of the flip on adelic vectors: `y ↦ ε_t yᴴ ε_s` at the infinite places and
`y ↦ -u yᴴ` at the finite places, `u = α c / star α`, in the coordinates of pairs of indices. -/
theorem flipCoordChange_equiv_symm_apply
    (y : (n × m → InfiniteAdeleRing E) × (n × m → 𝔸ᶠ[E])) :
    (W.flipCoordChange t s hc hcO).equiv.symm y =
      (fun q ↦ (((t q.1 * s q.2 : ℤˣ) : ℤ) : InfiniteAdeleRing E) * star (y.1 q.swap),
        fun q ↦ -W.flipScalar c * star (y.2 q.swap)) := by
  rw [ContinuousAddEquiv.symm_apply_eq, flipCoordChange_equiv_apply]
  have hu := W.star_flipScalar_mul_self_eq_neg_one hc
  refine Prod.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_)
  · have hst : (((s p.1 * t p.2 : ℤˣ) : ℤ) : InfiniteAdeleRing E) *
        (((t p.2 * s p.1 : ℤˣ) : ℤ) : InfiniteAdeleRing E) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, mul_comm (t p.2), ← sq, Int.units_sq, Units.val_one,
        Int.cast_one]
    simp only [Prod.swap_swap, Prod.fst_swap, Prod.snd_swap, star_mul, star_star, star_intCast]
    linear_combination (-y.1 p) * hst
  · simp only [Prod.swap_swap, star_mul, star_neg, star_star, mul_neg, neg_mul]
    linear_combination (y.2 p) * hu

/-- **The flip intertwines the actions of the pairs on adelic vectors**: for `g ∈ G(t)`,
`h ∈ G(s)` and `g' ∈ G(-t)` with the same infinite and finite matrices as `g`, the flip carries
the action `x ↦ g' x h⁻¹` of `(h, g')` on `m × n` matrices to the action `y ↦ h y g⁻¹` of `(g, h)`
on `n × m` matrices. -/
theorem flipCoordChange_equiv_onHom_smul (g : adelicUnitaryGroup E t) (h : adelicUnitaryGroup E s)
    {g' : adelicUnitaryGroup E (-t)}
    (hg : (g' : GL m (InfiniteAdeleRing E) × GL m 𝔸ᶠ[E]) = g)
    (x : (m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) :
    (W.flipCoordChange t s hc hcO).equiv (adelicUnitaryGroup.onHom E s (-t) (h, g') • x) =
      adelicUnitaryGroup.onHom E t s (g, h) • (W.flipCoordChange t s hc hcO).equiv x := by
  simp only [adelicUnitaryGroup.smul_eq_mulVec, flipCoordChange_equiv_apply,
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
    exact mul_star_kronecker_mulVec_swap _ hg₁ hh₁ x.1
  · set u := W.flipScalar c
    have hg₂ (k b : m) :
        (((g : GL m (InfiniteAdeleRing E) × GL m 𝔸ᶠ[E]).2⁻¹ : GL m _) : Matrix m m 𝔸ᶠ[E]) k b * 1 =
          star (((g : GL m (InfiniteAdeleRing E) × GL m 𝔸ᶠ[E]).2 : Matrix m m 𝔸ᶠ[E]) b k) * 1 := by
      rw [coe_inv_eq_star_of_mem_unitarySubgroup g.property.2, Matrix.star_apply]
    have hh₂ (a l : n) : u *
        star ((((h : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) : Matrix n n _) l a) =
          ((h : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n _) a l * u := by
      rw [coe_inv_eq_star_of_mem_unitarySubgroup h.property.2, Matrix.star_apply, star_star]
      exact mul_comm u _
    simpa only [mul_one] using mul_star_kronecker_mulVec_swap _ hg₂ hh₂ x.2

section Rational

variable {t s} (V : FramedHermitianSpace E t) (S : FramedHermitianSpace E s)

omit [DecidableEq (InfinitePlace E)] in
/-- The calculation shared by the infinite and finite parts of the flip of a rational vector: over
a star `E`-algebra `A`, `(x_S J_S⁻¹) ⊗ (J_V x_V)ᵀ` applied to the conjugate transpose of `γ` is
`x_S ⊗ x_Vᵀ` applied to the image of `(J_S⁻¹ ⊗ J_Vᵀ) γ*`. -/
private theorem mul_gram_kronecker_mulVec_star_swap {A : Type*} [CommRing A] [StarRing A]
    [Algebra E A] [StarModule E A] (xS : Matrix n n A) (xV : Matrix m m A) (γ : m × n → E) :
    ((xS * S.gram⁻¹.map (algebraMap E A)) ⊗ₖ (V.gram.map (algebraMap E A) * xV)ᵀ) *ᵥ
        (fun p : n × m ↦ star ((algebraMap E A ∘ γ) p.swap)) =
      (xS ⊗ₖ xVᵀ) *ᵥ
        (algebraMap E A ∘ ((S.gram⁻¹ ⊗ₖ V.gramᵀ) *ᵥ fun p : n × m ↦ star (γ p.swap))) := by
  have hR : algebraMap E A ∘ ((S.gram⁻¹ ⊗ₖ V.gramᵀ) *ᵥ fun p : n × m ↦ star (γ p.swap)) =
      (S.gram⁻¹ ⊗ₖ V.gramᵀ).map (algebraMap E A) *ᵥ
        (algebraMap E A ∘ fun p : n × m ↦ star (γ p.swap)) :=
    funext fun i ↦ RingHom.map_mulVec _ _ _ i
  rw [hR, mulVec_mulVec, kronecker_transpose_mul_map_kronecker, transpose_transpose]
  have hv : (fun p : n × m ↦ star ((algebraMap E A ∘ γ) p.swap)) =
      algebraMap E A ∘ fun p : n × m ↦ star (γ p.swap) :=
    funext fun p ↦ (algebraMap_star_comm (γ p.swap)).symm
  exact congrArg _ hv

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
  have hg (k b : m) : ((V.gram.map (algebraMap E (InfiniteAdeleRing E)) *
      (V.frame.1 : Matrix m m _) : Matrix m m (InfiniteAdeleRing E))) k b * 1 =
        star ((((V.frame.1⁻¹ : GL m _) : Matrix m m (InfiniteAdeleRing E))) b k) *
          ((t b : ℤ) : InfiniteAdeleRing E) := by
    rw [← V.star_inv_frame_fst_mul_diagonal, mul_diagonal, Matrix.star_apply, mul_one]
  have hh (a l : n) : ((s a : ℤ) : InfiniteAdeleRing E) *
      star ((S.frame.1 : Matrix n n (InfiniteAdeleRing E)) l a) =
        ((((S.frame.1⁻¹ : GL n _) : Matrix n n _) *
          S.gram⁻¹.map (algebraMap E (InfiniteAdeleRing E)) : Matrix n n _)) a l * 1 := by
    rw [S.inv_frame_fst_mul_inv_gram_map, diagonal_mul, Matrix.star_apply, mul_one]
  simp only [Units.val_mul, Int.cast_mul, FramedHermitianSpace.coe_inv_frame_fst_hom, h_inf]
  rw [mul_star_kronecker_mulVec_swap _ hg hh]
  simpa only [one_mul] using mul_gram_kronecker_mulVec_star_swap V S _ _ γ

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
  have hu₁ : -u * star u = 1 := by rw [neg_mul, mul_comm, hu, neg_neg]
  have hu₂ : star (-u) * u = 1 := by rw [star_neg, neg_mul, hu, neg_neg]
  have h_inv : ((V'.frame.2⁻¹ : GL m 𝔸ᶠ[E]) : Matrix m m 𝔸ᶠ[E]) =
      (-u) • ((V.frame.2⁻¹ : GL m 𝔸ᶠ[E]) : Matrix m m 𝔸ᶠ[E]) := by
    refine Units.inv_eq_of_mul_eq_one_left ?_
    rw [h_fin, smul_mul_smul_comm, hu₁, Units.inv_mul, one_smul]
  have hg (k b : m) : ((V.gram.map (algebraMap E 𝔸ᶠ[E]) * (V.frame.2 : Matrix m m 𝔸ᶠ[E])) :
      Matrix m m 𝔸ᶠ[E]) k b * 1 =
        star (((-u) • ((V.frame.2⁻¹ : GL m 𝔸ᶠ[E]) : Matrix m m 𝔸ᶠ[E])) b k) * u := by
    rw [← V.star_inv_frame_snd, Matrix.star_apply, Matrix.smul_apply, smul_eq_mul, star_mul,
      mul_assoc, hu₂, mul_one]
  have hh (a l : n) : 1 * star ((S.frame.2 : Matrix n n 𝔸ᶠ[E]) l a) =
      ((((S.frame.2⁻¹ : GL n _) : Matrix n n _) * S.gram⁻¹.map (algebraMap E 𝔸ᶠ[E]) :
        Matrix n n _)) a l * 1 := by
    rw [S.inv_frame_snd_mul_inv_gram_map, Matrix.star_apply, one_mul, mul_one]
  have key := mul_star_kronecker_mulVec_swap _ hg hh (algebraMap E 𝔸ᶠ[E] ∘ γ)
  simp only [one_mul] at key
  simp only [FramedHermitianSpace.coe_inv_frame_snd_hom, h_inv]
  rw [key]
  exact mul_gram_kronecker_mulVec_star_swap V S _ _ γ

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

/-- **The flip carries the rational vectors onto the rational vectors**: if `V'` has the infinite
frame of `V` and the finite frame `star u • x_V`, `u = α c / star α`, the flip maps the rational
vectors `Λ` of `Hom(S, V')` onto those of `Hom(V, S)`. -/
theorem map_flipCoordChange_equiv_rationalVectors_range {V' : FramedHermitianSpace E (-t)}
    (h_inf : V'.frame.1 = V.frame.1)
    (h_fin : (V'.frame.2 : Matrix m m 𝔸ᶠ[E]) =
      star (W.flipScalar c) • (V.frame.2 : Matrix m m 𝔸ᶠ[E])) :
    (S.hom V').rationalVectors.range.map
        ((W.flipCoordChange t s hc hcO).equiv : _ →+ (n × m → InfiniteAdeleRing E) × _) =
      (V.hom S).rationalVectors.range := by
  rw [AddMonoidHom.map_range]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨γ, rfl⟩
    exact ⟨_, (W.flipCoordChange_equiv_rationalVectors hc hcO V S h_inf h_fin γ).symm⟩
  · rintro _ ⟨γ', rfl⟩
    obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
      (Matrix.IsUnit.kronecker (Matrix.isUnit_nonsing_inv_iff.mpr S.isUnit_gram)
        ((Matrix.isUnit_transpose _).mpr V.isUnit_gram)) γ'
    refine ⟨fun p ↦ star (w p.swap), ?_⟩
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_ofClass,
      W.flipCoordChange_equiv_rationalVectors hc hcO V S h_inf h_fin, Prod.swap_swap, star_star, hw]

/-- Every rational vector of `Hom(V, S)` is the flip of a rational vector of `Hom(S, V')`, if `V'`
has the infinite frame of `V` and the finite frame `star u • x_V`, `u = α c / star α`. -/
theorem exists_flipCoordChange_equiv_rationalVectors_eq {V' : FramedHermitianSpace E (-t)}
    (h_inf : V'.frame.1 = V.frame.1)
    (h_fin : (V'.frame.2 : Matrix m m 𝔸ᶠ[E]) =
      star (W.flipScalar c) • (V.frame.2 : Matrix m m 𝔸ᶠ[E]))
    (γ' : n × m → E) :
    ∃ γ, (W.flipCoordChange t s hc hcO).equiv ((S.hom V').rationalVectors γ) =
      (V.hom S).rationalVectors γ' := by
  have h : (V.hom S).rationalVectors γ' ∈ (S.hom V').rationalVectors.range.map
      ((W.flipCoordChange t s hc hcO).equiv : _ →+ (n × m → InfiniteAdeleRing E) × _) := by
    rw [W.map_flipCoordChange_equiv_rationalVectors_range hc hcO V S h_inf h_fin]
    exact ⟨γ', rfl⟩
  obtain ⟨_, ⟨γ, rfl⟩, hγ⟩ := h
  exact ⟨γ, hγ⟩

end Rational

end WeilData

end TauCeti

namespace TauCeti.ReproducingModel.IsThetaFunctional

open WeilData MeasureTheory

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {W : WeilData Φ}
  [DecidableEq (InfinitePlace E)] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] {t : m → ℤˣ} {s : n → ℤˣ} {V : FramedHermitianSpace E t}
  {S : FramedHermitianSpace E s} {c : (𝔸ᶠ[E])ˣ}

/-- **The flip keeps theta functionals up to a phase**: if `V'` has the infinite frame of `V` and
the finite frame `star u • x_V`, `u = α c / star α`, then for theta functionals `θ'` of
`Hom(S, V')` and `θ` of `Hom(V, S)` there is `z` with `‖z‖ = 1` and `θ'(D f) = z θ(f)` for all
data `f`, where `D` is the transport of data along the flip. -/
theorem exists_norm_eq_one_apply_flipCoordChange_map (hc : star (c : 𝔸ᶠ[E]) * c = -1)
    (hcO : (c : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) {V' : FramedHermitianSpace E (-t)}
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
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ f, θ' ((W.flipCoordChange t s hc hcO).map f) = z * θ f := by
  simpa only [RingHom.id_apply] using hθ'.exists_norm_eq_one_apply_coordChange_map hθ
    (W.flipCoordChange t s hc hcO)
    (W.exists_flipCoordChange_equiv_rationalVectors_eq hc hcO V S h_inf h_fin)

end TauCeti.ReproducingModel.IsThetaFunctional
