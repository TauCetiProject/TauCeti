/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.SplitWeil
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVolume
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum
import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Reduction
import TauCeti.Topology.Instances.Matrix.Prod

/-!
# An integrable majorant of theta, uniform along the normalised torus

Let `E` be a CM field with Weil data, containing a primitive fourth and a primitive seventh root of
unity. Let `P` be a complete splitting of a framed hermitian space `V` into `p` hyperbolic planes,
let `T` be a framed hermitian space of rank `m` and signs `s′`, and let `θ` be a bounded form on the
data of `Hom(V, T)` which is invariant under the rational vectors. If `2 p < m`, there is a
measurable function `N` on `G(s′)`, with finite integral over `Γ_T \ G(s′)`, such that

`‖θ (ω(1, h) A_x f)‖ ≤ N(h) ‖f‖` for all `h ∈ G(s′)`, all `x ∈ ℕ ^ p` and all `f`,

where `ω` is the split Weil representation and `A_x` the normalised torus of `P`
(`Matrix.CompleteSplitting.normalizedTorus`). At `x = 0` this is the convergence of the theta
integral in the Siegel–Weil formula. The bound is uniform in `x`, so it also justifies limits along
the torus under the integral sign.

In the Schrödinger model of `P`, `θ (ω(1, h) A_x f)` is a sum over the rational `m × p` matrices `ξ`
of values of `f` at `h⁻¹ x_T⁻¹ ξ δ_x`; the normalising factor of `A_x` cancels the factor
`|det δ_x| ^ (m / 2)`. Wiener's bound estimates the sum by `‖f‖` times the number of `ξ` for which
this point lies in a compact set. The entries of `δ_x⁻¹` are at most `1` for `x ≥ 0`, so then
`h⁻¹ x_T⁻¹ ξ` lies in a compact set which does not depend on `x`. The number of such `ξ` is
integrable over `Γ_T \ G(s′)` if `2 p < m`.

## Main results

* `Matrix.CompleteSplitting.exists_lintegral_ne_top_enorm_apply_splitWeilRep_normalizedTorus_le`:
  the majorant for the split Weil representation and the normalised torus.
* `TauCeti.IsotropicSplitting.exists_lintegral_ne_top_enorm_apply_pairWeilRep_dyadicDiagonal_le`:
  the majorant for an isotropic splitting with zero core, uniform also in the characters `a`, `b` of
  the pair Weil representation `ω_{a,b}`.

## Attribution

Adapted from `New.SiegelWeil.theta_normalisedTorus_le` and
`New.SiegelWeil.norm_mixedValue_normalisedTorus` in
`src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC). There `θ` is
the theta functional and the characters are those of the split Weil representation; here `θ` is any
bounded form invariant under the rational vectors, and the majorant is the same for all characters.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113 (1965),
  1–87. The hypothesis `2 p < m` is stronger than Weil's convergence condition, which involves the
  Witt index of `T`.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField IsDedekindDomain
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti

namespace FramedHermitianSpace

variable {E n' p : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype n'] [DecidableEq n']
  [Fintype p] [DecidableEq p] {s' : n' → ℤˣ} (T : FramedHermitianSpace E s')

omit [IsCMField E] in
/-- **Removing the dyadic diagonal.** For a compact set `B` of adelic vectors and `t ∈ GL_{n′}(𝔸)`
there is a compact set `Ω` of adelic matrices that contains every `M` with `t M δ_x ∈ B` for some
`x ≥ 0`. Indeed the entries of `δ_x⁻¹` have absolute value at most `1`. -/
private theorem exists_isCompact_forall_mem_of_mul_dyadicDiagonal_mem
    (t : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E])
    {B : Set ((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E]))} (hB : IsCompact B) :
    ∃ Ω : Set (Matrix n' p 𝔸[E]), IsCompact Ω ∧ ∀ (x : p → ℕ) (M : Matrix n' p 𝔸[E]),
      adelicUncurry E n' p
        ((t.1 : Matrix n' n' _) * M.map Prod.fst * ((dyadicDiagonal E (fun i ↦ (x i : ℤ))).1 :
          Matrix p p (InfiniteAdeleRing E)), (t.2 : Matrix n' n' _) * M.map Prod.snd) ∈ B →
      M ∈ Ω := by
  -- `Δ` contains the infinite components of the matrices `δ_x⁻¹`, `x ≥ 0`.
  let Δ : Set (Matrix p p (InfiniteAdeleRing E)) :=
    (Set.univ.pi fun w : InfinitePlace E ↦ Metric.closedBall (0 : w.Completion) 1).matrix
  have hΔ : IsCompact Δ := (isCompact_univ_pi fun w ↦ by
    have : ProperSpace w.Completion := ProperSpace.of_locallyCompactSpace w.Completion
    exact isCompact_closedBall _ _).matrix
  let F (q : ((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ×
      Matrix p p (InfiniteAdeleRing E)) : Matrix n' p 𝔸[E] :=
    (Matrix.prodHomeomorph n' p _ _).symm
      (((t.1⁻¹ : GL n' _) : Matrix n' n' _) * ((adelicUncurry E n' p).symm q.1).1 * q.2,
        ((t.2⁻¹ : GL n' _) : Matrix n' n' _) * ((adelicUncurry E n' p).symm q.1).2)
  have hF : Continuous F := by
    refine (Matrix.prodHomeomorph n' p _ _).symm.continuous.comp (.prodMk ?_ ?_)
    · refine (continuous_const.matrix_mul (continuous_matrix fun i j ↦ ?_)).matrix_mul
        continuous_snd
      simp only [adelicUncurry_symm_apply, Function.curry_apply]
      fun_prop
    · refine continuous_const.matrix_mul (continuous_matrix fun i j ↦ ?_)
      simp only [adelicUncurry_symm_apply, Function.curry_apply]
      fun_prop
  refine ⟨F '' (B ×ˢ Δ), (hB.prod hΔ).image hF, fun x M hM ↦
    ⟨(_, (dyadicDiagonal E (-fun i ↦ (x i : ℤ))).1), ⟨hM, fun i j w _ ↦ ?_⟩, ?_⟩⟩
  · dsimp only
    rw [mem_closedBall_zero_iff, coe_dyadicDiagonal_fst]
    rcases eq_or_ne i j with rfl | h
    · have h2 : w 2 = 2 := by exact_mod_cast w.map_natCast 2
      rw [diagonal_apply_eq, InfiniteAdeleRing.norm_algebraMap_apply, map_zpow₀, h2]
      exact zpow_le_one_of_nonpos₀ one_le_two (by simp)
    · simp [diagonal_apply_ne _ h]
  · have h_inv : (dyadicDiagonal E fun i ↦ (x i : ℤ)).1 *
        (dyadicDiagonal E (-fun i ↦ (x i : ℤ))).1 = 1 := by
      rw [← Prod.fst_mul, ← dyadicDiagonal_add, add_neg_cancel, dyadicDiagonal_zero, Prod.fst_one]
    simp only [F, AddEquiv.symm_apply_apply]
    have h_inf : ((t.1⁻¹ : GL n' _) : Matrix n' n' _) *
        ((t.1 : Matrix n' n' _) * M.map Prod.fst) = M.map Prod.fst := by
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    have h_fin : ((t.2⁻¹ : GL n' _) : Matrix n' n' _) *
        ((t.2 : Matrix n' n' _) * M.map Prod.snd) = M.map Prod.snd := by
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc, ← Units.val_mul, h_inv, Units.val_one, Matrix.mul_one]
    rw [h_inf, h_fin, ← Matrix.prodHomeomorph_apply, Homeomorph.symm_apply_apply]

omit [Fintype p] [DecidableEq p] in
/-- The components of `(x_T h)⁻¹ ξ` are `h_∞⁻¹ x_∞⁻¹ ξ` and `h_f⁻¹ x_f⁻¹ ξ`. -/
private theorem map_inv_adelicFrame_smul_mul_map (h : adelicUnitaryGroup E s') (ξ : Matrix n' p E) :
    ((((MulOpposite.op h • T).adelicFrame⁻¹ : GL n' 𝔸[E]) : Matrix n' n' 𝔸[E]) *
        ξ.map (algebraMap E 𝔸[E])).map Prod.fst =
      (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
        (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) ∧
    ((((MulOpposite.op h • T).adelicFrame⁻¹ : GL n' 𝔸[E]) : Matrix n' n' 𝔸[E]) *
        ξ.map (algebraMap E 𝔸[E])).map Prod.snd =
      (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
        (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) := by
  constructor
  · rw [← Matrix.mul_assoc, ← Units.val_mul, ← _root_.mul_inv_rev, ← Prod.fst_mul]
    have h_frame := (MulOpposite.op h • T).map_fst_adelicFrame
    rw [frame_smul, MulOpposite.unop_op] at h_frame
    have h_map (g : GL n' 𝔸[E]) :
        ((GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E]) g : GL n' _) :
          Matrix n' n' _) = (g : Matrix n' n' 𝔸[E]).map (RingHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E]) :=
      Matrix.ext fun i j ↦ GeneralLinearGroup.map_apply _ i j g
    have h_ξ : (ξ.map (algebraMap E 𝔸[E])).map (RingHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E]) =
        ξ.map (algebraMap E (InfiniteAdeleRing E)) :=
      Matrix.ext fun i j ↦ by
        rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, RingHom.coe_fst,
          AdeleRing.algebraMap_fst_def]
    rw [← h_frame, ← map_inv, h_map, ← h_ξ, ← RingHom.coe_fst, Matrix.map_mul]
  · rw [← Matrix.mul_assoc, ← Units.val_mul, ← _root_.mul_inv_rev, ← Prod.snd_mul]
    have h_frame := (MulOpposite.op h • T).map_snd_adelicFrame
    rw [frame_smul, MulOpposite.unop_op] at h_frame
    have h_map (g : GL n' 𝔸[E]) :
        ((GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E]) g : GL n' _) :
          Matrix n' n' _) = (g : Matrix n' n' 𝔸[E]).map (RingHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E]) :=
      Matrix.ext fun i j ↦ GeneralLinearGroup.map_apply _ i j g
    have h_ξ : (ξ.map (algebraMap E 𝔸[E])).map (RingHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E]) =
        ξ.map (algebraMap E 𝔸ᶠ[E]) :=
      Matrix.ext fun i j ↦ by
        rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, RingHom.coe_snd,
          AdeleRing.algebraMap_snd_def]
    rw [← h_frame, ← map_inv, h_map, ← h_ξ, ← RingHom.coe_snd, Matrix.map_mul]

end FramedHermitianSpace

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include hθ h₄ h₇ in
/-- For a splitting with zero core, `|θ₀((ω_{a,b}(m(δ_x, 1), h) f)[X])|` is
`2 ^ (f_∞ m Σ_i x_i) · |θ₀(f[h⁻¹ X δ_x])|`, where `f_∞` is the number of infinite places of `E` and
`m` the rank of `T`. -/
private theorem enorm_apply_homSlice_pairWeilRep_dyadicDiagonal [IsEmpty n₀]
    (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
    {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
      (V₀.hom T).rationalVectors.range)} [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
    {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
    (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
    (a b : normOneAutomorphicCharacters E) (h : adelicUnitaryGroup E s') (x : p → ℕ)
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    ‖θ₀ (D.homSlice T W μ θ θ₀ X (W.pairWeilRep s s' a b h₄ h₇
        (D.adelicLevi (dyadicDiagonal E fun i ↦ (x i : ℤ), 1), h) f))‖ₑ =
      2 ^ (Fintype.card (InfinitePlace E) * Fintype.card n' * ∑ i, x i) *
        ‖θ₀ (D.homSlice T W μ θ θ₀
          ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
              X.1 * ((dyadicDiagonal E fun i ↦ (x i : ℤ)).1 : Matrix p p _),
            (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
              X.2) f)‖ₑ := by
  -- The idele `(det δ_∞, det δ_f)` is the determinant of `diag(2_∞ ^ x i)`.
  have h_det : IdeleGroup.ofInfiniteIdele (𝓞 E) E
        (GeneralLinearGroup.det (dyadicDiagonal E fun i ↦ (x i : ℤ)).1) *
      IdeleGroup.ofFiniteIdele (𝓞 E) E
        (GeneralLinearGroup.det (dyadicDiagonal E fun i ↦ (x i : ℤ)).2) =
      GeneralLinearGroup.det (GeneralLinearGroup.diagonal fun i ↦ twoInf E ^ (x i : ℤ)) := by
    rw [dyadicDiagonal_def, GeneralLinearGroup.prodEquiv_apply]
    refine Units.ext (Prod.ext ?_ ?_)
    · simp [Prod.mk_one_one]
    · simp [Prod.mk_one_one]
  have h_norm : √((ideleNorm (GeneralLinearGroup.det
      (GeneralLinearGroup.diagonal fun i : p ↦ twoInf E ^ (x i : ℤ))) : NNReal) : ℝ) =
      2 ^ (Fintype.card (InfinitePlace E) * ∑ i, x i) := by
    rw [GeneralLinearGroup.coe_ideleNorm_det_diagGL_twoInf_zpow,
      IsTotallyComplex.finrank_eq_two_mul_card_infinitePlace, ← Nat.cast_sum, zpow_natCast,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    ring
  have h_levi := D.homSlice_pairWeilRep_adelicLevi T W μ hθ h₄ h₇ hθ₀
    (a * (normOneAutomorphicRestriction W.υ ^ Fintype.card p)⁻¹) b
    (dyadicDiagonal E fun i ↦ (x i : ℤ)) 1 h X f
  rw [inv_mul_cancel_right, h_det, h_norm] at h_levi
  simp only [h_levi, pairWeilRep_of_isEmpty, dyadicDiagonal_snd, Units.val_one,
    Matrix.mul_one, map_smul, smul_smul, eNorm_smul]
  congr 1
  rw [← ofReal_norm]
  -- The characters are unitary.
  have h_char (u v : IdeleGroup (𝓞 E) E) :
      ‖((ofNormOneHom b * W.υ⁻¹ ^ Fintype.card n') (u * v) : ℂ)‖ = 1 := by
    simp [_root_.mul_apply, norm_pow, norm_inv, W.isSplitting.norm_apply]
  simp only [norm_mul, norm_inv, h_char, norm_pairCharacter, norm_pow, Complex.norm_real,
    Real.norm_ofNat, inv_one, one_mul, mul_one, ← pow_mul]
  rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  ring

include hθ h₄ h₇ in
/-- **Wiener's bound along the dyadic diagonal.** Let `θ₀` be a theta functional on the data of
`Hom(V₀, T)`. There are a compact set `Ω` and a constant `C` such that for all `h`, all `x ≥ 0` and
all `f` the sum of `|θ₀(f[h⁻¹ x_T⁻¹ ξ δ_x])|` over the rational matrices `ξ` is at most `C ‖f‖`
times the number of `ξ` with `(x_T h)⁻¹ ξ ∈ Ω`. -/
private theorem exists_isCompact_tsum_enorm_apply_homSlice_dyadicDiagonal_le
    (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
    {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
      (V₀.hom T).rationalVectors.range)} [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
    {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
    (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀) :
    ∃ Ω : Set (Matrix n' p 𝔸[E]), IsCompact Ω ∧ ∃ C : NNReal,
      ∀ (h : adelicUnitaryGroup E s') (x : p → ℕ) (f : W.spaceOfData (pairSigns s' s)),
        ∑' ξ : Matrix n' p E, ‖θ₀ (D.homSlice T W μ θ θ₀
          ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
              (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) *
                ((dyadicDiagonal E fun i ↦ (x i : ℤ)).1 : Matrix p p _),
            (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
              (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _))) f)‖ₑ ≤
          {ξ : Matrix n' p E | (((MulOpposite.op h • T).adelicFrame⁻¹ : GL n' 𝔸[E]) :
            Matrix n' n' 𝔸[E]) * ξ.map (algebraMap E 𝔸[E]) ∈ Ω}.encard * C * ‖f‖ₑ := by
  obtain ⟨B, hB, M, hM⟩ :=
    ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀).exists_isCompact_tsum_enorm_le W h₄ h₇
  obtain ⟨Ω, hΩ, h_mem⟩ := exists_isCompact_forall_mem_of_mul_dyadicDiagonal_mem T.frame hB
  refine ⟨Ω, hΩ, ‖θ₀‖₊ * M, fun h x f ↦ ?_⟩
  -- The vector at which the slice is evaluated is additive in `ξ`.
  let φ : Matrix n' p E →+ (n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E]) :=
    AddMonoidHom.mk' (fun ξ ↦ adelicUncurry E n' p
      ((T.frame.1 : Matrix n' n' _) *
          ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
            (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) *
              ((dyadicDiagonal E fun i ↦ (x i : ℤ)).1 : Matrix p p _)),
        (T.frame.2 : Matrix n' n' _) *
          ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
            (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)))))
      fun ξ ξ' ↦ by
        simp only [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul, ← map_add,
          Prod.mk_add_mk]
  have hφ : φ ⁻¹' B ⊆ {ξ : Matrix n' p E |
      (((MulOpposite.op h • T).adelicFrame⁻¹ : GL n' 𝔸[E]) : Matrix n' n' 𝔸[E]) *
        ξ.map (algebraMap E 𝔸[E]) ∈ Ω} := fun ξ hξ ↦ h_mem x _ (by
    rw [(T.map_inv_adelicFrame_smul_mul_map h ξ).1, (T.map_inv_adelicFrame_smul_mul_map h ξ).2,
      Matrix.mul_assoc]
    exact hξ)
  calc _ = ∑' ξ, ‖θ₀ ((D.homSource T).slice W μ θ θ₀ (φ ξ) f)‖ₑ := by
        simp only [φ, AddMonoidHom.mk'_apply, homSlice_def]
    _ ≤ ∑' ξ, ‖θ₀‖ₑ * ‖(D.homSource T).slice W μ θ θ₀ (φ ξ) f‖ₑ :=
        tsum_le_tsum fun ξ ↦ θ₀.le_opENorm _
    _ ≤ ‖θ₀‖ₑ * ((φ ⁻¹' B).encard * M * ‖f‖ₑ) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact hM φ f
    _ = (φ ⁻¹' B).encard * (‖θ₀‖₊ * M : NNReal) * ‖f‖ₑ := by
        rw [ENNReal.coe_mul, ← eNorm_eq_nnNorm]
        ring
    _ ≤ _ := by gcongr

include hθ h₄ h₇ in
/-- **An integrable majorant of theta along the torus, for a splitting with zero core.** Let `E`
contain a primitive fourth and a primitive seventh root of unity, let `θ` be a bounded form on the
data of `Hom(V, T)` invariant under the rational vectors, and let the rank `m` of `T` be zero or
greater than `2 |p|`. There is a measurable `N : G(s′) → [0, ∞]`, with finite integral over
`Γ_T \ G(s′)`, such that
`‖θ (ω_{a,b}(m(δ_x, 1), h) f)‖ ≤ 2 ^ (f_∞ m Σ_i x_i) · N(h) · ‖f‖`
for all characters `a`, `b`, all `h ∈ G(s′)`, all `x : p → ℕ` and all `f`. Here `f_∞` is the number
of infinite places of `E`. -/
theorem exists_lintegral_ne_top_enorm_apply_pairWeilRep_dyadicDiagonal_le [IsEmpty n₀]
    [MeasurableSpace (adelicUnitaryGroup E s')] [BorelSpace (adelicUnitaryGroup E s')]
    (μ : Measure (adelicUnitaryGroup E s')) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hp : Nonempty n' → 2 * Fintype.card p < Fintype.card n') :
    ∃ N : adelicUnitaryGroup E s' → ℝ≥0∞, Measurable N ∧
      ∫⁻ h, N h ∂T.rationalPoints.cutoffMeasure μ ≠ ∞ ∧
      ∀ (a b : normOneAutomorphicCharacters E) (h : adelicUnitaryGroup E s') (x : p → ℕ)
        (f : W.spaceOfData (pairSigns s' s)),
        ‖θ (W.pairWeilRep s s' a b h₄ h₇
          (D.adelicLevi (dyadicDiagonal E fun i ↦ (x i : ℤ), 1), h) f)‖ₑ ≤
          2 ^ (Fintype.card (InfinitePlace E) * Fintype.card n' * ∑ i, x i) * (N h * ‖f‖ₑ) := by
  -- The slices are taken against the Haar probability measures, and `θ₀` is evaluation at `0`.
  let ν : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.addHaarMeasure_self⟩
  let ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν₀ := ⟨Measure.addHaarMeasure_self⟩
  have hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀
      (evalCLM 0 : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ) := isThetaFunctional_evalCLM_zero ν₀
  obtain ⟨Ω, hΩ, C, hC⟩ :=
    D.exists_isCompact_tsum_enorm_apply_homSlice_dyadicDiagonal_le T W hθ h₄ h₇ ν hθ₀
  have h_meas := T.measurable_encard_setOf_inv_adelicFrame_mul_mem hΩ.isClosed
  refine ⟨_, h_meas.mul_const C, ?_, fun a b h x f ↦ ?_⟩
  · rw [lintegral_mul_const _ h_meas]
    exact ENNReal.mul_ne_top (T.lintegral_encard_setOf_inv_adelicFrame_mul_mem_lt_top μ hΩ hp).ne
      ENNReal.coe_ne_top
  have h_sum := D.hasSum_apply_homSlice T W ν hθ h₄ h₇ hθ₀ (W.pairWeilRep s s' a b h₄ h₇
    (D.adelicLevi (dyadicDiagonal E fun i ↦ (x i : ℤ), 1), h) f)
  rw [← h_sum.tsum_eq]
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  simp only [D.enorm_apply_homSlice_pairWeilRep_dyadicDiagonal T W hθ h₄ h₇ ν hθ₀]
  rw [ENNReal.tsum_mul_left]
  gcongr
  exact hC h x f

end IsotropicSplitting

end TauCeti

namespace Matrix.CompleteSplitting

open TauCeti TauCeti.ReproducingModel TauCeti.WeilData TauCeti.FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {V : FramedHermitianSpace E s} (P : CompleteSplitting V.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}

/-- **An integrable majorant of theta, uniform along the normalised torus.** Let `E` contain a
primitive fourth and a primitive seventh root of unity, let `P` be a complete splitting of `V` into
`|p|` hyperbolic planes, let `θ` be a bounded form on the data of `Hom(V, T)` invariant under the
rational vectors, and let the rank of `T` be zero or greater than `2 |p|`. There is a measurable
`N : G(s′) → [0, ∞]`, with finite integral over `Γ_T \ G(s′)`, such that
`‖θ (ω(1, h) A_x f)‖ ≤ N(h) ‖f‖` for all `h ∈ G(s′)`, all `x : p → ℕ` and all `f`, where `ω` is the
split Weil representation and `A_x` the normalised torus of `P`. -/
theorem exists_lintegral_ne_top_enorm_apply_splitWeilRep_normalizedTorus_le
    [MeasurableSpace (adelicUnitaryGroup E s')] [BorelSpace (adelicUnitaryGroup E s')]
    (μ : Measure (adelicUnitaryGroup E s')) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ) {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (hp : Nonempty n' → 2 * Fintype.card p < Fintype.card n') :
    ∃ N : adelicUnitaryGroup E s' → ℝ≥0∞, Measurable N ∧
      ∫⁻ h, N h ∂T.rationalPoints.cutoffMeasure μ ≠ ∞ ∧
      ∀ (h : adelicUnitaryGroup E s') (x : p → ℕ) (f : W.spaceOfData (pairSigns s' s)),
        ‖θ (W.splitWeilRep s s' h₄ h₇ (1, h) (P.normalizedTorus W s' h₄ h₇ x f))‖ₑ ≤
          N h * ‖f‖ₑ := by
  obtain ⟨N, hN, hN_int, h_le⟩ := (P.copy rfl
    gram_standard).exists_lintegral_ne_top_enorm_apply_pairWeilRep_dyadicDiagonal_le T W hθ h₄ h₇ μ
      hp
  refine ⟨N, hN, hN_int, fun h x f ↦ ?_⟩
  have h_mul : W.splitWeilRep s s' h₄ h₇ (1, h) (W.splitWeilRep s s' h₄ h₇
      (P.dyadicLevi fun i ↦ (x i : ℤ), 1) f) =
        W.splitWeilRep s s' h₄ h₇ (P.dyadicLevi fun i ↦ (x i : ℤ), h) f := by
    have h_prod : (P.dyadicLevi fun i ↦ (x i : ℤ), h) =
        ((1, h) * (P.dyadicLevi fun i ↦ (x i : ℤ), 1) :
          adelicUnitaryGroup E s × adelicUnitaryGroup E s') := by simp
    rw [h_prod, map_mul, mul_apply_eq_comp]
  have h_two : ‖((2 : ℂ) ^ (Fintype.card (InfinitePlace E) * Fintype.card n' * ∑ i, x i))⁻¹‖ₑ *
      2 ^ (Fintype.card (InfinitePlace E) * Fintype.card n' * ∑ i, x i) = 1 := by
    rw [eNorm_inv (by positivity), eNorm_pow, show ‖(2 : ℂ)‖ₑ = 2 by simp [← ofReal_norm]]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  rw [normalizedTorus_apply, map_smul, map_smul, h_mul, eNorm_smul, dyadicLevi_def,
    leviElement_apply, splitWeilRep_def]
  grw [h_le]
  rw [← mul_assoc, h_two, one_mul]

end Matrix.CompleteSplitting
