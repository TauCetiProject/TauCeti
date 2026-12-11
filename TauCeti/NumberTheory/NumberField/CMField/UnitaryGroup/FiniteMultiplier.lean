/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Neighbor.Index
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeilData
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Multiplier
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Saturating
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM

/-!
# The finite multiplier of Weil data

Let `E` be a CM field with Weil data `(j, α, υ)` and let `χ_𝔸 = υ |·|^{−1/2}` be the Hecke
character of the Weil data (`TauCeti.WeilData.adelicChar`). On a finite idele `x`, read as the
idele with finite part `x` and infinite part `1`, it is `χ_𝔸(x) = υ(x) [x]^{1/2}`, where
`[x] = |x|⁻¹` is the generalised index; it is trivial on the integral units `Ô^×`.

The **finite multiplier** of `g ∈ GL_n(𝔸_f)` is `Δ_f(g) = χ_𝔸(det u)` for a saturating matrix
`u` of `g`, that is, for a basis `u` of `Ôⁿ ∩ g⁻¹Ôⁿ`: the image under `χ_𝔸` of the multiplier
`NumberField.FiniteAdeleRing.glMultiplier g ∈ 𝔸_f^× / Ô^×`. It satisfies
`Δ_f(g⁻¹) = χ_𝔸(det g) Δ_f(g)` and `|Δ_f(g)|² = [Ôⁿ : Ôⁿ ∩ g⁻¹Ôⁿ]`; conjugating the entries of
`g`, or replacing `g` by its conjugate transpose `g*`, conjugates `Δ_f(g)`. For `k`, `k' ∈ GL_n(Ô)`
and `d` diagonal, `Δ_f(k d k') = ∏ᵢ χ_𝔸(δᵢ)` with `δᵢ Ô = Ô ∩ dᵢ⁻¹ Ô`, and `Δ_f` is
multiplicative on block-diagonal matrices and on products of matrices that are `1` along
complementary idempotents of `𝔸_f`.

On the finite unitary group `G_f` (`TauCeti.finiteAdelicUnitaryGroup`), where `g⁻¹ = g*`:

* `Δ_f(g⁻¹) = conj Δ_f(g)`;
* `Δ_f(g) = 1` for `g` in the integral subgroup `K₀`;
* `|Δ_f(g)|² = [Ôⁿ : Ôⁿ ∩ g⁻¹Ôⁿ]`;
* `υ(det g) Δ_f(g) = conj Δ_f(g)`;
* if `S` is disjoint from its conjugate `conj S` and `g` is `1` outside `S ∪ conj S`, then
  `Δ_f(g) = |Δ_f(a)|² conj χ_𝔸(det a)`, where `a ∈ GL_n(𝔸_f)` is `g` at the places of `S` and
  `1` elsewhere.

## Main definitions

* `TauCeti.WeilData.finMultiplier`: the finite multiplier `Δ_f(g)` of `g ∈ GL_n(𝔸_f)`.

## Main results

* `TauCeti.WeilData.finitePart_adelicChar_apply`: `χ_𝔸(x) = υ(x) [x]^{1/2}` on finite ideles.
* `Matrix.GeneralLinearGroup.IsSaturating.finMultiplier_eq`: `Δ_f(g) = χ_𝔸(det u)` for every
  saturating matrix `u` of `g`.
* `TauCeti.WeilData.finMultiplier_inv`, `TauCeti.WeilData.norm_finMultiplier_sq`,
  `TauCeti.WeilData.finMultiplier_map_star`, `TauCeti.WeilData.finMultiplier_star`,
  `TauCeti.WeilData.finMultiplier_map_mul_diagGL_mul_map`,
  `TauCeti.WeilData.finMultiplier_fromBlocksGL`,
  `TauCeti.WeilData.finMultiplier_cutGL_mul_cutGL_one_sub`: the laws on `GL_n(𝔸_f)`.
* `TauCeti.WeilData.finMultiplier_inv_of_mem`, `TauCeti.WeilData.finMultiplier_eq_one_of_mem`,
  `TauCeti.WeilData.norm_finMultiplier_sq_eq_relIndexLattice`,
  `TauCeti.WeilData.finitePart_upsilon_det_mul_finMultiplier`,
  `TauCeti.WeilData.finMultiplier_eq_of_mem_supportedOn`: the laws on `G_f`.

## Attribution

Ported from `New.finMultiplier`, `New.finMultiplier_inv`, `New.finMultiplier_eq_one_of_mem`,
`New.norm_finMultiplier_sq`, `New.upsilon_mul_finMultiplier`,
`New.finMultiplier_eq_of_supportedOn`, `New.chiFin_star`, `New.glMultiplier_star`,
`New.glMultiplier_map_star` and `New.glMultiplier_transposeGL` in
`src/Lib/Weil/Construction/FiniteMultiplier.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0;
it descends from https://github.com/lsernau/grh-lean). There the multiplier is a complex number
computed through elementary divisors place by place; here it is the image under `χ_𝔸` of the
class `glMultiplier g ∈ 𝔸_f^× / Ô^×`, the invariance under transposition comes from comparing
the bases of `Ôⁿ ∩ gᵀÔⁿ` and `Ôⁿ + gᵀÔⁿ`, and the support formula from cutting along the
indicators of `S` and `conj S`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.FiniteAdeleRing
open NumberField.IsCMField Matrix Matrix.GeneralLinearGroup TauCeti.GlobalNumberFields
open IsDedekindDomain.HeightOneSpectrum
open scoped NumberField.AdeleRing ComplexConjugate AdeleGaloisAction

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-! ### The character `χ_𝔸` on finite ideles -/

/-- **`χ_𝔸` on finite ideles.** At the idele with finite part `x` and infinite part `1`,
`χ_𝔸(x) = υ(x) [x]^{1/2}`, where `[x] = |x|⁻¹` is the generalised index of `x`. -/
theorem finitePart_adelicChar_apply (x : 𝔸ᶠ[E]ˣ) :
    (W.adelicChar.finitePart x : ℂ) =
      W.υ.finitePart x * ((genIndex E (x : 𝔸ᶠ[E]) : ℝ) ^ (2⁻¹ : ℝ) : ℝ) := by
  have h_norm : (((ideleClassNorm (IdeleGroup.ofFiniteIdele (𝓞 E) E x :
      IdeleClassGroup (𝓞 E) E) : NNReal) : ℝ)) = (genIndex E (x : 𝔸ᶠ[E]) : ℝ)⁻¹ := by
    rw [ideleClassNorm_mk, coe_ideleNorm_ofFiniteIdele, genIndex_units_eq_inv_norm, inv_inv]
  have h_nonneg : (0 : ℝ) ≤ genIndex E (x : 𝔸ᶠ[E]) := by exact_mod_cast genIndex_nonneg _
  rw [HeckeCharacter.finitePart_apply, adelicChar_apply, h_norm, HeckeCharacter.finitePart_apply,
    show (-(2⁻¹ : ℂ)) = ((-(2⁻¹ : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (inv_nonneg.2 h_nonneg), Real.inv_rpow h_nonneg,
    Real.rpow_neg h_nonneg, inv_inv]

/-- `χ_𝔸` is trivial at the ideles with finite part a unit of `Ô` and infinite part `1`. -/
theorem integralUnits_le_ker_finitePart_adelicChar :
    integralUnits (𝓞 E) E ≤ W.adelicChar.finitePart.toMonoidHom.ker := fun u hu ↦ by
  rw [MonoidHom.mem_ker]
  ext
  simp [HeckeCharacter.finitePart_apply, adelicChar_apply, W.isSplitting.apply_ofFiniteIdele hu,
    ideleClassNorm_mk, ideleNorm_ofFiniteIdele_eq_one_of_mem_integralUnits hu]

/-- `|χ_𝔸(x)|² = [x]` on finite ideles. -/
theorem norm_finitePart_adelicChar_sq (x : 𝔸ᶠ[E]ˣ) :
    ‖(W.adelicChar.finitePart x : ℂ)‖ ^ 2 = genIndex E (x : 𝔸ᶠ[E]) := by
  rw [finitePart_adelicChar_apply, norm_mul, HeckeCharacter.finitePart_apply,
    W.isSplitting.norm_apply, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by exact_mod_cast genIndex_nonneg _) _), ← Real.rpow_natCast,
    ← Real.rpow_mul (by exact_mod_cast genIndex_nonneg _)]
  norm_num

/-- `υ(conj x) = conj υ(x)` on finite ideles, as `υ` is unitary and inverted by conjugation. -/
theorem finitePart_upsilon_star (x : 𝔸ᶠ[E]ˣ) :
    (W.υ.finitePart (star x) : ℂ) = conj (W.υ.finitePart x : ℂ) := by
  have h_conj : IdeleGroup.ofFiniteIdele (𝓞 E) E (star x) =
      complexConj E • IdeleGroup.ofFiniteIdele (𝓞 E) E x := by
    rw [← units_map_finiteAdeleGaloisAction_complexConj, ofFiniteIdele_map_finiteAdeleGaloisAction]
  rw [HeckeCharacter.finitePart_apply, HeckeCharacter.finitePart_apply, h_conj,
    ← ideleClass_smul_mk, W.isSplitting.apply_conj, Units.val_inv_eq_inv_val,
    Complex.inv_eq_conj (W.isSplitting.norm_apply _)]

/-- `χ_𝔸(conj x) = conj χ_𝔸(x)` on finite ideles. -/
theorem finitePart_adelicChar_star (x : 𝔸ᶠ[E]ˣ) :
    (W.adelicChar.finitePart (star x) : ℂ) = conj (W.adelicChar.finitePart x : ℂ) := by
  rw [finitePart_adelicChar_apply, finitePart_adelicChar_apply, Units.coe_star,
    IsCMField.genIndex_star,
    finitePart_upsilon_star, map_mul, Complex.conj_ofReal]

/-! ### The finite multiplier on `GL_n(𝔸_f)` -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **finite multiplier** `Δ_f(g) = χ_𝔸(det u)` of `g ∈ GL_n(𝔸_f)`, for a saturating matrix
`u` of `g`, that is, a basis of `Ôⁿ ∩ g⁻¹Ôⁿ`: the image of the multiplier
`NumberField.FiniteAdeleRing.glMultiplier g ∈ 𝔸_f^× / Ô^×` under `χ_𝔸 = υ |·|^{−1/2}`. -/
def finMultiplier (g : GL n 𝔸ᶠ[E]) : ℂ :=
  QuotientGroup.lift _ W.adelicChar.finitePart.toMonoidHom
    W.integralUnits_le_ker_finitePart_adelicChar (glMultiplier g)

variable {W} in
/-- `Δ_f(g) = χ_𝔸(det u)` for every saturating matrix `u` of `g`. -/
theorem _root_.Matrix.GeneralLinearGroup.IsSaturating.finMultiplier_eq {g u : GL n 𝔸ᶠ[E]}
    (h : IsSaturating (integralAdeles (𝓞 E) E) g u) :
    W.finMultiplier g = W.adelicChar.finitePart (det u) := by
  rw [finMultiplier, h.lift_glMultiplier, ContinuousMonoidHom.coe_toMonoidHom,
    MonoidHom.coe_ofClass]

/-- `Δ_f(1) = 1`. -/
@[simp]
theorem finMultiplier_one : W.finMultiplier (1 : GL n 𝔸ᶠ[E]) = 1 := by
  rw [finMultiplier, glMultiplier_eq_one_of_mem (by rw [Units.val_one]; exact one_mem _), map_one,
    Units.val_one]

/-- **The finite multiplier of the inverse.** `Δ_f(g⁻¹) = χ_𝔸(det g) Δ_f(g)`. -/
theorem finMultiplier_inv (g : GL n 𝔸ᶠ[E]) :
    W.finMultiplier g⁻¹ = W.adelicChar.finitePart (det g) * W.finMultiplier g := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  rw [hu.inv.finMultiplier_eq, hu.finMultiplier_eq, map_mul, map_mul, Units.val_mul]

/-- **The modulus of the finite multiplier.** `|Δ_f(g)|² = [Ôⁿ : Ôⁿ ∩ g⁻¹Ôⁿ]`. -/
theorem norm_finMultiplier_sq (g : GL n 𝔸ᶠ[E]) :
    ‖W.finMultiplier g‖ ^ 2 = ((piIntegralAdeles (𝓞 E) E n).comap
      (g : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).relIndex (piIntegralAdeles (𝓞 E) E n) := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  have h_one : (Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range (1 : Matrix n n 𝔸ᶠ[E]).col)).toAddSubgroup = piIntegralAdeles (𝓞 E) E n := by
    ext x
    rw [Submodule.mem_toAddSubgroup, mem_span_col_one_iff, mem_piIntegralAdeles]
  have h_inv : (Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range ((g⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).col)).toAddSubgroup =
        (piIntegralAdeles (𝓞 E) E n).comap
          (g : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom := by
    ext x
    rw [Submodule.mem_toAddSubgroup, mem_span_col_iff_mulVec_inv_mem, inv_inv,
      AddSubgroup.mem_comap, mem_piIntegralAdeles]
    rfl -- `mulVecLin g x` is `g *ᵥ x`
  rw [hu.finMultiplier_eq, norm_finitePart_adelicChar_sq, hu.genIndex_det_eq_relIndex_inf,
    show ∀ p q : Submodule (integralAdeles (𝓞 E) E) (n → 𝔸ᶠ[E]),
      (p ⊓ q).toAddSubgroup = p.toAddSubgroup ⊓ q.toAddSubgroup from fun _ _ ↦ rfl,
    h_one, h_inv, AddSubgroup.inf_relIndex_left]
  simp

/-- Conjugating the entries of `g` conjugates the finite multiplier. -/
theorem finMultiplier_map_star (g : GL n 𝔸ᶠ[E]) :
    W.finMultiplier (map (starRingEnd 𝔸ᶠ[E]) g) = conj (W.finMultiplier g) := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  rw [(hu.map (starRingEnd 𝔸ᶠ[E]) fun x hx ↦ star_mem_integralAdeles_iff.2 hx).finMultiplier_eq,
    hu.finMultiplier_eq, ← finitePart_adelicChar_star]
  congr 2
  exact Units.ext (by
    rw [Units.coe_star, val_det_apply, val_det_apply]
    exact (RingHom.map_det (starRingEnd 𝔸ᶠ[E]) _).symm)

/-- **The finite multiplier of the conjugate transpose.** `Δ_f(g*) = conj Δ_f(g)`. -/
theorem finMultiplier_star (g : GL n 𝔸ᶠ[E]) :
    W.finMultiplier (star g) = conj (W.finMultiplier g) := by
  rw [← finMultiplier_map_star, finMultiplier, finMultiplier,
    glMultiplier_eq_of_transpose (g := map (starRingEnd 𝔸ᶠ[E]) g)]
  rw [Units.coe_star, star_eq_conjTranspose]
  rfl -- `gᴴ` is the transpose of the entrywise conjugate of `g`

/-- **The finite multiplier through elementary divisors.** For `k`, `k' ∈ GL_n(Ô)` and a diagonal
matrix `d`, `Δ_f(k d k') = ∏ᵢ χ_𝔸(δᵢ)` whenever `δᵢ Ô = Ô ∩ dᵢ⁻¹ Ô` for every `i`. -/
theorem finMultiplier_map_mul_diagGL_mul_map (k k' : GL n (integralAdeles (𝓞 E) E))
    {d δ : n → 𝔸ᶠ[E]ˣ}
    (hδ : ∀ i, Submodule.span (integralAdeles (𝓞 E) E) {(δ i : 𝔸ᶠ[E])} =
      Submodule.span (integralAdeles (𝓞 E) E) {1} ⊓
        Submodule.span (integralAdeles (𝓞 E) E) {(((d i)⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E])}) :
    W.finMultiplier (map (integralAdeles (𝓞 E) E).val.toRingHom k * TauCeti.diagGL d *
      map (integralAdeles (𝓞 E) E).val.toRingHom k') =
        ∏ i, (W.adelicChar.finitePart (δ i) : ℂ) := by
  rw [finMultiplier, glMultiplier_map_mul_diagGL_mul_map k k' hδ, map_prod, Units.coe_prod]
  rfl -- the lift of `χ_𝔸` on the class of `δ i` is `χ_𝔸(δ i)`

/-- **Multiplicativity on block-diagonal matrices.** -/
theorem finMultiplier_fromBlocksGL {m : Type*} [Fintype m] [DecidableEq m] (g₁ : GL n 𝔸ᶠ[E])
    (g₂ : GL m 𝔸ᶠ[E]) :
    W.finMultiplier (TauCeti.fromBlocksGL (g₁, g₂)) = W.finMultiplier g₁ * W.finMultiplier g₂ := by
  rw [finMultiplier, glMultiplier_fromBlocksGL, map_mul, Units.val_mul]
  rfl -- unfold `finMultiplier` on the right

/-! ### The finite multiplier on the finite unitary group -/

/-- `Δ_f(g⁻¹) = conj Δ_f(g)` for `g ∈ G_f`. -/
theorem finMultiplier_inv_of_mem {g : GL n 𝔸ᶠ[E]} (hg : g ∈ finiteAdelicUnitaryGroup E n) :
    W.finMultiplier g⁻¹ = conj (W.finMultiplier g) := by
  rw [← finMultiplier_star]
  congr 1
  exact Units.ext (coe_inv_eq_star_of_mem_unitarySubgroup hg)

/-- `Δ_f(g) = 1` for `g` in the integral subgroup `K₀ = G_f ∩ GL_n(Ô)`. -/
theorem finMultiplier_eq_one_of_mem {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ integralAdelicUnitaryGroup E n) : W.finMultiplier (g : GL n 𝔸ᶠ[E]) = 1 := by
  rw [finMultiplier, glMultiplier_eq_one_of_mem
    (Subalgebra.mem_matrix.2 (mem_integralAdelicUnitaryGroup_iff.1 hg)), map_one, Units.val_one]

/-- `|Δ_f(g)|² = [Ôⁿ : Ôⁿ ∩ g⁻¹Ôⁿ]` for `g ∈ G_f`. -/
theorem norm_finMultiplier_sq_eq_relIndexLattice (g : finiteAdelicUnitaryGroup E n) :
    ‖W.finMultiplier (g : GL n 𝔸ᶠ[E])‖ ^ 2 = finiteAdelicUnitaryGroup.relIndexLattice g := by
  rw [norm_finMultiplier_sq, finiteAdelicUnitaryGroup.relIndexLattice_def]

/-- `υ(det g) Δ_f(g) = conj Δ_f(g)` for `g ∈ G_f`, where `det g` is read as the idele with
infinite part `1`. -/
theorem finitePart_upsilon_det_mul_finMultiplier {g : GL n 𝔸ᶠ[E]}
    (hg : g ∈ finiteAdelicUnitaryGroup E n) :
    (W.υ.finitePart (det g) : ℂ) * W.finMultiplier g = conj (W.finMultiplier g) := by
  -- `[det g] = 1`, since `det g · conj (det g) = 1`.
  have h_det : det g * star (det g) = 1 := by
    ext
    rw [Units.val_mul, Units.coe_star, val_det_apply, ← det_conjTranspose,
      ← star_eq_conjTranspose, ← coe_inv_eq_star_of_mem_unitarySubgroup hg, ← det_mul,
      Units.mul_inv, det_one, Units.val_one]
  have h_index : genIndex E (det g : 𝔸ᶠ[E]) = 1 := by
    have h := congrArg (fun x : 𝔸ᶠ[E]ˣ ↦ genIndex E (x : 𝔸ᶠ[E])) h_det
    simp only [Units.val_mul, map_mul, Units.coe_star, IsCMField.genIndex_star, Units.val_one,
      map_one] at h
    nlinarith [genIndex_units_pos (det g)]
  rw [← finMultiplier_inv_of_mem W hg, finMultiplier_inv, finitePart_adelicChar_apply, h_index]
  simp

/-- **Multiplicativity along complementary idempotents.** For an idempotent `e` of `𝔸_f`, the
finite multiplier of `a b`, where `a` is `g₁` along `e` and `1` along `1 - e` and `b` is `1` along
`e` and `g₂` along `1 - e`, is `Δ_f(a) Δ_f(b)`. -/
theorem finMultiplier_cutGL_mul_cutGL_one_sub {e : 𝔸ᶠ[E]} (he : IsIdempotentElem e)
    (g₁ g₂ : GL n 𝔸ᶠ[E]) :
    W.finMultiplier (he.cutGL g₁ * he.one_sub.cutGL g₂) =
      W.finMultiplier (he.cutGL g₁) * W.finMultiplier (he.one_sub.cutGL g₂) := by
  rw [finMultiplier, glMultiplier_cutGL_mul_cutGL_one_sub, map_mul, Units.val_mul]
  rfl -- unfold `finMultiplier` on the right

/-- **The finite multiplier of an element supported on `S ∪ conj S`.** Let `S` be a set of finite
places disjoint from its conjugate `conj S`, and let `g ∈ G_f` be `1` outside `S ∪ conj S`. Then
`Δ_f(g) = |Δ_f(a)|² conj χ_𝔸(det a)`, where `a ∈ GL_n(𝔸_f)` is `g` at the places of `S` and `1`
elsewhere. -/
theorem finMultiplier_eq_of_mem_supportedOn {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : Disjoint S (HeightOneSpectrum.conjPlace ⁻¹' S)) {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S)) :
    W.finMultiplier (g : GL n 𝔸ᶠ[E]) =
      ‖W.finMultiplier ((isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E]))‖ ^ 2 *
        conj (W.adelicChar.finitePart
          (det ((isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E]))) : ℂ) := by
  have he := isIdempotentElem_indicatorOne (K := E) S
  set e := indicatorOne (K := E) S
  have h_cut {f f' : 𝔸ᶠ[E]} (hf : IsIdempotentElem f) (hf' : IsIdempotentElem f') (h : f = f') :
      hf.cutGL (g : GL n 𝔸ᶠ[E]) = hf'.cutGL g := by
    subst h
    rfl -- the two proofs of idempotence are equal
  -- `g` is its own cut along `S ∪ conj S`, whose indicator is `e + conj e`.
  have hT : conjPlace ⁻¹' (S ∪ conjPlace ⁻¹' S) = S ∪ conjPlace ⁻¹' S := by
    ext w
    simp [HeightOneSpectrum.conjPlace_conjPlace, or_comm]
  have hg' := congrArg Subtype.val ((finiteAdelicUnitaryGroup.cut_eq_self_iff hT).2 hg)
  rw [finiteAdelicUnitaryGroup.coe_cut] at hg'
  have h_ee : e * star e = 0 := by
    rw [star_indicatorOne, indicatorOne_mul_indicatorOne_of_disjoint hS]
  -- The cut `b` of `g` along `1 - e` is `(a⁻¹)*`: both are the cut of `g` along `conj e`.
  have h_star : star ((g : GL n 𝔸ᶠ[E])⁻¹) = g :=
    Units.ext (by rw [Units.coe_star, coe_inv_eq_star_of_mem_unitarySubgroup g.property, star_star])
  have hb : he.one_sub.cutGL (g : GL n 𝔸ᶠ[E]) = star (he.cutGL (g : GL n 𝔸ᶠ[E]))⁻¹ := by
    rw [← map_inv, IsIdempotentElem.star_cutGL, h_star, ← hg', IsIdempotentElem.cutGL_cutGL,
      IsIdempotentElem.cutGL_cutGL]
    refine h_cut _ _ ?_
    rw [indicatorOne_union_of_disjoint hS, ← star_indicatorOne]
    linear_combination -he.eq - he.star.eq - 2 * h_ee
  conv_lhs => rw [← he.cutGL_mul_cutGL_one_sub (g : GL n 𝔸ᶠ[E])]
  rw [finMultiplier_cutGL_mul_cutGL_one_sub, hb, finMultiplier_star, finMultiplier_inv, map_mul,
    ← Complex.mul_conj']
  ring

end TauCeti.WeilData
