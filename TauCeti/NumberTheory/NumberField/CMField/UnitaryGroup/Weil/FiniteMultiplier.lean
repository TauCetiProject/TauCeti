/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Neighbor.Index
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Multiplier
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.LinearAlgebra.Matrix.Range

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

In the construction of the Weil representation of `G_f` on the space of data, the lattice vacuum
`v_f`, the indicator of `Ôⁿ`, is moved by `g ∈ G_f` to a multiple of the indicator of `g Ôⁿ`, and
`Δ_f(g)` is the scalar that normalises this multiple. The scalars of the resulting operators
`ω(g)ω(h) = c(g, h) ω(gh)` differ from `Δ_f(g)Δ_f(h)/Δ_f(gh)` by the finite cocycle, which is a
Gauss sum over `Ôⁿ / (Ôⁿ ∩ g⁻¹Ôⁿ)`; the formula `|Δ_f(g)|² = [Ôⁿ : Ôⁿ ∩ g⁻¹Ôⁿ]` is what makes the
operators unitary and the cocycle of modulus one, and the laws above compute it on `K₀` and on
elements supported at a set of places.

## Main definitions

* `TauCeti.WeilData.finMultiplier`: the finite multiplier `Δ_f(g)` of `g ∈ GL_n(𝔸_f)`.

## Main results

* `Matrix.GeneralLinearGroup.IsSaturating.finMultiplier_eq`: `Δ_f(g) = χ_𝔸(det u)` for every
  saturating matrix `u` of `g`.
* `TauCeti.WeilData.finMultiplier_ne_zero`: `Δ_f(g) ≠ 0`.
* `TauCeti.WeilData.finMultiplier_map_mul_mul_map`, `TauCeti.WeilData.finMultiplier_mul_mul_of_mem`:
  `Δ_f(k g k') = Δ_f(g)` for `k`, `k'` in `GL_n(Ô)`, and in particular in `K₀`.
* `TauCeti.WeilData.finMultiplier_inv`, `TauCeti.WeilData.norm_finMultiplier_sq`,
  `TauCeti.WeilData.finMultiplier_transpose`,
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
`New.finMultiplier_eq_of_supportedOn`, `New.glMultiplier_inv`, `New.glMultiplier_star`,
`New.glMultiplier_map_star`, `New.glMultiplier_transposeGL` and
`New.glMultiplier_star_inv_mul` (the last two steps of the support formula) in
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

/-- The finite multiplier does not vanish: it is the value of a unit of `ℂ`. -/
theorem finMultiplier_ne_zero (g : GL n 𝔸ᶠ[E]) : W.finMultiplier g ≠ 0 :=
  Units.ne_zero _

/-- `Δ_f(1) = 1`. -/
@[simp]
theorem finMultiplier_one : W.finMultiplier (1 : GL n 𝔸ᶠ[E]) = 1 := by
  rw [finMultiplier, glMultiplier_eq_one_of_mem (by rw [Units.val_one]; exact one_mem _), map_one,
    Units.val_one]

/-- **Bi-invariance.** `Δ_f(k g k') = Δ_f(g)` for `k`, `k' ∈ GL_n(Ô)`. -/
theorem finMultiplier_map_mul_mul_map (k k' : GL n (integralAdeles (𝓞 E) E)) (g : GL n 𝔸ᶠ[E]) :
    W.finMultiplier (map (integralAdeles (𝓞 E) E).val.toRingHom k * g *
      map (integralAdeles (𝓞 E) E).val.toRingHom k') = W.finMultiplier g := by
  simp only [finMultiplier, glMultiplier_map_mul_mul_map]

/-- **The finite multiplier of the inverse.** `Δ_f(g⁻¹) = χ_𝔸(det g) Δ_f(g)`. -/
theorem finMultiplier_inv (g : GL n 𝔸ᶠ[E]) :
    W.finMultiplier g⁻¹ = W.adelicChar.finitePart (det g) * W.finMultiplier g := by
  simp only [finMultiplier, glMultiplier_inv, map_mul, Units.val_mul, QuotientGroup.lift_mk,
    ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]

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
      AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, mulVecLin_apply, mem_piIntegralAdeles]
  have h_inf (p q : Submodule (integralAdeles (𝓞 E) E) (n → 𝔸ᶠ[E])) :
      (p ⊓ q).toAddSubgroup = p.toAddSubgroup ⊓ q.toAddSubgroup := by
    ext x
    rw [Submodule.mem_toAddSubgroup, Submodule.mem_inf, AddSubgroup.mem_inf,
      Submodule.mem_toAddSubgroup, Submodule.mem_toAddSubgroup]
  rw [hu.finMultiplier_eq, norm_finitePart_adelicChar_sq, hu.genIndex_det_eq_relIndex_inf, h_inf,
    h_one, h_inv, AddSubgroup.inf_relIndex_left]
  simp

/-- **The finite multiplier of the transpose.** `Δ_f(gᵀ) = Δ_f(g)`. -/
@[simp]
theorem finMultiplier_transpose (g : GL n 𝔸ᶠ[E]) :
    W.finMultiplier (transposeMulEquiv n g).unop = W.finMultiplier g := by
  simp only [finMultiplier, glMultiplier_transpose]

/-- Conjugating the entries of `g` conjugates the finite multiplier. -/
@[simp]
theorem finMultiplier_map_star (g : GL n 𝔸ᶠ[E]) :
    W.finMultiplier (map (starRingEnd 𝔸ᶠ[E]) g) = conj (W.finMultiplier g) := by
  obtain ⟨u, hu⟩ := exists_isSaturating g
  have h_det : det (map (starRingEnd 𝔸ᶠ[E]) u) = star (det u) := by
    rw [GeneralLinearGroup.map_det]
    exact Units.ext <| by
      rw [Units.coe_map, Units.coe_star, MonoidHom.coe_ofClass, starRingEnd_apply]
  rw [(hu.map (starRingEnd 𝔸ᶠ[E]) fun x hx ↦ star_mem_integralAdeles_iff.2 hx).finMultiplier_eq,
    hu.finMultiplier_eq, h_det, finitePart_adelicChar_star]

/-- **The finite multiplier of the conjugate transpose.** `Δ_f(g*) = conj Δ_f(g)`. -/
@[simp]
theorem finMultiplier_star (g : GL n 𝔸ᶠ[E]) :
    W.finMultiplier (star g) = conj (W.finMultiplier g) := by
  -- `g*` is the transpose of the entrywise conjugate of `g`.
  have h : star g = (transposeMulEquiv n (map (starRingEnd 𝔸ᶠ[E]) g)).unop :=
    Units.ext <| Matrix.ext fun i j ↦ by
      rw [Units.coe_star, coe_unop_transposeMulEquiv, val_map_apply, star_apply, transpose_apply,
        map_apply, starRingEnd_apply]
  rw [h, finMultiplier_transpose, finMultiplier_map_star]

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
  simp only [finMultiplier, glMultiplier_map_mul_diagGL_mul_map k k' hδ, map_prod, Units.coe_prod,
    QuotientGroup.lift_mk, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]

/-- **Multiplicativity on block-diagonal matrices.** -/
theorem finMultiplier_fromBlocksGL {m : Type*} [Fintype m] [DecidableEq m] (g₁ : GL n 𝔸ᶠ[E])
    (g₂ : GL m 𝔸ᶠ[E]) :
    W.finMultiplier (TauCeti.fromBlocksGL (g₁, g₂)) = W.finMultiplier g₁ * W.finMultiplier g₂ := by
  simp only [finMultiplier, glMultiplier_fromBlocksGL, map_mul, Units.val_mul]

/-! ### The finite multiplier on the finite unitary group -/

/-- `Δ_f(g⁻¹) = conj Δ_f(g)` for `g ∈ G_f`. -/
theorem finMultiplier_inv_of_mem {g : GL n 𝔸ᶠ[E]} (hg : g ∈ finiteAdelicUnitaryGroup E n) :
    W.finMultiplier g⁻¹ = conj (W.finMultiplier g) := by
  rw [show g⁻¹ = star g from Units.ext (coe_inv_eq_star_of_mem_unitarySubgroup hg),
    finMultiplier_star]

/-- `Δ_f(g) = 1` for `g` in the integral subgroup `K₀ = G_f ∩ GL_n(Ô)`. -/
theorem finMultiplier_eq_one_of_mem {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ integralAdelicUnitaryGroup E n) : W.finMultiplier (g : GL n 𝔸ᶠ[E]) = 1 := by
  rw [finMultiplier, glMultiplier_eq_one_of_mem
    (Subalgebra.mem_matrix.2 (mem_integralAdelicUnitaryGroup_iff.1 hg)), map_one, Units.val_one]

/-- **Bi-invariance under `K₀`.** `Δ_f(k g k') = Δ_f(g)` for `k`, `k'` in the integral subgroup
`K₀ = G_f ∩ GL_n(Ô)`. -/
theorem finMultiplier_mul_mul_of_mem {k k' : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ integralAdelicUnitaryGroup E n) (hk' : k' ∈ integralAdelicUnitaryGroup E n)
    (g : GL n 𝔸ᶠ[E]) :
    W.finMultiplier ((k : GL n 𝔸ᶠ[E]) * g * (k' : GL n 𝔸ᶠ[E])) = W.finMultiplier g := by
  obtain ⟨k₀, hk₀⟩ := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hk
  obtain ⟨k₀', hk₀'⟩ := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hk'
  rw [← hk₀, ← hk₀', integralGL_def, finMultiplier_map_mul_mul_map]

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
  have h_det : det g * star (det g) = 1 := Units.ext <| by
    rw [Units.val_mul, Units.coe_star, val_det_apply, Units.val_one]
    exact Unitary.mul_star_self_of_mem
      (det_of_mem_unitary (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hg))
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
  simp only [finMultiplier, glMultiplier_cutGL_mul_cutGL_one_sub, map_mul, Units.val_mul]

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
