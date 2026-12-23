/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.AlgebraicValues.PadicUnit
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic

/-!
# Characters of a pair at finite points integral above `p`

Let `E` be a CM field and `a`, `b` automorphic characters of `U(1)` of the form
`u ↦ ∏_w Φ_w(u_w)^{e(w)}` at norm-one ideles with trivial finite part. At a finite point `k` of a
unitary group that is integral at the places above `p`, the value `a(det (1, k))` is a `p`-adic
unit: `det k` is a unit above `p`, and by Hilbert 90 for finite ideles it is `y / conj y`. Hence
the character of the pair `(g, h) ↦ a(det h) b(det g)⁻¹` is a `p`-adic unit at such finite
points; this is the hypothesis on the character in
`TauCeti.WeilData.pairWeilRep_ofFinite_mem_standardData_padic`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.valued_det_eq_one_of_mem_integralOn`.
* `TauCeti.adelicUnitaryGroup.norm_map_val_det_ofFinite_eq_one`.
* `TauCeti.WeilData.norm_map_pairCharacter_ofFinite_eq_one`.

## Attribution

Adapted from `New.AutChar.HasWeight.norm_apply_detFin_eq_one` in
`src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` and from the character step of
`New.Parameters.pairWeil_mem_standardData` in `src/New/UpperBound/Kernels/ThetaLiftGauge.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.IsCMField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- If `g` is integral at the places of `A`, its determinant is a unit at every place of `A`. -/
theorem valued_det_eq_one_of_mem_integralOn {A : Set (HeightOneSpectrum (𝓞 E))}
    {g : finiteAdelicUnitaryGroup E ι} (hg : g ∈ integralOn E ι A) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ A) :
    Valued.v (((Matrix.GeneralLinearGroup.det (g : GL ι 𝔸ᶠ[E]) : 𝔸ᶠ[E])) w) = 1 := by
  obtain ⟨y, hy⟩ := mem_integralOn_iff.1 hg w hw
  have h1 : ((Matrix.GeneralLinearGroup.det (g : GL ι 𝔸ᶠ[E]) : 𝔸ᶠ[E])) w =
      (Matrix.GeneralLinearGroup.det (proj E ι w g) : w.adicCompletion E) := by
    rw [proj_eq_map, Matrix.GeneralLinearGroup.val_det_map, RingHom.coe_coe,
      FiniteAdeleRing.proj_apply]
  rw [h1, ← hy, Matrix.GeneralLinearGroup.val_det_map]
  exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1 y.det.isUnit

end TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.adelicUnitaryGroup

open HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- **Values of characters of weight `e` at determinants of points integral above `p`.** Let the
automorphic character `a` of `U(1)` be `u ↦ ∏_w Φ_w(u_w)^{e(w)}` at norm-one ideles with trivial
finite part. If the finite point `k` is integral at the places above `p`, then
`‖ι (a(det (1, k)))‖ = 1` for every ring homomorphism `ι : ℂ →+* F` into a normed
`ℚ_[p]`-algebra division ring. -/
theorem norm_map_val_det_ofFinite_eq_one (s : n → ℤˣ) (a : normOneAutomorphicCharacters E)
    {e : InfinitePlace E → ℤ}
    (he : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
      (a.val x : ℂ) = ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ e w)
    {F : Type*} [NormedDivisionRing F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (ι : ℂ →+* F) {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ finiteAdelicUnitaryGroup.integralOn E n {w | (p : 𝓞 E) ∈ w.asIdeal}) :
    ‖ι (a.val (det E s (ofFinite E s k)) : ℂ)‖ = 1 := by
  have hz : Matrix.GeneralLinearGroup.det (k : GL n 𝔸ᶠ[E]) ∈ unitarySubgroup (𝔸ᶠ[E])ˣ := by
    have h := Unitary.mem_iff.1 (Matrix.det_of_mem_unitary
      (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 k.property))
    refine mem_unitarySubgroup_iff.2 (Unitary.mem_iff.2 ⟨Units.ext ?_, Units.ext ?_⟩)
    · simpa using h.1
    · simpa using h.2
  obtain ⟨y, hy⟩ := finiteIdeleDivConj_surjective (E := E) ⟨_, hz⟩
  have hy' : y / star y = Matrix.GeneralLinearGroup.det (k : GL n 𝔸ᶠ[E]) := by
    rw [← coe_finiteIdeleDivConj_apply, hy]
  have hdet : det E s (ofFinite E s k) = ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E y) :=
    Subtype.ext (by
      rw [coe_det_ofFinite, finiteAdelicUnitaryGroup.coe_detNormOne,
        coe_ideleDivConj_ofFiniteIdele, hy'])
  rw [hdet, ← ofNormOne_apply_mk a.val (mem_normOneAutomorphicCharacters_iff.1 a.property),
    ← finitePart_apply]
  exact norm_map_finitePart_ofNormOne_eq_one_of_div_star _ he p ι y fun v hv ↦ by
    rw [hy']
    exact finiteAdelicUnitaryGroup.valued_det_eq_one_of_mem_integralOn hk hv

end TauCeti.adelicUnitaryGroup

namespace TauCeti.WeilData

open HeckeCharacter adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']

/-- **The character of the pair at finite points integral above `p`.** If `a`, `b` are of the
form `u ↦ ∏_w Φ_w(u_w)^{e(w)}` at norm-one ideles with trivial finite part, and the finite points
`k`, `k′` are integral at the places above `p`, then the character of the pair at
`((1, k), (1, k′))` has norm `1` under every ring homomorphism `ι : ℂ →+* F` into a normed
`ℚ_[p]`-algebra division ring. -/
theorem norm_map_pairCharacter_ofFinite_eq_one (s : n → ℤˣ) (s' : n' → ℤˣ)
    {a b : normOneAutomorphicCharacters E} {ea eb : InfinitePlace E → ℤ}
    (ha : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
      (a.val x : ℂ) = ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ ea w)
    (hb : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
      (b.val x : ℂ) = ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ eb w)
    {F : Type*} [NormedDivisionRing F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (ι : ℂ →+* F) {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ finiteAdelicUnitaryGroup.integralOn E n {w | (p : 𝓞 E) ∈ w.asIdeal})
    {k' : finiteAdelicUnitaryGroup E n'}
    (hk' : k' ∈ finiteAdelicUnitaryGroup.integralOn E n' {w | (p : 𝓞 E) ∈ w.asIdeal}) :
    ‖ι (pairCharacter s s' a b (ofFinite E s k, ofFinite E s' k'))‖ = 1 := by
  rw [pairCharacter_apply, Units.val_mul, map_mul, norm_mul, Units.val_inv_eq_inv_val, map_inv₀,
    norm_inv, norm_map_val_det_ofFinite_eq_one s' a ha p ι hk',
    norm_map_val_det_ofFinite_eq_one s b hb p ι hk, inv_one, mul_one]

end TauCeti.WeilData
