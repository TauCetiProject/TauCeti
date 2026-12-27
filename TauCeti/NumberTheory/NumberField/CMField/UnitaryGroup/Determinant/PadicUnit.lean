/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.AlgebraicValues.PadicUnit
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Characters of weight `e` at determinants of points integral above `p`

Let `E` be a CM field and `a` an automorphic character of `U(1)` of the form `u ↦ ∏_w
w.embedding(u_w)^{e(w)}` at norm-one ideles with trivial finite part, the coordinates read through
the default embeddings `w.embedding` of the infinite places. For a character of weight `e` relative
to a CM type `Φ`, the exponents are `Φ.weightToDefault e`
(`TauCeti.CMType.coe_circleNormOneAutomorphicCharacter_apply_of_toFiniteIdele_eq_one`). At a finite
point `k` of a unitary group that is integral at the places above `p`, the value `a(det (1, k))` is
a `p`-adic unit: `det k` is a unit above `p`, and by Hilbert 90 for finite ideles it is `y / conj
y`.

## Main results

* `TauCeti.adelicUnitaryGroup.exists_det_ofFinite_eq_ideleDivConj`.
* `TauCeti.adelicUnitaryGroup.norm_map_apply_det_ofFinite_eq_one`.
* `TauCeti.adelicUnitaryGroup.norm_map_apply_det_ofFinite_eq_one_complex`.

## Attribution

Adapted from `New.AutChar.HasWeight.norm_apply_detFin_eq_one` in
`src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.IsCMField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.adelicUnitaryGroup

open HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- By Hilbert 90 for finite ideles, the determinant of a finite point `(1, k)` of an adelic
unitary group is `ideleDivConj (ofFiniteIdele y)` for a finite idele `y` with
`y / star y = det k`. -/
theorem exists_det_ofFinite_eq_ideleDivConj (s : n → ℤˣ) (k : finiteAdelicUnitaryGroup E n) :
    ∃ y : (FiniteAdeleRing (𝓞 E) E)ˣ,
      y / star y = Matrix.GeneralLinearGroup.det (k : GL n 𝔸ᶠ[E]) ∧
        det E s (ofFinite E s k) = ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E y) := by
  have hz : Matrix.GeneralLinearGroup.det (k : GL n 𝔸ᶠ[E]) ∈ unitarySubgroup (𝔸ᶠ[E])ˣ := by
    rw [mem_unitarySubgroup_iff, TauCeti.mem_unitary_units_iff,
      Matrix.GeneralLinearGroup.val_det_apply]
    exact Matrix.det_of_mem_unitary (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 k.property)
  obtain ⟨y, hy⟩ := finiteIdeleDivConj_surjective (E := E) ⟨_, hz⟩
  have hy' : y / star y = Matrix.GeneralLinearGroup.det (k : GL n 𝔸ᶠ[E]) := by
    rw [← coe_finiteIdeleDivConj_apply, hy]
  exact ⟨y, hy', Subtype.ext (by
    rw [coe_det_ofFinite, finiteAdelicUnitaryGroup.coe_detNormOne,
      coe_ideleDivConj_ofFiniteIdele, hy'])⟩

/-- **Values of characters of weight `e` at determinants of points integral above `p`.** Let the
automorphic character `a` of `U(1)` be `u ↦ ∏_w w.embedding(u_w)^{e(w)}` at norm-one ideles with
trivial finite part. If the finite point `k` is integral at the places above `p`, then
`‖ι (a(det (1, k)))‖ = 1` for every ring homomorphism `ι : ℂ →+* F` into a normed
`ℚ_[p]`-algebra division ring. -/
theorem norm_map_apply_det_ofFinite_eq_one (s : n → ℤˣ) (a : normOneAutomorphicCharacters E)
    {e : InfinitePlace E → ℤ}
    (he : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
      (a.val x : ℂ) = ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ e w)
    {F : Type*} [NormedDivisionRing F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (ι : ℂ →+* F) {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ finiteAdelicUnitaryGroup.integralOn E n {w | (p : 𝓞 E) ∈ w.asIdeal}) :
    ‖ι (a.val (det E s (ofFinite E s k)) : ℂ)‖ = 1 := by
  obtain ⟨y, hy', hdet⟩ := exists_det_ofFinite_eq_ideleDivConj s k
  rw [hdet, ← ofNormOne_apply_mk a.val (mem_normOneAutomorphicCharacters_iff.1 a.property),
    ← finitePart_apply]
  exact norm_map_finitePart_ofNormOne_eq_one_of_div_star _ he p ι y fun v hv ↦ by
    rw [hy']
    exact finiteAdelicUnitaryGroup.valued_det_eq_one_of_mem_integralOn hk hv

/-- **Complex absolute value of a character of weight `e` at the determinant of a finite point.**
Let the automorphic character `a` of `U(1)` be `u ↦ ∏_w w.embedding(u_w)^{e(w)}` at norm-one
ideles with trivial finite part. Then `‖σ (a(det (1, k)))‖ = 1` for every ring homomorphism
`σ : ℂ →+* ℂ` and every finite point `k`. -/
theorem norm_map_apply_det_ofFinite_eq_one_complex (s : n → ℤˣ)
    (a : normOneAutomorphicCharacters E) {e : InfinitePlace E → ℤ}
    (he : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
      (a.val x : ℂ) = ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ e w)
    (σ : ℂ →+* ℂ) (k : finiteAdelicUnitaryGroup E n) :
    ‖σ (a.val (det E s (ofFinite E s k)) : ℂ)‖ = 1 := by
  obtain ⟨y, -, hdet⟩ := exists_det_ofFinite_eq_ideleDivConj s k
  rw [hdet, ← ofNormOne_apply_mk a.val (mem_normOneAutomorphicCharacters_iff.1 a.property),
    ← finitePart_apply]
  exact norm_map_finitePart_ofNormOne_eq_one _ he σ y

end TauCeti.adelicUnitaryGroup
