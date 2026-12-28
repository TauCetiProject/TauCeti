/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.AlgebraicValues
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange

/-!
# Characters at determinants of unitary points

For a point `g` of the adelic unitary group, the base change `χ_E` of a character `χ` of the
norm-one ideles takes the value `χ(det g)²` at the determinant of `g`
(`TauCeti.GlobalNumberFields.HeckeCharacter.ofNormOneHom_apply_det`). For `M = A Y (Y⁻¹ A⁻¹ M)`
with `Y` unitary and a finite idele `c`, the determinant of `M` as an idele, its idele norm and the
value of `χ_E` at it split off the factor of `A`, corrected by `c` at the finite places, and the
factor of `Y`:

* `TauCeti.GlobalNumberFields.ofInfiniteIdele_det_mul_ofFiniteIdele_det_eq_mul`,
* `TauCeti.GlobalNumberFields.ideleNorm_det_eq_mul`,
* `TauCeti.GlobalNumberFields.HeckeCharacter.ofNormOneHom_det_eq_mul`.

These three identities compare theta terms at block points `i(y, y′) g` of an orthogonal sum through
the characters and idele norms of their determinants.

For an automorphic character `a` of `U(1)` of weight `e` and a finite point `k`, every conjugate
`σ(a(det (1, k)))` has absolute value `1`
(`TauCeti.adelicUnitaryGroup.norm_map_apply_det_ofFinite_eq_one_complex`). This bounds the size of
the characters of a pair of unitary groups in bounded combinations of translates of the vacuum.

## Attribution

The three factorization identities compute the characters of the large terms in
`src/New/Determinant/Exchange/LargeTriple.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). Their proofs
here are independent.

`TauCeti.adelicUnitaryGroup.norm_map_apply_det_ofFinite_eq_one_complex` is the complex counterpart
of `New.AutChar.HasWeight.norm_apply_detFin_eq_one` in
`src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of the same repository and commit, and its
proof is adapted from there.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField
open scoped NumberField.AdeleRing NNReal

namespace TauCeti.GlobalNumberFields.HeckeCharacter

/-- The base change `χ_E` of `χ` at the determinant of a unitary point is `χ(det g)²`. -/
theorem ofNormOneHom_apply_det {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (χ : normOneAutomorphicCharacters E) {s : ι → ℤˣ}
    (g : adelicUnitaryGroup E s) :
    (ofNormOneHom χ ((IdeleGroup.ofInfiniteIdele (𝓞 E) E
        (GeneralLinearGroup.det (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1) :
          IdeleClassGroup (𝓞 E) E) *
      (IdeleGroup.ofFiniteIdele (𝓞 E) E
        (GeneralLinearGroup.det (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2) :
          IdeleClassGroup (𝓞 E) E)) : ℂ) =
      ((χ ^ 2).val (adelicUnitaryGroup.det E s g) : ℂ) := by
  rw [← QuotientGroup.mk_mul, ← adelicUnitaryGroup.coe_det, ofNormOneHom_apply_mk,
    ideleDivConj_coe_normOneIdeles]
  simp [pow_two]

end TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.GlobalNumberFields

section Det

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

omit [IsCMField E] in
/-- The determinant of `M = A Y (Y⁻¹ A⁻¹ M)`, as an idele with an infinite and a finite part,
splits off the determinants of `A` (with a finite idele `c` at the finite part) and of `Y`. -/
theorem ofInfiniteIdele_det_mul_ofFiniteIdele_det_eq_mul
    (Y A M : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) (c : (𝔸ᶠ[E])ˣ) :
    IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det M.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det M.2) =
      IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det (Y.1⁻¹ * A.1⁻¹ * M.1)) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E
            (c⁻¹ * GeneralLinearGroup.det (Y.2⁻¹ * A.2⁻¹ * M.2)) *
        (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det A.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (c * GeneralLinearGroup.det A.2)) *
        (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det Y.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det Y.2)) := by
  simp only [map_mul, map_inv]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- The idele norm of `det M`, for `M = A y (y⁻¹ A⁻¹ M)` with `y` unitary and an integral unit
`c⁻¹ det(y_f⁻¹ A_f⁻¹ M_f)`, is that of `det(y_∞⁻¹ A_∞⁻¹ M_∞)` times that of `(det A_∞, c det A_f)`.
-/
theorem ideleNorm_det_eq_mul {s : ι → ℤˣ} (y : adelicUnitaryGroup E s)
    (A M : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) (c : (𝔸ᶠ[E])ˣ)
    (hζ : c⁻¹ * GeneralLinearGroup.det
      ((y : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2⁻¹ * A.2⁻¹ * M.2) ∈
        integralUnits (𝓞 E) E) :
    ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det M.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det M.2)) =
      ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det
          ((y : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1⁻¹ * A.1⁻¹ * M.1))) *
        ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det A.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (c * GeneralLinearGroup.det A.2)) := by
  rw [ofInfiniteIdele_det_mul_ofFiniteIdele_det_eq_mul (y : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E])
    A M c, ← adelicUnitaryGroup.coe_det y,
    map_mul ideleNorm (_ * _ * _) (adelicUnitaryGroup.det E s y : IdeleGroup (𝓞 E) E),
    ideleNorm_eq_one_of_normOneIdeles (adelicUnitaryGroup.det E s y), mul_one, map_mul, map_mul,
    ideleNorm_ofFiniteIdele_eq_one_of_mem_integralUnits hζ, mul_one]

end Det

end TauCeti.GlobalNumberFields

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The base change `χ_E` at `det M`, for `M = A y (y⁻¹ A⁻¹ M)` with `y` unitary and a finite idele
`c`, is the product of its values at `det(y_∞⁻¹ A_∞⁻¹ M_∞)`, at `c⁻¹ det(y_f⁻¹ A_f⁻¹ M_f)`, at
`(det A_∞, c det A_f)` and of `χ(det y)²`. -/
theorem ofNormOneHom_det_eq_mul (χ : normOneAutomorphicCharacters E) {s : ι → ℤˣ}
    (y : adelicUnitaryGroup E s) (A M : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E])
    (c : (𝔸ᶠ[E])ˣ) :
    ((ofNormOneHom χ
        ((IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det M.1) :
          IdeleClassGroup (𝓞 E) E) *
          (IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det M.2) :
            IdeleClassGroup (𝓞 E) E)) : ℂˣ) : ℂ) =
      (ofNormOneHom χ (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det
          ((y : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1⁻¹ * A.1⁻¹ * M.1)) :
            IdeleClassGroup (𝓞 E) E) : ℂ) *
        (ofNormOneHom χ (IdeleGroup.ofFiniteIdele (𝓞 E) E (c⁻¹ *
          GeneralLinearGroup.det ((y : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2⁻¹ *
            A.2⁻¹ * M.2)) : IdeleClassGroup (𝓞 E) E) : ℂ) *
        (ofNormOneHom χ ((IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det A.1) :
          IdeleClassGroup (𝓞 E) E) * (IdeleGroup.ofFiniteIdele (𝓞 E) E
            (c * GeneralLinearGroup.det A.2) : IdeleClassGroup (𝓞 E) E)) : ℂ) *
        (((χ ^ 2).val (adelicUnitaryGroup.det E s y) : ℂˣ) : ℂ) := by
  rw [← ofNormOneHom_apply_det, ← QuotientGroup.mk_mul,
    ofInfiniteIdele_det_mul_ofFiniteIdele_det_eq_mul (y : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E])
      A M c]
  simp only [QuotientGroup.mk_mul, map_mul, Units.val_mul]

end TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.adelicUnitaryGroup

open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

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
