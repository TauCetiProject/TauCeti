/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction

/-!
# Characters at determinants of unitary points

For a point `g` of the adelic unitary group, the base change `χ_E` of a character `χ` of the
norm-one ideles takes the value `χ(det g)²` at the determinant of `g`
(`ofNormOneHom_apply_det`, through `ideleDivConj_coe_normOne`), and the idele norm of `det g` is
`1` (`ideleNorm_coe_det`). For `M = A Y (Y⁻¹ A⁻¹ M)` with `Y` unitary, the determinant of `M` as an
idele, its idele norm and the value of `χ_E` at it split off the factors of `A` and `Y`
(`ofInfiniteIdele_det_mul_ofFiniteIdele_det_eq`, `ideleNorm_det_eq`, `ofNormOneHom_det_eq`).
If `g k` is integral, for `g` a finite unitary point and `k` integral, then `det (g k)` is an
integral unit (`det_mul_mem_integralUnits`).

These identities compute the characters of the large terms in the comparison of theta integrals
of Determinants 3.5 (b) (`src/New/Determinant/Exchange/LargeTriple.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The proofs here are independent.
-/

public section

noncomputable section

section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing NNReal

namespace TauCeti

section NormOneDet

open _root_.NumberField.IsCMField
open scoped AdeleGaloisAction

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- A norm-one idele `x` has `x / conj x = x²`. -/
theorem ideleDivConj_coe_normOne (x : normOneIdeles (maximalRealSubfield E) E) :
    ideleDivConj (x : IdeleGroup (𝓞 E) E) = x ^ 2 := by
  have h1 : (x : IdeleGroup (𝓞 E) E) * complexConj E • (x : IdeleGroup (𝓞 E) E) = 1 := by
    rw [← ideleExtension_ideleNormMap_eq_mul_complexConj_smul, mem_normOneIdeles_iff.1 x.property,
      map_one]
  apply Subtype.ext
  rw [coe_ideleDivConj_apply, eq_inv_of_mul_eq_one_right h1, div_inv_eq_mul,
    SubmonoidClass.coe_pow, pow_two]

/-- The base change `χ_E` of `χ` at the determinant of a unitary point is `χ(det g)²`. -/
theorem ofNormOneHom_apply_det (χ : normOneAutomorphicCharacters E) {s : ι → ℤˣ}
    (g : adelicUnitaryGroup E s) :
    (ofNormOneHom χ ((IdeleGroup.ofInfiniteIdele (𝓞 E) E
        (GeneralLinearGroup.det (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1) :
          IdeleClassGroup (𝓞 E) E) *
      (IdeleGroup.ofFiniteIdele (𝓞 E) E
        (GeneralLinearGroup.det (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2) :
          IdeleClassGroup (𝓞 E) E)) : ℂ) =
      ((χ ^ 2).val (adelicUnitaryGroup.det E s g) : ℂ) := by
  rw [← QuotientGroup.mk_mul, ← adelicUnitaryGroup.coe_det, ofNormOneHom_apply_mk,
    ideleDivConj_coe_normOne]
  simp [pow_two]

/-- The idele norm of the determinant of a unitary point is `1`. -/
theorem ideleNorm_coe_det {s : ι → ℤˣ} (g : adelicUnitaryGroup E s) :
    ideleNorm ((adelicUnitaryGroup.det E s g : IdeleGroup (𝓞 E) E)) = 1 :=
  ideleNorm_eq_one_of_mul_complexConj_smul_eq_one <| by
    rw [← ideleExtension_ideleNormMap_eq_mul_complexConj_smul,
      mem_normOneIdeles_iff.1 (adelicUnitaryGroup.det E s g).property, map_one]

/-- If `g k` is integral, for `g` unitary and `k` integral, then `det (g k)` is an integral
unit. -/
theorem det_mul_mem_integralUnits (g : finiteAdelicUnitaryGroup E ι) {k : GL ι 𝔸ᶠ[E]}
    (hk : k ∈ (FiniteAdeleRing.integralGL E ι (R := 𝓞 E)).range)
    (hX : ∀ i j, (((g : GL ι 𝔸ᶠ[E]) * k : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j ∈
      integralAdeles (𝓞 E) E) :
    GeneralLinearGroup.det ((g : GL ι 𝔸ᶠ[E]) * k) ∈ integralUnits (𝓞 E) E := by
  obtain ⟨k', rfl⟩ := hk
  have hk : GeneralLinearGroup.det (FiniteAdeleRing.integralGL E ι k') ∈
      integralUnits (𝓞 E) E := by
    rw [FiniteAdeleRing.det_integralGL, ← range_units_map_val_eq_integralUnits]
    exact ⟨_, rfl⟩
  set D := GeneralLinearGroup.det ((g : GL ι 𝔸ᶠ[E]) * FiniteAdeleRing.integralGL E ι k')
  have hD : (D : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E := by
    have hM : (integralAdeles (𝓞 E) E).val.toRingHom.mapMatrix
        (of fun i j ↦ (⟨_, hX i j⟩ : integralAdeles (𝓞 E) E)) =
          (((g : GL ι 𝔸ᶠ[E]) * FiniteAdeleRing.integralGL E ι k' : GL ι 𝔸ᶠ[E]) :
            Matrix ι ι 𝔸ᶠ[E]) := by
      ext i j
      rfl
    rw [GeneralLinearGroup.val_det_apply, ← hM, ← RingHom.map_det]
    exact Subtype.property _
  have hg : (GeneralLinearGroup.det (g : GL ι 𝔸ᶠ[E]) : 𝔸ᶠ[E]) ∈ unitary 𝔸ᶠ[E] := by
    have := toFiniteIdele_mem_unitary_of_mem_normOneIdeles
      (finiteAdelicUnitaryGroup.detNormOne E ι g).property
    rwa [finiteAdelicUnitaryGroup.coe_detNormOne, IdeleGroup.toFiniteIdele_ofFiniteIdele] at this
  have hginv := Units.inv_eq_of_mul_eq_one_left (Unitary.star_mul_self_of_mem hg)
  have hk' := (mem_integralUnits_iff_val_mem_and_inv_mem.1 hk).2
  have hDinv : ((D⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) =
      ((GeneralLinearGroup.det (FiniteAdeleRing.integralGL E ι k'))⁻¹ : (𝔸ᶠ[E])ˣ) *
        star ((D : 𝔸ᶠ[E]) *
          ((GeneralLinearGroup.det (FiniteAdeleRing.integralGL E ι k'))⁻¹ : (𝔸ᶠ[E])ˣ)) := by
    rw [← Units.val_mul, show D * (GeneralLinearGroup.det (FiniteAdeleRing.integralGL E ι k'))⁻¹ =
      GeneralLinearGroup.det (g : GL ι 𝔸ᶠ[E]) by simp [D], ← hginv, ← Units.val_mul]
    simp [D, mul_comm]
  rw [mem_integralUnits_iff_val_mem_and_inv_mem, hDinv]
  exact ⟨hD, Subalgebra.mul_mem _ hk'
    (star_mem_integralAdeles_iff.2 (Subalgebra.mul_mem _ hD hk'))⟩

end NormOneDet

section Det

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

omit [IsCMField E] in
/-- The determinant of `M = A Y (Y⁻¹ A⁻¹ M)`, as an idele with an infinite and a finite part,
splits off the determinants of `A` (with a scalar `α^{#ι}` at the finite part) and of `Y`. -/
theorem ofInfiniteIdele_det_mul_ofFiniteIdele_det_eq
    (Y A M : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) (α : (𝔸ᶠ[E])ˣ) :
    IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det M.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det M.2) =
      IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det (Y.1⁻¹ * A.1⁻¹ * M.1)) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E
            (α⁻¹ ^ Fintype.card ι * GeneralLinearGroup.det (Y.2⁻¹ * A.2⁻¹ * M.2)) *
        (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det A.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (α ^ Fintype.card ι * GeneralLinearGroup.det A.2)) *
        (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det Y.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det Y.2)) := by
  simp only [map_mul, map_inv, map_pow, inv_pow]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_pow]
  abel

/-- The idele norm of `det M`, for `M = A y (y⁻¹ A⁻¹ M)` with `y` unitary and an integral unit
`α^{-#ι} det(y_f⁻¹ A_f⁻¹ M_f)`, is that of `det(y_∞⁻¹ A_∞⁻¹ M_∞)` times that of
`(det A_∞, α^{#ι} det A_f)`. -/
theorem ideleNorm_det_eq {s : ι → ℤˣ} (y : adelicUnitaryGroup E s)
    (A M : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) (α : (𝔸ᶠ[E])ˣ)
    (hζ : α⁻¹ ^ Fintype.card ι * GeneralLinearGroup.det
      ((y : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2⁻¹ * A.2⁻¹ * M.2) ∈
        integralUnits (𝓞 E) E) :
    ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det M.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det M.2)) =
      ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det
          ((y : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1⁻¹ * A.1⁻¹ * M.1))) *
        ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det A.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (α ^ Fintype.card ι * GeneralLinearGroup.det A.2)) := by
  rw [ofInfiniteIdele_det_mul_ofFiniteIdele_det_eq (y : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E])
    A M α, ← adelicUnitaryGroup.coe_det y,
    map_mul ideleNorm (_ * _ * _) (adelicUnitaryGroup.det E s y : IdeleGroup (𝓞 E) E),
    ideleNorm_coe_det, mul_one, map_mul, map_mul,
    ideleNorm_ofFiniteIdele_eq_one_of_mem_integralUnits hζ, mul_one]

/-- The base change `χ_E` at `det M`, for `M = A y (y⁻¹ A⁻¹ M)` with `y` unitary, is the product of
its values at `det(y_∞⁻¹ A_∞⁻¹ M_∞)`, at `α^{-#ι} det(y_f⁻¹ A_f⁻¹ M_f)`, at
`(det A_∞, α^{#ι} det A_f)` and of `χ(det y)²`. -/
theorem ofNormOneHom_det_eq (χ : normOneAutomorphicCharacters E) {s : ι → ℤˣ}
    (y : adelicUnitaryGroup E s) (A M : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E])
    (α : (𝔸ᶠ[E])ˣ) :
    ((ofNormOneHom χ
        ((IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det M.1) :
          IdeleClassGroup (𝓞 E) E) *
          (IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det M.2) :
            IdeleClassGroup (𝓞 E) E)) : ℂˣ) : ℂ) =
      (ofNormOneHom χ (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det
          ((y : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1⁻¹ * A.1⁻¹ * M.1)) :
            IdeleClassGroup (𝓞 E) E) : ℂ) *
        (ofNormOneHom χ (IdeleGroup.ofFiniteIdele (𝓞 E) E (α⁻¹ ^ Fintype.card ι *
          GeneralLinearGroup.det ((y : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2⁻¹ *
            A.2⁻¹ * M.2)) : IdeleClassGroup (𝓞 E) E) : ℂ) *
        (ofNormOneHom χ ((IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det A.1) :
          IdeleClassGroup (𝓞 E) E) * (IdeleGroup.ofFiniteIdele (𝓞 E) E
            (α ^ Fintype.card ι * GeneralLinearGroup.det A.2) : IdeleClassGroup (𝓞 E) E)) : ℂ) *
        (((χ ^ 2).val (adelicUnitaryGroup.det E s y) : ℂˣ) : ℂ) := by
  rw [← ofNormOneHom_apply_det, ← QuotientGroup.mk_mul,
    ofInfiniteIdele_det_mul_ofFiniteIdele_det_eq (y : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E])
      A M α]
  simp only [QuotientGroup.mk_mul, map_mul, Units.val_mul]

end Det

end TauCeti

end
