/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compatibility
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.Analysis.RCLike.Basic
import TauCeti.FieldTheory.Galois.Hilbert90
import TauCeti.NumberTheory.ClassFieldTheory.Global.Ideles.Hilbert90
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.BaseChange
import TauCeti.NumberTheory.NumberField.CMField.IntegralNormOne
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Invariance
import TauCeti.Topology.Algebra.Group.Units

/-!
# The norm-one ideles of a CM field

The principal ideles in a congruence subgroup whose norm to the maximal real subfield is one
are the diagonal images of the roots of unity congruent to one. At modulus one this computes
where a character on the integral norm-one ideles must be trivial to extend to an automorphic
character. This is the compatibility condition in `New.AutChar.exists_hasWeight_of_prod_eq_one`
in `Lib/ClassField/HeckeCharacter/Basic.lean` of lsernau/grh-lean (revision `72fead1`).
A unit of `E` whose principal idele has norm one and is integral at every finite place is the image
of a root of unity of the integers
(`TauCeti.GlobalNumberFields.exists_isOfFinOrder_of_ideleNormMap_unitEmbedding_eq_one`).

The kernel of the idele norm to the maximal real subfield consists of the ideles satisfying
`x * conj(x) = 1`. These are the adelic points of the norm-one torus. An infinite or finite idele
`a` with `a · conj(a) = 1`, extended by `1` at the other places, lies in the kernel
(`TauCeti.GlobalNumberFields.ofInfiniteIdele_mem_ker_ideleNormMap`,
`TauCeti.GlobalNumberFields.ofFiniteIdele_mem_ker_ideleNormMap`). Division by the conjugate
is a continuous surjection onto this kernel, so pullback distinguishes characters of the torus,
and it is a quotient map (`TauCeti.GlobalNumberFields.isQuotientMap_ideleDivConj`), so continuous
characters of the ideles trivial on its kernel descend to the torus.
On a norm-one idele `x` it is `x ↦ x²`
(`TauCeti.GlobalNumberFields.ideleDivConj_coe_normOneIdeles`).
On finite ideles, division by the conjugate `y ↦ y / star y`
(`TauCeti.GlobalNumberFields.finiteIdeleDivConj`) maps onto the norm-one finite ideles, the
`unitarySubgroup` of the finite ideles (`TauCeti.GlobalNumberFields.finiteIdeleDivConj_surjective`,
Hilbert's Theorem 90).
Principal norm-one ideles are quotients of principal ideles by their conjugates
(`TauCeti.GlobalNumberFields.exists_ideleDivConj_unitEmbedding_eq`, Hilbert's Theorem 90).
Since the relative norm preserves the idele norm, the ideles of this kernel have idele norm
(module) `1` (`TauCeti.GlobalNumberFields.ideleNorm_eq_one_of_mul_complexConj_smul_eq_one`).

For a CM field `L`, the finite part of the norm `N_{L/L⁺}(y)` of an idele `y`, read in `L`, is
`y_f · conj y_f`
(`NumberField.IdeleGroup.coe_toFiniteIdele_ideleExtension_ideleNormMap`), where `conj` is the star
structure on the finite adeles. This is the finite part of
`TauCeti.GlobalNumberFields.ideleExtension_ideleNormMap_eq_mul_complexConj_smul`: the full norm,
read in `L`, is `y · conj y`. Complex conjugation acts on finite ideles by `star`
(`TauCeti.GlobalNumberFields.units_map_finiteAdeleGaloisAction_complexConj`), so conjugating an
idele conjugates its finite part (`TauCeti.GlobalNumberFields.toFiniteIdele_complexConj_smul`).
For a finite adele `y` of `L`, the norm `N_{L/L⁺}(y)`, read in `L`, is `y · star y`
(`TauCeti.GlobalNumberFields.finiteAdeleExtension_finiteAdeleNorm_eq_mul_star`), and by Galois
descent a finite idele `t` of `L` with `star t = t` comes from `L⁺`
(`TauCeti.GlobalNumberFields.exists_finiteAdeleExtension_eq_of_isSelfAdjoint`).

For an extension `L / E` of CM fields, the relative norm of ideles commutes with complex
conjugation (`TauCeti.GlobalNumberFields.ideleNormMap_complexConj_smul`), and so does the norm of
idele classes (`TauCeti.GlobalNumberFields.ideleClassNormMap_complexConj_smul`): conjugation of `L`
restricts to that of `E`, and the adele norm commutes with compatible automorphisms
(`TauCeti.GlobalNumberFields.adeleNorm_adeleEquiv`). On finite adeles, where conjugation is `star`,
this is `TauCeti.GlobalNumberFields.finiteAdeleNorm_star`, with units form
`TauCeti.GlobalNumberFields.unitsMap_finiteAdeleNorm_star`.

The applications are those of `New.divStar_surjective`,
`New.exists_snd_div_divStar_finIdeleIncl_eq_one` and `New.AutChar.baseChange_injective` in
`Lib/ClassField/HeckeCharacter/Basic.lean` of lsernau/grh-lean (revision `72fead1`); the
statement that norm-one ideles have module `1` is `New.ideleAbs_eq_one_of_mem_unitary` in
`Lib/Adelic/Adeles/IdeleModulus.lean` there. The surjectivity of `finiteIdeleDivConj` is adapted
from `finIdele_divStar_surjective` in `src/Lib/ClassField/HeckeCharacter/Basic.lean` of
leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from lsernau/grh-lean,
Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField FiniteAdeleRing
  NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields

section IntegralPrincipal

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The principal idele of an integral unit of a CM field has norm one to the maximal real
subfield exactly when the unit is a root of unity. -/
@[simp↓]
theorem _root_.Units.ideleNormMap_unitEmbedding_ringOfIntegers_eq_one_iff (u : (𝓞 E)ˣ) :
    ideleNormMap (maximalRealSubfield E) E
      (IdeleGroup.unitEmbedding (𝓞 E) E (Units.map (algebraMap (𝓞 E) E) u)) = 1 ↔
      u ∈ NumberField.Units.torsion E := by
  let F := maximalRealSubfield E
  have hinj : Function.Injective (IdeleGroup.unitEmbedding (𝓞 F) F) :=
    Units.map_injective (AdeleRing.algebraMap_injective (𝓞 F) F)
  rw [ideleNormMap_unitEmbedding, map_eq_one_iff _ hinj]
  simpa only [Units.ext_iff, Units.val_one, Algebra.coe_normUnits, Units.coe_map,
    MonoidHom.coe_ofClass, NumberField.Units.coe_coe] using
    u.mem_torsion_iff_norm_maximalRealSubfield_eq_one.symm

/-- At any modulus of a CM field, the principal ideles in the congruence subgroup whose norm
to the maximal real subfield is one are the diagonal image of the congruence roots of unity.
At modulus one this is the diagonal image of all roots of unity. -/
theorem ideleCongruenceSubgroup_inf_principalSubgroup_inf_normOneIdeles (𝔪 : Modulus E) :
    (ideleCongruenceSubgroup 𝔪 ⊓ IdeleGroup.principalSubgroup (𝓞 E) E) ⊓
      normOneIdeles (maximalRealSubfield E) E =
      (unitsCongruenceTorsion 𝔪).map
        ((IdeleGroup.unitEmbedding (𝓞 E) E).comp (Units.map (algebraMap (𝓞 E) E))) := by
  ext x
  simp only [Subgroup.mem_inf, mem_normOneIdeles_iff]
  constructor
  · rintro ⟨⟨hx, hprincipal⟩, hnorm⟩
    obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hprincipal
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp (unitEmbedding_mem_ideleCongruenceSubgroup_iff.mp hx)
    exact Subgroup.mem_map.mpr ⟨u, mem_unitsCongruenceTorsion.mpr
      ⟨hu, u.ideleNormMap_unitEmbedding_ringOfIntegers_eq_one_iff.mp hnorm⟩,
      MonoidHom.comp_apply _ _ _⟩
  · intro hx
    obtain ⟨u, hu, hux⟩ := Subgroup.mem_map.mp hx
    rw [MonoidHom.comp_apply] at hux
    subst x
    obtain ⟨hu, htor⟩ := mem_unitsCongruenceTorsion.mp hu
    exact ⟨⟨unitEmbedding_mem_ideleCongruenceSubgroup_iff.mpr (Subgroup.mem_map.mpr ⟨u, hu, rfl⟩),
      MonoidHom.mem_range.mpr ⟨_, rfl⟩⟩,
      u.ideleNormMap_unitEmbedding_ringOfIntegers_eq_one_iff.mpr htor⟩

/-- A unit `u` of a CM field whose principal idele has norm one to the maximal real subfield and
whose principal finite idele is integral is the image of a root of unity `u'` of the integers. -/
theorem exists_isOfFinOrder_of_ideleNormMap_unitEmbedding_eq_one {u : Eˣ}
    (hU : ideleNormMap (maximalRealSubfield E) E (IdeleGroup.unitEmbedding (𝓞 E) E u) = 1)
    (hu : FiniteAdeleRing.unitEmbedding (𝓞 E) E u ∈ integralUnits (𝓞 E) E) :
    ∃ u' : (𝓞 E)ˣ, Units.map (algebraMap (𝓞 E) E) u' = u ∧ IsOfFinOrder ((u' : 𝓞 E) : E) := by
  obtain ⟨u', rfl⟩ := MonoidHom.mem_range.mp ((comap_unitEmbedding_integralUnits (𝓞 E) E).le hu)
  have htor := u'.ideleNormMap_unitEmbedding_ringOfIntegers_eq_one_iff.mp hU
  exact ⟨u', rfl, (algebraMap (𝓞 E) E).toMonoidHom.isOfFinOrder
    ((Units.coeHom _).isOfFinOrder ((CommGroup.mem_torsion _).mp htor))⟩

end IntegralPrincipal

section FiniteIdele

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- A finite idele `a` with `a · conj(a) = 1`, extended by `1` at the infinite places, has norm one
to the maximal real subfield. -/
theorem ofFiniteIdele_mem_ker_ideleNormMap {a : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (ha : a * star a = 1) : IdeleGroup.ofFiniteIdele (𝓞 E) E a ∈
      MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E)) := by
  refine MonoidHom.mem_ker.2
    ((ideleNormMap_eq_one_iff_mul_smul_eq_one (complexConj_ne_one E) _).2 ?_)
  rw [← ofFiniteIdele_star, ← map_mul, ha, map_one]

variable (E) in
/-- Division by the complex conjugate, `y ↦ y / star y`, from the finite ideles of a CM field to
its norm-one finite ideles: the finite part of `ideleDivConj`. -/
noncomputable def finiteIdeleDivConj :
    (FiniteAdeleRing (𝓞 E) E)ˣ →* unitarySubgroup (FiniteAdeleRing (𝓞 E) E)ˣ :=
  (MonoidHom.id _).mulStarInv fun _ _ ↦ Commute.all _ _

/-- The norm-one finite idele `finiteIdeleDivConj E y` is `y / star y`. -/
@[simp]
theorem coe_finiteIdeleDivConj_apply (y : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    (finiteIdeleDivConj E y : (FiniteAdeleRing (𝓞 E) E)ˣ) = y / star y := by
  simp [finiteIdeleDivConj, div_eq_mul_inv]

/-- **Hilbert 90 for the finite ideles of a CM field.** Every finite idele `u` with
`star u * u = 1` is `y / star y` for a finite idele `y`. -/
theorem finiteIdeleDivConj_surjective : Function.Surjective (finiteIdeleDivConj E) := by
  intro u
  have hu : (u : (FiniteAdeleRing (𝓞 E) E)ˣ) * star (u : (FiniteAdeleRing (𝓞 E) E)ˣ) = 1 :=
    (Unitary.mem_iff.1 (mem_unitarySubgroup_iff.1 u.property)).2
  obtain ⟨y, hy⟩ := (exists_finiteIdele_div_map_finiteAdeleGaloisAction_eq_iff
    (complexConj_ne_one E) (u : (FiniteAdeleRing (𝓞 E) E)ˣ)).2
      (by rwa [units_map_finiteAdeleGaloisAction_complexConj])
  rw [units_map_finiteAdeleGaloisAction_complexConj] at hy
  exact ⟨y, Subtype.ext (by rw [coe_finiteIdeleDivConj_apply, hy])⟩

end FiniteIdele

section InfiniteIdele

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- An infinite idele `a` with `a · conj(a) = 1`, extended by `1` at the finite places, has norm
one to the maximal real subfield. -/
theorem ofInfiniteIdele_mem_ker_ideleNormMap {a : (InfiniteAdeleRing E)ˣ}
    (ha : a * star a = 1) : IdeleGroup.ofInfiniteIdele (𝓞 E) E a ∈
      MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E)) := by
  refine MonoidHom.mem_ker.2
    ((ideleNormMap_eq_one_iff_mul_smul_eq_one (complexConj_ne_one E) _).2 ?_)
  rw [← ofInfiniteIdele_star, ← map_mul, ha, map_one]

end InfiniteIdele

section DivConj

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **Norm-one ideles have module one.** An idele `x` of a CM field with `x * conj(x) = 1` has
idele norm `1`: its relative norm to the maximal real subfield is `1`, and the relative norm
preserves the idele norm. -/
theorem ideleNorm_eq_one_of_mul_complexConj_smul_eq_one {x : IdeleGroup (𝓞 E) E}
    (hx : x * (complexConj E • x) = 1) : ideleNorm x = 1 := by
  have h := (ideleNormMap_eq_one_iff_mul_smul_eq_one (complexConj_ne_one E) x).mpr hx
  rw [← ideleNorm_ideleNormMap (K := maximalRealSubfield E), h, map_one]

/-- **Idele norms of a CM field.** For an idele `y` of a CM field `L`, the idele norm
`N_{L/L⁺}(y)`, extended to `L`, is `y · conj y`. -/
theorem ideleExtension_ideleNormMap_eq_mul_complexConj_smul {L : Type*} [Field L] [NumberField L]
    [IsCMField L] (y : IdeleGroup (𝓞 L) L) :
    ideleExtension (maximalRealSubfield L) L (ideleNormMap (maximalRealSubfield L) L y) =
      y * complexConj L • y :=
  ideleExtension_ideleNormMap_eq_mul_smul (complexConj_ne_one L) y

/-- **The finite part of a CM idele norm.** For an idele `y` of a CM field `L`, the finite part of
the idele norm `N_{L/L⁺}(y)`, extended to `L`, is `y_f · conj y_f`: the Galois group of `L / L⁺` is
`{1, conj}`. -/
theorem _root_.NumberField.IdeleGroup.coe_toFiniteIdele_ideleExtension_ideleNormMap
    {L : Type*} [Field L] [NumberField L] [IsCMField L] (y : IdeleGroup (𝓞 L) L) :
    (IdeleGroup.toFiniteIdele (𝓞 L) L
        (ideleExtension (maximalRealSubfield L) L (ideleNormMap (maximalRealSubfield L) L y)) :
        FiniteAdeleRing (𝓞 L) L) =
      IdeleGroup.toFiniteIdele (𝓞 L) L y *
        star (IdeleGroup.toFiniteIdele (𝓞 L) L y : FiniteAdeleRing (𝓞 L) L) := by
  rw [ideleExtension_ideleNormMap_eq_mul_complexConj_smul, map_mul, toFiniteIdele_smul,
    units_map_finiteAdeleGaloisAction_complexConj, Units.val_mul, Units.coe_star]

/-- The finite part of a norm-one idele of a CM field is a unitary finite adele. -/
theorem toFiniteIdele_mem_unitary_of_mem_normOneIdeles {L : Type*} [Field L] [NumberField L]
    [IsCMField L] {x : IdeleGroup (𝓞 L) L} (hx : x ∈ normOneIdeles (maximalRealSubfield L) L) :
    (IdeleGroup.toFiniteIdele (𝓞 L) L x : FiniteAdeleRing (𝓞 L) L) ∈
      unitary (FiniteAdeleRing (𝓞 L) L) := by
  have h := IdeleGroup.coe_toFiniteIdele_ideleExtension_ideleNormMap x
  rw [mem_normOneIdeles_iff.mp hx, map_one, map_one, Units.val_one] at h
  exact Unitary.mem_iff_self_mul_star.mpr h.symm

/-- The finite part of the conjugate of an idele of a CM field is the conjugate of its finite
part. -/
@[simp]
theorem toFiniteIdele_complexConj_smul {L : Type*} [Field L] [NumberField L] [IsCMField L]
    (x : IdeleGroup (𝓞 L) L) :
    IdeleGroup.toFiniteIdele (𝓞 L) L (complexConj L • x) =
      star (IdeleGroup.toFiniteIdele (𝓞 L) L x) := by
  rw [toFiniteIdele_smul, units_map_finiteAdeleGaloisAction_complexConj]

/-- **The norm of a finite adele of a CM field, read in the field, is `y · star y`.** For a finite
adele `y` of a CM field `L`, the extension to `L` of its norm `N_{L/L⁺}(y)` is `y · star y`. -/
theorem finiteAdeleExtension_finiteAdeleNorm_eq_mul_star {L : Type*} [Field L] [NumberField L]
    [IsCMField L] (y : FiniteAdeleRing (𝓞 L) L) :
    finiteAdeleExtension (𝓞 (maximalRealSubfield L)) (maximalRealSubfield L) (𝓞 L) L
      (finiteAdeleNorm (maximalRealSubfield L) L y) = y * star y := by
  -- `Gal(L / L⁺) = {1, conj}`, and `conj` acts on finite adeles by `star`.
  rw [finiteAdeleExtension_finiteAdeleNorm, Finset.prod_eq_mul 1 (complexConj L)
    (complexConj_ne_one L).symm (fun σ _ hσ ↦ (hσ.1 ((eq_one_or_eq_complexConj σ).resolve_right
      hσ.2)).elim) (by simp) (by simp), ← finiteAdeleConj_apply, finiteAdeleConj_def]
  simp [finiteAdeleEquiv_refl]

/-- **Galois descent for self-adjoint finite ideles.** A finite idele `t` of a CM field `L` with
`star t = t` is the extension of a finite idele of the maximal real subfield `L⁺`. -/
theorem exists_finiteAdeleExtension_eq_of_isSelfAdjoint {L : Type*} [Field L] [NumberField L]
    [IsCMField L] {t : (FiniteAdeleRing (𝓞 L) L)ˣ}
    (ht : IsSelfAdjoint (t : FiniteAdeleRing (𝓞 L) L)) :
    ∃ b : (FiniteAdeleRing (𝓞 (maximalRealSubfield L)) (maximalRealSubfield L))ˣ,
      finiteAdeleExtension (𝓞 (maximalRealSubfield L)) (maximalRealSubfield L) (𝓞 L) L b = t := by
  -- Extended by `1` at the infinite places, `t` is fixed by `Gal(L / L⁺) = {1, conj}`.
  obtain ⟨x, hx⟩ :
      IdeleGroup.ofFiniteIdele (𝓞 L) L t ∈ (ideleExtension (maximalRealSubfield L) L).range := by
    refine (mem_range_ideleExtension_iff _ L).2 fun σ ↦ ?_
    rcases eq_one_or_eq_complexConj σ with rfl | rfl
    · simp
    · have hstar : star t = t := Units.ext ht
      rw [← coe_idele_smul, ← ofFiniteIdele_star, hstar]
  refine ⟨IdeleGroup.toFiniteIdele _ _ x, ?_⟩
  -- Both sides are the finite part of `ideleExtension x = ofFiniteIdele t`.
  simpa using
    congrArg (fun s ↦ (IdeleGroup.toFiniteIdele (𝓞 L) L s : FiniteAdeleRing (𝓞 L) L)) hx

/-- Division by the complex conjugate, as a continuous homomorphism from the ideles of a CM
field to the adelic points of its norm-one torus. -/
noncomputable def ideleDivConj :
    IdeleGroup (𝓞 E) E →ₜ* normOneIdeles (maximalRealSubfield E) E where
  toMonoidHom := (complexConj E).normOneIdeleDivSmul
  continuous_toFun := continuous_induced_rng.2 <|
    (continuous_id.div' (continuous_idele_smul (complexConj E))).congr
      (fun y ↦ ((complexConj E).coe_normOneIdeleDivSmul_apply y).symm)

/-- The image under `ideleDivConj` has underlying idele `y / conj(y)`. -/
@[simp]
theorem coe_ideleDivConj_apply (y : IdeleGroup (𝓞 E) E) :
    (ideleDivConj y : IdeleGroup (𝓞 E) E) = y / (complexConj E • y) :=
  (complexConj E).coe_normOneIdeleDivSmul_apply y

/-- A norm-one idele `x` has `x / conj x = x²`. -/
@[simp]
theorem ideleDivConj_coe_normOneIdeles (x : normOneIdeles (maximalRealSubfield E) E) :
    ideleDivConj (x : IdeleGroup (𝓞 E) E) = x ^ 2 := by
  have h1 : (x : IdeleGroup (𝓞 E) E) * complexConj E • (x : IdeleGroup (𝓞 E) E) = 1 := by
    rw [← ideleExtension_ideleNormMap_eq_mul_complexConj_smul, mem_normOneIdeles_iff.1 x.property,
      map_one]
  apply Subtype.ext
  rw [coe_ideleDivConj_apply, eq_inv_of_mul_eq_one_right h1, div_inv_eq_mul,
    SubmonoidClass.coe_pow, pow_two]

/-- Dividing a finite idele `y` by its conjugate gives the finite idele `y / conj y`, with trivial
infinite component. -/
theorem coe_ideleDivConj_ofFiniteIdele (y : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E y)).val =
      IdeleGroup.ofFiniteIdele (𝓞 E) E (y / star y) := by
  rw [coe_ideleDivConj_apply, ← ofFiniteIdele_star, ← map_div]

/-- Dividing a local idele by its conjugate gives the finite idele obtained by dividing the
embedded local unit by its conjugate, with trivial infinite component. -/
theorem coe_ideleDivConj_ofAdicCompletion (v : HeightOneSpectrum (𝓞 E))
    (u : (v.adicCompletion E)ˣ) :
    (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E v u)).val =
      IdeleGroup.ofFiniteIdele (𝓞 E) E
        (FiniteAdeleRing.unitsOfAdicCompletion E v u /
          star (FiniteAdeleRing.unitsOfAdicCompletion E v u)) := by
  rw [HeightOneSpectrum.ofAdicCompletion_eq_ofFiniteIdele, coe_ideleDivConj_ofFiniteIdele]

/-- Division by the conjugate turns conjugation of an idele into inversion:
`conj x / conj (conj x) = (x / conj x)⁻¹`. -/
@[simp]
theorem _root_.NumberField.IdeleGroup.ideleDivConj_complexConj_smul (x : IdeleGroup (𝓞 E) E) :
    ideleDivConj (complexConj E • x) = (ideleDivConj x)⁻¹ := by
  have hσ : complexConj E * complexConj E = 1 := by ext; simp
  apply Subtype.ext
  rw [coe_ideleDivConj_apply, Subgroup.coe_inv, coe_ideleDivConj_apply, smul_smul, hσ, one_smul,
    inv_div]

/-- On a local integral unit, the quotient by conjugation is represented by an integral
finite idele with trivial infinite component. -/
theorem coe_ideleDivConj_of_integralUnit (v : HeightOneSpectrum (𝓞 E))
    (u : (v.adicCompletionIntegers E).unitGroup) :
    (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E v u.val)).val =
      IdeleGroup.ofFiniteIdele (𝓞 E) E
        ((integralUnitsOfAdicCompletion E v u / star (integralUnitsOfAdicCompletion E v u) :
          integralUnits (𝓞 E) E) : (FiniteAdeleRing (𝓞 E) E)ˣ) := by
  rw [Subgroup.coe_div, coe_star_integralUnits, coe_integralUnitsOfAdicCompletion]
  exact coe_ideleDivConj_ofAdicCompletion v u.val

/-- At a complex place, division by conjugation squares the unit-modulus part of the idele
coordinate. The complex coordinate is oriented by the place's chosen embedding. -/
theorem _root_.NumberField.InfinitePlace.extensionEmbedding_ideleInfiniteCoord_ideleDivConj
    (w : InfinitePlace E) (y : IdeleGroup (𝓞 E) E) :
    extensionEmbedding w (w.ideleInfiniteCoord (ideleDivConj y).val : w.Completion) =
      (extensionEmbedding w (w.ideleInfiniteCoord y : w.Completion) /
        ‖extensionEmbedding w (w.ideleInfiniteCoord y : w.Completion)‖) ^ 2 := by
  rw [coe_ideleDivConj_apply, map_div, Units.val_div_eq_div_val, map_div₀,
    w.extensionEmbedding_ideleInfiniteCoord_complexConj_smul]
  exact RCLike.div_conj_eq_div_norm_sq _

end DivConj

section Hilbert90

-- Hilbert's Theorem 90 for ideles is stated for number fields in `Type`.
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- Every adelic point of the CM norm-one torus is a quotient by complex conjugation. -/
theorem ideleDivConj_surjective : Function.Surjective (ideleDivConj (E := E)) := by
  intro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := (ideleNormMap_eq_one_iff_exists_div_smul (σ := complexConj E)
    (fun τ ↦ by simp [zpowers_complexConj_eq_top]) x).1
      (mem_normOneIdeles_iff.mp hx)
  exact ⟨y, Subtype.ext ((coe_ideleDivConj_apply y).trans hy)⟩

/-- Division by the conjugate is a quotient map onto the adelic points of the norm-one torus: a
continuous surjection from the σ-compact ideles onto a locally compact group is open. -/
theorem isQuotientMap_ideleDivConj : Topology.IsQuotientMap (ideleDivConj (E := E)) :=
  ((ideleDivConj (E := E)).toMonoidHom.isOpenMap_of_sigmaCompact ideleDivConj_surjective
    ideleDivConj.continuous).isQuotientMap ideleDivConj.continuous ideleDivConj_surjective

/-- Pullback along `ideleDivConj` distinguishes continuous characters of the norm-one torus. -/
theorem injective_comp_ideleDivConj {A : Type*} [Monoid A] [TopologicalSpace A] :
    Function.Injective fun χ : normOneIdeles (maximalRealSubfield E) E →ₜ* A ↦
      χ.comp ideleDivConj := by
  intro χ ψ h
  ext x
  obtain ⟨y, rfl⟩ := ideleDivConj_surjective x
  exact DFunLike.congr_fun h y

/-- To obtain the finite part of an adelic point of the norm-one torus, it suffices to divide
a finite idele by its conjugate. -/
theorem exists_finiteIdele_div_conj_eq (x : normOneIdeles (maximalRealSubfield E) E) :
    ∃ y : (FiniteAdeleRing (𝓞 E) E)ˣ,
      y / Units.map (finiteAdeleGaloisAction (maximalRealSubfield E) E (complexConj E) : _ →* _) y =
        IdeleGroup.toFiniteIdele (𝓞 E) E x := by
  obtain ⟨y, rfl⟩ := ideleDivConj_surjective x
  refine ⟨IdeleGroup.toFiniteIdele (𝓞 E) E y, ?_⟩
  rw [coe_ideleDivConj_apply, map_div, toFiniteIdele_smul]

/-- **Hilbert's Theorem 90 for principal ideles.** Every principal norm-one idele of `E` is the
quotient `b / conj b` of a principal idele `b`. -/
theorem exists_ideleDivConj_unitEmbedding_eq (u : normOneIdeles (maximalRealSubfield E) E)
    (hu : u.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) :
    ∃ b : Eˣ, ideleDivConj (IdeleGroup.unitEmbedding (𝓞 E) E b) = u := by
  obtain ⟨a, ha⟩ := hu
  have hinj : Function.Injective
      (IdeleGroup.unitEmbedding (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :=
    Units.map_injective (AdeleRing.algebraMap_injective _ _)
  have hn : Algebra.norm (maximalRealSubfield E) (a : E) = 1 := by
    have h := mem_normOneIdeles_iff.mp u.property
    rw [← ha, ideleNormMap_unitEmbedding, map_eq_one_iff _ hinj] at h
    simpa only [Units.ext_iff, Algebra.coe_normUnits, Units.val_one] using h
  obtain ⟨y, hy⟩ := (TauCeti.exists_smul_div_eq_iff_norm_eq_one (g := complexConj E)
    (by simp [zpowers_complexConj_eq_top])).mpr hn
  refine ⟨y⁻¹, Subtype.ext ?_⟩
  rw [coe_ideleDivConj_apply, smul_unitEmbedding, ← map_div, ← ha, ← hy]
  simp [div_eq_mul_inv, mul_comm]

end Hilbert90

section Norm

variable {E L : Type*} [Field E] [NumberField E] [IsCMField E] [Field L] [NumberField L]
  [IsCMField L] [Algebra E L]

/-- **The relative idele norm commutes with complex conjugation.** For an extension `L / E` of CM
fields, `N_{L/E}(conj x) = conj N_{L/E}(x)` for every idele `x` of `L`. -/
@[simp]
theorem ideleNormMap_complexConj_smul (x : IdeleGroup (𝓞 L) L) :
    ideleNormMap E L (complexConj L • x) = complexConj E • ideleNormMap E L x := by
  apply Units.ext
  rw [coe_idele_smul, coe_ideleNormMap, coe_idele_smul, coe_ideleNormMap, adeleGaloisAction_apply,
    adeleGaloisAction_apply]
  exact adeleNorm_adeleEquiv (complexConj_algebraMap (K := E) L) _

/-- **The idele-class norm commutes with complex conjugation.** For an extension `L / E` of CM
fields, `N_{L/E}(conj c) = conj N_{L/E}(c)` for every idele class `c` of `L`. -/
@[simp]
theorem ideleClassNormMap_complexConj_smul (c : IdeleClassGroup (𝓞 L) L) :
    ideleClassNormMap E L (complexConj L • c) = complexConj E • ideleClassNormMap E L c := by
  induction c using QuotientGroup.induction_on with
  | H x => rw [ideleClass_smul_mk, ideleClassNormMap_mk, ideleClassNormMap_mk,
    ideleNormMap_complexConj_smul, ideleClass_smul_mk]

/-- **The finite adele norm commutes with complex conjugation.** For an extension `L / E` of CM
fields, `N_{L/E}(star a) = star N_{L/E}(a)` for every finite adele `a` of `L`. -/
@[simp]
theorem finiteAdeleNorm_star (a : FiniteAdeleRing (𝓞 L) L) :
    finiteAdeleNorm E L (star a) = star (finiteAdeleNorm E L a) := by
  rw [← finiteAdeleConj_apply, ← finiteAdeleConj_apply, finiteAdeleConj_def, finiteAdeleConj_def]
  exact finiteAdeleNorm_finiteAdeleEquiv (complexConj_algebraMap (K := E) L) a

/-- The finite idele norm commutes with complex conjugation: the units form of
`TauCeti.GlobalNumberFields.finiteAdeleNorm_star`. -/
@[simp]
theorem unitsMap_finiteAdeleNorm_star (t : (FiniteAdeleRing (𝓞 L) L)ˣ) :
    Units.map (finiteAdeleNorm E L) (star t) = star (Units.map (finiteAdeleNorm E L) t) :=
  Units.ext (finiteAdeleNorm_star _)

end Norm

end TauCeti.GlobalNumberFields
