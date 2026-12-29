/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.ReflexField.CMType
public import TauCeti.Geometry.Shimura.ShimuraData.ReflexNorm
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Finite
import Mathlib.Algebra.Algebra.Hom.Rat
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Coordinate
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.ReflexType
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# The reflex norm of a CM torus datum

Let `E` be a finite reduced `ℚ`-algebra, such as a finite product of CM fields, and `Φ` a CM type on
`E`. The CM torus datum `(Res_{E/ℚ} 𝔾ₘ, h_Φ)` has the reflex field `E*` of `Φ`. There are two
homomorphisms of tori `Res_{E*/ℚ} 𝔾ₘ → Res_{E/ℚ} 𝔾ₘ`:

* the reflex norm of the datum, `r_h = N_{E*/ℚ} ∘ Res_{E*/ℚ} μ_h` for `h = h_Φ`;
* the reflex norm of the CM type, which on points in a `ℚ`-algebra `A` is
  `N_Φ(a) = det_{E ⊗ A}(a | V ⊗ A)` for the representation `V` of `E` over `E*` with trace
  `∑_{φ ∈ Φ} φ`.

This file proves that they are equal, for `E` such that every endomorphism of `ℂ` commutes with
complex conjugation on the embeddings of `E` (`TauCeti.CMType.StarCompCommute`), as for a finite
product of CM fields.

In both cases, the component at an embedding `φ` of `E` of the image of `a ∈ E*` is the product of
`ρ(a)` over the embeddings `ρ` of `E*` with `σ⁻¹ ∘ φ ∈ Φ` for an automorphism `σ` of `ℂ` that
extends `ρ`. For `r_h` this is the product formula with the values of the conjugates of `μ_Φ`. For
`N_Φ` it is the product over the reflex type of `Φ`. So the two agree on rational points, and these
are dense in `Res_{E*/ℚ} 𝔾ₘ`.

The statements use the reflex field of the datum. It is equal to `E*` as a subfield of `ℂ`
(`TauCeti.CMType.reflexField_shimuraDatum`), and `N_Φ` is defined over every subfield of `ℂ` that
contains `E*`.

## Main definitions

* `TauCeti.CMType.torusReflexNorm`: the reflex norm of the CM torus datum of `Φ`.

## Main results

* `TauCeti.CMType.characterValue_mapDomain_torusReflexNorm`: the product formula, at an embedding
  of `E`.
* `TauCeti.CMType.multiplicativeGroupPoints_mapDomain_torusReflexNorm`: **the reflex norm of the CM
  torus datum is the reflex norm of the CM type**, on points in every `ℚ`-algebra.
* `TauCeti.CMType.rationalReflexNorm_deligneHom`: the same on rational points.
* `TauCeti.CMType.rationalReflexNorm_deligneHom_of_coe_eq_singleton`: if `Φ = {φ}`, as for an
  imaginary quadratic field, the reflex norm is `φ⁻¹` on rational points.
* `TauCeti.CMType.multiplicativeGroupPoints_finiteIdelicReflexNorm_deligneHom`,
  `TauCeti.CMType.finiteIdelicReflexNorm_deligneHom`: the same on finite ideles, the second for a
  number field `E` and the reflex norm `𝔸_{E*,f}ˣ → 𝔸_{E,f}ˣ` of the CM type.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §12,
  Example 12.4(b), p. 112, and formula (60), p. 114.
* J. S. Milne, *Complex Multiplication*, §1, Proposition 1.26, p. 17, and Example 1.28, p. 18.
-/

public section

open IsDedekindDomain NumberField WithConv TauCeti.Cocharacter
open TauCeti.Algebra TauCeti.Algebra.WeilRestriction TauCeti.Shimura
open scoped LaurentPolynomial TensorProduct TauCeti.PointTopology

namespace TauCeti.CMType

noncomputable section

variable {E : Type} [CommRing E] [Algebra ℚ E] [Module.Finite ℚ E] [IsReduced E] (Φ : CMType E)

/-- The reflex field `E(Res_{E/ℚ} 𝔾ₘ, h_Φ)` of the CM torus datum of `Φ`. -/
local notation "KΦ" => PureDatum.reflexField (shimuraDatum Φ)

-- `E` is étale over `ℚ`, so `Res_{E/ℚ} 𝔾ₘ` is a torus and the reflex norm of `Φ` is defined.
attribute [local instance] algebraEtale_of_isReduced

/-- **The reflex norm of the CM torus datum** `(Res_{E/ℚ} 𝔾ₘ, h_Φ)`, a homomorphism of tori from
`Res_{k/ℚ} 𝔾ₘ` to `Res_{E/ℚ} 𝔾ₘ`, where `k` is the reflex field of the datum. It is given by its map
of coordinate algebras. -/
abbrev torusReflexNorm : WeilRestriction ℚ E E[T;T⁻¹] →ₐc[ℚ] WeilRestriction ℚ KΦ (KΦ)[T;T⁻¹] :=
  Shimura.reflexNorm (multiplicativeGroupTorus ℚ E) Φ.deligneHom

/-- **The product formula for the reflex norm of the CM torus datum.** Let `x` be a point of
`Res_{k/ℚ} 𝔾ₘ` with values in a `ℂ`-algebra and `x_ρ` its component at an embedding `ρ` of the
reflex field `k`. The component of `r_h(x)` at an embedding `φ` of `E` is the product of `x_ρ` over
the `ρ` with `σ⁻¹ ∘ φ ∈ Φ`, where `σ = s ρ` is any automorphism of `ℂ` that extends `ρ`. -/
theorem characterValue_mapDomain_torusReflexNorm [Fintype (KΦ →ₐ[ℚ] ℂ)]
    {s : (KΦ →ₐ[ℚ] ℂ) → (ℂ ≃ₐ[ℚ] ℂ)} (hs : ∀ ρ (a : KΦ), s ρ a = ρ a) (φ : E →+* ℂ)
    [∀ ρ, Decidable (((s ρ).symm : ℂ →+* ℂ).comp φ ∈ Φ)] {A : Type*} [CommRing A] [Algebra ℚ A]
    [Algebra ℂ A] [IsScalarTower ℚ ℂ A]
    (x : WithConv (WeilRestriction ℚ KΦ (KΦ)[T;T⁻¹] →ₐ[ℚ] A)) :
    (multiplicativeGroupCharacter (K := ℚ) φ.toRatAlgHom).characterValue A
        (AlgHom.baseChangePointsMulEquiv (K := ℂ) (BialgHom.mapDomain Φ.torusReflexNorm x)) =
      ∏ ρ, if ((s ρ).symm : ℂ →+* ℂ).comp φ ∈ Φ then
        (multiplicativeGroupCharacter ρ).characterValue A
          (AlgHom.baseChangePointsMulEquiv (K := ℂ) x) else 1 := by
  -- The types of the two sides agree by unfolding: by `PureDatum.ofTorus_G`, the group of the datum
  -- is `Res_{E/ℚ} 𝔾ₘ`, so its coordinate algebra reduces to that of the torus.
  have hμ : CommHopfAlgCat.Hom.hom (PureDatum.cocharacter
      (PureDatum.ofTorus.point (multiplicativeGroupTorus ℚ E) Φ.deligneHom)) = Φ.cocharacter :=
    congrArg CommHopfAlgCat.Hom.hom (Φ.cocharacter_shimuraDatum _)
  have h := baseChangePointsMulEquiv_mapDomain_reflexNorm (multiplicativeGroupTorus ℚ E)
    Φ.deligneHom hs x
  rw [hμ] at h
  rw [h, map_prod]
  exact Finset.prod_congr rfl fun ρ _ ↦
    Φ.characterValue_pointsHom_scalarConjCocharacter_cocharacter (s ρ) φ _

section StarCompCommute

variable [StarCompCommute E]

/-- **The two reflex norms agree on rational points**: `r_h : kˣ → (Res_{E/ℚ} 𝔾ₘ)(ℚ) = Eˣ` is
`N_Φ`. -/
theorem rationalReflexNorm_deligneHom (b : (KΦ)ˣ) :
    rationalReflexNorm (multiplicativeGroupTorus ℚ E) Φ.deligneHom b =
      (basePointsMulEquiv ℚ E E[T;T⁻¹]).symm (MultiplicativeGroup.pointsMulEquiv.symm
        (Units.map (Φ.reflexNorm Φ.reflexField_shimuraDatum.ge) b)) := by
  classical
  rw [rationalReflexNorm_apply, MultiplicativeGroup.pointsMulEquiv_symm_apply,
    MultiplicativeGroup.pointsMulEquiv_symm_apply]
  -- the left side is the rational point of a unit `c` of `E`
  obtain ⟨c, hc⟩ := ((basePointsMulEquiv ℚ E E[T;T⁻¹]).trans
    MultiplicativeGroup.pointsMulEquiv).symm.surjective (BialgHom.mapDomain Φ.torusReflexNorm
      ((basePointsMulEquiv ℚ KΦ (KΦ)[T;T⁻¹]).symm (toConv (laurentEval b))))
  rw [MulEquiv.symm_trans_apply, MultiplicativeGroup.pointsMulEquiv_symm_apply] at hc
  rw [← hc]
  congr 3
  -- compare `c` with `N_Φ(b)` at every embedding `φ` of `E`
  refine Units.ext (eq_of_forall_algHom_apply_eq (k := ℚ) (K := ℂ) fun φ ↦ ?_)
  have hs (ρ : KΦ →ₐ[ℚ] ℂ) := IntermediateField.exists_algEquiv_apply_eq_of_isAlgebraic _ ρ
  choose s hs using hs
  have h := congrArg Units.val (Φ.characterValue_mapDomain_torusReflexNorm hs (φ : E →+* ℂ)
    (AlgHom.mapValue (Algebra.ofId ℚ ℂ)
      ((basePointsMulEquiv ℚ KΦ (KΦ)[T;T⁻¹]).symm (toConv (laurentEval b)))))
  rw [BialgHom.mapDomain_mapValue_apply, ← hc] at h
  simp only [AlgHom.toRingHom_toRatAlgHom,
    AlgHom.characterValue_multiplicativeGroupCharacter_basePointsMulEquiv_symm, Units.coe_map] at h
  have hN := Φ.apply_reflexNorm_eq_finprod_comp_mem_reflexType (φ : E →+* ℂ)
    Φ.reflexField_shimuraDatum.ge (b : KΦ)
  rw [RingHom.coe_coe] at hN
  refine h.trans (Eq.trans ?_ hN.symm)
  rw [Units.coe_prod, ← finprod_comp_equiv (RingHom.equivRatAlgHom (R := KΦ) (S := ℂ)).symm,
    finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun ρ _ ↦ ?_
  have hρ := comp_inclusion_mem_reflexType_iff_symm_comp_mem (τ := (φ : E →+* ℂ))
    Φ.reflexField_shimuraDatum.ge (ρ := (ρ : KΦ →+* ℂ)) (σ := (s ρ).toRingEquiv) (hs ρ)
  -- the inverse of `s ρ` as a ring automorphism and as an algebra automorphism
  have hsymm : ((s ρ).toRingEquiv.symm : ℂ →+* ℂ) = ((s ρ).symm : ℂ →+* ℂ) := by ext; simp
  rw [hsymm] at hρ
  rw [finprod_eq_if]
  simp only [RingHom.equivRatAlgHom_symm_apply]
  split_ifs with h₁ h₂ h₂
  · simp
  · exact absurd (hρ.mpr h₁) h₂
  · exact absurd (hρ.mp h₂) h₁
  · exact Units.val_one

/-- The homomorphism `Res_{k/ℚ} 𝔾ₘ → Res_{E/ℚ} 𝔾ₘ` over `ℚ` that is `N_Φ` on points, given on
coordinate algebras: the point corresponding to the reflex norm of the universal unit. -/
private def reflexNormAlgHom :
    WeilRestriction ℚ E E[T;T⁻¹] →ₐ[ℚ] WeilRestriction ℚ KΦ (KΦ)[T;T⁻¹] :=
  ((multiplicativeGroupPoints ℚ E _).symm (Φ.reflexNormUnits Φ.reflexField_shimuraDatum.ge _
    (multiplicativeGroupPoints ℚ KΦ _ (toConv (.id ℚ _))))).ofConv

omit [StarCompCommute E] in
private theorem multiplicativeGroupPoints_comp_reflexNormAlgHom {A : Type*} [CommRing A]
    [Algebra ℚ A] (x : WeilRestriction ℚ KΦ (KΦ)[T;T⁻¹] →ₐ[ℚ] A) :
    multiplicativeGroupPoints ℚ E A (toConv (x.comp Φ.reflexNormAlgHom)) =
      Φ.reflexNormUnits Φ.reflexField_shimuraDatum.ge A
        (multiplicativeGroupPoints ℚ KΦ A (toConv x)) := by
  have hx := multiplicativeGroupPoints_naturality x
    (toConv (.id ℚ (WeilRestriction ℚ KΦ (KΦ)[T;T⁻¹])))
  rw [ofConv_toConv, AlgHom.comp_id] at hx
  rw [reflexNormAlgHom, multiplicativeGroupPoints_naturality, MulEquiv.apply_symm_apply, hx]
  exact DFunLike.congr_fun (Φ.reflexNormUnits_map Φ.reflexField_shimuraDatum.ge x) _

/-- **The reflex norm of the CM torus datum is the reflex norm of the CM type.** On points in a
`ℚ`-algebra `A`, the homomorphism `r_h : Res_{k/ℚ} 𝔾ₘ → Res_{E/ℚ} 𝔾ₘ` for `h = h_Φ` is
`N_Φ : (k ⊗ A)ˣ → (E ⊗ A)ˣ`, where `k` is the reflex field. -/
theorem multiplicativeGroupPoints_mapDomain_torusReflexNorm {A : Type*} [CommRing A] [Algebra ℚ A]
    (x : WithConv (WeilRestriction ℚ KΦ (KΦ)[T;T⁻¹] →ₐ[ℚ] A)) :
    multiplicativeGroupPoints ℚ E A (BialgHom.mapDomain Φ.torusReflexNorm x) =
      Φ.reflexNormUnits Φ.reflexField_shimuraDatum.ge A (multiplicativeGroupPoints ℚ KΦ A x) := by
  -- The rational points are dense, so it is enough to compare the two homomorphisms on them.
  have key : (Φ.torusReflexNorm : WeilRestriction ℚ E E[T;T⁻¹] →ₐ[ℚ] _) = Φ.reflexNormAlgHom := by
    refine algHom_ext_basePoints fun b ↦ toConv_injective <|
      (multiplicativeGroupPoints ℚ E ℚ).injective ?_
    rw [multiplicativeGroupPoints_comp_reflexNormAlgHom, toConv_ofConv,
      multiplicativeGroupPoints_basePointsMulEquiv_symm]
    have h := Φ.rationalReflexNorm_deligneHom b
    rw [rationalReflexNorm_apply, MultiplicativeGroup.pointsMulEquiv_symm_apply,
      MultiplicativeGroup.pointsMulEquiv_symm_apply, BialgHom.mapDomain_apply] at h
    rw [h, multiplicativeGroupPoints_basePointsMulEquiv_symm]
    ext
    simp
  rw [BialgHom.mapDomain_apply, key]
  exact Φ.multiplicativeGroupPoints_comp_reflexNormAlgHom x.ofConv

/-- **The two reflex norms agree on finite ideles.** For a finite idele `a` of the reflex field `k`,
the finite adelic point `r_h(a)` of `Res_{E/ℚ} 𝔾ₘ` is the unit `N_Φ(a)` of `E ⊗ 𝔸_f`, where `a` is
viewed as a unit of `k ⊗ 𝔸_f`. The finite adelic points of the datum are formed with `ℤ`, and are
compared with those formed with `𝓞 ℚ`. -/
theorem multiplicativeGroupPoints_finiteIdelicReflexNorm_deligneHom
    (a : (FiniteAdeleRing (𝓞 KΦ) KΦ)ˣ) :
    multiplicativeGroupPoints ℚ E (FiniteAdeleRing (𝓞 ℚ) ℚ)
        (AdelicPoints.finiteAdelicPointsExtensionContinuousMulEquiv ℤ ℚ _ (𝓞 ℚ)
          (Shimura.finiteIdelicReflexNorm (multiplicativeGroupTorus ℚ E) Φ.deligneHom a)) =
      Φ.reflexNormUnits Φ.reflexField_shimuraDatum.ge _ (multiplicativeGroupPoints ℚ KΦ _
        ((multiplicativeGroupFiniteAdelicPointsContinuousMulEquiv ℚ KΦ).symm a)) := by
  rw [finiteIdelicReflexNorm_apply]
  -- The equivalence is taken on the points of the group of the datum, and its inverse on those of
  -- the torus. They agree by unfolding (`PureDatum.ofTorus_G`), which `rw` does not see.
  refine (congrArg _ (ContinuousMulEquiv.apply_symm_apply _ _)).trans ?_
  exact Φ.multiplicativeGroupPoints_mapDomain_torusReflexNorm _

end StarCompCommute

section NumberField

variable {F : Type} [Field F] [NumberField F] {Φ : CMType F}

/-- **The reflex norm of a one-element CM type.** If `Φ = {φ}`, as for an imaginary quadratic field,
then `r_h` sends `φ(c)` to `c`, for `c ∈ Fˣ`. -/
theorem rationalReflexNorm_deligneHom_of_coe_eq_singleton {φ : F →+* ℂ}
    (hΦ : (Φ : Set (F →+* ℂ)) = {φ}) {b : (Φ.shimuraDatum.reflexField)ˣ} {c : Fˣ}
    (hb : ((b : Φ.shimuraDatum.reflexField) : ℂ) = φ c) :
    rationalReflexNorm (multiplicativeGroupTorus ℚ F) Φ.deligneHom b =
      (basePointsMulEquiv ℚ F F[T;T⁻¹]).symm (MultiplicativeGroup.pointsMulEquiv.symm c) := by
  have := StarCompCommute.of_coe_eq_singleton hΦ
  have h (k : IntermediateField ℚ ℂ) (hk : k = Φ.reflexField) (a : k) (ha : (a : ℂ) = φ c) :
      Φ.reflexNorm hk.ge a = c := by
    subst hk
    exact reflexNorm_apply_of_coe_eq_singleton hΦ ha
  rw [rationalReflexNorm_deligneHom,
    show Units.map (Φ.reflexNorm Φ.reflexField_shimuraDatum.ge) b = c from
      Units.ext (h _ Φ.reflexField_shimuraDatum b hb)]

variable [StarCompCommute F] (Φ)

/-- **The two reflex norms agree on the finite ideles of a number field.** For a CM type `Φ` on a
number field `F` with reflex field `k`, the reflex norm of the CM torus datum on finite ideles is
the reflex norm `𝔸_{k,f}ˣ → 𝔸_{F,f}ˣ` of `Φ`, after the finite adelic points of the datum, which are
formed with `ℤ`, are compared with those formed with `𝓞 ℚ`. -/
theorem finiteIdelicReflexNorm_deligneHom
    (a : (FiniteAdeleRing (𝓞 Φ.shimuraDatum.reflexField) Φ.shimuraDatum.reflexField)ˣ) :
    multiplicativeGroupFiniteAdelicPointsContinuousMulEquiv ℚ F
        (AdelicPoints.finiteAdelicPointsExtensionContinuousMulEquiv ℤ ℚ _ (𝓞 ℚ)
          (Shimura.finiteIdelicReflexNorm (multiplicativeGroupTorus ℚ F) Φ.deligneHom a)) =
      Φ.finiteIdelicReflexNorm Φ.reflexField_shimuraDatum.ge a := by
  refine Units.ext ?_
  rw [val_multiplicativeGroupFiniteAdelicPointsContinuousMulEquiv_apply,
    Φ.multiplicativeGroupPoints_finiteIdelicReflexNorm_deligneHom,
    coe_finiteIdelicReflexNorm_apply]
  simp

end NumberField

end

end TauCeti.CMType
