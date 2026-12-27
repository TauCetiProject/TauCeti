/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.AnalyticPoints.Torus
public import TauCeti.Geometry.Shimura.ShimuraData.ReflexNorm
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.ContinuousExistence
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# The reciprocity law of a torus at finite level

Let `T` be a torus over `ℚ` and `h` a homomorphism from the Deligne torus to `T_ℝ`, with reflex
field `E = E(T, h)` and reflex norm `r_h : 𝔸_{E,f}^× → T(𝔸_f)`. Let `art_E : 𝔸_{E,f}^× → G_E^ab`
be the global Artin map in the geometric normalization
(`TauCeti.ClassFieldTheory.finiteIdeleArtinMap`).

The reflex norm carries principal ideles to `T(ℚ)`, and so it induces a unique continuous
homomorphism

`G_E^ab → T(𝔸_f) / closure(T(ℚ))`, `art_E(s) ↦ r_h(s)`.

The closure appears because the kernel of `art_E` is contained in the closure of the principal
finite ideles `Eˣ`, but not in `Eˣ` itself as soon as `E` has infinitely many units. Only the
containment is used here. It is strict if `E` has a real place: the kernel is then the closure of
the totally positive elements of `Eˣ`. For `E = ℚ`, the finite idele `-1` maps to complex
conjugation.

If `K` is an open subgroup of `T(𝔸_f)`, then `closure(T(ℚ))` acts trivially on
`Sh_K(T, h) = T(ℚ)\T(𝔸_f)/K`. Therefore `G_E^ab` acts on this set by

`art_E(s) · [x, a]_K = [x, r_h(s) a]_K`,

and the action factors through a finite quotient of `G_E^ab`. In particular `[x, r_h(s) a]_K`
depends only on `art_E(s)` and not on the finite idele `s`.

## Main definitions

* `TauCeti.Shimura.adelicReflexNorm`: the reflex norm on finite ideles, with values in the finite
  adelic points of the Shimura datum `(T, h)`.
* `TauCeti.Shimura.torusReciprocity`: the homomorphism `G_E^ab → T(𝔸_f) / closure(T(ℚ))`.
* `TauCeti.Shimura.torusGaloisAction`: the action of `G_E^ab` on `Sh_K(T, h)` for open `K`.

## Main results

* `TauCeti.Shimura.reciprocity_finite_action`: there is exactly one action of `G_E^ab` on
  `Sh_K(T, h)` in which `art_E(s)` acts by `r_h(s)`, and an open subgroup acts trivially.
* `TauCeti.Shimura.torusGaloisAction_absoluteGlobalArtinMap_mk`: the action in terms of full ideles.
* `TauCeti.Shimura.finite_range_torusGaloisAction`: the action factors through a finite group.
* `TauCeti.Shimura.levelMap_torusGaloisAction`,
  `TauCeti.Shimura.rightTranslation_torusGaloisAction`: the action commutes with change of level and
  with right translation by `T(𝔸_f)`.

## References

* J. S. Milne, *Descent for Shimura varieties*, Michigan Math. J. 46 (1999), §2.
* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §12, pp. 114–115.
-/

public section

open CategoryTheory IsDedekindDomain NumberField TauCeti.ClassFieldTheory
open scoped LaurentPolynomial TensorProduct TauCeti.PointTopology

namespace TauCeti.Shimura

noncomputable section

variable (T : TorusCommHopfAlgCat ℚ)
  (h : CommHopfAlgCat.baseChange (K := ℝ) T.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)

/-- The reflex field `E(T, h)`. -/
local notation "E" => PureDatum.reflexField (PureDatum.ofTorus T h)

/-! ### The reflex norm with values in the finite adelic points of the datum -/

/-- **The reflex norm on finite ideles**, `r_h : 𝔸_{E,f}^× → T(𝔸_f)`, with values in the finite
adelic points of the Shimura datum `(T, h)`. It is `TauCeti.Shimura.finiteIdelicReflexNorm`, whose
finite adeles are formed with the ring of integers `𝓞 ℚ` instead of `ℤ`. -/
def adelicReflexNorm :
    (FiniteAdeleRing (𝓞 E) E)ˣ →ₜ* (PureDatum.ofTorus T h).FiniteAdelicPoints :=
  (AdelicPoints.finiteAdelicPointsEquiv ℤ ℚ T.obj.obj (𝓞 ℚ)
    Rat.algebraMap_int_ringOfIntegers_bijective.surjective).symm.toContinuousMonoidHom.comp
    (finiteIdelicReflexNorm T h)

variable {T h} in
/-- The two versions of the reflex norm on finite ideles correspond under the change of the ring of
integers `ℤ → 𝓞 ℚ`. -/
theorem finiteAdelicPointsEquiv_adelicReflexNorm (s : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    AdelicPoints.finiteAdelicPointsEquiv ℤ ℚ T.obj.obj (𝓞 ℚ)
      Rat.algebraMap_int_ringOfIntegers_bijective.surjective (adelicReflexNorm T h s) =
      finiteIdelicReflexNorm T h s :=
  ContinuousMulEquiv.apply_symm_apply _ _

variable {T h} in
/-- The reflex norm of a principal finite idele is rational: `r_h` maps `Eˣ` to `T(ℚ)`. -/
@[simp]
theorem adelicReflexNorm_unitEmbedding (b : (E)ˣ) :
    adelicReflexNorm T h (FiniteAdeleRing.unitEmbedding (𝓞 E) E b) =
      AdelicPoints.finiteDiagonal ℤ ℚ (PureDatum.ofTorus T h).G.obj.obj
        (rationalReflexNorm T h b) := by
  apply (AdelicPoints.finiteAdelicPointsEquiv ℤ ℚ T.obj.obj (𝓞 ℚ)
    Rat.algebraMap_int_ringOfIntegers_bijective.surjective).injective
  rw [finiteAdelicPointsEquiv_adelicReflexNorm, finiteIdelicReflexNorm_unitEmbedding]
  exact (AdelicPoints.finiteAdelicPointsEquiv_finiteDiagonal _ _).symm

/-- If the cocharacter `μ_h` is trivial, so is the reflex norm on finite ideles. -/
theorem adelicReflexNorm_eq_one
    (hμ : (PureDatum.cocharacter (PureDatum.ofTorus.point T h)).hom =
      (1 : WithConv (ℂ ⊗[ℚ] T.obj.obj →ₐc[ℂ] ℂ[T;T⁻¹])).ofConv) :
    adelicReflexNorm T h = 1 := by
  ext1 s
  apply (AdelicPoints.finiteAdelicPointsEquiv ℤ ℚ T.obj.obj (𝓞 ℚ)
    Rat.algebraMap_int_ringOfIntegers_bijective.surjective).injective
  rw [finiteAdelicPointsEquiv_adelicReflexNorm, finiteIdelicReflexNorm_apply,
    reflexNorm_eq_convOne T h hμ]
  refine .trans ?_ (map_one _).symm
  ext c
  simp

/-! ### The reciprocity homomorphism -/

/-- **The reciprocity homomorphism of `(T, h)`**, the continuous homomorphism
`G_E^ab → T(𝔸_f) / closure(T(ℚ))` that maps `art_E(s)` to the class of `r_h(s)`. -/
def torusReciprocity : Field.absoluteGaloisGroupAbelianization E →ₜ*
    (PureDatum.ofTorus T h).FiniteAdelicPoints ⧸ (PureDatum.ofTorus T h).rationalClosure :=
  ((QuotientTopGroup.mk _).comp (adelicReflexNorm T h)).finiteIdeleArtinLift fun b ↦
    (QuotientGroup.eq_one_iff _).2 <| Subgroup.le_topologicalClosure _
      ⟨rationalReflexNorm T h b, (adelicReflexNorm_unitEmbedding b).symm⟩

variable {T h}

/-- The reciprocity homomorphism maps `art_E(s)` to the class of `r_h(s)`. -/
@[simp]
theorem torusReciprocity_finiteIdeleArtinMap (s : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    torusReciprocity T h (finiteIdeleArtinMap E s) = (adelicReflexNorm T h s : _ ⧸ _) :=
  ContinuousMonoidHom.finiteIdeleArtinLift_finiteIdeleArtinMap _ _ s

/-- **The reciprocity homomorphism on full ideles.** The absolute global Artin map is in the
arithmetic normalization, hence the inverse. The infinite components of `y` do not contribute. -/
@[simp]
theorem torusReciprocity_absoluteGlobalArtinMap (y : IdeleGroup (𝓞 E) E) :
    torusReciprocity T h (absoluteGlobalArtinMap E y) =
      ((adelicReflexNorm T h (IdeleGroup.toFiniteIdele (𝓞 E) E y))⁻¹ : _ ⧸ _) :=
  ContinuousMonoidHom.finiteIdeleArtinLift_absoluteGlobalArtinMap _ _ y

/-- Finite ideles with the same Artin symbol have reflex norms that agree modulo the closure of
`T(ℚ)`. -/
theorem adelicReflexNorm_inv_mul_mem_rationalClosure {s t : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (hst : finiteIdeleArtinMap E s = finiteIdeleArtinMap E t) :
    (adelicReflexNorm T h s)⁻¹ * adelicReflexNorm T h t ∈
      (PureDatum.ofTorus T h).rationalClosure := by
  rw [← QuotientGroup.eq, ← torusReciprocity_finiteIdeleArtinMap,
    ← torusReciprocity_finiteIdeleArtinMap, hst]

/-! ### The action at finite level -/

variable {K K' : Subgroup (PureDatum.ofTorus T h).FiniteAdelicPoints}

/-- **The reciprocity action at level `K`.** For an open subgroup `K` of `T(𝔸_f)`, the group
`G_E^ab` acts on `Sh_K(T, h)`. The element `art_E(s)` acts by `[x, a]_K ↦ [x, r_h(s) a]_K`. -/
def torusGaloisAction (hK : IsOpen (K : Set (PureDatum.ofTorus T h).FiniteAdelicPoints)) :
    Field.absoluteGaloisGroupAbelianization E →*
      Equiv.Perm (AnalyticPoints (PureDatum.ofTorus T h) K) :=
  (QuotientGroup.lift _ (AnalyticPoints.translationHom K)
    (AnalyticPoints.rationalClosure_le_ker_translationHom hK)).comp
    (torusReciprocity T h).toMonoidHom

variable (hK : IsOpen (K : Set (PureDatum.ofTorus T h).FiniteAdelicPoints))

/-- The element `art_E(s)` sends `[x, a]_K` to `[x, r_h(s) a]_K`. -/
@[simp]
theorem torusGaloisAction_finiteIdeleArtinMap_mk (s : (FiniteAdeleRing (𝓞 E) E)ˣ)
    (x : (PureDatum.ofTorus T h).Point) (a : (PureDatum.ofTorus T h).FiniteAdelicPoints) :
    torusGaloisAction hK (finiteIdeleArtinMap E s) (.mk K x a) =
      .mk K x (adelicReflexNorm T h s * a) := by
  simp [torusGaloisAction, mul_comm a]

/-- **The reciprocity action on full ideles.** The absolute global Artin symbol of `y` sends
`[x, a]_K` to `[x, r_h(y_f)⁻¹ a]_K`, where `y_f` is the finite part of `y`. The inverse appears
because the absolute global Artin map is in the arithmetic normalization. -/
@[simp]
theorem torusGaloisAction_absoluteGlobalArtinMap_mk (y : IdeleGroup (𝓞 E) E)
    (x : (PureDatum.ofTorus T h).Point) (a : (PureDatum.ofTorus T h).FiniteAdelicPoints) :
    torusGaloisAction hK (absoluteGlobalArtinMap E y) (.mk K x a) =
      .mk K x ((adelicReflexNorm T h (IdeleGroup.toFiniteIdele (𝓞 E) E y))⁻¹ * a) := by
  simp [torusGaloisAction, mul_comm a]

/-- An open subgroup of `G_E^ab` acts trivially on `Sh_K(T, h)`. -/
theorem isOpen_ker_torusGaloisAction :
    IsOpen ((torusGaloisAction hK).ker : Set (Field.absoluteGaloisGroupAbelianization E)) := by
  rw [torusGaloisAction, ← MonoidHom.comap_ker, QuotientGroup.ker_lift]
  exact (QuotientGroup.isOpenMap_coe _
    (AnalyticPoints.isOpen_ker_translationHom hK)).preimage (torusReciprocity T h).continuous_toFun

include hK in
/-- **Finite-level reciprocity.** For an open subgroup `K` of `T(𝔸_f)`, there is exactly one action
of `G_E^ab` on `Sh_K(T, h) = T(ℚ)\T(𝔸_f)/K` such that an open subgroup acts trivially and
`art_E(s) · [x, a]_K = [x, r_h(s) a]_K` for all finite ideles `s` of `E`. -/
theorem reciprocity_finite_action :
    ∃! φ : Field.absoluteGaloisGroupAbelianization E →*
        Equiv.Perm (AnalyticPoints (PureDatum.ofTorus T h) K),
      IsOpen (φ.ker : Set (Field.absoluteGaloisGroupAbelianization E)) ∧
        ∀ s x a, φ (finiteIdeleArtinMap E s) (.mk K x a) =
          .mk K x (adelicReflexNorm T h s * a) := by
  refine ⟨torusGaloisAction hK, ⟨isOpen_ker_torusGaloisAction hK,
    torusGaloisAction_finiteIdeleArtinMap_mk hK⟩, fun φ hφ ↦ MonoidHom.ext <|
      (surjective_finiteIdeleArtinMap E).forall.2 fun s ↦ Equiv.ext fun x ↦ ?_⟩
  cases x
  simp [hφ.2]

/-- If the cocharacter `μ_h` is trivial, then `G_E^ab` acts trivially on `Sh_K(T, h)`. -/
theorem torusGaloisAction_eq_one
    (hμ : (PureDatum.cocharacter (PureDatum.ofTorus.point T h)).hom =
      (1 : WithConv (ℂ ⊗[ℚ] T.obj.obj →ₐc[ℂ] ℂ[T;T⁻¹])).ofConv) :
    torusGaloisAction hK = 1 := by
  refine MonoidHom.ext <| (surjective_finiteIdeleArtinMap E).forall.2 fun s ↦ Equiv.ext fun z ↦ ?_
  cases z
  simp [adelicReflexNorm_eq_one T h hμ]

/-- The reciprocity action at level `K` factors through a finite quotient of `G_E^ab`. -/
theorem finite_range_torusGaloisAction : Finite (torusGaloisAction hK).range := by
  have := Subgroup.quotient_finite_of_isOpen _ (isOpen_ker_torusGaloisAction hK)
  exact .of_equiv _ (QuotientGroup.quotientKerEquivRange _).toEquiv

/-- The permutation of `Sh_K(T, h)` given by `σ` is locally constant in `σ`. -/
theorem isLocallyConstant_torusGaloisAction : IsLocallyConstant (torusGaloisAction hK) :=
  (torusGaloisAction hK).isLocallyConstant_of_isOpen_ker (isOpen_ker_torusGaloisAction hK)

/-- The reciprocity action commutes with change of level. -/
theorem levelMap_torusGaloisAction
    (hK' : IsOpen (K' : Set (PureDatum.ofTorus T h).FiniteAdelicPoints)) (hKK' : K' ≤ K)
    (σ : Field.absoluteGaloisGroupAbelianization E)
    (z : AnalyticPoints (PureDatum.ofTorus T h) K') :
    AnalyticPoints.levelMap hKK' (torusGaloisAction hK' σ z) =
      torusGaloisAction hK σ (AnalyticPoints.levelMap hKK' z) := by
  obtain ⟨s, rfl⟩ := surjective_finiteIdeleArtinMap E σ
  cases z
  simp

/-- The reciprocity action commutes with right translation by `T(𝔸_f)`. -/
theorem rightTranslation_torusGaloisAction
    (hK' : IsOpen (K' : Set (PureDatum.ofTorus T h).FiniteAdelicPoints))
    {g : (PureDatum.ofTorus T h).FiniteAdelicPoints} (hg : ∀ k ∈ K, g⁻¹ * k * g ∈ K')
    (σ : Field.absoluteGaloisGroupAbelianization E)
    (z : AnalyticPoints (PureDatum.ofTorus T h) K) :
    AnalyticPoints.rightTranslation g hg (torusGaloisAction hK σ z) =
      torusGaloisAction hK' σ (AnalyticPoints.rightTranslation g hg z) := by
  obtain ⟨s, rfl⟩ := surjective_finiteIdeleArtinMap E σ
  cases z
  simp [mul_assoc]

end

end TauCeti.Shimura
