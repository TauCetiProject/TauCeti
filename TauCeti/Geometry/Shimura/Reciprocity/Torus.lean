/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.AnalyticPoints.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.ReflexNorm
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.ContinuousExistence
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.Translation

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

* `TauCeti.Shimura.torusReciprocity`: the homomorphism `G_E^ab → T(𝔸_f) / closure(T(ℚ))`.
* `TauCeti.Shimura.torusGaloisAction`: the action of `G_E^ab` on `Sh_K(T, h)` for open `K`.

## Main results

* `TauCeti.Shimura.reciprocity_finite_action`: there is exactly one action of `G_E^ab` on
  `Sh_K(T, h)` in which `art_E(s)` acts by `r_h(s)`, and an open subgroup acts trivially.
* `TauCeti.Shimura.torusGaloisAction_eq_translationHom`: `σ` acts as the translation by any
  representative of its image under the reciprocity homomorphism.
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

open AdelicPoints (LocallySymmetricSpace)

noncomputable section

variable (T : TorusCommHopfAlgCat ℚ)
  (h : CommHopfAlgCat.baseChange (K := ℝ) T.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)

/-- The reflex field `E(T, h)`. -/
local notation "E" => PureDatum.reflexField (PureDatum.ofTorus T h)

/-! ### The reciprocity homomorphism -/

/-- **The reciprocity homomorphism of `(T, h)`**, the continuous homomorphism
`G_E^ab → T(𝔸_f) / closure(T(ℚ))` that maps `art_E(s)` to the class of `r_h(s)`. -/
def torusReciprocity : Field.absoluteGaloisGroupAbelianization E →ₜ*
    (PureDatum.ofTorus T h).FiniteAdelicPoints ⧸ (PureDatum.ofTorus T h).rationalClosure :=
  ((QuotientTopGroup.mk _).comp (finiteIdelicReflexNorm T h)).finiteIdeleArtinLift fun b ↦
    (QuotientGroup.eq_one_iff _).2 <| Subgroup.le_topologicalClosure _
      ⟨rationalReflexNorm T h b, (finiteIdelicReflexNorm_unitEmbedding b).symm⟩

variable {T h}

/-- The reciprocity homomorphism maps `art_E(s)` to the class of `r_h(s)`. -/
@[simp]
theorem torusReciprocity_finiteIdeleArtinMap (s : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    torusReciprocity T h (finiteIdeleArtinMap E s) = (finiteIdelicReflexNorm T h s : _ ⧸ _) :=
  ContinuousMonoidHom.finiteIdeleArtinLift_finiteIdeleArtinMap _ _ s

/-- **The reciprocity homomorphism on full ideles.** The absolute global Artin map is in the
arithmetic normalization, hence the inverse. The infinite components of `y` do not contribute. -/
@[simp]
theorem torusReciprocity_absoluteGlobalArtinMap (y : IdeleGroup (𝓞 E) E) :
    torusReciprocity T h (absoluteGlobalArtinMap E y) =
      ((finiteIdelicReflexNorm T h (IdeleGroup.toFiniteIdele (𝓞 E) E y))⁻¹ : _ ⧸ _) :=
  ContinuousMonoidHom.finiteIdeleArtinLift_absoluteGlobalArtinMap _ _ y

/-- Finite ideles with the same Artin symbol have reflex norms that agree modulo the closure of
`T(ℚ)`. -/
theorem finiteIdelicReflexNorm_inv_mul_mem_rationalClosure {s t : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (hst : finiteIdeleArtinMap E s = finiteIdeleArtinMap E t) :
    (finiteIdelicReflexNorm T h s)⁻¹ * finiteIdelicReflexNorm T h t ∈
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
  (QuotientGroup.lift _ (LocallySymmetricSpace.translationHom _ K)
    (LocallySymmetricSpace.topologicalClosure_range_finiteDiagonal_le_ker_translationHom _ hK)).comp
    (torusReciprocity T h).toMonoidHom

variable (hK : IsOpen (K : Set (PureDatum.ofTorus T h).FiniteAdelicPoints))

/-- **The reciprocity action through the reciprocity homomorphism.** If `g ∈ T(𝔸_f)` represents the
image of `σ` under `G_E^ab → T(𝔸_f) / closure(T(ℚ))`, then `σ` acts on `Sh_K(T, h)` as the
translation by `g`. -/
theorem torusGaloisAction_eq_translationHom {σ : Field.absoluteGaloisGroupAbelianization E}
    {g : (PureDatum.ofTorus T h).FiniteAdelicPoints}
    (hg : torusReciprocity T h σ = (g : _ ⧸ _)) :
    torusGaloisAction hK σ = LocallySymmetricSpace.translationHom _ K g := by
  simp [torusGaloisAction, hg]

/-- The element `art_E(s)` sends `[x, a]_K` to `[x, r_h(s) a]_K`. -/
@[simp]
theorem torusGaloisAction_finiteIdeleArtinMap_mk (s : (FiniteAdeleRing (𝓞 E) E)ˣ)
    (x : (PureDatum.ofTorus T h).Point) (a : (PureDatum.ofTorus T h).FiniteAdelicPoints) :
    torusGaloisAction hK (finiteIdeleArtinMap E s) (.mk K x a) =
      .mk K x (finiteIdelicReflexNorm T h s * a) := by
  simp [torusGaloisAction, mul_comm a]

/-- **The reciprocity action on full ideles.** The absolute global Artin symbol of `y` sends
`[x, a]_K` to `[x, r_h(y_f)⁻¹ a]_K`, where `y_f` is the finite part of `y`. The inverse appears
because the absolute global Artin map is in the arithmetic normalization. -/
@[simp]
theorem torusGaloisAction_absoluteGlobalArtinMap_mk (y : IdeleGroup (𝓞 E) E)
    (x : (PureDatum.ofTorus T h).Point) (a : (PureDatum.ofTorus T h).FiniteAdelicPoints) :
    torusGaloisAction hK (absoluteGlobalArtinMap E y) (.mk K x a) =
      .mk K x ((finiteIdelicReflexNorm T h (IdeleGroup.toFiniteIdele (𝓞 E) E y))⁻¹ * a) := by
  simp [torusGaloisAction, mul_comm a]

/-- An open subgroup of `G_E^ab` acts trivially on `Sh_K(T, h)`. -/
theorem isOpen_ker_torusGaloisAction :
    IsOpen ((torusGaloisAction hK).ker : Set (Field.absoluteGaloisGroupAbelianization E)) := by
  rw [torusGaloisAction, ← MonoidHom.comap_ker, QuotientGroup.ker_lift]
  exact (QuotientGroup.isOpenMap_coe _
    (LocallySymmetricSpace.isOpen_ker_translationHom _ hK)).preimage
      (torusReciprocity T h).continuous_toFun

include hK in
/-- **Finite-level reciprocity.** For an open subgroup `K` of `T(𝔸_f)`, there is exactly one action
of `G_E^ab` on `Sh_K(T, h) = T(ℚ)\T(𝔸_f)/K` such that an open subgroup acts trivially and
`art_E(s) · [x, a]_K = [x, r_h(s) a]_K` for all finite ideles `s` of `E`. -/
theorem reciprocity_finite_action :
    ∃! φ : Field.absoluteGaloisGroupAbelianization E →*
        Equiv.Perm (AnalyticPoints (PureDatum.ofTorus T h) K),
      IsOpen (φ.ker : Set (Field.absoluteGaloisGroupAbelianization E)) ∧
        ∀ s x a, φ (finiteIdeleArtinMap E s) (.mk K x a) =
          .mk K x (finiteIdelicReflexNorm T h s * a) := by
  refine ⟨torusGaloisAction hK, ⟨isOpen_ker_torusGaloisAction hK,
    torusGaloisAction_finiteIdeleArtinMap_mk hK⟩, fun φ hφ ↦ MonoidHom.ext <|
      (surjective_finiteIdeleArtinMap E).forall.2 fun s ↦ Equiv.ext fun x ↦ ?_⟩
  cases x using LocallySymmetricSpace.ind
  simp [hφ.2]

/-- If the cocharacter `μ_h` is trivial, then `G_E^ab` acts trivially on `Sh_K(T, h)`. -/
theorem torusGaloisAction_eq_one
    (hμ : (PureDatum.cocharacter (PureDatum.ofTorus.point T h)).hom =
      (1 : WithConv (ℂ ⊗[ℚ] T.obj.obj →ₐc[ℂ] ℂ[T;T⁻¹])).ofConv) :
    torusGaloisAction hK = 1 := by
  refine MonoidHom.ext <| (surjective_finiteIdeleArtinMap E).forall.2 fun s ↦ Equiv.ext fun z ↦ ?_
  cases z using LocallySymmetricSpace.ind
  simp [finiteIdelicReflexNorm_eq_one hμ]

/-- The reciprocity action at level `K` factors through a finite quotient of `G_E^ab`. -/
theorem finite_range_torusGaloisAction : Finite (torusGaloisAction hK).range :=
  ((torusGaloisAction hK).finite_range_of_isOpen_ker (isOpen_ker_torusGaloisAction hK)).to_subtype

/-- The permutation of `Sh_K(T, h)` given by `σ` is locally constant in `σ`. -/
theorem isLocallyConstant_torusGaloisAction : IsLocallyConstant (torusGaloisAction hK) :=
  (torusGaloisAction hK).isLocallyConstant_of_isOpen_ker (isOpen_ker_torusGaloisAction hK)

/-- The reciprocity action commutes with change of level. -/
theorem levelMap_torusGaloisAction
    (hK' : IsOpen (K' : Set (PureDatum.ofTorus T h).FiniteAdelicPoints)) (hKK' : K' ≤ K)
    (σ : Field.absoluteGaloisGroupAbelianization E)
    (z : AnalyticPoints (PureDatum.ofTorus T h) K') :
    LocallySymmetricSpace.levelMap hKK' (torusGaloisAction hK' σ z) =
      torusGaloisAction hK σ (LocallySymmetricSpace.levelMap hKK' z) := by
  obtain ⟨s, rfl⟩ := surjective_finiteIdeleArtinMap E σ
  cases z using LocallySymmetricSpace.ind
  simp

/-- The reciprocity action commutes with right translation by `T(𝔸_f)`. -/
theorem rightTranslation_torusGaloisAction
    (hK' : IsOpen (K' : Set (PureDatum.ofTorus T h).FiniteAdelicPoints))
    {g : (PureDatum.ofTorus T h).FiniteAdelicPoints} (hg : ∀ k ∈ K, g⁻¹ * k * g ∈ K')
    (σ : Field.absoluteGaloisGroupAbelianization E)
    (z : AnalyticPoints (PureDatum.ofTorus T h) K) :
    LocallySymmetricSpace.rightTranslation g hg (torusGaloisAction hK σ z) =
      torusGaloisAction hK' σ (LocallySymmetricSpace.rightTranslation g hg z) := by
  obtain ⟨s, rfl⟩ := surjective_finiteIdeleArtinMap E σ
  cases z using LocallySymmetricSpace.ind
  simp [mul_assoc]

end

end TauCeti.Shimura
