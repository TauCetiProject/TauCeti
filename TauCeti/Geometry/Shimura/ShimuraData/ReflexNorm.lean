/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Cocharacter.Norm
public import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding
public import TauCeti.FieldTheory.IsAlgClosed.Automorphism
public import TauCeti.Geometry.Shimura.ShimuraData.Level
public import TauCeti.Geometry.Shimura.ShimuraData.ReflexField.Torus
public import TauCeti.Geometry.Shimura.ShimuraData.SpecialPair
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction

/-!
# The reflex norm of a special torus

Let `T` be a torus over `ℚ` and let `h` be a homomorphism from the Deligne torus to `T_ℝ`. The
cocharacter `μ_h` of `T_ℂ` is defined over the reflex field `E = E(T, h) ⊆ ℂ`, a number field. The
reflex norm is the homomorphism of tori over `ℚ`

`r_h = N_{E/ℚ} ∘ Res_{E/ℚ} μ_h : Res_{E/ℚ} 𝔾ₘ → T`.

Over `ℂ` it is the product `s ↦ ∏ ρ, (ρ μ_h)(s_ρ)` over the embeddings `ρ : E → ℂ`, where `s_ρ` is
the image of `s` under `ρ`. Milne writes this product as a sum.

On adelic points the reflex norm is a continuous homomorphism from the ideles of `E` to `T(𝔸)`, and
on finite adelic points it is a continuous homomorphism from the finite ideles of `E` to `T(𝔸_f)`.
Both carry the principal ideles to rational points of `T`. The reciprocity law at the special points
of a Shimura variety is stated in terms of the homomorphism on finite ideles.

## Main definitions

* `TauCeti.Shimura.reflexNorm`: the reflex norm of `(T, h)`, given on coordinate algebras.
* `TauCeti.Shimura.rationalReflexNorm`: the reflex norm `Eˣ → T(ℚ)`.
* `TauCeti.Shimura.idelicReflexNorm`: the reflex norm on ideles.
* `TauCeti.Shimura.finiteIdelicReflexNorm`: the reflex norm on finite ideles, with values in the
  finite adelic points of the Shimura datum `(T, h)`.
* `TauCeti.Shimura.PureDatum.SpecialPair.reflexNorm`: the reflex norm of a special pair.

## Main results

* `TauCeti.Shimura.eq_reflexNorm_iff`: the reflex norm is the only homomorphism over `ℚ` whose
  restriction to the factor of `Res_{E/ℚ} 𝔾ₘ` over `ℂ` at the inclusion `E ⊆ ℂ` is `μ_h`.
* `TauCeti.Shimura.baseChangePointsMulEquiv_mapDomain_reflexNorm`: the product formula.
* `TauCeti.Shimura.mapDomain_reflexNorm_of_eq_baseChangeCocharacter`: if `μ_h` is defined over `ℚ`,
  the reflex norm is `μ_h ∘ N_{E/ℚ}`.
* `TauCeti.Shimura.idelicReflexNorm_unitEmbedding` and
  `TauCeti.Shimura.finiteIdelicReflexNorm_unitEmbedding`: the reflex norm of a principal idele.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §12, formulas
  (60) and (61), p. 114.
-/

public section

open CategoryTheory IsDedekindDomain NumberField WithConv TauCeti.Cocharacter
open TauCeti.CommHopfAlgCat TauCeti.Algebra TauCeti.Algebra.WeilRestriction
open scoped LaurentPolynomial TensorProduct TauCeti.PointTopology

namespace TauCeti.Shimura

noncomputable section

variable (T : TorusCommHopfAlgCat ℚ)
  (h : baseChange (K := ℝ) T.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)

/-- The reflex field `E(T, h)`. -/
local notation "E" => PureDatum.reflexField (PureDatum.ofTorus T h)

/-- The cocharacter `μ_h`, as a map out of the coordinate algebra of `T_ℂ`. -/
local notation "μ" =>
  CommHopfAlgCat.Hom.hom (PureDatum.cocharacter (PureDatum.ofTorus.point T h))

/-- **The reflex norm** `r_h = N_{E/ℚ} ∘ Res_{E/ℚ} μ_h : Res_{E/ℚ} 𝔾ₘ → T` of a rational torus `T`
and a homomorphism `h` from the Deligne torus to `T_ℝ`, where `E` is the reflex field. It is given
by its map of coordinate algebras. -/
def reflexNorm : T.obj.obj →ₐc[ℚ] WeilRestriction ℚ E (E)[T;T⁻¹] :=
  cocharacterNorm (E).val μ
    (PureDatum.scalarConjCocharacter_hom_cocharacter_ofTorus_eq_self_of_smul_val_eq T h)

/-- The reflex norm is the norm of the cocharacter `μ_h` from the reflex field. -/
theorem reflexNorm_eq_cocharacterNorm :
    reflexNorm T h = cocharacterNorm (H := T.obj.obj) (E).val μ
      (PureDatum.scalarConjCocharacter_hom_cocharacter_ofTorus_eq_self_of_smul_val_eq T h) := (rfl)

/-- The reflex norm restricts to `μ_h` along the cocharacter of `Res_{E/ℚ} 𝔾ₘ` over `ℂ` attached to
the inclusion `E ⊆ ℂ`. -/
@[simp]
theorem multiplicativeGroupCocharacter_comp_map_reflexNorm :
    (multiplicativeGroupCocharacter (E).val).comp
      (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) (reflexNorm T h)) = μ :=
  multiplicativeGroupCocharacter_comp_map_cocharacterNorm ..

/-- **The universal property of the reflex norm.** A homomorphism `r : Res_{E/ℚ} 𝔾ₘ → T` over `ℚ` is
the reflex norm if and only if it restricts to `μ_h` along the cocharacter of `Res_{E/ℚ} 𝔾ₘ` over
`ℂ` attached to the inclusion `E ⊆ ℂ`. -/
theorem eq_reflexNorm_iff {r : T.obj.obj →ₐc[ℚ] WeilRestriction ℚ E (E)[T;T⁻¹]} :
    r = reflexNorm T h ↔ (multiplicativeGroupCocharacter (E).val).comp
      (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) r) = μ :=
  eq_cocharacterNorm_iff ..

/-- **The product formula for the reflex norm.** On a point `x` of `Res_{E/ℚ} 𝔾ₘ` with values in a
`ℂ`-algebra, the reflex norm is `∏ ρ, (ρ μ_h)(x_ρ)`, over the embeddings `ρ : E → ℂ`. Here `x_ρ` is
the value of the character `χ_ρ` at `x`, and `ρ μ_h` is the conjugate of `μ_h` by any automorphism
`s ρ` of `ℂ` that extends `ρ`. -/
theorem baseChangePointsMulEquiv_mapDomain_reflexNorm [Fintype (E →ₐ[ℚ] ℂ)]
    {s : (E →ₐ[ℚ] ℂ) → (ℂ ≃ₐ[ℚ] ℂ)} (hs : ∀ ρ (a : E), s ρ a = ρ a) {A : Type*} [CommRing A]
    [Algebra ℚ A] [Algebra ℂ A] [IsScalarTower ℚ ℂ A]
    (x : WithConv (WeilRestriction ℚ E (E)[T;T⁻¹] →ₐ[ℚ] A)) :
    AlgHom.baseChangePointsMulEquiv (K := ℂ) (BialgHom.mapDomain (reflexNorm T h) x) =
      ∏ ρ, pointsHom (H := ℂ ⊗[ℚ] T.obj.obj) A (BialgHom.scalarConjCocharacter (s ρ) μ)
        ((multiplicativeGroupCharacter ρ).characterValue A
          (AlgHom.baseChangePointsMulEquiv (K := ℂ) x)) :=
  baseChangePointsMulEquiv_mapDomain_cocharacterNorm _ _ _
    (fun ρ ↦ AlgHom.ext fun a ↦ by simpa using hs ρ a) x

/-- **The reflex norm of a cocharacter defined over `ℚ`.** If `μ_h` is the base change of a
cocharacter `l` of `T` over `ℚ`, the reflex norm is `x ↦ l (N_{E/ℚ}(x))`. For `T = 𝔾ₘ` and
`l = (t ↦ t ^ n)` it is `x ↦ N_{E/ℚ}(x) ^ n`, for every integer `n`. -/
theorem mapDomain_reflexNorm_of_eq_baseChangeCocharacter {l : T.obj.obj →ₐc[ℚ] ℚ[T;T⁻¹]}
    (hl : μ = l.baseChangeCocharacter ℂ) {A : Type*} [CommRing A] [Algebra ℚ A]
    (x : WithConv (WeilRestriction ℚ E (E)[T;T⁻¹] →ₐ[ℚ] A)) :
    BialgHom.mapDomain (reflexNorm T h) x =
      pointsHom A l (NormTorus.norm ℚ E A (multiplicativeGroupPoints ℚ E A x)) := by
  rw [← mapDomain_cocharacterNorm_baseChangeCocharacter (L := ℂ) (E).val l]
  congr 2
  rw [eq_cocharacterNorm_iff, multiplicativeGroupCocharacter_comp_map_reflexNorm, hl]

/-- If `μ_h` is trivial, so is the reflex norm. -/
theorem reflexNorm_eq_convOne
    (hμ : μ = (1 : WithConv (ℂ ⊗[ℚ] T.obj.obj →ₐc[ℂ] ℂ[T;T⁻¹])).ofConv) :
    reflexNorm T h = (1 : WithConv (T.obj.obj →ₐc[ℚ] WeilRestriction ℚ E (E)[T;T⁻¹])).ofConv := by
  rw [← cocharacterNorm_trivialCocharacter (L := ℂ) (E).val, eq_cocharacterNorm_iff,
    multiplicativeGroupCocharacter_comp_map_reflexNorm, hμ]

/-! ### Rational points and ideles -/

/-- The reflex norm on rational points, `Eˣ → T(ℚ)`. -/
def rationalReflexNorm : (E)ˣ →* WithConv (T.obj.obj →ₐ[ℚ] ℚ) :=
  unitsPointsHom (reflexNorm T h)

/-- **The reflex norm on ideles**, a continuous homomorphism from the ideles of the reflex field `E`
to `T(𝔸)`. -/
def idelicReflexNorm : IdeleGroup (𝓞 E) E →ₜ* AdelicPoints (𝓞 ℚ) ℚ T.obj.obj :=
  idelePointsHom (reflexNorm T h)

/-- **The reflex norm on finite ideles**, the continuous homomorphism `r_h : 𝔸_{E,f}^× → T(𝔸_f)`
with values in the finite adelic points of the Shimura datum `(T, h)`. These are formed with `ℤ`,
whereas `TauCeti.Algebra.WeilRestriction.finiteIdelePointsHom` has values in the points formed with
the ring of integers `𝓞 ℚ`; the two are identified by
`TauCeti.AdelicPoints.finiteAdelicPointsExtensionContinuousMulEquiv`. -/
-- The coordinate algebra of the group of `ofTorus T h` is `T.obj.obj` by definition (`ofTorus_G`).
-- A cast along that equation would only obstruct computations, so the two are identified by
-- unfolding, here and in the lemmas below.
def finiteIdelicReflexNorm :
    (FiniteAdeleRing (𝓞 E) E)ˣ →ₜ* (PureDatum.ofTorus T h).FiniteAdelicPoints :=
  (AdelicPoints.finiteAdelicPointsExtensionContinuousMulEquiv ℤ ℚ T.obj.obj
    (𝓞 ℚ)).symm.toContinuousMonoidHom.comp (finiteIdelePointsHom (reflexNorm T h))

variable {T h}

/-- On rational points, the reflex norm evaluates `reflexNorm` at the point of `Res_{E/ℚ} 𝔾ₘ`
classifying `b`. -/
theorem rationalReflexNorm_apply (b : (E)ˣ) :
    rationalReflexNorm T h b = BialgHom.mapDomain (reflexNorm T h)
      ((basePointsMulEquiv ℚ E (E)[T;T⁻¹]).symm (MultiplicativeGroup.pointsMulEquiv.symm b)) :=
  unitsPointsHom_apply ..

/-- On ideles, the reflex norm evaluates `reflexNorm` at the adelic point of `Res_{E/ℚ} 𝔾ₘ`
corresponding to `a`. -/
theorem idelicReflexNorm_apply (a : IdeleGroup (𝓞 E) E) :
    idelicReflexNorm T h a = BialgHom.mapDomain (reflexNorm T h)
      ((multiplicativeGroupAdelicPointsContinuousMulEquiv ℚ E).symm a) :=
  idelePointsHom_apply ..

/-- The finite component of the reflex norm of an idele is the reflex norm of its finite component,
followed by the change of the ring of integers from `ℤ` to `𝓞 ℚ`. -/
@[simp]
theorem finiteProjection_idelicReflexNorm (a : IdeleGroup (𝓞 E) E) :
    AdelicPoints.finiteProjection (𝓞 ℚ) ℚ T.obj.obj (idelicReflexNorm T h a) =
      AdelicPoints.finiteAdelicPointsExtensionContinuousMulEquiv ℤ ℚ T.obj.obj (𝓞 ℚ)
        (finiteIdelicReflexNorm T h (IdeleGroup.toFiniteIdele (𝓞 E) E a)) :=
  (finiteProjection_idelePointsHom ..).trans (ContinuousMulEquiv.apply_symm_apply _ _).symm

/-- **The reflex norm of a principal idele is rational.** For `b ∈ Eˣ`, the reflex norm of the
principal idele of `b` is the diagonal image of the rational point `r_h(b) ∈ T(ℚ)`. -/
@[simp]
theorem idelicReflexNorm_unitEmbedding (b : (E)ˣ) :
    idelicReflexNorm T h (IdeleGroup.unitEmbedding (𝓞 E) E b) =
      AdelicPoints.diagonal (𝓞 ℚ) ℚ T.obj.obj (rationalReflexNorm T h b) :=
  idelePointsHom_unitEmbedding ..

/-- On finite ideles, the reflex norm evaluates `reflexNorm` at the finite adelic point of
`Res_{E/ℚ} 𝔾ₘ` corresponding to `a`, followed by the change of the ring of integers from `𝓞 ℚ` to
`ℤ`. -/
theorem finiteIdelicReflexNorm_apply (a : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    finiteIdelicReflexNorm T h a =
      (AdelicPoints.finiteAdelicPointsExtensionContinuousMulEquiv ℤ ℚ T.obj.obj (𝓞 ℚ)).symm
        (BialgHom.mapDomain (reflexNorm T h)
          ((multiplicativeGroupFiniteAdelicPointsContinuousMulEquiv ℚ E).symm a)) :=
  congrArg _ (finiteIdelePointsHom_apply ..)

/-- **The reflex norm of a principal finite idele is rational.** For `b ∈ Eˣ`, the reflex norm of
the principal finite idele of `b` is the diagonal image of the rational point `r_h(b) ∈ T(ℚ)`. -/
@[simp]
theorem finiteIdelicReflexNorm_unitEmbedding (b : (E)ˣ) :
    finiteIdelicReflexNorm T h (FiniteAdeleRing.unitEmbedding (𝓞 E) E b) =
      AdelicPoints.finiteDiagonal ℤ ℚ (PureDatum.ofTorus T h).G.obj.obj
        (rationalReflexNorm T h b) := by
  rw [finiteIdelicReflexNorm_apply, ← finiteIdelePointsHom_apply,
    finiteIdelePointsHom_unitEmbedding]
  -- By `ofTorus_G`, the diagonal of the group of the datum is the diagonal of `T`.
  exact AdelicPoints.finiteAdelicPointsExtensionContinuousMulEquiv_symm_finiteDiagonal _

/-- If the cocharacter `μ_h` is trivial, so is the reflex norm on finite ideles. -/
theorem finiteIdelicReflexNorm_eq_one
    (hμ : μ = (1 : WithConv (ℂ ⊗[ℚ] T.obj.obj →ₐc[ℂ] ℂ[T;T⁻¹])).ofConv) :
    finiteIdelicReflexNorm T h = 1 := by
  ext1 s
  have h₁ : BialgHom.mapDomain (reflexNorm T h)
      ((multiplicativeGroupFiniteAdelicPointsContinuousMulEquiv ℚ E).symm s) = 1 := by
    rw [reflexNorm_eq_convOne T h hμ]
    ext c
    simp
  rw [finiteIdelicReflexNorm_apply, h₁]
  exact map_one (AdelicPoints.finiteAdelicPointsExtensionContinuousMulEquiv ℤ ℚ _ (𝓞 ℚ)).symm

/-- **The reflex norm of a special pair** `(T, h)` of a pure Shimura datum. -/
abbrev PureDatum.SpecialPair.reflexNorm {D : PureDatum} (P : D.SpecialPair) :
    P.torus.obj.obj →ₐc[ℚ] WeilRestriction ℚ P.datum.reflexField P.datum.reflexField[T;T⁻¹] :=
  Shimura.reflexNorm P.torus P.lift

end

end TauCeti.Shimura
