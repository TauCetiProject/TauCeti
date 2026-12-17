/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.MovedSpace

/-!
# Moving the frame of a theta functional

When the adelic frame of a hermitian space is multiplied on the right by `g`, its rational
vectors move by `g⁻¹`. Precomposing a theta functional with the Weil operator for `g` therefore
gives a normalized theta functional for the new frame.

For a pair of spaces the operator on their space of maps differs from the pair operator by a
character. This accounts for the inverse character in the change of frame of the theta kernel.
For independently normalized functionals, uniqueness introduces a single phase. Both
normalizations use Haar probability on the quotient by the respective rational vectors.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open MeasureTheory MulOpposite
open scoped NumberField.AdeleRing
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- Moving a frame by `g` transports a theta functional by precomposition with `ω(g)`. -/
theorem isThetaFunctional_comp_dataWeilRep (V : FramedHermitianSpace E s)
    {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : IsThetaFunctional V.rationalVectors (Measure.addHaarMeasure ⊤) θ)
    (g : adelicUnitaryGroup E s) :
    IsThetaFunctional (op g • V).rationalVectors (Measure.addHaarMeasure ⊤)
      (θ ∘L W.dataWeilRep s h₄ h₇ g) := by
  let ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  let ν' : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
      (op g • V).rationalVectors.range) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.addHaarMeasure_self⟩
  have : IsProbabilityMeasure ν' := ⟨Measure.addHaarMeasure_self⟩
  refine hθ.transport (σ := RingHom.id ℂ) (T := W.dataWeilRep s h₄ h₇ g)
    (a := DistribSMul.toAddMonoidHom _ g) (W.isSelfDualLattice_rationalVectors V) ν'
    ?_ ?_ ?_ ?_ ?_ (fun _ ↦ rfl)
  · change Continuous fun x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) ↦ g • x
    exact (continuous_fst.const_smul g).prodMk (continuous_snd.const_smul g)
  · intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨g⁻¹ • x, congrArg QuotientAddGroup.mk (smul_inv_smul g x)⟩
  · -- A rational vector has the same label in both frames.
    intro γ
    refine ⟨γ, ?_⟩
    change V.rationalVectors γ = g • (op g • V).rationalVectors γ
    simp only [FramedHermitianSpace.rationalVectors_eq_frameCoords_symm,
      FramedHermitianSpace.frameCoords_smul_symm_apply, unop_op, smul_inv_smul]
  · rw [← W.dataHeisenbergRep_eq s]
    exact W.dataWeilRep_dataHeisenbergRep h₄ h₇ g
  · rw [innerSL_dataWeilRep, innerSL_vacuum, vacuum_apply_zero]

/-- Precomposing the functional by the operator on the space of maps translates the pair
kernel on the left and removes the character of the translating element. -/
theorem pairTheta_comp_dataWeilRep (a b : normOneAutomorphicCharacters E)
    (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (f : W.spaceOfData (pairSigns s' s))
    (p q : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta a b h₄ h₇
      (θ ∘L W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' p)) f q =
      (pairCharacter s s' a b p : ℂ)⁻¹ * W.pairTheta a b h₄ h₇ θ f (p * q) := by
  rw [pairTheta_mul, pairTheta_apply, pairTheta_apply, pairWeilRep_apply W a b h₄ h₇ p,
    map_smul, smul_eq_mul, inv_mul_cancel_left₀ (Units.ne_zero _)]
  rfl

/-- For any choices of normalized theta functionals, moving both frames translates the kernel
up to the inverse pair character and a phase independent of the characters and the datum. -/
theorem exists_norm_eq_one_pairTheta_of_smul (S : FramedHermitianSpace E s)
    (T : FramedHermitianSpace E s') (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    {θ θ' : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (S.hom T).rationalVectors (Measure.addHaarMeasure ⊤) θ)
    (hθ' : IsThetaFunctional ((op p.1 • S).hom (op p.2 • T)).rationalVectors
      (Measure.addHaarMeasure ⊤) θ') :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a b : normOneAutomorphicCharacters E)
      (f : W.spaceOfData (pairSigns s' s)) (q : adelicUnitaryGroup E s × adelicUnitaryGroup E s'),
      W.pairTheta a b h₄ h₇ θ' f q =
        c * ((pairCharacter s s' a b p : ℂ)⁻¹ * W.pairTheta a b h₄ h₇ θ f (p * q)) := by
  -- The element acting on the space of maps moves both frames at once.
  have h := W.isThetaFunctional_comp_dataWeilRep h₄ h₇ (S.hom T) hθ
    (adelicUnitaryGroup.onHom E s s' p)
  rw [FramedHermitianSpace.smul_onHom_hom] at h
  let V := (op p.1 • S).hom (op p.2 • T)
  let ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      V.rationalVectors.range) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.addHaarMeasure_self⟩
  obtain ⟨c, hc, rfl⟩ := (h.isThetaFunctional_iff_exists_smul
    (W.isSelfDualLattice_rationalVectors V)).mp hθ'
  refine ⟨c, hc, fun a b f q ↦ ?_⟩
  rw [← pairTheta_comp_dataWeilRep, pairTheta_apply, pairTheta_apply,
    _root_.smul_apply, smul_eq_mul]

end TauCeti.WeilData
