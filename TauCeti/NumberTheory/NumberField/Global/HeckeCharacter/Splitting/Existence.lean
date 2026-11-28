/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Module.Injective
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Circle.Normalize

/-!
# Existence criterion for CM splitting characters

The archimedean phases define a circle-valued character on all ideles. It descends to a
splitting character after a correction that depends only on the class modulo integral finite
units. The correction exists precisely when the phase vanishes on integral-finite ideles
whose idele class is a norm under complex conjugation.

The compatibility criterion is the one used for `New.nonempty_splittingChar` in
`Lib/ClassField/Global/CMSplittingCharacters.lean` of lsernau/grh-lean at `72fead1`.
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped NumberField AdeleGaloisAction

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E]

namespace CMType

/-- The product of the phases of the archimedean coordinates in the given CM type. -/
def idelePhase (Φ : CMType E) : ContinuousMonoidHom (IdeleGroup (𝓞 E) E) Circle :=
  ∏ w : InfinitePlace E,
    let f : C(IdeleGroup (𝓞 E) E, ℂ) :=
      ⟨fun x ↦ Φ.completionEmbedding w (w.ideleInfiniteCoord x),
        (Φ.continuous_completionEmbedding w).comp
          (Units.continuous_val.comp w.continuous_ideleInfiniteCoord)⟩
    let hf (x) : f x ≠ 0 := (map_ne_zero (Φ.completionEmbedding w)).2 (Units.ne_zero _)
    { toFun := f.normalizeToCircle hf
      map_one' := Circle.ext (by
        simp only [ContinuousMap.coe_normalizeToCircle_apply, f, ContinuousMap.coe_mk, map_one,
          Units.val_one, norm_one, Complex.ofReal_one, div_one, Circle.coe_one])
      map_mul' x y := Circle.ext (by
        simp [f, InfinitePlace.coe_ideleInfiniteCoord, mul_div_mul_comm])
      continuous_toFun := (f.normalizeToCircle hf).continuous }

/-- The complex value of the phase is the product of the normalized complex coordinates. -/
@[simp] theorem coe_idelePhase_apply (Φ : CMType E) (x : IdeleGroup (𝓞 E) E) :
    (Φ.idelePhase x : ℂ) = ∏ w : InfinitePlace E,
      Φ.completionEmbedding w (w.ideleInfiniteCoord x) /
        ‖(w.ideleInfiniteCoord x : w.Completion)‖ := by
  let ev : ContinuousMonoidHom (IdeleGroup (𝓞 E) E) Circle →* Circle :=
    { toFun := fun f ↦ f x
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hev (f : ContinuousMonoidHom (IdeleGroup (𝓞 E) E) Circle) : ev f = f x := rfl
  have hprod (F : InfinitePlace E → Circle) :
      ((∏ w, F w : Circle) : ℂ) = ∏ w, (F w : ℂ) := map_prod Circle.coeHom _ _
  rw [← hev, idelePhase, map_prod, hprod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [hev]
  -- Evaluate the bundled character as its underlying normalized continuous map.
  change (ContinuousMap.normalizeToCircle
    ⟨fun y ↦ Φ.completionEmbedding w (w.ideleInfiniteCoord y), _⟩ _ x : ℂ) = _
  simp only [ContinuousMap.coe_normalizeToCircle_apply, ContinuousMap.coe_mk,
    Φ.norm_completionEmbedding]

end CMType

namespace GlobalNumberFields.HeckeCharacter

local notation "G" => IdeleGroup (𝓞 E) E
local notation "Cₑ" => IdeleClassGroup (𝓞 E) E

local notation "U" => ideleCongruenceSubgroup (Modulus.one E)

private theorem mem_integralFinite {x : G} : x ∈ U ↔
    IdeleGroup.toFiniteIdele (𝓞 E) E x ∈ FiniteAdeleRing.integralUnits (𝓞 E) E := by
  simp only [mem_ideleCongruenceSubgroup_one_iff, FiniteAdeleRing.mem_integralUnits_iff,
    HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_toFiniteIdele]

variable [IsCMField E]

/-- The ideles whose class is a product of a class with its complex conjugate. -/
private def classNormPreimage : Subgroup G :=
  let n : Cₑ →* Cₑ :=
    { toFun := fun c ↦ c * (complexConj E • c)
      map_one' := by simp
      map_mul' x y := by
        rw [smul_mul']
        exact mul_mul_mul_comm x y (complexConj E • x) (complexConj E • y) }
  n.range.comap (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 E) E))

private theorem mem_classNormPreimage {x : G} : x ∈ (classNormPreimage : Subgroup G) ↔
    ∃ c : Cₑ, (x : Cₑ) = c * (complexConj E • c) := by
  exact exists_congr fun _ ↦ eq_comm

/-- Correct the phase by a character of the quotient by the integral-finite ideles.
The correction is continuous because it kills that open subgroup. -/
private theorem exists_correctedPhase (Φ : CMType E)
    (h : ∀ x ∈ U, x ∈ (classNormPreimage : Subgroup G) → Φ.idelePhase x = 1) :
    ∃ ψ : ContinuousMonoidHom G Circle,
      (∀ x ∈ (classNormPreimage : Subgroup G), ψ x = 1) ∧
      (∀ x ∈ U, ψ x = Φ.idelePhase x) := by
  let N : Subgroup G := classNormPreimage
  let q := QuotientGroup.mk' U
  let f := q.comp N.subtype
  let g := ((Φ.idelePhase : G →* Circle).comp N.subtype)⁻¹
  have hk : f.rangeRestrict.ker ≤ g.ker := by
    intro x hx
    rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker] at hx
    have hx' : (x : G) ∈ U := (QuotientGroup.eq_one_iff _).1 hx
    simp [g, h _ hx' x.property]
  let χ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨g, hk⟩
  have hχ (x : N) : χ (f.rangeRestrict x) = (Φ.idelePhase x)⁻¹ := by
    simp [χ, g]
  let e₀ := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  let e : UnitAddCircle ≃+ Additive Circle :=
    { toEquiv := e₀.toEquiv.trans Additive.ofMul
      map_add' := by
        intro x y
        apply Additive.toMul.injective
        -- Read the additive law as multiplication of the underlying circle values.
        change e₀ (x + y) = e₀ x * e₀ y
        simp only [e₀, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add] }
  let j : Additive f.range →+ Additive (G ⧸ U) := f.range.subtype.toAdditive
  have hj : Function.Injective j := Subtype.val_injective
  obtain ⟨χ', hχ'⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
    (M := Additive f.range) (N := Additive (G ⧸ U)) j hj
    (e.symm.toAddMonoidHom.comp χ.toAdditive)
  let corr : G →* Circle := (e.toAddMonoidHom.comp χ').toMultiplicative.comp q
  have hu : U ≤ corr.ker := by
    intro x hx
    have hqx : q x = 1 := (QuotientGroup.eq_one_iff _).2 hx
    rw [MonoidHom.mem_ker]
    exact (congrArg (e.toAddMonoidHom.comp χ').toMultiplicative hqx).trans (map_one _)
  let ψ : ContinuousMonoidHom G Circle := Φ.idelePhase *
    ⟨corr, corr.continuous_of_isOpen_ker
      (Subgroup.isOpen_mono hu (isOpen_ideleCongruenceSubgroup _))⟩
  refine ⟨ψ, ?_, fun x hx ↦ by simp [ψ, MonoidHom.mem_ker.mp (hu hx)]⟩
  intro x hx
  have he := DFunLike.congr_fun hχ' (Additive.ofMul (f.rangeRestrict ⟨x, hx⟩))
  have hc : corr x = χ (f.rangeRestrict ⟨x, hx⟩) := by
    exact congrArg Additive.toMul ((congrArg e he).trans (e.apply_symm_apply _))
  simp [ψ, hc, hχ]

/-- A CM type admits a splitting character exactly when its archimedean phase is trivial on
ideles with integral finite part whose idele class is a product `c * conj c`. No root-of-unity
hypotheses are needed for this equivalence; they are used when verifying the phase condition. -/
theorem exists_isSplitting_iff (Φ : CMType E) :
    (∃ υ : HeckeCharacter E, υ.IsSplitting Φ) ↔
      ∀ x : G, IdeleGroup.toFiniteIdele (𝓞 E) E x ∈ FiniteAdeleRing.integralUnits (𝓞 E) E →
        (∃ c : Cₑ, (x : Cₑ) = c * (complexConj E • c)) → Φ.idelePhase x = 1 := by
  constructor
  · rintro ⟨υ, hυ⟩ x hx ⟨c, hc⟩
    apply Circle.ext
    rw [Φ.coe_idelePhase_apply, ← hυ.apply_of_mem_integralUnits x hx, hc, hυ.apply_mul_conj]
    rfl
  · intro h
    obtain ⟨ψ, hnorm, hphase⟩ := exists_correctedPhase Φ fun x hx hy ↦
      h x (mem_integralFinite.mp hx) (mem_classNormPreimage.mp hy)
    have hprincipal : IdeleGroup.principalSubgroup (𝓞 E) E ≤ (ψ : G →* Circle).ker := by
      intro x hx
      exact hnorm x (mem_classNormPreimage.2 ⟨1, by simpa using (QuotientGroup.eq_one_iff _).2 hx⟩)
    let φ := QuotientGroup.lift _ (ψ : G →* Circle) hprincipal
    have hφ : Continuous φ := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr ψ.continuous
    let υ : HeckeCharacter E := ⟨Circle.toUnits.comp φ,
      Units.isEmbedding_val₀.continuous_iff.mpr (continuous_subtypeVal.comp hφ)⟩
    refine ⟨υ, (fun c ↦ Circle.norm_coe (φ c)), ?_, ?_⟩
    · intro c
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
      have hx : x * (complexConj E • x) ∈ (classNormPreimage : Subgroup G) :=
        mem_classNormPreimage.2 ⟨x, by simp [ideleClass_smul_mk]⟩
      have he : ψ x * ψ (complexConj E • x) = 1 := by rw [← map_mul, hnorm _ hx]
      rw [ideleClass_smul_mk]
      calc
        υ (↑(complexConj E • x) : Cₑ) = Circle.toUnits (ψ (complexConj E • x)) := rfl
        _ = (Circle.toUnits (ψ x))⁻¹ := by rw [eq_inv_of_mul_eq_one_right he, map_inv]
        _ = (υ (x : Cₑ))⁻¹ := rfl
    · intro x hx
      rw [← Φ.coe_idelePhase_apply, ← hphase x (mem_integralFinite.mpr hx)]
      rfl

end GlobalNumberFields.HeckeCharacter

end TauCeti
