/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ConjFreeModulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.PointMass
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
import TauCeti.LinearAlgebra.Matrix.Diagonal
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Invariance

/-!
# The Weil representation and theta kernel of a pair, and data modulo an ideal

Let `E` be a CM field with a CM type `Φ` and Weil data `W`, containing a primitive fourth and a
primitive seventh root of unity, `s`, `s′` sign vectors on `n`, `n′`, and `a`, `b` automorphic
characters of `U(1)` (`TauCeti.GlobalNumberFields.HeckeCharacter.normOneAutomorphicCharacters`).
The pair `G(s) × G(s′)` acts on `n′ × n` matrices by `x ↦ h x g⁻¹`
(`TauCeti.adelicUnitaryGroup.onHom`), which preserves the form of signs `(i, j) ↦ s′_i s_j`. The
**Weil representation of the pair** on the space of data of these signs is

`ω_{a,b}(g, h) = a(det h) · b(det g)⁻¹ · ω(x ↦ h x g⁻¹)`,

with `ω` the adelic Weil representation (`TauCeti.WeilData.dataWeilRep`) and `det g` the norm-one
idele with components `det g_∞` and `det g_f`. For a linear form `θ` on the space of data, the
**theta kernel** is `θ_{a,b}(f; g, h) = θ(ω_{a,b}(g, h) f)`.

The linear form `θ` is a parameter. In use it is a theta functional of the space of maps
`Hom(S, T)` (`TauCeti.FramedHermitianSpace.hom`), that is, a form with
`TauCeti.ReproducingModel.IsThetaFunctional (S.hom T).rationalVectors ν θ`; that hypothesis
determines `θ` up to a scalar of modulus one, and none of the laws proved here depends on it. The
space of data and `ω` depend only on the signs, so `S` and `T` enter only through `θ`.

For a conjugation-free modulus `𝔪` (`TauCeti.GlobalNumberFields.Modulus.IsConjFree`), with
support `A` and residues `R_𝔪 = Ô / 𝔪 Ô`, a function `Ψ` on `R_𝔪^{n′ × n}` lifts to a
Schwartz–Bruhat function `lift Ψ` above `A` (`TauCeti.integralBoxResidueLift`). For a vector `v`
of the Fock space of the real coordinates, the **datum modulo `𝔪`** is `v ⊗ (lift Ψ · vac)`, and
for a polynomial `P` the **kernel modulo `𝔪`** is `θ_{a,b}(v_P ⊗ (lift Ψ · vac); g, h)`.

## Main definitions

* `TauCeti.adelicUnitaryGroup.det`: the determinant `G(s) → U(1)(𝔸)`.
* `TauCeti.WeilData.pairCharacter`: the character `(g, h) ↦ a(det h) · b(det g)⁻¹`.
* `TauCeti.WeilData.pairWeil`: the Weil representation `ω_{a,b}` of the pair, and
  `TauCeti.WeilData.pairWeilRep`: the same, as a jointly continuous representation.
* `TauCeti.WeilData.pairTheta`: the theta kernel `θ_{a,b}(f; g, h)`.
* `TauCeti.WeilData.modDatum`, `TauCeti.WeilData.modKernel`: the datum and the kernel modulo `𝔪`.

## Main results

* `TauCeti.adelicUnitaryGroup.continuous_det`, `TauCeti.adelicUnitaryGroup.det_onHom`: the
  determinant is continuous, and `det(x ↦ h x g⁻¹) = (det h)^{|n|} (det g)^{-|n′|}`.
* `TauCeti.WeilData.continuous_pairWeil`, `TauCeti.WeilData.innerSL_pairWeil`: `ω_{a,b}` is jointly
  continuous and preserves the inner product.
* `TauCeti.WeilData.pairTheta_mul`, `TauCeti.WeilData.continuous_pairTheta`:
  `θ_{a,b}(f; p q) = θ_{a,b}(ω_{a,b}(q) f; p)`, and the kernel is jointly continuous in the datum
  and the point.

## Attribution

Ported from `New.G.det`, `New.pairChar`, `New.pairWeil`, `New.pairTheta`, `New.modDatum` and
`New.modKernel` in `src/Lib/Weil/DualPair/Defs.lean`, and from `New.G.continuous_det`,
`New.G.det_onHom`, `New.pairChar_apply`, `New.pairWeil_apply`, `New.continuous_pairWeil`,
`New.dataInner_pairWeil`, `New.pairTheta_mul` and `New.continuous_pairTheta` in
`src/Lib/Weil/DualPair/WeilAction.lean`, of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There `θ` is the theta functional of
`Hom(S, T)` fixed by the space; here it is a parameter. There the residues are taken in `𝒪_E / 𝔪`
through a chosen reduction `Ô → 𝒪_E / 𝔪`; here they are `Ô / 𝔪 Ô`, as in
`TauCeti.integralBoxResidueLift`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing AdeleGaloisAction

namespace TauCeti

open ReproducingModel

/-! ### Automorphic characters of `U(1)` are unitary -/

/-- **Automorphic characters of `U(1)` are unitary**: `|a(x)| = 1` for every norm-one idele `x`.
Writing `x = y / conj y`, the base change of `a` takes the values `a(x)` at `y` and `a(x)⁻¹` at
`conj y`, which have the same module. -/
theorem GlobalNumberFields.HeckeCharacter.norm_val_apply_normOneAutomorphicCharacters
    {E : Type} [Field E] [NumberField E] [IsCMField E] (a : normOneAutomorphicCharacters E)
    (x : normOneIdeles (maximalRealSubfield E) E) : ‖((a.val x : ℂˣ) : ℂ)‖ = 1 := by
  obtain ⟨y, rfl⟩ := ideleDivConj_surjective x
  have hconj : ideleDivConj (complexConj E • y) = (ideleDivConj y)⁻¹ := by
    refine Subtype.ext ?_
    have h2 : complexConj E • complexConj E • y = y := by
      rw [smul_smul, show complexConj E * complexConj E = 1 from
        AlgEquiv.ext (complexConj_apply_apply E), one_smul]
    rw [coe_ideleDivConj_apply, h2, Subgroup.coe_inv, coe_ideleDivConj_apply, inv_div]
  have h₁ := (ofNormOneHom a).norm_apply_eq_rpow_shift (QuotientGroup.mk y)
  have h₂ := (ofNormOneHom a).norm_apply_eq_rpow_shift (QuotientGroup.mk (complexConj E • y))
  rw [ofNormOneHom_apply_mk, ideleClassNorm_mk] at h₁ h₂
  rw [hconj, map_inv, Units.val_inv_eq_inv_val, norm_inv, ideleNorm_smul, ← h₁] at h₂
  have hpos : 0 < ‖((a.val (ideleDivConj y) : ℂˣ) : ℂ)‖ := norm_pos_iff.2 (Units.ne_zero _)
  nlinarith [inv_mul_cancel₀ hpos.ne', h₂]

/-! ### The determinant -/

section Determinant

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- An infinite idele `a` with `a · conj(a) = 1`, extended by `1` at the finite places, has norm
one to the maximal real subfield. -/
theorem ofInfiniteIdele_mem_normOneIdeles {a : (InfiniteAdeleRing E)ˣ} (ha : a * star a = 1) :
    IdeleGroup.ofInfiniteIdele (𝓞 E) E a ∈ normOneIdeles (maximalRealSubfield E) E := by
  refine (ideleNormMap_eq_one_iff_mul_smul_eq_one (complexConj_ne_one E) _).2 (Units.ext ?_)
  rw [Units.val_mul, coe_idele_smul]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_mul, adeleGaloisAction_fst, IdeleGroup.coe_ofInfiniteIdele,
      infiniteAdeleGaloisAction_apply, ← infiniteAdeleConj_def, infiniteAdeleConj_apply]
    exact congrArg Units.val ha
  · simp

variable {n : Type*} [Fintype n] [DecidableEq n] (s : n → ℤˣ)

namespace adelicUnitaryGroup

variable (E) in
/-- The **determinant** `G(s) → U(1)(𝔸)`: the norm-one idele with infinite component `det g_∞` and
finite component `det g_f`. -/
def det : adelicUnitaryGroup E s →* normOneIdeles (maximalRealSubfield E) E :=
  ((IdeleGroup.ofInfiniteIdele (𝓞 E) E).comp
      (GeneralLinearGroup.det.comp ((MonoidHom.fst _ _).comp (adelicUnitaryGroup E s).subtype)) *
    (IdeleGroup.ofFiniteIdele (𝓞 E) E).comp
      (GeneralLinearGroup.det.comp ((MonoidHom.snd _ _).comp (adelicUnitaryGroup E s).subtype))
      ).codRestrict _ fun g ↦ by
    refine mul_mem (ofInfiniteIdele_mem_normOneIdeles (Units.ext ?_))
      (ofFiniteIdele_mem_ker_ideleNormMap (Units.ext ?_))
    · exact Unitary.mem_iff_self_mul_star.1 (det_mem_unitary_of_mem_unitaryGroupOf
        (isUnit_iff_exists_inv.2 ⟨_, diagonal_intCast_units_mul_self s⟩) g.property.1)
    · simpa using Unitary.mul_star_self_of_mem
        (det_of_mem_unitary (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 g.property.2))

variable {s}

/-- The infinite component of `det g` is `det g_∞`. -/
@[simp]
theorem units_map_fst_det (g : adelicUnitaryGroup E s) :
    Units.map (MonoidHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E]) (det E s g : IdeleGroup (𝓞 E) E) =
      GeneralLinearGroup.det (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 := by
  ext1
  simp [det, MonoidHom.codRestrict]

/-- The finite component of `det g` is `det g_f`. -/
@[simp]
theorem toFiniteIdele_det (g : adelicUnitaryGroup E s) :
    IdeleGroup.toFiniteIdele (𝓞 E) E (det E s g : IdeleGroup (𝓞 E) E) =
      GeneralLinearGroup.det (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 := by
  ext1
  simp [det, MonoidHom.codRestrict]

/-- The determinant `G(s) → U(1)(𝔸)` is continuous. -/
@[fun_prop]
theorem continuous_det : Continuous (det E s) := by
  have hg : Continuous fun g : adelicUnitaryGroup E s ↦
      (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) := continuous_subtypeVal
  -- `x ↦ (x, 1)` on infinite ideles is continuous, as is its inverse `x ↦ (x⁻¹, 1)`.
  have hinf : Continuous (IdeleGroup.ofInfiniteIdele (𝓞 E) E) := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩ <;>
      simp only [Function.comp_def, ← map_inv, IdeleGroup.coe_ofInfiniteIdele]
    exacts [Units.continuous_val.prodMk continuous_const,
      Units.continuous_coe_inv.prodMk continuous_const]
  exact Continuous.subtype_mk
    ((hinf.comp (Matrix.GeneralLinearGroup.continuous_det.comp hg.fst)).mul
      ((IdeleGroup.continuous_ofFiniteIdele (𝓞 E) E).comp
        (Matrix.GeneralLinearGroup.continuous_det.comp hg.snd))) _

variable {n' : Type*} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}

/-- The determinant of `x ↦ h x g⁻¹` on `n′ × n` matrices is `(det h)^{|n|} (det g)^{-|n′|}`. -/
theorem det_onHom (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    det E (pairSigns s' s) (onHom E s s' p) =
      det E s' p.2 ^ Fintype.card n * (det E s p.1)⁻¹ ^ Fintype.card n' := by
  -- Compare the infinite and the finite components, where `det (A ⊗ B) = det A ^ |n| det B ^ |n′|`.
  rw [← map_inv]
  have h₁ : Units.map (MonoidHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E])
      (det E (pairSigns s' s) (onHom E s s' p) : IdeleGroup (𝓞 E) E) =
        Units.map (MonoidHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E])
          ((det E s' p.2 ^ Fintype.card n * det E s p.1⁻¹ ^ Fintype.card n' :
            normOneIdeles (maximalRealSubfield E) E) : IdeleGroup (𝓞 E) E) := by
    simp only [Subgroup.coe_mul, SubgroupClass.coe_pow, map_mul, map_pow, units_map_fst_det]
    ext1
    simp [coe_onHom_fst, det_kronecker, det_transpose]
  have h₂ : IdeleGroup.toFiniteIdele (𝓞 E) E
      (det E (pairSigns s' s) (onHom E s s' p) : IdeleGroup (𝓞 E) E) =
        IdeleGroup.toFiniteIdele (𝓞 E) E
          ((det E s' p.2 ^ Fintype.card n * det E s p.1⁻¹ ^ Fintype.card n' :
            normOneIdeles (maximalRealSubfield E) E) : IdeleGroup (𝓞 E) E) := by
    simp only [Subgroup.coe_mul, SubgroupClass.coe_pow, map_mul, map_pow, toFiniteIdele_det]
    ext1
    simp [coe_onHom_snd, det_kronecker, det_transpose]
  refine Subtype.ext (Units.ext (Prod.ext (congrArg Units.val h₁) ?_))
  rw [← IdeleGroup.coe_toFiniteIdele, ← IdeleGroup.coe_toFiniteIdele, h₂]

end adelicUnitaryGroup

end Determinant

/-! ### The Weil representation and the theta kernel of a pair -/

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (s : n → ℤˣ) (s' : n' → ℤˣ) (a b : normOneAutomorphicCharacters E)

/-- The **character of the pair** `(g, h) ↦ a(det h) · b(det g)⁻¹` of `G(s) × G(s′)`. -/
def pairCharacter : adelicUnitaryGroup E s × adelicUnitaryGroup E s' →* ℂˣ :=
  ((a.val : _ →* ℂˣ).comp ((adelicUnitaryGroup.det E s').comp (MonoidHom.snd _ _))) *
    ((b.val⁻¹ : _ →* ℂˣ).comp ((adelicUnitaryGroup.det E s).comp (MonoidHom.fst _ _)))

variable {s s'} in
/-- The character of the pair at `(g, h)` is `a(det h) · b(det g)⁻¹`, by definition. -/
@[simp]
theorem pairCharacter_apply (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    pairCharacter s s' a b p =
      a.val (adelicUnitaryGroup.det E s' p.2) * (b.val (adelicUnitaryGroup.det E s p.1))⁻¹ :=
  (rfl)

/-- The character of the pair is continuous. -/
@[fun_prop]
theorem continuous_pairCharacter : Continuous (pairCharacter s s' a b) := by
  exact ((map_continuous a.val).comp
      ((adelicUnitaryGroup.continuous_det (s := s')).comp continuous_snd)).mul
    ((map_continuous b.val⁻¹).comp
      ((adelicUnitaryGroup.continuous_det (s := s)).comp continuous_fst))

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- The **Weil representation of the pair** `G(s) × G(s′)` on the space of data of the signs
`(i, j) ↦ s′_i s_j` on `n′ × n`: `ω_{a,b}(g, h) = a(det h) · b(det g)⁻¹ · ω(x ↦ h x g⁻¹)`. -/
def pairWeil : adelicUnitaryGroup E s × adelicUnitaryGroup E s' →*
    W.spaceOfData (pairSigns s' s) →L[ℂ] W.spaceOfData (pairSigns s' s) where
  toFun p := (pairCharacter s s' a b p : ℂ) •
    W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' p)
  map_one' := by simp
  map_mul' p q := by
    rw [map_mul, map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]

variable {s s'}

/-- `ω_{a,b}(g, h)` is `a(det h) · b(det g)⁻¹` times the Weil operator of `x ↦ h x g⁻¹`, by
definition. -/
theorem pairWeil_apply (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairWeil s s' a b h₄ h₇ p = (pairCharacter s s' a b p : ℂ) •
      W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' p) :=
  (rfl)

/-- **`ω_{a,b}` is jointly continuous**: `(p, f) ↦ ω_{a,b}(p) f` is continuous. -/
@[fun_prop]
theorem continuous_pairWeil :
    Continuous fun q : (adelicUnitaryGroup E s × adelicUnitaryGroup E s') ×
        W.spaceOfData (pairSigns s' s) ↦ W.pairWeil s s' a b h₄ h₇ q.1 q.2 := by
  simp only [pairWeil_apply, _root_.smul_apply]
  exact (Units.continuous_val.comp ((continuous_pairCharacter s s' a b).comp continuous_fst)).smul
    ((W.continuous_dataWeilRep h₄ h₇).comp
      (((adelicUnitaryGroup.continuous_onHom (E := E) (s := s) (s' := s')).comp
        continuous_fst).prodMk continuous_snd))

/-- **`ω_{a,b}` preserves the inner product**: `⟨ω_{a,b}(p) f, ω_{a,b}(p) f'⟩ = ⟨f, f'⟩`. -/
@[simp]
theorem innerSL_pairWeil (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (f f' : W.spaceOfData (pairSigns s' s)) :
    innerSL (W.pairWeil s s' a b h₄ h₇ p f) (W.pairWeil s s' a b h₄ h₇ p f') = innerSL f f' := by
  -- `ω` preserves `⟨·, ·⟩`, and the scalar `a(det h) b(det g)⁻¹` has modulus one.
  have hc : (pairCharacter s s' a b p : ℂ) * starRingEnd ℂ (pairCharacter s s' a b p : ℂ) = 1 := by
    rw [RCLike.mul_conj, pairCharacter_apply, Units.val_mul, norm_mul,
      Units.val_inv_eq_inv_val, norm_inv, norm_val_apply_normOneAutomorphicCharacters,
      norm_val_apply_normOneAutomorphicCharacters]
    norm_num
  simp only [pairWeil_apply, _root_.smul_apply, map_smulₛₗ, W.innerSL_dataWeilRep,
    smul_smul, RingHom.id_apply, hc, one_smul]

variable (s s')

/-- The Weil representation `ω_{a,b}` of the pair, as a jointly continuous representation of
`G(s) × G(s′)`. -/
def pairWeilRep : ContinuousRep (adelicUnitaryGroup E s × adelicUnitaryGroup E s') ℂ
    (W.spaceOfData (pairSigns s' s)) where
  toRepresentation := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
    (W.pairWeil s s' a b h₄ h₇)
  continuous_action := W.continuous_pairWeil a b h₄ h₇

variable {s s'}

/-- The representation `pairWeilRep` acts by the operators `ω_{a,b}(p)`, by definition. -/
@[simp]
theorem pairWeilRep_apply (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    W.pairWeilRep s s' a b h₄ h₇ p f = W.pairWeil s s' a b h₄ h₇ p f :=
  (rfl)

/-- The **theta kernel** `θ_{a,b}(f; g, h) = θ(ω_{a,b}(g, h) f)` of a datum `f` and a linear form
`θ`. In use `θ` is a theta functional of the space of maps `Hom(S, T)` (see the module
docstring); its normalisation is not needed here. -/
def pairTheta (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (f : W.spaceOfData (pairSigns s' s))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') : ℂ :=
  θ (W.pairWeil s s' a b h₄ h₇ p f)

variable (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)

/-- The theta kernel is `θ` of the translated datum, `θ_{a,b}(f; p) = θ(ω_{a,b}(p) f)`, by
definition. -/
theorem pairTheta_apply (f : W.spaceOfData (pairSigns s' s))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta a b h₄ h₇ θ f p = θ (W.pairWeil s s' a b h₄ h₇ p f) :=
  (rfl)

/-- **Translation law of the theta kernel**: `θ_{a,b}(f; p q) = θ_{a,b}(ω_{a,b}(q) f; p)`. -/
theorem pairTheta_mul (f : W.spaceOfData (pairSigns s' s))
    (p q : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta a b h₄ h₇ θ f (p * q) =
      W.pairTheta a b h₄ h₇ θ (W.pairWeil s s' a b h₄ h₇ q f) p := by
  rw [pairTheta_apply, pairTheta_apply, map_mul, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply]

/-- **The theta kernel is jointly continuous** in the datum and the point. -/
@[fun_prop]
theorem continuous_pairTheta :
    Continuous fun q : W.spaceOfData (pairSigns s' s) ×
        (adelicUnitaryGroup E s × adelicUnitaryGroup E s') ↦ W.pairTheta a b h₄ h₇ θ q.1 q.2 := by
  have hω : Continuous fun q : W.spaceOfData (pairSigns s' s) ×
      (adelicUnitaryGroup E s × adelicUnitaryGroup E s') ↦ W.pairWeil s s' a b h₄ h₇ q.2 q.1 :=
    -- naming the swap explicitly keeps the unifier from unfolding `pairWeil`
    have h := W.continuous_pairWeil (s := s) (s' := s') a b h₄ h₇
    h.comp (f := Prod.swap) continuous_swap
  exact (θ.continuous.comp hω).congr fun q ↦ (W.pairTheta_apply a b h₄ h₇ θ q.1 q.2).symm

/-! ### Data and kernels modulo an ideal -/

variable [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)

/-- The **datum modulo `𝔪`** `v ⊗ (lift Ψ · vac)` of a function `Ψ` of residues modulo `𝔪 Ô`
and a vector `v` of the Fock space of the real coordinates, for a conjugation-free modulus `𝔪`:
the real insertion of `v` into the datum named by the lift of `Ψ` above the support of `𝔪`,
applied to the vacuum. -/
def modDatum (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))) :
    W.spaceOfData (pairSigns s' s) :=
  W.realIntegrated (pairSigns s' s) v
    (W.schrodingerOp (pairSigns s' s) h𝔪.indicatorOne_support_mul_star_eq_zero
      ⟨_, W.integralBoxResidueLift_mem_range_schrodingerCombination
        h𝔪.indicatorOne_support_mul_star_eq_zero 𝔪.finitePart_ne_bot Ψ⟩
      (W.dataVacuum (pairSigns s' s)))

/-- The **kernel modulo `𝔪`** `θ_{a,b}(v_P ⊗ (lift Ψ · vac); g, h)` of a function `Ψ` of
residues modulo `𝔪 Ô` and a polynomial `P` in the real coordinates, `v_P` being the Fock vector
of `P`. -/
def modKernel (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') : ℂ :=
  W.pairTheta a b h₄ h₇ θ (W.modDatum h𝔪 Ψ (Fock.polyVector _ P)) p

end WeilData

end TauCeti
