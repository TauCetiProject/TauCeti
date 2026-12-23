/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseChange
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RepresentationTheory.HeckeOperator.Pullback
import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule

/-!
# Split Hecke operators and base change

Let `E'/E` be CM fields and `u` a split place of `E'` above a split place `w` of `E` such that
`E_w → E'_u` is bijective. This file compares the split Hecke operators `T_{w,j}` and `T_{u,j}`
through base change `G_f(E) → G_f(E')`.

## Main results

* `Representation.splitHeckeOperator_comp_baseChange_apply`: on vectors spherical at `u` and fixed
  by the elements supported at the other places above `w` and `conj w`, the Hecke operator
  `T_{w,j}` of `ρ ∘ baseChange` is the Hecke operator `T_{u,j}` of `ρ`.
* `TauCeti.finiteAdelicUnitaryGroup.inv_mul_baseChange_ofSplitPlace_mem_supportedOn`: `ι_u` after
  `GL_n(E_w) → GL_n(E'_u)` and base change after `ι_w` differ by an element supported at the other
  places above `w` and `conj w`.
* `Representation.splitHeckeOperator_funLeft_comp`: the Hecke operators of left translation on
  functions commute with pulling back along a homomorphism.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField HeckeRing.GLn Matrix
open TauCeti TauCeti.finiteAdelicUnitaryGroup

variable {E E' : Type*} [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] {n : ℕ}

namespace IsDedekindDomain.HeightOneSpectrum

variable {u : HeightOneSpectrum (𝓞 E')}

omit [IsCMField E] [IsCMField E'] in
/-- If `E_w → E'_u` is bijective, then a uniformizer of `E_w` maps to a uniformizer of `E'_u`. -/
theorem irreducible_adicCompletionIntegersExtension
    (hbij : Function.Bijective (adicCompletionExtension E E' (u.under (𝓞 E)) u))
    {ϖ : (u.under (𝓞 E)).adicCompletionIntegers E} (hϖ : Irreducible ϖ) :
    Irreducible (adicCompletionIntegersExtension E E' (u.under (𝓞 E)) u ϖ) := by
  have hinj : Function.Injective (adicCompletionIntegersExtension E E' (u.under (𝓞 E)) u) :=
    fun a b h ↦ Subtype.ext <| hbij.1 <| by
      simpa only [coe_adicCompletionIntegersExtension] using congrArg Subtype.val h
  have hsurj := adicCompletionIntegersExtension_surjective_of_surjective E E' (u.under (𝓞 E)) u
    hbij.2
  exact (MulEquiv.irreducible_iff
    (RingEquiv.ofBijective _ ⟨hinj, hsurj⟩).toMulEquiv).2 hϖ

omit [IsCMField E] [IsCMField E'] in
variable (E n) in
/-- `GL_n(𝒪_w)` is the preimage of `GL_n(𝒪_u)` under `GL_n(E_w) → GL_n(E'_u)`, for `w` below
`u`. -/
theorem integralGL_eq_comap_map_adicCompletionExtension (u : HeightOneSpectrum (𝓞 E')) :
    integralGL ((u.under (𝓞 E)).adicCompletionIntegers E) ((u.under (𝓞 E)).adicCompletion E)
        (Fin n) =
      (integralGL (u.adicCompletionIntegers E') (u.adicCompletion E') (Fin n)).comap
        (GeneralLinearGroup.map (adicCompletionExtension E E' (u.under (𝓞 E)) u)) := by
  ext g
  rw [Subgroup.mem_comap]
  exact (GeneralLinearGroup.map_mem_range_map_subtype_iff
    (r := ((u.under (𝓞 E)).adicCompletionIntegers E).toSubring)
    (s := (u.adicCompletionIntegers E').toSubring)
    (f := adicCompletionExtension E E' (u.under (𝓞 E)) u)
    (fun y ↦ adicCompletionExtension_mem_adicCompletionIntegers_iff E E' _ u y) (g := g)).symm

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.finiteAdelicUnitaryGroup

/-- `ι_u` after `GL_n(E_w) → GL_n(E'_u)` and base change after `ι_w` differ by an element
supported at the places above `w` and `conj w` other than `u` and `conj u`. -/
theorem inv_mul_baseChange_ofSplitPlace_mem_supportedOn {u : HeightOneSpectrum (𝓞 E')}
    (hu : u.conjPlace ≠ u) (hw : (u.under (𝓞 E)).conjPlace ≠ u.under (𝓞 E))
    (g : GL (Fin n) ((u.under (𝓞 E)).adicCompletion E)) :
    (ofSplitPlace E' (Fin n) u hu
        (GeneralLinearGroup.map (adicCompletionExtension E E' (u.under (𝓞 E)) u) g))⁻¹ *
        baseChange E E' (Fin n) (ofSplitPlace E (Fin n) (u.under (𝓞 E)) hw g) ∈
      supportedOn E' (Fin n) (primesAbove (𝓞 E) (𝓞 E')
        {u.under (𝓞 E), (u.under (𝓞 E)).conjPlace} \ {u, u.conjPlace}) := by
  have h_at_u : proj E' (Fin n) u ((ofSplitPlace E' (Fin n) u hu
      (GeneralLinearGroup.map (adicCompletionExtension E E' (u.under (𝓞 E)) u) g))⁻¹ *
        baseChange E E' (Fin n) (ofSplitPlace E (Fin n) (u.under (𝓞 E)) hw g)) = 1 := by
    rw [map_mul, map_inv, proj_ofSplitPlace_self, proj_baseChange, proj_ofSplitPlace_self]
    exact inv_mul_cancel _
  rw [mem_supportedOn_iff]
  intro v hv
  by_cases hvu : v = u
  · rw [hvu]
    exact h_at_u
  by_cases hvc : v = u.conjPlace
  · rw [hvc]
    exact (proj_conjPlace_eq_one_iff _ u).2 h_at_u
  have hvw : v.under (𝓞 E) ≠ u.under (𝓞 E) ∧ v.under (𝓞 E) ≠ (u.under (𝓞 E)).conjPlace := by
    simpa [hvu, hvc, not_or] using hv
  rw [map_mul, map_inv, proj_ofSplitPlace_of_ne hu hvu hvc, proj_baseChange,
    proj_ofSplitPlace_of_ne hw hvw.1 hvw.2, map_one, inv_one, one_mul]

end TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (finiteAdelicUnitaryGroup E' (Fin n)) W} {u : HeightOneSpectrum (𝓞 E')}

/-- **Split Hecke operators and base change.** Let `u` be a split place of `E'` above a split
place `w` of `E` with `E_w → E'_u` bijective, and let `x` be spherical at `u` and fixed by the
elements supported at the other places above `w` and `conj w`. Then the Hecke operator `T_{w,j}`
of `ρ ∘ baseChange` and the Hecke operator `T_{u,j}` of `ρ` agree on `x`. -/
theorem splitHeckeOperator_comp_baseChange_apply (hu : u.conjPlace ≠ u)
    (hw : (u.under (𝓞 E)).conjPlace ≠ u.under (𝓞 E))
    (hbij : Function.Bijective (adicCompletionExtension E E' (u.under (𝓞 E)) u)) {x : W}
    (hx : x ∈ ρ.splitSphericalVectors u hu)
    (hfix : ∀ k ∈ supportedOn E' (Fin n) (primesAbove (𝓞 E) (𝓞 E')
      {u.under (𝓞 E), (u.under (𝓞 E)).conjPlace} \ {u, u.conjPlace}), ρ k x = x) (j : ℕ) :
    splitHeckeOperator (ρ := ρ.comp (baseChange E E' (Fin n))) (u.under (𝓞 E)) hw j x =
      ρ.splitHeckeOperator u hu j x := by
  set w := u.under (𝓞 E)
  set f := adicCompletionExtension E E' w u
  set φ : GL (Fin n) (w.adicCompletion E) →* GL (Fin n) (u.adicCompletion E') :=
    GeneralLinearGroup.map f
  -- `ι_u ∘ φ` and `baseChange ∘ ι_w` agree on `x`
  have hpt (g : GL (Fin n) (w.adicCompletion E)) :
      ρ (baseChange E E' (Fin n) (ofSplitPlace E (Fin n) w hw g)) x =
        ρ (ofSplitPlace E' (Fin n) u hu (φ g)) x := by
    calc ρ (baseChange E E' (Fin n) (ofSplitPlace E (Fin n) w hw g)) x
        = ρ (ofSplitPlace E' (Fin n) u hu (φ g) * ((ofSplitPlace E' (Fin n) u hu (φ g))⁻¹ *
            baseChange E E' (Fin n) (ofSplitPlace E (Fin n) w hw g))) x := by
          rw [mul_inv_cancel_left]
      _ = ρ (ofSplitPlace E' (Fin n) u hu (φ g)) x := by
          rw [map_mul, mul_apply_eq_comp,
            hfix _ (inv_mul_baseChange_ofSplitPlace_mem_supportedOn hu hw g)]
  -- `φ` is onto, and `GL_n(𝒪_w)` is the preimage of `GL_n(𝒪_u)`
  have hφ_surj : Function.Surjective φ := fun g ↦
    ⟨GeneralLinearGroup.map ((RingEquiv.ofBijective f hbij).symm : u.adicCompletion E' →+*
      w.adicCompletion E) g, Units.ext <| Matrix.ext fun i k ↦ by
        simp only [φ, GeneralLinearGroup.map_apply]
        exact (RingEquiv.ofBijective f hbij).apply_symm_apply _⟩
  have hK := integralGL_eq_comap_map_adicCompletionExtension E n u
  have hx_u := (mem_splitSphericalVectors_iff_mem_weightSpace hu).1 hx
  have hxK (k : GL (Fin n) (w.adicCompletion E))
      (hk : k ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)) :
      ρ (ofSplitPlace E' (Fin n) u hu (φ k)) x = x := by
    rw [hK, Subgroup.mem_comap] at hk
    exact mem_weightSpace_comp_subgroup_subtype_one_iff.1 hx_u _ hk
  have hx_w : x ∈ weightSpace ((((ρ.comp (baseChange E E' (Fin n))).comp
      (ofSplitPlace E (Fin n) w hw))).comp
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)).subtype) 1 :=
    mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun k hk ↦ (hpt k).trans (hxK k hk)
  have hx_w' : x ∈ weightSpace (((ρ.comp (ofSplitPlace E' (Fin n) u hu)).comp φ).comp
      (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)).subtype) 1 :=
    mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun k hk ↦ hxK k hk
  -- a uniformizer of `E_w` maps to one of `E'_u`
  obtain ⟨ϖ, π, hϖ, hπ, heq⟩ :=
    exists_splitHeckeOperator_eq (ρ := ρ.comp (baseChange E E' (Fin n))) hw
  have hπ' : algebraMap (u.adicCompletionIntegers E') (u.adicCompletion E')
      (adicCompletionIntegersExtension E E' w u ϖ) =
        (Units.map (f : w.adicCompletion E →* u.adicCompletion E') π : (u.adicCompletion E')ˣ) := by
    rw [Units.coe_map, ← hπ]
    exact coe_adicCompletionIntegersExtension E E' w u ϖ
  rw [heq j, splitHeckeOperator_eq hu ρ (irreducible_adicCompletionIntegersExtension hbij hϖ) hπ' j]
  refine (doubleCosetOperator_apply_eq_finsum _ hx_w).trans ?_
  refine (finsum_congr fun q ↦ hpt _).trans ?_
  refine (doubleCosetOperator_apply_eq_finsum (ρ := (ρ.comp (ofSplitPlace E' (Fin n) u hu)).comp φ)
    _ hx_w').symm.trans ?_
  rw [hK, doubleCosetOperator_comp_apply φ (fun g _ ↦ hφ_surj g) _ hx_u, map_minusculeDiag]

section FunLeft

variable {A : Type*} [CommSemiring A]

/-- **Left-translation Hecke operators and pullback.** For `φ : G_f(E) →* H`, the Hecke operator
`T_{w,j}` of left translation on functions on `G_f(E)` takes `F ∘ φ` to `T F ∘ φ`, where `T` is
the Hecke operator `T_{w,j}` of left translation on functions on `H` through `φ`. -/
theorem splitHeckeOperator_funLeft_comp {H : Type*} [Group H]
    (φ : finiteAdelicUnitaryGroup E (Fin n) →* H) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w) (j : ℕ) (F : H → A) :
    (funLeft (trivial A (finiteAdelicUnitaryGroup E (Fin n)) A)
        (finiteAdelicUnitaryGroup E (Fin n))).splitHeckeOperator w hw j (F ∘ φ) =
      splitHeckeOperator (ρ := (funLeft (trivial A H A) H).comp φ) w hw j F ∘ φ :=
  (map_splitHeckeOperator_apply hw (LinearMap.funLeft A A φ) (fun x y ↦ by
    ext g
    simp only [LinearMap.funLeft_apply, MonoidHom.comp_apply, funLeft_trivial_apply,
      smul_eq_mul, map_mul, map_inv]) j F).symm

end FunLeft

end Representation
