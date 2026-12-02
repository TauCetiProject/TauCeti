/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Conj
import TauCeti.LinearAlgebra.Determinant.SMul.TensorProduct
import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange.TensorProduct
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.Unramified.TraceRepresentation

/-!
# The reflex norms of a CM type and of its complementary type

Let `Φ` be a CM type on a number field `E`, `ιΦ` its complementary type, and `k ⊆ ℂ` a subfield
containing the reflex field `E* = (ιΦ)*`. The reflex norms satisfy

`N_{k,Φ}(a) · N_{k,ιΦ}(a) = Nm_{k/ℚ}(a)`

(`TauCeti.CMType.reflexNorm_mul_reflexNorm_star`); if `k` has infinite degree, both sides are the
junk value `1`. In finite degree, the direct sum `V ⊕ V'` of the representations
with the type traces of `Φ` and `ιΦ` has trace `Tr_{E/ℚ}`, as does `k ⊗_ℚ E`, so the two are
isomorphic (`TauCeti.exists_linearEquiv_of_trace_eq`). The determinant over `E` of `a ∈ k` on
`V ⊕ V'` is the product of the reflex norms (`TauCeti.smulDet_prod`), and on `k ⊗_ℚ E` it is
`Nm_{k/ℚ}(a)` (`TauCeti.smulDet_tensorProduct`).

With `N_{k,ιΦ} = ι_E ∘ N_{k,Φ}` (`TauCeti.CMType.reflexNorm_star_apply_complexConj`) this gives
Milne's identity `N_{k,Φ}(a) · ι_E(N_{k,Φ}(a)) = Nm_{k/ℚ}(a)` on rational points of a CM field
(`TauCeti.CMType.reflexNorm_mul_complexConj_reflexNorm`; Milne, *Complex Multiplication*,
Remark 1.24(b), p.16).

The same identities hold on `R`-points, for `k` of finite degree and a commutative `ℚ`-algebra
`R`, with the reflex norm `N_{k,Φ} : k ⊗_ℚ R → E ⊗_ℚ R` of
`TauCeti.CMType.reflexNormBaseChange`: the determinant after base change of the scalar action on
`V × V'` is the product of those on `V` and `V'` (`TauCeti.smulDetBaseChange_prod`), on
`k ⊗_ℚ E` it is the norm of `R ⊗_ℚ k` over `R` (`TauCeti.smulDetBaseChange_tensorProduct`), and
the semilinear twist by `σ` becomes `σ⁻¹ ⊗ id`
(`TauCeti.smulDetBaseChange_eq_map_symm_of_map_smul`).

## Main results

* `TauCeti.CMType.exists_linearEquiv_prod_star`: the representations with the type traces of `Φ`
  and `ιΦ` add up to `k ⊗_ℚ E`.
* `TauCeti.CMType.reflexNorm_mul_reflexNorm_star`: `N_{k,Φ}(a) · N_{k,ιΦ}(a) = Nm_{k/ℚ}(a)`.
* `TauCeti.CMType.reflexNorm_mul_complexConj_reflexNorm`: on a CM field,
  `N_{k,Φ}(a) · ι_E(N_{k,Φ}(a)) = Nm_{k/ℚ}(a)`.
* `TauCeti.CMType.reflexNormBaseChange_mul_reflexNormBaseChange_star`: on `R`-points,
  `N_{k,Φ}(a) · N_{k,ιΦ}(a) = 1 ⊗ Nm_{R ⊗_ℚ k / R}(a)`.
* `TauCeti.CMType.reflexNormBaseChange_star_apply`,
  `TauCeti.CMType.reflexNormBaseChange_star_apply_complexConj`: on `R`-points,
  `N_{k,ιΦ} = (σ⁻¹ ⊗ id) ∘ N_{k,Φ}`, and `N_{k,ιΦ} = (ι_E ⊗ id) ∘ N_{k,Φ}` on a CM field.
* `TauCeti.CMType.reflexNormBaseChange_mul_map_complexConj`: on `R`-points of a CM field,
  `N_{k,Φ}(a) · (ι_E ⊗ id)(N_{k,Φ}(a)) = 1 ⊗ Nm_{R ⊗_ℚ k / R}(a)`.

## References

* J. S. Milne, *Complex Multiplication*, §1, Remark 1.24(b), p.16, and Remark 1.25, p.17.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace CMType

section Field

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ}

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable
  Algebra.TensorProduct.rightAlgebra

/-- **The representations of a CM type and of its complementary type add up to `k ⊗_ℚ E`.** If
`V` and `V'` are representations of `E` over `k` with the type traces of `Φ` and `ιΦ`, then
`V × V'` is isomorphic to `k ⊗_ℚ E`, on which `E` acts through the right factor, by a `k`-linear
isomorphism intertwining the actions of `E`: both have trace `Tr_{E/ℚ}`. -/
theorem exists_linearEquiv_prod_star (Φ : CMType E)
    {V V' : Type*} [AddCommGroup V] [Module E V] [Module k V] [SMulCommClass E k V]
    [FiniteDimensional k V] [Module ℚ V] [AddCommGroup V'] [Module E V'] [Module k V']
    [SMulCommClass E k V'] [FiniteDimensional k V'] [Module ℚ V']
    (hV : ∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) = Φ.typeTrace c)
    (hV' : ∀ c : E, (LinearMap.trace k V' (DistribSMul.toLinearMap k V' c) : ℂ) =
      (star Φ).typeTrace c) :
    ∃ e : (V × V') ≃ₗ[k] k ⊗[ℚ] E, ∀ (c : E) (v : V × V'), e (c • v) = c • e v := by
  -- `V ⊕ V'` and `k ⊗_ℚ E` have the same trace `Tr_{E/ℚ}`, so they are isomorphic.
  have htr (c : E) : LinearMap.trace k (V × V') (DistribSMul.toLinearMap k (V × V') c) =
      LinearMap.trace k (k ⊗[ℚ] E) (DistribSMul.toLinearMap k (k ⊗[ℚ] E) c) := by
    -- `c` acts on `k ⊗_ℚ E` as multiplication by `1 ⊗ c`, whose trace is `Tr_{E/ℚ}(c)`.
    have hmul : DistribSMul.toLinearMap k (k ⊗[ℚ] E) c = Algebra.lmul k (k ⊗[ℚ] E) (1 ⊗ₜ c) :=
      LinearMap.ext fun z ↦ by simp [Algebra.smul_def, Algebra.TensorProduct.right_algebraMap_apply]
    rw [DistribSMul.toLinearMap_prod, hmul, ← Algebra.trace_apply (R := k) (S := k ⊗[ℚ] E) (1 ⊗ₜ c),
      Algebra.trace_baseChange_tmul]
    ext
    simp only [LinearMap.trace_prodMap', IntermediateField.coe_add]
    rw [hV, hV', typeTrace_add_typeTrace_star_eq_trace]
    simp
  obtain ⟨e, he⟩ := exists_linearEquiv_of_trace_eq (R := ℚ) (V := V × V') (W := k ⊗[ℚ] E)
    (Module.toModuleEnd k (S := E) (V × V')).toRatAlgHom
    (Module.toModuleEnd k (S := E) (k ⊗[ℚ] E)).toRatAlgHom fun c ↦ by
      simpa only [RingHom.toRatAlgHom_apply, Module.toModuleEnd_apply] using htr c
  refine ⟨e, fun c v ↦ ?_⟩
  simpa only [RingHom.toRatAlgHom_apply, Module.toModuleEnd_apply,
    DistribSMul.toLinearMap_apply] using he c v

/-- **The reflex norms of a CM type and of its complementary type multiply to the norm.** For a
CM type `Φ` on a number field `E` and a subfield `k ⊆ ℂ` containing the reflex field,
`N_{k,Φ}(a) · N_{k,ιΦ}(a) = Nm_{k/ℚ}(a)`. If `k` has infinite degree, both sides are the junk
value `1`. -/
theorem reflexNorm_mul_reflexNorm_star (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : k) :
    Φ.reflexNorm hk a * (star Φ).reflexNorm (reflexField_star Φ ▸ hk) a =
      algebraMap ℚ E (Algebra.norm ℚ a) := by
  by_cases hfin : FiniteDimensional ℚ k
  swap
  · rw [reflexNorm_eq_one_of_not_finiteDimensional hfin,
      reflexNorm_eq_one_of_not_finiteDimensional hfin,
      Algebra.norm_eq_one_of_not_module_finite hfin, mul_one, map_one]
  -- Representations `V` and `V'` with the type traces of `Φ` and `ιΦ`, computing the reflex norms.
  obtain ⟨V, _, _, _, _, _, _, _, hV, hVfin, hN⟩ := Φ.exists_reflexNorm_eq_smulDet hk
  obtain ⟨V', _, _, _, _, _, _, _, hV', hV'fin, hN'⟩ :=
    (star Φ).exists_reflexNorm_eq_smulDet (reflexField_star Φ ▸ hk)
  -- Compare determinants: the product of the reflex norms on `V ⊕ V'`, the norm on `k ⊗_ℚ E`.
  obtain ⟨e, he⟩ := exists_linearEquiv_prod_star Φ hV hV'
  have := hVfin.2 hfin
  have := hV'fin.2 hfin
  rw [hN, hN', ← smulDet_prod, smulDet_congr e he, smulDet_tensorProduct]

/-- **The reflex norms on `R`-points of a CM type and of its complementary type multiply to the
norm.** For a CM type `Φ` on a number field `E`, a subfield `k ⊆ ℂ` of finite degree containing
the reflex field and a commutative `ℚ`-algebra `R`,
`N_{k,Φ}(a) · N_{k,ιΦ}(a) = 1 ⊗ Nm_{R ⊗_ℚ k / R}(a)` in `E ⊗_ℚ R` for `a ∈ k ⊗_ℚ R`, where `a` is
read in `R ⊗_ℚ k` through `Algebra.TensorProduct.comm`. -/
theorem reflexNormBaseChange_mul_reflexNormBaseChange_star [FiniteDimensional ℚ k] (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (R : Type*) [CommRing R] [Algebra ℚ R] (a : k ⊗[ℚ] R) :
    Φ.reflexNormBaseChange hk R a * (star Φ).reflexNormBaseChange (reflexField_star Φ ▸ hk) R a =
      (1 : E) ⊗ₜ Algebra.norm R (Algebra.TensorProduct.comm ℚ k R a) := by
  -- As on rational points, with the determinants after base change to `R`.
  obtain ⟨V, _, _, _, _, _, _, _, hV, hVfin, -⟩ := Φ.exists_reflexNorm_eq_smulDet hk
  obtain ⟨V', _, _, _, _, _, _, _, hV', hV'fin, -⟩ :=
    (star Φ).exists_reflexNorm_eq_smulDet (reflexField_star Φ ▸ hk)
  obtain ⟨e, he⟩ := exists_linearEquiv_prod_star Φ hV hV'
  have := hVfin.2 ‹_›
  have := hV'fin.2 ‹_›
  rw [reflexNormBaseChange_eq_smulDetBaseChange Φ hk R V hV,
    reflexNormBaseChange_eq_smulDetBaseChange (star Φ) _ R V' hV', ← smulDetBaseChange_prod,
    smulDetBaseChange_congr e he, smulDetBaseChange_tensorProduct]

/-- **Milne's identity for the reflex norm of a CM field.** For a CM type `Φ` on a CM field `E`
and a subfield `k ⊆ ℂ` containing the reflex field, `N_{k,Φ}(a) · ι_E(N_{k,Φ}(a)) = Nm_{k/ℚ}(a)`,
where `ι_E` is complex conjugation of `E`. -/
theorem reflexNorm_mul_complexConj_reflexNorm [NumberField.IsCMField E] (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (a : k) :
    Φ.reflexNorm hk a * NumberField.IsCMField.complexConj E (Φ.reflexNorm hk a) =
      algebraMap ℚ E (Algebra.norm ℚ a) := by
  rw [← reflexNorm_star_apply_complexConj, reflexNorm_mul_reflexNorm_star]

/-- **The reflex norm on `R`-points of the complementary type.** If a ring automorphism `σ` of a
number field `E` satisfies `φ ∘ σ = ι ∘ φ` for every complex embedding `φ`, then
`N_{k,ιΦ}(a) = (σ⁻¹ ⊗ id)(N_{k,Φ}(a))` for `a ∈ k ⊗_ℚ R`, `k` of finite degree. -/
theorem reflexNormBaseChange_star_apply [FiniteDimensional ℚ k] (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (σ : E ≃+* E) (hσ : ∀ φ : E →+* ℂ, φ.comp σ.toRingHom = star φ)
    (R : Type*) [CommRing R] [Algebra ℚ R] (a : k ⊗[ℚ] R) :
    (star Φ).reflexNormBaseChange (reflexField_star Φ ▸ hk) R a =
      Algebra.TensorProduct.map (σ.toRatAlgEquiv.symm : E →ₐ[ℚ] E) (AlgHom.id ℚ R)
        (Φ.reflexNormBaseChange hk R a) := by
  obtain ⟨V, _, _, _, _, _, _, _, hV, hVfin, -⟩ := Φ.exists_reflexNorm_eq_smulDet hk
  obtain ⟨V', _, _, _, _, _, _, _, hV', -, -⟩ :=
    (star Φ).exists_reflexNorm_eq_smulDet (reflexField_star Φ ▸ hk)
  have := hVfin.2 ‹_›
  -- Twisted by `σ`, `V` has the type trace of `ιΦ`: `typeTrace_Φ(σ c) = typeTrace_{ιΦ}(c)`.
  obtain ⟨e, he⟩ := exists_linearEquiv_of_trace_eq_typeTrace (star Φ) k
    (Module.toModuleEnd k (S := E) V') ((Module.toModuleEnd k (S := E) V).comp σ.toRingHom)
    hV' fun c ↦ (hV (σ c)).trans (typeTrace_star_eq_typeTrace_apply Φ hσ c).symm
  have he' (c : E) (v : V') : e (c • v) = σ c • e v := by
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      Module.toModuleEnd_apply, DistribSMul.toLinearMap_apply] using he c v
  rw [reflexNormBaseChange_eq_smulDetBaseChange Φ hk R V hV,
    reflexNormBaseChange_eq_smulDetBaseChange (star Φ) _ R V' hV']
  exact smulDetBaseChange_eq_map_symm_of_map_smul σ.toRatAlgEquiv e he' a

/-- **The reflex norm on `R`-points of the complementary type of a CM field** is the complex
conjugate of the reflex norm: `N_{k,ιΦ} = (ι_E ⊗ id) ∘ N_{k,Φ}` on `k ⊗_ℚ R`. -/
theorem reflexNormBaseChange_star_apply_complexConj [NumberField.IsCMField E]
    [FiniteDimensional ℚ k] (Φ : CMType E) (hk : Φ.reflexField ≤ k) (R : Type*) [CommRing R]
    [Algebra ℚ R] (a : k ⊗[ℚ] R) :
    (star Φ).reflexNormBaseChange (reflexField_star Φ ▸ hk) R a =
      Algebra.TensorProduct.map
        ((NumberField.IsCMField.complexConj E).restrictScalars ℚ : E →ₐ[ℚ] E)
        (AlgHom.id ℚ R) (Φ.reflexNormBaseChange hk R a) := by
  rw [reflexNormBaseChange_star_apply Φ hk (NumberField.IsCMField.complexConj E).toRingEquiv
    (fun φ ↦ RingHom.ext fun x ↦ by simp [RingHom.star_apply])]
  congr 2
  ext x
  apply (NumberField.IsCMField.complexConj E).injective
  simp

/-- **Milne's identity for the reflex norm of a CM field on `R`-points.** For a CM type `Φ` on a
CM field `E`, a subfield `k ⊆ ℂ` of finite degree containing the reflex field and a commutative
`ℚ`-algebra `R`, `N_{k,Φ}(a) · (ι_E ⊗ id)(N_{k,Φ}(a)) = 1 ⊗ Nm_{R ⊗_ℚ k / R}(a)` for
`a ∈ k ⊗_ℚ R`. -/
theorem reflexNormBaseChange_mul_map_complexConj [NumberField.IsCMField E]
    [FiniteDimensional ℚ k] (Φ : CMType E) (hk : Φ.reflexField ≤ k) (R : Type*) [CommRing R]
    [Algebra ℚ R] (a : k ⊗[ℚ] R) :
    Φ.reflexNormBaseChange hk R a *
        Algebra.TensorProduct.map
        ((NumberField.IsCMField.complexConj E).restrictScalars ℚ : E →ₐ[ℚ] E)
          (AlgHom.id ℚ R) (Φ.reflexNormBaseChange hk R a) =
      (1 : E) ⊗ₜ Algebra.norm R (Algebra.TensorProduct.comm ℚ k R a) := by
  rw [← reflexNormBaseChange_star_apply_complexConj,
    reflexNormBaseChange_mul_reflexNormBaseChange_star]

end Field

end CMType

end TauCeti
