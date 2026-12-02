/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Basic

/-!
# The reflex norm on points in a `ℚ`-algebra

Let `E` be a finite-dimensional formally unramified `ℚ`-algebra, such as a number field or a
finite product of CM fields, `Φ` a CM type on `E`, and `k ⊆ ℂ` a subfield containing the reflex
field `E*`. Let `V` be the representation of `E` over `k` with the type trace
(`TauCeti.CMType.exists_trace_eq_typeTrace`). For a commutative `ℚ`-algebra `R`, Milne defines
the reflex norm on `R`-points

`N_{k,Φ}(a) = det_{E ⊗_ℚ R}(a | V ⊗_ℚ R)`, for `a ∈ (k ⊗_ℚ R)ˣ`,

a homomorphism `(k ⊗_ℚ R)ˣ → (E ⊗_ℚ R)ˣ`, functorial in `R` and independent of `V`, hence a
morphism of tori `Res_{k/ℚ} 𝔾_m → Res_{E/ℚ} 𝔾_m` (Milne, *Complex Multiplication*, p.16). Here
`V ⊗_ℚ R` is written `(E ⊗_ℚ R) ⊗_E V`, on which `k ⊗_ℚ R` acts through
`TauCeti.baseChangeSMulAlgHom`.

## Main definitions

* `TauCeti.CMType.reflexNormBaseChange Φ hk R`: `N_{k,Φ} : k ⊗_ℚ R →* E ⊗_ℚ R`, the determinant
  `TauCeti.smulDetBaseChange` on the representation with the type trace chosen by
  `TauCeti.CMType.exists_trace_eq_typeTrace`.
* `TauCeti.CMType.reflexNormUnits Φ hk R`: its restriction `(k ⊗_ℚ R)ˣ →* (E ⊗_ℚ R)ˣ`.

## Main results

* `TauCeti.CMType.reflexNormBaseChange_eq_smulDetBaseChange`: `N_{k,Φ}` is the determinant on
  `(E ⊗_ℚ R) ⊗_E V` for every finite-dimensional representation `V` with the type trace, so it
  does not depend on the choice of `V`.
* `TauCeti.CMType.reflexNormBaseChange_tmul_one`: for a number field `E` and `k` of finite degree,
  `N_{k,Φ}(a ⊗ 1) = N_{k,Φ}(a) ⊗ 1`, so on `R = ℚ` it is the reflex norm on rational points
  `TauCeti.CMType.reflexNorm`.
* `TauCeti.CMType.reflexNormBaseChange_map`, `TauCeti.CMType.reflexNormUnits_map`: for a number
  field `E` and `k` of finite degree, `N_{k,Φ}` is natural in `R`.

## References

* J. S. Milne, *Complex Multiplication*, §1, p.16.
-/

public section

open scoped TensorProduct

namespace TauCeti.CMType

section FormallyUnramified

variable {E : Type*} [CommRing E] [Finite (E →+* ℂ)] [Algebra ℚ E] [Module.Finite ℚ E]
  [Algebra.FormallyUnramified ℚ E] {k : IntermediateField ℚ ℂ}

/-- **Uniqueness of the determinant after base change.** Any two finite-dimensional
representations of `E` over `k ⊆ ℂ` with the type trace of `Φ` have the same determinant of the
scalar action after base change to a commutative `ℚ`-algebra `R`. -/
theorem smulDetBaseChange_eq_of_trace_eq (Φ : CMType E)
    {V W : Type*} [AddCommGroup V] [Module E V] [Module k V] [SMulCommClass E k V]
    [FiniteDimensional k V] [Module ℚ V] [IsScalarTower ℚ E V] [IsScalarTower ℚ k V]
    [AddCommGroup W] [Module E W] [Module k W] [SMulCommClass E k W]
    [FiniteDimensional k W] [Module ℚ W] [IsScalarTower ℚ E W] [IsScalarTower ℚ k W]
    (hV : ∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) =
      Φ.typeTrace c)
    (hW : ∀ c : E, (LinearMap.trace k W (DistribSMul.toLinearMap k W c) : ℂ) =
      Φ.typeTrace c) (R : Type*) [CommRing R] [Algebra ℚ R] :
    smulDetBaseChange ℚ E k V R = smulDetBaseChange ℚ E k W R := by
  obtain ⟨e, he⟩ := exists_linearEquiv_of_trace_eq_typeTrace Φ k (Module.toModuleEnd k V)
    (Module.toModuleEnd k W) hV hW
  exact smulDetBaseChange_congr e he

/-- **The reflex norm on `R`-points** `N_{k,Φ} : k ⊗_ℚ R → E ⊗_ℚ R` of a CM type `Φ` on `E`, for a
subfield `k ⊆ ℂ` containing the reflex field and a commutative `ℚ`-algebra `R`:
`a ↦ det_{E ⊗_ℚ R}(a | V ⊗_ℚ R)` on the representation `V` of `E` over `k` with the type trace
chosen by `TauCeti.CMType.exists_trace_eq_typeTrace`. It is the determinant on every such
representation (`TauCeti.CMType.reflexNormBaseChange_eq_smulDetBaseChange`). -/
noncomputable def reflexNormBaseChange (Φ : CMType E) (hk : Φ.reflexField ≤ k) (R : Type*)
    [CommRing R] [Algebra ℚ R] : k ⊗[ℚ] R →* E ⊗[ℚ] R :=
  let n := (Φ.exists_trace_eq_typeTrace hk).choose
  let ρ : E →+* Module.End k (Fin n → k) := (Φ.exists_trace_eq_typeTrace hk).choose_spec.choose
  letI := Module.compHom (Fin n → k) ρ
  haveI := SMul.comp.smulCommClass (α := Fin n → k) (β := k) ρ
  smulDetBaseChange ℚ E k (Fin n → k) R

/-- **The reflex norm on `R`-points is the determinant on any representation with the type
trace.** For every finite-dimensional representation `V` of `E` over `k` with
`Tr_k(c | V) = typeTrace_Φ(c)`, `N_{k,Φ}(a) = det_{E ⊗_ℚ R}(a | V ⊗_ℚ R)`. -/
theorem reflexNormBaseChange_eq_smulDetBaseChange (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (R : Type*) [CommRing R] [Algebra ℚ R]
    (V : Type*) [AddCommGroup V] [Module E V] [Module k V] [SMulCommClass E k V]
    [FiniteDimensional k V] [Module ℚ V] [IsScalarTower ℚ E V] [IsScalarTower ℚ k V]
    (hV : ∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) =
      Φ.typeTrace c) :
    Φ.reflexNormBaseChange hk R = smulDetBaseChange ℚ E k V R := by
  -- The choices made in the definition of `reflexNormBaseChange`.
  let n := (Φ.exists_trace_eq_typeTrace hk).choose
  let ρ : E →+* Module.End k (Fin n → k) := (Φ.exists_trace_eq_typeTrace hk).choose_spec.choose
  have hρ : ∀ c, (LinearMap.trace k (Fin n → k) (ρ c) : ℂ) = Φ.typeTrace c :=
    (Φ.exists_trace_eq_typeTrace hk).choose_spec.choose_spec
  let := Module.compHom (Fin n → k) ρ
  have := SMul.comp.smulCommClass (α := Fin n → k) (β := k) ρ
  refine smulDetBaseChange_eq_of_trace_eq Φ (fun c ↦ ?_) hV R
  rw [DistribSMul.toLinearMap_compHom]
  exact hρ c

/-- **The reflex norm on `R`-points of units** `N_{k,Φ} : (k ⊗_ℚ R)ˣ → (E ⊗_ℚ R)ˣ`, the
restriction of `TauCeti.CMType.reflexNormBaseChange` to units. -/
noncomputable def reflexNormUnits (Φ : CMType E) (hk : Φ.reflexField ≤ k) (R : Type*)
    [CommRing R] [Algebra ℚ R] : (k ⊗[ℚ] R)ˣ →* (E ⊗[ℚ] R)ˣ :=
  Units.map (Φ.reflexNormBaseChange hk R)

@[simp]
theorem coe_reflexNormUnits_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k) (R : Type*)
    [CommRing R] [Algebra ℚ R] (a : (k ⊗[ℚ] R)ˣ) :
    (Φ.reflexNormUnits hk R a : E ⊗[ℚ] R) = Φ.reflexNormBaseChange hk R a :=
  (rfl)

end FormallyUnramified

section Field

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ}

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **The reflex norm on `R`-points extends the reflex norm on rational points.** For a number
field `E` and `k` of finite degree, `N_{k,Φ}(a ⊗ 1) = N_{k,Φ}(a) ⊗ 1` for `a ∈ k`. -/
@[simp]
theorem reflexNormBaseChange_tmul_one [FiniteDimensional ℚ k] (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (R : Type*) [CommRing R] [Algebra ℚ R] (a : k) :
    Φ.reflexNormBaseChange hk R (a ⊗ₜ 1) = Φ.reflexNorm hk a ⊗ₜ 1 := by
  obtain ⟨V, _, _, _, _, _, _, _, hV, hfin, hN⟩ := Φ.exists_reflexNorm_eq_smulDet hk
  have := hfin.2 ‹_›
  rw [reflexNormBaseChange_eq_smulDetBaseChange Φ hk R V hV, hN, smulDetBaseChange_tmul_one]

/-- **Naturality of the reflex norm on `R`-points.** For a number field `E`, `k` of finite degree
and a `ℚ`-algebra homomorphism `φ : R → S`, `(id ⊗ φ)(N_{k,Φ}(a)) = N_{k,Φ}((id ⊗ φ)(a))`. -/
theorem reflexNormBaseChange_map [FiniteDimensional ℚ k] (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S)
    (a : k ⊗[ℚ] R) :
    Algebra.TensorProduct.map (AlgHom.id ℚ E) φ (Φ.reflexNormBaseChange hk R a) =
      Φ.reflexNormBaseChange hk S (Algebra.TensorProduct.map (AlgHom.id ℚ k) φ a) := by
  obtain ⟨V, _, _, _, _, _, _, _, hV, hfin, -⟩ := Φ.exists_reflexNorm_eq_smulDet hk
  have := hfin.2 ‹_›
  rw [reflexNormBaseChange_eq_smulDetBaseChange Φ hk R V hV,
    reflexNormBaseChange_eq_smulDetBaseChange Φ hk S V hV, smulDetBaseChange_map]

/-- **Naturality of the reflex norm on units.** For a number field `E`, `k` of finite degree and a
`ℚ`-algebra homomorphism `φ : R → S`, the reflex norms on `(k ⊗_ℚ R)ˣ` and `(k ⊗_ℚ S)ˣ` are
intertwined by `id ⊗ φ`. -/
theorem reflexNormUnits_map [FiniteDimensional ℚ k] (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) :
    (Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ E) φ).toMonoidHom).comp
        (Φ.reflexNormUnits hk R) =
      (Φ.reflexNormUnits hk S).comp
        (Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ k) φ).toMonoidHom) := by
  ext a
  simpa using reflexNormBaseChange_map Φ hk φ a

end Field

end TauCeti.CMType
