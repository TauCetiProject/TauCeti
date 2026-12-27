/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Basic
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Representation.Quotient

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
* `TauCeti.CMType.reflexNormUnitsCongr Φ hk eK eE`: the restriction to units transported along
  identifications `eK : k ⊗_ℚ R ≃ S` and `eE : E ⊗_ℚ R ≃ T`, such as the base changes of adeles.

## Main results

* `TauCeti.CMType.reflexNormBaseChange_eq_smulDetBaseChange`: `N_{k,Φ}` is the determinant on
  `(E ⊗_ℚ R) ⊗_E V` for every finite-dimensional representation `V` with the type trace, so it
  does not depend on the choice of `V`.
* `TauCeti.CMType.exists_free_reflexNorm_eq_smulDet`: for `k` of finite degree, `N_{k,Φ}` is the
  determinant on a representation that is free of finite rank over `E`.
* `TauCeti.CMType.reflexNormBaseChange_eq_one_of_not_finiteDimensional`: `N_{k,Φ}` is the junk
  value `1` on `R`-points if `k` has infinite degree.
* `TauCeti.CMType.reflexNormBaseChange_tmul_one`: `N_{k,Φ}(a ⊗ 1) = N_{k,Φ}(a) ⊗ 1`, so
  on `R = ℚ` it is the reflex norm on rational points `TauCeti.CMType.reflexNorm`.
* `TauCeti.CMType.reflexNormBaseChange_map`, `TauCeti.CMType.reflexNormUnits_map`: `N_{k,Φ}` is
  natural in `R`.
* `TauCeti.CMType.reflexNormUnitsCongr_algebraMap`: on the image of `a ∈ kˣ` the transported
  reflex norm is the image of `N_{k,Φ}(a)`.
* `TauCeti.CMType.reflexNormUnitsCongr_map`: the transported reflex norm is natural in `R`.

## References

* J. S. Milne, *Complex Multiplication*, §1, p.16.
-/

public section

open scoped TensorProduct

namespace TauCeti.CMType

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

/-- **The reflex norm on `R`-points, transported along identifications** `k ⊗_ℚ R ≃ S` and
`E ⊗_ℚ R ≃ T`: the map `Sˣ →* Tˣ` conjugate to `TauCeti.CMType.reflexNormUnits Φ hk R`. With
`R` the adeles, infinite adeles or finite adeles of `ℚ` and `S`, `T` those of `k` and `E`, it is
the reflex norm on ideles, infinite ideles or finite ideles. -/
noncomputable def reflexNormUnitsCongr (Φ : CMType E) (hk : Φ.reflexField ≤ k) {R S T : Type*}
    [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra k S] [CommRing T] [Algebra E T]
    (eK : k ⊗[ℚ] R ≃ₐ[k] S) (eE : E ⊗[ℚ] R ≃ₐ[E] T) : Sˣ →* Tˣ :=
  (Units.mapEquiv eE.toMulEquiv).toMonoidHom.comp
    ((Φ.reflexNormUnits hk R).comp (Units.mapEquiv eK.symm.toMulEquiv).toMonoidHom)

/-- The transported reflex norm is the reflex norm on `R`-points, conjugated by the
identifications. -/
theorem coe_reflexNormUnitsCongr_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    {R S T : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra k S] [CommRing T]
    [Algebra E T] (eK : k ⊗[ℚ] R ≃ₐ[k] S) (eE : E ⊗[ℚ] R ≃ₐ[E] T) (a : Sˣ) :
    (Φ.reflexNormUnitsCongr hk eK eE a : T) = eE (Φ.reflexNormBaseChange hk R (eK.symm a)) := by
  simp [reflexNormUnitsCongr]

/-- **A free representation computing the reflex norm.** For a subfield `k ⊆ ℂ` of finite degree
containing the reflex field, there is a representation `V` of `E` over `k` with the type trace that
is free of finite rank over `E`. Its determinant is `N_{k,Φ}`. -/
theorem exists_free_reflexNorm_eq_smulDet [FiniteDimensional ℚ k] (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : Module E V)
      (_ : SMulCommClass E k V) (_ : FiniteDimensional k V) (_ : Module ℚ V)
      (_ : IsScalarTower ℚ k V),
      (∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) = Φ.typeTrace c) ∧
        Module.Free E V ∧ Module.Finite E V ∧ Φ.reflexNorm hk = smulDet E k V := by
  rcases subsingleton_or_nontrivial E with _ | _
  · -- If `E = 0`, the zero representation has the type trace.
    refine ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, fun c ↦ ?_, inferInstance, inferInstance,
      MonoidHom.ext fun _ ↦ Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (DistribSMul.toLinearMap k PUnit c) 0, Subsingleton.elim c 0]
    simp
  · obtain ⟨V, _, _, _, _, _, _, _, hV, hfin, hN⟩ := Φ.exists_reflexNorm_eq_smulDet hk
    exact ⟨V, _, _, _, ‹_›, ‹_›, _, ‹_›, hV, Φ.free_of_trace_eq_typeTrace hV, hfin.2 ‹_›, hN⟩

/-- **The junk value of the reflex norm on `R`-points.** If `k` has infinite degree over `ℚ`, the
reflex norm on `R`-points is `1`, as is `TauCeti.CMType.reflexNorm`. -/
theorem reflexNormBaseChange_eq_one_of_not_finiteDimensional (hfin : ¬FiniteDimensional ℚ k)
    (Φ : CMType E) (hk : Φ.reflexField ≤ k) (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : k ⊗[ℚ] R) : Φ.reflexNormBaseChange hk R a = 1 := by
  nontriviality E ⊗[ℚ] R
  have := (algebraMap E (E ⊗[ℚ] R)).domain_nontrivial
  have := (Algebra.TensorProduct.includeRight : R →ₐ[ℚ] E ⊗[ℚ] R).toRingHom.domain_nontrivial
  obtain ⟨V, _, _, _, _, _, _, _, hV, h, -⟩ := Φ.exists_reflexNorm_eq_smulDet hk
  rw [reflexNormBaseChange_eq_smulDetBaseChange Φ hk R V hV,
    smulDetBaseChange_eq_one_of_not_finite _ _ _ (mt h.1 hfin)]

/-- **The reflex norm on `R`-points extends the reflex norm on rational points**:
`N_{k,Φ}(a ⊗ 1) = N_{k,Φ}(a) ⊗ 1` for `a ∈ k`. -/
@[simp]
theorem reflexNormBaseChange_tmul_one (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (R : Type*) [CommRing R] [Algebra ℚ R] (a : k) :
    Φ.reflexNormBaseChange hk R (a ⊗ₜ 1) = Φ.reflexNorm hk a ⊗ₜ 1 := by
  by_cases hfin : FiniteDimensional ℚ k
  · obtain ⟨V, _, _, _, _, _, _, _, hV, _, _, hN⟩ := Φ.exists_free_reflexNorm_eq_smulDet hk
    rw [reflexNormBaseChange_eq_smulDetBaseChange Φ hk R V hV, hN, smulDetBaseChange_tmul_one]
  · rw [reflexNormBaseChange_eq_one_of_not_finiteDimensional hfin,
      reflexNorm_eq_one_of_not_finiteDimensional hfin, Algebra.TensorProduct.one_def]

/-- **Naturality of the reflex norm on `R`-points.** For a `ℚ`-algebra homomorphism `φ : R → S`,
`(id ⊗ φ)(N_{k,Φ}(a)) = N_{k,Φ}((id ⊗ φ)(a))`. -/
theorem reflexNormBaseChange_map (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S)
    (a : k ⊗[ℚ] R) :
    Algebra.TensorProduct.map (AlgHom.id ℚ E) φ (Φ.reflexNormBaseChange hk R a) =
      Φ.reflexNormBaseChange hk S (Algebra.TensorProduct.map (AlgHom.id ℚ k) φ a) := by
  by_cases hfin : FiniteDimensional ℚ k
  · obtain ⟨V, _, _, _, _, _, _, _, hV, _, _, -⟩ := Φ.exists_free_reflexNorm_eq_smulDet hk
    rw [reflexNormBaseChange_eq_smulDetBaseChange Φ hk R V hV,
      reflexNormBaseChange_eq_smulDetBaseChange Φ hk S V hV, smulDetBaseChange_map]
  · rw [reflexNormBaseChange_eq_one_of_not_finiteDimensional hfin,
      reflexNormBaseChange_eq_one_of_not_finiteDimensional hfin, map_one]

/-- **Naturality of the reflex norm on units.** For a `ℚ`-algebra homomorphism `φ : R → S`, the
reflex norms on `(k ⊗_ℚ R)ˣ` and `(k ⊗_ℚ S)ˣ` are intertwined by `id ⊗ φ`. -/
theorem reflexNormUnits_map (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) :
    (Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ E) φ).toMonoidHom).comp
        (Φ.reflexNormUnits hk R) =
      (Φ.reflexNormUnits hk S).comp
        (Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ k) φ).toMonoidHom) := by
  ext a
  simpa using reflexNormBaseChange_map Φ hk φ a

/-- **The transported reflex norm on rational points.** For `a ∈ kˣ`, the transported reflex
norm of the image of `a` in `S` is the image of `N_{k,Φ}(a)` in `T`. -/
@[simp]
theorem reflexNormUnitsCongr_algebraMap (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) {R S T : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra k S] [CommRing T] [Algebra E T] (eK : k ⊗[ℚ] R ≃ₐ[k] S) (eE : E ⊗[ℚ] R ≃ₐ[E] T)
    (a : kˣ) :
    (Φ.reflexNormUnitsCongr hk eK eE (Units.map (algebraMap k S : k →* S) a) : T) =
      algebraMap E T (Φ.reflexNorm hk a) := by
  have h := eE.commutes (Φ.reflexNorm hk a)
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h
  have hK : eK.symm (algebraMap k S a) = (a : k) ⊗ₜ[ℚ] (1 : R) := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, Algebra.TensorProduct.one_def,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [coe_reflexNormUnitsCongr_apply, Units.coe_map, MonoidHom.coe_ofClass, hK,
    reflexNormBaseChange_tmul_one, h]

/-- **Naturality of the transported reflex norm.** Let `φ : R → R'` be a `ℚ`-algebra
homomorphism and `fK : S → S'`, `fE : T → T'` monoid homomorphisms that the identifications
`k ⊗_ℚ R ≃ S`, `k ⊗_ℚ R' ≃ S'` and `E ⊗_ℚ R ≃ T`, `E ⊗_ℚ R' ≃ T'` carry to `id ⊗ φ`. Then the
transported reflex norms on `Sˣ` and `S'ˣ` are intertwined by `fK` and `fE`. -/
theorem reflexNormUnitsCongr_map (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    {R S T R' S' T' : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra k S] [CommRing T]
    [Algebra E T] [CommRing R'] [Algebra ℚ R'] [CommRing S'] [Algebra k S'] [CommRing T']
    [Algebra E T'] {eK : k ⊗[ℚ] R ≃ₐ[k] S} {eE : E ⊗[ℚ] R ≃ₐ[E] T}
    {eK' : k ⊗[ℚ] R' ≃ₐ[k] S'} {eE' : E ⊗[ℚ] R' ≃ₐ[E] T'} (φ : R →ₐ[ℚ] R') {fK : S →* S'}
    {fE : T →* T'}
    (hK : ∀ y, fK (eK y) = eK' (Algebra.TensorProduct.map (AlgHom.id ℚ k) φ y))
    (hE : ∀ y, fE (eE y) = eE' (Algebra.TensorProduct.map (AlgHom.id ℚ E) φ y)) (a : Sˣ) :
    fE (Φ.reflexNormUnitsCongr hk eK eE a) =
      (Φ.reflexNormUnitsCongr hk eK' eE' (Units.map fK a) : T') := by
  have ha : Algebra.TensorProduct.map (AlgHom.id ℚ k) φ (eK.symm a) = eK'.symm (fK a) := by
    rw [eK'.eq_symm_apply, ← hK, AlgEquiv.apply_symm_apply]
  rw [coe_reflexNormUnitsCongr_apply, coe_reflexNormUnitsCongr_apply, hE,
    reflexNormBaseChange_map, ha, Units.coe_map]

end TauCeti.CMType
