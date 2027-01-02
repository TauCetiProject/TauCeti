/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteOrder
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Basic
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import Mathlib.Analysis.Complex.Circle
import TauCeti.Analysis.Complex.Circle.Torsion
import TauCeti.Analysis.Complex.Circle.RestrictTorsion
import TauCeti.RingTheory.DedekindDomain.SInteger.FiniteSupport
import TauCeti.Topology.Algebra.Group.LocallyConstant
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Hecke characters from global reciprocity

Pullback identifies circle-valued Galois characters with Hecke characters trivial
on the Artin kernel. At unramified places a prime idele evaluates at arithmetic Frobenius.

Any Hecke character `μ` takes on the class of a prime idele at `v` the value of its component `μ_v`
at a uniformizer, if `μ` is unramified at `v`
(`GlobalNumberFields.HeckeCharacter.finiteComponent_eq_apply_primeIdeleClass`), which is the case at
almost all places. For the norm power
`‖·‖ ^ s` this value is `N(v) ^ (-s)`
(`GlobalNumberFields.HeckeCharacter.coe_normPow_primeIdeleClass`).
-/

public noncomputable section

namespace TauCeti

open ClassFieldTheory GlobalNumberFields IsDedekindDomain
open _root_.NumberField _root_.NumberField.Chebotarev
open scoped _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

section PrimeIdeleClass

/-- At a place where a Hecke character `μ` is unramified, its component takes the same value at
every uniformizer, namely the value of `μ` on the prime idele class. -/
theorem GlobalNumberFields.HeckeCharacter.finiteComponent_eq_apply_primeIdeleClass
    {μ : HeckeCharacter K} {v : HeightOneSpectrum (𝓞 K)} (hv : μ.conductorExponent v = 0)
    {π : (v.adicCompletion K)ˣ} (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1)) :
    μ.finiteComponent v π = μ (primeIdeleClass K v) := by
  obtain ⟨π', hπ', h⟩ := exists_isUniformizer_primeIdeleClass_eq K v
  rw [h, ← finiteComponent_apply]
  exact μ.finiteComponent_eq_of_valued_eq hv
    (hπ.trans (v.isUniformizer_iff_valued_eq_exp_neg_one.1 hπ').symm)

/-- **A Hecke character is unramified above almost all places.** Let `μ` be a Hecke character of an
extension `K` of `k`. For almost all places `v` of `k` and all places `w` of `K` above `v`, `μ`
takes the same value at the classes of all uniformizers at `w`. -/
theorem GlobalNumberFields.HeckeCharacter.eventually_forall_liesOver_apply_eq_primeIdeleClass
    (k : Type*) [Field k] [Algebra k K] (μ : HeckeCharacter K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 k) in Filter.cofinite, ∀ w : HeightOneSpectrum (𝓞 K),
      w.asIdeal.LiesOver v.asIdeal → ∀ x : (w.adicCompletion K)ˣ,
        IsUniformizer (w.adicCompletion K) x →
          μ (IdeleClassGroup.ofAdicCompletion (𝓞 K) K w x) = μ (primeIdeleClass K w) :=
  HeightOneSpectrum.eventually_forall_liesOver <|
    μ.eventually_conductorExponent_eq_zero.mono fun w hw x hx ↦ by
      rw [← finiteComponent_apply]
      exact finiteComponent_eq_apply_primeIdeleClass hw
        (w.isUniformizer_iff_valued_eq_exp_neg_one.1 hx)

/-- The norm power `‖·‖ ^ s` takes the value `N(v) ^ (-s)` on the prime idele class at `v`. -/
theorem GlobalNumberFields.HeckeCharacter.coe_normPow_primeIdeleClass (s : ℂ)
    (v : HeightOneSpectrum (𝓞 K)) :
    (HeckeCharacter.normPow K s (primeIdeleClass K v) : ℂ) = (v.asIdeal.absNorm : ℂ) ^ (-s) := by
  obtain ⟨π, hπ, h⟩ := exists_isUniformizer_primeIdeleClass_eq K v
  rw [h, ← finiteComponent_apply]
  exact coe_finiteComponent_normPow_of_valued_eq_exp_neg_one s v
    (v.isUniformizer_iff_valued_eq_exp_neg_one.1 hπ)

end PrimeIdeleClass

section Pullback

variable {L : Type*} [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]

/-- Pull a circle-valued character back along global Artin reciprocity. The kernel
contains the open norm subgroup, so the result is a continuous Hecke character. -/
def GlobalNumberFields.HeckeCharacter.ofArtin :
    (Gal(L/K) →* Circle) →* HeckeCharacter K where
  toFun χ :=
    ⟨(Circle.toUnits.comp χ).comp (ideleClassArtinMap K L),
      MonoidHom.continuous_of_isOpen_ker _
        (MonoidHom.isOpen_ker_comp_left (isOpen_ker_ideleClassArtinMap K L)
          (Circle.toUnits.comp χ))⟩
  map_one' := ContinuousMonoidHom.ext fun _ ↦ map_one Circle.toUnits
  map_mul' χ ψ := ContinuousMonoidHom.ext fun c ↦
    map_mul Circle.toUnits (χ (ideleClassArtinMap K L c)) (ψ (ideleClassArtinMap K L c))

/-- Forgetting continuity expresses the Artin pullback as a composite of monoid maps. -/
@[simp]
theorem GlobalNumberFields.HeckeCharacter.toMonoidHom_ofArtin (χ : Gal(L/K) →* Circle) :
    (HeckeCharacter.ofArtin χ : IdeleClassGroup (𝓞 K) K →* ℂˣ) =
      (Circle.toUnits.comp χ).comp (ideleClassArtinMap K L) := (rfl)

/-- Evaluation of the Hecke character attached to a Galois character. -/
@[simp]
theorem GlobalNumberFields.HeckeCharacter.ofArtin_apply (χ : Gal(L/K) →* Circle)
    (c : IdeleClassGroup (𝓞 K) K) :
    (HeckeCharacter.ofArtin χ c : ℂ) = χ (ideleClassArtinMap K L c) := (rfl)

/-- The Artin pullback of a Galois character has finite order. -/
theorem GlobalNumberFields.HeckeCharacter.isFiniteOrder_ofArtin (χ : Gal(L/K) →* Circle) :
    (HeckeCharacter.ofArtin χ).IsFiniteOrder :=
  HeckeCharacter.ofArtin.isOfFinOrder (isOfFinOrder_of_finite χ)

/-- The Artin pullback determines the original circle-valued Galois character. -/
theorem GlobalNumberFields.HeckeCharacter.ofArtin_injective :
    Function.Injective (HeckeCharacter.ofArtin (K := K) (L := L)) := by
  intro χ ψ h
  refine MonoidHom.ext fun σ ↦ Circle.ext ?_
  obtain ⟨c, rfl⟩ := ideleClassArtinMap_surjective K L σ
  rw [← HeckeCharacter.ofArtin_apply, ← HeckeCharacter.ofArtin_apply, h]

/-- An Artin pullback is trivial exactly when the Galois character is trivial. -/
@[simp]
theorem GlobalNumberFields.HeckeCharacter.ofArtin_eq_one_iff {χ : Gal(L/K) →* Circle} :
    HeckeCharacter.ofArtin χ = 1 ↔ χ = 1 :=
  HeckeCharacter.ofArtin_injective.eq_iff' (map_one _)

/-- A Hecke character comes from the extension precisely when it kills the Artin kernel.
The descended character is automatically unitary because the Galois group is finite. -/
theorem GlobalNumberFields.HeckeCharacter.mem_range_ofArtin_iff {μ : HeckeCharacter K} :
    μ ∈ Set.range (HeckeCharacter.ofArtin (K := K) (L := L)) ↔
      (ideleClassArtinMap K L).ker ≤ (μ : IdeleClassGroup (𝓞 K) K →* ℂˣ).ker := by
  constructor
  · rintro ⟨χ, rfl⟩
    rw [HeckeCharacter.toMonoidHom_ofArtin, ← MonoidHom.comap_ker]
    exact MonoidHom.ker_le_comap (ideleClassArtinMap K L) (Circle.toUnits.comp χ).ker
  · intro h
    let ψ := (ideleClassArtinMap K L).liftOfSurjective (ideleClassArtinMap_surjective K L)
      ⟨(μ : IdeleClassGroup (𝓞 K) K →* ℂˣ), h⟩
    refine ⟨ψ.restrictToCircle isMulTorsion_of_finite, ContinuousMonoidHom.ext fun c ↦
      Units.ext ?_⟩
    rw [HeckeCharacter.ofArtin_apply]
    refine (ψ.coe_restrictToCircle_apply isMulTorsion_of_finite _).trans ?_
    have he : ψ (ideleClassArtinMap K L c) = μ c :=
      MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ c
    rw [he]

end Pullback

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]

/-- At an unramified prime the Artin pullback evaluates to the character value on
any representative of the arithmetic Frobenius class. -/
theorem GlobalNumberFields.HeckeCharacter.ofArtin_primeIdeleClass
    {v : HeightOneSpectrum (𝓞 K)} {σ : Gal(L/K)}
    (hv : v ∈ frobeniusPrimeSet K L (ConjClasses.mk σ)) (χ : Gal(L/K) →* Circle) :
    (HeckeCharacter.ofArtin χ (primeIdeleClass K v) : ℂ) = χ σ := by
  obtain ⟨⟨Q, hQ⟩, hσ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
  have := hQ.1
  have := hQ.2
  have := isUnramifiedAt_of_mem_frobeniusPrimeSet hv Q
  have he := _root_.NumberField.isArithFrobAt_eq_of_isUnramifiedAt
    (ideleClassArtinMap_isArithFrobAt L v Q) hσ
  rw [HeckeCharacter.ofArtin_apply, he]

/-- For any finite family of finite-order Hecke characters, there is a single modulus
`𝔪` such that every member is the Artin pullback of a character of the Galois group
of the ray class field of `𝔪` over `K`. -/
theorem GlobalNumberFields.HeckeCharacter.exists_forall_mem_range_ofArtin
    {ι : Type*} [Finite ι] (χ : ι → HeckeCharacter K) (hχ : ∀ i, (χ i).IsFiniteOrder) :
    ∃ 𝔪 : Modulus K, ∀ i, χ i ∈ Set.range (HeckeCharacter.ofArtin (K := K)
      (L := rayClassField 𝔪)) := by
  let N := fun i ↦ (χ i : IdeleClassGroup (𝓞 K) K →* ℂˣ).ker
  have hopen : IsOpen (↑(iInf N) : Set (IdeleClassGroup (𝓞 K) K)) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i ↦
      HeckeCharacter.isOpen_ker_of_isFiniteOrder (χ := χ i) (hχ i)
  obtain ⟨𝔪, h𝔪⟩ := exists_raySubgroup_le_of_isOpen _ hopen
  refine ⟨𝔪, fun i ↦ ?_⟩
  rw [HeckeCharacter.mem_range_ofArtin_iff, ker_ideleClassArtinMap,
    range_ideleClassNormMap_rayClassField]
  exact h𝔪.trans (iInf_le N i)

end TauCeti
