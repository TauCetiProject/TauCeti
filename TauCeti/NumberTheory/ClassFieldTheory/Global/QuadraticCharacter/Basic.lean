/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Local
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Character
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.ProductFormula
import Mathlib.Algebra.FiniteSupport.Basic
import TauCeti.Algebra.Ring.Int.Units
/-! # Quadratic characters and global reciprocity

For a quadratic field extension `L/K` of number fields, reciprocity pulls the Galois sign back
to the quadratic idele class character. Its kernel is the norm subgroup of index two.
Its value is the product of the local norm signs, almost all of which are trivial on each idele.
See Milne, *Class Field Theory*, V, Proposition 5.2 and Theorem 5.3. -/
public noncomputable section
open IsDedekindDomain NumberField
namespace TauCeti.ClassFieldTheory
open GlobalNumberFields Algebra.IsQuadraticExtension
variable (K : Type) (L : Type*) [Field K] [NumberField K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L]
/-- The quadratic sign of the idele class Artin map. -/
def quadraticIdeleClassCharacter : IdeleClassGroup (𝓞 K) K →* ℤˣ :=
  haveI := NumberField.of_module_finite K L
  (quadraticCharacter K L).comp (ideleClassArtinMap K L)
/-- The sign of the idele class Artin symbol gives the quadratic character. -/
theorem quadraticIdeleClassCharacter_apply (c : IdeleClassGroup (𝓞 K) K) :
    haveI := NumberField.of_module_finite K L
    quadraticIdeleClassCharacter K L c = quadraticCharacter K L (ideleClassArtinMap K L c) := by
  rw [quadraticIdeleClassCharacter, MonoidHom.comp_apply]
/-- For any embedding, the idele class sign is the sign of the global Artin symbol. -/
theorem quadraticIdeleClassCharacter_eq_quadraticSign_globalArtinMap
    (ι : L →ₐ[K] SeparableClosure K) (c : IdeleClassGroup (𝓞 K) K) :
    haveI := NumberField.of_module_finite K L
    quadraticIdeleClassCharacter K L c =
      quadraticSign K L (globalArtinMap K L ι (.ofMul c)).toMul := by
  have := NumberField.of_module_finite K L
  rw [← of_ideleClassArtinMap, quadraticSign_of, quadraticIdeleClassCharacter_apply]
/-- The kernel consists precisely of norms of idele classes. -/
@[simp] theorem ker_quadraticIdeleClassCharacter :
    haveI := NumberField.of_module_finite K L
    (quadraticIdeleClassCharacter K L).ker = (ideleClassNormMap K L).toMonoidHom.range := by
  have := NumberField.of_module_finite K L
  rw [ContinuousMonoidHom.coe_toMonoidHom, ← ker_ideleClassArtinMap, quadraticIdeleClassCharacter,
    MonoidHom.ker_comp_of_injective _ _ (quadraticCharacter_injective K L)]
/-- An idele class has sign 1 exactly when it is a norm from `L`. -/
@[simp] theorem quadraticIdeleClassCharacter_eq_one_iff {c : IdeleClassGroup (𝓞 K) K} :
    haveI := NumberField.of_module_finite K L
    quadraticIdeleClassCharacter K L c = 1 ↔ c ∈ (ideleClassNormMap K L).toMonoidHom.range := by
  rw [← MonoidHom.mem_ker, ker_quadraticIdeleClassCharacter]
/-- An idele class has sign −1 exactly when it is not a norm from `L`. -/
@[simp] theorem quadraticIdeleClassCharacter_eq_neg_one_iff {c : IdeleClassGroup (𝓞 K) K} :
    haveI := NumberField.of_module_finite K L
    quadraticIdeleClassCharacter K L c = -1 ↔ c ∉ (ideleClassNormMap K L).toMonoidHom.range := by
  rw [← Int.units_ne_iff_eq_neg, Ne, quadraticIdeleClassCharacter_eq_one_iff]
/-- The quadratic sign is trivial on explicit idele class norms. -/
@[simp↓] theorem quadraticIdeleClassCharacter_ideleClassNormMap :
    haveI := NumberField.of_module_finite K L
    ∀ c : IdeleClassGroup (𝓞 L) L,
      quadraticIdeleClassCharacter K L (ideleClassNormMap K L c) = 1 := by
  intro c
  rw [quadraticIdeleClassCharacter_eq_one_iff, MonoidHom.mem_range]
  exact ⟨c, by rw [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]⟩
/-- The class of every idele norm has positive sign. -/
theorem quadraticIdeleClassCharacter_eq_one_of_mem_range_ideleNormMap
    {x : IdeleGroup (𝓞 K) K} (hx : haveI := NumberField.of_module_finite K L
      x ∈ (ideleNormMap K L).toMonoidHom.range) : quadraticIdeleClassCharacter K L x = 1 := by
  have := NumberField.of_module_finite K L
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.mp hx
  rw [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass, ← ideleClassNormMap_mk,
    quadraticIdeleClassCharacter_ideleClassNormMap]
/-- The norm subgroup of the idele class group has index two. -/
theorem index_ker_quadraticIdeleClassCharacter :
    (quadraticIdeleClassCharacter K L).ker.index = 2 := by
  have := NumberField.of_module_finite K L
  rw [ker_quadraticIdeleClassCharacter, ContinuousMonoidHom.coe_toMonoidHom,
    Subgroup.index_eq_card, card_ideleClassNormQuotient, finrank_eq_two]
/-- The quadratic idele class character is continuous for the discrete topology on signs. -/
theorem continuous_quadraticIdeleClassCharacter : Continuous (quadraticIdeleClassCharacter K L) :=
  MonoidHom.continuous_of_isOpen_ker _ (by
    rw [ker_quadraticIdeleClassCharacter]
    have := NumberField.of_module_finite K L
    exact isOpen_range_ideleClassNormMap K L)
/-- The quadratic idele class sign bundled with its continuity. -/
def quadraticIdeleClassCharacterContinuous : IdeleClassGroup (𝓞 K) K →ₜ* ℤˣ :=
  ⟨quadraticIdeleClassCharacter K L, continuous_quadraticIdeleClassCharacter K L⟩
@[simp] theorem quadraticIdeleClassCharacterContinuous_apply (c : IdeleClassGroup (𝓞 K) K) :
    quadraticIdeleClassCharacterContinuous K L c = quadraticIdeleClassCharacter K L c := (rfl)
@[simp] theorem coe_quadraticIdeleClassCharacterContinuous :
    (quadraticIdeleClassCharacterContinuous K L : IdeleClassGroup (𝓞 K) K →* ℤˣ) =
      quadraticIdeleClassCharacter K L := (rfl)
/-- Arithmetic reciprocity sends the quadratic Galois character to the idele class sign. -/
theorem quadraticIdeleClassCharacter_eq_ideleClassCharacter (ι : L →ₐ[K] SeparableClosure K) :
    quadraticIdeleClassCharacterContinuous K L =
      ((⟨ι.quadraticGaloisCharacter, ι.continuous_quadraticGaloisCharacter⟩ :
        AbsoluteGaloisGroup K →ₜ* ℤˣ).comp
          (absoluteGaloisGroupRestrictEquiv K).toContinuousMonoidHom).ideleClassCharacter := by
  have := NumberField.of_module_finite K L
  apply ContinuousMonoidHom.eq_ideleClassCharacter
  intro c σ hσ
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply, ContinuousMonoidHom.coe_mk,
    ContinuousMulEquiv.coe_toContinuousMonoidHom, AlgHom.quadraticGaloisCharacter_apply,
    quadraticIdeleClassCharacterContinuous_apply, quadraticIdeleClassCharacter_apply,
    ideleClassArtinMap_eq_of_mk_eq_absoluteGlobalArtinMap K L ι hσ]
variable {K L} {M : Type*} [Field M] [Algebra K M] [Algebra.IsQuadraticExtension K M] in
/-- Isomorphic quadratic extensions have the same idele class sign. -/
theorem _root_.AlgEquiv.quadraticIdeleClassCharacter_eq (e : L ≃ₐ[K] M) :
    quadraticIdeleClassCharacter K L = quadraticIdeleClassCharacter K M := by
  have := NumberField.of_module_finite K L
  have := NumberField.of_module_finite K M
  refine MonoidHom.ext fun c ↦ ?_
  rw [← Int.units_eq_one_iff_eq_one_iff_eq, quadraticIdeleClassCharacter_eq_one_iff,
    quadraticIdeleClassCharacter_eq_one_iff, ContinuousMonoidHom.coe_toMonoidHom,
    ContinuousMonoidHom.coe_toMonoidHom, range_ideleClassNormMap_eq_of_algEquiv e]
/-- For each idele only finitely many finite places contribute a nontrivial sign. -/
theorem hasFiniteMulSupport_finiteNormCharacter (x : IdeleGroup (𝓞 K) K) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      finiteNormCharacter K L v (v.ideleFiniteCoord x) := by
  obtain ⟨E, _, ⟨e⟩⟩ := exists_equiv_separableClosure K L
  have := NumberField.of_module_finite K E
  simp only [e.finiteNormCharacter_eq, finiteNormCharacter_apply]
  exact Function.HasFiniteMulSupport.fun_comp (hasFiniteMulSupport_localArtinAt K E x)
    (map_one (quadraticSign K E))
/-- The quadratic character on ideles is the product over all places. -/
theorem quadraticIdeleClassCharacter_eq_finprod_mul_prod (x : IdeleGroup (𝓞 K) K) :
    quadraticIdeleClassCharacter K L x =
      (∏ᶠ v : HeightOneSpectrum (𝓞 K), finiteNormCharacter K L v (v.ideleFiniteCoord x)) *
        ∏ w : InfinitePlace K, infiniteNormCharacter K L w (w.ideleInfiniteCoord x) := by
  obtain ⟨E, _, ⟨e⟩⟩ := exists_equiv_separableClosure K L
  have := NumberField.of_module_finite K E
  rw [e.quadraticIdeleClassCharacter_eq, e.finiteNormCharacter_eq, e.infiniteNormCharacter_eq,
    quadraticIdeleClassCharacter_eq_quadraticSign_globalArtinMap K E IsSepClosed.lift,
    globalArtinMap_eq_ofMul_finprod_mul_prod, toMul_ofMul, map_mul, MulEquiv.map_finprod, map_prod]
  simp only [finiteNormCharacter_apply, infiniteNormCharacter_apply]
/-- On a finite completion the idele class character restricts to the local norm sign. -/
@[simp↓] theorem quadraticIdeleClassCharacter_ofAdicCompletion (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    quadraticIdeleClassCharacter K L (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x) =
      finiteNormCharacter K L v x := by
  obtain ⟨E, _, ⟨e⟩⟩ := exists_equiv_separableClosure K L
  have := NumberField.of_module_finite K E
  rw [e.quadraticIdeleClassCharacter_eq, e.finiteNormCharacter_eq,
    quadraticIdeleClassCharacter_eq_quadraticSign_globalArtinMap K E IsSepClosed.lift,
    IdeleClassGroup.ofAdicCompletion_apply, globalArtinMap_local, toMul_ofMul,
    finiteNormCharacter_apply]
/-- On an infinite completion the idele class character restricts to the local norm sign. -/
@[simp↓]
theorem quadraticIdeleClassCharacter_ofCompletion (v : InfinitePlace K) (x : v.Completionˣ) :
    quadraticIdeleClassCharacter K L (IdeleClassGroup.ofCompletion (𝓞 K) K v x) =
      infiniteNormCharacter K L v x := by
  obtain ⟨E, _, ⟨e⟩⟩ := exists_equiv_separableClosure K L
  have := NumberField.of_module_finite K E
  rw [e.quadraticIdeleClassCharacter_eq, e.infiniteNormCharacter_eq,
    quadraticIdeleClassCharacter_eq_quadraticSign_globalArtinMap K E IsSepClosed.lift,
    IdeleClassGroup.ofCompletion_apply, globalArtinMap_infiniteLocal, toMul_ofMul,
    infiniteNormCharacter_apply]
end TauCeti.ClassFieldTheory
