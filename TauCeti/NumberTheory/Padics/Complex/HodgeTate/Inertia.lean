/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Descent
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Twist
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic
import TauCeti.Algebra.Algebra.Tower
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.NumberTheory.Padics.Complex.CharacterPeriod
import TauCeti.FieldTheory.Galois.IsProfiniteGaloisGroup
import TauCeti.RingTheory.WittVector.PadicInt

/-!
# Invariants of characters with finite inertia image

Let `K` be a finite extension of `ℚ_p` in `PadicAlgCl p`, and let `η : G_K → Kˣ` be continuous.
If the image of inertia is finite, then the twisted action `g ⋅ y = η(g) g(y)` on `ℂ_p`
has a one-dimensional space of invariants over `K`. We use the canonical embedding of `K`
in `ℂ_p` given by `PadicComplex.intermediateFieldEmbedding`.
The representation in `PadicComplex.hodgeTateInvariants` is the line of `η⁻¹`,
since that construction takes semilinear maps *from* a representation. Evaluating a
nonzero invariant map gives a nonzero `y` satisfying `η(g) g(y) = y` for every `g ∈ G_K`.
Every invariant is a unique `K`-multiple of `y` by the fixed field theorem.

The Witt-vector unit of `TauCeti.PadicComplexInt.exists_period_of_character` gives a nonzero
period near the identity after Fontaine specialization. The scalar period computes the
Hodge–Tate jumps by `PadicComplex.hasHodgeTateJumps_of_period`. We descend from a neighbourhood
of the identity to the full group using `PadicComplex.hodgeTateJump_eq_finrank_hodgeTateInvariants`.

## Main results

* `MonoidHom.existsUnique_mul_eq_of_forall_mul_smul_eq`: a nonzero twisted invariant spans
  all invariants for a multiplicative character.
* `ContinuousMonoidHom.hasHodgeTateJumps_inv_of_finite_map_inertiaGroup`: the inverse character
  has the single Hodge–Tate jump `0`.
* `ContinuousMonoidHom.finrank_hodgeTateInvariants_inv_of_finite_map_inertiaGroup`: the space
  of invariant maps has dimension one.
* `ContinuousMonoidHom.exists_invariant_generator_of_finite_map_inertiaGroup`: a nonzero
  invariant exists and generates all invariants.

## References

* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009),
  Theorems 2.2.7 and 14.3.4, for the character criterion.
* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (1967), §3.3.
-/

public section

open Filter Topology PadicComplex UniformSpace.Completion TauCeti TauCeti.PadicComplexInt
open scoped WittVector

namespace MonoidHom

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K]

/-- A nonzero invariant for the action twisted by a multiplicative character spans all its
invariants over `K`: the ratio of two invariant elements is fixed by the Galois group. -/
theorem existsUnique_mul_eq_of_forall_mul_smul_eq (η : Gal(PadicAlgCl p/K) →* Kˣ)
    {y z : ℂ_[p]} (hy0 : y ≠ 0)
    (hy : ∀ g : Gal(PadicAlgCl p/K), (((η g : K) : PadicAlgCl p) : ℂ_[p]) * g • y = y)
    (hz : ∀ g : Gal(PadicAlgCl p/K), (((η g : K) : PadicAlgCl p) : ℂ_[p]) * g • z = z) :
    ∃! c : K, z = ((c : PadicAlgCl p) : ℂ_[p]) * y := by
  simp only [← intermediateFieldEmbedding_apply] at hy hz
  have hfix : z / y ∈ MulAction.fixedPoints Gal(PadicAlgCl p/K) ℂ_[p] := by
    intro g
    calc g • (z / y) = (g • z) / (g • y) := smul_div₀' g z y
      _ = z / y := by
        rw [← mul_div_mul_left _ _ ((map_ne_zero (intermediateFieldEmbedding K)).mpr
          (η g).ne_zero), hz g, hy g]
  rw [fixedPoints_algEquiv_eq_range K] at hfix
  obtain ⟨c, hc⟩ := hfix
  have hs := (div_eq_iff hy0).mp hc.symm
  refine ⟨c, hs, fun d hd ↦ (intermediateFieldEmbedding K).injective ?_⟩
  simp only [intermediateFieldEmbedding_apply]
  exact mul_right_cancel₀ hy0 (hd.symm.trans hs)

end MonoidHom

namespace ContinuousMonoidHom

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

/-- Extend the values of a character to units of the algebraic closure. -/
private noncomputable def scalarCharacter (η : Gal(PadicAlgCl p/K) →ₜ* Kˣ) :
    Gal(PadicAlgCl p/K) →* (PadicAlgCl p)ˣ :=
  (Units.map (algebraMap K (PadicAlgCl p)).toMonoidHom).comp η.toMonoidHom

private theorem scalar_embedding_inv_apply
    (η : Gal(PadicAlgCl p/K) →ₜ* Kˣ) (g : Gal(PadicAlgCl p/K)) :
    intermediateFieldEmbedding K (η⁻¹ g : K) =
      algebraMap (PadicAlgCl p) ℂ_[p] (η.scalarCharacter g⁻¹ : PadicAlgCl p) := by
  simp [scalarCharacter, inv_apply, PadicComplex.coe_eq]

private theorem eventually_eq_one_of_restrictScalars_isFrob
    (η : Gal(PadicAlgCl p/K) →ₜ* Kˣ)
    (hη : (((PadicAlgCl.integerValuationSubring p).inertiaGroup
      Gal(PadicAlgCl p/K)).map η.toMonoidHom : Set Kˣ).Finite) :
    ∀ᶠ g : Gal(PadicAlgCl p/K) in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob Gal(PadicAlgCl p/ℚ_[p]) 1
        (AlgEquiv.restrictScalarsHom ℚ_[p] g)⁻¹ → η g = 1 := by
  let H := (PadicAlgCl.integerValuationSubring p).inertiaGroup Gal(PadicAlgCl p/K)
  let S : Set Kˣ := H.map η.toMonoidHom
  have hs : IsClosed (S \ {1}) := hη.sdiff.isClosed
  have h1 : (1 : Gal(PadicAlgCl p/K)) ∈ η ⁻¹' (S \ {1})ᶜ := by simp
  filter_upwards [(hs.isOpen_compl.preimage η.continuous).mem_nhds h1] with g hg
  intro h
  rw [← map_inv] at h
  have hgI : g⁻¹ ∈ H := by
    have hj : AlgEquiv.restrictScalarsHom ℚ_[p] g⁻¹ ∈
        (PadicAlgCl.integerValuationSubring p).inertiaGroup Gal(PadicAlgCl p/ℚ_[p]) :=
      (ValuationSubring.mem_inertiaGroup_iff _ _).2 h
    have hle := ValuationSubring.comap_inertiaGroup_le (f := RingHom.id (PadicAlgCl p))
      (φ := (AlgEquiv.restrictScalarsHom ℚ_[p] : Gal(PadicAlgCl p/K) →* Gal(PadicAlgCl p/ℚ_[p])))
      (fun σ x ↦ (AlgEquiv.restrictScalarsHom_smul (R := ℚ_[p]) σ x).symm)
      (PadicAlgCl.integerValuationSubring p)
    rw [ValuationSubring.comap_id] at hle
    exact hle (Subgroup.mem_comap.2 hj)
  by_contra hn
  exact hg ⟨⟨g, H.inv_mem_iff.mp hgI, rfl⟩, hn⟩

variable [FiniteDimensional ℚ_[p] K]

/-- The inverse character of a continuous character with finite inertia image has the
single Hodge–Tate jump `0` at the given embedding of `K` into `ℂ_p`. -/
theorem hasHodgeTateJumps_inv_of_finite_map_inertiaGroup
    (η : Gal(PadicAlgCl p/K) →ₜ* Kˣ)
    (hη : (((PadicAlgCl.integerValuationSubring p).inertiaGroup
      Gal(PadicAlgCl p/K)).map η.toMonoidHom : Set Kˣ).Finite) :
    HasHodgeTateJumps (AlgEquiv.restrictScalarsHom ℚ_[p])
      (ContinuousRep.ofCharacter η⁻¹).toRepresentation
      (intermediateFieldEmbedding K) {0} := by
  let j : Gal(PadicAlgCl p/K) →* Gal(PadicAlgCl p/ℚ_[p]) := AlgEquiv.restrictScalarsHom ℚ_[p]
  let : Algebra ℤ_[p] (_root_.WittVector p (PreTilt 𝓞_ℂ_[p] p)) :=
    (TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p)).toAlgebra
  have hj : IsOpenEmbedding j :=
    IsProfiniteGaloisGroup.isOpenEmbedding_of_smul_eq_smul (Ω := PadicAlgCl p)
      ℚ_[p] K j (AlgEquiv.restrictScalarsHom_smul (R := ℚ_[p]))
  have hc : Continuous η.scalarCharacter :=
    (Continuous.units_map _ continuous_subtypeVal).comp η.continuous
  have hi : ∀ᶠ g : Gal(PadicAlgCl p/K) in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob Gal(PadicAlgCl p/ℚ_[p]) 1 (j g)⁻¹ →
        η.scalarCharacter g = 1 := by
    filter_upwards [η.eventually_eq_one_of_restrictScalars_isFrob hη] with g hg
    intro h
    simp [scalarCharacter, hg h]
  obtain ⟨O, z, hz, -, h⟩ := exists_period_of_character hj hc hi
  have ht : Tendsto j (𝓝 1) (𝓝 1) := by
    rw [← map_one j]
    exact hj.continuous.tendsto 1
  have he : ∀ᶠ g in comap j (𝓝 1),
      intermediateFieldEmbedding K (η⁻¹ g : K) * fontaineThetaTensor O z =
        twist (-(0 : ℤ)) (j g).toRingEquiv * j g • fontaineThetaTensor O z := by
    rw [← map_one j, ← hj.nhds_eq_comap]
    filter_upwards [h, ht.eventually (eventually_fontaineThetaTensor_mapTensor O z)] with g hg hg'
    obtain ⟨o, ho, ho'⟩ := hg
    rw [neg_zero, twist_zero, one_mul, scalar_embedding_inv_apply η g]
    rw [← hg', ho, map_mul, fontaineThetaTensor_one_tmul, ho']
  have hγ : ∀ x : K, ∀ᶠ g in comap j (𝓝 1),
      j g • intermediateFieldEmbedding K x = intermediateFieldEmbedding K x :=
    fun x ↦ Eventually.of_forall fun g ↦
      restrictScalarsHom_smul_intermediateFieldEmbedding g x
  simpa only [Module.finrank_self, Multiset.replicate_one] using
    hasHodgeTateJumps_of_period (ρ := (ContinuousRep.ofCharacter η⁻¹).toRepresentation)
      (hj.isOpen_range.mem_nhds ⟨1, map_one _⟩) hγ (fun g ↦ (η⁻¹ g : K)) (hz.map _).ne_zero he
      (fun x ↦ Eventually.of_forall fun g ↦ ContinuousRep.ofCharacter_apply η⁻¹ g x)

/-- Global weight-zero invariant maps from the line of `η⁻¹` form a one-dimensional
`K`-space when `η` has finite inertia image. -/
theorem finrank_hodgeTateInvariants_inv_of_finite_map_inertiaGroup
    (η : Gal(PadicAlgCl p/K) →ₜ* Kˣ)
    (hη : (((PadicAlgCl.integerValuationSubring p).inertiaGroup
      Gal(PadicAlgCl p/K)).map η.toMonoidHom : Set Kˣ).Finite) :
    Module.finrank K (hodgeTateInvariants K (ContinuousRep.ofCharacter η⁻¹).toRepresentation
      (intermediateFieldEmbedding K) 0) = 1 := by
  rw [← hodgeTateJump_eq_finrank_hodgeTateInvariants K _ _
    restrictScalarsHom_smul_intermediateFieldEmbedding]
  have h := η.hasHodgeTateJumps_inv_of_finite_map_inertiaGroup hη
  rw [hasHodgeTateJumps_iff] at h
  simpa using h 0

/-- If `η` has finite inertia image, `ℂ_p(η)` has a nonzero invariant for the full
Galois group, and each invariant for this action is a unique `K`-multiple of it. -/
theorem exists_invariant_generator_of_finite_map_inertiaGroup
    (η : Gal(PadicAlgCl p/K) →ₜ* Kˣ)
    (hη : (((PadicAlgCl.integerValuationSubring p).inertiaGroup
      Gal(PadicAlgCl p/K)).map η.toMonoidHom : Set Kˣ).Finite) :
    ∃ y : ℂ_[p], y ≠ 0 ∧
      (∀ g : Gal(PadicAlgCl p/K), (((η g : K) : PadicAlgCl p) : ℂ_[p]) * g • y = y) ∧
      ∀ z : ℂ_[p], (∀ g : Gal(PadicAlgCl p/K), (((η g : K) : PadicAlgCl p) : ℂ_[p]) * g • z = z) →
        ∃! c : K, z = ((c : PadicAlgCl p) : ℂ_[p]) * y := by
  have hdim := η.finrank_hodgeTateInvariants_inv_of_finite_map_inertiaGroup hη
  have hn : hodgeTateInvariants K (ContinuousRep.ofCharacter η⁻¹).toRepresentation
      (intermediateFieldEmbedding K) 0 ≠ ⊥ :=
    Submodule.nontrivial_iff_ne_bot.mp (Module.nontrivial_of_finrank_eq_succ hdim)
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let e := RestrictScalars.addEquiv K (PadicAlgCl p) (K →ₛₗ[intermediateFieldEmbedding K] ℂ_[p])
  obtain ⟨x, hx⟩ : ∃ x : K, e f x ≠ 0 := by
    by_contra! h
    exact hf' (e.injective (by rw [map_zero]; exact LinearMap.ext h))
  have hy (g : Gal(PadicAlgCl p/K)) :
      intermediateFieldEmbedding K (η g : K) * g • e f x = e f x := by
    have ha : (ContinuousRep.ofCharacter η⁻¹).toRepresentation g x =
        (((η g)⁻¹ : Kˣ) : K) • x := by
      simp only [ContinuousRep.coe_toRepresentation, ContinuousRep.ofCharacter_apply,
        inv_apply, smul_eq_mul]
    have hg := mem_hodgeTateInvariants.mp hf g x
    rw [ha, map_smulₛₗ] at hg
    simp only [smul_eq_mul, neg_zero, twist_zero, one_mul,
      AlgEquiv.restrictScalarsHom_apply, algEquiv_restrictScalars_smul] at hg
    rw [← hg, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  have hy' : ∀ g : Gal(PadicAlgCl p/K),
      (((η g : K) : PadicAlgCl p) : ℂ_[p]) * g • e f x = e f x := by
    simpa only [intermediateFieldEmbedding_apply] using hy
  exact ⟨e f x, hx, hy', fun z hz ↦
    η.toMonoidHom.existsUnique_mul_eq_of_forall_mul_smul_eq hx hy' hz⟩

end ContinuousMonoidHom
