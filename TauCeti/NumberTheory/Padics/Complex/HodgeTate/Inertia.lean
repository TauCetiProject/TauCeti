/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Descent
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Twist
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.NumberTheory.Padics.Complex.CharacterPeriod
import TauCeti.FieldTheory.Galois.IsProfiniteGaloisGroup
import TauCeti.RingTheory.WittVector.PadicInt

/-!
# Invariants of characters with finite inertia image

Let `K` be a finite extension of `ℚ_p` in `PadicAlgCl p`, and let `η : G_K → Kˣ` be continuous.
If the image of inertia is finite, then the twisted action `g ⋅ y = η(g) g(y)` on `ℂ_p`
has a one-dimensional space of invariants over `K`. We use the canonical embedding of `K`
in `ℂ_p`. The representation in `PadicComplex.hodgeTateInvariants` is the line of `η⁻¹`,
since that construction takes semilinear maps *from* a representation. Evaluating a
nonzero invariant map gives a nonzero `y` satisfying `η(g) g(y) = y` for every `g ∈ G_K`.
Every invariant is a unique `K`-multiple of `y` by the fixed field theorem.

The Witt-vector unit of `TauCeti.PadicComplexInt.exists_period_of_character` gives a nonzero
period near the identity after Fontaine specialization. The scalar period computes the
Hodge–Tate jumps by `PadicComplex.hasHodgeTateJumps_of_period`. We descend from a neighbourhood
of the identity to the full group using `PadicComplex.hodgeTateJump_eq_finrank_hodgeTateInvariants`.

## References

* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009),
  Theorems 2.2.7 and 14.3.4, for the character criterion.
* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (1967), §3.3.
-/

public section

open Filter Topology PadicComplex UniformSpace.Completion TauCeti TauCeti.PadicComplexInt
open scoped WittVector

namespace ContinuousMonoidHom

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K]

omit [FiniteDimensional ℚ_[p] K] in
private theorem scalar_embedding_apply (x : K) :
    (algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap K (PadicAlgCl p)) x =
      ((x : PadicAlgCl p) : ℂ_[p]) := by
  rw [RingHom.comp_apply, IntermediateField.algebraMap_apply, PadicComplex.coe_eq]

omit [FiniteDimensional ℚ_[p] K] in
private theorem scalar_embedding_inv_apply
    (η : Gal(PadicAlgCl p/K) →ₜ* Kˣ) (g : Gal(PadicAlgCl p/K)) :
    let γ := (algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap K (PadicAlgCl p))
    let ν := (Units.map (algebraMap K (PadicAlgCl p)).toMonoidHom).comp η.toMonoidHom
    γ (η⁻¹ g : K) = algebraMap (PadicAlgCl p) ℂ_[p] (ν g⁻¹ : PadicAlgCl p) := by
  dsimp only
  rw [inv_apply, map_inv, MonoidHom.comp_apply, Units.coe_map_inv, RingHom.comp_apply,
    RingHom.coe_toMonoidHom, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]

private theorem map_unit_mul_inv {R S : Type*} [CommRing R] [CommRing S]
    (γ : R →+* S) (u : Rˣ) : γ (u : R) * γ ((u⁻¹ : Rˣ) : R) = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

omit [FiniteDimensional ℚ_[p] K] in
private theorem smul_scalar_embedding (g : Gal(PadicAlgCl p/K)) (x : K) :
    let γ := (algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap K (PadicAlgCl p))
    AlgEquiv.restrictScalarsHom ℚ_[p] g • γ x = γ x := by
  dsimp only
  rw [scalar_embedding_apply, AlgEquiv.restrictScalarsHom_apply,
    algEquiv_restrictScalars_smul, algEquiv_smul_coe_intermediateField]

omit [FiniteDimensional ℚ_[p] K] in
private theorem restrictScalarsHom_smul_eq (g : Gal(PadicAlgCl p/K)) (x : PadicAlgCl p) :
    AlgEquiv.restrictScalarsHom ℚ_[p] g • x = g • x := by
  simp only [AlgEquiv.smul_def, AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalars_apply]

omit [FiniteDimensional ℚ_[p] K] in
private theorem eventually_eq_one_of_restrictScalars_isFrob
    (η : Gal(PadicAlgCl p/K) →ₜ* Kˣ)
    (hη : (((PadicAlgCl.integerValuationSubring p).inertiaGroup
      Gal(PadicAlgCl p/K)).map η.toMonoidHom : Set Kˣ).Finite) :
    let j : Gal(PadicAlgCl p/K) →* Gal(PadicAlgCl p/ℚ_[p]) := AlgEquiv.restrictScalarsHom ℚ_[p]
    ∀ᶠ g : Gal(PadicAlgCl p/K) in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob Gal(PadicAlgCl p/ℚ_[p]) 1 (j g)⁻¹ →
        η g = 1 := by
  intro j
  let H := (PadicAlgCl.integerValuationSubring p).inertiaGroup Gal(PadicAlgCl p/K)
  let S : Set Kˣ := H.map η.toMonoidHom
  have hs : IsClosed (S \ {1}) := hη.sdiff.isClosed
  have h1 : (1 : Gal(PadicAlgCl p/K)) ∈ η ⁻¹' (S \ {1})ᶜ := by simp
  filter_upwards [(hs.isOpen_compl.preimage η.continuous).mem_nhds h1] with g hg
  intro h
  rw [← map_inv] at h
  have hgI : g⁻¹ ∈ H := by
    have hj : j g⁻¹ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
        Gal(PadicAlgCl p/ℚ_[p]) := (ValuationSubring.mem_inertiaGroup_iff _ _).2 h
    have hle := ValuationSubring.comap_inertiaGroup_le (f := RingHom.id (PadicAlgCl p))
      (φ := j) (fun σ x ↦ (restrictScalarsHom_smul_eq σ x).symm)
      (PadicAlgCl.integerValuationSubring p)
    rw [ValuationSubring.comap_id] at hle
    exact hle (Subgroup.mem_comap.2 hj)
  by_contra hn
  exact hg ⟨⟨g, H.inv_mem_iff.mp hgI, rfl⟩, hn⟩

/-- The inverse character of a continuous character with finite inertia image has the
single Hodge–Tate jump `0` at the given embedding of `K` into `ℂ_p`. -/
theorem hasHodgeTateJumps_inv_of_finite_inertia
    (η : Gal(PadicAlgCl p/K) →ₜ* Kˣ)
    (hη : (((PadicAlgCl.integerValuationSubring p).inertiaGroup
      Gal(PadicAlgCl p/K)).map η.toMonoidHom : Set Kˣ).Finite) :
    HasHodgeTateJumps (AlgEquiv.restrictScalarsHom ℚ_[p])
      (ContinuousRep.ofCharacter η⁻¹).toRepresentation
      ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap K (PadicAlgCl p))) {0} := by
  let j : Gal(PadicAlgCl p/K) →* Gal(PadicAlgCl p/ℚ_[p]) := AlgEquiv.restrictScalarsHom ℚ_[p]
  let γ := (algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap K (PadicAlgCl p))
  let : Algebra ℤ_[p] (_root_.WittVector p (PreTilt 𝓞_ℂ_[p] p)) :=
    (TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p)).toAlgebra
  have hj : IsOpenEmbedding j :=
    IsProfiniteGaloisGroup.isOpenEmbedding_of_smul_eq_smul (Ω := PadicAlgCl p)
      ℚ_[p] K j restrictScalarsHom_smul_eq
  let ν := (Units.map (algebraMap K (PadicAlgCl p)).toMonoidHom).comp η.toMonoidHom
  have hc : Continuous ν := (Continuous.units_map _ continuous_subtypeVal).comp η.continuous
  have hi : ∀ᶠ g : Gal(PadicAlgCl p/K) in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob Gal(PadicAlgCl p/ℚ_[p]) 1 (j g)⁻¹ →
        ν g = 1 := by
    filter_upwards [η.eventually_eq_one_of_restrictScalars_isFrob hη] with g hg
    intro h
    simp [ν, hg h]
  obtain ⟨O, z, hz, -, h⟩ := exists_period_of_character hj hc hi
  have ht : Tendsto j (𝓝 1) (𝓝 1) := by
    rw [← map_one j]
    exact hj.continuous.tendsto 1
  let y := fontaineThetaTensor O z
  have he : ∀ᶠ g in comap j (𝓝 1),
      γ (η⁻¹ g : K) * y = twist (-(0 : ℤ)) (j g).toRingEquiv * j g • y := by
    rw [← map_one j, ← hj.nhds_eq_comap]
    filter_upwards [h, ht.eventually (eventually_fontaineThetaTensor_mapTensor O z)] with g hg hg'
    obtain ⟨o, ho, ho'⟩ := hg
    rw [neg_zero, twist_zero, one_mul, scalar_embedding_inv_apply η g]
    unfold y
    rw [← hg', ho, map_mul, fontaineThetaTensor_one_tmul, ho']
  have hγ : ∀ x : K, ∀ᶠ g in comap j (𝓝 1), j g • γ x = γ x :=
    fun x ↦ (mem_range_coe_iff_eventually_smul_eq.mp
      ⟨(x : PadicAlgCl p), (scalar_embedding_apply x).symm⟩).comap j
  simpa only [Module.finrank_self, Multiset.replicate_one] using
    hasHodgeTateJumps_of_period (ρ := (ContinuousRep.ofCharacter η⁻¹).toRepresentation)
      (hj.isOpen_range.mem_nhds ⟨1, map_one _⟩) hγ (fun g ↦ (η⁻¹ g : K)) (hz.map _).ne_zero he
      (fun x ↦ Eventually.of_forall fun g ↦ ContinuousRep.ofCharacter_apply η⁻¹ g x)

/-- Global weight-zero invariant maps from the line of `η⁻¹` form a one-dimensional
`K`-space when `η` has finite inertia image. -/
theorem finrank_hodgeTateInvariants_inv_of_finite_inertia
    (η : Gal(PadicAlgCl p/K) →ₜ* Kˣ)
    (hη : (((PadicAlgCl.integerValuationSubring p).inertiaGroup
      Gal(PadicAlgCl p/K)).map η.toMonoidHom : Set Kˣ).Finite) :
    Module.finrank K (hodgeTateInvariants K (ContinuousRep.ofCharacter η⁻¹).toRepresentation
      ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap K (PadicAlgCl p))) 0) = 1 := by
  rw [← hodgeTateJump_eq_finrank_hodgeTateInvariants K _ _ smul_scalar_embedding]
  have h := η.hasHodgeTateJumps_inv_of_finite_inertia hη
  rw [hasHodgeTateJumps_iff] at h
  simpa using h 0

/-- If `η` has finite inertia image, `ℂ_p(η)` has a nonzero invariant for the full
Galois group, and each invariant for this action is a unique `K`-multiple of it. -/
theorem exists_invariant_generator_of_finite_inertia
    (η : Gal(PadicAlgCl p/K) →ₜ* Kˣ)
    (hη : (((PadicAlgCl.integerValuationSubring p).inertiaGroup
      Gal(PadicAlgCl p/K)).map η.toMonoidHom : Set Kˣ).Finite) :
    ∃ y : ℂ_[p], y ≠ 0 ∧
      (∀ g : Gal(PadicAlgCl p/K), (((η g : K) : PadicAlgCl p) : ℂ_[p]) * g • y = y) ∧
      ∀ z : ℂ_[p], (∀ g : Gal(PadicAlgCl p/K), (((η g : K) : PadicAlgCl p) : ℂ_[p]) * g • z = z) →
        ∃! c : K, z = ((c : PadicAlgCl p) : ℂ_[p]) * y := by
  let γ := (algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap K (PadicAlgCl p))
  have hdim := η.finrank_hodgeTateInvariants_inv_of_finite_inertia hη
  have hn : hodgeTateInvariants K (ContinuousRep.ofCharacter η⁻¹).toRepresentation γ 0 ≠ ⊥ :=
    Submodule.nontrivial_iff_ne_bot.mp (Module.nontrivial_of_finrank_eq_succ hdim)
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let e := RestrictScalars.addEquiv K (PadicAlgCl p) (K →ₛₗ[γ] ℂ_[p])
  obtain ⟨x, hx⟩ : ∃ x : K, e f x ≠ 0 := by
    by_contra! h
    exact hf' (e.injective (by rw [map_zero]; exact LinearMap.ext h))
  have hy (g : Gal(PadicAlgCl p/K)) : γ (η g : K) * g • e f x = e f x := by
    have ha : (ContinuousRep.ofCharacter η⁻¹).toRepresentation g x =
        (((η g)⁻¹ : Kˣ) : K) • x := by
      simp only [ContinuousRep.coe_toRepresentation, ContinuousRep.ofCharacter_apply,
        inv_apply, smul_eq_mul]
    have hg := mem_hodgeTateInvariants.mp hf g x
    rw [ha, map_smulₛₗ] at hg
    simp only [smul_eq_mul, neg_zero, twist_zero, one_mul,
      AlgEquiv.restrictScalarsHom_apply, algEquiv_restrictScalars_smul] at hg
    rw [← hg, ← mul_assoc, map_unit_mul_inv, one_mul]
  refine ⟨e f x, hx, ?_, fun z hz ↦ ?_⟩
  · simpa only [γ, scalar_embedding_apply] using hy
  simp only [← scalar_embedding_apply] at hz
  have hfix : z / e f x ∈ MulAction.fixedPoints Gal(PadicAlgCl p/K) ℂ_[p] := by
    intro g
    calc g • (z / e f x)
        = (g • z) / (g • e f x) := smul_div₀' g z (e f x)
      _ = z / e f x := by
        rw [← mul_div_mul_left _ _ ((map_ne_zero γ).mpr (η g).ne_zero), hz g, hy g]
  rw [fixedPoints_algEquiv_eq_range K] at hfix
  obtain ⟨c, hc⟩ := hfix
  have hs := (div_eq_iff hx).mp hc.symm
  refine ⟨c, hs, fun d hd ↦ γ.injective ?_⟩
  simp only [γ, scalar_embedding_apply]
  exact mul_right_cancel₀ hx (hd.symm.trans hs)

end ContinuousMonoidHom
