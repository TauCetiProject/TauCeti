/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuantumTorus.Basic
public import Mathlib.Algebra.Lie.OfAssociative

import TauCeti.Algebra.Polynomial.Laurent.Basic
import Mathlib.Tactic.Ring

/-!
# Commutators and functorial maps on based quantum tori

This module supplies the commutator identity and the lattice and coefficient homomorphisms for
`TauCeti.QuantumTorus R L u Λ`:

* For an alternating form `Λ`, the commutator of normalized monomials is
  `[z^a, z^b] = (u ^ Λ(a, b) - u ^ (-Λ(a, b))) • z^(a + b)`.
* A form-preserving additive homomorphism `f : L →+ L'` induces an `R`-algebra homomorphism
  `TauCeti.QuantumTorus.mapLattice`, and an additive equivalence induces
  `TauCeti.QuantumTorus.mapLatticeEquiv`.
* A ring homomorphism `φ : R →+* S` sending `u` to `u'` induces a ring homomorphism
  `TauCeti.QuantumTorus.mapRingHom` acting coefficientwise in the monomial basis and commuting with
  `mapLattice`.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(iii), for the twisted group algebra and its commutator.
-/

public section

namespace TauCeti.QuantumTorus

section Commutator

variable {R L : Type*} [CommRing R] [AddCommGroup L] {u : Rˣ}
  {Λ : LinearMap.BilinForm ℤ L}

/-- The commutator of two normalized monomials for an alternating form `Λ`. -/
theorem monomial_mul_sub_mul_monomial (hΛ : Λ.IsAlt) (a b : L) :
    monomial u Λ a * monomial u Λ b - monomial u Λ b * monomial u Λ a =
      (((u ^ Λ a b : Rˣ) : R) - ((u ^ (-Λ a b) : Rˣ) : R)) • monomial u Λ (a + b) := by
  rw [monomial_mul_monomial, monomial_mul_monomial, hΛ.neg_eq a b, add_comm b a, sub_smul]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The Lie bracket of two normalized monomials for an alternating form `Λ`. -/
theorem lie_monomial_monomial (hΛ : Λ.IsAlt) (a b : L) :
    ⁅monomial u Λ a, monomial u Λ b⁆ =
      (((u ^ Λ a b : Rˣ) : R) - ((u ^ (-Λ a b) : Rˣ) : R)) • monomial u Λ (a + b) :=
  monomial_mul_sub_mul_monomial hΛ a b

end Commutator

section RingHomExt

variable {R L B : Type*} [CommSemiring R] [AddCommGroup L] {u : Rˣ}
  {Λ : LinearMap.BilinForm ℤ L} [Semiring B]

/-- Two ring homomorphisms out of a based quantum torus coincide when they agree on scalars
and on all normalized monomials. -/
theorem ringHom_ext {f g : QuantumTorus R L u Λ →+* B}
    (hr : ∀ r : R, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hm : ∀ a : L, f (monomial u Λ a) = g (monomial u Λ a)) : f = g := by
  ext x
  obtain ⟨c, rfl⟩ := (basis u Λ).repr.symm.surjective x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h1 h2 => simp only [map_add, h1, h2]
  | single a r =>
    simp only [Module.Basis.repr_symm_apply, Finsupp.linearCombination_single, basis_apply,
      Algebra.smul_def, map_mul, hr, hm]

end RingHomExt

section LatticeMap

variable {R L L' L'' : Type*} [CommSemiring R] [AddCommGroup L] [AddCommGroup L']
  [AddCommGroup L''] (u : Rˣ) {Λ : LinearMap.BilinForm ℤ L}
  {Λ' : LinearMap.BilinForm ℤ L'} {Λ'' : LinearMap.BilinForm ℤ L''}

/-- A form-preserving additive map of exponent groups induces an algebra homomorphism on
based quantum tori. -/
noncomputable def mapLattice (f : L →+ L') (hf : ∀ a b, Λ' (f a) (f b) = Λ a b) :
    QuantumTorus R L u Λ →ₐ[R] QuantumTorus R L' u Λ' :=
  lift u Λ (fun a ↦ monomial u Λ' (f a)) (by simp) fun a b ↦ by
    rw [monomial_mul_monomial, map_add, hf]

@[simp]
theorem mapLattice_monomial (f : L →+ L') (hf : ∀ a b, Λ' (f a) (f b) = Λ a b) (a : L) :
    mapLattice u f hf (monomial u Λ a) = monomial u Λ' (f a) :=
  lift_monomial ..

/-- Mapping along the identity homomorphism gives the identity algebra homomorphism. -/
@[simp]
theorem mapLattice_id :
    mapLattice u (AddMonoidHom.id L) (fun _ _ ↦ rfl) = AlgHom.id R (QuantumTorus R L u Λ) := by
  ext a
  simp

/-- Lattice maps compose functorially. -/
theorem mapLattice_comp (g : L' →+ L'') (hg : ∀ a b, Λ'' (g a) (g b) = Λ' a b)
    (f : L →+ L') (hf : ∀ a b, Λ' (f a) (f b) = Λ a b) :
    (mapLattice u g hg).comp (mapLattice u f hf) =
      mapLattice u (g.comp f) (fun a b ↦ (hg (f a) (f b)).trans (hf a b)) := by
  ext a
  simp

/-- When the lattice map is injective, the basis coefficient at `f a` is the source coefficient
at `a`. -/
@[simp]
theorem basis_repr_mapLattice_apply {f : L →+ L'} (hf : ∀ a b, Λ' (f a) (f b) = Λ a b)
    (hfinj : Function.Injective f) (x : QuantumTorus R L u Λ) (a : L) :
    (basis u Λ').repr (mapLattice u f hf x) (f a) = (basis u Λ).repr x a := by
  obtain ⟨c, rfl⟩ := (basis u Λ).repr.symm.surjective x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h1 h2 => simp only [map_add, Finsupp.add_apply, h1, h2]
  | single b r =>
    classical
    simp only [Module.Basis.repr_symm_apply, Finsupp.linearCombination_single, basis_apply,
      map_smul, mapLattice_monomial, basis_repr_monomial, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_apply, hfinj.eq_iff]

/-- Every coefficient outside the range of `f` vanishes in the image of `mapLattice`. -/
theorem basis_repr_mapLattice_of_notMem_range {f : L →+ L'}
    (hf : ∀ a b, Λ' (f a) (f b) = Λ a b) (x : QuantumTorus R L u Λ) {b : L'}
    (hb : b ∉ Set.range f) :
    (basis u Λ').repr (mapLattice u f hf x) b = 0 := by
  obtain ⟨c, rfl⟩ := (basis u Λ).repr.symm.surjective x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h1 h2 => simp only [map_add, Finsupp.add_apply, h1, h2, add_zero]
  | single a r =>
    have hne : f a ≠ b := fun h ↦ hb ⟨a, h⟩
    simp [hne]

/-- An injective form-preserving lattice map induces an injective algebra homomorphism. -/
theorem mapLattice_injective {f : L →+ L'} (hf : ∀ a b, Λ' (f a) (f b) = Λ a b)
    (hfinj : Function.Injective f) :
    Function.Injective (mapLattice (R := R) u f hf) := by
  intro x y hxy
  apply (basis u Λ).repr.injective
  ext a
  rw [← basis_repr_mapLattice_apply u hf hfinj x a, hxy,
    basis_repr_mapLattice_apply u hf hfinj y a]

/-- A surjective form-preserving lattice map induces a surjective algebra homomorphism. -/
theorem mapLattice_surjective {f : L →+ L'} (hf : ∀ a b, Λ' (f a) (f b) = Λ a b)
    (hfsurj : Function.Surjective f) :
    Function.Surjective (mapLattice (R := R) u f hf) := by
  intro y
  obtain ⟨c, rfl⟩ := (basis u Λ').repr.symm.surjective y
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add _ _ h1 h2 =>
    obtain ⟨x1, hx1⟩ := h1
    obtain ⟨x2, hx2⟩ := h2
    exact ⟨x1 + x2, by simp [hx1, hx2]⟩
  | single b r =>
    obtain ⟨a, rfl⟩ := hfsurj b
    exact ⟨r • monomial u Λ a, by simp⟩

/-- A form-preserving additive equivalence induces an algebra isomorphism of based quantum
tori. -/
noncomputable def mapLatticeEquiv (e : L ≃+ L') (he : ∀ a b, Λ' (e a) (e b) = Λ a b) :
    QuantumTorus R L u Λ ≃ₐ[R] QuantumTorus R L' u Λ' :=
  AlgEquiv.ofAlgHom (mapLattice u e.toAddMonoidHom he)
    (mapLattice u e.symm.toAddMonoidHom fun a b ↦ by
      simpa only [AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply] using
        (he (e.symm a) (e.symm b)).symm)
    (by ext b; simp) (by ext a; simp)

@[simp]
theorem toAlgHom_mapLatticeEquiv (e : L ≃+ L') (he : ∀ a b, Λ' (e a) (e b) = Λ a b) :
    (mapLatticeEquiv u e he).toAlgHom = mapLattice u e.toAddMonoidHom he :=
  (rfl)

@[simp]
theorem mapLatticeEquiv_monomial (e : L ≃+ L') (he : ∀ a b, Λ' (e a) (e b) = Λ a b) (a : L) :
    mapLatticeEquiv u e he (monomial u Λ a) = monomial u Λ' (e a) :=
  mapLattice_monomial u e.toAddMonoidHom he a

@[simp]
theorem mapLatticeEquiv_symm_monomial (e : L ≃+ L') (he : ∀ a b, Λ' (e a) (e b) = Λ a b)
    (b : L') :
    (mapLatticeEquiv u e he).symm (monomial u Λ' b) = monomial u Λ (e.symm b) :=
  mapLattice_monomial u e.symm.toAddMonoidHom _ b

end LatticeMap

section CoefficientMap

variable {R S T L : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
  [AddCommGroup L] {u : Rˣ} {u' : Sˣ} {u'' : Tˣ}

-- Scalar action on the target torus along `φ : R →+* S`.
private noncomputable abbrev coeffMapAlgebra (φ : R →+* S) (u' : Sˣ)
    (Λ : LinearMap.BilinForm ℤ L) :
    Algebra R (QuantumTorus S L u' Λ) :=
  ((algebraMap S (QuantumTorus S L u' Λ)).comp φ).toAlgebra'
    (fun r x ↦ Algebra.commutes (φ r) x)

private noncomputable def mapAlgHom (Λ : LinearMap.BilinForm ℤ L) (φ : R →+* S)
    (hφ : φ (u : R) = u') :
    letI := coeffMapAlgebra φ u' Λ
    QuantumTorus R L u Λ →ₐ[R] QuantumTorus S L u' Λ := by
  letI := coeffMapAlgebra φ u' Λ
  refine lift u Λ (fun a ↦ monomial u' Λ a) (by rw [monomial_zero]) fun a b ↦ ?_
  have hunit : Units.map (φ : R →* S) u = u' := Units.ext hφ
  have hval : φ ((u ^ Λ a b : Rˣ) : R) = ((u' ^ Λ a b : Sˣ) : S) := by
    calc
      φ ((u ^ Λ a b : Rˣ) : R) = ((Units.map (φ : R →* S) (u ^ Λ a b) : Sˣ) : S) := rfl
      _ = ((u' ^ Λ a b : Sˣ) : S) := by rw [map_zpow, hunit]
  rw [monomial_mul_monomial, Algebra.smul_def, Algebra.smul_def, ← hval]
  rfl

/-- A coefficient ring homomorphism sending `u` to `u'` induces a ring homomorphism on based
quantum tori, acting coefficientwise in the normalized monomial basis. -/
noncomputable def mapRingHom (Λ : LinearMap.BilinForm ℤ L) (φ : R →+* S) (hφ : φ (u : R) = u') :
    QuantumTorus R L u Λ →+* QuantumTorus S L u' Λ :=
  @AlgHom.toRingHom _ _ _ _ _ _ _ (coeffMapAlgebra φ u' Λ) (mapAlgHom Λ φ hφ)

@[simp]
theorem mapRingHom_monomial (Λ : LinearMap.BilinForm ℤ L) (φ : R →+* S) (hφ : φ (u : R) = u')
    (a : L) :
    mapRingHom Λ φ hφ (monomial u Λ a) = monomial u' Λ a := by
  let _ : Algebra R (QuantumTorus S L u' Λ) := coeffMapAlgebra φ u' Λ
  unfold mapRingHom mapAlgHom
  exact lift_monomial (B := QuantumTorus S L u' Λ) (fun b ↦ monomial u' Λ b) _ _ a

@[simp]
theorem mapRingHom_algebraMap (Λ : LinearMap.BilinForm ℤ L) (φ : R →+* S) (hφ : φ (u : R) = u')
    (r : R) :
    mapRingHom Λ φ hφ (algebraMap R (QuantumTorus R L u Λ) r) =
      algebraMap S (QuantumTorus S L u' Λ) (φ r) := by
  let _ : Algebra R (QuantumTorus S L u' Λ) := coeffMapAlgebra φ u' Λ
  exact (mapAlgHom Λ φ hφ).commutes r

/-- Coefficient maps are `φ`-semilinear. -/
theorem mapRingHom_smul (Λ : LinearMap.BilinForm ℤ L) (φ : R →+* S) (hφ : φ (u : R) = u')
    (r : R) (x : QuantumTorus R L u Λ) :
    mapRingHom Λ φ hφ (r • x) = φ r • mapRingHom Λ φ hφ x := by
  rw [Algebra.smul_def, map_mul, mapRingHom_algebraMap, Algebra.smul_def]

/-- The basis coefficients of `mapRingHom` are the images under `φ` of the input
coefficients. -/
@[simp]
theorem basis_repr_mapRingHom (Λ : LinearMap.BilinForm ℤ L) (φ : R →+* S) (hφ : φ (u : R) = u')
    (x : QuantumTorus R L u Λ) (a : L) :
    (basis u' Λ).repr (mapRingHom Λ φ hφ x) a = φ ((basis u Λ).repr x a) := by
  obtain ⟨c, rfl⟩ := (basis u Λ).repr.symm.surjective x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h1 h2 => simp only [map_add, Finsupp.add_apply, h1, h2]
  | single b r =>
    classical
    simp [mapRingHom_smul, Finsupp.single_apply, apply_ite φ]

/-- The identity coefficient map induces the identity on the quantum torus. -/
@[simp]
theorem mapRingHom_id (Λ : LinearMap.BilinForm ℤ L) :
    mapRingHom Λ (RingHom.id R) (rfl : RingHom.id R (u : R) = u) =
      RingHom.id (QuantumTorus R L u Λ) := by
  apply ringHom_ext <;> simp

/-- Coefficient maps compose functorially. -/
theorem mapRingHom_comp (Λ : LinearMap.BilinForm ℤ L) (ψ : S →+* T) (hψ : ψ (u' : S) = u'')
    (φ : R →+* S) (hφ : φ (u : R) = u') :
    (mapRingHom Λ ψ hψ).comp (mapRingHom Λ φ hφ) =
      mapRingHom Λ (ψ.comp φ) (by simp [hφ, hψ]) := by
  apply ringHom_ext <;> simp

/-- An injective coefficient map induces an injective map on based quantum tori. -/
theorem mapRingHom_injective (Λ : LinearMap.BilinForm ℤ L) {φ : R →+* S} (hφ : φ (u : R) = u')
    (hφinj : Function.Injective φ) :
    Function.Injective (mapRingHom Λ φ hφ) := by
  intro x y hxy
  apply (basis u Λ).repr.injective
  ext a
  apply hφinj
  rw [← basis_repr_mapRingHom Λ φ hφ x a, hxy, basis_repr_mapRingHom Λ φ hφ y a]

/-- A surjective coefficient map induces a surjective map on based quantum tori. -/
theorem mapRingHom_surjective (Λ : LinearMap.BilinForm ℤ L) {φ : R →+* S} (hφ : φ (u : R) = u')
    (hφsurj : Function.Surjective φ) :
    Function.Surjective (mapRingHom Λ φ hφ) := by
  intro y
  obtain ⟨c, rfl⟩ := (basis u' Λ).repr.symm.surjective y
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add _ _ h1 h2 =>
    obtain ⟨x1, hx1⟩ := h1
    obtain ⟨x2, hx2⟩ := h2
    exact ⟨x1 + x2, by simp [hx1, hx2]⟩
  | single a s =>
    obtain ⟨r, rfl⟩ := hφsurj s
    exact ⟨r • monomial u Λ a, by simp [mapRingHom_smul]⟩

/-- Coefficient maps and lattice maps commute. -/
theorem mapRingHom_mapLattice {L' : Type*} [AddCommGroup L'] {Λ : LinearMap.BilinForm ℤ L}
    {Λ' : LinearMap.BilinForm ℤ L'} (φ : R →+* S) (hφ : φ (u : R) = u')
    (f : L →+ L') (hf : ∀ a b, Λ' (f a) (f b) = Λ a b) :
    (mapRingHom Λ' φ hφ).comp (mapLattice u f hf).toRingHom =
      (mapLattice u' f hf).toRingHom.comp (mapRingHom Λ φ hφ) := by
  apply ringHom_ext <;> simp

/-- Elementwise commutation of coefficient maps and lattice maps. -/
theorem mapRingHom_mapLattice_apply {L' : Type*} [AddCommGroup L'] {Λ : LinearMap.BilinForm ℤ L}
    {Λ' : LinearMap.BilinForm ℤ L'} (φ : R →+* S) (hφ : φ (u : R) = u')
    (f : L →+ L') (hf : ∀ a b, Λ' (f a) (f b) = Λ a b) (x : QuantumTorus R L u Λ) :
    mapRingHom Λ' φ hφ (mapLattice u f hf x) = mapLattice u' f hf (mapRingHom Λ φ hφ x) :=
  RingHom.congr_fun (mapRingHom_mapLattice φ hφ f hf) x

end CoefficientMap

end TauCeti.QuantumTorus

section Checks

open TauCeti TauCeti.QuantumTorus LaurentPolynomial

private def detBilin : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun a b ↦ a.1 * b.2 - a.2 * b.1)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)

private theorem detBilin_isAlt : detBilin.IsAlt :=
  fun a ↦ by simp [detBilin, mul_comm]

-- Commutator check: `z^{e₁} z^{e₂} = q z^{e₁+e₂}`, `z^{e₂} z^{e₁} = q⁻¹ z^{e₁+e₂}`,
-- and `[z^{e₁}, z^{e₂}] = (q - q⁻¹) z^{e₁+e₂}`.
example {R : Type*} [CommRing R] (q : Rˣ) :
    let e₁ : ℤ × ℤ := (1, 0)
    let e₂ : ℤ × ℤ := (0, 1)
    monomial q detBilin e₁ * monomial q detBilin e₂ = (q : R) • monomial q detBilin (e₁ + e₂) ∧
    monomial q detBilin e₂ * monomial q detBilin e₁ =
      ((q⁻¹ : Rˣ) : R) • monomial q detBilin (e₁ + e₂) ∧
    monomial q detBilin e₁ * monomial q detBilin e₂ -
      monomial q detBilin e₂ * monomial q detBilin e₁ =
      ((q : R) - ((q⁻¹ : Rˣ) : R)) • monomial q detBilin (e₁ + e₂) := by
  intro e₁ e₂
  have h12 : detBilin e₁ e₂ = 1 := by simp [detBilin, e₁, e₂]
  have h21 : detBilin e₂ e₁ = -1 := by simp [detBilin, e₁, e₂]
  refine ⟨?_, ?_, ?_⟩
  · simp [h12]
  · simp [h21, add_comm]
  · simpa [h12] using monomial_mul_sub_mul_monomial (u := q) detBilin_isAlt e₁ e₂

-- Evaluation `q ↦ 1` on `k[q, q⁻¹]` lands in the untwisted algebra where commutators vanish.
example {k : Type*} [CommRing k] (a b : ℤ × ℤ) :
    let ev : k[T;T⁻¹] →+* k := (laurentEval (1 : kˣ)).toRingHom
    have hev : ev ((genericUnit k : k[T;T⁻¹]ˣ) : k[T;T⁻¹]) = ((1 : kˣ) : k) := by
      simp [ev, genericUnit_val]
    mapRingHom detBilin ev hev
        (monomial (genericUnit k) detBilin a * monomial (genericUnit k) detBilin b -
          monomial (genericUnit k) detBilin b * monomial (genericUnit k) detBilin a) = 0 := by
  intro ev hev
  rw [monomial_mul_sub_mul_monomial (u := genericUnit k) detBilin_isAlt a b,
    mapRingHom_smul, map_sub]
  have hz (n : ℤ) : ev (((genericUnit k ^ n : (k[T;T⁻¹])ˣ) : k[T;T⁻¹])) = 1 := by
    have hunit : Units.map (ev : k[T;T⁻¹] →* k) (genericUnit k) = 1 := Units.ext hev
    calc
      ev (((genericUnit k ^ n : (k[T;T⁻¹])ˣ) : k[T;T⁻¹])) =
          ((Units.map (ev : k[T;T⁻¹] →* k) (genericUnit k ^ n) : kˣ) : k) := rfl
      _ = 1 := by rw [map_zpow, hunit, one_zpow, Units.val_one]
  rw [hz, hz, sub_self, zero_smul]

end Checks
