/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuantumTorus.Basic

/-!
# Functorial maps on based quantum tori

This module supplies the lattice and coefficient homomorphisms for
`TauCeti.QuantumTorus R L u Λ`:

* A form-preserving additive homomorphism `f : L →+ L'` induces an `R`-algebra homomorphism
  `TauCeti.QuantumTorus.mapLattice`, and an additive equivalence induces
  `TauCeti.QuantumTorus.mapLatticeEquiv`.
* A ring homomorphism `φ : R →+* S` sending `u` to `u'` induces a ring homomorphism
  `TauCeti.QuantumTorus.mapRingHom` acting coefficientwise in the monomial basis and commuting with
  `mapLattice`.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(iii), for the twisted group algebra.
-/

public section

namespace TauCeti.QuantumTorus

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

/-- The lattice map sends the normalized monomial `z^a` to `z^(f a)`. -/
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

/-- The basis coefficients of `mapLattice u f hf x` are those of `x` pushed forward along `f`:
the coefficient at `b` is the sum of the coefficients of `x` at the exponents mapped to `b`. -/
theorem basis_repr_mapLattice (f : L →+ L') (hf : ∀ a b, Λ' (f a) (f b) = Λ a b)
    (x : QuantumTorus R L u Λ) :
    (basis u Λ').repr (mapLattice u f hf x) = Finsupp.mapDomain f ((basis u Λ).repr x) := by
  obtain ⟨c, rfl⟩ := (basis u Λ).repr.symm.surjective x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, h₁, h₂, map_add, Finsupp.mapDomain_add]
  | single b r =>
    simp only [Module.Basis.repr_symm_apply, Finsupp.linearCombination_single, basis_apply,
      map_smul, mapLattice_monomial, basis_repr_monomial, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.mapDomain_single]

/-- When the lattice map is injective, the basis coefficient at `f a` is the source coefficient
at `a`. -/
@[simp]
theorem basis_repr_mapLattice_apply {f : L →+ L'} (hf : ∀ a b, Λ' (f a) (f b) = Λ a b)
    (hfinj : Function.Injective f) (x : QuantumTorus R L u Λ) (a : L) :
    (basis u Λ').repr (mapLattice u f hf x) (f a) = (basis u Λ).repr x a := by
  rw [basis_repr_mapLattice, Finsupp.mapDomain_apply_of_injective hfinj]

/-- Every coefficient outside the range of `f` vanishes in the image of `mapLattice`. -/
theorem basis_repr_mapLattice_of_notMem_range {f : L →+ L'}
    (hf : ∀ a b, Λ' (f a) (f b) = Λ a b) (x : QuantumTorus R L u Λ) {b : L'}
    (hb : b ∉ Set.range f) :
    (basis u Λ').repr (mapLattice u f hf x) b = 0 := by
  rw [basis_repr_mapLattice, Finsupp.mapDomain_of_notMem_range _ _ hb]

/-- An injective form-preserving lattice map induces an injective algebra homomorphism. -/
theorem mapLattice_injective {f : L →+ L'} (hf : ∀ a b, Λ' (f a) (f b) = Λ a b)
    (hfinj : Function.Injective f) :
    Function.Injective (mapLattice (R := R) u f hf) := fun x y hxy ↦
  (basis u Λ).repr.injective <| Finsupp.mapDomain_injective hfinj <| by
    rw [← basis_repr_mapLattice u f hf, ← basis_repr_mapLattice u f hf, hxy]

/-- A surjective form-preserving lattice map induces a surjective algebra homomorphism. -/
theorem mapLattice_surjective {f : L →+ L'} (hf : ∀ a b, Λ' (f a) (f b) = Λ a b)
    (hfsurj : Function.Surjective f) :
    Function.Surjective (mapLattice (R := R) u f hf) := fun y ↦ by
  obtain ⟨c, hc⟩ := Finsupp.mapDomain_surjective hfsurj ((basis u Λ').repr y)
  refine ⟨(basis u Λ).repr.symm c, (basis u Λ').repr.injective ?_⟩
  rw [basis_repr_mapLattice, LinearEquiv.apply_symm_apply, hc]

/-- A form-preserving additive equivalence induces an algebra isomorphism of based quantum
tori. -/
noncomputable def mapLatticeEquiv (e : L ≃+ L') (he : ∀ a b, Λ' (e a) (e b) = Λ a b) :
    QuantumTorus R L u Λ ≃ₐ[R] QuantumTorus R L' u Λ' :=
  AlgEquiv.ofAlgHom (mapLattice u e.toAddMonoidHom he)
    (mapLattice u e.symm.toAddMonoidHom fun a b ↦ by
      simpa only [AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply] using
        (he (e.symm a) (e.symm b)).symm)
    (by ext b; simp) (by ext a; simp)

/-- The underlying algebra homomorphism of the lattice equivalence is the lattice map. -/
@[simp]
theorem toAlgHom_mapLatticeEquiv (e : L ≃+ L') (he : ∀ a b, Λ' (e a) (e b) = Λ a b) :
    (mapLatticeEquiv u e he).toAlgHom = mapLattice u e.toAddMonoidHom he :=
  (rfl)

/-- The lattice equivalence sends the normalized monomial `z^a` to `z^(e a)`. -/
@[simp]
theorem mapLatticeEquiv_monomial (e : L ≃+ L') (he : ∀ a b, Λ' (e a) (e b) = Λ a b) (a : L) :
    mapLatticeEquiv u e he (monomial u Λ a) = monomial u Λ' (e a) :=
  mapLattice_monomial u e.toAddMonoidHom he a

/-- The inverse lattice equivalence sends the normalized monomial `z^b` to `z^(e⁻¹ b)`. -/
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

/-- The coefficient map preserves normalized monomials: `z^a ↦ z^a`. -/
@[simp]
theorem mapRingHom_monomial (Λ : LinearMap.BilinForm ℤ L) (φ : R →+* S) (hφ : φ (u : R) = u')
    (a : L) :
    mapRingHom Λ φ hφ (monomial u Λ a) = monomial u' Λ a := by
  let _ : Algebra R (QuantumTorus S L u' Λ) := coeffMapAlgebra φ u' Λ
  unfold mapRingHom mapAlgHom
  exact lift_monomial (B := QuantumTorus S L u' Λ) (fun b ↦ monomial u' Λ b) _ _ a

/-- The coefficient map applies `φ` to scalars. -/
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

/-- The basis coordinates of `mapRingHom` are obtained by applying `φ` to each coordinate. -/
theorem basis_repr_mapRingHom_eq_mapRange (Λ : LinearMap.BilinForm ℤ L) (φ : R →+* S)
    (hφ : φ (u : R) = u') (x : QuantumTorus R L u Λ) :
    (basis u' Λ).repr (mapRingHom Λ φ hφ x) =
      Finsupp.mapRange φ (map_zero φ) ((basis u Λ).repr x) :=
  Finsupp.ext fun a ↦ by rw [basis_repr_mapRingHom, Finsupp.mapRange_apply]

/-- A coefficient map does not enlarge the basis support. -/
theorem support_basis_repr_mapRingHom_subset (Λ : LinearMap.BilinForm ℤ L) (φ : R →+* S)
    (hφ : φ (u : R) = u') (x : QuantumTorus R L u Λ) :
    ((basis u' Λ).repr (mapRingHom Λ φ hφ x)).support ⊆ ((basis u Λ).repr x).support := by
  classical
  rw [basis_repr_mapRingHom_eq_mapRange]
  exact Finsupp.support_mapRange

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
    Function.Injective (mapRingHom Λ φ hφ) := fun x y hxy ↦
  (basis u Λ).repr.injective <| Finsupp.mapRange_injective φ (map_zero φ) hφinj <| by
    rw [← basis_repr_mapRingHom_eq_mapRange Λ φ hφ, ← basis_repr_mapRingHom_eq_mapRange Λ φ hφ, hxy]

/-- A surjective coefficient map induces a surjective map on based quantum tori. -/
theorem mapRingHom_surjective (Λ : LinearMap.BilinForm ℤ L) {φ : R →+* S} (hφ : φ (u : R) = u')
    (hφsurj : Function.Surjective φ) :
    Function.Surjective (mapRingHom Λ φ hφ) := fun y ↦ by
  obtain ⟨c, hc⟩ := Finsupp.mapRange_surjective φ (map_zero φ) hφsurj ((basis u' Λ).repr y)
  refine ⟨(basis u Λ).repr.symm c, (basis u' Λ).repr.injective ?_⟩
  rw [basis_repr_mapRingHom_eq_mapRange, LinearEquiv.apply_symm_apply, hc]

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
