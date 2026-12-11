/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuantumTorus.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Faithful based charts

A based chart is a family of units with the normalized quantum-torus multiplication
rule whose values are linearly independent over the scalar semiring. Its ambient
algebra can be noncommutative and need not be a division ring. Faithfulness is
separate from any requirement that the chart generate the ambient algebra.

`BasedChart.eval` and `BasedChart.ofInjective` convert between charts and injective
algebra maps from the based quantum torus, with `BasedChart.evalEquiv` identifying
these two presentations. `BasedChart.map` transports charts along injective ambient
algebra maps, and `BasedChart.comap` pulls them back along injective lattice maps
preserving the integral form, and at an infinite-order parameter
`BasedChart.form_eq_of_map_monomial` recovers preservation of the integral form from
monomial transport along an algebra map. `BasedChart.ext_coordinate` shows that a chart is
uniquely determined by its `BasedChart.coordinate` values in any lattice basis, and
`BasedChart.untwistedEquiv` recovers ordinary Laurent charts when the twists are one.

## References

* A. Berenstein and A. Zelevinsky, *Quantum cluster algebras*, Advances in Mathematics
  195 (2005), §4. A chart here need not generate its ambient algebra, unlike a
  toric frame in Definition 4.3.
-/

public section

namespace TauCeti

/-- A faithful family of normalized monomials in an ambient algebra. The form is
usually alternating; the multiplication rule and linear independence make sense
for any integral bilinear form. -/
structure BasedChart {R L : Type*} [CommSemiring R] [AddCommGroup L]
    (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L) (B : Type*) [Semiring B] [Algebra R B] where
  /-- The normalized monomials, as units of the ambient algebra. -/
  monomial : L → Bˣ
  /-- The monomial with zero exponent is one. -/
  monomial_zero : monomial 0 = 1
  /-- The normalized multiplication rule. -/
  monomial_mul (a b : L) : monomial a * monomial b =
    Units.map (algebraMap R B) (u ^ (Λ a b)) * monomial (a + b)
  /-- Faithfulness of finite scalar combinations of normalized monomials. -/
  linearIndependent : LinearIndependent R (fun a ↦ (monomial a : B))

namespace BasedChart

variable {R L B C D : Type*} [CommSemiring R] [AddCommGroup L]
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] [Semiring D] [Algebra R D]
  {u : Rˣ} {Λ : LinearMap.BilinForm ℤ L}

attribute [simp] monomial_zero monomial_mul

@[ext]
theorem ext {M N : BasedChart u Λ B} (h : ∀ a, M.monomial a = N.monomial a) : M = N := by
  cases M
  cases N
  congr
  funext a
  exact h a

/-- The multiplication rule on the underlying ambient elements. -/
@[simp]
theorem val_monomial_mul (M : BasedChart u Λ B) (a b : L) :
    (M.monomial a : B) * M.monomial b =
      ((u ^ (Λ a b) : Rˣ) : R) • (M.monomial (a + b) : B) := by
  rw [← Units.val_mul, M.monomial_mul]
  simp [Algebra.smul_def, -map_zpow]

/-- Evaluation of a based quantum torus in its chart. -/
noncomputable def eval (M : BasedChart u Λ B) : QuantumTorus R L u Λ →ₐ[R] B :=
  QuantumTorus.lift u Λ (fun a ↦ (M.monomial a : B))
    (by simp) M.val_monomial_mul

@[simp]
theorem eval_monomial (M : BasedChart u Λ B) (a : L) :
    M.eval (QuantumTorus.monomial u Λ a) = M.monomial a :=
  QuantumTorus.lift_monomial ..

/-- Every normalized monomial lies in the range of `M.eval`. -/
theorem monomial_mem_range (M : BasedChart u Λ B) (a : L) :
    (M.monomial a : B) ∈ M.eval.range :=
  ⟨QuantumTorus.monomial u Λ a, M.eval_monomial a⟩

/-- Chart evaluation is the linear extension along the normalized monomial basis. -/
theorem eval_toLinearMap (M : BasedChart u Λ B) :
    M.eval.toLinearMap = (QuantumTorus.basis u Λ).constr R (fun a ↦ (M.monomial a : B)) := by
  apply (QuantumTorus.basis u Λ).ext
  intro a
  rw [Module.Basis.constr_basis]
  simp

/-- A chart evaluates distinct finite Laurent combinations to distinct elements. -/
theorem eval_injective (M : BasedChart u Λ B) : Function.Injective M.eval := by
  rw [← AlgHom.coe_toLinearMap, M.eval_toLinearMap]
  exact (QuantumTorus.basis u Λ).injective_constr_of_linearIndependent M.linearIndependent

@[simp]
theorem eval_inj (M : BasedChart u Λ B) {x y : QuantumTorus R L u Λ} :
    M.eval x = M.eval y ↔ x = y :=
  M.eval_injective.eq_iff

@[simp]
theorem eval_eq_zero_iff (M : BasedChart u Λ B) {x : QuantumTorus R L u Λ} :
    M.eval x = 0 ↔ x = 0 :=
  map_eq_zero_iff M.eval M.eval_injective

@[simp]
theorem eval_eq_one_iff (M : BasedChart u Λ B) {x : QuantumTorus R L u Λ} :
    M.eval x = 1 ↔ x = 1 :=
  map_eq_one_iff M.eval M.eval_injective

/-- A chart embeds its scalar semiring in the ambient algebra. -/
theorem algebraMap_injective (M : BasedChart u Λ B) : Function.Injective (algebraMap R B) := by
  rw [← M.eval.comp_algebraMap]
  exact M.eval_injective.comp TwistedMonoidAlgebra.algebraMap_injective

/-- A chart makes scalar multiplication on the ambient algebra faithful. -/
theorem faithfulSMul (M : BasedChart u Λ B) : FaithfulSMul R B :=
  (faithfulSMul_iff_algebraMap_injective R B).mpr M.algebraMap_injective

/-- Transport a chart through an injective map of ambient algebras. -/
noncomputable def map (M : BasedChart u Λ B) (f : B →ₐ[R] C) (hf : Function.Injective f) :
    BasedChart u Λ C where
  monomial a := Units.map f (M.monomial a)
  monomial_zero := by simp
  monomial_mul a b := by
    rw [← map_mul, M.monomial_mul, map_mul]
    exact congrArg (· * _) (Units.ext (f.commutes _))
  linearIndependent := by
    simpa only [Function.comp_def, AlgHom.toLinearMap_apply, Units.coe_map,
      AlgHom.coe_toMonoidHom] using
      M.linearIndependent.map_injOn f.toLinearMap hf.injOn

@[simp]
theorem map_monomial (M : BasedChart u Λ B) (f : B →ₐ[R] C) (hf : Function.Injective f)
    (a : L) : (M.map f hf).monomial a = Units.map f (M.monomial a) :=
  (rfl)

@[simp]
theorem eval_map (M : BasedChart u Λ B) (f : B →ₐ[R] C) (hf : Function.Injective f) :
    (M.map f hf).eval = f.comp M.eval := by
  ext a
  simp

@[simp]
theorem map_id (M : BasedChart u Λ B) : M.map (AlgHom.id R B) Function.injective_id = M := by
  ext a
  simp [map]

/-- Ambient transport respects composition. -/
@[simp]
theorem map_map (M : BasedChart u Λ B) (f : B →ₐ[R] C) (hf : Function.Injective f)
    (g : C →ₐ[R] D) (hg : Function.Injective g) :
    (M.map f hf).map g hg = M.map (g.comp f) (hg.comp hf) := by
  ext a
  simp [map]

/-- Two chart monomials commute up to the scalar `u ^ (Λ(a, b) - Λ(b, a))`. -/
theorem val_monomial_mul_monomial_eq_smul_mul_sub (M : BasedChart u Λ B) (a b : L) :
    (M.monomial a : B) * M.monomial b =
      ((u ^ (Λ a b - Λ b a) : Rˣ) : R) • ((M.monomial b : B) * M.monomial a) := by
  rw [val_monomial_mul, val_monomial_mul, smul_smul, ← Units.val_mul, ← zpow_add,
    sub_add_cancel, add_comm]

/-- Alternation gives the usual quasi-commutation factor in the ambient algebra. -/
theorem val_monomial_mul_monomial_eq_smul_mul (M : BasedChart u Λ B) (hΛ : Λ.IsAlt)
    (a b : L) : (M.monomial a : B) * M.monomial b =
      ((u ^ (2 * Λ a b) : Rˣ) : R) • ((M.monomial b : B) * M.monomial a) := by
  simpa only [eval_monomial, map_mul, map_smul] using
    congrArg M.eval (QuantumTorus.monomial_mul_monomial_eq_smul_mul hΛ a b)

/-- Alternation gives the usual quasi-commutation factor in the group of units. -/
theorem monomial_mul_monomial_eq_map_mul (M : BasedChart u Λ B) (hΛ : Λ.IsAlt) (a b : L) :
    M.monomial a * M.monomial b =
      Units.map (algebraMap R B) (u ^ (2 * Λ a b)) * (M.monomial b * M.monomial a) :=
  Units.ext <| by
    simpa [Algebra.smul_def, -map_zpow] using M.val_monomial_mul_monomial_eq_smul_mul hΛ a b

/-- The identity map gives the canonical chart of the based torus in itself. -/
noncomputable def canonical (u : Rˣ) (Λ : LinearMap.BilinForm ℤ L) :
    BasedChart u Λ (QuantumTorus R L u Λ) where
  monomial := QuantumTorus.monomialUnit u Λ
  monomial_zero := QuantumTorus.monomialUnit_zero
  monomial_mul := QuantumTorus.monomialUnit_mul
  linearIndependent := by
    have h : (fun a ↦ ((QuantumTorus.monomialUnit u Λ a) :
        QuantumTorus R L u Λ)) = (QuantumTorus.basis u Λ) := by
      funext a
      simp
    exact h.symm ▸ (QuantumTorus.basis u Λ).linearIndependent

@[simp]
theorem canonical_monomial (a : L) :
    (canonical u Λ).monomial a = QuantumTorus.monomialUnit u Λ a :=
  (rfl)

/-- An injective algebra map from the based quantum torus into an ambient algebra
gives a faithful based chart. -/
noncomputable def ofInjective (f : QuantumTorus R L u Λ →ₐ[R] B)
    (hf : Function.Injective f) : BasedChart u Λ B :=
  (canonical u Λ).map f hf

@[simp]
theorem ofInjective_monomial (f : QuantumTorus R L u Λ →ₐ[R] B)
    (hf : Function.Injective f) (a : L) :
    (ofInjective f hf).monomial a = Units.map f (QuantumTorus.monomialUnit u Λ a) :=
  (rfl)

@[simp]
theorem map_canonical (f : QuantumTorus R L u Λ →ₐ[R] B) (hf : Function.Injective f) :
    (canonical u Λ).map f hf = ofInjective f hf :=
  (rfl)

/-- Ambient transport of the chart of an injective map is the chart of the composite. -/
@[simp]
theorem map_ofInjective (f : QuantumTorus R L u Λ →ₐ[R] B) (hf : Function.Injective f)
    (g : B →ₐ[R] C) (hg : Function.Injective g) :
    (ofInjective f hf).map g hg = ofInjective (g.comp f) (hg.comp hf) :=
  map_map _ f hf g hg

@[simp]
theorem ofInjective_id :
    ofInjective (AlgHom.id R (QuantumTorus R L u Λ)) Function.injective_id = canonical u Λ :=
  map_id _

@[simp]
theorem map_eval_monomialUnit (M : BasedChart u Λ B) (a : L) :
    Units.map M.eval (QuantumTorus.monomialUnit u Λ a) = M.monomial a := by
  apply Units.ext
  simp

@[simp]
theorem eval_ofInjective (f : QuantumTorus R L u Λ →ₐ[R] B)
    (hf : Function.Injective f) : (ofInjective f hf).eval = f := by
  ext a
  simp

@[simp]
theorem ofInjective_eval (M : BasedChart u Λ B) : ofInjective M.eval M.eval_injective = M := by
  apply BasedChart.ext
  intro a
  simp

@[simp]
theorem eval_canonical : (canonical u Λ).eval = AlgHom.id R _ := by
  ext a
  simp

/-- Faithful monomial families are equivalent to injective maps from the based torus. -/
noncomputable def evalEquiv :
    BasedChart u Λ B ≃ {f : QuantumTorus R L u Λ →ₐ[R] B // Function.Injective f} where
  toFun M := ⟨M.eval, M.eval_injective⟩
  invFun f := ofInjective f.val f.property
  left_inv := ofInjective_eval
  right_inv f := Subtype.ext (eval_ofInjective f.val f.property)

@[simp]
theorem evalEquiv_apply (M : BasedChart u Λ B) : (evalEquiv M).val = M.eval :=
  (rfl)

@[simp]
theorem evalEquiv_symm_apply (f : {f : QuantumTorus R L u Λ →ₐ[R] B // Function.Injective f}) :
    evalEquiv.symm f = ofInjective f.val f.property :=
  (rfl)

/-- Evaluation on finitely supported coefficients is their finite linear combination
of chart monomials. -/
@[simp↓]
theorem eval_repr_symm (M : BasedChart u Λ B) (c : L →₀ R) :
    M.eval ((QuantumTorus.basis u Λ).repr.symm c) =
      c.sum (fun a r ↦ r • (M.monomial a : B)) := by
  rw [← AlgHom.toLinearMap_apply, M.eval_toLinearMap, Module.Basis.constr_apply,
    LinearEquiv.apply_symm_apply]

/-- If two charts agree on all monomials appearing in a finite coefficient family, its
evaluations in the two charts are equal, even when their forms differ. -/
theorem eval_repr_symm_eq_of_eqOn {u₂ : Rˣ} {Λ₂ : LinearMap.BilinForm ℤ L}
    (M : BasedChart u Λ B) (N : BasedChart u₂ Λ₂ B)
    (p : L →₀ R) (h : ∀ a ∈ p.support, M.monomial a = N.monomial a) :
    M.eval ((QuantumTorus.basis u Λ).repr.symm p) =
      N.eval ((QuantumTorus.basis u₂ Λ₂).repr.symm p) := by
  rw [M.eval_repr_symm, N.eval_repr_symm]
  exact Finset.sum_congr rfl fun a ha ↦ by simp only [h a ha]

/-- The underlying inverse of a chart monomial, including the diagonal correction
for a non-alternating form. -/
theorem val_inv_monomial (M : BasedChart u Λ B) (a : L) :
    (((M.monomial a)⁻¹ : Bˣ) : B) =
      ((u ^ (Λ a a) : Rˣ) : R) • (M.monomial (-a) : B) := by
  have h : (M.monomial a)⁻¹ = Units.map M.eval ((QuantumTorus.monomialUnit u Λ a)⁻¹) := by
    rw [map_inv, map_eval_monomialUnit]
  rw [h]
  simp only [Units.coe_map, QuantumTorus.val_inv_monomialUnit]
  simp

/-- The inverse of a chart monomial, including the diagonal correction. -/
theorem monomial_inv_eq_map_mul (M : BasedChart u Λ B) (a : L) :
    (M.monomial a)⁻¹ = Units.map (algebraMap R B) (u ^ (Λ a a)) * M.monomial (-a) :=
  Units.ext <| by simpa [Algebra.smul_def, -map_zpow] using M.val_inv_monomial a

/-- Integer powers of a chart monomial are unit multiples of monomials, for any form. -/
theorem exists_val_monomial_zpow (M : BasedChart u Λ B) (a : L) (n : ℤ) :
    ∃ r : Rˣ, ((M.monomial a ^ n : Bˣ) : B) = (r : R) • (M.monomial (n • a) : B) := by
  induction n using Int.induction_on with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r * u ^ Λ ((n : ℤ) • a) a, ?_⟩
    rw [zpow_add_one, Units.val_mul, hr, smul_mul_assoc, val_monomial_mul, smul_smul,
      ← Units.val_mul, add_smul, one_smul]
  | pred n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r * u ^ Λ a a * u ^ Λ (-(n : ℤ) • a) (-a), ?_⟩
    rw [zpow_sub_one, Units.val_mul, hr, val_inv_monomial, smul_mul_assoc, mul_smul_comm,
      val_monomial_mul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, sub_smul,
      one_smul, sub_eq_add_neg]

/-- For alternating forms, negation of an exponent inverts its monomial. -/
@[simp]
theorem monomial_inv (M : BasedChart u Λ B) (hΛ : Λ.IsAlt) (a : L) :
    (M.monomial a)⁻¹ = M.monomial (-a) := by
  rw [M.monomial_inv_eq_map_mul, hΛ.self_eq_zero]
  simp

/-- For alternating forms, integer powers of a chart monomial simplify to monomials. -/
@[simp]
theorem monomial_zpow (M : BasedChart u Λ B) (hΛ : Λ.IsAlt) (a : L) (n : ℤ) :
    M.monomial a ^ n = M.monomial (n • a) := by
  rw [← map_eval_monomialUnit, ← map_zpow, QuantumTorus.monomialUnit_zpow hΛ,
    map_eval_monomialUnit]

/-- For alternating forms, powers of a chart monomial simplify to monomials. -/
@[simp]
theorem monomial_pow (M : BasedChart u Λ B) (hΛ : Λ.IsAlt) (a : L) (n : ℕ) :
    M.monomial a ^ n = M.monomial (n • a) := by
  simpa using M.monomial_zpow hΛ a n

/-- For alternating forms, powers of an underlying monomial simplify to monomials. -/
@[simp]
theorem val_monomial_pow (M : BasedChart u Λ B) (hΛ : Λ.IsAlt) (a : L) (n : ℕ) :
    (M.monomial a : B) ^ n = (M.monomial (n • a) : B) := by
  simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val (M.monomial_pow hΛ a n)

/-- For alternating forms in a division semiring, the inverse of an underlying monomial
simplifies to the monomial at the negated exponent. -/
@[simp]
theorem val_monomial_inv {K : Type*} [DivisionSemiring K] [Algebra R K]
    (M : BasedChart u Λ K) (hΛ : Λ.IsAlt) (a : L) :
    (M.monomial a : K)⁻¹ = (M.monomial (-a) : K) := by
  rw [← Units.val_inv_eq_inv_val, M.monomial_inv hΛ]

/-- For alternating forms in a division semiring, integer powers of underlying monomials
simplify to monomials. -/
@[simp]
theorem val_monomial_zpow {K : Type*} [DivisionSemiring K] [Algebra R K]
    (M : BasedChart u Λ K) (hΛ : Λ.IsAlt) (a : L) (n : ℤ) :
    (M.monomial a : K) ^ n = (M.monomial (n • a) : K) := by
  rw [← Units.val_zpow_eq_zpow_val, M.monomial_zpow hΛ]

/-- The coordinate units of a chart relative to a lattice basis. -/
noncomputable def coordinate {I : Type*} (M : BasedChart u Λ B)
    (b : Module.Basis I ℤ L) (i : I) : Bˣ :=
  M.monomial (b i)

/-- Coordinates are the monomials at the chosen basis vectors. -/
theorem coordinate_def {I : Type*} (M : BasedChart u Λ B) (b : Module.Basis I ℤ L) (i : I) :
    M.coordinate b i = M.monomial (b i) :=
  (rfl)

/-- Agreement on a spanning set determines every normalized monomial of a chart. -/
theorem ext_of_span_eq_top {M N : BasedChart u Λ B} (s : Set L)
    (hs : Submodule.span ℤ s = ⊤) (h : ∀ a ∈ s, M.monomial a = N.monomial a) : M = N :=
  evalEquiv.injective <| Subtype.ext <|
    QuantumTorus.algHom_ext_of_span_eq_top s hs fun a ha ↦ by simp [h a ha]

/-- Coordinate agreement determines every normalized monomial of a chart. -/
theorem ext_coordinate {I : Type*} {M N : BasedChart u Λ B}
    (b : Module.Basis I ℤ L) (h : ∀ i, M.coordinate b i = N.coordinate b i) : M = N := by
  apply ext_of_span_eq_top (Set.range b) b.span_eq
  rintro _ ⟨i, rfl⟩
  exact h i

@[simp]
theorem coordinate_canonical {I : Type*} (b : Module.Basis I ℤ L) (i : I) :
    (canonical u Λ).coordinate b i = QuantumTorus.monomialUnit u Λ (b i) :=
  (rfl)

@[simp]
theorem coordinate_ofInjective {I : Type*} (f : QuantumTorus R L u Λ →ₐ[R] B)
    (hf : Function.Injective f) (b : Module.Basis I ℤ L) (i : I) :
    (ofInjective f hf).coordinate b i = Units.map f (QuantumTorus.monomialUnit u Λ (b i)) :=
  (rfl)

/-- Coordinates in a reindexed lattice basis are coordinates at the original indices. -/
@[simp]
theorem coordinate_basis_reindex {I I' : Type*} (M : BasedChart u Λ B)
    (b : Module.Basis I ℤ L) (e : I ≃ I') (i' : I') :
    M.coordinate (b.reindex e) i' = M.coordinate b (e.symm i') := by
  simp [coordinate_def]

/-- Ambient transport applies the ambient homomorphism to each coordinate. -/
@[simp]
theorem coordinate_map {I : Type*} (M : BasedChart u Λ B) (b : Module.Basis I ℤ L)
    (f : B →ₐ[R] C) (hf : Function.Injective f) (i : I) :
    (M.map f hf).coordinate b i = Units.map f (M.coordinate b i) :=
  (rfl)

section Reindex

variable {L' L'' : Type*} [AddCommGroup L'] [AddCommGroup L'']
  {Λ' : LinearMap.BilinForm ℤ L'} {Λ'' : LinearMap.BilinForm ℤ L''}

/-- Pull back a chart along an injective lattice map preserving its integral form. -/
noncomputable def comap (M : BasedChart u Λ B) (f : L' →ₗ[ℤ] L)
    (hf : Function.Injective f) (hfΛ : ∀ a b, Λ (f a) (f b) = Λ' a b) : BasedChart u Λ' B where
  monomial a := M.monomial (f a)
  monomial_zero := by simp
  monomial_mul a b := by simp [← hfΛ]
  linearIndependent := M.linearIndependent.comp f hf

@[simp] theorem comap_monomial (M : BasedChart u Λ B) (f : L' →ₗ[ℤ] L)
    (hf : Function.Injective f) (hfΛ : ∀ a b, Λ (f a) (f b) = Λ' a b) (a : L') :
    (M.comap f hf hfΛ).monomial a = M.monomial (f a) :=
  (rfl)

@[simp] theorem comap_id (M : BasedChart u Λ B) :
    M.comap (LinearMap.id) Function.injective_id (fun _ _ ↦ rfl) = M := by
  ext a
  simp

/-- Pulling back respects composition of lattice maps. -/
@[simp] theorem comap_comap (M : BasedChart u Λ B) (f : L' →ₗ[ℤ] L)
    (hf : Function.Injective f) (hfΛ : ∀ a b, Λ (f a) (f b) = Λ' a b)
    (g : L'' →ₗ[ℤ] L') (hg : Function.Injective g)
    (hgΛ : ∀ a b, Λ' (g a) (g b) = Λ'' a b) :
    (M.comap f hf hfΛ).comap g hg hgΛ =
      M.comap (f.comp g) (hf.comp hg) (fun a b ↦ (hfΛ (g a) (g b)).trans (hgΛ a b)) := by
  ext a
  simp

/-- Lattice pullback commutes with injective ambient transport. -/
@[simp] theorem comap_map (M : BasedChart u Λ B) (f : L' →ₗ[ℤ] L)
    (hf : Function.Injective f) (hfΛ : ∀ a b, Λ (f a) (f b) = Λ' a b)
    (g : B →ₐ[R] C) (hg : Function.Injective g) :
    (M.map g hg).comap f hf hfΛ = (M.comap f hf hfΛ).map g hg := by
  ext a
  simp

/-- Reindex a chart along a lattice isomorphism preserving its integral form. -/
noncomputable def reindex (M : BasedChart u Λ B) (e : L ≃ₗ[ℤ] L')
    (he : ∀ a b, Λ' (e a) (e b) = Λ a b) : BasedChart u Λ' B :=
  M.comap e.symm e.symm.injective (fun a b ↦ by simp [← he])

@[simp]
theorem reindex_monomial (M : BasedChart u Λ B) (e : L ≃ₗ[ℤ] L')
    (he : ∀ a b, Λ' (e a) (e b) = Λ a b) (a : L') :
    (M.reindex e he).monomial a = M.monomial (e.symm a) :=
  (rfl)

/-- Reindexing a coefficient family and its chart together preserves its evaluation. -/
theorem eval_reindex_repr_symm (M : BasedChart u Λ B) (e : L ≃ₗ[ℤ] L')
    (he : ∀ a b, Λ' (e a) (e b) = Λ a b) (p : L →₀ R) :
    (M.reindex e he).eval
        ((QuantumTorus.basis u Λ').repr.symm (Finsupp.domLCongr (R := R) e.toEquiv p)) =
      M.eval ((QuantumTorus.basis u Λ).repr.symm p) := by
  simp only [eval_repr_symm, ← Finsupp.linearCombination_apply, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.linearCombination_equivMapDomain]
  congr 2
  funext a
  simp

/-- Reindexing the lattice leaves the embedded chart range unchanged. -/
@[simp]
theorem eval_range_reindex (M : BasedChart u Λ B) (e : L ≃ₗ[ℤ] L')
    (he : ∀ a b, Λ' (e a) (e b) = Λ a b) :
    (M.reindex e he).eval.range = M.eval.range := by
  let e' := (QuantumTorus.basis u Λ).repr.trans
    ((Finsupp.domLCongr e.toEquiv).trans (QuantumTorus.basis u Λ').repr.symm)
  have heval : (M.reindex e he).eval ∘ e' = M.eval := by
    funext p
    simpa only [Function.comp_apply, e', LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      using M.eval_reindex_repr_symm e he ((QuantumTorus.basis u Λ).repr p)
  apply SetLike.coe_injective
  exact (e'.surjective.range_comp (M.reindex e he).eval).symm.trans (congrArg Set.range heval)

@[simp]
theorem reindex_refl (M : BasedChart u Λ B) :
    M.reindex (LinearEquiv.refl ℤ L) (fun _ _ ↦ rfl) = M := by
  ext a
  simp [reindex]

/-- Reindexing respects composition of lattice isomorphisms. -/
@[simp]
theorem reindex_reindex (M : BasedChart u Λ B) (e : L ≃ₗ[ℤ] L') (e' : L' ≃ₗ[ℤ] L'')
    (he : ∀ a b, Λ' (e a) (e b) = Λ a b)
    (he' : ∀ a b, Λ'' (e' a) (e' b) = Λ' a b) :
    (M.reindex e he).reindex e' he' =
      M.reindex (e.trans e') (fun a b ↦ (he' (e a) (e b)).trans (he a b)) := by
  ext a
  simp [reindex]

theorem reindex_reindex_symm (M : BasedChart u Λ B) (e : L ≃ₗ[ℤ] L')
    (he : ∀ a b, Λ' (e a) (e b) = Λ a b)
    (he' : ∀ a b, Λ (e.symm a) (e.symm b) = Λ' a b) :
    (M.reindex e he).reindex e.symm he' = M := by
  apply BasedChart.ext
  intro a
  simp

/-- Reindexing in the opposite order also recovers the original chart. -/
theorem reindex_symm_reindex (M : BasedChart u Λ' B) (e : L ≃ₗ[ℤ] L')
    (he : ∀ a b, Λ (e.symm a) (e.symm b) = Λ' a b)
    (he' : ∀ a b, Λ' (e a) (e b) = Λ a b) :
    (M.reindex e.symm he).reindex e he' = M := by
  apply BasedChart.ext
  intro a
  simp

/-- Coordinate reindexing uses the transported lattice basis. -/
@[simp]
theorem coordinate_reindex {I : Type*} (M : BasedChart u Λ B) (b : Module.Basis I ℤ L)
    (e : L ≃ₗ[ℤ] L') (he : ∀ a b, Λ' (e a) (e b) = Λ a b) (i : I) :
    (M.reindex e he).coordinate (b.map e) i = M.coordinate b i := by
  simp [coordinate_def]

/-- Lattice reindexing commutes with injective ambient transport. -/
@[simp]
theorem reindex_map (M : BasedChart u Λ B) (e : L ≃ₗ[ℤ] L')
    (he : ∀ a b, Λ' (e a) (e b) = Λ a b) (f : B →ₐ[R] C) (hf : Function.Injective f) :
    (M.map f hf).reindex e he = (M.reindex e he).map f hf := by
  ext a
  simp

/-- At an infinite-order parameter, an algebra map transporting the monomials of one based
chart to another along an additive map forces the bilinear forms to agree on transported
exponents. -/
theorem form_eq_of_map_monomial (M : BasedChart u Λ D) (N : BasedChart u Λ' B)
    (hu : ¬ IsOfFinOrder u) (e : L →+ L') (f : B →ₐ[R] D)
    (hf : ∀ a, f (N.monomial (e a) : B) = M.monomial a) (a b : L) :
    Λ' (e a) (e b) = Λ a b := by
  apply injective_zpow_iff_not_isOfFinOrder.mpr hu
  apply Units.ext
  apply M.algebraMap_injective
  have h := congrArg f (N.val_monomial_mul (e a) (e b))
  simp only [map_mul, f.commutes, ← e.map_add, hf, M.val_monomial_mul, Algebra.smul_def] at h
  exact ((M.monomial (a + b)).mul_left_inj.mp h).symm

end Reindex

/-- When all twist factors are one, based charts are exactly injective maps from the
ordinary lattice algebra. For `L = I →₀ ℤ` this is the Laurent-chart presentation. -/
noncomputable def untwistedEquiv (h : ∀ a b, u ^ (Λ a b) = 1) :
    BasedChart u Λ B ≃ {f : AddMonoidAlgebra R L →ₐ[R] B // Function.Injective f} := by
  let e := QuantumTorus.untwistedEquiv u Λ h
  exact evalEquiv.trans ((e.arrowCongr (AlgEquiv.refl : B ≃ₐ[R] B)).subtypeEquiv
    fun f ↦ by simp [e.symm.bijective])

@[simp]
theorem untwistedEquiv_apply_single (h : ∀ a b, u ^ (Λ a b) = 1)
    (M : BasedChart u Λ B) (a : L) (r : R) :
    (untwistedEquiv h M).val (AddMonoidAlgebra.single a r) = r • (M.monomial a : B) := by
  simp [untwistedEquiv, evalEquiv]

/-- The monomials of an untwisted chart commute in any ambient algebra. -/
theorem monomial_commute_of_untwisted (M : BasedChart u Λ B)
    (h : ∀ a b, u ^ (Λ a b) = 1) (a b : L) : Commute (M.monomial a) (M.monomial b) := by
  change M.monomial a * M.monomial b = M.monomial b * M.monomial a
  simp only [monomial_mul, h, map_one, one_mul, add_comm a b]

/-- An untwisted based monomial is the product of coordinate powers over any finite set
containing its support. The factors commute even in a noncommutative ambient algebra. -/
theorem monomial_eq_noncommProd_zpow {R I B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)} {u : Rˣ} (M : BasedChart u Λ B)
    (h : ∀ a b, u ^ (Λ a b) = 1) (a : I →₀ ℤ) {t : Finset I} (ht : a.support ⊆ t) :
    M.monomial a = t.noncommProd (fun i ↦ M.monomial (Finsupp.single i 1) ^ a i)
      (fun i _ j _ _ ↦ (M.monomial_commute_of_untwisted h _ _).zpow_zpow (a i) (a j)) := by
  classical
  let f : Multiplicative (I →₀ ℤ) →* Bˣ :=
    { toFun := fun x ↦ M.monomial x.toAdd
      map_one' := M.monomial_zero
      map_mul' := fun x y ↦ by
        simp only [M.monomial_mul, h, map_one, one_mul, toAdd_mul] }
  have ha : (∑ i ∈ t, Finsupp.single i (a i)) = a := by
    rw [← Finsupp.sum_of_support_subset a ht Finsupp.single (fun i _ ↦ Finsupp.single_zero i),
      Finsupp.sum_single]
  have hmap := Finset.map_noncommProd t
    (fun i ↦ (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) ^ a i)
    (fun _ _ _ _ _ ↦ Commute.all _ _) f
  simp only [Finset.noncommProd_eq_prod, map_zpow] at hmap
  simpa only [f, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_prod, toAdd_zpow,
    toAdd_ofAdd, Finsupp.smul_single_one, ha] using hmap

/-- In a commutative ambient algebra, an untwisted based monomial is the product of coordinate
powers over its support. -/
theorem monomial_eq_finsupp_prod_zpow {R I B : Type*} [CommSemiring R]
    [CommSemiring B] [Algebra R B] {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)}
    {u : Rˣ} (M : BasedChart u Λ B) (h : ∀ a b, u ^ (Λ a b) = 1) (a : I →₀ ℤ) :
    M.monomial a = a.prod (fun i n ↦ M.monomial (Finsupp.single i 1) ^ n) := by
  simpa only [Finset.noncommProd_eq_prod, Finsupp.prod] using
    M.monomial_eq_noncommProd_zpow h a (fun _ hi ↦ hi)

/-- In a commutative ambient algebra and on a finite index set, an untwisted based monomial
is the product over all coordinate powers. -/
theorem monomial_eq_prod_zpow {R I B : Type*} [CommSemiring R] [Fintype I]
    [CommSemiring B] [Algebra R B] {Λ : LinearMap.BilinForm ℤ (I →₀ ℤ)}
    {u : Rˣ} (M : BasedChart u Λ B) (h : ∀ a b, u ^ (Λ a b) = 1) (a : I →₀ ℤ) :
    M.monomial a = ∏ i : I, M.monomial (Finsupp.single i 1) ^ a i := by
  simpa only [Finset.noncommProd_eq_prod] using
    M.monomial_eq_noncommProd_zpow h a (Finset.subset_univ _)

/-- Untwisting evaluates after transporting along the quantum-torus equivalence. -/
theorem untwistedEquiv_apply (h : ∀ a b, u ^ (Λ a b) = 1) (M : BasedChart u Λ B) :
    (untwistedEquiv h M).val = M.eval.comp (QuantumTorus.untwistedEquiv u Λ h).symm.toAlgHom := by
  simp [untwistedEquiv]

@[simp]
theorem val_untwistedEquiv_symm_monomial (h : ∀ a b, u ^ (Λ a b) = 1)
    (f : {f : AddMonoidAlgebra R L →ₐ[R] B // Function.Injective f}) (a : L) :
    (((untwistedEquiv h).symm f).monomial a : B) = f.val (AddMonoidAlgebra.single a 1) := by
  simp [untwistedEquiv, evalEquiv]

/-- The inverse chart comes from composition with the quantum-torus equivalence. -/
theorem untwistedEquiv_symm_apply (h : ∀ a b, u ^ (Λ a b) = 1)
    (f : {f : AddMonoidAlgebra R L →ₐ[R] B // Function.Injective f}) :
    (untwistedEquiv h).symm f =
      ofInjective (f.val.comp (QuantumTorus.untwistedEquiv u Λ h).toAlgHom) (by
        intro x y hxy
        apply (QuantumTorus.untwistedEquiv u Λ h).injective
        rw [← AlgEquiv.coe_toAlgHom]
        exact f.property hxy) := by
  apply BasedChart.ext
  intro a
  apply Units.ext
  rw [val_untwistedEquiv_symm_monomial]
  simp

/-- The inverse chart evaluates by composing with the quantum-torus equivalence. -/
@[simp]
theorem eval_untwistedEquiv_symm (h : ∀ a b, u ^ (Λ a b) = 1)
    (f : {f : AddMonoidAlgebra R L →ₐ[R] B // Function.Injective f}) :
    ((untwistedEquiv h).symm f).eval =
      f.val.comp (QuantumTorus.untwistedEquiv u Λ h).toAlgHom := by
  rw [untwistedEquiv_symm_apply, eval_ofInjective]

/-- Coordinates of the inverse chart are the images of the lattice basis monomials. -/
@[simp]
theorem val_coordinate_untwistedEquiv_symm {I : Type*} (h : ∀ a b, u ^ (Λ a b) = 1)
    (f : {f : AddMonoidAlgebra R L →ₐ[R] B // Function.Injective f})
    (b : Module.Basis I ℤ L) (i : I) :
    (((untwistedEquiv h).symm f).coordinate b i : B) =
      f.val (AddMonoidAlgebra.single (b i) 1) := by
  rw [coordinate_def, val_untwistedEquiv_symm_monomial]

end BasedChart

end TauCeti
