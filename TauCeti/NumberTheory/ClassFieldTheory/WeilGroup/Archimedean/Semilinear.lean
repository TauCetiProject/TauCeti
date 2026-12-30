/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Galois

/-!
# Pure semilinear actions of the real Weil group

On a complex vector space of weight `n`, the complex Weil subgroup acts by the character
`z ↦ z ^ n`. The generator `j` acts by a conjugate-linear map. Its square is the action of
`-1` in the complex Weil subgroup. Conversely this square relation suffices to extend the
operator to a unique semilinear action, since conjugate-linearity gives the other relation
in the presentation of the real Weil group.

The equivalence `TauCeti.ClassFieldTheory.WeilGroupReal.weightActionEquiv` concerns actions
on a fixed space. For two actions of the same weight,
`TauCeti.ClassFieldTheory.WeilGroupReal.WeightAction.equivariant_iff_map_j` reduces equivariance
of a complex-linear map to intertwining the two operators at `j`. Neither result requires
finite dimension or a topology on the spaces.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory.WeilGroupReal

variable (V : Type*) [AddCommGroup V] [Module ℂ V] (n : ℤ)

/-- Semilinear actions of the real Weil group that restrict to weight `n` on complex units. -/
-- An abbrev keeps the subtype projections available without an extra coercion.
abbrev WeightAction :=
  { ρ : WeilGroupReal →* AddMonoid.End V //
    (∀ (z : WeilGroupComplex) (x : V), ρ (includeComplex z) x = (z : ℂ) ^ n • x) ∧
    ∀ (w : WeilGroupReal) (c : ℂ) (x : V), ρ w (c • x) = toGalois w c • ρ w x }

/-- Construct the inverse of `weightActionEquiv` using the two Weil group relations. -/
private def extendWeightAction
    (J : { J : V →ₗ⋆[ℂ] V // ∀ x, J (J x) = (-1 : ℂ) ^ n • x }) : WeightAction V n := by
  let g : AddMonoid.End V := J.val.toAddMonoidHom
  let f : WeilGroupComplex →* AddMonoid.End V :=
    (DistribMulAction.toAddMonoidEnd (M := ℂˣ) (A := V)).comp (zpowGroupHom n)
  have hf (z : WeilGroupComplex) (x : V) : f z x = (z : ℂ) ^ n • x := by
    -- Unfold the units action before coercing the integer power.
    change ((z ^ n : ℂˣ) : ℂ) • x = _
    rw [Units.val_zpow_eq_zpow_val]
  have hs : g ^ 2 = f (-1) := by
    rw [sq]
    apply AddMonoidHom.ext
    intro x
    exact (J.property x).trans (hf (-1) x).symm
  have hc (z : WeilGroupComplex) : g * f z = f (star z) * g := by
    apply AddMonoidHom.ext
    intro x
    -- Products of additive endomorphisms act by composition.
    change J.val (f z x) = f (star z) (J.val x)
    rw [hf, hf, map_smulₛₗ]
    -- Expose the star operation hidden by the scalar homomorphism.
    change star ((z : ℂ) ^ n) • J.val x = _
    exact congrArg (fun c : ℂ ↦ c • J.val x) (star_zpow₀ (z : ℂ) n)
  refine ⟨lift f g hs hc, ?_, ?_⟩
  · intro z x
    rw [lift_includeComplex, hf]
  · intro w c x
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_includeComplex_or_j_mul w
    · rw [lift_includeComplex, hf, hf, toGalois_includeComplex]
      exact smul_comm ((z : ℂ) ^ n) c x
    · rw [map_mul, lift_j, lift_includeComplex]
      rw [map_mul, toGalois_j, toGalois_includeComplex, mul_one]
      -- Evaluate the product as a composition before applying semilinearity.
      change J.val (f z (c • x)) = Complex.conjAe c • J.val (f z x)
      rw [hf, hf, smul_comm ((z : ℂ) ^ n) c]
      exact map_smulₛₗ J.val c _

/-- The extension sends the quaternionic generator to the given additive endomorphism. -/
private theorem extendWeightAction_j
    (J : { J : V →ₗ⋆[ℂ] V // ∀ x, J (J x) = (-1 : ℂ) ^ n • x }) :
    (extendWeightAction V n J).val j = J.val.toAddMonoidHom := by
  dsimp only [extendWeightAction]
  exact lift_j (G := AddMonoid.End V)

/-- Evaluation at `j` identifies weight `n` actions with conjugate-linear maps whose square
is scalar multiplication by `(-1) ^ n`. -/
def weightActionEquiv :
    WeightAction V n ≃ { J : V →ₗ⋆[ℂ] V // ∀ x, J (J x) = (-1 : ℂ) ^ n • x } where
  toFun ρ := by
    refine ⟨{ ρ.val j with map_smul' := ?_ }, ?_⟩
    · intro c x
      have h := ρ.property.2 j c x
      rw [toGalois_j] at h
      exact h
    · intro x
      -- Express composition as multiplication to use the homomorphism law.
      change (ρ.val j * ρ.val j) x = _
      rw [← map_mul, j_mul_j]
      exact ρ.property.1 (-1) x
  invFun := extendWeightAction V n
  left_inv ρ := by
    apply Subtype.ext
    apply hom_ext
    · apply MonoidHom.ext
      intro z
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
      apply AddMonoidHom.ext
      intro x
      exact ((extendWeightAction V n _).property.1 z x).trans (ρ.property.1 z x).symm
    · exact extendWeightAction_j V n _
  right_inv J := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun (extendWeightAction_j V n J) x

variable {V n}

/-- The operator of a weight action is its value at the quaternionic generator. -/
@[simp]
theorem weightActionEquiv_apply (ρ : WeightAction V n) (x : V) :
    (weightActionEquiv V n ρ).val x = ρ.val j x := by rfl

/-- The extension of a conjugate-linear operator acts by that operator at `j`. -/
@[simp]
theorem weightActionEquiv_symm_j
    (J : { J : V →ₗ⋆[ℂ] V // ∀ x, J (J x) = (-1 : ℂ) ^ n • x }) (x : V) :
    ((weightActionEquiv V n).symm J).val j x = J.val x :=
  DFunLike.congr_fun (extendWeightAction_j V n J) x

/-- On complex units the extended action is the prescribed integer power character. -/
@[simp]
theorem weightActionEquiv_symm_includeComplex
    (J : { J : V →ₗ⋆[ℂ] V // ∀ x, J (J x) = (-1 : ℂ) ^ n • x })
    (z : WeilGroupComplex) (x : V) :
    ((weightActionEquiv V n).symm J).val (includeComplex z) x = (z : ℂ) ^ n • x :=
  ((weightActionEquiv V n).symm J).property.1 z x

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- A complex-linear map between two actions of the same weight is equivariant for the
real Weil group if and only if it intertwines the actions of the generator `j`. -/
-- Use this with `rw`: `Subtype.forall` expands the Weil group quantifier under `simp`.
theorem WeightAction.equivariant_iff_map_j (ρ : WeightAction V n) (σ : WeightAction W n)
    (f : V →ₗ[ℂ] W) :
    (∀ (w : WeilGroupReal) (x : V), f (ρ.val w x) = σ.val w (f x)) ↔
      ∀ x, f (ρ.val j x) = σ.val j (f x) := by
  refine ⟨fun h ↦ h j, ?_⟩
  intro hj w x
  obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_includeComplex_or_j_mul w
  · rw [ρ.property.1, σ.property.1, map_smul]
  · simp only [map_mul, AddMonoid.End.coe_mul, Function.comp_apply, hj, ρ.property.1,
      σ.property.1, map_smul]

end TauCeti.ClassFieldTheory.WeilGroupReal
