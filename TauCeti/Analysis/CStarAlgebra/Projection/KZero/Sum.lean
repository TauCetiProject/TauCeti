/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Countable
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Prod

/-!
# Orthogonal sums and point-norm limits of star homomorphisms on `K₀`

For star homomorphisms of C⋆-algebras `φ, ψ : A → B` with `φ(a) ψ(b) = 0` for all `a, b`, if a
star homomorphism `χ` satisfies `χ a = φ a + ψ a`, then `χ_* = φ_* + ψ_*` on `K₀`
(`TauCeti.UnitizationKZero.map_eq_add_of_orthogonal`): `χ` factors as the diagonal `A → A × A`
followed by the star homomorphism `(a, b) ↦ φ a + ψ b`, and `K₀(A × A) ≃ K₀(A) × K₀(A)`
(`TauCeti.UnitizationKZero.prodFstSndEquiv`).

`K₀` is continuous for the point-norm topology on star homomorphisms: if `φₛ → ψ` pointwise along
a filter, then for each class `x` of `K₀(A)`, eventually `(φₛ)_* x = ψ_* x`
(`TauCeti.UnitizationKZero.eventually_map_apply_eq_of_tendsto`), since the class map on matrix
projections over `B` is locally constant (`TauCeti.ProjectionMonoid.isLocallyConstant_mk`).

## Main statements

* `TauCeti.UnitizationKZero.map_eq_add_of_orthogonal`, `map_apply_eq_add_of_orthogonal`:
  additivity of `K₀` on orthogonal sums of star homomorphisms.
* `TauCeti.ProjectionMonoid.eventually_map_eq_of_tendsto`,
  `TauCeti.ProjectionKZero.eventually_map_apply_eq_of_tendsto`,
  `TauCeti.UnitizationKZero.eventually_map_apply_eq_of_tendsto`: point-norm limits of star
  homomorphisms eventually induce the same map on each class of `V`, of its Grothendieck group, and
  of `K₀`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), 5.2.4.
-/

public section

noncomputable section

open Filter Topology Algebra

namespace TauCeti

/-! ### Point-norm continuity -/

section Tendsto

variable {A B : Type*} [NonUnitalSemiring A] [StarRing A] [NonUnitalCStarAlgebra B]
  {ι : Type*} {l : Filter ι}

/-- **Point-norm continuity on `V`.** If star ring homomorphisms `φ s` into a C⋆-algebra converge
pointwise to `ψ` along a filter, then for every element `v` of `V(A)`, eventually
`(φ s)_* v = ψ_* v`. -/
theorem ProjectionMonoid.eventually_map_eq_of_tendsto {φ : ι → A →⋆ₙ+* B} {ψ : A →⋆ₙ+* B}
    (h : ∀ a, Tendsto (fun s ↦ φ s a) l (𝓝 (ψ a))) (v : ProjectionMonoid A) :
    ∀ᶠ s in l, map (φ s) v = map ψ v := by
  induction v using ProjectionMonoid.ind with
  | mk k p hp =>
    have ht : Tendsto (fun s ↦ (⟨p.map (φ s), hp.matrix_map (φ s)⟩ :
        {q : Matrix (Fin k) (Fin k) B // IsStarProjection q})) l
        (𝓝 ⟨p.map ψ, hp.matrix_map ψ⟩) :=
      tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ h (p i j))
    filter_upwards [ht.eventually ((IsLocallyConstant.iff_eventually_eq _).1
      (isLocallyConstant_mk k) _)] with s hs
    rw [map_mk, map_mk]
    exact hs

/-- **Point-norm continuity on the Grothendieck group of `V`.** If star ring homomorphisms `φ s`
into a C⋆-algebra converge pointwise to `ψ` along a filter, then for every `x`, eventually
`(φ s)_* x = ψ_* x`. -/
theorem ProjectionKZero.eventually_map_apply_eq_of_tendsto {φ : ι → A →⋆ₙ+* B}
    {ψ : A →⋆ₙ+* B} (h : ∀ a, Tendsto (fun s ↦ φ s a) l (𝓝 (ψ a))) (x : ProjectionKZero A) :
    ∀ᶠ s in l, map (φ s) x = map ψ x := by
  obtain ⟨v, w, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of x
  filter_upwards [ProjectionMonoid.eventually_map_eq_of_tendsto h v,
    ProjectionMonoid.eventually_map_eq_of_tendsto h w] with s hv hw
  rw [map_sub, map_sub, map_of, map_of, map_of, map_of, hv, hw]

end Tendsto

namespace UnitizationKZero

section Tendsto

variable {A B : Type*} [NonUnitalSemiring A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarModule ℂ A] [NonUnitalCStarAlgebra B]

/-- **Point-norm continuity of `K₀`.** If star homomorphisms `φ s` into a C⋆-algebra converge
pointwise to `ψ` along a filter, then for every class `x` of `K₀(A)`, eventually
`(φ s)_* x = ψ_* x`. -/
theorem eventually_map_apply_eq_of_tendsto {ι : Type*} {l : Filter ι} {φ : ι → A →⋆ₙₐ[ℂ] B}
    {ψ : A →⋆ₙₐ[ℂ] B} (h : ∀ a, Tendsto (fun s ↦ φ s a) l (𝓝 (ψ a)))
    (x : UnitizationKZero ℂ A) : ∀ᶠ s in l, map (φ s) x = map ψ x := by
  -- The unitizations `(r, a) ↦ (r, φ s a)` converge pointwise to that of `ψ`.
  have h' (u : Unitization ℂ A) : Tendsto
      (fun s ↦ NonUnitalStarRingHom.ofClass (Unitization.starMap (φ s)) u) l
      (𝓝 (NonUnitalStarRingHom.ofClass (Unitization.starMap ψ) u)) := by
    have hinr : Continuous fun b : B ↦ (b : Unitization ℂ B) :=
      Unitization.continuous_iff.2 ⟨by simpa using continuous_const, by
        simp only [Unitization.snd_inr]
        exact continuous_id⟩
    simpa using tendsto_const_nhds.add ((hinr.tendsto _).comp (h u.snd))
  filter_upwards [ProjectionKZero.eventually_map_apply_eq_of_tendsto h' x] with s hs
  exact Subtype.ext (by rw [coe_map, coe_map]; exact hs)

end Tendsto

/-! ### Orthogonal sums -/

section Orthogonal

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- If `φ(a) ψ(b) = 0` for all `a, b`, then also `ψ(b) φ(a) = 0`. -/
private theorem mul_eq_zero_swap {φ ψ : A →⋆ₙₐ[ℂ] B} (hφψ : ∀ a b, φ a * ψ b = 0) (a b : A) :
    ψ b * φ a = 0 := by
  have h : star (ψ b * φ a) = 0 := by rw [star_mul, ← map_star, ← map_star, hφψ]
  exact star_eq_zero.mp h

/-- The star homomorphism `(a, b) ↦ φ a + ψ b` of `A × A` for orthogonal `φ` and `ψ`. -/
private def orthogonalSum (φ ψ : A →⋆ₙₐ[ℂ] B) (hφψ : ∀ a b, φ a * ψ b = 0) :
    A × A →⋆ₙₐ[ℂ] B where
  toFun p := φ p.1 + ψ p.2
  map_smul' c p := by simp [smul_add]
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, add_mul, mul_add, hφψ,
      mul_eq_zero_swap hφψ, add_zero, zero_add]
  map_star' p := by
    simp only [Prod.fst_star, Prod.snd_star, star_add]
    exact congrArg₂ (· + ·) (map_star φ p.1) (map_star ψ p.2)

/-- **`K₀` is additive on orthogonal sums.** If `φ(a) ψ(b) = 0` for all `a, b` and
`χ(a) = φ(a) + ψ(a)`, then `χ_* = φ_* + ψ_*` on `K₀`. -/
theorem map_eq_add_of_orthogonal {φ ψ χ : A →⋆ₙₐ[ℂ] B} (hχ : ∀ a, χ a = φ a + ψ a)
    (hφψ : ∀ a b, φ a * ψ b = 0) : map χ = map φ + map ψ := by
  let δ : A →⋆ₙₐ[ℂ] A × A :=
    (NonUnitalStarAlgHom.id ℂ A).prod (NonUnitalStarAlgHom.id ℂ A)
  have hχ' : χ = (orthogonalSum φ ψ hφψ).comp δ := by
    ext a
    simp [orthogonalSum, δ, hχ]
  have hl : (orthogonalSum φ ψ hφψ).comp (NonUnitalStarAlgHom.inl ℂ A A) = φ := by
    ext a
    simp [orthogonalSum]
  have hr : (orthogonalSum φ ψ hφψ).comp (NonUnitalStarAlgHom.inr ℂ A A) = ψ := by
    ext a
    simp [orthogonalSum]
  have h₁ : (NonUnitalStarAlgHom.fst ℂ A A).comp δ = NonUnitalStarAlgHom.id ℂ A := by
    ext
    simp [δ]
  have h₂ : (NonUnitalStarAlgHom.snd ℂ A A).comp δ = NonUnitalStarAlgHom.id ℂ A := by
    ext
    simp [δ]
  ext x
  have hδ : map δ x = prodFstSndEquiv.symm (x, x) := by
    refine prodFstSndEquiv.injective ?_
    rw [AddEquiv.apply_symm_apply, prodFstSndEquiv_apply, ← AddMonoidHom.comp_apply,
      ← AddMonoidHom.comp_apply, ← map_comp, ← map_comp, h₁, h₂, map_id, AddMonoidHom.id_apply]
  rw [hχ', map_comp, AddMonoidHom.comp_apply, hδ, prodFstSndEquiv_symm_apply, map_add,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← map_comp, ← map_comp, hl, hr,
    AddMonoidHom.add_apply]

/-- Pointwise form of `TauCeti.UnitizationKZero.map_eq_add_of_orthogonal`. -/
theorem map_apply_eq_add_of_orthogonal {φ ψ χ : A →⋆ₙₐ[ℂ] B} (hχ : ∀ a, χ a = φ a + ψ a)
    (hφψ : ∀ a b, φ a * ψ b = 0) (x : UnitizationKZero ℂ A) : map χ x = map φ x + map ψ x := by
  rw [map_eq_add_of_orthogonal hχ hφψ, AddMonoidHom.add_apply]

end Orthogonal

end UnitizationKZero

end TauCeti
