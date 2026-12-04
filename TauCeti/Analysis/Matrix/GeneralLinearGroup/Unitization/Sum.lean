/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.IdentityComponent
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic

/-!
# Orthogonal sums and point-norm limits of star homomorphisms on `K₁`

For star homomorphisms of C⋆-algebras `φ, ψ : A → B` with `φ(a) ψ(b) = 0` for all `a, b`, the
sum `χ = φ + ψ` is a star homomorphism and `χ_* = φ_* · ψ_*` on `K₁`
(`TauCeti.UnitizationKOne.map_eq_mul_of_orthogonal`): on an invertible matrix `1 + N` over `A⁺`
with scalar part `1`, `(1 + φ(N)) (1 + ψ(N)) = 1 + φ(N) + ψ(N) = 1 + χ(N)`.

`K₁` is continuous for the point-norm topology on star homomorphisms: if `φₛ → ψ` pointwise along
a filter, then for each class `x` of `K₁(A)`, eventually `(φₛ)_* x = ψ_* x`
(`TauCeti.UnitizationKOne.eventually_map_apply_eq_of_tendsto`), since the identity component of
the general linear group over `B⁺` is open.

## Main statements

* `TauCeti.UnitizationKOne.map_eq_mul_of_orthogonal`, `map_apply_eq_mul_of_orthogonal`:
  additivity of `K₁` on orthogonal sums of star homomorphisms.
* `TauCeti.UnitizationKOne.eventually_map_apply_eq_of_tendsto`: point-norm limits of star
  homomorphisms eventually induce the same map on each class of `K₁`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), 8.1.5.
-/

public section

noncomputable section

open Filter Topology Matrix

namespace TauCeti

namespace UnitizationKOne

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- A matrix over `A⁺` whose scalar part is the identity is `1 + N`, for `N` the matrix of its
components in `A`. -/
private theorem eq_one_add_map_inr {n : Type*} [DecidableEq n]
    {M : Matrix n n (Unitization ℂ A)} (hM : ∀ i j, (M i j).fst = (1 : Matrix n n ℂ) i j) :
    M = 1 + M.map fun x ↦ (x.snd : Unitization ℂ A) := by
  ext i j
  · rw [hM, Matrix.add_apply, Unitization.fst_add, Matrix.map_apply, Unitization.fst_inr,
      add_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · rw [Matrix.add_apply, Unitization.snd_add, Matrix.map_apply, Unitization.snd_inr,
      Matrix.one_apply]
    split_ifs <;> simp

/-- On a matrix over `A⁺` with scalar part `1`, the unitization of an orthogonal sum `χ = φ + ψ`
acts as the product of the unitizations of `φ` and `ψ`. -/
private theorem mapMatrix_starMap_eq_mul {n : Type*} [Fintype n] [DecidableEq n]
    {φ ψ χ : A →⋆ₙₐ[ℂ] B} (hχ : ∀ a, χ a = φ a + ψ a) (hφψ : ∀ a b, φ a * ψ b = 0)
    {M : Matrix n n (Unitization ℂ A)} (hM : ∀ i j, (M i j).fst = (1 : Matrix n n ℂ) i j) :
    (Unitization.starMap χ : Unitization ℂ A →+* Unitization ℂ B).mapMatrix M =
      (Unitization.starMap φ : Unitization ℂ A →+* Unitization ℂ B).mapMatrix M *
        (Unitization.starMap ψ : Unitization ℂ A →+* Unitization ℂ B).mapMatrix M := by
  set N : Matrix n n (Unitization ℂ A) := M.map fun x ↦ (x.snd : Unitization ℂ A)
  have hN (θ : A →⋆ₙₐ[ℂ] B) :
      (Unitization.starMap θ : Unitization ℂ A →+* Unitization ℂ B).mapMatrix M =
        1 + (Unitization.starMap θ : Unitization ℂ A →+* Unitization ℂ B).mapMatrix N := by
    conv_lhs => rw [eq_one_add_map_inr hM]
    rw [map_add, map_one]
  have hsum : (Unitization.starMap χ : Unitization ℂ A →+* Unitization ℂ B).mapMatrix N =
      (Unitization.starMap φ : Unitization ℂ A →+* Unitization ℂ B).mapMatrix N +
        (Unitization.starMap ψ : Unitization ℂ A →+* Unitization ℂ B).mapMatrix N := by
    ext i j <;> simp [N, hχ]
  set X := (Unitization.starMap φ : Unitization ℂ A →+* Unitization ℂ B).mapMatrix N
  set Y := (Unitization.starMap ψ : Unitization ℂ A →+* Unitization ℂ B).mapMatrix N
  have hXY : X * Y = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [X, Y, Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, N,
      Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [RingHom.coe_coe, Unitization.starMap_inr, ← Unitization.inr_mul, hφψ,
      Unitization.inr_zero]
  rw [hN χ, hN φ, hN ψ, hsum]
  calc 1 + (X + Y) = 1 + (X + Y) + X * Y := by rw [hXY, add_zero]
    _ = (1 + X) * (1 + Y) := by noncomm_ring

/-- **`K₁` is additive on orthogonal sums.** If `φ(a) ψ(b) = 0` for all `a, b` and
`χ(a) = φ(a) + ψ(a)`, then `χ_* = φ_* · ψ_*` on `K₁`. -/
theorem map_eq_mul_of_orthogonal {φ ψ χ : A →⋆ₙₐ[ℂ] B} (hχ : ∀ a, χ a = φ a + ψ a)
    (hφψ : ∀ a b, φ a * ψ b = 0) : map χ = map φ * map ψ := by
  refine MonoidHom.ext fun x ↦ Subtype.ext ?_
  obtain ⟨n, u, hu, hx⟩ := exists_mk_eq x.property
  rw [MonoidHom.mul_apply, Subgroup.coe_mul, coe_map, coe_map, coe_map, ← hx,
    StableComponentGroup.map_mk, StableComponentGroup.map_mk, StableComponentGroup.map_mk,
    ← map_mul]
  congr 1
  refine Units.ext ?_
  simp only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  exact mapMatrix_starMap_eq_mul hχ hφψ fun i j ↦ by
    simpa using congr_fun₂ (mem_unitizationGLFstOne_iff.1 hu) i j

/-- Pointwise form of `TauCeti.UnitizationKOne.map_eq_mul_of_orthogonal`. -/
theorem map_apply_eq_mul_of_orthogonal {φ ψ χ : A →⋆ₙₐ[ℂ] B} (hχ : ∀ a, χ a = φ a + ψ a)
    (hφψ : ∀ a b, φ a * ψ b = 0) (x : UnitizationKOne ℂ A) : map χ x = map φ x * map ψ x := by
  rw [map_eq_mul_of_orthogonal hχ hφψ, MonoidHom.mul_apply]

/-- **Point-norm continuity of `K₁`.** If star homomorphisms `φ s` converge pointwise to `ψ`
along a filter, then for every class `x` of `K₁(A)`, eventually `(φ s)_* x = ψ_* x`. -/
theorem eventually_map_apply_eq_of_tendsto {ι : Type*} {l : Filter ι} {φ : ι → A →⋆ₙₐ[ℂ] B}
    {ψ : A →⋆ₙₐ[ℂ] B} (h : ∀ a, Tendsto (fun s ↦ φ s a) l (𝓝 (ψ a)))
    (x : UnitizationKOne ℂ A) : ∀ᶠ s in l, map (φ s) x = map ψ x := by
  -- Topologize star homomorphisms by pointwise convergence.
  let _ : TopologicalSpace (A →⋆ₙₐ[ℂ] B) := .induced (fun θ a ↦ θ a) Pi.topologicalSpace
  have hφ : Tendsto φ l (𝓝 ψ) := by
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
    exact h
  obtain ⟨n, u, hu⟩ := StableComponentGroup.exists_mk (x : StableComponentGroup (Unitization ℂ A))
  let g : (A →⋆ₙₐ[ℂ] B) → GL (Fin n) (Unitization ℂ B) := fun θ ↦
    Units.map ((Unitization.starMap θ : Unitization ℂ A →+* Unitization ℂ B).mapMatrix
      (m := Fin n)).toMonoidHom u
  have hg : Continuous g := Unitization.continuous_units_map_starMap (φ := id)
    (fun a ↦ (continuous_apply a).comp continuous_induced_dom) u
  -- The identity component is open, so `g θ` stays in the component of `g ψ` near `ψ`.
  have hopen : IsOpen ((fun w ↦ (g ψ)⁻¹ * w) ⁻¹' connectedComponent 1) :=
    isOpen_connectedComponent.preimage (continuous_const.mul continuous_id)
  have hmem : g ψ ∈ (fun w ↦ (g ψ)⁻¹ * w) ⁻¹' connectedComponent 1 := by
    simpa using mem_connectedComponent
  filter_upwards [((hg.tendsto ψ).comp hφ).eventually (hopen.mem_nhds hmem)] with s hs
  refine Subtype.ext ?_
  rw [coe_map, coe_map, ← hu, StableComponentGroup.map_mk, StableComponentGroup.map_mk]
  refine (StableComponentGroup.mk_eq_mk_iff.2 ⟨n, le_rfl, ?_⟩).symm
  rw [stabilizeGL_refl, MonoidHom.id_apply]
  exact hs

end UnitizationKOne

end TauCeti
