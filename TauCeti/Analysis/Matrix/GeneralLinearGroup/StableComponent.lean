/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.IdentityComponent
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.StableComponent.Basic

/-!
# Stable component groups of Banach algebras

A surjective continuous ring homomorphism `f : A →+* B` of real Banach algebras maps the identity
component of `GLₙ(A)` onto that of `GLₙ(B)`. Hence a class of algebraic `K₁(B)` which is trivial in
the stable component group `GL_∞(B) / GL_∞(B)₀` lifts to such a class of `K₁(A)`
(`TauCeti.AlgebraicK1.map_ker_toStableComponentGroup_eq_of_surjective`).

Every `GLₙ(ℂ)` is path connected, so the stable identity component of `GL_∞(ℂ)` is the whole
group and the stable component group `GL_∞(ℂ) / GL_∞(ℂ)₀` is trivial. Since algebraic
`K₁(ℂ) = ℂˣ` is not trivial, the comparison `TauCeti.AlgebraicK1.toStableComponentGroup` of
algebraic `K₁` with the stable component group is not injective in general.

## Main results

* `TauCeti.AlgebraicK1.map_ker_toStableComponentGroup_eq_of_surjective`: a surjective continuous
  ring homomorphism of Banach algebras maps the kernel of the comparison of algebraic `K₁` with the
  stable component group onto the corresponding kernel.
* `TauCeti.StableGeneralLinearGroup.identityComponent_complex`: the stable identity component of
  `GL_∞(ℂ)` is everything.
* The `Subsingleton` instance on `TauCeti.StableComponentGroup ℂ`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Example 1.5.2.
-/

public section

namespace TauCeti

/-! ## Lifting along surjections -/

/-- **Classes of algebraic `K₁` in the stable identity component lift along surjections.** A
surjective continuous ring homomorphism of real Banach algebras maps the kernel of the comparison of
algebraic `K₁` with the stable component group onto the corresponding kernel. -/
theorem AlgebraicK1.map_ker_toStableComponentGroup_eq_of_surjective {A B : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (f : A →+* B) (hf : Continuous f) (hsurj : Function.Surjective f) :
    (toStableComponentGroup A).ker.map (map f) = (toStableComponentGroup B).ker := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [Subgroup.mem_comap, MonoidHom.mem_ker, toStableComponentGroup_map f hf,
      MonoidHom.mem_ker.1 hx, map_one]
  · obtain ⟨n, u, rfl⟩ := exists_mk x
    rw [MonoidHom.mem_ker, toStableComponentGroup_mk, StableComponentGroup.mk_eq_one_iff] at hx
    obtain ⟨k, hk, hu⟩ := hx
    rw [← f.map_connectedComponentOfOne_GL_eq_of_surjective hf hsurj] at hu
    obtain ⟨v, hv, hvu⟩ := hu
    refine ⟨mk A k v, ?_, ?_⟩
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, toStableComponentGroup_mk]
      exact StableComponentGroup.mk_eq_one_of_mem_connectedComponentOfOne hv
    · rw [map_mk, ← mk_stabilizeGL hk u, ← hvu]
      -- `f.mapMatrix.toMonoidHom` is by definition the coercion of `f.mapMatrix`.
      rfl

/-! ## Complex matrices -/

/-- The stable identity component of `GL_∞(ℂ)` is the whole group, since every `GLₙ(ℂ)` is
connected. -/
@[simp]
theorem StableGeneralLinearGroup.identityComponent_complex :
    identityComponent ℂ = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨n, u, rfl⟩ := exists_of x
  exact of_mem_identityComponent (by simp)

/-- The stable component group of `ℂ` is trivial, although algebraic `K₁(ℂ) = ℂˣ` is not. -/
instance : Subsingleton (StableComponentGroup ℂ) where
  allEq x y := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ y
    exact QuotientGroup.eq.2 (by simp)

end TauCeti
