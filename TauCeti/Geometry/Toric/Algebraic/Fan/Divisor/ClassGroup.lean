/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.Weights

/-!
# The class group of a fan

An invariant divisor `D = ∑ a_ρ D_ρ` on the toric variety `X_Σ` of a fan `Σ` is recorded by its
integer ray coefficients `a : Σ(1) → ℤ`, and the divisor of the character `χ ^ u` has coefficients
`u v_ρ` (`TauCeti.Toric.Fan.characterDivisor`). Over every field `k` the divisor class group of
`X_Σ` has the presentation

  `M → ℤ ^ Σ(1) → Cl(X_Σ) → 0`,

the first map sending `u` to the coefficients of the divisor of `χ ^ u` (Cox–Little–Schenck,
Theorem 4.1.3; Fulton, §3.4). The cokernel of the first map depends only on the fan, so it is the
same group for every coefficient field. This file defines that cokernel, the class group of the
fan, and proves the facts about it that are independent of any scheme; its identification with the
divisor class group of the toric scheme is not part of this file:

* an invariant divisor has zero class exactly when its coefficients are those of the divisor of a
  character, and two invariant divisors have the same class exactly when they differ by the
  divisor of a character;
* for a complete fan the character map is injective, since a character vanishing on every ray of
  a complete fan vanishes, so the class group has rank `#Σ(1) - rank N`;
* if some cone of the fan is regular and spans the ambient space, the class group is torsion-free:
  the primitive generators of the rays of that cone form a lattice basis, so if `k • a` is the
  divisor of `χ ^ u` then `u` is divisible by `k`. Every complete fan has a cone spanning the
  ambient space, because a real vector space is not a finite union of proper subspaces; hence the
  class group of a complete regular fan is free abelian of finite rank, and no nonzero divisor
  class is killed by a nonzero integer.

Without completeness neither conclusion holds: the zero cone in rank one has no rays, so its
character map `ℤ → 0` is not injective, and the regular fan with the two separate rays spanned by
`(1, 0)` and `(1, 2)` in `ℤ ^ 2` has class group `ℤ / 2`.

## Main declarations

* `TauCeti.Toric.Fan.ClassGroup`: the integer ray coefficients modulo the divisors of characters.
* `TauCeti.Toric.Fan.divisorClass`: the class of an invariant divisor, with
  `TauCeti.Toric.Fan.divisorClass_eq_zero_iff`, `TauCeti.Toric.Fan.divisorClass_eq_divisorClass_iff`
  and the exactness `TauCeti.Toric.Fan.exact_characterDivisor_divisorClass`.
* `TauCeti.Toric.Fan.subsingleton_classGroup_of_isEmpty_ray` and
  `TauCeti.Toric.Fan.subsingleton_classGroup_ofCone`: a fan without rays, or the fan of a single
  regular cone, has trivial class group.
* `TauCeti.Toric.Fan.ClassGroup.lift` and `TauCeti.Toric.Fan.ClassGroup.hom_ext`: the universal
  property of the class group as the cokernel of the character map.
* `TauCeti.Toric.Fan.finrank_classGroup_add_finrank_of_injective`,
  `TauCeti.Toric.Fan.IsComplete.characterDivisor_injective` and
  `TauCeti.Toric.Fan.IsComplete.finrank_classGroup_add_finrank`: when the character map is injective
  (in particular for a complete fan), the class group has rank `#Σ(1) - rank N`.
* `TauCeti.Toric.Fan.isTorsionFree_classGroup_of_isRegularCone` and
  `TauCeti.Toric.Fan.free_classGroup_of_isRegularCone`: a fan with a regular cone spanning the
  ambient space has torsion-free, hence free, class group.
* `TauCeti.Toric.Fan.IsComplete.isTorsionFree_classGroup` and
  `TauCeti.Toric.Fan.IsComplete.free_classGroup`: the class group of a complete regular fan is
  torsion-free, hence free.

## References

* W. Fulton, *Introduction to Toric Varieties*, §3.4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Theorem 4.1.3 and Proposition 4.2.5.
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §8, Definition/Proposition 8.4
  and the proof of Proposition 8.7.
-/

public section

noncomputable section

open Module

namespace TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

namespace Fan

variable (Phi : Fan i)

/-! ### The class group and the class of a divisor -/

/-- The class group of a fan: the integer ray coefficients of invariant divisors modulo the
coefficients of the divisors of characters. It is defined from the fan alone. By the exact sequence
`M → ℤ ^ Σ(1) → Cl(X_{Σ,k}) → 0` (Cox–Little–Schenck, Theorem 4.1.3) it is the divisor class group
of the toric variety `X_{Σ,k}` over every field `k`; that comparison with the scheme is not proved
here. -/
abbrev ClassGroup : Type _ :=
  (Phi.Ray → ℤ) ⧸ LinearMap.range Phi.characterDivisor.toIntLinearMap

/-- The class of the invariant divisor with integer ray coefficients `a`. -/
def divisorClass : (Phi.Ray → ℤ) →ₗ[ℤ] Phi.ClassGroup :=
  Submodule.mkQ _

variable {Phi}

/-- Every element of the class group is the class of an invariant divisor. -/
theorem divisorClass_surjective : Function.Surjective Phi.divisorClass :=
  Submodule.mkQ_surjective _

/-- A fan without rays, such as the fan of the zero cone, has trivial class group. -/
instance subsingleton_classGroup_of_isEmpty_ray [IsEmpty Phi.Ray] : Subsingleton Phi.ClassGroup :=
  divisorClass_surjective.subsingleton

/-- An invariant divisor has zero class exactly when its coefficients are those of the divisor of
a character. -/
theorem divisorClass_eq_zero_iff {a : Phi.Ray → ℤ} :
    Phi.divisorClass a = 0 ↔ ∃ u, Phi.characterDivisor u = a := by
  rw [divisorClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  simp only [AddMonoidHom.coe_toIntLinearMap]

/-- The class group of the fan of a single regular cone is trivial: every ray is a ray of the
cone, so any coefficient vector on the rays comes from an integral character. -/
theorem subsingleton_classGroup_ofCone (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsRegularCone i σ) :
    Subsingleton (ofCone hi hσ.toIsToricCone).ClassGroup := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨a, rfl⟩ := divisorClass_surjective x
  refine divisorClass_eq_zero_iff.2 ?_
  have hσ_mem : σ ∈ (ofCone hi hσ.toIsToricCone).cones :=
    (mem_ofCone_cones hi hσ.toIsToricCone).2 (.refl σ)
  obtain ⟨m, hm⟩ := exists_forall_ray_le_eq_neg (sigma := ⟨σ, hσ_mem⟩) hσ (-a)
  exact ⟨m, funext fun rho ↦ by
    simpa using hm rho ((mem_ofCone_cones hi hσ.toIsToricCone).1 rho.toCone.property).le⟩

/-- The divisor of a character has zero class. -/
@[simp]
theorem divisorClass_characterDivisor (u : N →+ ℤ) :
    Phi.divisorClass (Phi.characterDivisor u) = 0 :=
  divisorClass_eq_zero_iff.2 ⟨u, rfl⟩

/-- Two invariant divisors have the same class exactly when they differ by the divisor of a
character. -/
theorem divisorClass_eq_divisorClass_iff {a b : Phi.Ray → ℤ} :
    Phi.divisorClass a = Phi.divisorClass b ↔ ∃ u, a = b + Phi.characterDivisor u := by
  rw [← sub_eq_zero, ← map_sub, divisorClass_eq_zero_iff]
  exact exists_congr fun u ↦ by rw [eq_comm, sub_eq_iff_eq_add']

/-- The presentation `M → ℤ ^ Σ(1) → Cl → 0` is exact at `ℤ ^ Σ(1)`: the invariant divisors of
zero class are exactly the divisors of characters. -/
theorem exact_characterDivisor_divisorClass :
    Function.Exact Phi.characterDivisor Phi.divisorClass := fun _ ↦
  divisorClass_eq_zero_iff

/-- The class of an invariant divisor is its image in the quotient by the divisors of
characters. -/
theorem divisorClass_apply (a : Phi.Ray → ℤ) : Phi.divisorClass a = Submodule.Quotient.mk a :=
  (rfl)

/-! ### The universal property -/

variable {A : Type*} [AddCommGroup A]

/-- A linear map on the integer ray coefficients that vanishes on the divisors of characters
descends to the class group. -/
def ClassGroup.lift (f : (Phi.Ray → ℤ) →ₗ[ℤ] A) (hf : ∀ u, f (Phi.characterDivisor u) = 0) :
    Phi.ClassGroup →ₗ[ℤ] A :=
  Submodule.liftQ _ f <| by
    rintro _ ⟨u, rfl⟩
    exact hf u

/-- The map induced on the class group sends the class of a divisor to the value on the
divisor. -/
@[simp]
theorem ClassGroup.lift_divisorClass (f : (Phi.Ray → ℤ) →ₗ[ℤ] A)
    (hf : ∀ u, f (Phi.characterDivisor u) = 0) (a : Phi.Ray → ℤ) :
    ClassGroup.lift f hf (Phi.divisorClass a) = f a :=
  (rfl)

/-- Two linear maps out of the class group agree when they agree on the class of every invariant
divisor. -/
@[ext]
theorem ClassGroup.hom_ext {f g : Phi.ClassGroup →ₗ[ℤ] A}
    (h : f ∘ₗ Phi.divisorClass = g ∘ₗ Phi.divisorClass) : f = g :=
  Submodule.linearMap_qext _ h

/-! ### Complete fans -/

/-- On a complete fan the divisor of a character determines the character. -/
theorem IsComplete.characterDivisor_injective (hPhi : Phi.IsComplete) :
    Function.Injective Phi.characterDivisor := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ hPhi.eq_zero_of_forall_ray_nonneg fun rho ↦ ?_
  simpa using (congrFun hu rho).ge

/-- When the character divisor map is injective, the class group has rank the number of rays
minus the rank of the lattice. -/
theorem finrank_classGroup_add_finrank_of_injective
    (hinj : Function.Injective Phi.characterDivisor) :
    finrank ℤ Phi.ClassGroup + finrank ℤ N = Nat.card Phi.Ray := by
  have := Phi.lattice.free
  have := Phi.lattice.finite
  have := Fintype.ofFinite Phi.Ray
  have hinj' : Function.Injective Phi.characterDivisor.toIntLinearMap := hinj
  rw [Nat.card_eq_fintype_card, ← Module.finrank_pi ℤ,
    ← Submodule.finrank_quotient_add_finrank (LinearMap.range Phi.characterDivisor.toIntLinearMap),
    LinearMap.finrank_range_of_inj hinj', (addMonoidHomLequivInt ℤ).finrank_eq,
    Module.finrank_linearMap_self]

/-- The class group of a complete fan has rank the number of rays minus the rank of the lattice. -/
theorem IsComplete.finrank_classGroup_add_finrank (hPhi : Phi.IsComplete) :
    finrank ℤ Phi.ClassGroup + finrank ℤ N = Nat.card Phi.Ray :=
  finrank_classGroup_add_finrank_of_injective hPhi.characterDivisor_injective

/-! ### Torsion-freeness -/

/-- If a fan has a regular cone whose real span is the whole ambient space, its class group is
torsion-free: the primitive generators of the rays of that cone form a lattice basis, so if
`k • a` is the divisor of `χ ^ u` with `k ≠ 0`, then `u` is divisible by `k` and `a` is itself the
divisor of a character. -/
theorem isTorsionFree_classGroup_of_isRegularCone {σ : PointedCone ℝ V} (hσ : σ ∈ Phi.cones)
    (hreg : IsRegularCone i σ) (hspan : Submodule.span ℝ (σ : Set V) = ⊤) :
    IsTorsionFree ℤ Phi.ClassGroup := by
  obtain ⟨n, b, r, hb⟩ := hreg.exists_basis
  have hr := hb.surjective_of_span_eq_top Phi.lattice hreg.toIsToricCone hspan
  let e := Equiv.ofBijective r ⟨r.injective, hr⟩
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro k x hkx
  obtain ⟨a, rfl⟩ := divisorClass_surjective x
  rw [← map_zsmul, divisorClass_eq_zero_iff] at hkx
  obtain ⟨u, hu⟩ := hkx
  refine or_iff_not_imp_left.2 fun hk ↦ divisorClass_eq_zero_iff.2 ?_
  -- The character taking the value `a ρ` on the basis vector of each ray `ρ` of `σ`.
  let u' : N →+ ℤ :=
    (b.constr ℤ fun l ↦ a (Ray.ofToricRay Phi ⟨σ, hσ⟩ (e.symm l))).toAddMonoidHom
  have hu' : k • u' = u := by
    refine AddMonoidHom.toIntLinearMap_injective (b.ext fun l ↦ ?_)
    obtain ⟨ρ, rfl⟩ := hr l
    have h := congrFun hu (Ray.ofToricRay Phi ⟨σ, hσ⟩ ρ)
    rw [characterDivisor_apply,
      hb.primitiveGenerator_ofToricRay (Phi := Phi) (sigma := ⟨σ, hσ⟩) ρ] at h
    have he : e.symm (r ρ) = ρ := e.symm_apply_eq.2 rfl
    simp [u', h, he]
  refine ⟨u', sub_eq_zero.1 ((smul_eq_zero.1 ?_).resolve_left hk)⟩
  rw [smul_sub, ← map_zsmul, hu', hu, sub_self]

/-- If a fan has a regular cone whose real span is the whole ambient space, its class group is a
free abelian group. -/
theorem free_classGroup_of_isRegularCone {σ : PointedCone ℝ V} (hσ : σ ∈ Phi.cones)
    (hreg : IsRegularCone i σ) (hspan : Submodule.span ℝ (σ : Set V) = ⊤) :
    Module.Free ℤ Phi.ClassGroup :=
  have := isTorsionFree_classGroup_of_isRegularCone hσ hreg hspan
  inferInstance

/-- The class group of a complete regular fan is torsion-free: no nonzero divisor class is killed
by a nonzero integer. -/
theorem IsComplete.isTorsionFree_classGroup (hPhi : Phi.IsComplete) (hreg : Phi.IsRegular) :
    IsTorsionFree ℤ Phi.ClassGroup := by
  obtain ⟨σ, hσ, hspan⟩ := hPhi.exists_mem_cones_span_eq_top
  exact isTorsionFree_classGroup_of_isRegularCone hσ (isRegular_iff.1 hreg σ hσ) hspan

/-- The class group of a complete regular fan is a free abelian group. -/
theorem IsComplete.free_classGroup (hPhi : Phi.IsComplete) (hreg : Phi.IsRegular) :
    Module.Free ℤ Phi.ClassGroup := by
  obtain ⟨σ, hσ, hspan⟩ := hPhi.exists_mem_cones_span_eq_top
  exact free_classGroup_of_isRegularCone hσ (isRegular_iff.1 hreg σ hσ) hspan

end Fan

end TauCeti.Toric
