/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Similitude

/-!
# Unitary similitude groups over a split algebra with involution

Let `σ` be an involution of a commutative `K`-algebra `A`, and let `π : A → B` be a homomorphism of
`K`-algebras such that `a ↦ (π a, π (σ a))` is a bijection `A ≃ B × B`. So `A` is `B × B`, and `σ`
exchanges the two factors. Let `Q` be an invertible matrix over `A` which is `σ`-hermitian up to a
factor, `σ(Q)ᵀ = ε Q`; for a skew-hermitian matrix `ε = -1`.

Then a similitude `(g, c)` of `Q`, a solution of `σ(g)ᵀ Q g = c Q`, is determined by `π(g)` and `c`,
and these are arbitrary: the other component of `g` is

`π(σ(g)) = (c π(Q) π(g)⁻¹ π(Q)⁻¹)ᵀ`.

So the similitude group of `Q` is `GL_n(B) × Kˣ`, with the multiplier as its last coordinate, and
the isometries are `GL_n(B)`. This is the structure of a unitary similitude group at a place of the
totally real field which splits in the CM field.

## Main definitions

* `Matrix.similitudeGroupOf.equivOfBijective`: the isomorphism `(g, c) ↦ (π(g), c)` from the
  similitude group of `Q` to `GL_n(B) × Kˣ`.

## Main results

* `Matrix.similitudeGroupOf.transpose_map_mul_mul_map`: the relation
  `π(σ(g))ᵀ π(Q) π(g) = c π(Q)` between the two components of a similitude.
* `Matrix.similitudeGroupOf.map_comp_eq_transpose`: the formula for the component `π(σ(g))`.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of non-compact unitary
  Shimura varieties*, Ann. of Math. 199 (2024), §2.1.
-/

public section

noncomputable section

namespace Matrix.similitudeGroupOf

variable {n K A B : Type*} [Fintype n] [DecidableEq n] [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] {σ : A →ₐ[K] A} {Q : Matrix n n A} (π : A →ₐ[K] B)

/-- **The two components of a similitude.** If `(g, c)` is a similitude of `Q` for `σ`, then
`π(σ(g))ᵀ π(Q) π(g) = c π(Q)` for every homomorphism `π` of `K`-algebras. -/
theorem transpose_map_mul_mul_map (p : similitudeGroupOf K (σ : A →+* A) Q) :
    ((p.val.1 : Matrix n n A).map (π.comp σ))ᵀ * Q.map π * (p.val.1 : Matrix n n A).map π =
      (p.val.2 : K) • Q.map π := by
  have h := congrArg (fun M : Matrix n n A ↦ M.map π) (mem_similitudeGroupOf_iff.mp p.property)
  simp only [Matrix.map_mul, transpose_map, map_map, AlgHom.coe_toRingHom] at h
  rw [AlgHom.coe_comp, h]
  ext i j
  simp

/-- **The second component of a similitude is determined by the first**: for an invertible `Q` and
a similitude `(g, c)`, `π(σ(g)) = (c π(Q) π(g)⁻¹ π(Q)⁻¹)ᵀ`. -/
theorem map_comp_eq_transpose (hQ : IsUnit Q) (p : similitudeGroupOf K (σ : A →+* A) Q) :
    (p.val.1 : Matrix n n A).map (π.comp σ) =
      ((p.val.2 : K) • (Q.map π * ((p.val.1 : Matrix n n A).map π)⁻¹ * (Q.map π)⁻¹))ᵀ := by
  have hq : IsUnit (Q.map π).det :=
    (isUnit_iff_isUnit_det _).mp (hQ.map (π.mapMatrix : Matrix n n A →ₐ[K] Matrix n n B))
  have hg : IsUnit ((p.val.1 : Matrix n n A).map π).det :=
    (isUnit_iff_isUnit_det _).mp
      (p.val.1.isUnit.map (π.mapMatrix : Matrix n n A →ₐ[K] Matrix n n B))
  rw [← transpose_transpose ((p.val.1 : Matrix n n A).map (π.comp σ)), ← Matrix.smul_mul,
    ← Matrix.smul_mul, ← transpose_map_mul_mul_map π p, mul_nonsing_inv_cancel_right _ _ hg,
    mul_nonsing_inv_cancel_right _ _ hq]

/-- The map `(g, c) ↦ (π(g), c)` from a similitude group to `GL_n(B) × Kˣ`. -/
private def splitHom : similitudeGroupOf K (σ : A →+* A) Q →* GL n B × Kˣ :=
  ((GeneralLinearGroup.map (π : A →+* B)).prodMap (MonoidHom.id Kˣ)).comp
    (similitudeGroupOf K (σ : A →+* A) Q).subtype

private theorem splitHom_apply (p : similitudeGroupOf K (σ : A →+* A) Q) :
    splitHom π p = (GeneralLinearGroup.map (π : A →+* B) p.val.1, p.val.2) :=
  rfl

private theorem coe_splitHom_fst (p : similitudeGroupOf K (σ : A →+* A) Q) :
    ((splitHom π p).1 : Matrix n n B) = (p.val.1 : Matrix n n A).map π := by
  ext i j
  rw [splitHom_apply, GeneralLinearGroup.map_apply, Matrix.map_apply, AlgHom.coe_toRingHom]

private theorem splitHom_snd (p : similitudeGroupOf K (σ : A →+* A) Q) :
    (splitHom π p).2 = p.val.2 := by
  rw [splitHom_apply]

variable {π}

private theorem splitHom_injective (hπ : Function.Injective fun a ↦ (π a, π (σ a)))
    (hQ : IsUnit Q) : Function.Injective (splitHom (σ := σ) (Q := Q) π) := by
  intro p q hpq
  have h₁ : (p.val.1 : Matrix n n A).map π = (q.val.1 : Matrix n n A).map π := by
    rw [← coe_splitHom_fst, hpq, coe_splitHom_fst]
  have h₂ : p.val.2 = q.val.2 := by rw [← splitHom_snd π, hpq, splitHom_snd]
  have h₃ := (map_comp_eq_transpose π hQ p).trans
    ((congrArg₂ (fun (M : Matrix n n B) (c : Kˣ) ↦
      ((c : K) • (Q.map π * M⁻¹ * (Q.map π)⁻¹))ᵀ) h₁ h₂).trans (map_comp_eq_transpose π hQ q).symm)
  refine Subtype.ext (Prod.ext (Units.ext (Matrix.ext fun i j ↦ hπ (Prod.ext ?_ ?_))) h₂)
  · exact congrFun (congrFun h₁ i) j
  · exact congrFun (congrFun h₃ i) j

private theorem splitHom_surjective (hσ : Function.Involutive σ)
    (hπ : Function.Bijective fun a ↦ (π a, π (σ a))) (hQ : IsUnit Q) {ε : A}
    (hε : (Q.map σ)ᵀ = ε • Q) : Function.Surjective (splitHom (σ := σ) (Q := Q) π) := by
  rintro ⟨h, c⟩
  have hq : IsUnit (Q.map π).det :=
    (isUnit_iff_isUnit_det _).mp (hQ.map (π.mapMatrix : Matrix n n A →ₐ[K] Matrix n n B))
  have hh : IsUnit (h : Matrix n n B).det := (isUnit_iff_isUnit_det _).mp h.isUnit
  -- `h'` is the prescribed second component, and `g` is the matrix with components `h` and `h'`
  obtain ⟨h', hh'⟩ : ∃ h', h' = ((c : K) • (Q.map π * (h : Matrix n n B)⁻¹ * (Q.map π)⁻¹))ᵀ :=
    ⟨_, rfl⟩
  have key : h'ᵀ * Q.map π * h = (c : K) • Q.map π := by
    rw [hh', transpose_transpose, Matrix.smul_mul, Matrix.smul_mul,
      nonsing_inv_mul_cancel_right _ _ hq, nonsing_inv_mul_cancel_right _ _ hh]
  choose g hg using fun i j ↦ hπ.surjective ((h : Matrix n n B) i j, h' i j)
  have hg₁ : (Matrix.of g).map π = h := Matrix.ext fun i j ↦ congrArg Prod.fst (hg i j)
  have hg₂ : (Matrix.of g).map (π ∘ σ) = h' := Matrix.ext fun i j ↦ congrArg Prod.snd (hg i j)
  have hQσ : Q.map (π ∘ σ) = π ε • (Q.map π)ᵀ := by
    rw [← transpose_transpose (Q.map (π ∘ σ)), ← map_map, ← transpose_map, hε]
    ext i j
    simp
  have hgQ : ((Matrix.of g).map σ)ᵀ * Q * Matrix.of g = (c : K) • Q := by
    have h₁ : (((Matrix.of g).map σ)ᵀ * Q * Matrix.of g).map π = ((c : K) • Q).map π := by
      rw [Matrix.map_mul, Matrix.map_mul, transpose_map, map_map, hg₁, hg₂, key]
      ext i j
      simp
    have h₂ : (((Matrix.of g).map σ)ᵀ * Q * Matrix.of g).map (π ∘ σ) =
        ((c : K) • Q).map (π ∘ σ) := by
      rw [← AlgHom.coe_comp, Matrix.map_mul, Matrix.map_mul, AlgHom.coe_comp, transpose_map,
        map_map, Function.comp_assoc, hσ.comp_self, Function.comp_id, hg₁, hg₂, hQσ,
        Matrix.mul_smul, Matrix.smul_mul]
      have hkey := congrArg Matrix.transpose key
      rw [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at hkey
      rw [hkey, transpose_smul, smul_comm, ← hQσ]
      ext i j
      simp
    exact Matrix.ext fun i j ↦ hπ.injective
      (Prod.ext (congrFun (congrFun h₁ i) j) (congrFun (congrFun h₂ i) j))
  have hunit : IsUnit (Matrix.of g) := by
    have hQdet : IsUnit Q.det := (isUnit_iff_isUnit_det _).mp hQ
    refine .of_mul_eq_one_right (((c⁻¹ : Kˣ) : K) • (Q⁻¹ * (((Matrix.of g).map σ)ᵀ * Q))) ?_
    rw [Matrix.smul_mul, Matrix.mul_assoc, hgQ, Matrix.mul_smul, nonsing_inv_mul _ hQdet, smul_smul,
      Units.inv_mul, one_smul]
  refine ⟨⟨(hunit.unit, c), mem_similitudeGroupOf_iff.mpr hgQ⟩,
    Prod.ext (Units.ext ?_) (splitHom_snd π _)⟩
  rw [coe_splitHom_fst, IsUnit.unit_spec, hg₁]

private theorem splitHom_bijective (hσ : Function.Involutive σ)
    (hπ : Function.Bijective fun a ↦ (π a, π (σ a))) (hQ : IsUnit Q) {ε : A}
    (hε : (Q.map σ)ᵀ = ε • Q) : Function.Bijective (splitHom (σ := σ) (Q := Q) π) :=
  ⟨splitHom_injective hπ.injective hQ, splitHom_surjective hσ hπ hQ hε⟩

/-- **The similitude group over a split algebra with involution.** Let `σ` be an involution of the
commutative `K`-algebra `A`, and let `π : A → B` be a homomorphism of `K`-algebras for which
`a ↦ (π a, π (σ a))` is bijective. For an invertible matrix `Q` over `A` with `σ(Q)ᵀ = ε Q`, the map
`(g, c) ↦ (π(g), c)` is an isomorphism from the similitude group of `Q` to `GL_n(B) × Kˣ`. -/
def equivOfBijective (π : A →ₐ[K] B) (hσ : Function.Involutive σ)
    (hπ : Function.Bijective fun a ↦ (π a, π (σ a))) (hQ : IsUnit Q) {ε : A}
    (hε : (Q.map σ)ᵀ = ε • Q) : similitudeGroupOf K (σ : A →+* A) Q ≃* GL n B × Kˣ :=
  .ofBijective (splitHom π) (splitHom_bijective hσ hπ hQ hε)

/-- The isomorphism sends `(g, c)` to `(π(g), c)`. -/
@[simp]
theorem equivOfBijective_apply (hσ : Function.Involutive σ)
    (hπ : Function.Bijective fun a ↦ (π a, π (σ a))) (hQ : IsUnit Q) {ε : A}
    (hε : (Q.map σ)ᵀ = ε • Q) (p : similitudeGroupOf K (σ : A →+* A) Q) :
    equivOfBijective π hσ hπ hQ hε p =
      (GeneralLinearGroup.map (π : A →+* B) p.val.1, p.val.2) := by
  rw [equivOfBijective, MulEquiv.ofBijective_apply, splitHom_apply]

end Matrix.similitudeGroupOf
