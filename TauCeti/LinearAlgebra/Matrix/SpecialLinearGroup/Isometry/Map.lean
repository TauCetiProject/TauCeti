/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.Basic

/-!
# Special isometry groups under change of rings

Let `f : K → L` be a homomorphism of commutative rings that intertwines endomorphisms `σ` of `K`
and `τ` of `L`. Applying `f` to the entries carries the determinant-one isometries of the
`σ`-sesquilinear form with Gram matrix `Q` to those of the `τ`-sesquilinear form with Gram matrix
`f(Q)`. So the special isometry group is a functor of the ring with its endomorphism and its form.

## Main definitions

* `Matrix.specialIsometryGroupMap f hf hQ`: the group homomorphism
  `Q.specialIsometryGroup σ →* Q'.specialIsometryGroup τ` for `f(Q) = Q'`.
-/

public section

namespace Matrix

variable {n K L M : Type*} [Fintype n] [DecidableEq n] [CommRing K] [CommRing L] [CommRing M]
  {σ : K →+* K} {τ : L →+* L} {υ : M →+* M} {Q : Matrix n n K} {Q' : Matrix n n L}
  {Q'' : Matrix n n M}

/-- Applying `f` to the entries of a determinant-one isometry of `Q` gives one of `f(Q)`. -/
theorem map_mem_specialIsometryGroup (f : K →+* L) (hf : ∀ x, f (σ x) = τ (f x))
    (hQ : Q.map f = Q') {g : SpecialLinearGroup n K} (hg : g ∈ Q.specialIsometryGroup σ) :
    SpecialLinearGroup.map f g ∈ Q'.specialIsometryGroup τ := by
  have hστ : ((g : Matrix n n K).map f).map τ = ((g : Matrix n n K).map σ).map f := by
    ext i j
    simp [hf]
  rw [mem_specialIsometryGroup_iff] at hg ⊢
  rw [SpecialLinearGroup.map_apply_coe, hστ, ← transpose_map, ← hQ,
    ← Matrix.map_mul, ← Matrix.map_mul, hg]

/-- The homomorphism of special isometry groups that applies `f` to the entries of a matrix. -/
def specialIsometryGroupMap (f : K →+* L) (hf : ∀ x, f (σ x) = τ (f x)) (hQ : Q.map f = Q') :
    Q.specialIsometryGroup σ →* Q'.specialIsometryGroup τ :=
  ((SpecialLinearGroup.map f).domRestrict _).codRestrict _
    fun g ↦ map_mem_specialIsometryGroup f hf hQ g.property

/-- The image of an isometry is its image in the special linear group. -/
@[simp]
theorem coe_specialIsometryGroupMap (f : K →+* L) (hf : ∀ x, f (σ x) = τ (f x))
    (hQ : Q.map f = Q') (g : Q.specialIsometryGroup σ) :
    (specialIsometryGroupMap f hf hQ g : SpecialLinearGroup n L) =
      SpecialLinearGroup.map f (g : SpecialLinearGroup n K) :=
  (rfl)

/-- The identity of the ring induces the identity of the special isometry group. -/
@[simp]
theorem specialIsometryGroupMap_id (hf : ∀ x, RingHom.id K (σ x) = σ (RingHom.id K x))
    (hQ : Q.map (RingHom.id K) = Q) :
    specialIsometryGroupMap (RingHom.id K) hf hQ = MonoidHom.id (Q.specialIsometryGroup σ) := by
  ext g i j
  simp

/-- The homomorphisms of special isometry groups compose. -/
theorem specialIsometryGroupMap_comp (f : K →+* L) (f' : L →+* M)
    (hf : ∀ x, f (σ x) = τ (f x)) (hf' : ∀ x, f' (τ x) = υ (f' x))
    (hQ : Q.map f = Q') (hQ' : Q'.map f' = Q'') :
    (specialIsometryGroupMap f' hf' hQ').comp (specialIsometryGroupMap f hf hQ) =
      specialIsometryGroupMap (f'.comp f) (fun x ↦ by simp [hf, hf'])
        (by rw [← hQ', ← hQ, Matrix.map_map, RingHom.coe_comp]) := by
  ext g i j
  simp

/-- An injective ring homomorphism induces an injective homomorphism of special isometry
groups. -/
theorem specialIsometryGroupMap_injective {f : K →+* L} (hf : ∀ x, f (σ x) = τ (f x))
    (hQ : Q.map f = Q') (hinj : Function.Injective f) :
    Function.Injective (specialIsometryGroupMap f hf hQ) := fun g g' h ↦
  specialIsometryGroup_ext <| Matrix.map_injective hinj <| by
    simpa using congrArg
      (fun g : Q'.specialIsometryGroup τ ↦ ((g : SpecialLinearGroup n L) : Matrix n n L)) h

end Matrix
