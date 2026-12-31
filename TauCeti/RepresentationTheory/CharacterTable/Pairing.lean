/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Conj
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import TauCeti.GroupTheory.Coset.Fiber

/-!
# The bilinear pairing of finite-group class functions

This file defines the normalized bilinear pairing on class functions of a finite group over a
semifield. When the coefficient field is algebraically closed and the group order is invertible,
irreducible characters are orthonormal for this pairing.

The pairing is bilinear, rather than Hermitian: complex conjugation enters only after restricting
to virtual characters.

Nondegeneracy is proved by pairing against the indicator function of a conjugacy class,
`TauCeti.ClassFunction.classIndicator`. The value of that pairing,
`TauCeti.ClassFunction.characterPairing_classIndicator_inv`, is of independent use: reading a
class function off its pairings against the class indicators is what turns the expansion of a class
function in the basis of irreducible characters into the second orthogonality relation.

Splitting the defining sum over a subgroup `N` and its complement,
`TauCeti.ClassFunction.characterPairing_eq_add_inv_index_mul` computes the pairing with a class
function glued from a class function of `N` on `N` and a class function of `G` off `N`.

Pulling class functions back along a surjection `G →* H` whose kernel has order nonzero in the
semifield preserves the pairing (`TauCeti.ClassFunction.characterPairing_comap_of_surjective`).

## References

* I. M. Isaacs, *Character Theory of Finite Groups* (1976), Chapter 2.
-/

public section

namespace TauCeti

universe u v

namespace ClassFunction

variable {k : Type u} {G : Type v} [Group G] [Fintype G]

section Semifield

variable [Semifield k]

/-- The normalized bilinear pairing of class functions on a finite group. -/
noncomputable def characterPairing :
    LinearMap.BilinForm k (ClassFunction k G) :=
  LinearMap.mk₂ k
    (fun f₁ f₂ => (Nat.card G : k)⁻¹ * ∑ g : G, f₁.val g * f₂.val g⁻¹)
    (by
      intro f₁ f₂ f₃
      simp [add_mul, Finset.sum_add_distrib, mul_add])
    (by
      intro c f₁ f₂
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      simp [Finset.mul_sum, mul_left_comm, mul_assoc])
    (by
      intro f₁ f₂ f₃
      simp [mul_add, Finset.sum_add_distrib])
    (by
      intro c f₁ f₂
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      simp [Finset.mul_sum, mul_left_comm])

/-- The defining formula for the character pairing. -/
theorem characterPairing_apply (f₁ f₂ : ClassFunction k G) :
    characterPairing f₁ f₂ =
      (Nat.card G : k)⁻¹ * ∑ g : G, f₁.val g * f₂.val g⁻¹ :=
  (rfl)

/-- The character pairing is symmetric. -/
theorem characterPairing_symm (f₁ f₂ : ClassFunction k G) :
    characterPairing f₁ f₂ = characterPairing f₂ f₁ := by
  rw [characterPairing_apply, characterPairing_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp [mul_comm]

/-- The bilinear form underlying `characterPairing` is symmetric. -/
theorem characterPairing_isSymm :
    characterPairing (k := k) (G := G).IsSymm :=
  ⟨characterPairing_symm⟩

/-- **The character pairing commutes with a change of coefficient semifield**: pairing the images
of two class functions under a semiring homomorphism `σ` gives the image of their pairing. -/
@[simp]
theorem characterPairing_map {k' : Type*} [Semifield k'] (σ : k →+* k')
    (f₁ f₂ : ClassFunction k G) :
    characterPairing (map σ f₁) (map σ f₂) = σ (characterPairing f₁ f₂) := by
  simp [characterPairing_apply]

/-- **The character pairing is invariant under inverting the group element**: the inversion twist
`TauCeti.ClassFunction.invMap` is an isometry of the pairing. -/
@[simp]
theorem characterPairing_invMap_invMap (f₁ f₂ : ClassFunction k G) :
    characterPairing (invMap f₁) (invMap f₂) = characterPairing f₁ f₂ := by
  rw [characterPairing_apply, characterPairing_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp

/-- **Inflation preserves the character pairing.** Pulling two class functions back along a
surjection `f : G →* H` does not change their pairing, if the order of the kernel is nonzero in the
semifield of coefficients. -/
theorem characterPairing_comap_of_surjective {H : Type*} [Group H] [Fintype H] (f : G →* H)
    (hf : Function.Surjective f) (hk : (Nat.card f.ker : k) ≠ 0) (α β : ClassFunction k H) :
    characterPairing (comap f α) (comap f β) = characterPairing α β := by
  have hcard : Nat.card G = Nat.card f.ker * Nat.card H :=
    (Subgroup.card_ker_mul_card_of_surjective hf).symm
  have hsum := f.sum_comp_of_surjective hf fun h ↦ α.val h * β.val h⁻¹
  simp only [characterPairing_apply, comap_apply, map_inv, hsum, hcard, Nat.cast_mul, mul_inv,
    nsmul_eq_mul]
  field_simp

/-- **The character pairing is invariant under a group isomorphism**: pulling two class functions
back along an isomorphism `e : H ≃* G` does not change their pairing. For an automorphism of `G`,
this says that automorphisms act on class functions by isometries of the pairing. -/
@[simp]
theorem characterPairing_comap_mulEquiv {H : Type*} [Group H] [Fintype H] (e : H ≃* G)
    (f₁ f₂ : ClassFunction k G) :
    characterPairing (comap (e : H →* G) f₁) (comap (e : H →* G) f₂) =
      characterPairing f₁ f₂ := by
  -- An isomorphism is a surjection with trivial kernel.
  refine characterPairing_comap_of_surjective (e : H →* G) e.surjective ?_ f₁ f₂
  rw [(MonoidHom.ker_eq_bot_iff (e : H →* G)).2 e.injective, Subgroup.card_bot, Nat.cast_one]
  exact one_ne_zero

/-- **Pairing against a class indicator evaluates a class function.** Pairing `f` with the indicator
of the class of `x⁻¹` returns the value of `f` at `x`, weighted by the size of the class of `x` and
the normalization `|G|⁻¹`. -/
theorem characterPairing_classIndicator_inv (f : ClassFunction k G) (x : G) :
    characterPairing f (classIndicator x⁻¹) =
      (Nat.card G : k)⁻¹ * (Nat.card (ConjClasses.mk x).carrier * f.val x) := by
  classical
  let : Fintype (ConjClasses.mk x).carrier := Fintype.ofFinite _
  have hcarrier : (ConjClasses.mk x).carrier = {g | IsConj g x} := by
    ext g
    simp only [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_ofPred_eq]
    exact ConjClasses.mk_eq_mk_iff_isConj
  have hconj (g : G) :
      ConjClasses.mk g⁻¹ = ConjClasses.mk x⁻¹ ↔ IsConj g x := by
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_inv_iff]
  rw [characterPairing_apply]
  congr 1
  calc
    _ = ∑ g : G, if IsConj g x then f.val g else 0 := by
      simp [classIndicator_apply, hconj, mul_ite]
    _ = ∑ g ∈ Finset.univ.filter (fun g => IsConj g x), f.val g := by
      rw [Finset.sum_filter]
    _ = ∑ _g ∈ Finset.univ.filter (fun g => IsConj g x), f.val x := by
      apply Finset.sum_congr rfl
      intro g hg
      exact ClassFunction.eq_of_isConj f (by simpa using Finset.mem_filter.mp hg |>.2)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hcarrier, Nat.card_eq_fintype_card]
      rw [(Fintype.card_ofFinset (p := {g | IsConj g x})
        (Finset.univ.filter fun g => IsConj g x) (by simp)).symm]

/-- The character pairing is nondegenerate when the group order is invertible in the semifield. -/
theorem characterPairing_nondegenerate [Invertible (Nat.card G : k)] :
    characterPairing (k := k) (G := G).Nondegenerate := by
  classical
  have hleft : (characterPairing (k := k) (G := G)).SeparatingLeft := by
    intro f hf
    apply Subtype.ext
    funext x
    by_contra hfx
    have hpair := hf (classIndicator (k := k) x⁻¹)
    rw [characterPairing_classIndicator_inv] at hpair
    exact (mul_ne_zero (inv_ne_zero (Invertible.ne_zero _))
      (mul_ne_zero (ConjClasses.card_carrier_cast_ne_zero (R := k) _ (Invertible.ne_zero _))
        hfx)) hpair
  exact ⟨hleft, fun f hf => hleft f fun g => (characterPairing_symm f g).trans (hf g)⟩

end Semifield

variable [Field k]

/-- Pairing with the trivial character is the normalized sum of the class-function values. -/
theorem characterPairing_ofCharacter_trivial_left (f : ClassFunction k G) :
    characterPairing (ofCharacter (Representation.trivial k G k)) f =
      (Nat.card G : k)⁻¹ * ∑ g : G, f.val g := by
  rw [characterPairing_symm, characterPairing_apply]
  simp only [ofCharacter_apply, Representation.char_trivial, Module.finrank_self, Nat.cast_one,
    mul_one]

open scoped Classical MonoidAlgebra in
/-- Pairing a character with `f` is the normalized trace of the action of the central group-algebra
element with coefficients `g ↦ f(g⁻¹)`. -/
theorem characterPairing_ofCharacter_eq_inv_card_mul_trace (f : ClassFunction k G)
    {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    characterPairing (ofCharacter ρ) f = (Nat.card G : k)⁻¹ *
      LinearMap.trace k V
        (ρ.asAlgebraHom (ofConjClassesCenter (toConjClasses (invMap f)) : k[G])) := by
  have h := ρ.trace_mul_asAlgebraHom_eq_sum (ofConjClassesCenter (toConjClasses (invMap f))) 1
  simp only [map_one, one_mul, ofConjClassesCenter_coeff, toConjClasses_mk, invMap_apply,
    smul_eq_mul] at h
  simp only [characterPairing_apply, ofCharacter_apply, h, mul_comm]

/-- If the group order is invertible in the coefficient field and the sum of a class function and
its left translate is constant, that constant is twice the pairing with the trivial character.
The identity also applies in characteristic two. -/
theorem two_mul_characterPairing_trivial_of_add_apply_mul_left_eq_const (f : ClassFunction k G)
    {c : G} {d : k} (hf : ∀ g, f.val g + f.val (c * g) = d)
    (hG : (Nat.card G : k) ≠ 0) :
    2 * characterPairing (ofCharacter (Representation.trivial k G k)) f = d := by
  have hsum := congrArg (fun u : G → k ↦ ∑ g, u g) (funext hf)
  simp only [Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul] at hsum
  have hreindex : ∑ g, f.val (c * g) = ∑ g, f.val g := Equiv.sum_comp (Equiv.mulLeft c) f.val
  rw [hreindex] at hsum
  rw [characterPairing_ofCharacter_trivial_left]
  field_simp
  linear_combination hsum

/-- The pairing of two representation characters is Mathlib's normalized character sum. -/
theorem characterPairing_ofCharacter {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W) :
    characterPairing (ofCharacter ρ) (ofCharacter σ) =
      (Nat.card G : k)⁻¹ * ∑ g : G, ρ.character g * σ.character g⁻¹ := by
  rw [characterPairing_apply]
  simp only [ofCharacter_apply]

/-- The pairing of two finite-dimensional representation characters is Mathlib's normalized
character sum. -/
theorem characterPairing_ofFDRep (V W : FDRep k G) :
    characterPairing (ofFDRep V) (ofFDRep W) =
      (Nat.card G : k)⁻¹ * ∑ g : G, V.character g * W.character g⁻¹ := by
  rw [characterPairing_apply]
  simp only [ofFDRep_apply]

/-- The character pairing computes the dimension of an intertwiner space. -/
theorem characterPairing_ofCharacter_eq_finrank {V W : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [Invertible (Nat.card G : k)] (ρ : Representation k G V) (σ : Representation k G W) :
    characterPairing (ofCharacter ρ) (ofCharacter σ) =
      Module.finrank k (Representation.IntertwiningMap σ ρ) := by
  rw [characterPairing_ofCharacter]
  exact Representation.card_inv_mul_sum_char_mul_char_eq_finrank σ ρ

/-- When `σ` admits no nonzero intertwiner into `ρ`, the self-pairing of `χ_ρ - χ_σ` is
`dim End(ρ) + dim End(σ)`: the cross terms are the dimensions of the intertwiner spaces between
`ρ` and `σ` in the two directions, which agree by symmetry of the pairing. -/
theorem characterPairing_ofCharacter_sub_self {V W : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [Invertible (Nat.card G : k)] (ρ : Representation k G V) (σ : Representation k G W)
    [Subsingleton (Representation.IntertwiningMap σ ρ)] :
    characterPairing (ofCharacter ρ - ofCharacter σ) (ofCharacter ρ - ofCharacter σ) =
      Module.finrank k (Representation.IntertwiningMap ρ ρ) +
        Module.finrank k (Representation.IntertwiningMap σ σ) := by
  have hρσ : characterPairing (ofCharacter ρ) (ofCharacter σ) = 0 := by
    rw [characterPairing_ofCharacter_eq_finrank, Module.finrank_zero_of_subsingleton,
      Nat.cast_zero]
  simp only [map_sub, LinearMap.sub_apply]
  rw [characterPairing_symm (ofCharacter σ), hρσ, characterPairing_ofCharacter_eq_finrank,
    characterPairing_ofCharacter_eq_finrank]
  ring

open scoped Classical in
/-- The character pairing of irreducible characters is Kronecker orthonormal. -/
theorem characterPairing_ofCharacter_orthonormal {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Invertible (Nat.card G : k)] [IsAlgClosed k]
    (ρ : Representation k G V) (σ : Representation k G W) [ρ.IsIrreducible] [σ.IsIrreducible] :
    characterPairing (ofCharacter ρ) (ofCharacter σ) =
      if Nonempty (Representation.Equiv σ ρ) then (1 : k) else 0 := by
  rw [characterPairing_ofCharacter]
  exact Representation.char_orthonormal ρ σ

/-- An irreducible character pairs to `1` with itself. -/
@[simp]
theorem characterPairing_ofCharacter_self {V : Type*} [AddCommGroup V] [Module k V]
    [Invertible (Nat.card G : k)] [IsAlgClosed k]
    (ρ : Representation k G V) [ρ.IsIrreducible] :
    characterPairing (ofCharacter ρ) (ofCharacter ρ) = 1 := by
  classical
  have hrefl : Nonempty (Representation.Equiv ρ ρ) := ⟨Representation.Equiv.refl ρ⟩
  rw [characterPairing_ofCharacter_orthonormal ρ ρ, ite_eq_left hrefl]

/-- The characters of inequivalent irreducible representations pair to `0`.

Algebraic closure is not needed here: by Schur's lemma the intertwiners between inequivalent
irreducibles already form a subsingleton over any field. -/
@[simp]
theorem characterPairing_ofCharacter_eq_zero {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V)
    (σ : Representation k G W) [ρ.IsIrreducible] [σ.IsIrreducible]
    (h : IsEmpty (σ.Equiv ρ)) : characterPairing (ofCharacter ρ) (ofCharacter σ) = 0 := by
  by_cases hG : (Nat.card G : k) = 0
  · rw [characterPairing_ofCharacter, hG, inv_zero, zero_mul]
  have := invertibleOfNonzero hG
  have := ρ.asModuleEquiv.finiteDimensional
  have := σ.asModuleEquiv.finiteDimensional
  rw [characterPairing_ofCharacter_eq_finrank ρ σ, Module.finrank_zero_of_subsingleton,
    Nat.cast_zero]

/-- The character pairing computes the dimension of a morphism space in `FDRep`. -/
theorem characterPairing_ofFDRep_eq_finrank [Invertible (Nat.card G : k)] (V W : FDRep k G) :
    characterPairing (ofFDRep V) (ofFDRep W) = Module.finrank k (W ⟶ V) := by
  rw [characterPairing_ofFDRep]
  exact FDRep.scalar_product_char_eq_finrank_equivariant W V

open scoped Classical in
/-- The character pairing of simple finite-dimensional representations is Kronecker orthonormal. -/
theorem characterPairing_ofFDRep_orthonormal [Invertible (Nat.card G : k)] [IsAlgClosed k]
    (V W : FDRep k G) [CategoryTheory.Simple V] [CategoryTheory.Simple W] :
    characterPairing (ofFDRep V) (ofFDRep W) =
      if Nonempty (V ≅ W) then (1 : k) else 0 := by
  rw [characterPairing_ofFDRep]
  exact FDRep.char_orthonormal V W

/-- The character of a simple object of `FDRep k G` pairs to `1` with itself. -/
@[simp]
theorem characterPairing_ofFDRep_self [Invertible (Nat.card G : k)] [IsAlgClosed k]
    (V : FDRep k G) [CategoryTheory.Simple V] :
    characterPairing (ofFDRep V) (ofFDRep V) = 1 := by
  classical
  have hrefl : Nonempty (V ≅ V) := ⟨CategoryTheory.Iso.refl V⟩
  rw [characterPairing_ofFDRep_orthonormal V V, ite_eq_left hrefl]

/-- The characters of non-isomorphic simple objects of `FDRep k G` pair to `0`.

Algebraic closure is not needed here: by Schur's lemma the morphism space between
non-isomorphic simple objects is already zero-dimensional over any field. -/
@[simp]
theorem characterPairing_ofFDRep_eq_zero
    (V W : FDRep k G) [CategoryTheory.Simple V] [CategoryTheory.Simple W] (h : IsEmpty (V ≅ W)) :
    characterPairing (ofFDRep V) (ofFDRep W) = 0 := by
  by_cases hG : (Nat.card G : k) = 0
  · rw [characterPairing_ofFDRep, hG, inv_zero, zero_mul]
  have := invertibleOfNonzero hG
  rw [characterPairing_ofFDRep_eq_finrank V W,
    CategoryTheory.finrank_hom_simple_simple_eq_zero_of_not_iso k fun i => h.elim i.symm,
    Nat.cast_zero]

/-- **The pairing with a class function glued from a class function of a subgroup and one of `G`.**
If `F` agrees with the class function `Y` of the subgroup `N` on `N`, and with `Θ` off `N`, then
splitting the sum over `G` into `N` and its complement gives
`⟨c, F⟩_G = ⟨c, Θ⟩_G + n⁻¹ (⟨c|_N, Y⟩_N - ⟨c|_N, Θ|_N⟩_N)` for the index `n` of `N`. This holds
over any field and for any subgroup. -/
theorem characterPairing_eq_add_inv_index_mul {N : Subgroup G} [Fintype N]
    {Y : ClassFunction k N} {Θ F : ClassFunction k G} (hres : ∀ n : N, F.val n = Y.val n)
    (hoff : Set.EqOn F.val Θ.val (N : Set G)ᶜ) (c : ClassFunction k G) :
    characterPairing c F = characterPairing c Θ + (N.index : k)⁻¹ *
      (characterPairing (comap N.subtype c) Y -
        characterPairing (comap N.subtype c) (comap N.subtype Θ)) := by
  classical
  -- split a sum over `G` into the sum over `N` and the sum over the complement of `N`
  have hsplit (u : G → k) : ∑ g, u g = ∑ n : N, u n + ∑ g with g ∉ N, u g := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ N) u,
      Finset.sum_subtype (p := (· ∈ N)) _ (by simp) u]
  have hon : ∑ n : N, c.val n * F.val (n : G)⁻¹ = ∑ n : N, c.val n * Y.val n⁻¹ :=
    Finset.sum_congr rfl fun n _ => by rw [← hres n⁻¹, Subgroup.coe_inv]
  have hoff' : ∑ g with g ∉ N, c.val g * F.val g⁻¹ = ∑ g with g ∉ N, c.val g * Θ.val g⁻¹ :=
    Finset.sum_congr rfl fun g hg => by
      rw [hoff (x := g⁻¹) (by simpa using (Finset.mem_filter.mp hg).2)]
  simp only [characterPairing_apply, comap_apply, Subgroup.subtype_apply, Subgroup.coe_inv]
  rw [hsplit fun g => c.val g * F.val g⁻¹, hsplit fun g => c.val g * Θ.val g⁻¹, hon, hoff',
    ← N.index_mul_card, Nat.cast_mul, mul_inv]
  ring

end ClassFunction

end TauCeti
