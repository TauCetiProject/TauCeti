/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Idempotent.Monoid
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import TauCeti.RingTheory.FilteredAlgebra.Basic
import TauCeti.LinearAlgebra.Matrix.Idempotent.Elementary
import TauCeti.RingTheory.AdicCompletion.CompleteFiltration
import TauCeti.RingTheory.FilteredAlgebra.Idempotent
import TauCeti.RingTheory.FilteredAlgebra.Matrix
import TauCeti.RingTheory.Idempotents.Lifting.Jacobson
import TauCeti.RingTheory.LocalRing.RingHom.Matrix

/-!
# Idempotent matrices modulo an ideal in the Jacobson radical

Let `f : R →+* S` be a surjective homomorphism of rings, not necessarily commutative, whose kernel
lies in the Jacobson radical of `R`. Idempotent matrices over `R`, possibly of different sizes, are
equivalent as soon as their images over `S` are. So the homomorphism `V(R) → V(S)` of idempotent
monoids (`TauCeti.IdempotentMonoid`) is injective. In terms of modules, finitely generated
projective modules `P` and `Q` over `R` are isomorphic as soon as `P / JP ≅ Q / JQ`, for `J` the
kernel of `f`. Idempotent matrices with equal images are even conjugate, by an invertible matrix
which maps to `1`.

If moreover idempotent matrices lift from `S` to `R`, then `V(R) → V(S)` is bijective. This holds
when `R` is complete for a filtration `F` by two-sided ideals and the kernel of `f` is a step `Fᵐ`,
`m ≠ 0`, in particular for the quotient by a nilpotent ideal. In general surjectivity fails: for the
semilocal principal ideal domain `R = {a / b ∈ ℚ : 2 ∤ b, 3 ∤ b}`, whose quotient by the radical is
`ℤ/2 × ℤ/3`, it is the diagonal `ℕ → ℕ × ℕ`.

## Main results

* `Matrix.exists_units_mul_mul_eq_of_map_eq_of_ker_le_jacobson`: idempotent matrices over `R` with
  the same image over `S` are conjugate by an invertible matrix which maps to `1`.
* `Matrix.idempotentEquivalent_map_iff_of_ker_le_jacobson`: idempotent matrices over `R` are
  equivalent exactly when their images over `S` are.
* `TauCeti.IdempotentMonoid.map_injective_of_ker_le_jacobson`: `V(R) → V(S)` is injective.
* `TauCeti.IdempotentMonoid.map_surjective_of_surjOn`,
  `TauCeti.IdempotentMonoid.map_bijective_of_surjOn`: `V(R) → V(S)` is surjective, and
  then bijective, when idempotent matrices lift.
* `TauCeti.IdempotentMonoid.map_bijective_of_isCompleteFiltration`: `V(R) → V(S)` is bijective when
  the kernel is a step `Fᵐ`, `m ≠ 0`, of a complete filtration of `R`.
* `TauCeti.IdempotentMonoid.map_bijective_of_isNilpotent_ker`: `V(R) → V(S)` is bijective when the
  kernel is nilpotent.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Chapter II, Lemma 2.2.
* H. Bass, *Algebraic K-Theory*, Chapter III, §2.
-/

public section

open Matrix TauCeti

/-- **Two lifts of an idempotent matrix are conjugate.** Let `f : R →+* S` be a ring homomorphism
whose kernel lies in the Jacobson radical. Idempotent matrices `e` and `e'` over `R` with the same
image over `S` are conjugate, `u⁻¹ e u = e'`, by an invertible matrix `u` such that `u` and `u⁻¹`
map to `1`. -/
theorem Matrix.exists_units_mul_mul_eq_of_map_eq_of_ker_le_jacobson {R S n : Type*} [Ring R]
    [Ring S] [Fintype n] [DecidableEq n] {f : R →+* S} (hJ : RingHom.ker f ≤ Ring.jacobson R)
    {e e' : Matrix n n R} (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (h : e.map f = e'.map f) :
    ∃ u : (Matrix n n R)ˣ, u.val.map f = 1 ∧ u⁻¹.val.map f = 1 ∧ u⁻¹.val * e * u.val = e' := by
  have hJ' := RingHom.ker_mapMatrix_le_jacobson (n := n) hJ
  obtain ⟨u, hu, hu', hconj⟩ :=
    he.exists_units_mul_mul_eq_of_map_eq_of_ker_le_jacobson hJ' he' (by simpa using h)
  exact ⟨u, by simpa using hu, by simpa using hu', hconj⟩

/-- **Equivalence of idempotent matrices is detected modulo the Jacobson radical.** Let
`f : R →+* S` be a surjective ring homomorphism whose kernel lies in the Jacobson radical. Two
idempotent matrices over `R`, possibly of different sizes, are equivalent exactly when their
images over `S` are. -/
theorem Matrix.idempotentEquivalent_map_iff_of_ker_le_jacobson {R S ι κ : Type*} [Ring R] [Ring S]
    [Fintype ι] [Fintype κ] {f : R →+* S} (hf : Function.Surjective f)
    (hJ : RingHom.ker f ≤ Ring.jacobson R) {e : Matrix ι ι R} {g : Matrix κ κ R}
    (he : IsIdempotentElem e) (hg : IsIdempotentElem g) :
    IdempotentEquivalent (e.map f) (g.map f) ↔ IdempotentEquivalent e g := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩
  -- Up to equivalence `e` maps to `(0 ⊕ f(g)) ⊕ 0`, so it is conjugate to `(0 ⊕ g) ⊕ 0`.
  obtain ⟨e', hee', hmap⟩ := h.exists_idempotentEquivalent_map_eq hf he
  have he' := hee'.isIdempotentElem_right
  obtain ⟨u, -, -, hu⟩ := Matrix.exists_units_mul_mul_eq_of_map_eq_of_ker_le_jacobson hJ he'
    ((IsIdempotentElem.zero.fromBlocks_zero₁₂_zero₂₁ hg).fromBlocks_zero₁₂_zero₂₁ .zero)
    (by simpa [Matrix.fromBlocks_map, Matrix.map_zero f (map_zero f)] using hmap)
  refine (hee'.trans ?_).trans (hg.idempotentEquivalent_fromBlocks_fromBlocks_zero ι (ι ⊕ κ))
  simpa only [inv_inv, hu] using idempotentEquivalent_conj he' u⁻¹

namespace TauCeti.IdempotentMonoid

variable {R S : Type*} [Ring R] [Ring S] {f : R →+* S}

/-- **`V(R) → V(S)` is injective modulo the Jacobson radical**: this holds for a surjective ring
homomorphism `R →+* S` whose kernel lies in the Jacobson radical of `R`. -/
theorem map_injective_of_ker_le_jacobson (hf : Function.Surjective f)
    (hJ : RingHom.ker f ≤ Ring.jacobson R) : Function.Injective (map f.toNonUnitalRingHom) := by
  intro x y h
  induction x using ind with | mk n e he =>
  induction y using ind with | mk m g hg =>
  rw [map_toNonUnitalRingHom_mk, map_toNonUnitalRingHom_mk, mk_eq_mk_iff] at h
  exact mk_eq_mk ((idempotentEquivalent_map_iff_of_ker_le_jacobson hf hJ he hg).1 h)

/-- **`V(R) → V(S)` is surjective when idempotent matrices lift** along `f : R →+* S`. -/
theorem map_surjective_of_surjOn {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S}
    (hlift : ∀ n : ℕ, Set.SurjOn (f.mapMatrix : Matrix (Fin n) (Fin n) R →+* _)
      {e | IsIdempotentElem e} {e | IsIdempotentElem e}) :
    Function.Surjective (map f.toNonUnitalRingHom) := by
  intro y
  induction y using ind with | mk n g hg =>
  obtain ⟨e, he, rfl⟩ := hlift n hg
  exact ⟨mk e he, map_toNonUnitalRingHom_mk f e he⟩

/-- **`V(R) → V(S)` is bijective when idempotent matrices lift modulo the radical.** Here
`f : R →+* S` is surjective, its kernel lies in the Jacobson radical of `R`, and every idempotent
matrix over `S` is the image of one over `R`. -/
theorem map_bijective_of_surjOn (hf : Function.Surjective f)
    (hJ : RingHom.ker f ≤ Ring.jacobson R)
    (hlift : ∀ n : ℕ, Set.SurjOn (f.mapMatrix : Matrix (Fin n) (Fin n) R →+* _)
      {e | IsIdempotentElem e} {e | IsIdempotentElem e}) :
    Function.Bijective (map f.toNonUnitalRingHom) :=
  ⟨map_injective_of_ker_le_jacobson hf hJ, map_surjective_of_surjOn hlift⟩

/-- **`V(R)` is insensitive to complete ideals.** If `R` is complete and separated for a filtration
by two-sided ideals, and `f : R →+* S` is surjective with kernel a step `Fᵐ`, `m ≠ 0`, of the
filtration, then `V(R) → V(S)` is bijective. -/
theorem map_bijective_of_isCompleteFiltration {F : AlgFiltration R}
    (hF : IsCompleteFiltration F.ideal) {m : ℕ} (hm : m ≠ 0) (hf : Function.Surjective f)
    (hker : RingHom.ker f = F.ideal m) : Function.Bijective (map f.toNonUnitalRingHom) :=
  map_bijective_of_surjOn hf (hker.trans_le (AlgFiltration.ideal_le_jacobson hF hm)) fun n ↦
    AlgFiltration.surjOn_isIdempotentElem_mapMatrix (Fin n) hF hm hf hker

/-- **`V(R)` is insensitive to nilpotent ideals.** If `f : R →+* S` is surjective with nilpotent
kernel, then `V(R) → V(S)` is bijective. -/
theorem map_bijective_of_isNilpotent_ker (hf : Function.Surjective f)
    (hker : IsNilpotent (RingHom.ker f)) : Function.Bijective (map f.toNonUnitalRingHom) :=
  map_bijective_of_isCompleteFiltration
    (Ideal.isCompleteFiltration_algFiltration_of_isNilpotent hker) one_ne_zero hf
    (by rw [Ideal.algFiltration_ideal, Submodule.pow_one])

end TauCeti.IdempotentMonoid
