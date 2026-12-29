/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- The diagonal torus `Matrix.GeneralLinearGroup.diagonal`, the standard representation and its
-- action at a diagonal
-- matrix; this module also re-exports `Mathlib.RepresentationTheory.Character`, hence
-- `Representation`.
public import TauCeti.RepresentationTheory.ClassicalGroups.Torus
-- The determinant powers, the worked one-dimensional example at the end of the file.
public import TauCeti.RepresentationTheory.ClassicalGroups.Determinant
-- The characters `TauCeti.weightChar` of a split torus, and their injectivity in weight.
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
-- The independence of the joint eigenspaces of a representation, indexed by characters.
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
-- Pointwise commutation of commuting endomorphisms (`Commute.apply_apply`).
import TauCeti.Algebra.Group.Semiconj
-- The complement of a member of an independent spanning family by the others.
import TauCeti.Order.SupIndep
-- `Subrepresentation`, whose weight spaces are the traces of the ambient ones.
public import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Weights of the diagonal torus of the general linear group

A vector `w` of a representation `ρ` of `GL n k` has **weight** `l : Fin n → ℤ` when every
invertible diagonal matrix `GeneralLinearGroup.diagonal t` scales it by `∏ i, tᵢ ^ lᵢ`. The vectors
of weight `l` form
the **weight space** `TauCeti.weightSpace ρ l`, and this file builds that space and the two facts
that make weights a decomposition rather than a labelling: the weight spaces are independent, and
the standard representation is the internal direct sum of its weight spaces, which are its
coordinate lines.

The scalar `∏ i, tᵢ ^ lᵢ` is the split-torus character `TauCeti.weightChar k l`, built in
`TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic`. The weight space is an intersection of
eigenspaces, one for each point of the torus, so independence is that of the joint eigenspaces of a
representation indexed by characters — `TauCeti.iSupIndep_iInf_eigenspace_unitHom` — transported
along `l ↦ TauCeti.weightChar k l`. That transport needs the map to be injective, and that is
where the coefficients enter: over `𝔽₂` the torus is trivial
(`TauCeti.diagonalTorus_eq_bot`), every `l` gives the same character, and the whole module is a
weight space for every weight at once, so nothing is independent. Rather than fix the coefficients,
every statement below that separates weights takes `Function.Injective (weightChar k)` as a
hypothesis. `TauCeti.weightChar_injective` discharges it over an infinite field, and
`TauCeti.weightChar_injective_of_algebraRat` over a field that is a `ℚ`-algebra.

The definitions themselves need only a commutative ring, and are stated there.

## Main definitions

* `TauCeti.weightSpace`: the space of vectors on which the diagonal torus acts through
  `TauCeti.weightChar`.

## Main results

* `TauCeti.iSupIndep_weightSpace`: **the weight spaces of a representation of `GL n k` are
  independent**, as soon as distinct weights give distinct characters.
* `TauCeti.weightSpace_stdRep_single` and `TauCeti.weightSpace_stdRep_eq_bot`: the weight spaces of
  the standard representation are exactly its coordinate lines, the line `k ∙ eᵢ` carrying the
  weight `Pi.single i 1` and every other weight space vanishing.
* `TauCeti.isInternal_weightSpace_of_iSup_eq_top`: **a representation whose weight spaces span it
  is their internal direct sum**, as soon as distinct weights give distinct characters.
* `TauCeti.isCompl_weightSpace_iSup_ne`: in such a representation, each weight space is
  complementary to the span of the others.
* `TauCeti.isInternal_weightSpace_stdRep`: **the standard representation is the internal direct sum
  of its weight spaces.**
* `TauCeti.weightSpace_detPowerRep`: all of `det ^ m` has the constant weight `m`, that is, its
  weight space at the constant sequence `m` is `⊤`. Over a general commutative ring this says
  nothing about the other weight spaces — over `𝔽₂` all of them are `⊤` as well.
* `Representation.mapsTo_diagonal_weightSpace` and `Representation.restrict_diagonal_weightSpace`:
  the torus preserves each weight space, and acts on it through the weight character.
* `TauCeti.map_weightSpace_le_of_commute`: **an operator commuting with the torus action preserves
  every weight space**, so when the ambient representation is the internal direct sum of its weight
  spaces, a subrepresentation the operator cuts out inherits that decomposition.
* `Subrepresentation.weightSpace_toRepresentation`: **the weight spaces of a
  subrepresentation are the traces of the ambient ones**, with
  `Subrepresentation.weightSpace_toRepresentation_eq_bot_iff` giving the criterion for a weight
  not to occur in the subrepresentation.
* `Representation.IntertwiningMap.map_weightSpace_le` and `Representation.Equiv.map_weightSpace`:
  **intertwining maps preserve weights**, and an equivalence of representations matches their
  weight spaces, so that the weights of a representation are an isomorphism invariant
  (`Representation.Equiv.weightSpace_eq_bot_iff`).
* `TauCeti.eq_of_forall_sum_filter_lt_le` and
  `Representation.Equiv.eq_of_forall_sum_filter_lt_le`: the dominance order on integer weights is
  antisymmetric, and hence a highest weight is an isomorphism invariant.

## Implementation notes

The weight space is indexed by `l : Fin n → ℤ`, not by a character of the torus, because that is the
index the highest-weight theory runs on; `TauCeti.weightChar` is the translation between the two,
and the separation hypothesis says the translation is faithful.

The intersection defining `TauCeti.weightSpace` runs over `t : Fin n → kˣ` rather than over
`TauCeti.diagonalTorus k n` itself: `Matrix.GeneralLinearGroup.diagonal` is onto the torus
(`TauCeti.mem_diagonalTorus_iff_exists_diagGL`), so the two conditions agree, and the
coordinatewise form is the one every computation below uses.

Weight spaces are intersections of honest eigenspaces, not of generalised ones: a torus element
acts on a weight vector by an honest scalar, and independence is available in that form already.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 15.
-/

public section

open Matrix

universe u v

namespace TauCeti

section CommRing

variable {k : Type u} [CommRing k] {n : ℕ}
variable {W : Type v} [AddCommGroup W] [Module k W]

/-! ## The weight spaces of a representation -/

/-- The **weight space** of weight `l : Fin n → ℤ`: the vectors that every invertible diagonal
matrix `GeneralLinearGroup.diagonal t` scales by `∏ i, tᵢ ^ lᵢ`. -/
def weightSpace (ρ : Representation k (GL (Fin n) k) W) (l : Fin n → ℤ) : Submodule k W :=
  ⨅ t : Fin n → kˣ, Module.End.eigenspace (ρ (GeneralLinearGroup.diagonal t))
      ((weightChar k l t : kˣ) : k)

/-- Membership in a weight space is the eigen-relation at every point of the torus. -/
@[simp]
theorem mem_weightSpace_iff (ρ : Representation k (GL (Fin n) k) W) (l : Fin n → ℤ) (w : W) :
    w ∈ weightSpace ρ l ↔
      ∀ t : Fin n → kˣ, ρ (GeneralLinearGroup.diagonal t) w =
          ((weightChar k l t : kˣ) : k) • w := by
  simp [weightSpace]

/-- A weight vector is an eigenvector for each individual point of the torus. -/
theorem weightSpace_le_eigenspace (ρ : Representation k (GL (Fin n) k) W) (l : Fin n → ℤ)
    (t : Fin n → kˣ) :
    weightSpace ρ l ≤ Module.End.eigenspace (ρ (GeneralLinearGroup.diagonal t))
        ((weightChar k l t : kˣ) : k) :=
  iInf_le _ t

/-- The action of a torus element on a weight vector. -/
theorem apply_of_mem_weightSpace {ρ : Representation k (GL (Fin n) k) W} {l : Fin n → ℤ} {w : W}
    (hw : w ∈ weightSpace ρ l) (t : Fin n → kˣ) :
    ρ (GeneralLinearGroup.diagonal t) w = ((weightChar k l t : kˣ) : k) • w :=
  (mem_weightSpace_iff ρ l w).mp hw t

/-- A scalar matrix acts on a weight vector by the scalar raised to the weight's coordinate sum. -/
theorem apply_scalar_of_mem_weightSpace {ρ : Representation k (GL (Fin n) k) W}
    {l : Fin n → ℤ} {w : W} (hw : w ∈ weightSpace ρ l) (z : kˣ) :
    ρ (GeneralLinearGroup.scalar (Fin n) z) w = ((z ^ (∑ i, l i) : kˣ) : k) • w := by
  have h := apply_of_mem_weightSpace hw (fun _ ↦ z)
  rw [weightChar_apply, torusCharacter_def, Finset.prod_zpow_eq_zpow_sum, diagGL_const] at h
  exact h

/-- **An operator commuting with the torus action preserves every weight space.**  A weight space
is a joint eigenspace of the torus, and an operator commuting with an endomorphism carries each of
its eigenvectors to an eigenvector of the same eigenvalue.

The operator therefore acts on each weight space separately, which is how a subrepresentation cut
out of `W` by such an operator inherits a weight decomposition of `W` — when `W` has one, that is;
the statement itself says nothing about whether the weight spaces of `W` span it or are
independent. -/
theorem map_weightSpace_le_of_commute {ρ : Representation k (GL (Fin n) k) W} (l : Fin n → ℤ)
    {φ : Module.End k W} (hφ : ∀ t : Fin n → kˣ, Commute φ (ρ (GeneralLinearGroup.diagonal t))) :
    (weightSpace ρ l).map φ ≤ weightSpace ρ l := by
  rw [Submodule.map_le_iff_le_comap]
  intro w hw
  simp only [Submodule.mem_comap, mem_weightSpace_iff] at hw ⊢
  intro t
  rw [← (hφ t).apply_apply, hw t, map_smul]

/-- The span of the weight spaces other than `l` is stable under the torus. -/
theorem iSup_weightSpace_ne_le_comap {ρ : Representation k (GL (Fin n) k) W} (l : Fin n → ℤ)
    (t : Fin n → kˣ) :
    (⨆ (l' : Fin n → ℤ) (_ : l' ≠ l), weightSpace ρ l') ≤
      (⨆ (l' : Fin n → ℤ) (_ : l' ≠ l), weightSpace ρ l').comap
          (ρ (GeneralLinearGroup.diagonal t)) := by
  refine iSup₂_le fun l' hl' w hw ↦ ?_
  rw [Submodule.mem_comap, apply_of_mem_weightSpace hw]
  exact Submodule.smul_mem _ _ ((le_iSup₂ (f := fun l' (_ : l' ≠ l) ↦ weightSpace ρ l') l' hl') hw)

end CommRing

end TauCeti

namespace Representation

open TauCeti

variable {k : Type u} [CommRing k] {n : ℕ}
variable {W : Type v} [AddCommGroup W] [Module k W]

/-- The diagonal torus preserves every weight space. -/
theorem mapsTo_diagonal_weightSpace (ρ : Representation k (GL (Fin n) k) W) (l : Fin n → ℤ)
    (t : Fin n → kˣ) :
    Set.MapsTo (ρ (GeneralLinearGroup.diagonal t)) (weightSpace ρ l) (weightSpace ρ l) := by
  intro w hw
  rw [apply_of_mem_weightSpace hw]
  exact Submodule.smul_mem _ _ hw

/-- A point of the diagonal torus acts on a weight space as a scalar, the value of the weight
character. -/
theorem restrict_diagonal_weightSpace (ρ : Representation k (GL (Fin n) k) W) (l : Fin n → ℤ)
    (t : Fin n → kˣ) :
    (ρ (GeneralLinearGroup.diagonal t)).restrict
        (fun _ hw => ρ.mapsTo_diagonal_weightSpace l t hw) =
      ((weightChar k l t : kˣ) : k) • 1 := by
  ext w
  rw [LinearMap.coe_restrict_apply]
  simpa only [LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_smul] using
    apply_of_mem_weightSpace w.property t

end Representation

/-! ## The weight spaces of a subrepresentation -/

namespace Subrepresentation

open TauCeti

variable {k : Type u} [CommRing k] {n : ℕ}
variable {W : Type v} [AddCommGroup W] [Module k W]

/-- **The weight spaces of a subrepresentation are the traces of the ambient ones**: a vector of a
subrepresentation has weight `l` exactly when it has weight `l` in the ambient representation, the
torus acting on it by the same scalar either way. -/
theorem weightSpace_toRepresentation {ρ : Representation k (GL (Fin n) k) W}
    (S : Subrepresentation ρ) (l : Fin n → ℤ) :
    weightSpace S.toRepresentation l = (weightSpace ρ l).comap S.toSubmodule.subtype := by
  ext w
  simp only [mem_weightSpace_iff, Submodule.mem_comap, Submodule.coe_subtype]
  refine forall_congr' fun t => ?_
  rw [Subrepresentation.toRepresentation_apply_coe, Submodule.coe_smul]

/-- **A subrepresentation has no vector of weight `l` exactly when it meets the ambient weight
space trivially.**  This is the form in which a weight is ruled out for a subrepresentation cut out
of a weight-decomposed module. -/
theorem weightSpace_toRepresentation_eq_bot_iff {ρ : Representation k (GL (Fin n) k) W}
    (S : Subrepresentation ρ) (l : Fin n → ℤ) :
    weightSpace S.toRepresentation l = ⊥ ↔ S.toSubmodule ⊓ weightSpace ρ l = ⊥ := by
  rw [weightSpace_toRepresentation, ← Submodule.disjoint_iff_comap_eq_bot, disjoint_iff]

end Subrepresentation

namespace Representation.IntertwiningMap

open TauCeti

variable {k : Type u} [CommRing k] {n : ℕ}
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable {ρ : Representation k (GL (Fin n) k) V} {σ : Representation k (GL (Fin n) k) W}

/-- **An intertwining map carries vectors of weight `l` to vectors of weight `l`**: it commutes
with every torus element, so it maps each joint eigenvector to a joint eigenvector with the same
eigenvalues. -/
theorem map_weightSpace_le (f : IntertwiningMap ρ σ) (l : Fin n → ℤ) :
    (weightSpace ρ l).map f.toLinearMap ≤ weightSpace σ l := by
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_weightSpace_iff]
  intro t
  rw [f.toLinearMap_apply, ← f.isIntertwining, apply_of_mem_weightSpace hv, map_smul]

/-- Integer weight spaces spanning a representation also span any equivariant quotient. -/
theorem iSup_weightSpace_eq_top_of_surjective (f : IntertwiningMap ρ σ)
    (hf : Function.Surjective f) (hρ : ⨆ l : Fin n → ℤ, weightSpace ρ l = ⊤) :
    ⨆ l : Fin n → ℤ, weightSpace σ l = ⊤ := by
  apply top_le_iff.mp
  calc
    ⊤ = (⨆ l : Fin n → ℤ, weightSpace ρ l).map f.toLinearMap := by
      rw [hρ, Submodule.map_top, LinearMap.range_eq_top.mpr hf]
    _ = ⨆ l : Fin n → ℤ, (weightSpace ρ l).map f.toLinearMap := Submodule.map_iSup _ _
    _ ≤ ⨆ l : Fin n → ℤ, weightSpace σ l := iSup_mono f.map_weightSpace_le

end Representation.IntertwiningMap

namespace TauCeti

/-- **The dominance order on integer vectors is antisymmetric**: two vectors each of whose partial
sums `∑_{j < m}` bounds the other's agree. -/
theorem eq_of_forall_sum_filter_lt_le {n : ℕ} {a b : Fin n → ℤ}
    (hab : ∀ m : ℕ, ∑ j ∈ Finset.univ.filter fun j : Fin n => (j : ℕ) < m, a j ≤
      ∑ j ∈ Finset.univ.filter fun j : Fin n => (j : ℕ) < m, b j)
    (hba : ∀ m : ℕ, ∑ j ∈ Finset.univ.filter fun j : Fin n => (j : ℕ) < m, b j ≤
      ∑ j ∈ Finset.univ.filter fun j : Fin n => (j : ℕ) < m, a j) :
    a = b := by
  have heq (m : ℕ) := le_antisymm (hab m) (hba m)
  funext i
  have hset : (Finset.univ.filter fun j : Fin n => (j : ℕ) < i + 1) =
      insert i (Finset.univ.filter fun j : Fin n => (j : ℕ) < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hi : i ∉ Finset.univ.filter fun j : Fin n => (j : ℕ) < i := by simp
  have h := heq (i + 1)
  rw [hset, Finset.sum_insert hi, Finset.sum_insert hi, heq i] at h
  exact add_right_cancel h

end TauCeti

namespace Representation.Equiv

open TauCeti

variable {k : Type u} [CommRing k] {n : ℕ}
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable {ρ : Representation k (GL (Fin n) k) V} {σ : Representation k (GL (Fin n) k) W}

/-- **An equivalence of representations of `GL n k` carries each weight space onto the weight
space of the same weight**, so isomorphic representations have the same weights, with the same
multiplicities. -/
theorem map_weightSpace (e : ρ.Equiv σ) (l : Fin n → ℤ) :
    (weightSpace ρ l).map (e.toLinearEquiv : V →ₗ[k] W) = weightSpace σ l := by
  refine le_antisymm (e.toIntertwiningMap.map_weightSpace_le l) fun w hw => ?_
  refine ⟨e.symm w, e.symm.toIntertwiningMap.map_weightSpace_le l ⟨w, hw, rfl⟩, ?_⟩
  exact e.apply_symm_apply w

/-- **Isomorphic representations of `GL n k` have the same weights**: a weight space of one
vanishes exactly when the corresponding weight space of the other does. -/
theorem weightSpace_eq_bot_iff (e : ρ.Equiv σ) (l : Fin n → ℤ) :
    weightSpace ρ l = ⊥ ↔ weightSpace σ l = ⊥ := by
  rw [← e.map_weightSpace l, Submodule.map_eq_bot_iff]

/-- **A highest weight is an isomorphism invariant.** If the weight `a` occurs in `ρ` and dominates
every weight of `ρ`, and `b` plays the same role for `σ`, then a representation equivalence
`e : ρ ≃ σ` forces `a = b`. -/
theorem eq_of_forall_sum_filter_lt_le (e : ρ.Equiv σ) {a b : Fin n → ℤ}
    (ha : weightSpace ρ a ≠ ⊥)
    (hρ : ∀ l, weightSpace ρ l ≠ ⊥ → ∀ m : ℕ,
      ∑ j ∈ Finset.univ.filter fun j : Fin n => (j : ℕ) < m, l j ≤
        ∑ j ∈ Finset.univ.filter fun j : Fin n => (j : ℕ) < m, a j)
    (hb : weightSpace σ b ≠ ⊥)
    (hσ : ∀ l, weightSpace σ l ≠ ⊥ → ∀ m : ℕ,
      ∑ j ∈ Finset.univ.filter fun j : Fin n => (j : ℕ) < m, l j ≤
        ∑ j ∈ Finset.univ.filter fun j : Fin n => (j : ℕ) < m, b j) :
    a = b :=
  TauCeti.eq_of_forall_sum_filter_lt_le
    (hσ a ((e.weightSpace_eq_bot_iff a).not.mp ha))
    (hρ b ((e.weightSpace_eq_bot_iff b).not.mpr hb))

end Representation.Equiv

namespace TauCeti

section CommRing

variable {k : Type u} [CommRing k] {n : ℕ}

/-! ## The standard representation and the determinant powers -/

/-- The `i`-th standard basis vector has weight `Pi.single i 1`: a diagonal matrix scales it by its
`i`-th entry. -/
theorem basisFun_mem_weightSpace_stdRep (i : Fin n) :
    Pi.basisFun k (Fin n) i ∈ weightSpace (stdRep k n) (Pi.single i 1) := by
  rw [mem_weightSpace_iff]
  intro t
  rw [stdRep_diagGL_apply_basisFun, weightChar_single]

/-- The coordinate line `k ∙ eᵢ` consists of vectors of weight `Pi.single i 1`. -/
theorem span_basisFun_le_weightSpace_stdRep (i : Fin n) :
    Submodule.span k {Pi.basisFun k (Fin n) i} ≤ weightSpace (stdRep k n) (Pi.single i 1) := by
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact basisFun_mem_weightSpace_stdRep i

/-- The weight spaces of the standard representation span it, being its coordinate lines. -/
theorem iSup_weightSpace_stdRep_eq_top :
    ⨆ l : Fin n → ℤ, weightSpace (stdRep k n) l = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← (Pi.basisFun k (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact le_iSup (fun l : Fin n → ℤ ↦ weightSpace (stdRep k n) l) (Pi.single i 1)
    (basisFun_mem_weightSpace_stdRep i)

/-- **All of `det ^ m` has weight the constant sequence `m`**: a diagonal matrix acts on it by the
`m`-th power of the product of its entries. Over a commutative ring this leaves the other weight
spaces of `det ^ m` unconstrained — over `𝔽₂` the torus is trivial, so every one of them is `⊤`
too. -/
@[simp]
theorem weightSpace_detPowerRep (m : ℤ) :
    weightSpace (detPowerRep k n m) (fun _ ↦ m) = ⊤ := by
  refine top_le_iff.mp fun x _ ↦ ?_
  rw [mem_weightSpace_iff]
  intro t
  rw [detPowerRep_apply, weightChar_const, smul_eq_mul, det_diagGL]

end CommRing

/-! ## The weight spaces of the standard representation

Here the coefficients must separate weights, in the sense that `l ↦ weightChar k l` is injective;
`TauCeti.weightChar_injective` supplies that over an infinite field. -/

section Domain

variable {k : Type u} [CommRing k] [IsDomain k] {n : ℕ}

/-- **A nonzero coordinate pins the weight.** If a vector of weight `l` in the standard
representation has a nonzero `j`-th coordinate then `l = Pi.single j 1`. -/
theorem eq_single_of_mem_weightSpace_stdRep
    (hchar : Function.Injective (weightChar k (κ := Fin n))) {l : Fin n → ℤ} {w : Fin n → k}
    (hw : w ∈ weightSpace (stdRep k n) l) {j : Fin n} (hj : w j ≠ 0) :
    l = Pi.single j 1 := by
  refine hchar (MonoidHom.ext fun t ↦ ?_)
  have h := congrFun (apply_of_mem_weightSpace hw t) j
  rw [stdRep_diagGL_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [weightChar_single]
  exact Units.ext (mul_right_cancel₀ hj h).symm

/-- Off the weights `Pi.single i 1` the standard representation has no weight vectors. -/
theorem weightSpace_stdRep_eq_bot (hchar : Function.Injective (weightChar k (κ := Fin n)))
    {l : Fin n → ℤ} (hl : ∀ i : Fin n, l ≠ Pi.single i 1) :
    weightSpace (stdRep k n) l = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun w hw ↦ funext fun j ↦ ?_
  by_contra hj
  exact hl j (eq_single_of_mem_weightSpace_stdRep hchar hw hj)

/-- **The weight spaces of the standard representation are its coordinate lines.** -/
theorem weightSpace_stdRep_single (hchar : Function.Injective (weightChar k (κ := Fin n)))
    (i : Fin n) :
    weightSpace (stdRep k n) (Pi.single i 1) = Submodule.span k {Pi.basisFun k (Fin n) i} := by
  refine le_antisymm (fun w hw ↦ ?_) (span_basisFun_le_weightSpace_stdRep i)
  rw [Submodule.mem_span_singleton]
  refine ⟨w i, funext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji
    simp
  · have hzero : w j = 0 := by
      by_contra hj
      have hsingle := eq_single_of_mem_weightSpace_stdRep hchar hw hj
      have hone : (Pi.single i 1 : Fin n → ℤ) j = 1 := by rw [hsingle, Pi.single_eq_same]
      rw [Pi.single_eq_of_ne hji] at hone
      exact one_ne_zero hone.symm
    simp [hzero, Pi.basisFun_apply, hji]

end Domain

section Field

variable {k : Type u} [Field k] {n : ℕ}
variable {W : Type v} [AddCommGroup W] [Module k W]

/-- **The weight spaces of a representation of `GL n k` are independent**, as soon as distinct
weights give distinct characters of the torus. The weight spaces are the joint eigenspaces of the
representation `t ↦ ρ (GeneralLinearGroup.diagonal t)` of the torus indexed by the characters
`weightChar k l`, and
those are independent; the hypothesis makes the weight recoverable from its character, so indexing
by weights keeps them distinct. -/
theorem iSupIndep_weightSpace (hchar : Function.Injective (weightChar k (κ := Fin n)))
    (ρ : Representation k (GL (Fin n) k) W) :
    iSupIndep fun l : Fin n → ℤ ↦ weightSpace ρ l :=
  (iSupIndep_iInf_eigenspace_unitHom
      (ρ := (ρ : GL (Fin n) k →* Module.End k W).comp GeneralLinearGroup.diagonal)).comp hchar

/-- **Spanning is the whole of the weight-space decomposition.** Once distinct weights give
distinct characters, the weight spaces are independent for free, so a representation whose weight
spaces span it is their internal direct sum. -/
theorem isInternal_weightSpace_of_iSup_eq_top
    (hchar : Function.Injective (weightChar k (κ := Fin n)))
    {ρ : Representation k (GL (Fin n) k) W} (h : ⨆ l : Fin n → ℤ, weightSpace ρ l = ⊤) :
    DirectSum.IsInternal fun l : Fin n → ℤ ↦ weightSpace ρ l :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨iSupIndep_weightSpace hchar _, h⟩

/-- A weight space is complementary to the span of all the other weight spaces, when the weight
spaces span and distinct weights give distinct characters. -/
theorem isCompl_weightSpace_iSup_ne (hchar : Function.Injective (weightChar k (κ := Fin n)))
    {ρ : Representation k (GL (Fin n) k) W} (h : ⨆ l : Fin n → ℤ, weightSpace ρ l = ⊤)
    (l : Fin n → ℤ) :
    IsCompl (weightSpace ρ l) (⨆ (l' : Fin n → ℤ) (_ : l' ≠ l), weightSpace ρ l') :=
  (iSupIndep_weightSpace hchar ρ).isCompl_biSup_ne h l

/-- **The standard representation is the internal direct sum of its weight spaces**: the
weight-space decomposition in its smallest instance. -/
theorem isInternal_weightSpace_stdRep (hchar : Function.Injective (weightChar k (κ := Fin n))) :
    DirectSum.IsInternal fun l : Fin n → ℤ ↦ weightSpace (stdRep k n) l :=
  isInternal_weightSpace_of_iSup_eq_top hchar iSup_weightSpace_stdRep_eq_top

end Field

end TauCeti
