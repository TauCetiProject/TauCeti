/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.BilinearForm.Isotropic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Isotropic subspaces meeting four Lagrangians

Consider two coordinate subspaces and the graphs of the identity and a diagonal operator.
If a subspace meets each of these in at least half its dimension, its first coordinate
subspace is invariant under the operator. Distinct eigenvalues then force any nonzero
such subspace to contain a pair of basis vectors with nonzero pairing.

This gives the linear algebra witness for the four Lagrangians in §7.10 of the
Mordell–Lawrence–Venkatesh roadmap, including in characteristic two.
-/

public section

open Module Submodule Function

namespace LinearMap

section Graph

variable {K U V : Type*} [DivisionRing K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] {W : Submodule K V} [FiniteDimensional K W]

/-- If the intersections with the second coordinate space and a graph have dimensions
adding up to at least that of `W`, the graph map sends the first slice of `W` into its
second slice. The two coordinate maps need not span the ambient space. -/
theorem mapsTo_comap_of_finrank_inf_range {e f : U →ₗ[K] V} {D : U →ₗ[K] U}
    (hef : ∀ x y, e x = f y → x = 0)
    (hd : finrank K W ≤ finrank K ↥(W ⊓ range (e + f.comp D)) + finrank K ↥(W ⊓ range f)) :
    Set.MapsTo D (W.comap e) (W.comap f) := by
  let G := e + f.comp D
  change finrank K W ≤ finrank K ↥(W ⊓ range G) + finrank K ↥(W ⊓ range f) at hd
  have hdis : Disjoint (W ⊓ range G) (W ⊓ range f) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨_, x, rfl⟩ ⟨_, y, hxy⟩
    change f y = e x + f (D x) at hxy
    have hx : x = 0 := hef x (y - D x) (by rw [map_sub, hxy, add_sub_cancel_right])
    rw [hx, map_zero]
  have hsum : (W ⊓ range G) ⊔ (W ⊓ range f) = W := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left)
    have := finiteDimensional_of_le (inf_le_left : W ⊓ range G ≤ W)
    have := finiteDimensional_of_le (inf_le_left : W ⊓ range f ≤ W)
    rw [← finrank_sup_add_finrank_inf_eq, hdis.eq_bot, finrank_bot, add_zero] at hd
    exact hd
  intro x hx
  have hw : e x ∈ (W ⊓ range G) ⊔ (W ⊓ range f) := by rw [hsum]; exact hx
  obtain ⟨_, ⟨hu, u, rfl⟩, _, ⟨_, v, rfl⟩, heq⟩ := Submodule.mem_sup.mp hw
  change e u + f (D u) + f v = e x at heq
  have hux : x = u := by
    apply sub_eq_zero.mp
    apply hef _ (D u + v)
    rw [map_sub, map_add, ← heq, add_assoc, add_sub_cancel_left]
  subst x
  exact show f (D u) ∈ W from (W.add_mem_iff_right hx).mp hu

end Graph

namespace BilinForm

variable {K U V ι : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

/-- An isotropic subspace meeting each of two coordinate spaces, the diagonal and
the graph of a diagonal operator in at least half its dimension is zero, provided
the eigenvalues are distinct and each pair of corresponding basis vectors pairs
nontrivially. Neither alternation nor nondegeneracy of the ambient form is needed. -/
theorem eq_bot_of_le_orthogonal_of_four_ranges {W : Submodule K V} [FiniteDimensional K W]
    (hW : W ≤ B.orthogonal W) (b : Basis ι K U) {e f : U →ₗ[K] V} {D : U →ₗ[K] U}
    (hef : ∀ x y, e x = f y → x = 0 ∧ y = 0)
    (hp : ∀ i, B (e (b i)) (f (b i)) ≠ 0)
    {a : ι → K} (hD : ∀ i, D (b i) = a i • b i) (ha : Injective a)
    (he : finrank K W ≤ 2 * finrank K ↥(W ⊓ range e))
    (hf : finrank K W ≤ 2 * finrank K ↥(W ⊓ range f))
    (hi : finrank K W ≤ 2 * finrank K ↥(W ⊓ range (e + f)))
    (hg : finrank K W ≤ 2 * finrank K ↥(W ⊓ range (e + f.comp D))) : W = ⊥ := by
  have h₁ : ∀ x y, e x = f y → x = 0 := fun x y h ↦ (hef x y h).1
  have h₂ : ∀ x y, f x = e y → x = 0 := fun x y h ↦ (hef y x h.symm).2
  have hdiag : Set.MapsTo (LinearMap.id : U →ₗ[K] U) (W.comap e) (W.comap f) :=
    mapsTo_comap_of_finrank_inf_range h₁ (by rw [comp_id]; omega)
  have hsymm : Set.MapsTo (LinearMap.id : U →ₗ[K] U) (W.comap f) (W.comap e) :=
    mapsTo_comap_of_finrank_inf_range h₂ (by rw [comp_id, add_comm f]; omega)
  have hgraph : Set.MapsTo D (W.comap e) (W.comap f) :=
    mapsTo_comap_of_finrank_inf_range h₁ (by omega)
  have hzero : W.comap e = ⊥ := by
    rw [b.eq_span_self_mem hD ha (fun _ hx ↦ hsymm (hgraph hx))]
    refine eq_bot_iff.mpr (span_le.mpr ?_)
    rintro _ ⟨i, rfl, hx⟩
    exact (hp i (mem_orthogonal_iff.mp (hW (hdiag hx)) _ hx)).elim
  have hbot : W ⊓ range e = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨hx, x, rfl⟩
    have hx' : x ∈ W.comap e := hx
    rw [hzero, Submodule.mem_bot] at hx'
    rw [hx', map_zero]
    exact zero_mem _
  rw [hbot, finrank_bot] at he
  exact Submodule.finrank_eq_zero.mp (by omega)

private theorem exists_coordinate_maps {K V : Type*} [Semiring K] [AddCommMonoid V]
    [Module K V] [Finite ι] (b : Basis (ι ⊕ ι) K V) :
    ∃ e f : (ι → K) →ₗ[K] V, (∀ x y, e x = f y → x = 0 ∧ y = 0) ∧
      (∀ i, e (Pi.basisFun K ι i) = b (.inl i)) ∧ (∀ i, f (Pi.basisFun K ι i) = b (.inr i)) := by
  classical
  let E := (LinearEquiv.sumArrowLequivProdArrow ι ι K K).symm.trans b.equivFun.symm
  refine ⟨E.toLinearMap.comp (inl K _ _), E.toLinearMap.comp (inr K _ _), ?_, ?_, ?_⟩
  · intro x y h
    have hh : (x, (0 : ι → K)) = (0, y) := E.injective h
    exact ⟨congrArg Prod.fst hh, (congrArg Prod.snd hh).symm⟩
  all_goals
    intro i
    apply b.equivFun.injective
    ext j
    cases j <;> simp [E, Pi.basisFun_apply, Pi.single_apply, eq_comm]

private theorem range_eq_orthogonal_of_basis [FiniteDimensional K V] (hnd : B.Nondegenerate)
    (p : Basis ι K U) {g : U →ₗ[K] V} (hg : Injective g) (hd : 2 * finrank K U = finrank K V)
    (h : ∀ i j, B (g (p i)) (g (p j)) = 0) : range g = B.orthogonal (range g) := by
  have hz : B.comp g g = 0 := BilinForm.ext_basis p h
  have hle : range g ≤ B.orthogonal (range g) := by
    rintro _ ⟨x, rfl⟩
    rw [mem_orthogonal_iff]
    rintro _ ⟨y, rfl⟩
    change B.comp g g y x = 0
    rw [hz]
    rfl
  rw [eq_orthogonal_iff_two_mul_finrank_eq hnd hle, finrank_range_of_inj hg, hd]

private theorem graph_eq_orthogonal [Fintype ι] [DecidableEq ι] {b : Basis (ι ⊕ ι) K V}
    (hb : BilinForm.toMatrix b B = Matrix.J ι K) {e f : (ι → K) →ₗ[K] V}
    (he : ∀ i, e (Pi.basisFun K ι i) = b (.inl i))
    (hf : ∀ i, f (Pi.basisFun K ι i) = b (.inr i))
    {D : (ι → K) →ₗ[K] (ι → K)} {a : ι → K}
    (hD : ∀ i, D (Pi.basisFun K ι i) = a i • Pi.basisFun K ι i) :
    range (e + f.comp D) = B.orthogonal (range (e + f.comp D)) := by
  have := b.finiteDimensional_of_finite
  obtain ⟨e', f', hef, he', hf'⟩ := exists_coordinate_maps b
  have heq : e' = e := (Pi.basisFun K ι).ext fun i ↦ (he' i).trans (he i).symm
  have hfq : f' = f := (Pi.basisFun K ι).ext fun i ↦ (hf' i).trans (hf i).symm
  subst e' f'
  apply range_eq_orthogonal_of_basis (nondegenerate_of_toMatrix_eq_J hb) (Pi.basisFun K ι)
  · intro x y h
    apply sub_eq_zero.mp
    apply (hef (x - y) (D y - D x) _).1
    rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add, add_comm (f (D y))]
    exact h
  · rw [finrank_pi, finrank_eq_card_basis b, Fintype.card_sum, two_mul]
  · intro i j
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hD, map_smul, he, hf, map_add,
      LinearMap.smul_apply, smul_eq_mul, ← toMatrix_apply b, hb]
    by_cases hij : i = j
    · subst j
      simp [Matrix.J]
    · simp [Matrix.J, hij]

/-- **Four Lagrangians in arbitrary characteristic.** A symplectic space admits a
Lagrangian `L` and a family of Lagrangians `G` indexed by the diagonal entries of an
operator. For any injective choice `a`, the only isotropic subspace meeting each of
`L`, `G 0`, `G 1` and `G a` in at least half its dimension is zero. In particular over
an infinite field one can always make such a choice, including when `d = 0`. -/
theorem IsAlt.exists_four_lagrangians [FiniteDimensional K V] (hB : B.IsAlt)
    (hnd : B.Nondegenerate) :
    ∃ d : ℕ, 2 * d = finrank K V ∧
      ∃ (L : Submodule K V) (G : (Fin d → K) → Submodule K V),
        L = B.orthogonal L ∧ (∀ a, G a = B.orthogonal (G a)) ∧
        ∀ a, Injective a → ∀ W : Submodule K V, W ≤ B.orthogonal W →
          finrank K W ≤ 2 * finrank K ↥(W ⊓ L) →
          finrank K W ≤ 2 * finrank K ↥(W ⊓ G 0) →
          finrank K W ≤ 2 * finrank K ↥(W ⊓ G 1) →
          finrank K W ≤ 2 * finrank K ↥(W ⊓ G a) → W = ⊥ := by
  obtain ⟨d, b, hb⟩ := hB.exists_basis_toMatrix_eq_J hnd
  obtain ⟨e, f, hef, he, hf⟩ := exists_coordinate_maps b
  let p := Pi.basisFun K (Fin d)
  let D := fun a : Fin d → K ↦ p.constr K (fun i ↦ a i • p i)
  have hD (a : Fin d → K) (i : Fin d) : D a (p i) = a i • p i := p.constr_basis _ _ i
  have hd : 2 * d = finrank K V := by
    rw [finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin, two_mul]
  let G := fun a ↦ range (e + f.comp (D a))
  refine ⟨d, hd, range f, G, ?_, ?_, ?_⟩
  · apply range_eq_orthogonal_of_basis hnd p
    · intro x y h
      exact sub_eq_zero.mp (hef 0 (x - y) (by rw [map_zero, map_sub, h, sub_self])).2
    · rwa [finrank_pi, Fintype.card_fin]
    · intro i j
      dsimp only [p]
      rw [hf, hf, ← toMatrix_apply b, hb]
      simp [Matrix.J]
  · exact fun a ↦ graph_eq_orthogonal hb he hf (hD a)
  · intro a ha W hW h₁ h₂ h₃ h₄
    have h0 : D 0 = 0 := p.ext fun i ↦ by simp [hD]
    have h1 : D 1 = LinearMap.id := p.ext fun i ↦ by simp [hD]
    have hG0 : G 0 = range e := by simp only [G, h0, LinearMap.comp_zero, add_zero]
    have hG1 : G 1 = range (e + f) := by simp only [G, h1, LinearMap.comp_id]
    rw [hG0] at h₂
    rw [hG1] at h₃
    refine eq_bot_of_le_orthogonal_of_four_ranges hW p hef ?_ (hD a) ha h₂ h₁ h₃ h₄
    intro i
    dsimp only [p]
    rw [he, hf, ← toMatrix_apply b, hb]
    simp [Matrix.J]

end BilinForm

end LinearMap
