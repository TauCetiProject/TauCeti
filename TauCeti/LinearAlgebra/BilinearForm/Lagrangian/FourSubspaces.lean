/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.Basis.Pi
import TauCeti.LinearAlgebra.BilinearForm.Isotropic
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Prod.Graph

/-!
# Isotropic subspaces meeting four Lagrangians

Consider two coordinate subspaces and the graphs of the identity and a diagonal operator.
If a subspace meets each of these in at least half its dimension, its first coordinate
subspace is invariant under the operator. Distinct eigenvalues then force any nonzero
such subspace to contain a pair of basis vectors with nonzero pairing.

This adapts the four coordinate and graph subspaces in the proof of Lawrence and
Venkatesh's Lemma 6.4. Requiring the witness to be isotropic excludes it already for
these four Lagrangians. The resulting tuple witnesses properness of the simultaneous
half-dimension incidence locus, including in characteristic two.

## References

* Brian Lawrence and Akshay Venkatesh, *Diophantine problems and p-adic period mappings*,
  [arXiv:1807.02721v3](https://arxiv.org/abs/1807.02721v3), §6, Lemma 6.4 and its proof,
  pp. 33–34.
-/

public section

open Module Submodule Function

namespace LinearMap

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

private theorem symplectic_basis_pairings [Fintype ι] [DecidableEq ι] {b : Basis (ι ⊕ ι) K V}
    (hb : BilinForm.toMatrix b B = Matrix.J ι K) (i j : ι) :
    B (b (.inl i)) (b (.inl j)) = 0 ∧ B (b (.inr i)) (b (.inr j)) = 0 ∧
    B (b (.inl i)) (b (.inr j)) = -(1 : Matrix ι ι K) i j ∧
    B (b (.inr i)) (b (.inl j)) = (1 : Matrix ι ι K) i j := by
  simp only [← toMatrix_apply b, hb]
  simp [Matrix.J]

private theorem graph_eq_orthogonal [Fintype ι] [DecidableEq ι] {b : Basis (ι ⊕ ι) K V}
    (hb : BilinForm.toMatrix b B = Matrix.J ι K)
    {D : (ι → K) →ₗ[K] (ι → K)} {a : ι → K}
    (hD : ∀ i, D (Pi.basisFun K ι i) = a i • Pi.basisFun K ι i) :
    range (b.sumInlCoord + b.sumInrCoord.comp D) =
      B.orthogonal (range (b.sumInlCoord + b.sumInrCoord.comp D)) := by
  have := b.finiteDimensional_of_finite
  apply range_eq_orthogonal_of_basis (nondegenerate_of_toMatrix_eq_J hb) (Pi.basisFun K ι)
  · intro x y h
    apply sub_eq_zero.mp
    apply ((b.sumInlCoord_eq_sumInrCoord_iff (x - y) (D y - D x)).mp ?_).1
    rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add, add_comm (b.sumInrCoord (D y))]
    simpa only [LinearMap.add_apply, LinearMap.comp_apply] using h
  · rw [finrank_pi, finrank_eq_card_basis b, Fintype.card_sum, two_mul]
  · intro i j
    obtain ⟨hll, hrr, hlr, hrl⟩ := symplectic_basis_pairings hb i j
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hD, map_smul, map_add,
      Basis.sumInlCoord_basisFun, Basis.sumInrCoord_basisFun,
      LinearMap.smul_apply, smul_eq_mul, hll, hrr, hlr, hrl]
    by_cases hij : i = j <;> simp [hij]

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
  let e := b.sumInlCoord
  let f := b.sumInrCoord
  have hef (x y) : e x = f y → x = 0 ∧ y = 0 := (b.sumInlCoord_eq_sumInrCoord_iff x y).mp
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
      simpa only [p, f, Basis.sumInrCoord_basisFun] using
        (symplectic_basis_pairings hb i j).2.1
  · exact fun a ↦ graph_eq_orthogonal hb (hD a)
  · intro a ha W hW h₁ h₂ h₃ h₄
    have h0 : D 0 = 0 := p.ext fun i ↦ by simp [hD]
    have h1 : D 1 = LinearMap.id := p.ext fun i ↦ by simp [hD]
    have hG0 : G 0 = range e := by simp only [G, h0, LinearMap.comp_zero, add_zero]
    have hG1 : G 1 = range (e + f) := by simp only [G, h1, LinearMap.comp_id]
    rw [hG0] at h₂
    rw [hG1] at h₃
    refine eq_bot_of_le_orthogonal_of_four_ranges hW p hef ?_ (hD a) ha h₂ h₁ h₃ h₄
    intro i
    simp only [p, e, f, Basis.sumInlCoord_basisFun, Basis.sumInrCoord_basisFun,
      (symplectic_basis_pairings hb i i).2.2.1]
    simp

end BilinForm

end LinearMap
