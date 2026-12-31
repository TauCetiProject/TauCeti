/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Simple
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Biproduct
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.AbelianVariety.PoincareReducibility
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Sigma
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Multiplicity

/-!
# Decomposition of abelian varieties up to isogeny

Every abelian variety `A` over a field has finitely many simple abelian subvarieties
`i₁ : B₁ ⟶ A, …, iₙ : Bₙ ⟶ A` such that the addition map `B₁ × ⋯ × Bₙ ⟶ A` is an isogeny
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isSimple_isClosedImmersion_isIsogeny_prod`). The
simple factors are unique up to isogeny and order
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_equiv_isIsogeny_of_isSimple`).

Collecting isogenous factors, `A` is isogenous to a product of powers
`B₁ ^ n₁ × ⋯ × Bᵣ ^ nᵣ` of pairwise nonisogenous simple abelian varieties with `nᵢ ≠ 0`
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isSimple_isIsogeny_piObj_piObj`). The
isogeny classes of the `Bᵢ` and their multiplicities `nᵢ` are determined by `A`
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_equiv_eq_and_isIsogeny_of_isSimple`).

## The proof

An abelian variety of nonzero dimension contains a simple abelian subvariety `B`, which has a
complement `C` up to isogeny by Poincaré's reducibility theorem
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isClosedImmersion_isIsogeny_prod`), of smaller
dimension than `A`. The existence follows by induction on the dimension.

In the category `TauCeti.AlgebraicGeometry.AbelianVariety.WithCoefficients ℚ K` of abelian varieties
with rational homomorphisms, products are biproducts and the isomorphic objects are the isogenous
abelian varieties. A simple abelian variety has a division ring of endomorphisms there, so the
uniqueness is the Krull–Schmidt theorem.

## References

* D. Mumford, *Abelian Varieties*, §19, Theorem 1 and its corollaries.
* J. S. Milne, *Abelian Varieties* (2008), §10: the decomposition of an abelian variety up to
  isogeny into simple factors.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

universe u w w'

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K]

/-! ### Simple factors -/

/-- Let `i k : F k ⟶ A` be homomorphisms such that `i k.succ` factors as `i' k ≫ j` through a
homomorphism `j : C ⟶ A`. If the addition map `F 0 × C ⟶ A` of `i 0` and `j` and the addition map
`F 1 × ⋯ × F n ⟶ C` of the `i' k` are isogenies, then so is the addition map `F 0 × ⋯ × F n ⟶ A` of
the `i k`. -/
private theorem isIsogeny_prod_π_comp_of_succ {A C : AbelianVariety K} {n : ℕ}
    {F : Fin (n + 1) → AbelianVariety K} {i : ∀ k, F k ⟶ A} {j : C ⟶ A}
    {i' : ∀ k : Fin n, F k.succ ⟶ C} (hi : ∀ k : Fin n, i k.succ = i' k ≫ j)
    (h : IsIsogeny ((prod.fst (F 0) C ≫ i 0) * (prod.snd (F 0) C ≫ j)))
    (h' : IsIsogeny (∏ k, Pi.π (fun k : Fin n ↦ F k.succ) k ≫ i' k)) :
    IsIsogeny (∏ k, Pi.π F k ≫ i k) := by
  -- `prod (F 0) C` is the tensor product `F 0 ⊗ C`, so that `piFinSuccIso` and `⊗ₘ` apply.
  have h₀ : IsIsogeny ((fst (F 0) C ≫ i 0) * (snd (F 0) C ≫ j)) := by
    rwa [cartesianMonoidalCategory_fst, cartesianMonoidalCategory_snd]
  convert (isIsogeny_of_isIso (piFinSuccIso F).hom).comp
    (((isIsogeny_id (F 0)).tensorHom h').comp h₀) using 1
  simp [Fin.prod_univ_succ, hi]

/-- **Decomposition into simple abelian subvarieties.** Every abelian variety `A` over a field has
finitely many simple abelian subvarieties whose addition map to `A` is an isogeny. -/
theorem exists_isSimple_isClosedImmersion_isIsogeny_prod (A : AbelianVariety K) :
    ∃ (n : ℕ) (B : Fin n → AbelianVariety K) (i : ∀ k, B k ⟶ A), (∀ k, IsSimple (B k)) ∧
      (∀ k, IsClosedImmersion (Hom.toSchemeHom (i k))) ∧ IsIsogeny (∏ k, Pi.π B k ≫ i k) := by
  induction hd : A.dim using WellFoundedLT.induction generalizing A with
  | ind d ih =>
  subst hd
  by_cases hA : A.dim = 0
  · refine ⟨0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, ?_⟩
    have hz : IsZero (∏ᶜ (Fin.elim0 : Fin 0 → AbelianVariety K)) :=
      (isZero_iff_dim_eq_zero _).mpr (by simp)
    have := hz.isIso ((isZero_iff_dim_eq_zero A).mpr hA) (∏ k, Pi.π _ k ≫ k.elim0)
    exact isIsogeny_of_isIso _
  obtain ⟨B₀, i₀, hB₀, hi₀⟩ := exists_isSimple_isClosedImmersion hA
  obtain ⟨C, j, hj, hφ⟩ := exists_isClosedImmersion_isIsogeny_prod i₀ inferInstance
  have hC : C.dim < A.dim := by
    have h₀ := hB₀.dim_pos
    rw [← hφ.dim_eq, dim_prod]
    rw [← finrank_tangentSpace_eq_dim B₀] at h₀ ⊢
    rw [← finrank_tangentSpace_eq_dim C]
    norm_cast at h₀ ⊢
    lia
  obtain ⟨n, B, i, hB, hi, hψ⟩ := ih _ hC C rfl
  -- `P 0` is `⟨B₀, i₀⟩` and `P k.succ` is `⟨B k, i k ≫ j⟩` by the definition of `Fin.cons`. The
  -- last step uses this.
  let P : Fin (n + 1) → Σ B : AbelianVariety K, B ⟶ A := Fin.cons ⟨B₀, i₀⟩ fun k ↦ ⟨B k, i k ≫ j⟩
  have hij (k : Fin n) : IsClosedImmersion (Hom.toSchemeHom (i k ≫ j)) := by
    rw [Hom.toSchemeHom_comp]
    infer_instance
  exact ⟨n + 1, fun k ↦ (P k).1, fun k ↦ (P k).2, Fin.cases hB₀ hB, Fin.cases hi₀ hij,
    isIsogeny_prod_π_comp_of_succ (i' := i) (fun _ ↦ rfl) hφ hψ⟩

section Finite

variable {ι : Type w} {κ : Type w'} [Finite ι] [Finite κ] {A : AbelianVariety K}
  {B : ι → AbelianVariety K} {C : κ → AbelianVariety K}

/-! ### Uniqueness of the simple factors -/

/-- **Uniqueness of the simple factors.** If two finite products of simple abelian varieties have
isogenies to the same abelian variety, then their factors agree up to isogeny and order. -/
theorem exists_equiv_isIsogeny_of_isSimple (hB : ∀ i, IsSimple (B i)) (hC : ∀ j, IsSimple (C j))
    {f : ∏ᶜ B ⟶ A} {g : ∏ᶜ C ⟶ A} (hf : IsIsogeny f) (hg : IsIsogeny g) :
    ∃ σ : ι ≃ κ, ∀ i, ∃ h : B i ⟶ C (σ i), IsIsogeny h := by
  obtain ⟨e⟩ := exists_isIsogeny_piObj_iff_nonempty_iso_biproduct.mp ⟨f, hf⟩
  obtain ⟨e'⟩ := exists_isIsogeny_piObj_iff_nonempty_iso_biproduct.mp ⟨g, hg⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_iso_of_biproduct_iso_of_isLocalRing _ _
    (fun i ↦ (hB i).isLocalRing_end_withCoefficients)
    (fun j ↦ have := (hC j).isLocalRing_end_withCoefficients; indecomposable_of_isLocalRing_end)
    (e ≪≫ e'.symm)
  exact ⟨σ, fun i ↦ WithCoefficients.nonempty_iso_iff_exists_isIsogeny.mp (hσ i)⟩

/-! ### Multiplicities -/

/-- **Decomposition into powers of simple abelian varieties.** Every abelian variety over a field
is isogenous to a finite product of powers, with nonzero exponents, of pairwise nonisogenous simple
abelian varieties. -/
theorem exists_isSimple_isIsogeny_piObj_piObj (A : AbelianVariety K) :
    ∃ (r : ℕ) (B : Fin r → AbelianVariety K) (n : Fin r → ℕ), (∀ k, IsSimple (B k)) ∧
      (Pairwise fun k l ↦ ∀ h : B k ⟶ B l, ¬ IsIsogeny h) ∧ (∀ k, n k ≠ 0) ∧
      ∃ f : (∏ᶜ fun k ↦ ∏ᶜ fun _ : Fin (n k) ↦ B k) ⟶ A, IsIsogeny f := by
  obtain ⟨m, B, i, hB, -, hf⟩ := exists_isSimple_isClosedImmersion_isIsogeny_prod A
  obtain ⟨e⟩ := exists_isIsogeny_piObj_iff_nonempty_iso_biproduct.mp ⟨_, hf⟩
  obtain ⟨r, s, n, hn, hs, ⟨e'⟩⟩ := exists_iso_biproduct_sigma_pairwise_isEmpty_iso
    fun k ↦ (⟨B k⟩ : WithCoefficients ℚ K)
  refine ⟨r, B ∘ s, n, fun k ↦ hB (s k), fun k l hkl h hh ↦ (hs hkl).false ?_, hn,
    exists_isIsogeny_piObj_piObj_iff_nonempty_iso_biproduct.mpr ⟨e'.symm ≪≫ e⟩⟩
  exact (WithCoefficients.nonempty_iso_iff_exists_isIsogeny.mpr ⟨h, hh⟩).some

/-- **Uniqueness of the multiplicities.** If two finite products of powers, with nonzero exponents,
of pairwise nonisogenous simple abelian varieties have isogenies to the same abelian variety, then
the simple abelian varieties agree up to isogeny and order, and corresponding ones have the same
exponent. -/
theorem exists_equiv_eq_and_isIsogeny_of_isSimple (hB : ∀ i, IsSimple (B i))
    (hC : ∀ j, IsSimple (C j)) (hBB : Pairwise fun i j ↦ ∀ h : B i ⟶ B j, ¬ IsIsogeny h)
    (hCC : Pairwise fun i j ↦ ∀ h : C i ⟶ C j, ¬ IsIsogeny h) {n : ι → ℕ} {m : κ → ℕ}
    (hn : ∀ i, n i ≠ 0) (hm : ∀ j, m j ≠ 0)
    {f : (∏ᶜ fun i ↦ ∏ᶜ fun _ : Fin (n i) ↦ B i) ⟶ A}
    {g : (∏ᶜ fun j ↦ ∏ᶜ fun _ : Fin (m j) ↦ C j) ⟶ A} (hf : IsIsogeny f) (hg : IsIsogeny g) :
    ∃ σ : ι ≃ κ, ∀ i, n i = m (σ i) ∧ ∃ h : B i ⟶ C (σ i), IsIsogeny h := by
  obtain ⟨e⟩ := exists_isIsogeny_piObj_piObj_iff_nonempty_iso_biproduct.mp ⟨f, hf⟩
  obtain ⟨e'⟩ := exists_isIsogeny_piObj_piObj_iff_nonempty_iso_biproduct.mp ⟨g, hg⟩
  have key {X Y : AbelianVariety K} (h : ∀ f : X ⟶ Y, ¬ IsIsogeny f) :
      IsEmpty ((⟨X⟩ : WithCoefficients ℚ K) ≅ ⟨Y⟩) :=
    not_nonempty_iff.mp (WithCoefficients.nonempty_iso_iff_exists_isIsogeny.not.mpr
      (not_exists.mpr h))
  obtain ⟨σ, hσ⟩ := exists_equiv_eq_and_iso_of_biproduct_sigma_iso_of_isLocalRing
    (fun i ↦ (hB i).isLocalRing_end_withCoefficients)
    (fun j ↦ have := (hC j).isLocalRing_end_withCoefficients; indecomposable_of_isLocalRing_end)
    (fun _ _ h ↦ key (hBB h)) (fun _ _ h ↦ key (hCC h)) hn hm (e ≪≫ e'.symm)
  exact ⟨σ, fun i ↦ ⟨(hσ i).1, WithCoefficients.nonempty_iso_iff_exists_isIsogeny.mp (hσ i).2⟩⟩

end Finite

end TauCeti.AlgebraicGeometry.AbelianVariety
