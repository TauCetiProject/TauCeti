/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Classification
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Laurent
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Decomposition
import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.Rep.DirectSum.Decomposition

/-!
# Multiplicities in a rational representation, read off the torus character

A finite-dimensional rational representation `ρ` of `GL n ℂ` is a direct sum of rational Weyl
modules `V_λ`, one for each of finitely many dominant weights `λ` counted with multiplicity
(`TauCeti.IsRationalRep.exists_nonempty_equiv_directSum_rationalWeylRep`). This file shows that
the multiplicity of `V_λ` in `ρ`, the dimension of the space of intertwining maps `V_λ → ρ`, is the
coordinate of the torus character of `ρ` at the torus character of `V_λ`:

* the torus character of `ρ` is a combination `∑_λ c_λ χ_λ` of the torus characters `χ_λ` of the
  `V_λ` with natural coefficients in exactly one way, and `c_λ = dim Hom(V_λ, ρ)`;
* if `ρ` is polynomial, its torus character is a combination `∑_ν c_ν s_ν(x₁, …, xₙ)` of Schur
  polynomials of diagrams with at most `n` rows with natural coefficients in exactly one way, and
  `c_ν` is the multiplicity of the Schur module of shape `ν`.

The bound on the number of rows cannot be dropped: the Schur polynomials of taller diagrams vanish
in `n` variables, so their coefficients are arbitrary. Rationality cannot be dropped either. The
representation of `GL 1 ℂ = ℂˣ` on `ℂ²` by the matrices `!![1, log |t|; 0, 1]` has character `2`,
twice the trivial one, but the trivial representation has multiplicity one in it.

The proof compares `ρ` with the direct sum of `c_λ` copies of each `V_λ`. The two have the same
torus character, so they are equivalent
(`TauCeti.IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq`), and in a direct sum of
irreducible representations the multiplicity is the number of summands of the given class. This
gives the uniqueness of the coefficients as well. For existence, a polynomial representation has
only nonnegative weights (`TauCeti.IsPolynomialRep.nonneg_of_weightSpace_ne_bot`), so only the
`V_λ` with `λ` the weight of a Young diagram occur in it.

## Main results

* `TauCeti.IsRationalRep.finrank_intertwiningMap_eq_of_character_diagonal_eq_sum`: the multiplicity
  formula for an arbitrary family of pairwise non-isomorphic irreducible rational representations.
* `TauCeti.IsRationalRep.existsUnique_character_diagonal_eq_sum_rationalWeylFDRep` and
  `TauCeti.IsRationalRep.finrank_intertwiningMap_rationalWeylFDRep`: the unique expansion of the
  torus character of a rational representation, and its coefficients as multiplicities.
* `TauCeti.IsPolynomialRep.existsUnique_character_diagonal_eq_sum_diagramSchurPoly` and
  `TauCeti.IsRationalRep.finrank_intertwiningMap_schurFunctor`: **multiplicities are Schur
  coordinates**.
* `TauCeti.IsPolynomialRep.finrank_intertwiningMap_rationalWeylFDRep_eq_zero`: a rational Weyl
  module whose highest weight has a negative coordinate does not occur in a polynomial
  representation.
* `FDRep.finrank_hom_rationalWeylFDRep` and `FDRep.finrank_hom_schurFunctor`: the multiplicity
  formulas in `FDRep ℂ (GL (Fin n) ℂ)`.
* `TauCeti.finrank_hom_schurFunctor_tensor`: the multiplicities in a tensor product of two Schur
  modules are the coefficients of the product of their Schur polynomials.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  Chapter 7, Appendix 2, pp. 442–446.
* Colin Defant, `EnumerativeCombinatorics/GLRepresentation/Multiplicity.lean` in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. The results here adapt its
  `exists_multiset_decomposition`, `multiplicity_eq_schurScalarProduct` and
  `multiplicity_tprod_eq_lrCoeff`, which state the multiplicities through a scalar product on
  symmetric polynomials and Littlewood–Richardson coefficients.
-/

public section

open CategoryTheory Matrix Representation

namespace TauCeti

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-! ## Rational representations -/

namespace IsRationalRep

/-- **Multiplicities are coordinates of the torus character.** Let `Z i` be pairwise non-isomorphic
simple rational representations of `GL n ℂ`. If the character of a rational representation `ρ` is
`∑ i, c i * χ_{Z i}` on the diagonal torus, with natural coefficients `c`, then `Z i` has
multiplicity `c i` in `ρ`. -/
theorem finrank_intertwiningMap_eq_of_character_diagonal_eq_sum (hρ : IsRationalRep ρ)
    {κ : Type*} (Z : κ → FDRep ℂ (GL (Fin n) ℂ)) [∀ i, Simple (Z i)]
    (hZ : ∀ i, IsRationalRep (Z i).ρ) (hne : ∀ i j, Nonempty (Z i ≅ Z j) → i = j) (c : κ →₀ ℕ)
    (hc : ∀ t : Fin n → ℂˣ, ρ.character (GeneralLinearGroup.diagonal t) =
      c.sum fun i m ↦ (m : ℂ) * (Z i).character (GeneralLinearGroup.diagonal t)) (i : κ) :
    Module.finrank ℂ (IntertwiningMap (Z i).ρ ρ) = c i := by
  classical
  have (i : κ) : Representation.IsIrreducible (Z i).ρ := FDRep.isIrreducible_of_simple _
  -- `ρ` has the character of the direct sum of `c i` copies of each `Z i`.
  obtain ⟨e⟩ : Nonempty (ρ.Equiv
      (Representation.directSum fun p : Σ i : c.support, Fin (c i) ↦ (Z p.1).ρ)) := by
    refine hρ.nonempty_equiv_of_forall_character_diagGL_eq
      (IsRationalRep.directSum fun p ↦ hZ p.1) fun t ↦ ?_
    simp only [hc, char_directSum, Fintype.sum_sigma, FDRep.character_ρ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (Finset.sum_coe_sort c.support fun i ↦
      (c i : ℂ) * (Z i).character (GeneralLinearGroup.diagonal t)).symm
  have hiff (j : κ) : Nonempty (Representation.Equiv (Z i).ρ (Z j).ρ) ↔ i = j := by
    rw [← nonempty_fdRepIso_iff]
    exact ⟨hne i j, fun h ↦ h ▸ ⟨Iso.refl _⟩⟩
  -- Count the summands isomorphic to `Z i`.
  simp only [e.finrank_intertwiningMap_eq_natCard, hiff]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  have hsum (j : c.support) : (∑ _x : Fin (c j), if i = j then 1 else 0) =
      if i = j then c j else 0 := by
    split_ifs <;> simp
  refine (Finset.sum_congr rfl fun j _ ↦ hsum j).trans ?_
  rw [Finset.sum_coe_sort c.support fun j ↦ if i = j then c j else 0, Finset.sum_ite_eq]
  simp [eq_comm]

/-- **A rational representation of `GL n ℂ` is a finite direct sum of rational Weyl modules.** -/
theorem exists_nonempty_equiv_directSum_rationalWeylRep (hρ : IsRationalRep ρ) :
    ∃ (m : ℕ) (l : Fin m → DominantWeight n),
      Nonempty (ρ.Equiv (Representation.directSum fun i ↦ rationalWeylRep ℂ n (l i))) := by
  have := hρ.finite
  have := hρ.isSemisimpleRepresentation
  obtain ⟨m, S, hS, ⟨e⟩⟩ := ρ.exists_nonempty_equiv_directSum_isIrreducible
  -- Each summand is a quotient of `ρ`, by an equivariant projection, so it is rational.
  have hrat (i : Fin m) : IsRationalRep (S i).toRepresentation := by
    obtain ⟨P, hP, hPρ⟩ := Subrepresentation.exists_equivariant_projection (S i)
    exact hρ.of_surjective ⟨P, fun g ↦ LinearMap.ext fun w ↦ Subtype.ext (hPρ g w)⟩
      fun x ↦ ⟨x, hP x⟩
  choose l hl using fun i ↦ (hrat i).exists_nonempty_equiv_rationalWeylRep
  exact ⟨m, l, ⟨e.trans (Representation.directSumEquivCongr fun i ↦ (hl i).some)⟩⟩

/-- **The multiplicity of a rational Weyl module.** If the character of a rational representation
`ρ` is `∑_λ c_λ χ_λ` on the diagonal torus, where `χ_λ` is the character of the rational Weyl module
`V_λ`, then `V_λ` has multiplicity `c_λ` in `ρ`. -/
theorem finrank_intertwiningMap_rationalWeylFDRep (hρ : IsRationalRep ρ)
    (c : DominantWeight n →₀ ℕ)
    (hc : ∀ t : Fin n → ℂˣ, ρ.character (GeneralLinearGroup.diagonal t) =
      c.sum fun l m ↦ (m : ℂ) *
        (rationalWeylFDRep ℂ n l).character (GeneralLinearGroup.diagonal t))
    (l : DominantWeight n) :
    Module.finrank ℂ (IntertwiningMap (rationalWeylFDRep ℂ n l).ρ ρ) = c l :=
  hρ.finrank_intertwiningMap_eq_of_character_diagonal_eq_sum (rationalWeylFDRep ℂ n)
    (isRationalRep_rationalWeylRep n) (fun _ _ ↦ (nonempty_iso_rationalWeylFDRep_iff ℂ).mp) c hc l

/-- **The torus character of a rational representation is, in exactly one way, a finite combination
with natural coefficients of the torus characters of the rational Weyl modules.** The coefficients
are the multiplicities, by `TauCeti.IsRationalRep.finrank_intertwiningMap_rationalWeylFDRep`. -/
theorem existsUnique_character_diagonal_eq_sum_rationalWeylFDRep (hρ : IsRationalRep ρ) :
    ∃! c : DominantWeight n →₀ ℕ, ∀ t : Fin n → ℂˣ,
      ρ.character (GeneralLinearGroup.diagonal t) = c.sum fun l m ↦ (m : ℂ) *
        (rationalWeylFDRep ℂ n l).character (GeneralLinearGroup.diagonal t) := by
  refine existsUnique_of_exists_of_unique ?_ fun c c' hc hc' ↦ Finsupp.ext fun l ↦
    (hρ.finrank_intertwiningMap_rationalWeylFDRep c hc l).symm.trans
      (hρ.finrank_intertwiningMap_rationalWeylFDRep c' hc' l)
  obtain ⟨m, l, ⟨e⟩⟩ := hρ.exists_nonempty_equiv_directSum_rationalWeylRep
  have hchar (Z : Fin m → FDRep ℂ (GL (Fin n) ℂ))
      (e : ρ.Equiv (Representation.directSum fun i ↦ (Z i).ρ)) (g : GL (Fin n) ℂ) :
      ρ.character g = ∑ i, (Z i).character g := by
    simp [char_iso e, FDRep.character_ρ]
  refine ⟨∑ i, Finsupp.single (l i) 1, fun t ↦ ?_⟩
  rw [hchar (fun i ↦ rationalWeylFDRep ℂ n (l i)) e, ← Finsupp.sum_finsetSum_index (by simp)
    (by simp [add_mul])]
  simp

/-- **Multiplicities are Schur coordinates.** Let `ρ` be a rational representation of `GL n ℂ`, for
example a polynomial one, whose character on the diagonal torus is `∑_ν c_ν s_ν(t₁, …, tₙ)`, with
natural coefficients supported on diagrams with at most `n` rows. Then the Schur module of shape
`μ` has multiplicity `c_μ` in `ρ`, for every `μ`; when `μ` has more than `n` rows both are zero. -/
theorem finrank_intertwiningMap_schurFunctor (hρ : IsRationalRep ρ) (c : YoungDiagram →₀ ℕ)
    (hsupp : ∀ ν ∈ c.support, ν.colLen 0 ≤ n)
    (hc : ∀ t : Fin n → ℂˣ, ρ.character (GeneralLinearGroup.diagonal t) =
      c.sum fun ν m ↦ (m : ℂ) *
        MvPolynomial.eval (fun i ↦ (t i : ℂ)) (diagramSchurPoly n ℂ ν)) (μ : YoungDiagram) :
    Module.finrank ℂ (IntertwiningMap (schurFunctor n μ).ρ ρ) = c μ := by
  by_cases hμ : μ.colLen 0 ≤ n
  · -- Restrict the family of Schur modules to the diagrams with at most `n` rows.
    have (ν : {ν : YoungDiagram // ν.colLen 0 ≤ n}) : Simple (schurFunctor n ν) :=
      (simple_schurFunctor_iff n ν).mpr ν.property
    refine hρ.finrank_intertwiningMap_eq_of_character_diagonal_eq_sum
      (fun ν : {ν : YoungDiagram // ν.colLen 0 ≤ n} ↦ schurFunctor n ν)
      (fun ν ↦ (isPolynomialRep_weylRepOfShape n ν).isRationalRep)
      (fun ν _ h ↦ Subtype.ext ((nonempty_iso_weylFDRepOfShape_iff ℂ ν.property).mp h))
      (c.subtypeDomain fun ν ↦ ν.colLen 0 ≤ n) (fun t ↦ ?_) ⟨μ, hμ⟩
    simp only [char_weylFDRepOfShape_diagonal_eq_eval_diagramSchurPoly]
    exact (hc t).trans (Finsupp.sum_subtypeDomain_index hsupp).symm
  · rw [Finsupp.notMem_support_iff.mp fun h ↦ hμ (hsupp μ h)]
    have : Subsingleton (weylModuleOfShape ℂ n μ).toSubmodule := by
      rw [(weylModuleOfShape_eq_bot_iff ℂ n μ).mpr (not_le.mp hμ),
        Subrepresentation.toSubmodule_bot]
      infer_instance
    have : Subsingleton (IntertwiningMap (schurFunctor n μ).ρ ρ) :=
      (IntertwiningMap.toLinearMap_injective _ _).subsingleton
    exact Module.finrank_zero_of_subsingleton

end IsRationalRep

/-! ## Polynomial representations -/

namespace IsPolynomialRep

/-- **No rational Weyl module with a negative coordinate in its highest weight occurs in a
polynomial representation.** -/
theorem finrank_intertwiningMap_rationalWeylFDRep_eq_zero (hρ : IsPolynomialRep ρ)
    {l : DominantWeight n} (hl : ¬ l.IsPolynomial) :
    Module.finrank ℂ (IntertwiningMap (rationalWeylFDRep ℂ n l).ρ ρ) = 0 := by
  have : Representation.IsIrreducible (rationalWeylFDRep ℂ n l).ρ := FDRep.isIrreducible_of_simple _
  have (f : IntertwiningMap (rationalWeylFDRep ℂ n l).ρ ρ) : f = 0 := by
    refine (IsIrreducible.injective_or_eq_zero f).resolve_left fun hf ↦ hl ?_
    -- An injective `f` would carry the weight `l` to `ρ`, whose weights are nonnegative.
    refine (DominantWeight.isPolynomial_def l).mpr (hρ.nonneg_of_weightSpace_ne_bot fun h ↦
      weightSpace_rationalWeylRep_self_ne_bot ℂ l ?_)
    have hmap := f.map_weightSpace_le l.val
    rw [h, le_bot_iff] at hmap
    exact Submodule.map_injective_of_injective hf (hmap.trans (Submodule.map_bot _).symm)
  have : Subsingleton (IntertwiningMap (rationalWeylFDRep ℂ n l).ρ ρ) :=
    ⟨fun f g ↦ (this f).trans (this g).symm⟩
  exact Module.finrank_zero_of_subsingleton

/-- **The torus character of a polynomial representation is, in exactly one way, a combination with
natural coefficients of the Schur polynomials of diagrams with at most `n` rows.** The coefficients
are the multiplicities of the Schur modules, by
`TauCeti.IsRationalRep.finrank_intertwiningMap_schurFunctor`. -/
theorem existsUnique_character_diagonal_eq_sum_diagramSchurPoly (hρ : IsPolynomialRep ρ) :
    ∃! c : YoungDiagram →₀ ℕ, (∀ ν ∈ c.support, ν.colLen 0 ≤ n) ∧
      ∀ t : Fin n → ℂˣ, ρ.character (GeneralLinearGroup.diagonal t) =
        c.sum fun ν m ↦ (m : ℂ) *
          MvPolynomial.eval (fun i ↦ (t i : ℂ)) (diagramSchurPoly n ℂ ν) := by
  classical
  have hrat := hρ.isRationalRep
  refine existsUnique_of_exists_of_unique ?_ fun c c' hc hc' ↦ Finsupp.ext fun μ ↦
    (hrat.finrank_intertwiningMap_schurFunctor c hc.1 hc.2 μ).symm.trans
      (hrat.finrank_intertwiningMap_schurFunctor c' hc'.1 hc'.2 μ)
  obtain ⟨c, hc, -⟩ := hrat.existsUnique_character_diagonal_eq_sum_rationalWeylFDRep
  -- Only weights of Young diagrams occur in the expansion over dominant weights.
  have hpoly : ∀ l ∈ c.support, l.IsPolynomial := fun l hl ↦ by
    by_contra h
    exact Finsupp.mem_support_iff.mp hl
      ((hrat.finrank_intertwiningMap_rationalWeylFDRep c hc l).symm.trans
        (hρ.finrank_intertwiningMap_rationalWeylFDRep_eq_zero h))
  refine ⟨c.mapDomain DominantWeight.shape, fun ν hν ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hν)
    exact l.colLen_zero_shape_le
  · rw [hc t, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
    refine Finsupp.sum_congr fun l hl ↦ ?_
    rw [← char_weylFDRepOfShape_diagonal_eq_eval_diagramSchurPoly,
      ← char_rationalWeylFDRep_weightOfShape_diagonal ℂ n l.colLen_zero_shape_le,
      weightOfShape_shape (hpoly l hl)]

end IsPolynomialRep

end TauCeti

/-! ## The multiplicity formulas in `FDRep` -/

namespace FDRep

open TauCeti

variable {n : ℕ}

/-- **The multiplicity of a rational Weyl module, in `FDRep`.** If the character of a rational `V`
is `∑_λ c_λ χ_λ` on the diagonal torus, where `χ_λ` is the character of the rational Weyl module
`V_λ`, then the space of morphisms `V_λ ⟶ V` has dimension `c_λ`. -/
theorem finrank_hom_rationalWeylFDRep (V : FDRep ℂ (GL (Fin n) ℂ)) (hV : IsRationalRep V.ρ)
    (c : DominantWeight n →₀ ℕ)
    (hc : ∀ t : Fin n → ℂˣ, V.character (GeneralLinearGroup.diagonal t) =
      c.sum fun l m ↦ (m : ℂ) *
        (rationalWeylFDRep ℂ n l).character (GeneralLinearGroup.diagonal t))
    (l : DominantWeight n) :
    Module.finrank ℂ (rationalWeylFDRep ℂ n l ⟶ V) = c l :=
  ((forget₂HomLinearEquiv _ V).symm ≪≫ₗ Rep.homLinearEquiv _ _).finrank_eq.trans
    (hV.finrank_intertwiningMap_rationalWeylFDRep c hc l)

/-- **Multiplicities are Schur coordinates, in `FDRep`.** If `V` is rational, for example
polynomial, and its character on the diagonal torus is `∑_ν c_ν s_ν(t₁, …, tₙ)`, with natural
coefficients supported on diagrams with at most `n` rows, then the space of morphisms from the Schur
module of shape `μ` to `V` has dimension `c_μ`. -/
theorem finrank_hom_schurFunctor (V : FDRep ℂ (GL (Fin n) ℂ)) (hV : IsRationalRep V.ρ)
    (c : YoungDiagram →₀ ℕ) (hsupp : ∀ ν ∈ c.support, ν.colLen 0 ≤ n)
    (hc : ∀ t : Fin n → ℂˣ, V.character (GeneralLinearGroup.diagonal t) =
      c.sum fun ν m ↦ (m : ℂ) *
        MvPolynomial.eval (fun i ↦ (t i : ℂ)) (diagramSchurPoly n ℂ ν)) (μ : YoungDiagram) :
    Module.finrank ℂ (schurFunctor n μ ⟶ V) = c μ :=
  ((forget₂HomLinearEquiv _ V).symm ≪≫ₗ Rep.homLinearEquiv _ _).finrank_eq.trans
    (hV.finrank_intertwiningMap_schurFunctor c hsupp hc μ)

end FDRep

namespace TauCeti

open scoped MonoidalCategory in
/-- **Tensor product multiplicities of Schur modules.** If
`s_λ(x₁, …, xₙ) s_μ(x₁, …, xₙ) = ∑_ν c_ν s_ν(x₁, …, xₙ)` with natural coefficients supported on
diagrams with at most `n` rows, then the Schur module of shape `ν` has multiplicity `c_ν` in the
tensor product of the Schur modules of shapes `λ` and `μ`. -/
theorem finrank_hom_schurFunctor_tensor (n : ℕ) (lam μ : YoungDiagram) (c : YoungDiagram →₀ ℕ)
    (hsupp : ∀ ν ∈ c.support, ν.colLen 0 ≤ n)
    (hc : diagramSchurPoly n ℂ lam * diagramSchurPoly n ℂ μ =
      c.sum fun ν m ↦ (m : ℂ) • diagramSchurPoly n ℂ ν) (ν : YoungDiagram) :
    Module.finrank ℂ (schurFunctor n ν ⟶ schurFunctor n lam ⊗ schurFunctor n μ) = c ν := by
  refine FDRep.finrank_hom_schurFunctor _ ?_ c hsupp (fun t ↦ ?_) ν
  · exact ((isPolynomialRep_weylRepOfShape n lam).isRationalRep.tprod
      (isPolynomialRep_weylRepOfShape n μ).isRationalRep).of_surjective
        (FDRep.tprodEquiv (schurFunctor n lam) (schurFunctor n μ)).symm.toIntertwiningMap
        (FDRep.tprodEquiv _ _).symm.toLinearEquiv.surjective
  · rw [FDRep.char_tensor, Pi.mul_apply,
      char_weylFDRepOfShape_diagonal_eq_eval_diagramSchurPoly,
      char_weylFDRepOfShape_diagonal_eq_eval_diagramSchurPoly, ← map_mul, hc, map_finsuppSum]
    simp only [MvPolynomial.smul_eval]

end TauCeti
