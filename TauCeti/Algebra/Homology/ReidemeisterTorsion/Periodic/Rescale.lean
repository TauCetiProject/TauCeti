/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Basic
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.SignRefined
import TauCeti.LinearAlgebra.Alternating.Append
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# The torsion after rescaling the sources of one differential

Let `C` and `D` be two-periodic complexes of vector spaces over a field `F`, with ordered bases
`c i` and `e i` of the same lengths `n i`. Suppose that `D` has the even-to-odd differential of `C`,
and the odd-to-even differential of `C` precomposed with the rescaling of each odd basis vector
`j` by a unit `w j`:

`[D.d 0 1]_e = [C.d 0 1]_c`,  `[D.d 1 0]_e = [C.d 1 0]_c · diag(w)`.

This is not a change of basis: rescaling the odd basis vectors would also change the matrix of
`D.d 0 1`. Still, `D` is acyclic exactly when `C` is
(`HomologicalComplex.acyclic_iff_of_toMatrix_eq_mul_diagonal`), and the torsion of `D` is that of
`C` divided by the product of the `w j` over some set `J` of odd indices
(`HomologicalComplex.exists_parityTorsion_eq_inv_prod_mul_of_toMatrix_eq_mul_diagonal`):

`τ(D, e) = (∏_{j ∈ J} w j)⁻¹ · τ(C, c)`.

Indeed, when `C` is acyclic, choose odd indices `j₁, …, j_p` whose images `d(c₁ jₗ)` form a basis
of the even boundaries of `C`, with the lifts `c₁ jₗ`. In `D` the same boundaries have the lifts
`(w jₗ)⁻¹ e₁ jₗ`, the boundaries of the other parity and their lifts are unchanged, so only the odd
bracket changes, by the factor `∏ₗ (w jₗ)⁻¹`. The set `J` is the set of these `jₗ`. Both torsions
vanish when `C` is not acyclic. The images of the differentials of `D` and of `C` correspond under
the coordinate isomorphisms, so their ranks agree, and the sign-refined torsions satisfy the same
formula.

For instance, when the degrees of the generators of a Floer–Novikov parity complex lie in a
fundamental interval `[0, ψ g)`, replacing the deck transformation `g` by `g + k₀`, with `k₀` in
the kernel of `ψ`, rescales the differential out of the generators of degree `ψ g - 1` by the deck
monomial `e^(-k₀)` (`TauCeti.NovikovSeries.parityMatrix_add_ker_of_mem_Ico`). This formula then
computes the effect on the torsion in each residue field
(`TauCeti.NovikovSeries.exists_mk_parityComplexTorsion_add_ker`).

## Main results

* `HomologicalComplex.acyclic_iff_of_toMatrix_eq_mul_diagonal`: `D` is acyclic exactly when `C` is.
* `HomologicalComplex.exists_parityTorsion_eq_inv_prod_mul_of_toMatrix_eq_mul_diagonal`: the
  torsion of `D` is that of `C` divided by the product of the `w j` over a set of odd indices.
* `HomologicalComplex.exists_signRefinedParityTorsion_eq_inv_prod_mul_of_toMatrix_eq_mul_diagonal`:
  the same for the sign-refined torsions.

## References

* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), §3.
* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, §I.18 (the sign-refined
  torsion).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori, I*,
  J. Symplectic Geom. 3 (2005), §2.
-/

public section

noncomputable section

open CategoryTheory Module

namespace HomologicalComplex

variable {F : Type*} [Field F] {C D : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))}
  {n : ZMod 2 → ℕ} {c : ∀ i, Basis (Fin (n i)) F (C.X i)} {e : ∀ i, Basis (Fin (n i)) F (D.X i)}
  {w : Fin (n 1) → Fˣ}

/-- The even-to-odd differential of `D` is that of `C`, read through the coordinate
isomorphisms. -/
private theorem d_zero_one_comp_basisEquiv
    (h₀₁ : LinearMap.toMatrix (e 0) (e 1) (D.d 0 1).hom =
      LinearMap.toMatrix (c 0) (c 1) (C.d 0 1).hom) :
    (D.d 0 1).hom ∘ₗ ((c 0).equiv (e 0) (Equiv.refl _)).toLinearMap =
      ((c 1).equiv (e 1) (Equiv.refl _)).toLinearMap ∘ₗ (C.d 0 1).hom := by
  refine (c 0).ext fun k ↦ (e 1).ext_elem fun r ↦ ?_
  have h := congrFun (congrFun h₀₁ r) k
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply] at h
  simpa using h

/-- The odd-to-even differential of `D` sends the odd basis vector `e₁ j` to `w j` times the image
of `c₁ j` under that of `C`, read through the coordinate isomorphism. -/
private theorem d_one_zero_basis
    (h₁₀ : LinearMap.toMatrix (e 1) (e 0) (D.d 1 0).hom =
      LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom * Matrix.diagonal fun j ↦ (w j : F))
    (j : Fin (n 1)) :
    (D.d 1 0).hom (e 1 j) =
      (w j : F) • (c 0).equiv (e 0) (Equiv.refl _) ((C.d 1 0).hom (c 1 j)) := by
  refine (e 0).ext_elem fun r ↦ ?_
  have h := congrFun (congrFun h₁₀ r) j
  rw [Matrix.mul_diagonal, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply] at h
  simp [h, mul_comm]

/-- The odd boundaries of `D` are those of `C`, read through the coordinate isomorphism. -/
private theorem range_d_zero_one
    (h₀₁ : LinearMap.toMatrix (e 0) (e 1) (D.d 0 1).hom =
      LinearMap.toMatrix (c 0) (c 1) (C.d 0 1).hom) :
    LinearMap.range (D.d 0 1).hom =
      (LinearMap.range (C.d 0 1).hom).map ((c 1).equiv (e 1) (Equiv.refl _)).toLinearMap := by
  rw [← LinearMap.range_comp_of_range_eq_top _ ((c 0).equiv (e 0) (Equiv.refl _)).range,
    d_zero_one_comp_basisEquiv h₀₁, LinearMap.range_comp]

/-- The even boundaries of `D` are those of `C`, read through the coordinate isomorphism: the odd
basis vectors `(w j)⁻¹ e₁ j` are sent to them. -/
private theorem range_d_one_zero
    (h₁₀ : LinearMap.toMatrix (e 1) (e 0) (D.d 1 0).hom =
      LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom * Matrix.diagonal fun j ↦ (w j : F)) :
    LinearMap.range (D.d 1 0).hom =
      (LinearMap.range (C.d 1 0).hom).map ((c 0).equiv (e 0) (Equiv.refl _)).toLinearMap := by
  -- `Λ` sends `c₁ j` to `(w j)⁻¹ e₁ j`, and `D.d 1 0 ∘ Λ` is `C.d 1 0` read through the coordinate
  -- isomorphism.
  let Λ : C.X 1 ≃ₗ[F] D.X 1 := (c 1).equiv ((e 1).unitsSMul fun j ↦ (w j)⁻¹) (Equiv.refl _)
  have hΛ : (D.d 1 0).hom ∘ₗ Λ.toLinearMap =
      ((c 0).equiv (e 0) (Equiv.refl _)).toLinearMap ∘ₗ (C.d 1 0).hom :=
    (c 1).ext fun j ↦ by
      simp [Λ, Basis.unitsSMul_apply, d_one_zero_basis h₁₀, Units.smul_def, smul_smul]
  rw [← LinearMap.range_comp_of_range_eq_top _ Λ.range, hΛ, LinearMap.range_comp]

/-- **Acyclicity is unchanged.** If `D` has the even-to-odd differential of `C` and the odd-to-even
differential of `C` precomposed with the rescaling of the odd basis vectors by units `w j`, then `D`
is acyclic exactly when `C` is. -/
theorem acyclic_iff_of_toMatrix_eq_mul_diagonal
    (h₀₁ : LinearMap.toMatrix (e 0) (e 1) (D.d 0 1).hom =
      LinearMap.toMatrix (c 0) (c 1) (C.d 0 1).hom)
    (h₁₀ : LinearMap.toMatrix (e 1) (e 0) (D.d 1 0).hom =
      LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom * Matrix.diagonal fun j ↦ (w j : F)) :
    D.Acyclic ↔ C.Acyclic :=
  acyclic_iff_of_finrank_range_add_eq c e <| by
    rw [range_d_one_zero h₁₀, range_d_zero_one h₀₁, LinearEquiv.finrank_map_eq,
      LinearEquiv.finrank_map_eq]

/-- The torsion of `D` read off a basis `b₀` of the even boundaries of an acyclic `C` made of the
images `d(c₁ (j l))` of odd basis vectors: it is that of `C` divided by the product of the
`w (j l)`, since in `D` the lifts `c₁ (j l)` of the vectors of `b₀` become `(w (j l))⁻¹ e₁ (j l)`
and the other boundaries and lifts are unchanged. -/
private theorem parityTorsion_eq_inv_prod_mul_of_basis
    (h₀₁ : LinearMap.toMatrix (e 0) (e 1) (D.d 0 1).hom =
      LinearMap.toMatrix (c 0) (c 1) (C.d 0 1).hom)
    (h₁₀ : LinearMap.toMatrix (e 1) (e 0) (D.d 1 0).hom =
      LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom * Matrix.diagonal fun j ↦ (w j : F))
    (hC : C.Acyclic) {p : ℕ} (j : Fin p → Fin (n 1))
    (b₀ : Basis (Fin p) F (LinearMap.range (C.d 1 0).hom))
    (hb₀ : ∀ l, (b₀ l : C.X 0) = (C.d 1 0).hom (c 1 (j l))) :
    D.parityTorsion e = (∏ l, (w (j l) : F))⁻¹ * C.parityTorsion c := by
  have hD : D.Acyclic := (acyclic_iff_of_toMatrix_eq_mul_diagonal h₀₁ h₁₀).2 hC
  have hr₁₀ : (ComplexShape.up (ZMod 2)).Rel 1 0 := CharTwo.add_self_eq_zero 1
  have hr₀₁ : (ComplexShape.up (ZMod 2)).Rel 0 1 := zero_add 1
  -- The odd boundaries of `C` and their lifts.
  set b₁ := chosenBoundaryBasis C c 0 1
  set s₀ := chosenBoundaryLift C c 0 1
  have hs₀ := chosenBoundaryLift_spec C c 0 1
  -- The same boundaries for `D`, read through the coordinate isomorphisms, with the lifts
  -- `(w (j l))⁻¹ e₁ (j l)` of the even ones.
  let b₀' := b₀.map ((((c 0).equiv (e 0) (Equiv.refl _)).submoduleMap _).trans
    (LinearEquiv.ofEq _ _ (range_d_one_zero h₁₀).symm))
  let b₁' := b₁.map ((((c 1).equiv (e 1) (Equiv.refl _)).submoduleMap _).trans
    (LinearEquiv.ofEq _ _ (range_d_zero_one h₀₁).symm))
  have hb₀' (l) : (b₀' l : D.X 0) = (c 0).equiv (e 0) (Equiv.refl _) (b₀ l) := by
    simp [b₀', Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  have hb₁' (l) : (b₁' l : D.X 1) = (c 1).equiv (e 1) (Equiv.refl _) (b₁ l) := by
    simp [b₁', Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  let s₀' := fun l ↦ (c 0).equiv (e 0) (Equiv.refl _) (s₀ l)
  have hs₀' (l) : (D.d 0 1).hom (s₀' l) = b₁' l := by
    rw [hb₁', ← hs₀ l]
    exact LinearMap.congr_fun (d_zero_one_comp_basisEquiv h₀₁) (s₀ l)
  let s₁' := fun l ↦ ((w (j l))⁻¹ : F) • e 1 (j l)
  have hs₁' (l) : (D.d 1 0).hom (s₁' l) = b₀' l := by
    rw [hb₀', hb₀, map_smul, d_one_zero_basis h₁₀, smul_smul, inv_mul_cancel₀ (w (j l)).ne_zero,
      one_smul]
  have hn₀ := eq_add_of_exactAt c (ComplexShape.prev_eq' _ hr₁₀) (ComplexShape.next_eq' _ hr₀₁)
    (hC 0) b₀ b₁
  have hn₁ := eq_add_of_exactAt c (ComplexShape.prev_eq' _ hr₀₁) (ComplexShape.next_eq' _ hr₁₀)
    (hC 1) b₁ b₀
  rw [parityTorsion_eq hC b₀ b₁ s₀ hs₀ (fun l ↦ c 1 (j l)) fun l ↦ (hb₀ l).symm,
    parityTorsion_eq hD b₀' b₁' s₀' hs₀' s₁' hs₁',
    torsionBracket_eq_det_append _ _ _ _ _ _ _ _ hn₀,
    torsionBracket_eq_det_append _ _ _ _ _ _ _ _ hn₁,
    torsionBracket_eq_det_append _ _ _ _ _ _ _ _ hn₀,
    torsionBracket_eq_det_append _ _ _ _ _ _ _ _ hn₁]
  -- Read through the coordinate isomorphisms, the families of `D` are those of `C`, with the lifts
  -- in odd degree rescaled by the `(w (j l))⁻¹`.
  have hΦ₀ : Fin.append (fun l ↦ (b₀' l : D.X 0)) s₀' =
      (c 0).equiv (e 0) (Equiv.refl _) ∘ Fin.append (fun l ↦ (b₀ l : C.X 0)) s₀ := by
    funext i
    refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) i <;> simp [hb₀', s₀']
  have hΦ₁ : Fin.append (fun l ↦ (b₁' l : D.X 1)) s₁' = (c 1).equiv (e 1) (Equiv.refl _) ∘
      Fin.append (fun l ↦ (b₁ l : C.X 1)) (fun l ↦ ((w (j l))⁻¹ : F) • c 1 (j l)) := by
    funext i
    refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) i <;> simp [hb₁', s₁']
  have hsmul := ((c 1).det.domDomCongr (finCongr hn₁)).map_append_smul_pi
    (fun l ↦ (b₁ l : C.X 1)) (fun l ↦ ((w (j l))⁻¹ : F)) fun l ↦ c 1 (j l)
  rw [AlternatingMap.domDomCongr_apply, AlternatingMap.domDomCongr_apply,
    show ⇑(finCongr hn₁) = Fin.cast hn₁ from funext (finCongr_apply hn₁)] at hsmul
  rw [hΦ₀, hΦ₁, Function.comp_assoc, Function.comp_assoc, Basis.det_equiv_comp,
    Basis.det_equiv_comp, hsmul, smul_eq_mul, Finset.prod_inv_distrib]
  ring

/-- **The torsion after rescaling the sources of the odd-to-even differential.** If `D` has the
even-to-odd differential of `C` and the odd-to-even differential of `C` precomposed with the
rescaling of each odd basis vector `j` by a unit `w j`, then the torsion of `D` is that of `C`
divided by the product of the `w j` over some set `J` of odd indices. -/
theorem exists_parityTorsion_eq_inv_prod_mul_of_toMatrix_eq_mul_diagonal
    (h₀₁ : LinearMap.toMatrix (e 0) (e 1) (D.d 0 1).hom =
      LinearMap.toMatrix (c 0) (c 1) (C.d 0 1).hom)
    (h₁₀ : LinearMap.toMatrix (e 1) (e 0) (D.d 1 0).hom =
      LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom * Matrix.diagonal fun j ↦ (w j : F)) :
    ∃ J : Finset (Fin (n 1)), D.parityTorsion e = (∏ j ∈ J, (w j : F))⁻¹ * C.parityTorsion c := by
  classical
  by_cases hC : C.Acyclic
  swap
  · refine ⟨∅, ?_⟩
    rw [parityTorsion_of_not_acyclic C c hC, parityTorsion_of_not_acyclic D e
      fun hD ↦ hC ((acyclic_iff_of_toMatrix_eq_mul_diagonal h₀₁ h₁₀).1 hD), mul_zero]
  -- Odd indices `a k` whose images `d(c₁ (a k))` form a basis of the even boundaries of `C`.
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' F ((C.d 1 0).hom ∘ c 1)
  have : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  let σ := Fintype.equivFin κ
  let b₀ := (Basis.ofSpanEq hli (hspan.trans ((c 1).range_eq_span_comp _).symm)).reindex σ
  refine ⟨Finset.univ.image (a ∘ σ.symm), ?_⟩
  rw [Finset.prod_image fun x _ y _ h ↦ (ha.comp σ.symm.injective) h,
    parityTorsion_eq_inv_prod_mul_of_basis h₀₁ h₁₀ hC (a ∘ σ.symm) b₀ fun l ↦ by simp [b₀]]

/-- **The sign-refined torsion after rescaling the sources of the odd-to-even differential.** If
`D` has the even-to-odd differential of `C` and the odd-to-even differential of `C` precomposed with
the rescaling of each odd basis vector `j` by a unit `w j`, then the sign-refined torsion of `D` is
that of `C` divided by the product of the `w j` over some set `J` of odd indices: the differentials
of `D` have the ranks of those of `C`, so the signs refining the two torsions agree. -/
theorem exists_signRefinedParityTorsion_eq_inv_prod_mul_of_toMatrix_eq_mul_diagonal
    (h₀₁ : LinearMap.toMatrix (e 0) (e 1) (D.d 0 1).hom =
      LinearMap.toMatrix (c 0) (c 1) (C.d 0 1).hom)
    (h₁₀ : LinearMap.toMatrix (e 1) (e 0) (D.d 1 0).hom =
      LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom * Matrix.diagonal fun j ↦ (w j : F)) :
    ∃ J : Finset (Fin (n 1)),
      D.signRefinedParityTorsion e = (∏ j ∈ J, (w j : F))⁻¹ * C.signRefinedParityTorsion c := by
  obtain ⟨J, hJ⟩ := exists_parityTorsion_eq_inv_prod_mul_of_toMatrix_eq_mul_diagonal h₀₁ h₁₀
  refine ⟨J, ?_⟩
  rw [signRefinedParityTorsion_def, signRefinedParityTorsion_def, hJ, range_d_zero_one h₀₁,
    range_d_one_zero h₁₀, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, mul_left_comm]

end HomologicalComplex
