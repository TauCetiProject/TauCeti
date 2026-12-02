/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RankOne
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Chevalley.OppositeRoot
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootNormalization
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Rank-one Kostant bases for the full Chevalley lattice

The rank-one integral PBW theorem applies to the rationalized Chevalley Lie algebra
using an integral basis of the whole cocharacter lattice. The coroot may be any
integer combination of that basis; no integral splitting of the central torus is needed.
The construction uses `Module.Basis.rankOneKostantFormBasis` and the scalar-extended
Chevalley brackets and lattice span from `Chevalley.BaseChange`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §26.2.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

namespace RootPairing.ChevalleyLieAlgebra

open Module
open scoped TensorProduct

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
variable {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants) {r : ℕ}

private noncomputable def rankOneIndices (s : Fin 2 ≃ ι) : Fin (r + 2) ≃ (Fin r ⊕ ι) :=
  (finCongr (by omega : r + 2 = 1 + (r + 1))).trans <|
    finSumFinEquiv.symm.trans <|
      ((Equiv.refl (Fin 1)).sumCongr (finSumFinEquiv.symm : Fin (r + 1) ≃ _)).trans <|
        (Equiv.sumAssoc (Fin 1) (Fin r) (Fin 1)).symm.trans <|
          ((Equiv.sumComm (Fin 1) (Fin r)).sumCongr (Equiv.refl (Fin 1))).trans <|
            (Equiv.sumAssoc (Fin r) (Fin 1) (Fin 1)).trans <|
              (Equiv.refl (Fin r)).sumCongr (finSumFinEquiv.trans s)

omit [Finite ι] in
private theorem rankOneIndices_symm_inl (s : Fin 2 ≃ ι) (j : Fin r) :
    (rankOneIndices s).symm (.inl j) = j.castSucc.succ := by
  ext
  simp [rankOneIndices]

omit [Finite ι] in
private theorem rankOneIndices_symm_inr_zero (s : Fin 2 ≃ ι) :
    (rankOneIndices (r := r) s).symm (.inr (s 0)) = 0 := by
  have h : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = .inl 0 :=
    finSumFinEquiv_symm_apply_castAdd 0
  ext
  simp [rankOneIndices, h]

omit [Finite ι] in
private theorem rankOneIndices_symm_inr_one (s : Fin 2 ≃ ι) :
    (rankOneIndices (r := r) s).symm (.inr (s 1)) = Fin.last (r + 1) := by
  have h : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = .inr 0 :=
    finSumFinEquiv_symm_apply_natAdd 0
  ext
  simp [rankOneIndices, h]

/-- The scalar-extended Chevalley basis in lowering, full cocharacter basis, raising order.
The root enumeration labels the lowering root by `0` and the raising root by `1`. -/
private noncomputable def rankOneLieBasis (bY : Basis (Fin r) ℤ Y) (s : Fin 2 ≃ ι) :
    Basis (Fin (r + 2)) ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) :=
  ((basis c bY).baseChange ℚ).reindex (rankOneIndices s).symm

@[simp]
private theorem rankOneLieBasis_zero (bY : Basis (Fin r) ℤ Y) (s : Fin 2 ≃ ι) :
    rankOneLieBasis c bY s 0 = 1 ⊗ₜ[ℤ] root c (s 0) := by
  rw [← rankOneIndices_symm_inr_zero s]
  simp [rankOneLieBasis]

@[simp]
private theorem rankOneLieBasis_middle (bY : Basis (Fin r) ℤ Y) (s : Fin 2 ≃ ι) (j : Fin r) :
    rankOneLieBasis c bY s j.castSucc.succ = 1 ⊗ₜ[ℤ] cartan c (bY j) := by
  rw [← rankOneIndices_symm_inl s]
  simp [rankOneLieBasis]

@[simp]
private theorem rankOneLieBasis_last (bY : Basis (Fin r) ℤ Y) (s : Fin 2 ≃ ι) :
    rankOneLieBasis c bY s (Fin.last (r + 1)) = 1 ⊗ₜ[ℤ] root c (s 1) := by
  rw [← rankOneIndices_symm_inr_one s]
  simp [rankOneLieBasis]

open TauCeti.UniversalEnvelopingAlgebra

private theorem rankOneLieBasis_rankOneKostantRationalBasis_apply
    (bY : Basis (Fin r) ℤ Y) (s : Fin 2 ≃ ι) (p : (ℕ × (Fin r → ℕ)) × ℕ) :
    (rankOneLieBasis c bY s).rankOneKostantRationalBasis p =
      rankOneKostantMonomial (fun j => (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))
        (1 ⊗ₜ[ℤ] root c (s 1)) (1 ⊗ₜ[ℤ] root c (s 0)) p.1.1 p.1.2 p.2 := by
  simp only [Module.Basis.rankOneKostantRationalBasis_apply, rankOneLieBasis_middle,
    rankOneLieBasis_last, rankOneLieBasis_zero]

private theorem rankOneForm_eq (bY : Basis (Fin r) ℤ Y) (s : Fin 2 ≃ ι) :
    kostantForm ![1 ⊗ₜ[ℤ] root c (s 1), 1 ⊗ₜ[ℤ] root c (s 0)]
        (fun j => (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j)) =
      kostantForm (fun i => (1 : ℚ) ⊗ₜ[ℤ] root c i)
        (fun j => (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j)) := by
  have hsurj : Function.Surjective (![s 1, s 0] : Fin 2 → ι) := by
    intro i
    obtain ⟨j, rfl⟩ := s.surjective i
    fin_cases j
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  have he : ![1 ⊗ₜ[ℤ] root c (s 1), 1 ⊗ₜ[ℤ] root c (s 0)] =
      (fun i => (1 : ℚ) ⊗ₜ[ℤ] root c i) ∘ ![s 1, s 0] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact kostantForm_comp (fun i => (1 : ℚ) ⊗ₜ[ℤ] root c i)
    (fun j => (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j)) _ id hsurj Function.surjective_id

omit [Finite ι] in
/-- With exactly two roots, the first is the opposite of the second. -/
private theorem rankOne_lowering_eq_reflectionPerm (s : Fin 2 ≃ ι) :
    s 0 = P.reflectionPerm (s 1) (s 1) := by
  obtain ⟨j, hj⟩ := s.surjective (P.reflectionPerm (s 1) (s 1))
  fin_cases j
  · exact hj
  · let _ := P.indexNeg
    exact (P.ne_neg (s 1) hj).elim

/-- **Full-toral rank-one Kostant PBW basis.** For a root datum with exactly one root
and its opposite, the ordered lowering divided powers, binomials in a basis of the whole
cocharacter lattice, and raising divided powers form an integral basis of the subring they
generate in the rational enveloping algebra of its Chevalley Lie algebra.
The enumeration `s` chooses `s 0` as the lowering root and `s 1` as the raising root; with
only two roots they are automatically opposite. -/
noncomputable def rankOneKostantBasis (bY : Basis (Fin r) ℤ Y) (s : Fin 2 ≃ ι) :
    Basis ((ℕ × (Fin r → ℕ)) × ℕ) ℤ
      (kostantForm (fun i => (1 : ℚ) ⊗ₜ[ℤ] root c i)
        (fun j => (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))) := by
  have hs := rankOne_lowering_eq_reflectionPerm (P := P) s
  refine ((rankOneLieBasis c bY s).rankOneKostantFormBasis
    ((1 : ℚ) ⊗ₜ[ℤ] cartan c (P.coroot (s 1)))
    (fun j => P.toLinearMap (P.root (s 1)) (bY j)) ?_ ?_ ?_ ?_ ?_ ?_ ?_).map
      (RingEquiv.subringCongr ?_).toAddEquiv.toIntLinearEquiv
  all_goals simp only [rankOneLieBasis_middle, rankOneLieBasis_zero, rankOneLieBasis_last]
  · exact fun i j => tmul_cartan_lie_tmul_cartan c (bY i) (bY j)
  · exact tmul_cartan_mem_span_tmul_cartan_basis c bY (P.coroot (s 1))
  · simpa only [hs] using tmul_root_lie_tmul_root_reflectionPerm c (s 1)
  · exact tmul_cartan_coroot_lie_tmul_root c (s 1)
  · simpa only [hs] using tmul_cartan_coroot_lie_tmul_root_reflectionPerm c (s 1)
  · intro j
    simp [LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.tmul_smul]
  · intro j
    simp [hs, LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.tmul_neg,
      TensorProduct.tmul_smul]
  · exact rankOneForm_eq c bY s

/-- The full-toral rank-one integral PBW basis consists of the stated ordered monomials. -/
@[simp]
theorem coe_rankOneKostantBasis (bY : Basis (Fin r) ℤ Y) (s : Fin 2 ≃ ι)
    (p : (ℕ × (Fin r → ℕ)) × ℕ) :
    (rankOneKostantBasis c bY s p :
      _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c)) =
      rankOneKostantMonomial (fun j => (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))
        (1 ⊗ₜ[ℤ] root c (s 1)) (1 ⊗ₜ[ℤ] root c (s 0)) p.1.1 p.1.2 p.2 := by
  rw [← rankOneLieBasis_rankOneKostantRationalBasis_apply c bY s p]
  simp only [rankOneKostantBasis, Module.Basis.map_apply, AddEquiv.coe_toIntLinearEquiv,
    RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv, RingEquiv.coe_subringCongr_apply,
    Module.Basis.coe_rankOneKostantFormBasis, Module.Basis.rankOneKostantRationalBasis_apply]

/-- Membership in the full-toral rank-one Kostant form is equivalent to a unique finite
integer expansion in the ordered monomials. -/
theorem mem_kostantForm_iff_existsUnique_rankOneKostantMonomial
    (bY : Basis (Fin r) ℤ Y) (s : Fin 2 ≃ ι)
    (x : _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c)) :
    x ∈ kostantForm (fun i => (1 : ℚ) ⊗ₜ[ℤ] root c i)
        (fun j => (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j)) ↔
      ∃! a : ((ℕ × (Fin r → ℕ)) × ℕ) →₀ ℤ,
        a.sum (fun p z => z • rankOneKostantMonomial
          (fun j => (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))
          (1 ⊗ₜ[ℤ] root c (s 1)) (1 ⊗ₜ[ℤ] root c (s 0)) p.1.1 p.1.2 p.2) = x := by
  let b := rankOneKostantBasis c bY s
  let f := (kostantForm (fun i => (1 : ℚ) ⊗ₜ[ℤ] root c i)
    (fun j => (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))).toAddSubgroup.subtype.toIntLinearMap
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr Subtype.val_injective
  have hspan : x ∈ Submodule.span ℤ (Set.range (f ∘ b)) ↔
      x ∈ kostantForm (fun i => (1 : ℚ) ⊗ₜ[ℤ] root c i)
        (fun j => (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j)) := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
    simp only [LinearMap.mem_range, f, AddMonoidHom.coe_toIntLinearMap, AddSubgroup.subtype_apply,
      Subtype.exists, Subring.mem_toAddSubgroup, exists_prop, exists_eq_right]
  have hfb (p) : (f ∘ b) p = _ := coe_rankOneKostantBasis c bY s p
  simpa only [hspan, hfb] using (b.linearIndependent.map' f hf).mem_span_range_iff_existsUnique x

end RootPairing.ChevalleyLieAlgebra
