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

private noncomputable def rankOneIndices (s : Fin 2 ≃ ι) : Fin (r + 2) ≃ (Fin r ⊕ ι) where
  toFun k := Fin.cases (.inr (s 0))
    (Fin.lastCases (.inr (s 1)) fun j => .inl j) k
  invFun k := k.elim (fun j => j.castSucc.succ)
    (fun i => if s.symm i = 0 then 0 else Fin.last (r + 1))
  left_inv k := by
    refine Fin.cases ?_ (fun j => ?_) k
    · simp
    · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [← Fin.succ_last]
  right_inv k := by
    rcases k with j | i
    · simp
    · obtain ⟨j, rfl⟩ := s.surjective i
      fin_cases j <;> simp [← Fin.succ_last]

/-- The scalar-extended Chevalley basis in lowering, full cocharacter basis, raising order.
The root enumeration labels the lowering root by `0` and the raising root by `1`. -/
private noncomputable def rankOneLieBasis (bY : Basis (Fin r) ℤ Y) (s : Fin 2 ≃ ι) :
    Basis (Fin (r + 2)) ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) :=
  ((basis c bY).baseChange ℚ).reindex (rankOneIndices s).symm

@[simp]
private theorem rankOneLieBasis_zero (bY : Basis (Fin r) ℤ Y) (s : Fin 2 ≃ ι) :
    rankOneLieBasis c bY s 0 = 1 ⊗ₜ[ℤ] root c (s 0) := by
  simp [rankOneLieBasis, rankOneIndices]

@[simp]
private theorem rankOneLieBasis_middle (bY : Basis (Fin r) ℤ Y) (s : Fin 2 ≃ ι) (j : Fin r) :
    rankOneLieBasis c bY s j.castSucc.succ = 1 ⊗ₜ[ℤ] cartan c (bY j) := by
  simp [rankOneLieBasis, rankOneIndices]

@[simp]
private theorem rankOneLieBasis_last (bY : Basis (Fin r) ℤ Y) (s : Fin 2 ≃ ι) :
    rankOneLieBasis c bY s (Fin.last (r + 1)) = 1 ⊗ₜ[ℤ] root c (s 1) := by
  simp [rankOneLieBasis, rankOneIndices, ← Fin.succ_last]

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

/-- **Full-toral rank-one Kostant PBW basis.** For a root datum with exactly one root
and its opposite, the ordered lowering divided powers, binomials in a basis of the whole
cocharacter lattice, and raising divided powers form an integral basis of the subring they
generate in the rational enveloping algebra of its Chevalley Lie algebra. -/
noncomputable def rankOneKostantBasis (bY : Basis (Fin r) ℤ Y) (s : Fin 2 ≃ ι)
    (hs : s 0 = P.reflectionPerm (s 1) (s 1)) :
    Basis ((ℕ × (Fin r → ℕ)) × ℕ) ℤ
      (kostantForm (fun i => (1 : ℚ) ⊗ₜ[ℤ] root c i)
        (fun j => (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))) := by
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
    (hs : s 0 = P.reflectionPerm (s 1) (s 1)) (p : (ℕ × (Fin r → ℕ)) × ℕ) :
    (rankOneKostantBasis c bY s hs p :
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
    (hs : s 0 = P.reflectionPerm (s 1) (s 1))
    (x : _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c)) :
    x ∈ kostantForm (fun i => (1 : ℚ) ⊗ₜ[ℤ] root c i)
        (fun j => (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j)) ↔
      ∃! a : ((ℕ × (Fin r → ℕ)) × ℕ) →₀ ℤ,
        a.sum (fun p z => z • rankOneKostantMonomial
          (fun j => (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))
          (1 ⊗ₜ[ℤ] root c (s 1)) (1 ⊗ₜ[ℤ] root c (s 0)) p.1.1 p.1.2 p.2) = x := by
  have h :=
    (rankOneLieBasis c bY s).toAddSubgroup_kostantForm_eq_closure_range_rankOneKostantRationalBasis
    ((1 : ℚ) ⊗ₜ[ℤ] cartan c (P.coroot (s 1)))
    (fun j => P.toLinearMap (P.root (s 1)) (bY j))
    (by simpa only [rankOneLieBasis_middle] using
      fun i j => tmul_cartan_lie_tmul_cartan c (bY i) (bY j))
    (by simpa only [rankOneLieBasis_middle] using
      tmul_cartan_mem_span_tmul_cartan_basis c bY (P.coroot (s 1)))
    (by simpa only [rankOneLieBasis_last, rankOneLieBasis_zero, hs] using
      tmul_root_lie_tmul_root_reflectionPerm c (s 1))
    (by simpa only [rankOneLieBasis_last] using tmul_cartan_coroot_lie_tmul_root c (s 1))
    (by simpa only [rankOneLieBasis_zero, hs] using
      tmul_cartan_coroot_lie_tmul_root_reflectionPerm c (s 1))
    (by intro j; simp [LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.tmul_smul])
    (by intro j; simp [hs, LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.tmul_neg,
      TensorProduct.tmul_smul])
  simp only [rankOneLieBasis_last, rankOneLieBasis_zero, rankOneLieBasis_middle,
    rankOneForm_eq c bY s] at h
  rw [← Subring.mem_toAddSubgroup, h,
    ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup]
  simpa only [rankOneLieBasis_rankOneKostantRationalBasis_apply] using
      LinearIndependent.mem_span_range_iff_existsUnique
        ((rankOneLieBasis c bY s).rankOneKostantRationalBasis.linearIndependent.restrict_scalars'
          ℤ) x

end RootPairing.ChevalleyLieAlgebra
