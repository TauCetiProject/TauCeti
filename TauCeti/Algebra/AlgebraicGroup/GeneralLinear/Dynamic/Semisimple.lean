/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Points
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
import TauCeti.Algebra.MonoidAlgebra.Units

/-!
# Semisimple representations and the dynamic parabolic subgroups of `GL_n`

Let `k` be a field. Each cocharacter `λ` of `GL_n` over `k` is conjugate, by a rational point, to a
weight cocharacter `t ↦ diag(t ^ w 0, …, t ^ w (n - 1))`. So the dynamic parabolic `P(λ)` is the
stabilizer of a filtration of `k ^ n`, and its Levi subgroups `Z(pλp⁻¹)`, for `p` in `P(λ)`, are the
stabilizers of the gradings that split this filtration.

It follows that a homomorphism `ρ : G → GL_n(k)` is a semisimple representation exactly when it is
completely reducible in the sense of Serre: if `P(λ)` contains the image of `ρ`, then a Levi
subgroup `Z(pλp⁻¹)` of `P(λ)` contains it. The field is arbitrary, and `G` is an abstract group.

For the first direction, the image preserves a filtration. Semisimplicity gives a stable complement
of each step, and the components of the basis vectors in these complements are a second basis, for
which the representation is graded. For the other direction, a stable subspace is one step of a
filtration with weights `0` and `1`, and a splitting of it gives a stable complement.

## Main results

* `TauCeti.GeneralLinear.exists_eq_conjCocharacter_weightCocharacter`: each cocharacter of `GL_n`
  over a field is conjugate to a weight cocharacter.
* `TauCeti.GeneralLinear.isSemisimpleRepresentation_iff_exists_levi`: the criterion for
  semisimplicity.

## References

* J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (2003-2004), §3.2.2.
* [G. Böckle, M. Harris, C. Khare, J. Thorne, *`Ĝ`-local systems on smooth projective curves are
  potentially automorphic*, §3.1](https://arxiv.org/abs/1609.03491)
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  §VIII.3.1](https://arxiv.org/abs/2102.13459)
-/

public section

open WithConv BialgHom TauCeti.Cocharacter

namespace TauCeti.GeneralLinear

universe u

/-! ### Cocharacters of the general linear group -/

section Cocharacter

variable {k : Type u} [Field k] {n : ℕ}

private theorem groupLikeSetSpan_laurentPolynomial :
    Subcoalgebra.groupLikeSetSpan (R := k) (C := LaurentPolynomial k) Set.univ = ⊤ := by
  rw [Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top, eq_top_iff]
  intro x _
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | single m a =>
    have h : IsGroupLikeElem k (LaurentPolynomial.T m : LaurentPolynomial k) :=
      LaurentPolynomial.isGroupLikeElem_iff_mem_range_T.mpr ⟨m, rfl⟩
    have h1 : AddMonoidAlgebra.single m a = a • (LaurentPolynomial.T m : LaurentPolynomial k) := by
      rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.smul_eq_C_mul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, h⟩, rfl⟩)

private theorem eq_genericUnit_zpow {t : (LaurentPolynomial k)ˣ}
    (ht : laurentEval (R := k) (1 : kˣ) (t : LaurentPolynomial k) = 1) :
    ∃ m : ℤ, t = LaurentPolynomial.genericUnit k ^ m := by
  obtain ⟨m, a, -, -, h⟩ := (AddMonoidAlgebra.isUnit_iff_exists_single _).mp t.isUnit
  refine ⟨m, Units.ext ?_⟩
  rw [LaurentPolynomial.single_eq_C_mul_T] at h
  have ha : a = 1 := by
    have hc : laurentEval (R := k) (1 : kˣ) (LaurentPolynomial.C a) = a :=
      (laurentEval (R := k) (1 : kˣ)).commutes a
    rw [h, map_mul, laurentEval_T, hc] at ht
    simpa using ht
  rw [LaurentPolynomial.genericUnit_zpow_val, h, ha, map_one, one_mul]

private theorem toConv_eq_genericPoint
    (l : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k) :
    toConv (l : coordinateHopfAlgebra k n →ₐ[k] LaurentPolynomial k) =
      Cocharacter.genericPoint k l := by
  apply WithConv.ofConv_injective
  rw [Cocharacter.genericPoint_ofConv, Algebra.ofId_self, AddMonoidAlgebra.mapAlgHom_id]
  rfl

private theorem map_laurentEval_one_genericPoint
    (l : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k) :
    AlgHom.mapValue (laurentEval (R := k) (1 : kˣ)) (Cocharacter.genericPoint k l) = 1 := by
  have hu : Units.map (laurentEval (R := k) (1 : kˣ)).toMonoidHom
      (LaurentPolynomial.genericUnit k) = 1 := by
    ext
    simp
  rw [Cocharacter.genericPoint_eq_pointsHom, Cocharacter.mapValue_pointsHom, hu, map_one]

/-- **Each cocharacter of `GL_n` over a field is conjugate to a weight cocharacter**
`t ↦ diag(t ^ w 0, …, t ^ w (n - 1))`, by a rational point. -/
theorem exists_eq_conjCocharacter_weightCocharacter
    (l : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k) :
    ∃ (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) (w : Fin n → ℤ),
      l = (weightCocharacter (R := k) w).conjCocharacter g := by
  obtain ⟨P, t, h⟩ := exists_mul_map_eq_map_mul_diagGL groupLikeSetSpan_laurentPolynomial l
  rw [toConv_eq_genericPoint] at h
  have ht (j : Fin n) : laurentEval (R := k) (1 : kˣ) (t j : LaurentPolynomial k) = 1 := by
    have h1 := congrArg
      (Matrix.GeneralLinearGroup.map (laurentEval (R := k) (1 : kˣ) : LaurentPolynomial k →+* k)) h
    rw [map_mul, map_mul, ← pointsMulEquiv_mapValue, map_laurentEval_one_genericPoint, map_one,
      one_mul, left_eq_mul] at h1
    simpa using congrArg (fun M : GL (Fin n) k ↦ (M : Matrix (Fin n) (Fin n) k) j j) h1
  choose w hw using fun j ↦ eq_genericUnit_zpow (ht j)
  have ht' : t = weightDiagonalUnits w (LaurentPolynomial.genericUnit k) :=
    funext fun j ↦ by rw [weightDiagonalUnits_apply, hw j]
  refine ⟨(pointsMulEquiv (R := k) (A := k) n).symm P, w, Cocharacter.genericPoint_injective ?_⟩
  apply (pointsMulEquiv (R := k) (A := LaurentPolynomial k) n).injective
  rw [genericPoint_conjCocharacter, map_mul, map_mul, map_inv, pointsMulEquiv_mapValue,
    MulEquiv.apply_symm_apply, Cocharacter.genericPoint_eq_pointsHom (weightCocharacter w),
    pointsMulEquiv_pointsHom_weightCocharacter, ← ht', eq_mul_inv_iff_mul_eq]
  exact h

end Cocharacter

/-! ### Filtrations and gradings with a basis -/

section Basis

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] {n : ℕ}

/-- The span of the basis vectors of weight at least `m`. -/
private def weightFiltration (b : Module.Basis (Fin n) k V) (w : Fin n → ℤ) (m : ℤ) :
    Submodule k V where
  carrier := {v | ∀ i, w i < m → b.repr v i = 0}
  add_mem' hv hv' i hi := by rw [map_add, _root_.add_apply, hv i hi, hv' i hi, add_zero]
  zero_mem' i _ := by rw [map_zero, _root_.zero_apply]
  smul_mem' c v hv i hi := by rw [map_smul, _root_.smul_apply, hv i hi, smul_zero]

private theorem mem_weightFiltration {b : Module.Basis (Fin n) k V} {w : Fin n → ℤ} {m : ℤ}
    {v : V} : v ∈ weightFiltration b w m ↔ ∀ i, w i < m → b.repr v i = 0 :=
  Iff.rfl

private theorem basis_mem_weightFiltration (b : Module.Basis (Fin n) k V) {w : Fin n → ℤ} {m : ℤ}
    {j : Fin n} (h : m ≤ w j) : b j ∈ weightFiltration b w m := fun i hi ↦ by
  rw [b.repr_self, Finsupp.single_eq_of_ne]
  rintro rfl
  exact absurd hi h.not_gt

private theorem apply_mem_weightFiltration {b : Module.Basis (Fin n) k V} {w : Fin n → ℤ}
    {f : V →ₗ[k] V} (hf : ∀ i j, w i < w j → b.repr (f (b j)) i = 0) {m : ℤ} {v : V}
    (hv : v ∈ weightFiltration b w m) : f v ∈ weightFiltration b w m := by
  rw [← b.sum_repr v, map_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [map_smul]
  by_cases hj : w j < m
  · rw [hv j hj, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ fun i hi ↦ hf i j (hi.trans_le (not_lt.mp hj))

/-- If the vectors `a j` have weights above `w j`, then the vectors `b j - a j` form a basis. -/
private theorem exists_basis_sub (b : Module.Basis (Fin n) k V) (w : Fin n → ℤ) (a : Fin n → V)
    (ha : ∀ j, a j ∈ weightFiltration b w (w j + 1)) :
    ∃ b' : Module.Basis (Fin n) k V, ∀ j, b' j = b j - a j := by
  classical
  have : FiniteDimensional k V := b.finiteDimensional_of_finite
  let T : V →ₗ[k] V := b.constr k fun j ↦ b j - a j
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra h0
    have hne : (Finset.univ.filter fun i ↦ b.repr v i ≠ 0).Nonempty := by
      by_contra h
      refine h0 (b.repr.map_eq_zero_iff.mp (Finsupp.ext fun i ↦ ?_))
      by_contra hi
      exact h ⟨i, by simpa using hi⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ w hne
    rw [Finset.mem_filter_univ] at hi
    apply hi
    have h1 : v = ∑ j, b.repr v j • a j := by
      have h2 : T v = ∑ j, b.repr v j • (b j - a j) := by
        rw [Module.Basis.constr_apply_fintype]
        rfl
      rw [hv] at h2
      simp only [smul_sub, Finset.sum_sub_distrib, b.sum_repr] at h2
      exact (sub_eq_zero.mp h2.symm)
    refine (congrArg (fun x ↦ b.repr x i) h1).trans ?_
    rw [map_sum, _root_.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, _root_.smul_apply, smul_eq_mul]
    by_cases hj : b.repr v j = 0
    · rw [hj, zero_mul]
    · rw [ha j i (Int.lt_add_one_of_le (hmin j (by simpa using hj))), mul_zero]
  refine ⟨b.map (LinearEquiv.ofInjectiveEndo T hT), fun j ↦ ?_⟩
  simp [T]

private theorem sub_sum_eq (b : Module.Basis (Fin n) k V) (w : Fin n → ℤ) {b' a : Fin n → V}
    (hb' : ∀ j, b' j = b j - a j) (f : V →ₗ[k] V) (j : Fin n) :
    f (b' j) - ∑ l with w l = w j, b.repr (f (b j)) l • b' l =
      (∑ l with w l ≠ w j, b.repr (f (b j)) l • b l) - f (a j) +
        ∑ l with w l = w j, b.repr (f (b j)) l • a l := by
  have h2 := b.sum_repr (f (b j))
  rw [← Finset.sum_filter_add_sum_filter_not _ fun l ↦ w l = w j] at h2
  simp only [hb', map_sub, smul_sub, Finset.sum_sub_distrib]
  rw [show _ = _ from eq_sub_of_add_eq' h2]
  abel

/-- A semisimple representation that preserves the weight filtration of a basis is graded for a
second basis, which agrees with the first basis on the associated graded space. -/
private theorem exists_basis_of_isSemisimple (b : Module.Basis (Fin n) k V) (w : Fin n → ℤ)
    (ρ : Representation k G V) (hρ : ρ.IsSemisimpleRepresentation)
    (h : ∀ g i j, w i < w j → b.repr (ρ g (b j)) i = 0) :
    ∃ b' : Module.Basis (Fin n) k V, (∀ i j, w i < w j → b.repr (b' j) i = 0) ∧
      ∀ g i j, w i ≠ w j → b'.repr (ρ g (b' j)) i = 0 := by
  let F (m : ℤ) : Subrepresentation ρ :=
    ⟨weightFiltration b w m, fun g _ hv ↦ apply_mem_weightFiltration (h g) hv⟩
  choose C hC using fun m ↦ hρ.exists_isCompl (F m)
  have hdis (m : ℤ) {v : V} (h1 : v ∈ weightFiltration b w m) (h2 : v ∈ (C m).toSubmodule) :
      v = 0 := by
    have h3 : v ∈ (F m ⊓ C m) := ⟨h1, h2⟩
    rw [(hC m).inf_eq_bot] at h3
    exact h3
  have hex (j : Fin n) : ∃ a ∈ weightFiltration b w (w j + 1),
      b j - a ∈ (C (w j + 1)).toSubmodule := by
    have h1 : b j ∈ (F (w j + 1) ⊔ C (w j + 1)) := by
      rw [(hC _).sup_eq_top]
      exact Submodule.mem_top (R := k)
    obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp h1
    exact ⟨a, ha, by rwa [← hac, add_sub_cancel_left]⟩
  choose a ha hc using hex
  obtain ⟨b', hb'⟩ := exists_basis_sub b w a ha
  refine ⟨b', fun i j hij ↦ ?_, fun g i j hij ↦ ?_⟩
  · rw [hb', map_sub, _root_.sub_apply, basis_mem_weightFiltration b le_rfl i hij,
      ha j i (hij.trans (lt_add_one _)), sub_zero]
  · have key : ρ g (b' j) = ∑ l with w l = w j, b.repr (ρ g (b j)) l • b' l := by
      rw [← sub_eq_zero]
      refine hdis (w j + 1) ?_ (sub_mem ((C _).apply_mem_toSubmodule g (hb' j ▸ hc j))
        (Submodule.sum_mem _ fun l hl ↦ Submodule.smul_mem _ _ ?_))
      · rw [sub_sum_eq b w hb' (ρ g) j]
        refine add_mem (sub_mem (Submodule.sum_mem _ fun l hl ↦ ?_)
          (apply_mem_weightFiltration (h g) (ha j)))
          (Submodule.sum_mem _ fun l hl ↦ Submodule.smul_mem _ _ ?_)
        · rw [Finset.mem_filter_univ] at hl
          rcases lt_or_gt_of_ne hl with hl | hl
          · rw [h g l j hl, zero_smul]
            exact zero_mem _
          · exact Submodule.smul_mem _ _ (basis_mem_weightFiltration b hl)
        · rw [Finset.mem_filter_univ] at hl
          exact hl ▸ ha l
      · rw [Finset.mem_filter_univ] at hl
        rw [hb', ← hl]
        exact hc l
    rw [key, map_sum, _root_.sum_apply]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [Finset.mem_filter_univ] at hl
    rw [map_smul, b'.repr_self, _root_.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
    rintro rfl
    exact hij hl

/-- Each subspace is the positive part of the weight filtration of a basis with weights `0`
and `1`. -/
private theorem exists_basis_weightFiltration_eq (b₀ : Module.Basis (Fin n) k V)
    (W : Submodule k V) :
    ∃ (b : Module.Basis (Fin n) k V) (w : Fin n → ℤ),
      (∀ i, w i = 0 ∨ w i = 1) ∧ weightFiltration b w 1 = W := by
  have : FiniteDimensional k V := b₀.finiteDimensional_of_finite
  obtain ⟨W', hW⟩ := W.exists_isCompl
  let c := ((Module.finBasis k W).prod (Module.finBasis k W')).map (W.prodEquivOfIsCompl W' hW)
  let e := c.indexEquiv b₀
  refine ⟨c.reindex e, Sum.elim 1 0 ∘ e.symm,
    fun i ↦ by rcases h : e.symm i with j | j <;> simp [h], Submodule.ext fun v ↦ ?_⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := (W.prodEquivOfIsCompl W' hW).surjective v
  have hr (i : Fin n) : (c.reindex e).repr (W.prodEquivOfIsCompl W' hW (x, y)) i =
      Sum.elim ((Module.finBasis k W).repr x) ((Module.finBasis k W').repr y) (e.symm i) := by
    rcases h : e.symm i with j | j <;> simp [c, h]
  rw [mem_weightFiltration, Submodule.coe_prodEquivOfIsCompl',
    Submodule.add_mem_iff_right _ x.property]
  constructor
  · intro h
    have hy : y = 0 := by
      refine (Module.finBasis k W').repr.map_eq_zero_iff.mp (Finsupp.ext fun j ↦ ?_)
      have h1 := h (e (Sum.inr j)) (by simp)
      rw [← Submodule.coe_prodEquivOfIsCompl' W W' hW (x, y), hr] at h1
      simpa using h1
    rw [hy]
    exact zero_mem _
  · intro h i hi
    have hy : y = 0 := Subtype.ext (Submodule.disjoint_def.mp hW.disjoint _ h y.property)
    rw [← Submodule.coe_prodEquivOfIsCompl' W W' hW (x, y), hr]
    rcases h1 : e.symm i with j | j
    · simp [h1] at hi
    · simp [hy]

/-- If `ρ` is graded for a basis, then the positive part of the weight filtration has a stable
complement. -/
private theorem exists_isCompl_of_basis (b : Module.Basis (Fin n) k V) (w : Fin n → ℤ)
    (ρ : Representation k G V) (h : ∀ g i j, w i ≠ w j → b.repr (ρ g (b j)) i = 0)
    (W : Subrepresentation ρ) (hW : weightFiltration b w 1 = W.toSubmodule) :
    ∃ C, IsCompl W C := by
  refine ⟨⟨weightFiltration b (fun i ↦ -w i) 0, fun g _ hv ↦ apply_mem_weightFiltration
    (fun i j hij ↦ h g i j fun h1 ↦ by simp [h1] at hij) hv⟩, IsCompl.of_eq ?_ ?_⟩
  · refine le_antisymm (fun v hv ↦ ?_) bot_le
    have h1 : v ∈ weightFiltration b w 1 := hW ▸ hv.1
    have h2 : v ∈ weightFiltration b (fun i ↦ -w i) 0 := hv.2
    refine b.repr.map_eq_zero_iff.mp (Finsupp.ext fun i ↦ ?_)
    rcases lt_or_ge (w i) 1 with hi | hi
    · exact h1 i hi
    · exact h2 i (show -w i < 0 by omega)
  · refine le_antisymm le_top fun v _ ↦ ?_
    refine Submodule.mem_sup.mpr ⟨∑ i with 1 ≤ w i, b.repr v i • b i, ?_,
      ∑ i with ¬1 ≤ w i, b.repr v i • b i, ?_, ?_⟩
    · rw [← hW]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
        (basis_mem_weightFiltration b ((Finset.mem_filter_univ i).mp hi))
    · refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
        (basis_mem_weightFiltration b (w := fun i ↦ -w i) ?_)
      have h1 := (Finset.mem_filter_univ i).mp hi
      change 0 ≤ -w i
      omega
    · rw [Finset.sum_filter_add_sum_filter_not, b.sum_repr]

/-- If the change of basis is block triangular, then the weight filtrations are comparable. -/
private theorem weightFiltration_le {b b' : Module.Basis (Fin n) k V} {w : Fin n → ℤ}
    (h : ∀ i j, w i < w j → b.repr (b' j) i = 0) (m : ℤ) :
    weightFiltration b' w m ≤ weightFiltration b w m := by
  intro v hv
  rw [← b'.sum_repr v]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hj : w j < m
  · rw [hv j hj, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ fun i hi ↦ h i j (hi.trans_le (not_lt.mp hj))

end Basis

/-! ### The criterion -/

section Criterion

variable {k : Type u} {G : Type*} [Field k] [Group G] {n : ℕ}

/-- The columns of an invertible matrix, as a basis. -/
private noncomputable def columnBasis (P : GL (Fin n) k) : Module.Basis (Fin n) k (Fin n → k) :=
  (Pi.basisFun k (Fin n)).map
    (LinearMap.GeneralLinearGroup.toLinearEquiv (Matrix.GeneralLinearGroup.toLin P))

private theorem columnBasis_apply (P : GL (Fin n) k) (j : Fin n) :
    columnBasis P j = P.val.mulVec (Pi.single j 1) := by
  simp [columnBasis]

private theorem columnBasis_repr (P : GL (Fin n) k) (v : Fin n → k) (i : Fin n) :
    (columnBasis P).repr v i = (P⁻¹).val.mulVec v i := by
  have h : v = P.val.mulVec ((P⁻¹).val.mulVec v) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have h1 : (columnBasis P).equivFun.symm ((P⁻¹).val.mulVec v) = v := by
    rw [Module.Basis.equivFun_symm_apply]
    conv_rhs => rw [h, Matrix.mulVec_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [columnBasis_apply]
    ext
    simp [mul_comm]
  rw [← Module.Basis.equivFun_apply, ← h1, LinearEquiv.apply_symm_apply, h1]

private theorem columnBasis_repr_mulVec (P Q : GL (Fin n) k) (A : GL (Fin n) k) (i j : Fin n) :
    (columnBasis P).repr (A.val.mulVec (columnBasis Q j)) i = (P⁻¹ * A * Q).val i j := by
  rw [columnBasis_repr, columnBasis_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Units.val_mul, Units.val_mul, Matrix.mul_assoc]
  simp

private theorem columnBasis_repr_columnBasis (P Q : GL (Fin n) k) (i j : Fin n) :
    (columnBasis P).repr (columnBasis Q j) i = (P⁻¹ * Q).val i j := by
  have h := columnBasis_repr_mulVec P Q 1 i j
  rwa [Units.val_one, Matrix.one_mulVec, mul_one] at h

private theorem exists_columnBasis_eq (b : Module.Basis (Fin n) k (Fin n → k)) :
    ∃ P : GL (Fin n) k, columnBasis P = b := by
  refine ⟨Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv
    ((Pi.basisFun k (Fin n)).equiv b (Equiv.refl _))), Module.Basis.eq_of_apply_eq fun j ↦ ?_⟩
  rw [columnBasis, MulEquiv.apply_symm_apply, Module.Basis.map_apply]
  exact (Pi.basisFun k (Fin n)).equiv_apply j b (Equiv.refl _)

private theorem mapValue_ofId_self (g : WithConv (coordinateHopfAlgebra k n →ₐ[k] k)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra k n) (Algebra.ofId k k) g = g := by
  ext h
  simp

private theorem mem_parabolic_iff_matrix (w : Fin n → ℤ) (P A : GL (Fin n) k) :
    (pointsMulEquiv n).symm A ∈
        parabolic k ((weightCocharacter (R := k) w).conjCocharacter ((pointsMulEquiv n).symm P)) ↔
      ∀ i j, w i < w j → (P⁻¹ * A * P).val i j = 0 := by
  rw [mem_parabolic_conjCocharacter_iff, mapValue_ofId_self, ← map_inv, ← map_mul, ← map_mul,
    Dynamic.mem_parabolic_weightCocharacter_iff, MulEquiv.apply_symm_apply]
  rfl

private theorem mem_levi_iff_matrix (w : Fin n → ℤ) (P A : GL (Fin n) k) :
    (pointsMulEquiv n).symm A ∈
        levi k ((weightCocharacter (R := k) w).conjCocharacter ((pointsMulEquiv n).symm P)) ↔
      ∀ i j, w i ≠ w j → (P⁻¹ * A * P).val i j = 0 := by
  rw [mem_levi_conjCocharacter_iff, mapValue_ofId_self, ← map_inv, ← map_mul, ← map_mul,
    Dynamic.mem_levi_weightCocharacter_iff, MulEquiv.apply_symm_apply]

/-- **Semisimple representations are the completely reducible homomorphisms.** A homomorphism
`ρ : G → GL_n(k)` is a semisimple representation exactly when, for each cocharacter `λ` of `GL_n`
such that `P(λ)` contains the image of `ρ`, some Levi subgroup `Z(pλp⁻¹)` of `P(λ)` contains it. -/
theorem isSemisimpleRepresentation_iff_exists_levi (ρ : G →* GL (Fin n) k) :
    Representation.IsSemisimpleRepresentation ((Units.coeHom _).comp
        (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp ρ) : Representation k G (Fin n → k)) ↔
      ∀ l : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k,
        (∀ g, (pointsMulEquiv n).symm (ρ g) ∈ parabolic k l) →
          ∃ p ∈ parabolic k l, ∀ g,
            (pointsMulEquiv n).symm (ρ g) ∈ levi k (l.conjCocharacter p) := by
  let σ : Representation k G (Fin n → k) :=
    (Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp ρ)
  have hσ (g : G) (v : Fin n → k) : σ g v = (ρ g).val.mulVec v := rfl
  change σ.IsSemisimpleRepresentation ↔ _
  constructor
  · intro hs l hl
    obtain ⟨g, w, rfl⟩ := exists_eq_conjCocharacter_weightCocharacter l
    obtain ⟨P, rfl⟩ := (pointsMulEquiv (R := k) (A := k) n).symm.surjective g
    obtain ⟨b', h1, h2⟩ := exists_basis_of_isSemisimple (columnBasis P) w σ hs fun g i j hij ↦ by
      rw [hσ, columnBasis_repr_mulVec]
      exact (mem_parabolic_iff_matrix w P _).mp (hl g) i j hij
    obtain ⟨Q, rfl⟩ := exists_columnBasis_eq b'
    refine ⟨(pointsMulEquiv n).symm (Q * P⁻¹), (mem_parabolic_iff_matrix w P _).mpr
      fun i j hij ↦ ?_, fun g ↦ ?_⟩
    · rw [← h1 i j hij, columnBasis_repr_columnBasis]
      group
    · rw [conjCocharacter_conjCocharacter, ← map_mul, inv_mul_cancel_right, mem_levi_iff_matrix]
      intro i j hij
      rw [← columnBasis_repr_mulVec]
      exact h2 g i j hij
  · refine fun h ↦ ⟨fun W ↦ ?_⟩
    obtain ⟨b, w, hw, hW⟩ := exists_basis_weightFiltration_eq (Pi.basisFun k (Fin n)) W.toSubmodule
    obtain ⟨P, rfl⟩ := exists_columnBasis_eq b
    obtain ⟨p, hp, hlevi⟩ := h ((weightCocharacter (R := k) w).conjCocharacter
      ((pointsMulEquiv n).symm P)) fun g ↦ (mem_parabolic_iff_matrix w P _).mpr fun i j hij ↦ by
        have hi : w i < 1 := by rcases hw i with h | h <;> rcases hw j with h' | h' <;> omega
        have hj : 1 ≤ w j := by rcases hw i with h | h <;> rcases hw j with h' | h' <;> omega
        have hmem := W.apply_mem_toSubmodule g (hW ▸ basis_mem_weightFiltration (columnBasis P) hj)
        rw [← hW] at hmem
        rw [← columnBasis_repr_mulVec]
        exact hmem i hi
    obtain ⟨Q, rfl⟩ := (pointsMulEquiv (R := k) (A := k) n).symm.surjective p
    have hQ := (mem_parabolic_iff_matrix w P _).mp hp
    have hQ' := (mem_parabolic_iff_matrix w P Q⁻¹).mp (by rw [map_inv]; exact inv_mem hp)
    refine exists_isCompl_of_basis (columnBasis (Q * P)) w σ (fun g i j hij ↦ ?_) W
      (hW ▸ le_antisymm (weightFiltration_le (fun i j hij ↦ ?_) 1)
        (weightFiltration_le (fun i j hij ↦ ?_) 1))
    · have h1 := hlevi g
      rw [conjCocharacter_conjCocharacter, ← map_mul, mem_levi_iff_matrix] at h1
      rw [hσ, columnBasis_repr_mulVec]
      exact h1 i j hij
    · rw [columnBasis_repr_columnBasis, ← hQ i j hij]
      group
    · rw [columnBasis_repr_columnBasis, ← hQ' i j hij]
      group

end Criterion

end TauCeti.GeneralLinear
