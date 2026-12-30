/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Span.Eq

/-!
# Subquotients of a free module by rescaled basis vectors

Let `b` be a basis of an `R`-module `M`, let `e : κ ↪ ι` select finitely many of its vectors and
let `a : κ → R`. Write `B` for the span of the rescaled vectors `a j • b (e j)` and `W` for the
span of the unselected basis vectors, the vectors whose coordinates along `e` vanish. If a
submodule `Z` contains every selected vector `b (e j)`, then

* `Z ≃ (κ → R) × (Z ⊓ W)`, splitting off the coordinates along `e`
  (`Module.Basis.equivPiProdOfMem`), and
* `Z ⧸ B ≃ (Π j, R ⧸ (a j)) × (Z ⊓ W)` (`Module.Basis.quotientSpanSMulEquivOfMem`).

This is how a Smith normal form of the boundaries `B = im d` inside a free term `C` of a complex
computes the homology `Z ⧸ B`, where `Z = ker d'` is the module of cycles: the Smith basis
vectors along which `B` is supported are cycles as soon as the next term is torsion-free, and the
cycles off them form the free part of the homology. Over a principal ideal domain the free part
`Z ⊓ W` is free of rank `rank Z - |κ|` (`Module.Basis.finrank_eq_card_add_finrank_inf`).

The span `B` of the rescaled vectors is cut out by divisibility of the coordinates along `e` and
vanishing of the others (`Module.Basis.mem_span_range_smul_comp_iff`). A Smith normal form
`Module.Basis.SmithNormalForm N ι n` in Mathlib's sense presents `N` in this way
(`Module.Basis.SmithNormalForm.eq_span_range_smul`), so the projections onto the lines of the
Smith basis preserve `N` (`Module.Basis.SmithNormalForm.repr_smul_mem`). In matrix form, over a
principal ideal domain every square matrix `N` has a `U ∈ GL_n(R)` whose conjugated idempotents
`U eᵢᵢ U⁻¹` preserve the column span of `N`
(`Matrix.exists_forall_exists_mul_eq_mul_single_mul`).

**Cokernels.** For `Z = M`, a Smith normal form of `N` with diagonal coefficients `a j` gives
`M ⧸ N ≃ (Π j, R ⧸ (a j)) × W` (`Module.Basis.SmithNormalForm.quotientEquiv`), with no assumption
that `N` has full rank. Over a domain the coefficients are nonzero, so the cyclic factors are
torsion while `W` is torsion-free, and the torsion submodule of `M ⧸ N` is `Π j, R ⧸ (a j)`
(`Module.Basis.SmithNormalForm.torsionQuotientEquiv`). Over `ℤ` it has `∏ j, |a j|` elements
(`Module.Basis.SmithNormalForm.natCard_torsion_quotient`). This computes the torsion of the
cokernel of an endomorphism of a free module of finite rank which need not be injective, for
instance of `1 - φ_*` on the homology of the fibre of a mapping torus.

## Main definitions

* `Module.Basis.equivPiProdOfMem`: the splitting `Z ≃ (κ → R) × (Z ⊓ W)`.
* `Module.Basis.quotientSpanSMulEquivOfMem`: the subquotient `Z ⧸ B ≃ (Π j, R ⧸ (a j)) × (Z ⊓ W)`.
* `Module.Basis.SmithNormalForm.quotientEquiv`: the cokernel `M ⧸ N ≃ (Π j, R ⧸ (a j)) × W`.
* `Module.Basis.SmithNormalForm.torsionQuotientEquiv`: its torsion, `Π j, R ⧸ (a j)`.

## Main results

* `Module.Basis.SmithNormalForm.repr_smul_mem`: the projections onto the lines of a Smith normal
  form basis preserve `N`.
* `Matrix.exists_forall_exists_mul_eq_mul_single_mul`: over a principal ideal domain, the
  idempotents `U eᵢᵢ U⁻¹` for a suitable `U ∈ GL_n(R)` preserve the column span of a square matrix.
* `Module.Basis.SmithNormalForm.natCard_torsion_quotient`: the order of the torsion of `M ⧸ N` is
  that of `Π j, R ⧸ (a j)`.

## References

* J. R. Munkres, *Elements of Algebraic Topology*, Addison-Wesley, 1984, §11, where the
  homology of a complex of finitely generated free abelian groups is read off the Smith normal
  forms of its boundary matrices.
-/

public section

open Module Submodule

namespace Module.Basis

section Ring

variable {R M ι κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (b : Basis ι R M) (e : κ ↪ ι)

section Coordinates

variable [Fintype κ]

/-- Removing from `x` its components along the selected basis vectors leaves no coordinate along
them. -/
theorem repr_sub_sum_repr_smul_apply_embedding (x : M) (j : κ) :
    b.repr (x - ∑ j', b.repr x (e j') • b (e j')) (e j) = 0 := by
  classical
  simp [Finsupp.single_apply, e.injective.eq_iff]

/-- Removing from `x` its components along the selected basis vectors keeps its coordinates off
the range of `e`. -/
theorem repr_sub_sum_repr_smul_apply_of_notMem (x : M) {i : ι} (hi : i ∉ Set.range e) :
    b.repr (x - ∑ j, b.repr x (e j) • b (e j)) i = b.repr x i := by
  classical
  have : ∀ j, e j ≠ i := fun j h ↦ hi ⟨j, h⟩
  simp [this]

/-- The components of `x` along the selected basis vectors are the only ones removed: the
remainder lies in the span of the unselected basis vectors. -/
theorem sub_sum_repr_smul_mem_span_image_compl (x : M) :
    x - ∑ j, b.repr x (e j) • b (e j) ∈ span R (b '' (Set.range e)ᶜ) := by
  rw [b.mem_span_image]
  rintro i hi ⟨j, rfl⟩
  exact Finsupp.mem_support_iff.1 hi (b.repr_sub_sum_repr_smul_apply_embedding e x j)

/-- The remainder of `x` off the selected basis vectors vanishes exactly when the coordinates of
`x` off the range of `e` vanish. -/
theorem sub_sum_repr_smul_eq_zero_iff {x : M} :
    x - ∑ j, b.repr x (e j) • b (e j) = 0 ↔ ∀ i ∉ Set.range e, b.repr x i = 0 := by
  rw [← b.repr.injective.eq_iff, map_zero, Finsupp.ext_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · rw [← b.repr_sub_sum_repr_smul_apply_of_notMem e x hi]
    exact h i
  · by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      exact b.repr_sub_sum_repr_smul_apply_embedding e x j
    · rw [b.repr_sub_sum_repr_smul_apply_of_notMem e x hi]
      exact h i hi

/-- A vector whose coordinates off the range of `e` vanish is the sum of its components along
the selected basis vectors. -/
theorem sum_repr_smul_eq_self {x : M} (hx : ∀ i ∉ Set.range e, b.repr x i = 0) :
    ∑ j, b.repr x (e j) • b (e j) = x :=
  (sub_eq_zero.1 ((b.sub_sum_repr_smul_eq_zero_iff e).2 hx)).symm

end Coordinates

variable [Fintype κ] {Z : Submodule R M} (hZ : ∀ j, b (e j) ∈ Z)

/-- **Splitting off the selected coordinates.** If a submodule `Z` contains the selected basis
vectors `b (e j)`, then `Z` is the product of the free module on those vectors, through their
coordinates, and of its intersection with the span of the unselected basis vectors. -/
noncomputable def equivPiProdOfMem :
    Z ≃ₗ[R] (κ → R) × ↥(Z ⊓ span R (b '' (Set.range e)ᶜ)) where
  toFun z := (fun j ↦ b.repr z (e j), ⟨z - ∑ j, b.repr z (e j) • b (e j),
    Submodule.mem_inf.2 ⟨Z.sub_mem z.property (Z.sum_mem fun j _ ↦ Z.smul_mem _ (hZ j)),
      b.sub_sum_repr_smul_mem_span_image_compl e z⟩⟩)
  invFun p := ⟨∑ j, p.1 j • b (e j) + p.2,
    Z.add_mem (Z.sum_mem fun j _ ↦ Z.smul_mem _ (hZ j)) (Submodule.mem_inf.1 p.2.property).1⟩
  map_add' y z := by
    ext j
    · simp
    · simp [add_smul, Finset.sum_add_distrib]
      abel
  map_smul' r z := by
    ext j <;> simp [mul_smul, Finset.smul_sum, smul_sub]
  left_inv z := by
    ext
    simp
  right_inv p := by
    obtain ⟨c, w, hwZ, hw⟩ := p
    -- a vector off the selected basis vectors has no coordinates along them
    have h0 : ∀ j, b.repr w (e j) = 0 := fun j ↦
      Finsupp.notMem_support_iff.1 fun h ↦ (b.mem_span_image.1 hw) h ⟨j, rfl⟩
    have hc : ∀ j, ∑ j', Finsupp.single (e j') (c j') (e j) = c j := fun j ↦ by
      classical
      simp [Finsupp.single_apply, e.injective.eq_iff]
    ext j <;> simp [h0, hc]

@[simp]
theorem equivPiProdOfMem_apply_fst (z : Z) (j : κ) :
    (b.equivPiProdOfMem e hZ z).1 j = b.repr z (e j) := (rfl)

@[simp]
theorem coe_equivPiProdOfMem_apply_snd (z : Z) :
    ((b.equivPiProdOfMem e hZ z).2 : M) = z - ∑ j, b.repr z (e j) • b (e j) := (rfl)

@[simp]
theorem coe_equivPiProdOfMem_symm_apply (c : κ → R) (w : ↥(Z ⊓ span R (b '' (Set.range e)ᶜ))) :
    ((b.equivPiProdOfMem e hZ).symm (c, w) : M) = ∑ j, c j • b (e j) + w := (rfl)

include hZ in
/-- **The rank of a submodule containing the selected basis vectors.** When the part of `Z` off the
selected basis vectors is finite free, the rank of `Z` is the number of selected vectors plus the
rank of that part. -/
theorem finrank_eq_card_add_finrank_inf [StrongRankCondition R]
    [Module.Free R ↥(Z ⊓ span R (b '' (Set.range e)ᶜ))]
    [Module.Finite R ↥(Z ⊓ span R (b '' (Set.range e)ᶜ))] :
    finrank R Z = Fintype.card κ + finrank R ↥(Z ⊓ span R (b '' (Set.range e)ᶜ)) := by
  rw [(b.equivPiProdOfMem e hZ).finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card]

end Ring

section CommRing

variable {R M ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (b : Basis ι R M) (e : κ ↪ ι) [Fintype κ] {Z : Submodule R M} (hZ : ∀ j, b (e j) ∈ Z)

/-- The classes of the coordinates along `e` modulo the `a j`, and the remainder off the selected
basis vectors. Its kernel is the span of the rescaled vectors `a j • b (e j)`. -/
private noncomputable def quotientMapOfMem (a : κ → R) :
    Z →ₗ[R] (∀ j, R ⧸ Ideal.span ({a j} : Set R)) × ↥(Z ⊓ span R (b '' (Set.range e)ᶜ)) :=
  LinearMap.prodMap (LinearMap.pi fun j ↦ (Ideal.span ({a j} : Set R)).mkQ ∘ₗ LinearMap.proj j)
      LinearMap.id ∘ₗ (b.equivPiProdOfMem e hZ).toLinearMap

private theorem quotientMapOfMem_apply (a : κ → R) (z : Z) :
    b.quotientMapOfMem e hZ a z =
      (fun j ↦ Ideal.Quotient.mk _ (b.repr z (e j)), (b.equivPiProdOfMem e hZ z).2) := by
  ext j <;> simp [quotientMapOfMem, Ideal.Quotient.mk_eq_mk]

private theorem quotientMapOfMem_surjective (a : κ → R) :
    Function.Surjective (b.quotientMapOfMem e hZ a) := by
  rintro ⟨q, w⟩
  choose c hc using fun j ↦ Ideal.Quotient.mk_surjective (q j)
  refine ⟨(b.equivPiProdOfMem e hZ).symm (c, w), ?_⟩
  ext j
  · simp [quotientMapOfMem, ← hc, Ideal.Quotient.mk_eq_mk]
  · simp [quotientMapOfMem]

private theorem ker_quotientMapOfMem (a : κ → R) :
    LinearMap.ker (b.quotientMapOfMem e hZ a) =
      (span R (Set.range fun j ↦ a j • b (e j))).comap Z.subtype := by
  ext z
  rw [LinearMap.mem_ker, quotientMapOfMem_apply, mem_comap, subtype_apply,
    b.mem_span_range_smul_comp_iff e a, ← b.sub_sum_repr_smul_eq_zero_iff e]
  simp [Prod.ext_iff, funext_iff, ← Subtype.coe_inj, Ideal.Quotient.eq_zero_iff_dvd]

/-- **The subquotient by rescaled selected basis vectors.** If a submodule `Z` contains the
selected basis vectors `b (e j)`, then its quotient by the span of the rescaled vectors
`a j • b (e j)` is the product of the cyclic modules `R ⧸ (a j)` and of the part of `Z` off the
selected basis vectors. -/
noncomputable def quotientSpanSMulEquivOfMem (a : κ → R) :
    (Z ⧸ (span R (Set.range fun j ↦ a j • b (e j))).comap Z.subtype) ≃ₗ[R]
      (∀ j, R ⧸ Ideal.span ({a j} : Set R)) × ↥(Z ⊓ span R (b '' (Set.range e)ᶜ)) :=
  (Submodule.quotEquivOfEq _ _ (b.ker_quotientMapOfMem e hZ a).symm).trans
    ((b.quotientMapOfMem e hZ a).quotKerEquivOfSurjective (b.quotientMapOfMem_surjective e hZ a))

/-- The subquotient equivalence sends the class of `z` to the classes of its coordinates along
`e` and to its remainder off the selected basis vectors. -/
@[simp]
theorem quotientSpanSMulEquivOfMem_mk (a : κ → R) (z : Z) :
    b.quotientSpanSMulEquivOfMem e hZ a (Submodule.Quotient.mk z) =
      (fun j ↦ Ideal.Quotient.mk _ (b.repr z (e j)), (b.equivPiProdOfMem e hZ z).2) := by
  simp [quotientSpanSMulEquivOfMem, quotientMapOfMem_apply]

end CommRing

end Module.Basis

namespace LinearMap

variable {R M M' ι ι' κ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ]
  (f : M' →ₗ[R] M) {e : κ ↪ ι} {e' : κ ↪ ι'} {a : κ → R}

/-- **The range of a map with a rectangular diagonal matrix.** If the matrix of `f` in bases `b'`
and `b` has the entry `a j` in row `e j` and column `e' j` and vanishes elsewhere, then the range
of `f` is the span of the rescaled basis vectors `a j • b (e j)`. -/
theorem range_eq_span_range_smul_of_toMatrix_eq [Finite ι] (b' : Basis ι' R M') (b : Basis ι R M)
    (h : LinearMap.toMatrix b' b f = ∑ j, Matrix.single (e j) (e' j) (a j)) :
    range f = span R (Set.range fun j ↦ a j • b (e j)) := by
  have hrepr (l : ι') (i : ι) :
      b.repr (f (b' l)) i = ∑ j, if e j = i ∧ e' j = l then a j else 0 := by
    rw [← LinearMap.toMatrix_apply, h, Matrix.sum_apply]
    simp_rw [Matrix.single_apply]
  -- the columns of the matrix: the selected ones are rescaled basis vectors, the others vanish
  have hsel (j : κ) : f (b' (e' j)) = a j • b (e j) := by
    classical
    refine b.ext_elem fun i ↦ ?_
    simp [hrepr, Finsupp.single_apply, e'.injective.eq_iff, and_comm, ite_and, @eq_comm _ i]
  have hoff (l : ι') (hl : l ∉ Set.range e') : f (b' l) = 0 := by
    refine b.ext_elem fun i ↦ ?_
    rw [hrepr, map_zero, FunLike.coe_zero, Pi.zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.2 fun h ↦ absurd ⟨j, h.2⟩ hl
  rw [LinearMap.range_eq_map, ← b'.span_eq, Submodule.map_span, ← Set.range_comp,
    span_range_eq_span_range_comp_of_eq_zero (w := f ∘ b') e' hoff]
  simp only [Function.comp_def, hsel]

/-- **The range of a map whose matrix is equivalent to a rectangular diagonal matrix.** If
`L * A * Q` is the rectangular diagonal matrix with the entry `a j` in row `e j` and column `e' j`,
where `A` is the matrix of `f` in bases `b'` and `b` and `L`, `Q` have unit determinant, then in the
basis `c` of `M` with `c.toMatrix b = L` the range of `f` is the span of the rescaled vectors
`a j • c (e j)`. -/
theorem exists_basis_range_eq_span_range_smul_of_mul_toMatrix_mul_eq [Fintype ι]
    (b' : Basis ι' R M')
    (b : Basis ι R M) {L : Matrix ι ι R} {Q : Matrix ι' ι' R} (hL : IsUnit L.det)
    (hQ : IsUnit Q.det)
    (h : L * LinearMap.toMatrix b' b f * Q = ∑ j, Matrix.single (e j) (e' j) (a j)) :
    ∃ c : Basis ι R M, c.toMatrix b = L ∧
      range f = span R (Set.range fun j ↦ a j • c (e j)) := by
  let c := b.map (Matrix.toLinearEquiv b L⁻¹ (Matrix.isUnit_nonsing_inv_det L hL))
  let c' := b'.map (Matrix.toLinearEquiv b' Q hQ)
  have hbc : b.toMatrix c = L⁻¹ := by
    ext i p
    simp [c, Basis.toMatrix_apply, Matrix.toLin_self, Finsupp.single_apply]
  have hcb : c.toMatrix b = L := by
    rw [← Matrix.mul_nonsing_inv_cancel_left (A := L) (c.toMatrix b) hL, ← hbc,
      b.toMatrix_mul_toMatrix_flip, Matrix.mul_one]
  have hbc' : b'.toMatrix c' = Q := by
    ext l m
    simp [c', Basis.toMatrix_apply, Matrix.toLin_self, Finsupp.single_apply]
  refine ⟨c, hcb, f.range_eq_span_range_smul_of_toMatrix_eq (e' := e') c' c ?_⟩
  rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix c' b' c b, hcb, hbc', h]

end LinearMap

namespace Module.Basis.SmithNormalForm

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {N : Submodule R M} {n : ℕ}

/-- A submodule in Smith normal form is the span of the rescaled selected basis vectors
`a j • bM (f j)`. -/
theorem eq_span_range_smul (snf : Basis.SmithNormalForm N ι n) :
    N = span R (Set.range fun j ↦ snf.a j • snf.bM (snf.f j)) :=
  N.eq_span_of_diagonal_basis (fun j ↦ snf.bM (snf.f j)) snf.bN snf.snf

/-- The diagonal coefficients of a Smith normal form over a nontrivial ring are nonzero, since the
basis vectors `a j • bM (f j)` of `N` are. -/
theorem a_ne_zero [Nontrivial R] (snf : Basis.SmithNormalForm N ι n) (j : Fin n) :
    snf.a j ≠ 0 := by
  intro h
  apply snf.bN.ne_zero j
  rw [← Subtype.coe_inj, snf.snf, h, zero_smul, ZeroMemClass.coe_zero]

/-- **Smith projections preserve the submodule.** The projection of a vector of `N` onto a line
`R ∙ bM i` of a Smith normal form basis, along the other basis vectors, lies in `N` again. -/
theorem repr_smul_mem (snf : Basis.SmithNormalForm N ι n) {x : M} (hx : x ∈ N) (i : ι) :
    snf.bM.repr x i • snf.bM i ∈ N := by
  classical
  have hφ (y : M) : snf.bM.repr y i • snf.bM i = (snf.bM.coord i).smulRight (snf.bM i) y := by
    simp
  obtain ⟨c, rfl⟩ := snf.bN.mem_submodule_iff.mp hx
  rw [hφ, map_finsuppSum]
  refine Submodule.finsuppSum_mem _ _ _ _ fun k _ => ?_
  rw [map_smul, ← hφ, snf.snf, map_smul, snf.bM.repr_self]
  refine N.smul_mem _ ?_
  by_cases hk : snf.f k = i
  · subst hk
    simpa [snf.snf] using (snf.bN k).property
  · simp [hk]

/-- Under the identification of `M` with `⊤`, a submodule in Smith normal form corresponds to the
span of the rescaled selected basis vectors, pulled back to `⊤`. -/
private theorem map_topEquiv_symm_eq (snf : Basis.SmithNormalForm N ι n) :
    N.map (topEquiv : (⊤ : Submodule R M) ≃ₗ[R] M).symm.toLinearMap =
      (span R (Set.range fun j ↦ snf.a j • snf.bM (snf.f j))).comap
        (⊤ : Submodule R M).subtype := by
  rw [map_equiv_eq_comap_symm, LinearEquiv.symm_symm, ← snf.eq_span_range_smul]
  exact congrArg (comap · N) (LinearMap.ext fun x ↦ by simp)

/-- **The quotient by a submodule in Smith normal form.** If `N` has a Smith normal form with
diagonal coefficients `a j` along the selected basis vectors `bM (f j)` of `M`, then `M ⧸ N` is
the product of the cyclic modules `R ⧸ (a j)` and of the span of the unselected basis vectors. -/
noncomputable def quotientEquiv (snf : Basis.SmithNormalForm N ι n) :
    (M ⧸ N) ≃ₗ[R] (∀ j, R ⧸ Ideal.span ({snf.a j} : Set R)) ×
      span R (snf.bM '' (Set.range snf.f)ᶜ) :=
  (Quotient.equiv N _ topEquiv.symm snf.map_topEquiv_symm_eq).trans <|
    (snf.bM.quotientSpanSMulEquivOfMem snf.f (Z := ⊤) (fun _ ↦ mem_top) snf.a).trans <|
      (LinearEquiv.refl R _).prodCongr (LinearEquiv.ofEq _ _ (top_inf_eq _))

/-- The finrank of the free component of a Smith quotient over a nontrivial commutative ring
is the natural cardinality of the unselected basis vectors (zero for an infinite ambient basis). -/
theorem finrank_span_compl [Nontrivial R] (snf : Basis.SmithNormalForm N ι n) :
    Module.finrank R (span R (snf.bM '' (Set.range snf.f)ᶜ)) = Nat.card ι - n := by
  classical
  rw [snf.bM.linearIndependent.finrank_span_image,
    Set.ncard_compl _ (Set.finite_range snf.f),
    Set.ncard_range_of_injective snf.f.injective, Nat.card_fin]

/-- The cyclic coordinates of the class of `x` under `quotientEquiv` are the classes of the
coordinates of `x` along the selected basis vectors. -/
@[simp]
theorem quotientEquiv_mk_fst (snf : Basis.SmithNormalForm N ι n) (x : M) (j : Fin n) :
    (snf.quotientEquiv (Submodule.Quotient.mk x)).1 j =
      Ideal.Quotient.mk _ (snf.bM.repr x (snf.f j)) := by
  simp [quotientEquiv]

/-- The free component of the class of `x` under `quotientEquiv` is the remainder of `x` off the
selected basis vectors. -/
@[simp]
theorem coe_quotientEquiv_mk_snd (snf : Basis.SmithNormalForm N ι n) (x : M) :
    ((snf.quotientEquiv (Submodule.Quotient.mk x)).2 : M) =
      x - ∑ j, snf.bM.repr x (snf.f j) • snf.bM (snf.f j) := by
  simp [quotientEquiv]

/-- The inverse of `quotientEquiv` sends the classes of coordinates `c j` and a vector `w` off the
selected basis vectors to the class of `∑ j, c j • bM (f j) + w`. -/
@[simp]
theorem quotientEquiv_symm_apply (snf : Basis.SmithNormalForm N ι n) (c : Fin n → R)
    (w : span R (snf.bM '' (Set.range snf.f)ᶜ)) :
    snf.quotientEquiv.symm (fun j ↦ Ideal.Quotient.mk _ (c j), w) =
      Submodule.Quotient.mk (∑ j, c j • snf.bM (snf.f j) + w) := by
  -- a vector off the selected basis vectors has no coordinates along them
  have h0 : ∀ j, snf.bM.repr w (snf.f j) = 0 := fun j ↦
    Finsupp.notMem_support_iff.1 fun h ↦ (snf.bM.mem_span_image.1 w.property) h ⟨j, rfl⟩
  have hc : ∀ j, snf.bM.repr (∑ j', c j' • snf.bM (snf.f j') + w) (snf.f j) = c j := fun j ↦ by
    classical
    simp [h0, Finsupp.single_apply, snf.f.injective.eq_iff]
  rw [LinearEquiv.symm_apply_eq]
  ext j
  · rw [quotientEquiv_mk_fst, hc]
  · simp_rw [coe_quotientEquiv_mk_snd, hc, add_sub_cancel_left]

/-- A class whose free part under `quotientEquiv` vanishes is the image of its cyclic part. -/
private theorem quotientEquiv_symm_fst_zero_of_snd_eq_zero
    (snf : Basis.SmithNormalForm N ι n) {q : M ⧸ N} (hq : (snf.quotientEquiv q).2 = 0) :
    snf.quotientEquiv.symm ((snf.quotientEquiv q).1, 0) = q := by
  rw [← hq, Prod.mk.eta, LinearEquiv.symm_apply_apply]

/-- The inclusion of the cyclic factors of `quotientEquiv` into `M ⧸ N`. -/
private noncomputable def cyclicInclusion (snf : Basis.SmithNormalForm N ι n) :
    (∀ j, R ⧸ Ideal.span ({snf.a j} : Set R)) →ₗ[R] M ⧸ N :=
  snf.quotientEquiv.symm.toLinearMap ∘ₗ LinearMap.inl R _ _

private theorem injective_cyclicInclusion (snf : Basis.SmithNormalForm N ι n) :
    Function.Injective snf.cyclicInclusion :=
  snf.quotientEquiv.symm.injective.comp LinearMap.inl_injective

/-- Every torsion class of `M ⧸ N` comes from the cyclic factors: its free part is a torsion
element of a submodule of the free module `M`, hence zero. -/
private theorem torsion_le_range_cyclicInclusion (snf : Basis.SmithNormalForm N ι n) :
    torsion R (M ⧸ N) ≤ LinearMap.range snf.cyclicInclusion := by
  have := snf.bM.isTorsionFree
  exact fun q hq ↦ ⟨_, snf.quotientEquiv_symm_fst_zero_of_snd_eq_zero <| LinearMap.torsion_le_ker
    ((LinearMap.snd R _ _) ∘ₗ snf.quotientEquiv.toLinearMap) hq⟩

variable [IsDomain R]

/-- The product of the cyclic modules `R ⧸ (a j)` of a Smith normal form over a domain is a
torsion module. -/
private theorem isTorsion_pi (snf : Basis.SmithNormalForm N ι n) :
    Module.IsTorsion R (∀ j, R ⧸ Ideal.span ({snf.a j} : Set R)) :=
  Module.IsTorsion.pi fun j ↦ Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
    (mem_nonZeroDivisors_of_ne_zero (snf.a_ne_zero j))

/-- **The torsion of the quotient by a submodule in Smith normal form.** Over a domain, if `N` has
a Smith normal form with diagonal coefficients `a j`, then the torsion submodule of `M ⧸ N` is the
product of the cyclic modules `R ⧸ (a j)`: the free part of `quotientEquiv` is torsion-free. -/
noncomputable def torsionQuotientEquiv (snf : Basis.SmithNormalForm N ι n) :
    torsion R (M ⧸ N) ≃ₗ[R] ∀ j, R ⧸ Ideal.span ({snf.a j} : Set R) :=
  ((snf.cyclicInclusion.torsionEquivOfInjective snf.injective_cyclicInclusion
    snf.torsion_le_range_cyclicInclusion).symm.trans
    (LinearEquiv.ofEq _ _ ((isTorsion'_iff_torsion'_eq_top _).mp snf.isTorsion_pi))).trans
    topEquiv

/-- The inverse of `torsionQuotientEquiv` is the inverse of `quotientEquiv` on the cyclic
factors. -/
@[simp]
theorem coe_torsionQuotientEquiv_symm_apply (snf : Basis.SmithNormalForm N ι n)
    (c : ∀ j, R ⧸ Ideal.span ({snf.a j} : Set R)) :
    (snf.torsionQuotientEquiv.symm c : M ⧸ N) = snf.quotientEquiv.symm (c, 0) := by
  simp [torsionQuotientEquiv, cyclicInclusion]

/-- `torsionQuotientEquiv` is the cyclic part of `quotientEquiv`: with `quotientEquiv_mk_fst`, it
sends the class of `x` to the classes of the coordinates of `x` along the selected basis
vectors. -/
@[simp]
theorem torsionQuotientEquiv_apply (snf : Basis.SmithNormalForm N ι n) (q : torsion R (M ⧸ N))
    (j : Fin n) : snf.torsionQuotientEquiv q j = (snf.quotientEquiv q).1 j := by
  obtain ⟨c, rfl⟩ := snf.torsionQuotientEquiv.symm.surjective q
  rw [LinearEquiv.apply_symm_apply, coe_torsionQuotientEquiv_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- A Smith quotient over a domain is torsion-free exactly when all diagonal coefficients
are units. -/
theorem isTorsionFree_quotient_iff (snf : Basis.SmithNormalForm N ι n) :
    IsTorsionFree R (M ⧸ N) ↔ ∀ j, IsUnit (snf.a j) := by
  rw [Submodule.isTorsionFree_iff_torsion_eq_bot, ← Submodule.subsingleton_iff_eq_bot,
    snf.torsionQuotientEquiv.toEquiv.subsingleton_congr]
  simp only [← Ideal.span_singleton_eq_top, ← Ideal.Quotient.subsingleton_iff]
  refine ⟨fun h j ↦ ?_, fun h ↦ inferInstance⟩
  exact (Function.surjective_eval (β := fun i ↦ R ⧸ Ideal.span {snf.a i}) j).subsingleton

/-- When Smith coefficients are powers of a nonunit, the quotient is torsion-free exactly
when all exponents vanish. -/
theorem isTorsionFree_quotient_iff_forall_exponent_eq_zero (snf : Basis.SmithNormalForm N ι n)
    {ϖ : R} (hϖ : ¬ IsUnit ϖ) (a : Fin n → ℕ) (ha : ∀ i, snf.a i = ϖ ^ a i) :
    IsTorsionFree R (M ⧸ N) ↔ ∀ i, a i = 0 := by
  simp only [snf.isTorsionFree_quotient_iff, ha, isUnit_pow_iff_of_not_isUnit hϖ]


/-- **The order of the torsion of a cokernel.** If `N` has a Smith normal form with diagonal
coefficients `a j`, the torsion submodule of `M ⧸ N` has as many elements as `∏ j, R ⧸ (a j)`.
Over `ℤ` this is `∏ j, |a j|`. -/
theorem natCard_torsion_quotient (snf : Basis.SmithNormalForm N ι n) :
    Nat.card (torsion R (M ⧸ N)) = ∏ j, Nat.card (R ⧸ Ideal.span ({snf.a j} : Set R)) := by
  rw [Nat.card_congr snf.torsionQuotientEquiv.toEquiv, Nat.card_pi]

end Module.Basis.SmithNormalForm

namespace Matrix

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- Over a principal ideal domain, for every square matrix `N` there is `U ∈ GL_n(R)` whose
conjugated idempotents `U eᵢᵢ U⁻¹` preserve the column span of `N`: `U eᵢᵢ U⁻¹ N = N Y` for some
`Y` over `R`. -/
theorem exists_forall_exists_mul_eq_mul_single_mul (N : Matrix n n R) :
    ∃ U : GL n R, ∀ i, ∃ Y : Matrix n n R,
      N * Y = (U : Matrix n n R) * single i i 1 * ((U⁻¹ : GL n R) : Matrix n n R) * N := by
  classical
  -- a Smith normal form basis `b` of `Rⁿ` adapted to the column span `L` of `N`
  let L : Submodule R (n → R) := LinearMap.range N.mulVecLin
  obtain ⟨m, snf⟩ := L.smithNormalForm (Pi.basisFun R n)
  set b := snf.bM
  let U : GL n R := ⟨(Pi.basisFun R n).toMatrix b, b.toMatrix (Pi.basisFun R n),
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩
  refine ⟨U, fun i => ?_⟩
  -- `p = U eᵢᵢ U⁻¹` is the projection onto the line `R bᵢ` along the other basis vectors
  set p : Matrix n n R := (U : Matrix n n R) * single i i 1 * ((U⁻¹ : GL n R) : Matrix n n R)
    with hpdef
  have hp (v : n → R) : p *ᵥ v = b.repr v i • b i := by
    have hU (w : n → R) : (U : Matrix n n R) *ᵥ w = ∑ j, w j • b j := by
      ext k
      simp [U, mulVec, dotProduct, Basis.toMatrix_apply, Finset.sum_apply, mul_comm]
    have hU' : ((U⁻¹ : GL n R) : Matrix n n R) *ᵥ v = b.repr v := by
      have := (Pi.basisFun R n).toMatrix_mulVec_repr b v
      rwa [show ⇑((Pi.basisFun R n).repr v) = v from funext fun k => Pi.basisFun_repr ..] at this
    rw [hpdef, ← mulVec_mulVec, ← mulVec_mulVec, hU', hU]
    simp [single_mulVec_eq, Pi.single_apply]
  -- `p` preserves `L`, so `p N = N Y` column by column
  have hpL (j : n) : p *ᵥ (N *ᵥ Pi.single j 1) ∈ L := by
    rw [hp]
    exact snf.repr_smul_mem ⟨_, rfl⟩ i
  choose y hy using fun j => LinearMap.mem_range.1 (hpL j)
  refine ⟨(of y)ᵀ, Matrix.ext fun k j => ?_⟩
  have := congrFun (hy j) k
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_single_one, col_apply] at this
  rw [← this]
  simp only [Matrix.mul_apply, transpose_apply, of_apply, mulVec, dotProduct]

end Matrix
