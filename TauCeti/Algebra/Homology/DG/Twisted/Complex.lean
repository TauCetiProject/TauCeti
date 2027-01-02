/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Cocycle
public import TauCeti.Algebra.Homology.DG.Module.Right.Defs
public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.Algebra.Module.GradedModule.Trivial
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Ring.NegOnePow

/-!
# The twisted complex of a twisting cocycle

Let `m : P → P → A` be a matrix of coefficients in the differential graded algebra `(𝒜, d)`,
indexed by the finite set `P` graded by `ind`, and let `(ℳ, dM)` be a differential graded right
module over `(𝒜, d)`.  The **twisted complex** `ℳ ⊗ ⟨P⟩` has underlying module `P → M`, the direct
sum of one copy of `M` for each generator, and differential

`D (α ⊗ x) = dM α ⊗ x + (-1) ^ |α| Σ_y (α · m x y) ⊗ y`

on a homogeneous elementary tensor `α ⊗ x`, written `Pi.single x α`.  The Koszul sign is carried by
the Koszul twist of parameter one, `(InternalGrading.ofDecomposition ℳ).koszulTwist 1`, which is
`α ↦ (-1) ^ |α| α` on `M`.  The total degree of `α ⊗ x` is `|α| - ind x`, so a generator of index
`k` sits in cohomological degree `-k`.

The differential is defined for any matrix.  It raises the total degree by one when the entries
are homogeneous of degree `ind y - ind x + 1`, and it squares to zero when in addition `m`
satisfies the twisting equation; the one-sidedness of a `TauCeti.TwistingCocycle` plays no role,
and the results for a twisting cocycle are the specializations to its matrix.  The twisted
complex is packaged as a cochain complex of `R`-modules through `TauCeti.gradedCochainComplex`.
Right modules are represented as left modules over `Aᵐᵒᵖ`, so `α · a` is written
`MulOpposite.op a • α`.

## Main definitions

* `TauCeti.twistedTotalGrading`: the grading of `P → M` by total degree, with its decomposition
  of `P → M` for finite `P` (`instDecompositionTwistedTotalGrading`, from
  `iSupIndep_twistedTotalGrading` and `iSup_twistedTotalGrading_eq_top`) and the compatibility of a
  pointwise left action with the degrees (`instGradedSMulTwistedTotalGrading`).
* `TauCeti.twistedDifferential`: the differential `D` of the twisted complex of a matrix.
* `TauCeti.twistedCochainComplex`: the twisted complex as a cochain complex of `R`-modules.
* `TauCeti.TwistingCocycle.twistedCochainComplex`: the same for a twisting cocycle.
* `TauCeti.twistedCochainComplexIsoOfLinearEquiv`: a linear equivalence `(P → M) ≃ N` carrying the
  twisted differential to an endomorphism `D` of `N`, and the total degrees to a grading of `N`,
  identifies the twisted complex with the complex of `D`; `D` then squares to zero
  (`TauCeti.apply_apply_eq_zero_of_equiv_twistedDifferential`), and the identification is natural
  (`TauCeti.twistedCochainComplexIsoOfLinearEquiv_hom_naturality`).
* `TauCeti.TwistingCocycle.twistedCochainComplexCoeff`: the coefficient of a generator in a chain
  of the twisted complex of a twisting cocycle.
* `TauCeti.TwistingCocycle.twistedCochainComplexGenerator`: the generator `x` of the twisted
  complex `R ⊗ ⟨P⟩` of a twisting cocycle over the ground ring, with coefficients in the ground
  ring.

## Main results

* `TauCeti.twistedDifferential_single`: the formula on a homogeneous elementary tensor.
* `TauCeti.twistedDifferential_trivialGrading_apply`: for coefficients concentrated in degree `0`,
  `(D f) y = dM (f y) + Σ_x op (m x y) • f x`.
* `TauCeti.twistedDifferential_trivialGrading_zero_apply`: with coefficients in the algebra itself,
  in degree `0` and with zero differential, `(D v) y = Σ_x v x * m x y`; it squares to zero when
  `m` does (`TauCeti.twistedDifferential_twistedDifferential_trivialGrading_zero`), it is carried
  along a ring homomorphism and a relabelling of the generators
  (`TauCeti.twistedDifferential_trivialGrading_zero_comp_comp_symm`), and
  `TauCeti.twistedDifferential_trivialGrading_single_one_of_forall_le`: a generator of minimal
  index is a cycle when `m` has entries only from a generator to one of index one less.
* `TauCeti.koszulTwist_twistedTotalGrading_trivialGrading_apply`: for coefficients concentrated in
  degree `0`, the Koszul twist of the total grading is the sign `(-1) ^ ind x` on the
  `x`-component.
* `TauCeti.twistedDifferential_mem_twistedTotalGrading`: `D` raises the total degree by one, and
  `TauCeti.isHomogeneous_twistedDifferential_trivialGrading` for a matrix over a trivially graded
  algebra, with entries only from a generator to one of index one less.
* `TauCeti.twistedDifferential_sq_zero`: `D ∘ D = 0` under the twisting equation, and
  `TauCeti.TwistingCocycle.twistedDifferential_sq_zero` for a twisting cocycle.
* `TauCeti.twistedCochainComplex_d_eq_zero_iff`,
  `TauCeti.mem_range_twistedCochainComplex_d_of_twistedDifferential_eq`: the cocycles and the
  boundaries of the twisted complex, read on vectors `P → M`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3.
-/

public section

open CategoryTheory DirectSum MulOpposite

namespace TauCeti

universe uR uA uM uP

section TotalGrading

variable {R : Type uR} {M : Type uM} [Semiring R] [AddCommMonoid M] [Module R M]
  {P : Type uP} {ind : P → ℤ}

/-- The twisted complex `ℳ ⊗ ⟨P⟩`, identified with `P → M`, is graded in total degree `n` by
`f x ∈ ℳ (n + ind x)`: the generator `x` sits in cohomological degree `-ind x`. -/
def twistedTotalGrading (ℳ : ℤ → Submodule R M) (ind : P → ℤ) (n : ℤ) : Submodule R (P → M) :=
  Submodule.pi Set.univ fun x ↦ ℳ (n + ind x)

@[simp]
theorem mem_twistedTotalGrading_iff {ℳ : ℤ → Submodule R M} {n : ℤ} {f : P → M} :
    f ∈ twistedTotalGrading ℳ ind n ↔ ∀ x, f x ∈ ℳ (n + ind x) := by
  rw [twistedTotalGrading, Submodule.mem_pi]
  simp only [Set.mem_univ, true_implies]

/-- Moving the grading of the generators by a constant `c` moves the total grading by `c`. -/
theorem twistedTotalGrading_eq_of_add {ℳ : ℤ → Submodule R M} {ind' : P → ℤ} {c : ℤ}
    (hc : ∀ x, ind' x = ind x + c) (n : ℤ) :
    twistedTotalGrading ℳ ind' n = twistedTotalGrading ℳ ind (n + c) := by
  ext f
  simp only [mem_twistedTotalGrading_iff, hc, add_assoc, add_comm c]

/-- Restriction from `P` to a set `S` of generators preserves the total degree. -/
theorem domRestrict_mem_twistedTotalGrading {ℳ : ℤ → Submodule R M} {n : ℤ} (S : Set P)
    {f : P → M} (hf : f ∈ twistedTotalGrading ℳ ind n) :
    S.domRestrict f ∈ twistedTotalGrading ℳ (fun x : S ↦ ind x) n :=
  mem_twistedTotalGrading_iff.mpr fun x ↦ mem_twistedTotalGrading_iff.mp hf x

/-- A family of total degree `n` on a set `S` of generators, extended by zero, has total
degree `n`. -/
theorem extendByZero_mem_twistedTotalGrading {ℳ : ℤ → Submodule R M} {n : ℤ} {S : Set P}
    {f : S → M} (hf : f ∈ twistedTotalGrading ℳ (fun x : S ↦ ind x) n) :
    Function.ExtendByZero.linearMap R M (Subtype.val : S → P) f ∈ twistedTotalGrading ℳ ind n :=
  mem_twistedTotalGrading_iff.2 fun x ↦ by
    by_cases hx : x ∈ S
    · rw [Function.ExtendByZero.linearMap_apply, Subtype.val_injective.extend_apply f 0 ⟨x, hx⟩]
      exact mem_twistedTotalGrading_iff.1 hf ⟨x, hx⟩
    · rw [Function.ExtendByZero.linearMap_apply,
        Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)]
      exact zero_mem _

/-- The generator `x`, with unit coefficient, has total degree `-ind x`. -/
theorem single_one_mem_twistedTotalGrading [DecidableEq P] [One M] {ℳ : ℤ → Submodule R M}
    [SetLike.GradedOne ℳ] (x : P) :
    Pi.single x (1 : M) ∈ twistedTotalGrading ℳ ind (-ind x) := by
  refine mem_twistedTotalGrading_iff.2 fun y ↦ ?_
  rcases eq_or_ne y x with rfl | hy
  · rw [Pi.single_eq_same, neg_add_cancel]
    exact SetLike.one_mem_graded ℳ
  · rw [Pi.single_eq_of_ne hy]
    exact zero_mem _

section GradedSMul

variable {A : Type uA} [AddCommMonoid A] [Module R A] [SMul A M]
  {𝒜 : ℤ → Submodule R A} {ℳ : ℤ → Submodule R M}

/-- The pointwise left action on `P → M` adds degrees in the total grading, as soon as the action
on `M` does. -/
instance instGradedSMulTwistedTotalGrading [SetLike.GradedSMul 𝒜 ℳ] :
    SetLike.GradedSMul 𝒜 (twistedTotalGrading ℳ ind) where
  smul_mem := by
    intro i n a f ha hf
    rw [mem_twistedTotalGrading_iff] at hf ⊢
    intro x
    have := SetLike.GradedSMul.smul_mem ha (hf x)
    simpa only [vadd_eq_add, add_assoc, Pi.smul_apply] using this

end GradedSMul

section Decomposition

variable (ℳ : ℤ → Submodule R M) [DirectSum.Decomposition ℳ]

/-- The pieces of the total grading are independent. -/
theorem iSupIndep_twistedTotalGrading : iSupIndep (twistedTotalGrading ℳ ind) := by
  rw [iSupIndep_def]
  intro n
  rw [Submodule.disjoint_def]
  intro f hf hf'
  have hle : (⨆ (k) (_ : k ≠ n), twistedTotalGrading ℳ ind k) ≤
      Submodule.pi Set.univ fun x ↦ ⨆ (j) (_ : j ≠ n + ind x), ℳ j := by
    refine iSup₂_le fun k hk g hg ↦ ?_
    rw [mem_twistedTotalGrading_iff] at hg
    rw [Submodule.mem_pi]
    intro x _
    exact Submodule.mem_iSup_of_mem (k + ind x)
      (Submodule.mem_iSup_of_mem (fun h ↦ hk (add_right_cancel h)) (hg x))
  have hind := (DirectSum.Decomposition.isInternal ℳ).submodule_iSupIndep
  rw [iSupIndep_def] at hind
  rw [mem_twistedTotalGrading_iff] at hf
  funext x
  exact Submodule.disjoint_def.mp (hind (n + ind x)) (f x) (hf x)
    (Submodule.mem_pi.mp (hle hf') x (Set.mem_univ x))

variable [Finite P]

/-- The pieces of the total grading span `P → M` when `P` is finite. -/
theorem iSup_twistedTotalGrading_eq_top : (⨆ n, twistedTotalGrading ℳ ind n) = ⊤ := by
  classical
  let _ := Fintype.ofFinite P
  rw [eq_top_iff]
  intro f _
  rw [← Finset.univ_sum_single f]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  have hsum : (Pi.single x (f x) : P → M) =
      ∑ q ∈ (decompose ℳ (f x)).support, (Pi.single x (decompose ℳ (f x) q : M) : P → M) := by
    rw [← LinearMap.coe_single R (fun _ : P ↦ M), ← map_sum, DirectSum.sum_support_decompose]
  rw [hsum]
  refine Submodule.sum_mem _ fun q _ ↦ Submodule.mem_iSup_of_mem (q - ind x) ?_
  rw [mem_twistedTotalGrading_iff]
  intro y
  by_cases hy : y = x
  · subst hy
    rw [Pi.single_eq_same, sub_add_cancel]
    exact SetLike.coe_mem _
  · rw [Pi.single_eq_of_ne hy]
    exact zero_mem _

end Decomposition

end TotalGrading

section TotalGradingDecomposition

variable {R : Type uR} {M : Type uM} [Ring R] [AddCommGroup M] [Module R M]
  {P : Type uP} [Finite P] {ind : P → ℤ} (ℳ : ℤ → Submodule R M) [DirectSum.Decomposition ℳ]

/-- The total grading is an internal direct sum decomposition of `P → M` for finite `P`.  Over a
semiring, independence and spanning do not give an internal direct sum (see
`DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top`), so the instance is stated over a
ring. -/
noncomputable instance instDecompositionTwistedTotalGrading :
    DirectSum.Decomposition (twistedTotalGrading ℳ ind) :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_twistedTotalGrading ℳ) (iSup_twistedTotalGrading_eq_top ℳ)).chooseDecomposition

end TotalGradingDecomposition

section Differential

variable {R : Type uR} {A : Type uA} {M : Type uM} [CommRing R] [Semiring A]
  {P : Type uP} [Fintype P]

section AddCommMonoid

variable [AddCommMonoid M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]

/-- The twisted differential on `ℳ ⊗ ⟨P⟩`, identified with `P → M`, of a matrix `m`.  Its
`y`-component is `(D f) y = dM (f y) + Σ_x op (m x y) • ε (f x)`, where `ε` is the Koszul twist of
parameter one; on a homogeneous elementary tensor this is
`D (α ⊗ x) = dM α ⊗ x + (-1) ^ |α| Σ_y (α · m x y) ⊗ y` (`twistedDifferential_single`).  The right
`A`-action on `M` and its commutation with the `R`-scalars are parameters of the definition: the
map depends on the action, and `R`-linearity needs the commutation. -/
noncomputable def twistedDifferential (m : P → P → A) (ℳ : ℤ → Submodule R M)
    [DirectSum.Decomposition ℳ] (dM : M →ₗ[R] M) : (P → M) →ₗ[R] (P → M) where
  toFun f y :=
    dM (f y) + ∑ x, op (m x y) • (InternalGrading.ofDecomposition ℳ).koszulTwist 1 (f x)
  map_add' f g := by
    funext y
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' r f := by
    funext y
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add, Finset.smul_sum, smul_comm r]

variable (m : P → P → A) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ] (dM : M →ₗ[R] M)

@[simp]
theorem twistedDifferential_apply (f : P → M) (y : P) :
    twistedDifferential m ℳ dM f y =
      dM (f y) + ∑ x, op (m x y) • (InternalGrading.ofDecomposition ℳ).koszulTwist 1 (f x) :=
  (rfl)

end AddCommMonoid

variable [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  (m : P → P → A) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ] (dM : M →ₗ[R] M)

/-- The Koszul twist of parameter one acts on a homogeneous element of degree `q` by the sign
`(-1) ^ q`. -/
theorem koszulTwist_one_eq_negOnePow_smul {q : ℤ} {α : M} (hα : α ∈ ℳ q) :
    (InternalGrading.ofDecomposition ℳ).koszulTwist 1 α = q.negOnePow • α := by
  have hα' : α ∈ (InternalGrading.ofDecomposition ℳ).piece q := by
    rwa [InternalGrading.ofDecomposition_piece]
  rw [InternalGrading.koszulTwist_one_apply_of_mem _ hα',
    negOnePow_smul_eq_negOnePowCast_smul (R := R), negOnePowCast_eq_intCast]

/-- Evaluation on a homogeneous elementary tensor `α ⊗ x`, with `α` of degree `q`. -/
theorem twistedDifferential_single [DecidableEq P] (x : P) {q : ℤ} {α : M} (hα : α ∈ ℳ q) :
    twistedDifferential m ℳ dM (Pi.single x α) =
      Pi.single x (dM α) + ∑ y, Pi.single y (q.negOnePow • (op (m x y) • α)) := by
  have hε := koszulTwist_one_eq_negOnePow_smul (R := R) hα
  funext y'
  simp only [twistedDifferential_apply, Pi.add_apply, Finset.sum_apply, Pi.single_apply]
  rw [Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [hx']) (by simp)]
  simp only [ite_true, hε, smul_comm (op (m x y')) q.negOnePow]
  split_ifs with hxy <;> simp [hxy]

/-- The `z`-component of the twisted differential of a homogeneous elementary tensor `α ⊗ x`. -/
theorem twistedDifferential_single_apply [DecidableEq P] (x z : P) {q : ℤ} {α : M}
    (hα : α ∈ ℳ q) :
    twistedDifferential m ℳ dM (Pi.single x α) z =
      (Pi.single x (dM α) : P → M) z + q.negOnePow • (op (m x z) • α) := by
  rw [twistedDifferential_single m dM x hα, Pi.add_apply, Finset.sum_apply]
  simp [Pi.single_apply]

/-- **Coefficients in degree zero.** For coefficients concentrated in degree `0`, the Koszul twist
is the identity, and the twisted differential is `(D f) y = dM (f y) + Σ_x op (m x y) • f x`. -/
theorem twistedDifferential_trivialGrading_apply (f : P → M) (y : P) :
    twistedDifferential m (trivialGrading R M) dM f y = dM (f y) + ∑ x, op (m x y) • f x := by
  simp [twistedDifferential_apply]

/-- **The Koszul sign of the total grading for coefficients in degree zero.** For coefficients
concentrated in degree `0`, the generator `x` has total degree `-ind x`, so the Koszul twist of
parameter one of the total grading multiplies the `x`-component by `(-1) ^ ind x`. -/
@[simp]
theorem koszulTwist_twistedTotalGrading_trivialGrading_apply {P : Type uP} [Finite P]
    {ind : P → ℤ} (f : P → M) (x : P) :
    (InternalGrading.ofDecomposition (twistedTotalGrading (trivialGrading R M) ind)).koszulTwist 1
      f x = (ind x).negOnePow • f x := by
  classical
  have := Fintype.ofFinite P
  have hmem : ∀ y, (Pi.single y (f y) : P → M) ∈
      twistedTotalGrading (trivialGrading R M) ind (-ind y) := fun y ↦ by
    rw [mem_twistedTotalGrading_iff]
    intro x
    by_cases hx : x = y
    · subst hx
      simp
    · simp [hx]
  conv_lhs => rw [← Finset.univ_sum_single f]
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single x (fun y _ hy ↦ ?_) (by simp)]
  · rw [koszulTwist_one_eq_negOnePow_smul (R := R) (hmem x), Int.negOnePow_neg]
    simp
  · rw [koszulTwist_one_eq_negOnePow_smul (R := R) (hmem y)]
    simp [Ne.symm hy]

end Differential

section AlgebraCoefficients

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A] {P : Type uP} [Fintype P]

/-- With coefficients in the algebra `A` itself, concentrated in degree `0` and with zero
differential, the twisted differential of a matrix `m` is right multiplication by it,
`(D v) y = Σ_x v x * m x y`. -/
theorem twistedDifferential_trivialGrading_zero_apply (m : P → P → A) (v : P → A) (y : P) :
    twistedDifferential m (trivialGrading R A) (0 : A →ₗ[R] A) v y = ∑ x, v x * m x y := by
  simp

/-- With coefficients in the algebra itself, in degree `0` and with zero differential, the
twisted differential of a matrix which squares to zero squares to zero. -/
theorem twistedDifferential_twistedDifferential_trivialGrading_zero {m : P → P → A}
    (hsq : ∀ x y, ∑ z, m x z * m z y = 0) (v : P → A) :
    twistedDifferential m (trivialGrading R A) (0 : A →ₗ[R] A)
      (twistedDifferential m (trivialGrading R A) (0 : A →ₗ[R] A) v) = 0 := by
  funext y
  simp only [twistedDifferential_trivialGrading_zero_apply, Finset.sum_mul, mul_assoc,
    Pi.zero_apply]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hsq]

/-- With coefficients in the algebra itself, in degree `0` and with zero differential, the twisted
differential is carried along a ring homomorphism `φ : A →+* B` and a bijection `e : P ≃ Q` of the
generators, when the matrix `n` over `B` is the image of `m` under `φ`, read through `e`. -/
theorem twistedDifferential_trivialGrading_zero_comp_comp_symm {B : Type*} [Ring B] [Algebra R B]
    {Q : Type*} [Fintype Q] (φ : A →+* B) (e : P ≃ Q) {m : P → P → A} {n : Q → Q → B}
    (hmn : ∀ x y, φ (m x y) = n (e x) (e y)) (v : P → A) :
    twistedDifferential n (trivialGrading R B) (0 : B →ₗ[R] B) (φ ∘ v ∘ e.symm) =
      φ ∘ twistedDifferential m (trivialGrading R A) (0 : A →ₗ[R] A) v ∘ e.symm := by
  funext y
  simp only [Function.comp_apply, twistedDifferential_trivialGrading_zero_apply, map_sum, map_mul,
    hmn, Equiv.apply_symm_apply]
  rw [← e.sum_comp]
  simp

end AlgebraCoefficients

section Homogeneity

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M]
  {P : Type uP} {ind : P → ℤ}
  [Fintype P] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  (m : P → P → A) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ] (dM : M →ₗ[R] M)
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]

/-- The twisted differential of a matrix with homogeneous entries of degree `ind y - ind x + 1`
raises the total degree by one, for any homogeneous `dM` of degree one. -/
theorem twistedDifferential_mem_twistedTotalGrading
    (hm : ∀ x y, m x y ∈ 𝒜 (ind y - ind x + 1)) (hdM : LinearMap.IsHomogeneous dM ℳ ℳ 1)
    {n : ℤ} {f : P → M} (hf : f ∈ twistedTotalGrading ℳ ind n) :
    twistedDifferential m ℳ dM f ∈ twistedTotalGrading ℳ ind (n + 1) := by
  rw [mem_twistedTotalGrading_iff] at hf ⊢
  intro y
  rw [twistedDifferential_apply]
  refine add_mem ?_ (Submodule.sum_mem _ fun x _ ↦ ?_)
  · have := hdM.map_mem (hf y)
    convert this using 2
    ring
  · -- The Koszul twist of parameter one preserves the degree: it acts by a sign.
    have hfx : f x ∈ (InternalGrading.ofDecomposition ℳ).piece (n + ind x) := by
      rw [InternalGrading.ofDecomposition_piece]
      exact hf x
    have hα : (InternalGrading.ofDecomposition ℳ).koszulTwist 1 (f x) ∈ ℳ (n + ind x) := by
      have := InternalGrading.koszulTwist_mem_piece _ hfx 1
      rwa [InternalGrading.ofDecomposition_piece] at this
    have := op_smul_mem_of_mem_graded (hm x y) hα
    convert this using 2
    ring

end Homogeneity

section TrivialGrading

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {P : Type uP} [Fintype P] {ind : P → ℤ}

/-- With coefficients in `A` itself, trivially graded and with zero differential, the generator
`q` of minimal index is a cycle of the twisted differential of a matrix with entries only from a
generator to one of index one less. -/
theorem twistedDifferential_trivialGrading_single_one_of_forall_le [DecidableEq P]
    {m : P → P → A} (hm : ∀ x y, ind y + 1 ≠ ind x → m x y = 0) {q : P}
    (hq : ∀ x, ind q ≤ ind x) :
    twistedDifferential m (trivialGrading R A) 0 (Pi.single q 1) = 0 := by
  funext y
  simp only [twistedDifferential_trivialGrading_zero_apply, Pi.single_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply]
  exact hm q y fun h ↦ by have := hq y; omega

/-- With coefficients in `A` itself, trivially graded and with zero differential, the twisted
differential of a matrix with entries only from a generator to one of index one less raises the
total degree by one. -/
theorem isHomogeneous_twistedDifferential_trivialGrading {m : P → P → A}
    (hm : ∀ x y, ind y + 1 ≠ ind x → m x y = 0) :
    LinearMap.IsHomogeneous (twistedDifferential m (trivialGrading R A) 0)
      (InternalGrading.ofDecomposition (twistedTotalGrading (trivialGrading R A) ind)).piece
      (InternalGrading.ofDecomposition (twistedTotalGrading (trivialGrading R A) ind)).piece 1 := by
  rw [LinearMap.isHomogeneous_def]
  intro n v hv
  rw [InternalGrading.ofDecomposition_piece] at hv ⊢
  refine twistedDifferential_mem_twistedTotalGrading (𝒜 := trivialGrading R A) m 0
    (fun x y ↦ ?_) (LinearMap.isHomogeneous_zero _ _ _) hv
  rw [mem_trivialGrading_iff]
  by_cases hxy : ind y + 1 = ind x
  · exact Or.inl (by omega)
  · exact Or.inr (hm x y hxy)

end TrivialGrading

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A]
  {P : Type uP} {ind : P → ℤ} [Fintype P]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}

section SqZero

variable [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [SMulCommClass R Aᵐᵒᵖ M] (m : P → P → A) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  (dM : M →ₗ[R] M) [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]

/-- The twisted differential of a matrix with homogeneous entries which satisfies the twisting
equation squares to zero, when `(ℳ, dM)` is a differential graded right module over `(𝒜, d)`. -/
theorem twistedDifferential_sq_zero (hm : ∀ x y, m x y ∈ 𝒜 (ind y - ind x + 1))
    (htw : ∀ x y, d (m x y) = ∑ z, (ind x - ind z).negOnePow • (m x z * m z y))
    (hM : IsDGRightModule h ℳ dM) (f : P → M) :
    twistedDifferential m ℳ dM (twistedDifferential m ℳ dM f) = 0 := by
  classical
  -- Reduce to a homogeneous elementary tensor `α ⊗ x`.
  suffices key : ∀ (x : P) {q : ℤ} {α : M}, α ∈ ℳ q →
      twistedDifferential m ℳ dM (twistedDifferential m ℳ dM (Pi.single x α)) = 0 by
    have hlin : twistedDifferential m ℳ dM ∘ₗ twistedDifferential m ℳ dM = 0 :=
      LinearMap.pi_ext_of_decomposition ℳ fun x q α hα ↦ key x hα
    simpa using LinearMap.congr_fun hlin f
  intro x q α hα
  funext z
  -- The `z`-component of `D (D (α ⊗ x))`, through `twistedDifferential_single_apply` twice.
  have hβ : ∀ y, q.negOnePow • (op (m x y) • α) ∈ ℳ (q + (ind y - ind x + 1)) := fun y ↦
    Submodule.smul_of_tower_mem _ _ (op_smul_mem_of_mem_graded (hm x y) hα)
  rw [twistedDifferential_single m dM x hα, map_add, map_sum, Pi.add_apply, Finset.sum_apply,
    twistedDifferential_single_apply m dM x z (hM.isHomogeneous.map_mem hα), hM.sq_zero,
    Pi.single_zero, Pi.zero_apply, zero_add]
  simp only [fun y ↦ twistedDifferential_single_apply m dM y z (hβ y), Finset.sum_add_distrib,
    Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- The two terms in `dM α` cancel by the Leibniz rule.
  rw [LinearMap.map_smul_of_tower, hM.leibniz hα (m x z), smul_add, smul_smul,
    Int.units_mul_self, one_smul, Int.negOnePow_succ, Units.neg_smul,
    add_assoc (q.negOnePow • (op (m x z) • dM α)), neg_add_cancel_left]
  -- What remains is the twisting equation for `m x z`, acting on `α`.
  rw [htw x z, Finset.op_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [op_smul, smul_assoc, negOnePow_smul_op_smul_negOnePow_smul_op_smul
    (n := ind y - ind x + 1) (m := ind x - ind y) ⟨0, by ring⟩, add_neg_cancel]

variable {m dM} (hm : ∀ x y, m x y ∈ 𝒜 (ind y - ind x + 1))
  (htw : ∀ x y, d (m x y) = ∑ z, (ind x - ind z).negOnePow • (m x z * m z y))
  (hM : IsDGRightModule h ℳ dM)

/-- The twisted complex `ℳ ⊗ ⟨P⟩` of a matrix with homogeneous entries which satisfies the
twisting equation, as a cochain complex of `R`-modules: the degree-`n` term is
`twistedTotalGrading ℳ ind n` and the differential is the restriction of `twistedDifferential`. -/
noncomputable def twistedCochainComplex : CochainComplex (ModuleCat.{max uP uM} R) ℤ :=
  gradedCochainComplex (twistedTotalGrading ℳ ind) (twistedDifferential m ℳ dM)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hf ↦
      twistedDifferential_mem_twistedTotalGrading m dM hm hM.isHomogeneous hf)
    fun _ f ↦ twistedDifferential_sq_zero m dM hm htw hM f

@[simp]
theorem twistedCochainComplex_X (n : ℤ) :
    (twistedCochainComplex hm htw hM).X n = ModuleCat.of R (twistedTotalGrading ℳ ind n) := by
  rw [twistedCochainComplex]
  exact gradedCochainComplex_X n

/-- The degree-`n` term of the twisted complex is the total-degree-`n` submodule of `P → M`, as a
linear equivalence. -/
noncomputable def twistedCochainComplexXEquiv (n : ℤ) :
    (twistedCochainComplex hm htw hM).X n ≃ₗ[R] twistedTotalGrading ℳ ind n :=
  gradedCochainComplexXEquiv (ℳ := twistedTotalGrading ℳ ind) (dM := twistedDifferential m ℳ dM) n

/-- Under `twistedCochainComplexXEquiv`, the differential of the twisted complex is the twisted
differential. -/
theorem twistedCochainComplexXEquiv_d (n : ℤ) (f : (twistedCochainComplex hm htw hM).X n) :
    (twistedCochainComplexXEquiv hm htw hM (n + 1)
        (((twistedCochainComplex hm htw hM).d n (n + 1)).hom f) : P → M) =
      twistedDifferential m ℳ dM (twistedCochainComplexXEquiv hm htw hM n f) := by
  unfold twistedCochainComplexXEquiv
  exact gradedCochainComplexXEquiv_d n f

/-- Under `twistedCochainComplexXEquiv`, the differential of the twisted complex between any two
consecutive degrees is the twisted differential. -/
theorem twistedCochainComplexXEquiv_d_of_add_one_eq {n n' : ℤ} (hn : n + 1 = n')
    (f : (twistedCochainComplex hm htw hM).X n) :
    (twistedCochainComplexXEquiv hm htw hM n'
        (((twistedCochainComplex hm htw hM).d n n').hom f) : P → M) =
      twistedDifferential m ℳ dM (twistedCochainComplexXEquiv hm htw hM n f) := by
  unfold twistedCochainComplexXEquiv
  exact gradedCochainComplexXEquiv_d_of_add_one_eq hn f

/-- Under `twistedCochainComplexXEquiv`, the identification `XIsoOfEq` of two equal degrees of the
twisted complex is the identity of the underlying families. -/
@[simp]
theorem twistedCochainComplexXEquiv_XIsoOfEq_hom_apply {n n' : ℤ} (hn : n = n')
    (f : (twistedCochainComplex hm htw hM).X n) :
    (twistedCochainComplexXEquiv hm htw hM n'
        (((twistedCochainComplex hm htw hM).XIsoOfEq hn).hom.hom f) : P → M) =
      twistedCochainComplexXEquiv hm htw hM n f := by
  subst hn
  rfl

/-- Under `twistedCochainComplexXEquiv`, `f` is a cocycle of the twisted complex exactly when its
twisted differential vanishes. -/
theorem twistedCochainComplex_d_eq_zero_iff {n n' : ℤ} (hn : n + 1 = n')
    (f : (twistedCochainComplex hm htw hM).X n) :
    ((twistedCochainComplex hm htw hM).d n n').hom f = 0 ↔
      twistedDifferential m ℳ dM (twistedCochainComplexXEquiv hm htw hM n f) = 0 :=
  gradedCochainComplex_d_eq_zero_iff hn f

/-- A term `f` of the twisted complex is a boundary as soon as its vector is the twisted
differential of some vector `v`, homogeneous or not: the component of `v` of the right total
degree is then a preimage. -/
theorem mem_range_twistedCochainComplex_d_of_twistedDifferential_eq {n n' : ℤ}
    (hn : n + 1 = n') (f : (twistedCochainComplex hm htw hM).X n') {v : P → M}
    (hv : twistedDifferential m ℳ dM v = twistedCochainComplexXEquiv hm htw hM n' f) :
    f ∈ LinearMap.range ((twistedCochainComplex hm htw hM).d n n').hom :=
  mem_range_gradedCochainComplex_d_of_eq hn f hv

section IsoOfEquiv

variable {N : Type (max uP uM)} [AddCommGroup N] [Module R N] {G : ℤ → Submodule R N}
  {D : N →ₗ[R] N} {hdeg : LinearMap.IsHomogeneous D G G 1} {hsq : ∀ n (c : G n), D (D c) = 0}
  (Φ : (P → M) ≃ₗ[R] N) (he : ∀ g, Φ (twistedDifferential m ℳ dM g) = D (Φ g))
  (hG : ∀ n, (twistedTotalGrading ℳ ind n).map (Φ : (P → M) →ₗ[R] N) = G n)

include hm htw hM he in
/-- An endomorphism `D` identified with the twisted differential by a linear equivalence squares to
zero. -/
theorem apply_apply_eq_zero_of_equiv_twistedDifferential (c : N) : D (D c) = 0 := by
  obtain ⟨g, rfl⟩ := Φ.surjective c
  rw [← he, ← he, twistedDifferential_sq_zero m dM hm htw hM, map_zero]

/-- **Twisted complexes along linear equivalences.** If a linear equivalence `Φ : (P → M) ≃ N`
carries the twisted differential to the endomorphism `D` of `N`, and the functions of each total
degree `n` onto the submodule `G n`, then it gives an isomorphism from the twisted complex to the
complex of `D` graded by `G`. -/
noncomputable def twistedCochainComplexIsoOfLinearEquiv :
    twistedCochainComplex hm htw hM ≅ gradedCochainComplex G D hdeg hsq :=
  -- The twisted complex is by definition the graded complex of the twisted differential.
  gradedCochainComplexIsoOfEquiv Φ
    (LinearMap.isHomogeneous_def.2 fun n _ hg ↦ by
      rw [add_zero, ← hG]
      exact Submodule.mem_map_of_mem hg)
    (LinearMap.isHomogeneous_def.2 fun n _ hc ↦ by
      rw [add_zero, LinearEquiv.coe_toLinearMap, ← Submodule.mem_map_equiv, hG]
      exact hc)
    fun _ g ↦ (he g).symm

/-- On the chains of degree `n`, the isomorphism `twistedCochainComplexIsoOfLinearEquiv` is `Φ`. -/
@[simp]
theorem gradedCochainComplexXEquiv_twistedCochainComplexIsoOfLinearEquiv_hom_f (n : ℤ)
    (g : (twistedCochainComplex hm htw hM).X n) :
    (gradedCochainComplexXEquiv n
        (((twistedCochainComplexIsoOfLinearEquiv (hdeg := hdeg) (hsq := hsq) hm htw hM Φ he
          hG).hom.f n).hom g) : N) =
      Φ (twistedCochainComplexXEquiv hm htw hM n g) :=
  -- `twistedCochainComplexXEquiv` is by definition the identification of the terms of the graded
  -- complex of the twisted differential.
  gradedCochainComplexXEquiv_gradedCochainComplexIsoOfEquiv_hom_f_apply _ _ _ _ n g

/-- On the chains of degree `n`, the inverse of the isomorphism
`twistedCochainComplexIsoOfLinearEquiv` is the inverse of `Φ`. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexIsoOfLinearEquiv_inv_f (n : ℤ)
    (c : (gradedCochainComplex G D hdeg hsq).X n) :
    (twistedCochainComplexXEquiv hm htw hM n
        (((twistedCochainComplexIsoOfLinearEquiv hm htw hM Φ he hG).inv.f n).hom c) : P → M) =
      Φ.symm (gradedCochainComplexXEquiv n c : N) :=
  -- `twistedCochainComplexXEquiv` is by definition the identification of the terms of the graded
  -- complex of the twisted differential.
  gradedCochainComplexXEquiv_gradedCochainComplexIsoOfEquiv_inv_f_apply _ _ _ _ n c

/-- **Naturality of `twistedCochainComplexIsoOfLinearEquiv`.** Let `α` be a morphism of twisted
complexes of `m`, with coefficients in `M` and in `M'`, acting on the functions `P → M` as the
linear map `a`, and `β` a morphism of graded complexes acting as the linear map `b`. If
`b ∘ Φ = Φ' ∘ a`, then the isomorphisms `twistedCochainComplexIsoOfLinearEquiv` of `Φ` and `Φ'`
carry `α` to `β`. -/
theorem twistedCochainComplexIsoOfLinearEquiv_hom_naturality {M' : Type uM} [AddCommGroup M']
    [Module R M'] [Module Aᵐᵒᵖ M'] [IsScalarTower R Aᵐᵒᵖ M'] [SMulCommClass R Aᵐᵒᵖ M']
    {ℳ' : ℤ → Submodule R M'} [DirectSum.Decomposition ℳ'] {dM' : M' →ₗ[R] M'}
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ']
    (hM' : IsDGRightModule h ℳ' dM') {N' : Type (max uP uM)} [AddCommGroup N'] [Module R N']
    {G' : ℤ → Submodule R N'} {D' : N' →ₗ[R] N'} {hdeg' : LinearMap.IsHomogeneous D' G' G' 1}
    {hsq' : ∀ n (c : G' n), D' (D' c) = 0} (Φ' : (P → M') ≃ₗ[R] N')
    (he' : ∀ g, Φ' (twistedDifferential m ℳ' dM' g) = D' (Φ' g))
    (hG' : ∀ n, (twistedTotalGrading ℳ' ind n).map (Φ' : (P → M') →ₗ[R] N') = G' n)
    {α : twistedCochainComplex hm htw hM ⟶ twistedCochainComplex hm htw hM'}
    {β : gradedCochainComplex G D hdeg hsq ⟶ gradedCochainComplex G' D' hdeg' hsq'}
    (a : (P → M) →ₗ[R] P → M') (b : N →ₗ[R] N')
    (hα : ∀ n g, (twistedCochainComplexXEquiv hm htw hM' n ((α.f n).hom g) : P → M') =
      a (twistedCochainComplexXEquiv hm htw hM n g))
    (hβ : ∀ n c, (gradedCochainComplexXEquiv n ((β.f n).hom c) : N') =
      b (gradedCochainComplexXEquiv n c))
    (hab : ∀ g, b (Φ g) = Φ' (a g)) :
    α ≫ (twistedCochainComplexIsoOfLinearEquiv hm htw hM' Φ' he' hG').hom =
      (twistedCochainComplexIsoOfLinearEquiv hm htw hM Φ he hG).hom ≫ β :=
  by
    ext n g
    refine (gradedCochainComplexXEquiv n).injective (Subtype.ext ?_)
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    -- Both composites send `g` to `Φ' (a g) = b (Φ g)`.
    rw [gradedCochainComplexXEquiv_twistedCochainComplexIsoOfLinearEquiv_hom_f, hα, hβ,
      gradedCochainComplexXEquiv_twistedCochainComplexIsoOfLinearEquiv_hom_f, hab]

end IsoOfEquiv

end SqZero

namespace TwistingCocycle

variable (m : TwistingCocycle 𝒜 d P ind)

section Homogeneity

variable [AddCommMonoid M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ] (dM : M →ₗ[R] M)
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]

/-- The twisted differential of a twisting cocycle raises the total degree by one, for any
homogeneous `dM` of degree one. -/
theorem twistedDifferential_mem_twistedTotalGrading (hdM : LinearMap.IsHomogeneous dM ℳ ℳ 1)
    {n : ℤ} {f : P → M} (hf : f ∈ twistedTotalGrading ℳ ind n) :
    twistedDifferential m.m ℳ dM f ∈ twistedTotalGrading ℳ ind (n + 1) :=
  TauCeti.twistedDifferential_mem_twistedTotalGrading m.m dM m.mem_graded hdM hf

omit [GradedAlgebra 𝒜] [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  in
/-- On at most one generator the twisted differential of a twisting cocycle is the differential of
the coefficients, applied pointwise. -/
theorem twistedDifferential_of_subsingleton [Subsingleton P] (g : P → M) :
    twistedDifferential m.m ℳ dM g = fun p ↦ dM (g p) := by
  funext p
  simp [twistedDifferential_apply, m_eq_zero_of_subsingleton]

end Homogeneity

variable [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [SMulCommClass R Aᵐᵒᵖ M] {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ] (dM : M →ₗ[R] M)
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]

/-- The twisted differential of a twisting cocycle squares to zero when `(ℳ, dM)` is a
differential graded right module over `(𝒜, d)`. -/
theorem twistedDifferential_sq_zero (hM : IsDGRightModule h ℳ dM) (f : P → M) :
    twistedDifferential m.m ℳ dM (twistedDifferential m.m ℳ dM f) = 0 :=
  TauCeti.twistedDifferential_sq_zero m.m dM m.mem_graded m.twisting hM f

/-- The twisted complex `ℳ ⊗ ⟨P⟩` of a twisting cocycle, as a cochain complex of `R`-modules. -/
noncomputable abbrev twistedCochainComplex (hM : IsDGRightModule h ℳ dM) :
    CochainComplex (ModuleCat.{max uP uM} R) ℤ :=
  TauCeti.twistedCochainComplex m.mem_graded m.twisting hM

/-- The identification of the twisted complexes of two equal twisting cocycles is the identity of
the underlying functions. -/
theorem twistedCochainComplexXEquiv_eqToHom_f {m m' : TwistingCocycle 𝒜 d P ind} (hm : m = m')
    (hM : IsDGRightModule h ℳ dM) (n : ℤ) (g : (m.twistedCochainComplex dM hM).X n) :
    (twistedCochainComplexXEquiv m'.mem_graded m'.twisting hM n
        (((CategoryTheory.eqToHom (congrArg (twistedCochainComplex · dM hM) hm)).f n).hom g) :
          P → M) =
      twistedCochainComplexXEquiv m.mem_graded m.twisting hM n g := by
  subst hm
  rfl

/-- The **coefficient** of a generator `x` in a chain of total degree `n` of the twisted complex
`M ⊗ ⟨P⟩`: an element of degree `n + ind x` of the coefficients. -/
noncomputable def twistedCochainComplexCoeff {m : TwistingCocycle 𝒜 d P ind} {dM : M →ₗ[R] M}
    (hM : IsDGRightModule h ℳ dM) (n : ℤ) (x : P) :
    (m.twistedCochainComplex dM hM).X n →ₗ[R]
      (gradedCochainComplex ℳ dM hM.isHomogeneous fun _ x ↦ hM.sq_zero x).X (n + ind x) where
  toFun f := (gradedCochainComplexXEquiv (n + ind x)).symm
    ⟨(twistedCochainComplexXEquiv m.mem_graded m.twisting hM n f : P → M) x,
      (mem_twistedTotalGrading_iff.mp
        (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n f).property) x⟩
  map_add' f f' := by
    rw [← map_add]
    congr 1
    ext
    simp
  map_smul' r f := by
    rw [← map_smul]
    congr 1
    ext
    simp

@[simp]
theorem gradedCochainComplexXEquiv_twistedCochainComplexCoeff {m : TwistingCocycle 𝒜 d P ind}
    {dM : M →ₗ[R] M} (hM : IsDGRightModule h ℳ dM) (n : ℤ) (x : P)
    (f : (m.twistedCochainComplex dM hM).X n) :
    (gradedCochainComplexXEquiv (n + ind x) (twistedCochainComplexCoeff hM n x f) : M) =
      (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n f : P → M) x := by
  simp [twistedCochainComplexCoeff]

section Generator

variable (c : TwistingCocycle (trivialGrading R R) (0 : R →ₗ[R] R) P ind)

open scoped Classical in
/-- The **generator** `x` of the twisted complex `R ⊗ ⟨P⟩` of a twisting cocycle over the ground
ring, with coefficients in the ground ring: the function `Pi.single x 1`, of degree `-ind x`. -/
noncomputable def twistedCochainComplexGenerator (x : P) :
    (c.twistedCochainComplex (0 : R →ₗ[R] R) (isDGAlgebra_trivialGrading R).isDGRightModule).X
      (-ind x) :=
  (twistedCochainComplexXEquiv c.mem_graded c.twisting _ (-ind x)).symm
    ⟨Pi.single x 1, (mem_twistedTotalGrading_iff).mpr fun y ↦ by
      rcases eq_or_ne y x with rfl | hy
      · simp
      · simp [Pi.single_eq_of_ne hy]⟩

@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexGenerator [DecidableEq P] (x : P) :
    (twistedCochainComplexXEquiv c.mem_graded c.twisting
        (isDGAlgebra_trivialGrading R).isDGRightModule (-ind x)
        (c.twistedCochainComplexGenerator x) : P → R) = Pi.single x 1 := by
  rw [twistedCochainComplexGenerator, LinearEquiv.apply_symm_apply]
  convert rfl

end Generator

end TwistingCocycle

end TauCeti
