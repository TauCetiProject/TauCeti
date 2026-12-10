/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.LowDimTopology.Bordered.Grading.IntegerLift
public import TauCeti.LowDimTopology.Bordered.TypeDD
public import TauCeti.RingTheory.TensorProduct.Grading

/-!
# Integer lifts of the gradings of type `DD` structures

A type `DD` structure over differential algebras `(A, d_A)` and `(B, d_B)` is a type `D` structure
over `A ⊗ B` with the differential `d_A ⊗ 1 + 1 ⊗ d_B` (`TauCeti.TypeDDStructure`). When `A` is
graded by a group `G_A` with a central element `l_A` and `B` by a group `G_B` with a central
element `l_B`, the algebra `A ⊗ B` is graded by `G_A ×_λ G_B`, recorded through its pullback
`TauCeti.tensorGradedPart Ag Bg l_A l_B` to `G_A × G_B`, and a type `DD` structure is graded by a
`G_A × G_B`-set `U`, with structure map of degree `(l_A, 1)`
(`TauCeti.LowDimTopology.Bordered.Grading.TypeDD.Basic`).

An **integer lift** of such a grading consists of homomorphisms `φ_A : G_A → ℤ` and
`φ_B : G_B → ℤ` with `φ_A(l_A) = φ_B(l_B) = 1`, together with a map `ψ : U → ℤ` compatible with the
action, `ψ((g, h) · u) = ψ(u) - φ_A(g) - φ_B(h)`, as for type `D` structures
(`TauCeti.LowDimTopology.Bordered.Grading.IntegerLift`) with the homomorphism
`(g, h) ↦ φ_A(g) + φ_B(h)` of `G_A × G_B`. This file constructs the `ℤ`-cochain specialization of
graded type `DD` structures.

* **The lifted grading of `A ⊗ B`.** Coarsening the parts of `A ⊗ B` along
  `(g, h) ↦ φ_A(g) + φ_B(h)` gives the total-degree grading of the tensor product of the lifted
  gradings of `A` and `B`: the part of degree `k` lies in the sum of the products `𝒜 p ⊗ ℬ q` with
  `p + q = k`, as soon as the lifted gradings of `A` and `B` lie in `ℤ`-gradings `𝒜` and `ℬ`
  (`TauCeti.coarsenGrading_tensorGradedPart_le`). This only needs `φ_A(l_A) = φ_B(l_B)`, which is
  what makes the lift constant on the classes of `G_A ×_λ G_B`.
* **Lifted degrees of type `DD` structures.** A matrix over `A ⊗ B` homogeneous of degree `c` has
  its entry at `(x, x')` in total degree `ψ(gr' x') - ψ(gr x) + φ_A(c.1) + φ_B(c.2)`
  (`TauCeti.mem_tensorProduct_piece_of_mem_homogeneousMatrices`); for the coefficient matrix of a
  type `DD` structure, of degree `(l_A, 1)`, this is `ψ(gr y) - ψ(gr x) + 1`
  (`TauCeti.TypeDStructure.coeff_mem_tensorProduct_piece_of_mem_homogeneousMatrices`), the degree
  of the entries of a twisting cochain over `A ⊗ B`. So with `ind = ψ ∘ gr` the box tensor product
  of a graded type `DD` structure with a differential right module over `A ⊗ B` is a cochain
  complex (`TauCeti.TypeDStructure.boxCochainComplex`, for the total-degree grading
  `TauCeti.tensorProductGradedAlgebra` of `A ⊗ B`, when `𝒜` and `ℬ` are graded algebras). In
  characteristic two, when `(𝒜, d_A)` and `(ℬ, d_B)` are DG algebras, this grading and the
  differential `d_A ⊗ 1 + 1 ⊗ d_B` form a DG algebra
  (`TauCeti.isDGAlgebra_ungradedTensorDifferential`), over which the box tensor product is the
  twisted complex of the coefficient matrix
  (`TauCeti.TypeDStructure.boxCochainComplexIsoTwistedCochainComplex`).
* **Exterior tensor products.** If the coefficients of a type `D` structure `N` over `A` have
  degree `ind y - ind x + 1` and those of `N'` over `B` degree `ind' y' - ind' x' + 1`, with the
  idempotents in degree zero, then the coefficients of the type `DD` structure `N ⊗ N'`
  (`TauCeti.TypeDStructure.tensorProductCoeff`) have total degree
  `ind y + ind' y' - (ind x + ind' x') + 1`
  (`TauCeti.TypeDStructure.tensorProductCoeff_mem_tensorProduct_piece`): the generator `(x, x')`
  gets the integer `ind x + ind' x'`.

## Main results

* `TauCeti.coarsenGrading_tensorGradedPart_le`: the lifted grading of `A ⊗ B` is contained in the
  tensor product of the lifted gradings of `A` and `B`.
* `TauCeti.mem_tensorProduct_piece_of_mem_homogeneousMatrices`: the lifted total degrees of the
  entries of a homogeneous matrix over `A ⊗ B`.
* `TauCeti.TypeDStructure.coeff_mem_tensorProduct_piece_of_mem_homogeneousMatrices`: an integer
  lift makes the coefficients of a graded type `DD` structure of total degree
  `ψ(gr y) - ψ(gr x) + 1`.
* `TauCeti.TypeDStructure.tensorProductCoeff_mem_tensorProduct_piece`: the coefficients of an
  exterior tensor product of integer-graded type `D` structures have the sum degrees.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2
  (type `DD` structures as type `D` structures over a tensor product of algebras) and §2.5
  (gradings of bimodules by `G_1 ×_λ G_2`-sets).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings by a group with a distinguished central element) and §3.3 (the grading group of the
  bordered algebras and its central element `λ`).
-/

public section

open scoped TensorProduct

namespace TauCeti

section LiftedGrading

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B]
  [Module R B] {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A}
  {Bg : GB → Submodule R B} {lA : GA} {lB : GB} {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]

/-- **The lifted grading of `A ⊗ B`.** Let `φ_A : G_A → ℤ` and `φ_B : G_B → ℤ` be homomorphisms
with `φ_A(l_A) = φ_B(l_B)`, and let the lifted gradings of `A` and `B`, whose degree-`k` pieces are
the sums of the parts `Ag g` with `φ_A(g) = k` and `Bg h` with `φ_B(h) = k`, lie in `ℤ`-gradings
`𝒜` and `ℬ`. Then the sum of the parts of `A ⊗ B` of the degrees `(g, h)` with
`φ_A(g) + φ_B(h) = k` lies in the degree-`k` piece of the tensor product of `𝒜` and `ℬ`. -/
theorem coarsenGrading_tensorGradedPart_le (φA : GA →* Multiplicative ℤ)
    (φB : GB →* Multiplicative ℤ) (hl : φA lA = φB lB)
    (h𝒜 : ∀ k, coarsenGrading Ag (fun g ↦ (φA g).toAdd) k ≤ 𝒜 k)
    (hℬ : ∀ k, coarsenGrading Bg (fun h ↦ (φB h).toAdd) k ≤ ℬ k) (k : ℤ) :
    coarsenGrading (tensorGradedPart Ag Bg lA lB) (fun g ↦ (φA g.1).toAdd + (φB g.2).toAdd) k ≤
      ((InternalGrading.ofDecomposition 𝒜).tensorProduct
        (InternalGrading.ofDecomposition ℬ)).piece k := by
  refine coarsenGrading_le_iff.2 fun g hg ↦ tensorGradedPart_le_iff.2 fun n a ha b hb ↦ ?_
  have hab := InternalGrading.tmul_mem_tensorProduct_ofDecomposition 𝒜 ℬ
    (h𝒜 _ (mem_coarsenGrading_of_mem _ ha)) (hℬ _ (mem_coarsenGrading_of_mem _ hb))
  -- The powers of `l_A` and `l_B` contribute `n φ_A(l_A) - n φ_B(l_B) = 0`.
  convert hab using 2
  simp only [map_mul, map_zpow, toAdd_mul, toAdd_zpow, hl, ← hg]
  ring

end LiftedGrading

section HomogeneousMatrices

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A} {Bg : GB → Submodule R B}
  {lA : GA} {lB : GB} {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ] {U : Type*} [MulAction (GA × GB) U]

/-- **The lifted degrees of a homogeneous matrix over `A ⊗ B`.** Let `φ_A`, `φ_B` and
`ψ : U → ℤ` be an integer lift, with `φ_A(l_A) = φ_B(l_B)` and
`ψ((g, h) · u) = ψ(u) - φ_A(g) - φ_B(h)`, and let the lifted gradings of `A` and `B` lie in
`ℤ`-gradings `𝒜` and `ℬ`. The entry at `(x, x')` of a matrix over `A ⊗ B` homogeneous of degree
`c` from `gr` to `gr'` lies in the tensor product of `𝒜` and `ℬ` in the total degree
`ψ(gr' x') - ψ(gr x) + φ_A(c.1) + φ_B(c.2)`. -/
theorem mem_tensorProduct_piece_of_mem_homogeneousMatrices (φA : GA →* Multiplicative ℤ)
    (φB : GB →* Multiplicative ℤ) (hl : φA lA = φB lB) {ψ : U → ℤ}
    (hψ : ∀ (g : GA) (h : GB) (u : U), ψ ((g, h) • u) = ψ u - (φA g).toAdd - (φB h).toAdd)
    (h𝒜 : ∀ k, coarsenGrading Ag (fun g ↦ (φA g).toAdd) k ≤ 𝒜 k)
    (hℬ : ∀ k, coarsenGrading Bg (fun h ↦ (φB h).toAdd) k ≤ ℬ k) {X X' : Type*} {gr : X → U}
    {gr' : X' → U} {c : GA × GB} {F : Matrix X X' (A ⊗[R] B)}
    (hF : F ∈ homogeneousMatrices (tensorGradedPart Ag Bg lA lB) gr gr' c) (x : X) (x' : X') :
    F x x' ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition ℬ)).piece
        (ψ (gr' x') - ψ (gr x) + (φA c.1).toAdd + (φB c.2).toAdd) := by
  have h := mem_coarsenGrading_of_mem_homogeneousMatrices (φA.coprod φB)
    (fun g u ↦ by simpa [sub_sub] using hψ g.1 g.2 u) hF x x'
  simp only [MonoidHom.coprod_apply, toAdd_mul, ← add_assoc] at h
  exact coarsenGrading_tensorGradedPart_le φA φB hl h𝒜 hℬ _
    (by simpa only [MonoidHom.coprod_apply, toAdd_mul] using h)

end HomogeneousMatrices

namespace TypeDStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [DirectSum.Decomposition 𝒜]
  [DirectSum.Decomposition ℬ]

section Lift

variable {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A}
  {Bg : GB → Submodule R B} {lA : GA} {lB : GB} {U : Type*} [MulAction (GA × GB) U]
  {d : A ⊗[R] B →ₗ[R] A ⊗[R] B} {K : Type*} {ι : K → A ⊗[R] B} {X : Type*} [Fintype X]

/-- **The lifted degrees of the coefficients of a graded type `DD` structure.** Let the coefficient
matrix of a type `D` structure `N` over `A ⊗ B`, such as a type `DD` structure, be homogeneous of
degree `(l_A, 1)` for a grading `gr : X → U` by a `G_A × G_B`-set. Let `φ_A`, `φ_B` and
`ψ : U → ℤ` be an integer lift, with `φ_A(l_A) = φ_B(l_B) = 1` and
`ψ((g, h) · u) = ψ(u) - φ_A(g) - φ_B(h)`, and let the lifted gradings of `A` and `B` lie in
`ℤ`-gradings `𝒜` and `ℬ`. Then the coefficient `coeff x y` has degree `ψ(gr y) - ψ(gr x) + 1` in
the tensor product of `𝒜` and `ℬ`. -/
theorem coeff_mem_tensorProduct_piece_of_mem_homogeneousMatrices (N : TypeDStructure d ι X)
    {gr : X → U} (hN : N.coeff ∈ homogeneousMatrices (tensorGradedPart Ag Bg lA lB) gr gr (lA, 1))
    (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ)
    (hlA : φA lA = Multiplicative.ofAdd 1) (hlB : φB lB = Multiplicative.ofAdd 1) {ψ : U → ℤ}
    (hψ : ∀ (g : GA) (h : GB) (u : U), ψ ((g, h) • u) = ψ u - (φA g).toAdd - (φB h).toAdd)
    (h𝒜 : ∀ k, coarsenGrading Ag (fun g ↦ (φA g).toAdd) k ≤ 𝒜 k)
    (hℬ : ∀ k, coarsenGrading Bg (fun h ↦ (φB h).toAdd) k ≤ ℬ k) (x y : X) :
    N.coeff x y ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition ℬ)).piece (ψ (gr y) - ψ (gr x) + 1) := by
  simpa [hlA] using mem_tensorProduct_piece_of_mem_homogeneousMatrices φA φB (hlA.trans hlB.symm)
    hψ h𝒜 hℬ hN x y

end Lift

section TensorProduct

variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S T : Type*} {ιA : S → A} {ιB : T → B} {X X' : Type*}
  [Fintype X] [Fintype X'] [DecidableEq X] [DecidableEq X']

/-- **Integer gradings of exterior tensor products.** Let the coefficients of a type `D` structure
`N` over `A` have degree `ind y - ind x + 1` for a grading `𝒜`, those of a type `D` structure `N'`
over `B` degree `ind' y' - ind' x' + 1` for a grading `ℬ`, and let the idempotents have degree
zero. Then the coefficients `δ ⊗ 1 + 1 ⊗ δ'` of the type `DD` structure `N ⊗ N'` have degree
`ind y + ind' y' - (ind x + ind' x') + 1` in the tensor product of `𝒜` and `ℬ`: the generator
`(x, x')` gets the integer `ind x + ind' x'`. -/
theorem tensorProductCoeff_mem_tensorProduct_piece (N : TypeDStructure dA ιA X)
    (N' : TypeDStructure dB ιB X') {ind : X → ℤ} {ind' : X' → ℤ}
    (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1))
    (hN' : ∀ x y, N'.coeff x y ∈ ℬ (ind' y - ind' x + 1)) (hιA : ∀ s, ιA s ∈ 𝒜 0)
    (hιB : ∀ t, ιB t ∈ ℬ 0) (p q : X × X') :
    tensorProductCoeff N N' p q ∈ ((InternalGrading.ofDecomposition 𝒜).tensorProduct
      (InternalGrading.ofDecomposition ℬ)).piece
        (ind q.1 + ind' q.2 - (ind p.1 + ind' p.2) + 1) := by
  obtain ⟨x, x'⟩ := p
  obtain ⟨y, y'⟩ := q
  rw [tensorProductCoeff_apply]
  refine add_mem ?_ ?_
  · -- `δ x y ⊗ ι` lives over the diagonal `x' = y'` of the second factor.
    split_ifs with h
    · subst h
      simpa using InternalGrading.tmul_mem_tensorProduct_ofDecomposition 𝒜 ℬ (hN x y)
        (hιB (N'.idem x'))
    · simp
  · -- `ι ⊗ δ' x' y'` lives over the diagonal `x = y` of the first factor.
    split_ifs with h
    · subst h
      simpa [add_sub_add_left_eq_sub] using
        InternalGrading.tmul_mem_tensorProduct_ofDecomposition 𝒜 ℬ (hιA (N.idem x)) (hN' x' y')
    · simp

end TensorProduct

end TypeDStructure

end TauCeti
