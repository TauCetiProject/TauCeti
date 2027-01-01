/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.NegOnePow
public import TauCeti.Algebra.Homology.DG.Twisted.LeftModule
public import TauCeti.Algebra.Homology.DG.Ungraded
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.LowDimTopology.Bordered.Grading.Basic

/-!
# Integer lifts of the gradings of type `D` structures

The bordered algebras of Lipshitz, Ozsváth and Thurston are graded by a nonabelian group `G` with
a distinguished central element `λ`, and their type `D` structures by left `G`-sets `T`: a type
`D` structure `N` with generators `X` is graded by `gr : X → T` when its coefficient matrix is
homogeneous of the degree `l = λ⁻¹` of the differential
(`TauCeti.homogeneousMatrices`, `TauCeti.LowDimTopology.Bordered.Grading.Basic`). An **integer
lift** of such a grading is a homomorphism `φ : G → ℤ` with `φ(l) = 1`, together with a map
`ψ : T → ℤ` compatible with the action, `ψ(g · t) = ψ(t) - φ(g)`, as for type `A` modules
(`TauCeti.LowDimTopology.Bordered.Grading.TypeA.IntegerLift`). It turns the gradings into
`ℤ`-gradings: the degree-`k` piece of the algebra is the sum of the pieces `Ag g` with
`φ(g) = k` (`TauCeti.coarsenGrading`), and the generator `x` gets the integer `ψ(gr x)`.

This file constructs the `ℤ`-cochain specialization of graded type `D` structures over `𝔽₂`, that
is, over a ring of characteristic two, and compares it with the twisted complexes of
`TauCeti.Algebra.Homology.DG.Twisted`.

**The ground ring.** The cochain complex of this file is the box tensor product over the ground
ring `R`, not over the ring of idempotents. Its terms are made of all row vectors `φ : X → M`,
that is, of `M ⊗ ⟨X⟩` over `R` with `⟨X⟩` the free `R`-module on the generators: this is the
construction of Lipshitz, Ozsváth and Thurston for the base ring `R`, applied to `N` with its
idempotents forgotten. We write it `M ⊠_R N`. The box tensor product `M ⊠ N` over the idempotents,
which bordered Floer homology uses, is the submodule `TauCeti.TypeDStructure.boxTensor` of the row
vectors with `φ x * ι (idem x) = φ x`; it is all of `X → M` exactly when every `ι (idem x)` acts as
the identity on `M`. In general `M ⊠_R N` is larger and can have more cohomology. For example, when
`m * ι (idem x) = 0`, the row vector with the single entry `m` at `x` stands for `m ⊗ x`, which is
zero over the idempotents, but it is a nonzero element of `M ⊠_R N` if `m ≠ 0`. The complex over
the idempotents, a direct summand of `M ⊠_R N` when they are idempotent cycles of degree zero, is
constructed in `TauCeti.LowDimTopology.Bordered.Grading.Idempotent.CochainComplex`.

* **Lifted degrees.** A matrix homogeneous of degree `c` from `gr` to `gr'` has its entry at
  `(x, y)` in the lifted degree `ψ(gr' y) - ψ(gr x) + φ(c)`
  (`TauCeti.mem_coarsenGrading_of_mem_homogeneousMatrices`). For the coefficient matrix,
  `c = l`, so with `ind = ψ ∘ gr` the coefficient `coeff x y` has cohomological degree
  `ind y - ind x + 1` (`TauCeti.TypeDStructure.coeff_mem_of_mem_homogeneousMatrices`), the
  degree of the entries of a twisting cochain: the generator `x` sits in cohomological degree
  `-ind x`, and the lifted homological degree is minus the cohomological one. Homomorphisms
  (`c = 1`) have entries of degree `ind' y - ind x`, and homotopies (`c = l⁻¹`) entries of degree
  `ind' y - ind x - 1`. The degree of a row vector in the balanced product `S ×_G T` of the
  grading sets of a right module and of `N` determines its lifted total degree
  (`TauCeti.boxGradedPart_mk_le_twistedTotalGrading`). More generally, along any map
  `π : S → U → V` of grading sets with `ψ_V(π s u) = ψ_S(s) - ψ(u)`, the coarsening along `ψ_V` of
  the grading of row vectors is the twisted total grading
  (`TauCeti.coarsenGrading_boxGradedPartAlong`).
* **Signs.** In characteristic two every sign `(-1) ^ e` is `1`, so the type `D` structure
  equation `d δ + δ * δ = 0` is the twisting equation
  `d (coeff x y) = ∑ z, (-1) ^ (ind x - ind z) coeff x z * coeff z y`
  (`TauCeti.TypeDStructure.d_coeff_eq_sum_negOnePow_smul`), and the box tensor differential
  `∂ φ = dM φ + φ ⬝ δ` is the twisted differential, whose Koszul sign `(-1) ^ |α|` disappears
  (`TauCeti.TypeDStructure.boxDifferential_eq_twistedDifferential`).
* **The `ℤ`-cochain specialization.** When the coefficients have degree `ind y - ind x + 1` and
  `(M, dM)` is a differential right module with `dM` of degree one for a grading `ℳ` compatible
  with the action, the box tensor differential raises the total degree `|α ⊗ x| = |α| - ind x`
  by one (`TauCeti.TypeDStructure.boxDifferential_mem_twistedTotalGrading`), and all the row
  vectors `X → M` form a cochain complex `M ⊠_R N` of `R`-modules
  (`TauCeti.TypeDStructure.boxCochainComplex`). Homomorphisms and
  homotopies of type `D` structures induce cochain maps and homotopies
  (`TauCeti.TypeDStructure.boxCochainComplexHom`,
  `TauCeti.TypeDStructure.boxCochainComplexHomotopy`), compatibly with products of matrices and
  the Kronecker matrix (`TauCeti.TypeDStructure.boxCochainComplexHom_mul`,
  `TauCeti.TypeDStructure.boxCochainComplexHom_one`). Over a DG algebra and a DG right module
  this complex is the twisted complex of the coefficient matrix
  (`TauCeti.TypeDStructure.boxCochainComplexIsoTwistedCochainComplex`), and the free module
  `A ⊠_R N` of all row vectors `X → A` is a DG left module over the DG algebra
  (`TauCeti.TypeDStructure.isDGLeftModule_boxDifferential`). The module `A ⊠ N` induced by `N`
  over the idempotents is its submodule `TauCeti.TypeDStructure.inducedModule`.

## Main definitions

* `TauCeti.TypeDStructure.boxCochainComplex`: the box tensor product over the ground ring `R` of
  an integer-graded type `D` structure with a graded differential module, as a cochain complex.
* `TauCeti.TypeDStructure.boxCochainComplexHom`,
  `TauCeti.TypeDStructure.boxCochainComplexHomotopy`: the cochain maps and homotopies induced by
  homomorphisms and homotopies of type `D` structures.
* `TauCeti.TypeDStructure.boxCochainComplexIsoTwistedCochainComplex`: over a DG algebra and a DG
  right module, the `ℤ`-cochain specialization of `M ⊠_R N` is the twisted complex.

## Main results

* `TauCeti.mem_coarsenGrading_of_mem_homogeneousMatrices`: the lifted degrees of the entries of a
  homogeneous matrix.
* `TauCeti.coarsenGrading_boxGradedPartAlong`: the coarsened grading of row vectors along `π` is
  the twisted total grading.
* `TauCeti.TypeDStructure.coeff_mem_of_mem_homogeneousMatrices`: an integer lift makes the
  coefficients of a graded type `D` structure of degree `ind y - ind x + 1`.
* `TauCeti.TypeDStructure.d_coeff_eq_sum_negOnePow_smul`: the structure equation is the twisting
  equation.
* `TauCeti.TypeDStructure.boxDifferential_eq_twistedDifferential`: the box tensor differential is
  the twisted differential.
* `TauCeti.TypeDStructure.isDGLeftModule_boxDifferential`: the row vectors `X → A` form a DG left
  module `A ⊠_R N`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.3
  (type `D` structures over a base ring), §2.4 (Definition 2.26, the box tensor product over the
  base ring), §2.5 (gradings by a group with a distinguished central element and by `G`-sets) and
  §3.2 (the base ring of the bordered algebras is their ring of idempotents).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 (twisting cocycles and twisted
  complexes).
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

universe uX uM

section HomogeneousMatrices

variable {R A : Type*} [CommSemiring R] [Semiring A] [Module R A] {G : Type*} [Group G]
  {Ag : G → Submodule R A} {T : Type*} [MulAction G T] {X X' : Type*}

/-- **The lifted degrees of a homogeneous matrix.** Let `φ : G → ℤ` and `ψ : T → ℤ` satisfy
`ψ(g · t) = ψ(t) - φ(g)`. The entry at `(x, x')` of a matrix homogeneous of degree `c` from `gr` to
`gr'` lies in the lifted degree `ψ(gr' x') - ψ(gr x) + φ(c)`, the sum of the pieces `Ag g` with
`φ(g)` equal to it. -/
theorem mem_coarsenGrading_of_mem_homogeneousMatrices (φ : G →* Multiplicative ℤ) {ψ : T → ℤ}
    (hψ : ∀ (g : G) (t : T), ψ (g • t) = ψ t - (φ g).toAdd) {gr : X → T} {gr' : X' → T} {c : G}
    {F : Matrix X X' A} (hF : F ∈ homogeneousMatrices Ag gr gr' c) (x : X) (x' : X') :
    F x x' ∈ coarsenGrading Ag (fun g ↦ (φ g).toAdd) (ψ (gr' x') - ψ (gr x) + (φ c).toAdd) := by
  have hle (g : {g : G // g • gr' x' = c • gr x}) : Ag g ≤
      coarsenGrading Ag (fun g ↦ (φ g).toAdd) (ψ (gr' x') - ψ (gr x) + (φ c).toAdd) := by
    have hg := congrArg ψ g.property
    rw [hψ, hψ] at hg
    exact (le_coarsenGrading Ag _ g.val).trans_eq (congrArg _ (by omega))
  exact iSup_le hle (mem_homogeneousMatrices_iff.mp hF x x')

end HomogeneousMatrices

section BoxGradedPart

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {G : Type*} [Group G]
  {S T : Type*} [MulAction G S] [MulAction G T] {Mg : S → Submodule R M} {X : Type*}

/-- **The lifted degree of a graded row vector.** Let `φ : G → ℤ` and `ψS : S → ℤ`, `ψ : T → ℤ`
satisfy `ψS(g · s) = ψS(s) - φ(g)` and `ψ(g · t) = ψ(t) - φ(g)`. A row vector of degree `⟦s, t⟧`
in the balanced product `S ×_G T` has total degree `ψS(s) - ψ(t)` for the lifted grading of the
module and the integers `ψ(gr x)` of the generators. -/
theorem boxGradedPart_mk_le_twistedTotalGrading (φ : G →* Multiplicative ℤ) {ψS : S → ℤ}
    {ψ : T → ℤ} (hψS : ∀ (g : G) (s : S), ψS (g • s) = ψS s - (φ g).toAdd)
    (hψ : ∀ (g : G) (t : T), ψ (g • t) = ψ t - (φ g).toAdd) (gr : X → T) (s : S) (t : T) :
    boxGradedPart Mg gr (BalancedProduct.mk G s t) ≤
      twistedTotalGrading (coarsenGrading Mg ψS) (ψ ∘ gr) (ψS s - ψ t) := by
  intro f hf
  refine mem_twistedTotalGrading_iff.mpr fun x ↦ ?_
  have hle (s' : {s' : S // BalancedProduct.mk G s' (gr x) = BalancedProduct.mk G s t}) :
      Mg s' ≤ coarsenGrading Mg ψS (ψS s - ψ t + (ψ ∘ gr) x) := by
    obtain ⟨g, hgs, hgt⟩ := BalancedProduct.mk_eq_mk_iff.mp s'.property
    refine (le_coarsenGrading Mg ψS s'.val).trans_eq (congrArg _ ?_)
    rw [Function.comp_apply, ← hgs, ← hgt, hψS, hψ]
    ring
  exact iSup_le hle (mem_boxGradedPart_iff.mp hf x)

end BoxGradedPart

section BoxGradedPartAlong

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {S U V X : Type*}
  {Mg : S → Submodule R M}

/-- **The total degree of a row vector along `π`.** Let `ψ_S : S → ℤ`, `ψ : U → ℤ` and
`ψ_V : V → ℤ` satisfy `ψ_V(π s u) = ψ_S(s) - ψ(u)`. For finitely many generators, the row vectors
`f : X → M` of lifted degree `k`, the sums of row vectors of degrees `v` along `π` with
`ψ_V(v) = k`, are those with each `f x` of lifted degree `k + ψ(gr x)`: the coarsening along
`ψ_V` of the grading of row vectors along `π` is the twisted total grading of the lifted grading
of the module and the integers `ψ(gr x)`. -/
theorem coarsenGrading_boxGradedPartAlong [Finite X] {π : S → U → V} (gr : X → U) (ψS : S → ℤ)
    (ψ : U → ℤ) {ψV : V → ℤ} (hπ : ∀ s u, ψV (π s u) = ψS s - ψ u) :
    coarsenGrading (boxGradedPartAlong Mg π gr) ψV =
      twistedTotalGrading (coarsenGrading Mg ψS) (ψ ∘ gr) := by
  funext k
  ext f
  rw [coarsenGrading_apply, iSup_subtype', mem_iSup_boxGradedPartAlong_iff,
    mem_twistedTotalGrading_iff]
  -- Entrywise, the degrees `s` with `ψ_V(π s (gr x)) = k` are those with `ψ_S(s) = k + ψ(gr x)`.
  refine forall_congr' fun x ↦ Eq.to_iff (congrArg (f x ∈ ·) (le_antisymm ?_ ?_))
  · exact iSup_le fun s ↦ (le_coarsenGrading Mg ψS s.val).trans_eq
      (congrArg _ (by have := s.property; rw [hπ] at this; simp only [Function.comp_apply]; omega))
  · exact coarsenGrading_le_iff.2 fun s hs ↦
      le_iSup_of_le (⟨s, by rw [hπ, hs]; simp⟩ : {s : S // ψV (π s (gr x)) = k}) le_rfl

end BoxGradedPartAlong

namespace TypeDStructure

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {d : A →ₗ[R] A} {K : Type*}
  {ι : K → A} {X X' : Type uX} [Fintype X] [Fintype X']

section CharTwo

variable [CharP R 2]

/-- **The structure equation is the twisting equation.** In characteristic two, for any integers
`ind x` attached to the generators, the structure equation `d δ + δ * δ = 0` of a type `D`
structure reads `d (coeff x y) = ∑ z, (-1) ^ (ind x - ind z) coeff x z * coeff z y`, the
twisting equation of `TauCeti.twistedDifferential_sq_zero`. -/
theorem d_coeff_eq_sum_negOnePow_smul (N : TypeDStructure d ι X) (ind : X → ℤ) (x y : X) :
    d (N.coeff x y) = ∑ z, (ind x - ind z).negOnePow • (N.coeff x z * N.coeff z y) := by
  simp only [negOnePow_smul_eq_self_of_neg_one_eq_one (R := R) (CharTwo.neg_eq 1)]
  simpa [Matrix.mul_apply] using congrFun (congrFun N.map_coeff_eq_coeff_mul_coeff x) y

/-- **The box tensor differential is the twisted differential.** In characteristic two the
Koszul sign `(-1) ^ |α|` of the twisted differential
`D (α ⊗ x) = dM α ⊗ x + (-1) ^ |α| ∑ y, (α · coeff x y) ⊗ y` is `1`, whatever the grading `ℳ`
of the module, so `D` is the box tensor differential `∂ φ = dM φ + φ ⬝ δ`. -/
theorem boxDifferential_eq_twistedDifferential {M : Type*} [AddCommGroup M] [Module R M]
    [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M] (N : TypeDStructure d ι X) (ℳ : ℤ → Submodule R M)
    [DirectSum.Decomposition ℳ] (dM : M →ₗ[R] M) :
    N.boxDifferential dM = twistedDifferential N.coeff ℳ dM :=
  LinearMap.ext fun f ↦ funext fun y ↦ by
    refine Eq.trans ?_ (twistedDifferential_apply N.coeff dM f y).symm
    rw [InternalGrading.koszulTwist_eq_id_of_charTwo, boxDifferential_apply]
    simp only [Pi.add_apply, LinearMap.id_apply]
    exact congrArg (dM (f y) + ·) (continuationMap_apply N.coeff f y)

end CharTwo

variable {𝒜 : ℤ → Submodule R A}

section Lift

variable {G : Type*} [Group G] {Ag : G → Submodule R A} {T : Type*} [MulAction G T]

/-- **The lifted degrees of the coefficients of a graded type `D` structure.** Let the coefficient
matrix of `N` be homogeneous of degree `l` for the grading `gr : X → T`, and let `φ : G → ℤ` and
`ψ : T → ℤ` be an integer lift, with `φ(l) = 1` and `ψ(g · t) = ψ(t) - φ(g)`. If the lifted
grading of the algebra is contained in a grading `𝒜`, the coefficient `coeff x y` has degree
`ψ(gr y) - ψ(gr x) + 1` for `𝒜`. -/
theorem coeff_mem_of_mem_homogeneousMatrices (N : TypeDStructure d ι X) {gr : X → T} {l : G}
    (hN : N.coeff ∈ homogeneousMatrices Ag gr gr l) (φ : G →* Multiplicative ℤ) {ψ : T → ℤ}
    (hψ : ∀ (g : G) (t : T), ψ (g • t) = ψ t - (φ g).toAdd) (hl : φ l = Multiplicative.ofAdd 1)
    (h𝒜 : ∀ k, coarsenGrading Ag (fun g ↦ (φ g).toAdd) k ≤ 𝒜 k) (x y : X) :
    N.coeff x y ∈ 𝒜 (ψ (gr y) - ψ (gr x) + 1) := by
  have h := mem_coarsenGrading_of_mem_homogeneousMatrices φ hψ hN x y
  rw [hl, toAdd_ofAdd] at h
  exact h𝒜 _ h

end Lift

section Complex

variable [GradedAlgebra 𝒜] {M : Type uM} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
  [SMulCommClass R Aᵐᵒᵖ M] {ℳ : ℤ → Submodule R M}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  {ind : X → ℤ}

/-- **The box tensor differential raises the total degree by one.** When the coefficients of `N`
have degree `ind y - ind x + 1` and `dM` has degree one, the box tensor differential maps row
vectors of total degree `n` (each `φ x` of degree `n + ind x`) to row vectors of total degree
`n + 1`. -/
theorem boxDifferential_mem_twistedTotalGrading (N : TypeDStructure d ι X)
    (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)) (hdM : LinearMap.IsHomogeneous dM ℳ ℳ 1)
    {n : ℤ} {f : X → M} (hf : f ∈ twistedTotalGrading ℳ ind n) :
    N.boxDifferential dM f ∈ twistedTotalGrading ℳ ind (n + 1) := by
  rw [boxDifferential_apply]
  refine add_mem (mem_twistedTotalGrading_iff.mpr fun x ↦ ?_)
    (continuationMap_mem_twistedTotalGrading_add N.coeff hN hf)
  have h := hdM.map_mem (mem_twistedTotalGrading_iff.mp hf x)
  rwa [add_right_comm] at h

variable [CharP R 2]

/-- **The `ℤ`-cochain specialization of the box tensor product over the ground ring** `R`, written
`M ⊠_R N`. When the coefficients of the type `D` structure `N` have degree `ind y - ind x + 1` (for
instance by an integer lift of a grading,
`TauCeti.TypeDStructure.coeff_mem_of_mem_homogeneousMatrices`) and `(M, dM)` is a differential right
module with `dM` of degree one for the grading `ℳ`, the row vectors `φ : X → M` of total degree `n`,
with each `φ x` of degree `n + ind x`, form a cochain complex of `R`-modules under the box tensor
differential `∂ φ = dM φ + φ ⬝ δ`.

The terms contain all row vectors of the right degree, whatever the idempotents of `N`. So this is
not the box tensor product `M ⊠ N` over the idempotents, whose row vectors also satisfy
`φ x * ι (idem x) = φ x` (`TauCeti.TypeDStructure.boxTensor`). That condition holds for every row
vector exactly when each `ι (idem x)` acts as the identity on `M`; otherwise this complex can have
cohomology classes that `M ⊠ N` does not have. -/
noncomputable def boxCochainComplex (N : TypeDStructure d ι X) (ℳ : ℤ → Submodule R M)
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] (ind : X → ℤ)
    (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)) (hdM : LinearMap.IsHomogeneous dM ℳ ℳ 1)
    (hM : IsUngradedDGRightModule d dM) : CochainComplex (ModuleCat.{max uX uM} R) ℤ :=
  gradedCochainComplex (twistedTotalGrading ℳ ind) (N.boxDifferential dM)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hf ↦
      N.boxDifferential_mem_twistedTotalGrading hN hdM hf)
    fun _ f ↦ N.boxDifferential_boxDifferential hM f

variable {N : TypeDStructure d ι X} {hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)}
  {hdM : LinearMap.IsHomogeneous dM ℳ ℳ 1} {hM : IsUngradedDGRightModule d dM}

/-- The degree-`n` term of `M ⊠_R N` is the module of row vectors of total degree `n`. -/
@[simp]
theorem boxCochainComplex_X (n : ℤ) :
    (N.boxCochainComplex ℳ ind hN hdM hM).X n = ModuleCat.of R (twistedTotalGrading ℳ ind n) :=
  gradedCochainComplex_X n

/-- The degree-`n` term of `M ⊠_R N` is the submodule of row vectors of total degree `n`. -/
noncomputable def boxCochainComplexXEquiv (n : ℤ) :
    (N.boxCochainComplex ℳ ind hN hdM hM).X n ≃ₗ[R] twistedTotalGrading ℳ ind n :=
  gradedCochainComplexXEquiv n

/-- Under `TauCeti.TypeDStructure.boxCochainComplexXEquiv`, the differential of `M ⊠_R N` is the
box tensor differential. -/
theorem boxCochainComplexXEquiv_d (n : ℤ) (f : (N.boxCochainComplex ℳ ind hN hdM hM).X n) :
    (boxCochainComplexXEquiv (n + 1) (((N.boxCochainComplex ℳ ind hN hdM hM).d n (n + 1)).hom f) :
        X → M) =
      N.boxDifferential dM (boxCochainComplexXEquiv n f) :=
  gradedCochainComplexXEquiv_d n f

/-- Under `TauCeti.TypeDStructure.boxCochainComplexXEquiv`, the differential of `M ⊠_R N` between
any two consecutive degrees is the box tensor differential. -/
theorem boxCochainComplexXEquiv_d_of_add_one_eq {n n' : ℤ} (hn : n + 1 = n')
    (f : (N.boxCochainComplex ℳ ind hN hdM hM).X n) :
    (boxCochainComplexXEquiv n' (((N.boxCochainComplex ℳ ind hN hdM hM).d n n').hom f) :
        X → M) =
      N.boxDifferential dM (boxCochainComplexXEquiv n f) :=
  gradedCochainComplexXEquiv_d_of_add_one_eq hn f

/-- Under `TauCeti.TypeDStructure.boxCochainComplexXEquiv`, `f` is a cocycle of `M ⊠_R N` exactly
when its box tensor differential vanishes. -/
theorem boxCochainComplex_d_eq_zero_iff {n n' : ℤ} (hn : n + 1 = n')
    (f : (N.boxCochainComplex ℳ ind hN hdM hM).X n) :
    ((N.boxCochainComplex ℳ ind hN hdM hM).d n n').hom f = 0 ↔
      N.boxDifferential dM (boxCochainComplexXEquiv n f) = 0 :=
  gradedCochainComplex_d_eq_zero_iff hn f

/-- A term `f` of `M ⊠_R N` is a coboundary as soon as its row vector is the box tensor
differential of some row vector `v`, homogeneous or not: the component of `v` of the right total
degree is then a preimage. -/
theorem mem_range_boxCochainComplex_d_of_boxDifferential_eq [DirectSum.Decomposition ℳ]
    {n n' : ℤ} (hn : n + 1 = n') (f : (N.boxCochainComplex ℳ ind hN hdM hM).X n') {v : X → M}
    (hv : N.boxDifferential dM v = boxCochainComplexXEquiv n' f) :
    f ∈ LinearMap.range ((N.boxCochainComplex ℳ ind hN hdM hM).d n n').hom :=
  mem_range_gradedCochainComplex_d_of_eq hn f hv

/-- **Homomorphisms induce cochain maps.** A homomorphism `F` of type `D` structures from `N` to
`N'`, a cycle of the morphism differential with entries of degree `ind' y - ind x`, induces the
cochain map `φ ↦ φ ⬝ F` from `M ⊠_R N` to `M ⊠_R N'`. The entries of `F` need not be compatible with
the idempotents, which play no role over the ground ring. -/
noncomputable def boxCochainComplexHom {N' : TypeDStructure d ι X'} {ind' : X' → ℤ}
    {hN' : ∀ x y, N'.coeff x y ∈ 𝒜 (ind' y - ind' x + 1)} {F : Matrix X X' A}
    (hF : ∀ x y, F x y ∈ 𝒜 (ind' y - ind x)) (hF' : morphismDifferential N N' F = 0) :
    N.boxCochainComplex ℳ ind hN hdM hM ⟶ N'.boxCochainComplex ℳ ind' hN' hdM hM :=
  gradedCochainComplexHom (continuationMap R M F)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hf ↦ by
      simpa using continuationMap_mem_twistedTotalGrading F hF hf)
    fun _ f ↦ boxDifferential_continuationMap_of_morphismDifferential_eq_zero hM hF' f

/-- Under `TauCeti.TypeDStructure.boxCochainComplexXEquiv`, the cochain map induced by a
homomorphism `F` is `φ ↦ φ ⬝ F`. -/
@[simp]
theorem boxCochainComplexXEquiv_boxCochainComplexHom_f {N' : TypeDStructure d ι X'}
    {ind' : X' → ℤ} {hN' : ∀ x y, N'.coeff x y ∈ 𝒜 (ind' y - ind' x + 1)} {F : Matrix X X' A}
    (hF : ∀ x y, F x y ∈ 𝒜 (ind' y - ind x)) (hF' : morphismDifferential N N' F = 0) (n : ℤ)
    (f : (N.boxCochainComplex ℳ ind hN hdM hM).X n) :
    (boxCochainComplexXEquiv n (((boxCochainComplexHom (hN' := hN') hF hF').f n).hom f) :
        X' → M) =
      continuationMap R M F (boxCochainComplexXEquiv n f) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ n f

/-- Two cochain maps between box complexes agree when they agree on row vectors, under
`TauCeti.TypeDStructure.boxCochainComplexXEquiv`. -/
theorem boxCochainComplex_hom_ext {N' : TypeDStructure d ι X'} {ind' : X' → ℤ}
    {hN' : ∀ x y, N'.coeff x y ∈ 𝒜 (ind' y - ind' x + 1)}
    {φ ψ : N.boxCochainComplex ℳ ind hN hdM hM ⟶ N'.boxCochainComplex ℳ ind' hN' hdM hM}
    (h : ∀ n (f : (N.boxCochainComplex ℳ ind hN hdM hM).X n),
      (boxCochainComplexXEquiv n ((φ.f n).hom f) : X' → M) =
        boxCochainComplexXEquiv n ((ψ.f n).hom f)) :
    φ = ψ :=
  gradedCochainComplex_hom_ext h

/-- The Kronecker matrix `1` induces the identity of `M ⊠_R N`. (The identity morphism
`TauCeti.TypeDStructure.idMorphism`, the diagonal of the idempotents, acts on row vectors by
`φ x ↦ φ x · ι (idem x)`, which is not the identity on all row vectors.) -/
@[simp]
theorem boxCochainComplexHom_one [DecidableEq X]
    (h1 : ∀ x y, (1 : Matrix X X A) x y ∈ 𝒜 (ind y - ind x))
    (h1' : morphismDifferential N N 1 = 0) :
    boxCochainComplexHom (hN := hN) (hdM := hdM) (hM := hM) (hN' := hN) h1 h1' = 𝟙 _ :=
  boxCochainComplex_hom_ext fun n f ↦ by
    simp only [boxCochainComplexXEquiv_boxCochainComplexHom_f, continuationMap_kronecker,
      LinearMap.id_apply, HomologicalComplex.id_f, ModuleCat.hom_id]

/-- The cochain map induced by a product `F * G` of homomorphisms is the composite of the cochain
maps induced by `F` and `G`. -/
theorem boxCochainComplexHom_mul {X'' : Type uX} [Fintype X''] {N' : TypeDStructure d ι X'}
    {N'' : TypeDStructure d ι X''} {ind' : X' → ℤ} {ind'' : X'' → ℤ}
    {hN' : ∀ x y, N'.coeff x y ∈ 𝒜 (ind' y - ind' x + 1)}
    {hN'' : ∀ x y, N''.coeff x y ∈ 𝒜 (ind'' y - ind'' x + 1)} {F : Matrix X X' A}
    {G : Matrix X' X'' A} (hF : ∀ x y, F x y ∈ 𝒜 (ind' y - ind x))
    (hF' : morphismDifferential N N' F = 0) (hG : ∀ x y, G x y ∈ 𝒜 (ind'' y - ind' x))
    (hG' : morphismDifferential N' N'' G = 0) (hFG : ∀ x y, (F * G) x y ∈ 𝒜 (ind'' y - ind x))
    (hFG' : morphismDifferential N N'' (F * G) = 0) :
    boxCochainComplexHom (hN := hN) (hdM := hdM) (hM := hM) (hN' := hN'') hFG hFG' =
      boxCochainComplexHom (hN' := hN') hF hF' ≫ boxCochainComplexHom hG hG' :=
  boxCochainComplex_hom_ext fun n f ↦ by
    simp only [boxCochainComplexXEquiv_boxCochainComplexHom_f, continuationMap_matMul,
      LinearMap.comp_apply, HomologicalComplex.comp_f, ModuleCat.hom_comp]

/-- **Homotopies of type `D` structures induce homotopies of cochain maps.** Let `F` and `G` be
homomorphisms from `N` to `N'` and `H` a morphism with entries of degree `ind' y - ind x - 1` and
`∂H = F + G`. Then `φ ↦ φ ⬝ H` is a homotopy between the cochain maps of `M ⊠_R N` to `M ⊠_R N'`
induced by `F` and `G`. -/
noncomputable def boxCochainComplexHomotopy {N' : TypeDStructure d ι X'} {ind' : X' → ℤ}
    {hN' : ∀ x y, N'.coeff x y ∈ 𝒜 (ind' y - ind' x + 1)} {F G H : Matrix X X' A}
    (hF : ∀ x y, F x y ∈ 𝒜 (ind' y - ind x)) (hF' : morphismDifferential N N' F = 0)
    (hG : ∀ x y, G x y ∈ 𝒜 (ind' y - ind x)) (hG' : morphismDifferential N N' G = 0)
    (hH : ∀ x y, H x y ∈ 𝒜 (ind' y - ind x - 1)) (hH' : morphismDifferential N N' H = F + G) :
    Homotopy (boxCochainComplexHom (hN := hN) (hdM := hdM) (hM := hM) (hN' := hN') hF hF')
      (boxCochainComplexHom hG hG') :=
  gradedCochainComplexHomotopy _ _ _ _ (continuationMap R M H)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hf ↦
      continuationMap_mem_twistedTotalGrading_add H (c := -1)
        (fun x y ↦ by simpa [← sub_eq_add_neg] using hH x y) hf)
    fun _ f ↦ by
      have h := boxDifferential_continuationMap (N := N) (N' := N') hM H (f : X → M)
      rw [hH', continuationMap_add, LinearMap.add_apply] at h
      rw [h, add_assoc, add_self_eq_zero_of_charTwo R, add_zero]

/-- Under `TauCeti.TypeDStructure.boxCochainComplexXEquiv`, the components of the homotopy
induced by `H` are `φ ↦ φ ⬝ H`. -/
theorem boxCochainComplexXEquiv_boxCochainComplexHomotopy_hom {N' : TypeDStructure d ι X'}
    {ind' : X' → ℤ} {hN' : ∀ x y, N'.coeff x y ∈ 𝒜 (ind' y - ind' x + 1)} {F G H : Matrix X X' A}
    (hF : ∀ x y, F x y ∈ 𝒜 (ind' y - ind x)) (hF' : morphismDifferential N N' F = 0)
    (hG : ∀ x y, G x y ∈ 𝒜 (ind' y - ind x)) (hG' : morphismDifferential N N' G = 0)
    (hH : ∀ x y, H x y ∈ 𝒜 (ind' y - ind x - 1)) (hH' : morphismDifferential N N' H = F + G)
    (n n' : ℤ) (hnn' : n + -1 = n') (f : (N.boxCochainComplex ℳ ind hN hdM hM).X n) :
    (boxCochainComplexXEquiv n'
        (((boxCochainComplexHomotopy (hN' := hN') hF hF' hG hG' hH hH').hom n n').hom f) :
        X' → M) =
      continuationMap R M H (boxCochainComplexXEquiv n f) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHomotopy_hom_apply _ _ _ _ _ _ _ n n' hnn' f

end Complex

section Twisted

variable [GradedAlgebra 𝒜] [CharP R 2] {M : Type uM} [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] {ℳ : ℤ → Submodule R M}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  [DirectSum.Decomposition ℳ] {dM : M →ₗ[R] M} {ind : X → ℤ} {N : TypeDStructure d ι X}
  {hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)} {h : IsDGAlgebra 𝒜 d}

/-- **The `ℤ`-cochain specialization is the twisted complex.** Over a DG algebra `(𝒜, d)` and a DG
right module `(ℳ, dM)`, the complex `M ⊠_R N` of a type `D` structure whose coefficients have degree
`ind y - ind x + 1` is isomorphic to the twisted complex `ℳ ⊗ ⟨X⟩` of its coefficient matrix, a
twisting cochain by `TauCeti.TypeDStructure.d_coeff_eq_sum_negOnePow_smul`. The isomorphism is the
identity on row vectors. -/
noncomputable def boxCochainComplexIsoTwistedCochainComplex (hM : IsDGRightModule h ℳ dM) :
    N.boxCochainComplex ℳ ind hN hM.isHomogeneous hM.isUngradedDGRightModule ≅
      twistedCochainComplex hN (N.d_coeff_eq_sum_negOnePow_smul ind) hM :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      (boxCochainComplexXEquiv n ≪≫ₗ (twistedCochainComplexXEquiv _ _ hM n).symm).toModuleIso)
    fun n n' hnn' ↦ by
      obtain rfl : n + 1 = n' := hnn'
      ext f
      apply (twistedCochainComplexXEquiv _ _ hM (n + 1)).injective
      apply Subtype.ext
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply, boxCochainComplexXEquiv_d]
      refine
        (twistedCochainComplexXEquiv_d hN (N.d_coeff_eq_sum_negOnePow_smul ind) hM n _).trans ?_
      rw [LinearEquiv.apply_symm_apply, N.boxDifferential_eq_twistedDifferential ℳ dM]

/-- Under the identifications of the terms with row vectors, the isomorphism
`TauCeti.TypeDStructure.boxCochainComplexIsoTwistedCochainComplex` is the identity. -/
@[simp]
theorem twistedCochainComplexXEquiv_boxCochainComplexIsoTwistedCochainComplex_hom_f
    (hM : IsDGRightModule h ℳ dM) (n : ℤ)
    (f : (N.boxCochainComplex ℳ ind hN hM.isHomogeneous hM.isUngradedDGRightModule).X n) :
    (twistedCochainComplexXEquiv _ _ hM n
        (((N.boxCochainComplexIsoTwistedCochainComplex hM).hom.f n).hom f) : X → M) =
      boxCochainComplexXEquiv n f := by
  simp [boxCochainComplexIsoTwistedCochainComplex]

end Twisted

/-- **The module `A ⊠_R N` of row vectors is a DG left module.** In characteristic two, when the
coefficients of `N` have degree `ind y - ind x + 1` for the grading `𝒜` of a DG algebra
`(A, d)`, the row vectors `φ : X → A` with the total grading and the box tensor differential
`∂ φ = d φ + φ ⬝ δ` form a DG left module over `(𝒜, d)`, for the pointwise left action.

This is the free `A`-module of all row vectors, the box tensor product of `A` with `N` over the
ground ring `R`. The module `A ⊠ N` induced by `N` over the idempotents is the submodule
`TauCeti.TypeDStructure.inducedModule` of the row vectors with `φ x * ι (idem x) = φ x`. -/
theorem isDGLeftModule_boxDifferential [CharP R 2] [GradedAlgebra 𝒜] (h : IsDGAlgebra 𝒜 d)
    (N : TypeDStructure d ι X) {ind : X → ℤ} (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)) :
    IsDGLeftModule h (twistedTotalGrading 𝒜 ind) (N.boxDifferential d) := by
  rw [N.boxDifferential_eq_twistedDifferential 𝒜 d]
  exact isDGLeftModule_twistedDifferential N.coeff d hN (N.d_coeff_eq_sum_negOnePow_smul ind)
    h.isDGBimodule

end TypeDStructure

end TauCeti
