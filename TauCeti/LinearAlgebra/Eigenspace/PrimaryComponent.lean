/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.LinearAlgebra.Eigenspace.Character
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Basic
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.RingTheory.FiniteType.EqualizerIdeal
import TauCeti.RingTheory.Ideal.IsAugmentation
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-!
# Generalized eigenspaces of a character of a commutative algebra

Let `A` be a commutative algebra over a commutative semiring `R`, acting on an `R`-module `M`, and
let `χ : A →ₐ[R] S` be a character with values in a commutative ring `S` over `R`. The character
extends to a surjection `S ⊗[R] A → S`, `s ⊗ a ↦ s * χ a`, with kernel `𝔪_χ`, and `S ⊗[R] A` acts on
`S ⊗[R] M`. The *generalized `χ`-eigenspace* `χ.maxGenEigenspace M` is the `𝔪_χ`-primary component
of `S ⊗[R] M`: the vectors killed by a power of the ideal `𝔪_χ`. The typical `A` is a commutative
algebra of Hecke operators acting on a space of automorphic forms, or on the cohomology of a moduli
space, defined over a field `R`, with eigenvalues in an extension `S` of `R`.

Every such vector lies in the maximal generalized eigenspace of each `a : A` for the eigenvalue
`χ a`. The converse holds when `𝔪_χ` is finitely generated, for instance when `A` is of finite type
over `R`, or when `S ⊗[R] M` is a Noetherian `S ⊗[R] A`-module, for instance a Noetherian
`S`-module; then the generalized `χ`-eigenspace is the intersection of the maximal generalized
eigenspaces of a set of generators of `A`. In general it is smaller: for `A = R[t₁, t₂, …]`, `S = R`
and `χ` the evaluation at the origin, so that `χ tₙ = 0` for every `n`, a vector killed by
`tₙ ^ (n + 1)` but not by `tₙ ^ n`, for every `n`, is not killed by a power of
`ker χ = (t₁, t₂, …)`.

For a tower `R → S → T` with `T` projective over `S`, for instance for a tower of fields, the
generalized eigenspace of `χ` viewed as a character with values in `T` is the extension of scalars
of the generalized eigenspace of `χ`. There is no finiteness hypothesis on `A` or `M`. If `T` is
only flat over `S`, for instance a localization, this holds if `𝔪_χ` is finitely generated, for
instance for `A` of finite type.

## Main definitions

* `AlgHom.maxGenEigenspace`: the generalized eigenspace of a character `χ : A →ₐ[R] S` in
  `S ⊗[R] M`, as an `S`-submodule.

## Main results

* `AlgHom.mem_maxGenEigenspace_iff`: a vector lies in the generalized `χ`-eigenspace exactly when a
  power of `𝔪_χ` acts on it by zero.
* `AlgHom.maxGenEigenspace_le_comap`: the generalized `χ`-eigenspace is stable under `A`.
* `Module.End.restrictScalars_primaryComponent_span_sub_algebraMap`: the primary component of the
  ideal `(a - μ)` is the maximal generalized eigenspace of `a` for `μ`.
* `Module.End.restrictScalars_primaryComponent_aeval'`: the primary component of the ideal `(X - μ)`
  of `R[X]`, acting through an endomorphism `f`, is the maximal generalized eigenspace of `f`.
* `AlgHom.restrictScalars_primaryComponent_ker_eq_maxGenCharSpace`: the primary component of the
  kernel of a character `A →ₐ[R] R` is its generalized character space, if the kernel is finitely
  generated.
* `AlgHom.maxGenCharSpace_lsmul_liftEquiv_eq_biInf_of_adjoin_eq_top`: after extension of scalars
  from `R` to `S`, the generalized character space of `S ⊗[R] A` for the extension of a character
  `A →ₐ[R] S` is cut out by generators of `A`.
* `AlgHom.maxGenEigenspace_eq_biInf_of_adjoin_eq_top`: for `A` of finite type, the generalized
  `χ`-eigenspace is the intersection of the maximal generalized eigenspaces of the generators.
* `AlgHom.map_lid_maxGenEigenspace`: for `S = R` the generalized `χ`-eigenspace is the primary
  component of `ker χ` in `M` itself.
* `AlgHom.map_lid_maxGenEigenspace_eq_biInf_of_adjoin_eq_top`: for `S = R` and `A` of finite type
  it is the intersection of the maximal generalized eigenspaces of the generators in `M` itself.
* `AlgHom.iSupIndep_maxGenEigenspace`: if `S` is a domain and `S ⊗[R] M` is torsion-free over `S`,
  the generalized eigenspaces of distinct characters are independent.
* `AlgHom.isInternal_maxGenEigenspace`, `AlgHom.isInternal_maxGenEigenspace_of_isAlgClosed`: if `S`
  is a field, `S ⊗[R] M` is finite-dimensional and generators of `A` act triangularizably on it,
  which is automatic for `S` algebraically closed, then `S ⊗[R] M` is the direct sum of the
  generalized eigenspaces.
* `AlgHom.maxGenEigenspace_toAlgHom_comp`: generalized eigenspaces commute with extension of the
  coefficients `S → T` for `T` projective over `S`.
* `AlgHom.maxGenEigenspace_toAlgHom_comp_of_flat`: the same for `T` flat over `S` and `A` of finite
  type.

## References

* Z. Yun, W. Zhang, *Shtukas and the Taylor expansion of L-functions*, Ann. of Math. 186 (2017),
  767–911, §7.5: generalized eigenspaces of a Hecke algebra acting on the cohomology of shtukas.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §10–§11: the decomposition of the space of cusp forms
  into generalized eigenspaces of the algebra of excursion operators.
-/

public section

open Module TensorProduct

namespace Module.End

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module A M] [IsScalarTower R A M]

/-- The primary component of the ideal `(a - μ)` is the maximal generalized eigenspace, for the
eigenvalue `μ`, of the action of `a`. -/
theorem restrictScalars_primaryComponent_span_sub_algebraMap (a : A) (μ : R) :
    ((Ideal.span {a - algebraMap R A μ}).primaryComponent M).restrictScalars R =
      maxGenEigenspace (Algebra.lsmul R R M a) μ := by
  ext m
  have h : Algebra.lsmul R R M a - μ • 1 = Algebra.lsmul R R M (a - algebraMap R A μ) := by
    ext; simp
  simp only [Submodule.restrictScalars_mem, Ideal.mem_primaryComponent_span_singleton_iff,
    mem_maxGenEigenspace, h, ← map_pow, Algebra.lsmul_coe]

open Polynomial in
/-- Let `R[X]` act on `M` through an endomorphism `f`, that is, on Mathlib's `Module.AEval' f`. The
primary component of the ideal `(X - μ)` is the maximal generalized eigenspace of `f` for `μ`. -/
theorem restrictScalars_primaryComponent_aeval' (f : End R M) (μ : R) :
    ((Ideal.span {X - C μ}).primaryComponent (AEval' f)).restrictScalars R =
      (maxGenEigenspace f μ).map (AEval'.of f).toLinearMap := by
  rw [← algebraMap_eq, restrictScalars_primaryComponent_span_sub_algebraMap]
  have h (m : M) : AEval'.of f (f m) =
      Algebra.lsmul R R (AEval' f) (X : R[X]) (AEval'.of f m) := by
    simp [AEval'.X_smul_of]
  rw [maxGenEigenspace, maxGenEigenspace,
    TauCeti.map_genEigenspace_eq_of_intertwine (AEval'.of f).injective h, LinearEquiv.range,
    top_inf_eq]

end Module.End

namespace AlgHom

section Base

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module A M] [IsScalarTower R A M]

/-- A vector killed by a power of the kernel of a character `χ : A →ₐ[R] R` lies in the maximal
generalized eigenspace of every `a : A` for the eigenvalue `χ a`. -/
theorem restrictScalars_primaryComponent_ker_le_maxGenCharSpace (χ : A →ₐ[R] R) :
    ((RingHom.ker (χ : A →+* R)).primaryComponent M).restrictScalars R ≤
      (Algebra.lsmul R R M).maxGenCharSpace χ := by
  rw [maxGenCharSpace_def]
  refine le_iInf fun a ↦ ?_
  rw [← End.restrictScalars_primaryComponent_span_sub_algebraMap]
  intro m hm
  rw [Submodule.restrictScalars_mem] at hm ⊢
  obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem _ _ _).mp hm
  refine (Ideal.mem_primaryComponent_span_singleton_iff _).mpr ⟨n, ?_⟩
  exact (Submodule.mem_torsionBySet_iff _ _).mp hn
    ⟨_, Ideal.pow_mem_pow (χ.sub_algebraMap_apply_mem_ker a) n⟩

/-- If the kernel of a character `χ : A →ₐ[R] R` is finitely generated, its primary component is the
generalized character space of `χ`: a vector in the maximal generalized eigenspace of every `a : A`
for `χ a` is killed by a power of `ker χ`. For `A` of finite type the kernel is finitely generated,
by `AlgHom.fg_ker_of_finiteType`. -/
theorem restrictScalars_primaryComponent_ker_eq_maxGenCharSpace (χ : A →ₐ[R] R)
    (hχ : (RingHom.ker (χ : A →+* R)).FG) :
    ((RingHom.ker (χ : A →+* R)).primaryComponent M).restrictScalars R =
      (Algebra.lsmul R R M).maxGenCharSpace χ := by
  refine le_antisymm (restrictScalars_primaryComponent_ker_le_maxGenCharSpace χ) fun m hm ↦ ?_
  obtain ⟨s, hs⟩ := hχ
  rw [Submodule.restrictScalars_mem, ← hs, Ideal.mem_primaryComponent_span_iff]
  intro a ha
  have hχa : χ a = 0 := by simpa using (hs ▸ Ideal.subset_span ha : a ∈ RingHom.ker (χ : A →+* R))
  simpa [← map_pow] using exists_pow_apply_eq_zero_of_mem_maxGenCharSpace _ hm hχa

/-- On a Noetherian module, the primary component of the kernel of a character `χ : A →ₐ[R] R` is
the generalized character space of `χ`. The kernel need not be finitely generated. -/
theorem restrictScalars_primaryComponent_ker_eq_maxGenCharSpace_of_isNoetherian
    [IsNoetherian A M] (χ : A →ₐ[R] R) :
    ((RingHom.ker (χ : A →+* R)).primaryComponent M).restrictScalars R =
      (Algebra.lsmul R R M).maxGenCharSpace χ := by
  refine le_antisymm (restrictScalars_primaryComponent_ker_le_maxGenCharSpace χ) fun m hm ↦ ?_
  rw [Submodule.restrictScalars_mem, ← (RingHom.ker (χ : A →+* R)).span_eq,
    Ideal.mem_primaryComponent_span_iff_of_isNoetherian]
  intro a ha
  have hχa : χ a = 0 := by simpa using ha
  simpa [← map_pow] using exists_pow_apply_eq_zero_of_mem_maxGenCharSpace _ hm hχa

end Base

section BaseChange

attribute [local instance low] TauCeti.CentralBaseChange.module

variable {R A S : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [CommRing S] [Algebra R S]

section Def

variable (M : Type*) [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- The **generalized `χ`-eigenspace** of an `A`-module `M`, for a character `χ : A →ₐ[R] S`: the
vectors of `S ⊗[R] M` killed by a power of the kernel of the extension `S ⊗[R] A → S` of `χ`.
The algebra `S ⊗[R] A` acts on `S ⊗[R] M` through `TauCeti.CentralBaseChange.module`. -/
noncomputable def maxGenEigenspace (χ : A →ₐ[R] S) : Submodule S (S ⊗[R] M) :=
  ((RingHom.ker (χ.liftEquiv R S A S : S ⊗[R] A →+* S)).primaryComponent
    (S ⊗[R] M)).restrictScalars S

/-- The generalized `χ`-eigenspace is the primary component of the kernel of `S ⊗[R] A → S`, with
scalars restricted to `S`. -/
theorem maxGenEigenspace_def (χ : A →ₐ[R] S) :
    χ.maxGenEigenspace M = ((RingHom.ker (χ.liftEquiv R S A S : S ⊗[R] A →+* S)).primaryComponent
      (S ⊗[R] M)).restrictScalars S :=
  (rfl)

variable {M}

/-- A vector lies in the generalized `χ`-eigenspace exactly when it lies in the primary component of
the kernel of `S ⊗[R] A → S`. -/
theorem mem_maxGenEigenspace_iff_mem_primaryComponent {χ : A →ₐ[R] S} {x : S ⊗[R] M} :
    x ∈ χ.maxGenEigenspace M ↔
      x ∈ (RingHom.ker (χ.liftEquiv R S A S : S ⊗[R] A →+* S)).primaryComponent (S ⊗[R] M) := by
  rw [maxGenEigenspace_def, Submodule.restrictScalars_mem]

/-- A vector lies in the generalized `χ`-eigenspace exactly when a power of the kernel of
`S ⊗[R] A → S` acts on it by zero. The action is written as the algebra map
`TauCeti.CentralBaseChange.lsmul`, so the statement does not use the module structure
`TauCeti.CentralBaseChange.module`, which is not a global instance. -/
@[simp]
theorem mem_maxGenEigenspace_iff {χ : A →ₐ[R] S} {x : S ⊗[R] M} :
    x ∈ χ.maxGenEigenspace M ↔
      ∃ n : ℕ, ∀ t ∈ RingHom.ker (χ.liftEquiv R S A S : S ⊗[R] A →+* S) ^ n,
        TauCeti.CentralBaseChange.lsmul R S A M t x = 0 := by
  simp only [mem_maxGenEigenspace_iff_mem_primaryComponent, Ideal.primaryComponent_mem,
    Submodule.mem_torsionBySet_iff, Subtype.forall, SetLike.mem_coe,
    TauCeti.CentralBaseChange.smul_def]

/-- The generalized `χ`-eigenspace lies in the generalized character space, for the extension of `χ`
to `S ⊗[R] A`, of the action of `S ⊗[R] A` on `S ⊗[R] M`. -/
theorem maxGenEigenspace_le_maxGenCharSpace (χ : A →ₐ[R] S) :
    χ.maxGenEigenspace M ≤
      (TauCeti.CentralBaseChange.lsmul R S A M).maxGenCharSpace (χ.liftEquiv R S A S) := by
  rw [maxGenEigenspace_def, ← TauCeti.CentralBaseChange.algebraLsmul_eq_lsmul]
  exact restrictScalars_primaryComponent_ker_le_maxGenCharSpace _

/-- If the kernel of `S ⊗[R] A → S` is finitely generated, the generalized `χ`-eigenspace is the
generalized character space of the action of `S ⊗[R] A` on `S ⊗[R] M`. For `A` of finite type the
kernel is finitely generated, by `AlgHom.fg_ker_liftEquiv_of_finiteType`. -/
theorem maxGenEigenspace_eq_maxGenCharSpace (χ : A →ₐ[R] S)
    (hχ : (RingHom.ker (χ.liftEquiv R S A S : S ⊗[R] A →+* S)).FG) :
    χ.maxGenEigenspace M =
      (TauCeti.CentralBaseChange.lsmul R S A M).maxGenCharSpace (χ.liftEquiv R S A S) := by
  rw [maxGenEigenspace_def, ← TauCeti.CentralBaseChange.algebraLsmul_eq_lsmul]
  exact restrictScalars_primaryComponent_ker_eq_maxGenCharSpace _ hχ

/-- If `S ⊗[R] M` is a Noetherian `S ⊗[R] A`-module, for instance if it is a Noetherian `S`-module,
the generalized `χ`-eigenspace is the generalized character space of the action of `S ⊗[R] A`. -/
theorem maxGenEigenspace_eq_maxGenCharSpace_of_isNoetherian
    [IsNoetherian (S ⊗[R] A) (S ⊗[R] M)] (χ : A →ₐ[R] S) :
    χ.maxGenEigenspace M =
      (TauCeti.CentralBaseChange.lsmul R S A M).maxGenCharSpace (χ.liftEquiv R S A S) := by
  rw [maxGenEigenspace_def, ← TauCeti.CentralBaseChange.algebraLsmul_eq_lsmul]
  exact restrictScalars_primaryComponent_ker_eq_maxGenCharSpace_of_isNoetherian _

/-- The generalized character space, for the extension `S ⊗[R] A → S` of a character
`χ : A →ₐ[R] S`, of the action of `S ⊗[R] A` on `S ⊗[R] M` is the intersection, over any set of
generators `a` of `A`, of the maximal generalized eigenspaces of `a` for the eigenvalue `χ a`. -/
theorem maxGenCharSpace_lsmul_liftEquiv_eq_biInf_of_adjoin_eq_top (χ : A →ₐ[R] S) {s : Set A}
    (hs : Algebra.adjoin R s = ⊤) :
    (TauCeti.CentralBaseChange.lsmul R S A M).maxGenCharSpace (χ.liftEquiv R S A S) =
      ⨅ a ∈ s, End.maxGenEigenspace ((Algebra.lsmul R R M a).baseChange S) (χ a) := by
  rw [maxGenCharSpace_eq_biInf_of_adjoin_eq_top _ (fun a b ↦ (Commute.all a b).map _)
    (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top s hs), iInf_image]
  simp [TauCeti.CentralBaseChange.lsmul_tmul]

/-- If the kernel of `S ⊗[R] A → S` is finitely generated, the generalized `χ`-eigenspace is the
intersection, over any set of generators `a` of `A`, of the maximal generalized eigenspaces of `a`
for the eigenvalue `χ a`. -/
theorem maxGenEigenspace_eq_biInf_of_adjoin_eq_top_of_fg_ker (χ : A →ₐ[R] S)
    (hχ : (RingHom.ker (χ.liftEquiv R S A S : S ⊗[R] A →+* S)).FG) {s : Set A}
    (hs : Algebra.adjoin R s = ⊤) :
    χ.maxGenEigenspace M =
      ⨅ a ∈ s, End.maxGenEigenspace ((Algebra.lsmul R R M a).baseChange S) (χ a) :=
  (χ.maxGenEigenspace_eq_maxGenCharSpace hχ).trans
    (χ.maxGenCharSpace_lsmul_liftEquiv_eq_biInf_of_adjoin_eq_top hs)

/-- For `A` of finite type over `R`, the generalized `χ`-eigenspace is the intersection, over any
set of generators `a` of `A`, of the maximal generalized eigenspaces of `a` for the eigenvalue `χ
a`. -/
theorem maxGenEigenspace_eq_biInf_of_adjoin_eq_top [Algebra.FiniteType R A] (χ : A →ₐ[R] S)
    {s : Set A} (hs : Algebra.adjoin R s = ⊤) :
    χ.maxGenEigenspace M =
      ⨅ a ∈ s, End.maxGenEigenspace ((Algebra.lsmul R R M a).baseChange S) (χ a) :=
  χ.maxGenEigenspace_eq_biInf_of_adjoin_eq_top_of_fg_ker
    χ.fg_ker_liftEquiv_of_finiteType hs

/-- If `S ⊗[R] M` is a Noetherian `S ⊗[R] A`-module, for instance if it is a Noetherian `S`-module,
the generalized `χ`-eigenspace is the intersection, over any set of generators `a` of `A`, of the
maximal generalized eigenspaces of `a` for `χ a`. -/
theorem maxGenEigenspace_eq_biInf_of_adjoin_eq_top_of_isNoetherian
    [IsNoetherian (S ⊗[R] A) (S ⊗[R] M)] (χ : A →ₐ[R] S) {s : Set A} (hs : Algebra.adjoin R s = ⊤) :
    χ.maxGenEigenspace M =
      ⨅ a ∈ s, End.maxGenEigenspace ((Algebra.lsmul R R M a).baseChange S) (χ a) :=
  χ.maxGenEigenspace_eq_maxGenCharSpace_of_isNoetherian.trans
    (χ.maxGenCharSpace_lsmul_liftEquiv_eq_biInf_of_adjoin_eq_top hs)

/-- The generalized `χ`-eigenspace lies in the maximal generalized eigenspace of every `a : A` for
the eigenvalue `χ a`. -/
theorem maxGenEigenspace_le (χ : A →ₐ[R] S) (a : A) :
    χ.maxGenEigenspace M ≤
      End.maxGenEigenspace ((Algebra.lsmul R R M a).baseChange S) (χ a) := by
  refine χ.maxGenEigenspace_le_maxGenCharSpace.trans ?_
  rw [χ.maxGenCharSpace_lsmul_liftEquiv_eq_biInf_of_adjoin_eq_top (Algebra.adjoin_univ R A)]
  exact iInf₂_le a (Set.mem_univ a)

/-- If `s` generates `A`, a vector on which every `a ∈ s` acts by the scalar `χ a` lies in the
generalized `χ`-eigenspace. -/
theorem biInf_eigenspace_le_maxGenEigenspace_of_adjoin_eq_top (χ : A →ₐ[R] S) {s : Set A}
    (hs : Algebra.adjoin R s = ⊤) :
    ⨅ a ∈ s, End.eigenspace ((Algebra.lsmul R R M a).baseChange S) (χ a) ≤
      χ.maxGenEigenspace M := by
  intro x hx
  simp only [Submodule.mem_iInf, End.mem_eigenspace_iff] at hx
  rw [mem_maxGenEigenspace_iff_mem_primaryComponent]
  refine (Ideal.primaryComponent_mem _ _ _).mpr ⟨1, ?_⟩
  rw [pow_one, χ.ker_liftEquiv_eq_span_of_adjoin_eq_top hs,
    ← Submodule.torsionBySet_eq_torsionBySet_span, Submodule.mem_torsionBySet_iff]
  rintro ⟨_, a, ha, rfl⟩
  simp [sub_smul, TauCeti.CentralBaseChange.smul_def, TauCeti.CentralBaseChange.lsmul_tmul,
    hx a ha]

/-- An `A`-linear map carries the generalized `χ`-eigenspace of `M` into that of `N`. -/
theorem _root_.LinearMap.baseChange_mem_maxGenEigenspace {N : Type*} [AddCommMonoid N] [Module R N]
    [Module A N] [IsScalarTower R A N] {χ : A →ₐ[R] S} (g : M →ₗ[A] N) {x : S ⊗[R] M}
    (hx : x ∈ χ.maxGenEigenspace M) :
    (g.restrictScalars R).baseChange S x ∈ χ.maxGenEigenspace N := by
  rw [mem_maxGenEigenspace_iff_mem_primaryComponent] at hx ⊢
  simpa only [TauCeti.CentralBaseChange.coe_map, LinearMap.baseChange_eq_lTensor] using
    Ideal.primaryComponent_map_mem _ (TauCeti.CentralBaseChange.map S g) ⟨x, hx⟩

/-- The generalized `χ`-eigenspace is stable under the action of `A`. -/
theorem maxGenEigenspace_le_comap (χ : A →ₐ[R] S) (a : A) :
    χ.maxGenEigenspace M ≤
      (χ.maxGenEigenspace M).comap ((Algebra.lsmul R R M a).baseChange S) := by
  have h : (Algebra.lsmul R A M a).restrictScalars R = Algebra.lsmul R R M a := by ext; simp
  intro x hx
  rw [Submodule.mem_comap, ← h]
  exact (Algebra.lsmul R A M a).baseChange_mem_maxGenEigenspace hx

/-- For a character with values in the base ring `R`, the generalized `χ`-eigenspace corresponds
under `R ⊗[R] M ≃ M` to the primary component of `ker χ` in `M`. -/
theorem map_lid_maxGenEigenspace {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] (χ : A →ₐ[R] R) :
    (χ.maxGenEigenspace M).map (TensorProduct.lid R M).toLinearMap =
      ((RingHom.ker (χ : A →+* R)).primaryComponent M).restrictScalars R := by
  have hker : RingHom.ker (χ.liftEquiv R R A R : R ⊗[R] A →+* R) =
      (RingHom.ker (χ : A →+* R)).map
        (Algebra.TensorProduct.includeRight : A →ₐ[R] R ⊗[R] A).toRingHom := by
    rw [ker_liftEquiv_eq_span_of_adjoin_eq_top _ (Algebra.adjoin_univ R A),
      χ.ker_eq_span_image_sub_algebraMap_of_adjoin_eq_top (Algebra.adjoin_univ R A),
      Ideal.map_span, Set.image_image]
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_sub, TensorProduct.smul_tmul']
  have h := (TensorProduct.isBaseChange R M R).restrictScalars_primaryComponent_map_of_projective
    (φ := (Algebra.TensorProduct.includeRight : A →ₐ[R] R ⊗[R] A).toRingHom)
    (fun a m ↦ by simp) (RingHom.ker (χ : A →+* R))
  rw [maxGenEigenspace_def, hker, h, Submodule.map_span, ← Set.image_comp]
  have hid : (TensorProduct.lid R M).toLinearMap ∘ TensorProduct.mk R R M 1 = id := by ext; simp
  rw [hid, Set.image_id, ← Submodule.coe_restrictScalars R, Submodule.span_eq]

/-- For `A` of finite type and a character with values in the base ring `R`, the generalized
`χ`-eigenspace corresponds, under `R ⊗[R] M ≃ M`, to the intersection, over any set of generators
`a` of `A`, of the maximal generalized eigenspaces in `M` of `a` for the eigenvalue `χ a`. -/
theorem map_lid_maxGenEigenspace_eq_biInf_of_adjoin_eq_top {R A M : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Algebra.FiniteType R A] (χ : A →ₐ[R] R) {s : Set A} (hs : Algebra.adjoin R s = ⊤) :
    (χ.maxGenEigenspace M).map (TensorProduct.lid R M).toLinearMap =
      ⨅ a ∈ s, End.maxGenEigenspace (Algebra.lsmul R R M a) (χ a) := by
  rw [map_lid_maxGenEigenspace,
    restrictScalars_primaryComponent_ker_eq_maxGenCharSpace χ χ.fg_ker_of_finiteType,
    maxGenCharSpace_eq_biInf_of_adjoin_eq_top _ (fun a b ↦ (Commute.all a b).map _) hs]

end Def

section Independence

variable {M : Type*} [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- If `S` is a domain and `S ⊗[R] M` is torsion-free over `S`, the generalized eigenspaces of
distinct characters `A →ₐ[R] S` are independent. -/
theorem iSupIndep_maxGenEigenspace [IsDomain S] [IsTorsionFree S (S ⊗[R] M)] :
    iSupIndep fun χ : A →ₐ[R] S ↦ χ.maxGenEigenspace M :=
  ((iSupIndep_maxGenCharSpace (TauCeti.CentralBaseChange.lsmul R S A M)
    fun a b ↦ (Commute.all a b).map _).comp (liftEquiv R S A S).injective).mono
      maxGenEigenspace_le_maxGenCharSpace

/-- Let `K` be a field such that `K ⊗[R] M` is finite-dimensional. If the elements of a set of
generators of `A` act triangularizably on `K ⊗[R] M`, then `K ⊗[R] M` is the internal direct sum of
the generalized eigenspaces of the characters `A →ₐ[R] K`. -/
theorem isInternal_maxGenEigenspace {K : Type*} [Field K] [Algebra R K]
    [FiniteDimensional K (K ⊗[R] M)] [DecidableEq (A →ₐ[R] K)] {s : Set A}
    (hs : Algebra.adjoin R s = ⊤)
    (htri : ∀ a ∈ s, ⨆ μ, End.maxGenEigenspace ((Algebra.lsmul R R M a).baseChange K) μ = ⊤) :
    DirectSum.IsInternal fun χ : A →ₐ[R] K ↦ χ.maxGenEigenspace M := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨iSupIndep_maxGenEigenspace, ?_⟩
  simp_rw [maxGenEigenspace_eq_maxGenCharSpace_of_isNoetherian]
  rw [(liftEquiv R K A K).iSup_comp (g := fun ψ : K ⊗[R] A →ₐ[K] K ↦
    (TauCeti.CentralBaseChange.lsmul R K A M).maxGenCharSpace ψ)]
  have hcomm (a b : K ⊗[R] A) := (Commute.all a b).map (TauCeti.CentralBaseChange.lsmul R K A M)
  refine iSup_maxGenCharSpace_eq_top _ hcomm
    (iSup_maxGenEigenspace_apply_eq_top_of_adjoin_eq_top _ hcomm
      (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top s hs) ?_)
  rintro _ ⟨a, ha, rfl⟩
  simpa only [TauCeti.CentralBaseChange.lsmul_tmul, one_smul] using htri a ha

/-- If `K` is an algebraically closed field and `K ⊗[R] M` is finite-dimensional, then `K ⊗[R] M` is
the internal direct sum of the generalized eigenspaces of the characters `A →ₐ[R] K`. -/
theorem isInternal_maxGenEigenspace_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    [Algebra R K] [FiniteDimensional K (K ⊗[R] M)] [DecidableEq (A →ₐ[R] K)] :
    DirectSum.IsInternal fun χ : A →ₐ[R] K ↦ χ.maxGenEigenspace M :=
  isInternal_maxGenEigenspace (Algebra.adjoin_univ R A) fun _ _ ↦
    End.iSup_maxGenEigenspace_eq_top _

end Independence

section Tower

variable (T : Type*) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  {M : Type*} [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Extension of the coefficients for generalized eigenspaces, given that for the primary component
of the kernel of `S ⊗[R] A → S`. -/
private theorem maxGenEigenspace_toAlgHom_comp_aux (χ : A →ₐ[R] S)
    (h : (((RingHom.ker (χ.liftEquiv R S A S : S ⊗[R] A →+* S)).map
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R S T) (AlgHom.id R A) :
          S ⊗[R] A →+* T ⊗[R] A)).primaryComponent (T ⊗[R] M)).restrictScalars T =
      Submodule.span T (AlgebraTensorModule.map (Algebra.linearMap S T)
        (LinearMap.id (R := R) (M := M)) ''
          (RingHom.ker (χ.liftEquiv R S A S : S ⊗[R] A →+* S)).primaryComponent (S ⊗[R] M))) :
    ((IsScalarTower.toAlgHom R S T).comp χ).maxGenEigenspace M =
      ((χ.maxGenEigenspace M).baseChange T).map
        (AlgebraTensorModule.cancelBaseChange R S T T M).toLinearMap := by
  have hf : (IsScalarTower.toAlgHom R S T).toLinearMap.rTensor M =
      (AlgebraTensorModule.map (Algebra.linearMap S T) (LinearMap.id (R := R) (M := M))
        ).restrictScalars R := by
    ext
    simp
  rw [Submodule.map_cancelBaseChange_baseChange, maxGenEigenspace_def, maxGenEigenspace_def,
    ker_liftEquiv_toAlgHom_comp, Submodule.coe_restrictScalars, hf, LinearMap.coe_restrictScalars,
    h]

/-- **Generalized eigenspaces commute with extension of the coefficients.** Let `R → S → T` be a
tower with `T` projective over `S`, for instance a tower of fields. The generalized eigenspace of `χ
: A →ₐ[R] S`, viewed as a character with values in `T`, is the extension of scalars to `T` of the
generalized `χ`-eigenspace, inside `T ⊗[S] (S ⊗[R] M) ≃ T ⊗[R] M`. -/
theorem maxGenEigenspace_toAlgHom_comp [Module.Projective S T] (χ : A →ₐ[R] S) :
    ((IsScalarTower.toAlgHom R S T).comp χ).maxGenEigenspace M =
      ((χ.maxGenEigenspace M).baseChange T).map
        (AlgebraTensorModule.cancelBaseChange R S T T M).toLinearMap :=
  χ.maxGenEigenspace_toAlgHom_comp_aux T <| (isBaseChange_tensorProduct_map T
    (IsBaseChange.linearMap S T)).restrictScalars_primaryComponent_map_of_projective
      (TauCeti.CentralBaseChange.algebraTensorModuleMap_linearMap_smul T) _

/-- If the kernel of `S ⊗[R] A → S` is finitely generated, generalized eigenspaces commute with flat
extension of the coefficients, for instance with passage from a domain `S` to its fraction field.
See `AlgHom.maxGenEigenspace_toAlgHom_comp` for projective extensions and arbitrary `A`. -/
theorem maxGenEigenspace_toAlgHom_comp_of_flat_of_fg_ker [Module.Flat S T] (χ : A →ₐ[R] S)
    (hχ : (RingHom.ker (χ.liftEquiv R S A S : S ⊗[R] A →+* S)).FG) :
    ((IsScalarTower.toAlgHom R S T).comp χ).maxGenEigenspace M =
      ((χ.maxGenEigenspace M).baseChange T).map
        (AlgebraTensorModule.cancelBaseChange R S T T M).toLinearMap :=
  χ.maxGenEigenspace_toAlgHom_comp_aux T <| (isBaseChange_tensorProduct_map T
    (IsBaseChange.linearMap S T)).restrictScalars_primaryComponent_map_of_flat
      (TauCeti.CentralBaseChange.algebraTensorModuleMap_linearMap_smul T) hχ

/-- For `A` of finite type, generalized eigenspaces commute with flat extension of the coefficients.
See `AlgHom.maxGenEigenspace_toAlgHom_comp` for projective extensions and arbitrary `A`. -/
theorem maxGenEigenspace_toAlgHom_comp_of_flat [Module.Flat S T] [Algebra.FiniteType R A]
    (χ : A →ₐ[R] S) :
    ((IsScalarTower.toAlgHom R S T).comp χ).maxGenEigenspace M =
      ((χ.maxGenEigenspace M).baseChange T).map
        (AlgebraTensorModule.cancelBaseChange R S T T M).toLinearMap :=
  χ.maxGenEigenspace_toAlgHom_comp_of_flat_of_fg_ker T
    χ.fg_ker_liftEquiv_of_finiteType

end Tower
end BaseChange
end AlgHom
