/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.Character
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Topology.Algebra.Module.FGContinuous.Basic
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Module.Submodule.RestrictScalars
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Eigenspace.Separation
import TauCeti.LinearAlgebra.LinearMap.Submodule
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Modules occurring in the blocks of an algebra of module endomorphisms

Let `H` be an algebra over a commutative ring `R`, let `V` be an `H`-module, and let
`ρ : A →ₐ[R] Module.End H V` be an action of an `R`-algebra `A` on `V` by `H`-linear endomorphisms.
The generalized character space of `A` for a function `χ : A → R` is an `H`-submodule of `V`, called
the *block* of `V` for `χ`. An `H`-module `M` *occurs* in this block if there is a nonzero
`H`-linear map from `M` to the block. If `M` is simple, then such a map is an embedding.

The algebra `A` also acts on the multiplicity space `M →ₗ[H] V`, by composition. If `M` is finitely
generated, then the maps from `M` to the block for `χ` form the generalized character space of the
multiplicity space for `χ`. The following results hold without this finiteness assumption.

* If `R` is a domain and `V` is torsion-free over `R`, then the multiplicity spaces of `M` in the
  blocks for different characters are independent. So a module of multiplicity at most one occurs in
  the block of at most one character. In general a module can occur in more than one block.
* Let `R` be a field, and let the multiplicity space have finite dimension. If the operators `ρ a`
  commute with each other and act triangularizably on the multiplicity space, then it is the direct
  sum of the multiplicity spaces in the blocks. So the multiplicities add up, and a module with a
  nonzero map to `V` occurs in at least one block. Over an algebraically closed field all operators
  on a space of finite dimension are triangularizable.

The block is defined with generalized eigenvectors. The multiplicity of `M` in the joint eigenspace
for `χ` can be smaller than the multiplicity in the block.

The typical example is the space of cusp forms of level `U`, with the full Hecke algebra of level
`U` for `H` and the algebra of excursion operators for `A`.

## Main definitions

* `AlgHom.maxGenCharSubmodule`: the block of `V` for `χ`, as an `H`-submodule.
* `AlgHom.OccursAt`: the relation that an `H`-module occurs in the block for `χ`.
* `AlgHom.multiplicitySubmodule`: the submodule of the maps from `M` to the block, in the
  multiplicity space.

## Main results

* `AlgHom.isInternal_maxGenCharSubmodule`: the decomposition into blocks, for commuting
  triangularizable operators on a space of finite dimension.
* `AlgHom.exists_fin_isInternal_maxGenCharSubmodule`: let `R` be a domain and `V` torsion-free over
  `R`. If `V` is Noetherian over `H` and spanned by its blocks, then it is the direct sum of
  finitely many nonzero blocks.
* `AlgHom.map_maxGenCharSubmodule_of_surjective`: let `R` be a domain and `W` torsion-free over `R`.
  If the blocks span `V`, then an equivariant surjection `V → W` maps each block onto the block for
  the same character.
* `AlgHom.occursAt_iff_exists_injective`: a simple module occurs in a block if and only if it embeds
  in the block.
* `AlgHom.mem_maxGenCharSpace_linearMap_iff`: for finitely generated `M`, the maps to the block are
  the generalized character space of the multiplicity space.
* `AlgHom.OccursAt.apply_eq`: let `R` be a domain and `V` torsion-free over `R`. If an operator
  `ρ a` is the action of an element `z` of `H`, then `z` can act on a module that occurs in the
  block for `χ` only by the scalar `χ a`.
* `AlgHom.OccursAt.eq_of_rank_le_one`: if `R` is a domain and `V` is torsion-free over `R`, then a
  module of multiplicity at most one occurs in the block of at most one character.
* `AlgHom.finsum_finrank_linearMap_maxGenCharSubmodule` and `AlgHom.exists_occursAt`: for commuting
  operators that act triangularizably on a multiplicity space of finite dimension, the
  multiplicities in the blocks add up, and a module with a nonzero map to `V` occurs in a block.
* `AlgHom.exists_domRestrict_maxGenCharSubmodule_ne_zero`: if the blocks span `V`, then a nonzero
  map from `V` to `M` is nonzero on a block.
* `AlgHom.apply_eq_of_domRestrict_maxGenCharSubmodule_ne_zero`: let `R` be a domain and `M`
  torsion-free over `R`. If a map from `V` to `M` is nonzero on the block for `χ`, then `χ` gives
  the eigenvalues on `M`.
* `AlgHom.fgContinuous_apply_of_mem_maxGenCharSubmodule`: over a field, if a family of operators is
  FG-continuous on a nonzero vector of the block for a character, then so are the values of the
  character.

The span of the blocks, the decomposition into blocks, the sum of the multiplicities and the
existence of a block also have versions over an algebraically closed field, with the suffix
`_of_isAlgClosed`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, <https://arxiv.org/abs/2311.15300>, Section 3.1.
-/

public section

open Module End

namespace AlgHom

section Block

variable {R H A V W : Type*} [CommRing R] [Ring H] [Algebra R H] [Semiring A] [Algebra R A]
  [AddCommGroup V] [Module R V] [Module H V] [IsScalarTower R H V]
  [AddCommGroup W] [Module R W] [Module H W] [IsScalarTower R H W]
  (ρ : A →ₐ[R] Module.End H V)

/-- Let the algebra `Module.End H V` act on `X`. A power of `ρ a - r` acts on `X` as the power of
the difference of the actions. -/
private theorem lsmul_comp_sub_smul_one_pow (X : Type*) [AddCommGroup X] [Module R X]
    [Module (Module.End H V) X] [IsScalarTower R (Module.End H V) X] (a : A) (r : R) (k : ℕ) :
    (((Algebra.lsmul R R X).comp ρ) a - r • 1) ^ k = Algebra.lsmul R R X ((ρ a - r • 1) ^ k) := by
  simp

/-- The **block** of an `H`-module `V` for a function `χ : A → R`, where the algebra `A` acts on `V`
by `H`-linear endomorphisms: the generalized character space of `A` for `χ`, as an `H`-submodule. -/
def maxGenCharSubmodule (χ : A → R) : Submodule H V where
  __ := ((Algebra.lsmul R R V).comp ρ).maxGenCharSpace χ
  smul_mem' h _ hv :=
    -- The action of `h` on `V` commutes with the operators `ρ a`.
    maxGenCharSpace_le_comap (f := Algebra.lsmul R R V h) (fun a v ↦ (map_smul (ρ a) h v).symm) χ hv

/-- After restriction of scalars to `R`, the block is the generalized character space. -/
@[simp]
theorem restrictScalars_maxGenCharSubmodule (χ : A → R) :
    (ρ.maxGenCharSubmodule χ).restrictScalars R =
      ((Algebra.lsmul R R V).comp ρ).maxGenCharSpace χ :=
  (rfl)

/-- The block and the generalized character space have the same elements. -/
theorem mem_maxGenCharSubmodule_iff_mem_maxGenCharSpace {χ : A → R} {v : V} :
    v ∈ ρ.maxGenCharSubmodule χ ↔ v ∈ ((Algebra.lsmul R R V).comp ρ).maxGenCharSpace χ :=
  (Iff.rfl)

/-- A vector lies in the block for `χ` when a power of `ρ a - χ a` kills it, for each `a`. -/
@[simp]
theorem mem_maxGenCharSubmodule {χ : A → R} {v : V} :
    v ∈ ρ.maxGenCharSubmodule χ ↔ ∀ a, ∃ k : ℕ, ((ρ a - χ a • 1) ^ k) v = 0 := by
  simp only [mem_maxGenCharSubmodule_iff_mem_maxGenCharSpace, mem_maxGenCharSpace,
    lsmul_comp_sub_smul_one_pow, Algebra.lsmul_apply, Module.End.smul_def]

/-- An `H`-linear map that commutes with the actions of `A` sends blocks to blocks. -/
theorem maxGenCharSubmodule_le_comap {ρ : A →ₐ[R] Module.End H V} {σ : A →ₐ[R] Module.End H W}
    {φ : V →ₗ[H] W} (hφ : ∀ a v, φ (ρ a v) = σ a (φ v)) (χ : A → R) :
    ρ.maxGenCharSubmodule χ ≤ (σ.maxGenCharSubmodule χ).comap φ :=
  maxGenCharSpace_le_comap (f := φ.restrictScalars R) hφ χ

/-- If the element `z` of `H` acts on `V` as the operator `ρ a`, then the block for `χ` lies in the
maximal generalized eigenspace of `z` for the eigenvalue `χ a`. -/
theorem maxGenCharSubmodule_le_maxGenEigenspace {a : A} {z : H} (hz : ∀ v : V, z • v = ρ a v)
    (χ : A → R) : (ρ.maxGenCharSubmodule χ).restrictScalars R ≤
      (Algebra.lsmul R R V z).maxGenEigenspace (χ a) := by
  have h : Algebra.lsmul R R V z = Algebra.lsmul R R V (ρ a) := LinearMap.ext hz
  exact h ▸ maxGenCharSpace_le ((Algebra.lsmul R R V).comp ρ) χ a

section Domain

variable [IsDomain R] [IsTorsionFree R V]

/-- Let `R` be a domain and `V` torsion-free over `R`. If a nonzero vector of the block for `χ` is
an eigenvector of `ρ a`, then its eigenvalue is `χ a`. -/
theorem apply_eq_of_mem_maxGenCharSubmodule {χ : A → R} {v : V}
    (hv : v ∈ ρ.maxGenCharSubmodule χ) (hv₀ : v ≠ 0) {a : A} {c : R} (h : ρ a v = c • v) :
    χ a = c :=
  apply_eq_of_mem_maxGenCharSpace (ρ.mem_maxGenCharSubmodule_iff_mem_maxGenCharSpace.mp hv) hv₀
    (by simpa using h)

/-- Let `R` be a domain and `V` torsion-free over `R`. The blocks for the characters of `A` are
independent. -/
theorem iSupIndep_maxGenCharSubmodule :
    iSupIndep fun χ : A →ₐ[R] R ↦ ρ.maxGenCharSubmodule χ :=
  (Submodule.iSupIndep_restrictScalars_iff R).mp <| iSupIndep_maxGenCharSpace _

/-- Let `R` be a domain and `V` torsion-free over `R`. If the operator `ρ a` is zero, then `χ a = 0`
for each `χ` with a nonzero block. -/
theorem apply_eq_zero_of_maxGenCharSubmodule_ne_bot {χ : A → R} (hχ : ρ.maxGenCharSubmodule χ ≠ ⊥)
    {a : A} (ha : ρ a = 0) : χ a = 0 := by
  obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).mp hχ
  exact ρ.apply_eq_of_mem_maxGenCharSubmodule hv hv₀ (by simp [ha])

/-- Let `R` be a domain and `V` torsion-free over `R`. If `V` is Noetherian over `H` and spanned by
the blocks for the characters of `A`, then it is the internal direct sum of finitely many nonzero
blocks. They are the blocks for the distinct characters `χ 0, …, χ (n - 1)`, and these are all
characters with a nonzero block. -/
theorem exists_fin_isInternal_maxGenCharSubmodule [IsNoetherian H V]
    (h : ⨆ χ : A →ₐ[R] R, ρ.maxGenCharSubmodule χ = ⊤) :
    ∃ (n : ℕ) (χ : Fin n → A →ₐ[R] R), Function.Injective χ ∧
      Set.range χ = {ψ : A →ₐ[R] R | ρ.maxGenCharSubmodule ψ ≠ ⊥} ∧
      DirectSum.IsInternal fun i ↦ ρ.maxGenCharSubmodule (χ i) := by
  classical
  have := (WellFoundedGT.finite_ne_bot_of_iSupIndep ρ.iSupIndep_maxGenCharSubmodule).to_subtype
  let e := (_root_.Finite.equivFin {χ : A →ₐ[R] R | ρ.maxGenCharSubmodule χ ≠ ⊥}).symm
  have hV : DirectSum.IsInternal fun χ : A →ₐ[R] R ↦ ρ.maxGenCharSubmodule χ :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨ρ.iSupIndep_maxGenCharSubmodule, h⟩
  exact ⟨_, fun i ↦ (e i).val, Subtype.val_injective.comp e.injective,
    (e.surjective.range_comp Subtype.val).trans Subtype.range_coe,
    (DirectSum.isInternal_ne_bot_iff.mpr hV).comp_equiv e⟩

omit [IsTorsionFree R V] in
/-- Let `R` be a domain and `W` torsion-free over `R`. Let `φ : V →ₗ[H] W` be surjective and commute
with the actions of `A`. If the blocks for the characters of `A` span `V`, then each of them maps
onto the block of `W`. -/
theorem map_maxGenCharSubmodule_of_surjective [IsTorsionFree R W] {ρ : A →ₐ[R] Module.End H V}
    {σ : A →ₐ[R] Module.End H W} {φ : V →ₗ[H] W} (hsurj : Function.Surjective φ)
    (hφ : ∀ a v, φ (ρ a v) = σ a (φ v)) (h : ⨆ χ : A →ₐ[R] R, ρ.maxGenCharSubmodule χ = ⊤)
    (χ : A →ₐ[R] R) : (ρ.maxGenCharSubmodule χ).map φ = σ.maxGenCharSubmodule χ :=
  -- The images span, and they lie in independent submodules.
  congrFun ((σ.iSupIndep_maxGenCharSubmodule.le_iff_eq_of_iSup_eq_top (by
    rw [← Submodule.map_iSup, h, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj])).mp
      fun χ ↦ Submodule.map_le_iff_le_comap.mpr (maxGenCharSubmodule_le_comap hφ χ)) χ

end Domain

section Field

variable {K H A V : Type*} [Field K] [Ring H] [Algebra K H] [Semiring A] [Algebra K A]
  [AddCommGroup V] [Module K V] [Module H V] [IsScalarTower K H V] [FiniteDimensional K V]
  [DecidableEq (A →ₐ[K] K)] (ρ : A →ₐ[K] Module.End H V)

omit [DecidableEq (A →ₐ[K] K)] in
/-- If the operators `ρ a` commute with each other and are triangularizable over `K`, then the
blocks for the characters of `A` span a finite-dimensional `H`-module. -/
theorem iSup_maxGenCharSubmodule_eq_top (hρ : ∀ a b, Commute (ρ a) (ρ b))
    (htri : ∀ a, ⨆ μ, (Algebra.lsmul K K V (ρ a)).maxGenEigenspace μ = ⊤) :
    ⨆ χ : A →ₐ[K] K, ρ.maxGenCharSubmodule χ = ⊤ := by
  refine Submodule.restrictScalars_injective K H V ?_
  simpa [Submodule.restrictScalars_iSup] using iSup_maxGenCharSpace_eq_top
    ((Algebra.lsmul K K V).comp ρ) (fun a b ↦ (hρ a b).map (Algebra.lsmul K K V)) htri

omit [DecidableEq (A →ₐ[K] K)] in
/-- Over an algebraically closed field, the blocks for the characters of a commuting algebra of
`H`-linear endomorphisms span a finite-dimensional `H`-module. -/
theorem iSup_maxGenCharSubmodule_eq_top_of_isAlgClosed [IsAlgClosed K]
    (hρ : ∀ a b, Commute (ρ a) (ρ b)) : ⨆ χ : A →ₐ[K] K, ρ.maxGenCharSubmodule χ = ⊤ :=
  ρ.iSup_maxGenCharSubmodule_eq_top hρ fun _ ↦ End.iSup_maxGenEigenspace_eq_top _

/-- If the operators `ρ a` commute with each other and are triangularizable over `K`, then a
finite-dimensional `H`-module is the internal direct sum of its blocks for the characters of
`A`. -/
theorem isInternal_maxGenCharSubmodule (hρ : ∀ a b, Commute (ρ a) (ρ b))
    (htri : ∀ a, ⨆ μ, (Algebra.lsmul K K V (ρ a)).maxGenEigenspace μ = ⊤) :
    DirectSum.IsInternal fun χ : A →ₐ[K] K ↦ ρ.maxGenCharSubmodule χ :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨ρ.iSupIndep_maxGenCharSubmodule, ρ.iSup_maxGenCharSubmodule_eq_top hρ htri⟩

/-- Over an algebraically closed field, a finite-dimensional `H`-module is the internal direct sum
of its blocks for the characters of a commuting algebra of `H`-linear endomorphisms. -/
theorem isInternal_maxGenCharSubmodule_of_isAlgClosed [IsAlgClosed K]
    (hρ : ∀ a b, Commute (ρ a) (ρ b)) :
    DirectSum.IsInternal fun χ : A →ₐ[K] K ↦ ρ.maxGenCharSubmodule χ :=
  ρ.isInternal_maxGenCharSubmodule hρ fun _ ↦ End.iSup_maxGenEigenspace_eq_top _

end Field

end Block

section Occurs

variable {R H A V W M M' : Type*} [CommRing R] [Ring H] [Algebra R H] [Semiring A] [Algebra R A]
  [AddCommGroup V] [Module R V] [Module H V] [IsScalarTower R H V]
  [AddCommGroup W] [Module R W] [Module H W] [IsScalarTower R H W]
  [AddCommGroup M] [Module H M] [AddCommGroup M'] [Module H M']
  (ρ : A →ₐ[R] Module.End H V)

/-- Let `A` act on `M →ₗ[H] V` by composition with the operators `ρ a`. A map in the generalized
character space for `χ` has its range in the block of `V` for `χ`. -/
theorem range_le_maxGenCharSubmodule {χ : A → R} {f : M →ₗ[H] V}
    (hf : f ∈ ((Algebra.lsmul R R (M →ₗ[H] V)).comp ρ).maxGenCharSpace χ) :
    LinearMap.range f ≤ ρ.maxGenCharSubmodule χ := by
  rintro _ ⟨m, rfl⟩
  simp only [mem_maxGenCharSpace, lsmul_comp_sub_smul_one_pow, Algebra.lsmul_apply] at hf
  exact ρ.mem_maxGenCharSubmodule.mpr fun a ↦ (hf a).imp fun k hk ↦ LinearMap.congr_fun hk m

/-- Let `M` be finitely generated over `H`, and let `A` act on `M →ₗ[H] V` by composition with the
operators `ρ a`. A map lies in the generalized character space for `χ` if and only if its range lies
in the block of `V` for `χ`. -/
theorem mem_maxGenCharSpace_linearMap_iff [Module.Finite H M] {χ : A → R} {f : M →ₗ[H] V} :
    f ∈ ((Algebra.lsmul R R (M →ₗ[H] V)).comp ρ).maxGenCharSpace χ ↔
      LinearMap.range f ≤ ρ.maxGenCharSubmodule χ := by
  refine ⟨ρ.range_le_maxGenCharSubmodule, fun hf ↦ ?_⟩
  simp only [mem_maxGenCharSpace, lsmul_comp_sub_smul_one_pow, Algebra.lsmul_apply]
  intro a
  -- One exponent works for all elements of a finite set of generators.
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := H) (M := M)
  choose k hk using fun m ↦ ρ.mem_maxGenCharSubmodule.mp (hf (LinearMap.mem_range_self f m)) a
  exact ⟨s.sup k, LinearMap.ext_on hs fun m hm ↦
    Module.End.pow_map_zero_of_le (Finset.le_sup hm) (hk m)⟩

variable (M) in
/-- The `H`-linear maps from `M` to the block of `V` for `χ`, as a submodule of the multiplicity
space `M →ₗ[H] V`. -/
def multiplicitySubmodule (χ : A → R) : Submodule R (M →ₗ[H] V) :=
  LinearMap.range ((ρ.maxGenCharSubmodule χ).subtype.compRight R (M := M))

@[simp]
theorem mem_multiplicitySubmodule {χ : A → R} {f : M →ₗ[H] V} :
    f ∈ ρ.multiplicitySubmodule M χ ↔ LinearMap.range f ≤ ρ.maxGenCharSubmodule χ :=
  Submodule.mem_range_compRight_subtype

variable (M) in
/-- The `H`-linear maps from `M` to the block of `V` for `χ` are the elements of
`multiplicitySubmodule`. -/
noncomputable def multiplicitySubmoduleEquiv (χ : A → R) :
    (M →ₗ[H] ρ.maxGenCharSubmodule χ) ≃ₗ[R] ρ.multiplicitySubmodule M χ :=
  (ρ.maxGenCharSubmodule χ).compRightSubtypeEquiv R M

@[simp]
theorem coe_multiplicitySubmoduleEquiv_apply (χ : A → R) (f : M →ₗ[H] ρ.maxGenCharSubmodule χ) :
    (ρ.multiplicitySubmoduleEquiv M χ f : M →ₗ[H] V) =
      (ρ.maxGenCharSubmodule χ).subtype ∘ₗ f :=
  Submodule.coe_compRightSubtypeEquiv_apply ..

@[simp]
theorem coe_multiplicitySubmoduleEquiv_symm_apply (χ : A → R) (f : ρ.multiplicitySubmodule M χ)
    (m : M) : ((ρ.multiplicitySubmoduleEquiv M χ).symm f m : V) = (f : M →ₗ[H] V) m :=
  Submodule.coe_compRightSubtypeEquiv_symm_apply ..

variable (M) in
/-- The submodules of the maps from `M` to the blocks for the characters of `A` are independent. -/
theorem iSupIndep_multiplicitySubmodule [IsDomain R] [IsTorsionFree R V] :
    iSupIndep fun χ : A →ₐ[R] R ↦ ρ.multiplicitySubmodule M χ :=
  ρ.iSupIndep_maxGenCharSubmodule.range_compRight_subtype R M

/-- The `H`-module `M` **occurs** in the block of `V` for `χ`: there is a nonzero `H`-linear map
`M → V` with range in the block. -/
def OccursAt (χ : A → R) (M : Type*) [AddCommGroup M] [Module H M] : Prop :=
  ∃ f : M →ₗ[H] V, f ≠ 0 ∧ LinearMap.range f ≤ ρ.maxGenCharSubmodule χ

variable {ρ} {χ : A → R}

/-- `M` occurs in the block for `χ` if a nonzero `H`-linear map `M → V` has its range in the
block. -/
theorem occursAt_iff :
    ρ.OccursAt χ M ↔ ∃ f : M →ₗ[H] V, f ≠ 0 ∧ LinearMap.range f ≤ ρ.maxGenCharSubmodule χ :=
  (Iff.rfl)

/-- A simple module occurs in the block for `χ` if and only if it embeds in the block. -/
theorem occursAt_iff_exists_injective [IsSimpleModule H M] :
    ρ.OccursAt χ M ↔
      ∃ f : M →ₗ[H] V, Function.Injective f ∧ LinearMap.range f ≤ ρ.maxGenCharSubmodule χ := by
  have := IsSimpleModule.nontrivial H M
  exact exists_congr fun f ↦ and_congr_left fun _ ↦
    ⟨LinearMap.injective_of_ne_zero, LinearMap.ne_zero_of_injective⟩

/-- A finitely generated module occurs in the block for `χ` if and only if the multiplicity space
has a nonzero generalized character space for `χ`. -/
theorem occursAt_iff_maxGenCharSpace_ne_bot [Module.Finite H M] :
    ρ.OccursAt χ M ↔ ((Algebra.lsmul R R (M →ₗ[H] V)).comp ρ).maxGenCharSpace χ ≠ ⊥ := by
  simp_rw [Submodule.ne_bot_iff, mem_maxGenCharSpace_linearMap_iff, OccursAt, and_comm]

/-- A block in which a module occurs is nonzero. -/
theorem OccursAt.maxGenCharSubmodule_ne_bot (h : ρ.OccursAt χ M) :
    ρ.maxGenCharSubmodule χ ≠ ⊥ := by
  obtain ⟨f, hf, hle⟩ := h
  exact fun hbot ↦ hf (LinearMap.range_eq_bot.mp (le_bot_iff.mp (hbot ▸ hle)))

/-- If `V` embeds in `W` compatibly with the actions of `H` and `A`, then a module that occurs in a
block of `V` occurs in the block of `W` for the same function. -/
theorem OccursAt.of_injective {σ : A →ₐ[R] Module.End H W} (h : ρ.OccursAt χ M) {φ : V →ₗ[H] W}
    (hinj : Function.Injective φ) (hφ : ∀ a v, φ (ρ a v) = σ a (φ v)) : σ.OccursAt χ M := by
  obtain ⟨f, hf, hle⟩ := h
  refine ⟨φ ∘ₗ f, fun h0 ↦ hf ?_, ?_⟩
  · exact (LinearMap.cancel_left hinj).mp (h0.trans (LinearMap.comp_zero φ).symm)
  · rw [LinearMap.range_comp, Submodule.map_le_iff_le_comap]
    exact hle.trans (maxGenCharSubmodule_le_comap hφ χ)

/-- If a quotient of `M'` occurs in a block, then `M'` occurs in the block. -/
theorem OccursAt.of_surjective (h : ρ.OccursAt χ M) {p : M' →ₗ[H] M}
    (hp : Function.Surjective p) : ρ.OccursAt χ M' := by
  obtain ⟨f, hf, hle⟩ := h
  exact ⟨f ∘ₗ p, fun h0 ↦ hf ((LinearMap.cancel_right hp).mp (by simpa using h0)),
    (LinearMap.range_comp_le_range p f).trans hle⟩

/-- Occurrence in a block depends only on the isomorphism class of the module. -/
theorem occursAt_congr (e : M ≃ₗ[H] M') : ρ.OccursAt χ M ↔ ρ.OccursAt χ M' :=
  ⟨fun h ↦ h.of_surjective (p := e.symm.toLinearMap) e.symm.surjective,
    fun h ↦ h.of_surjective (p := e.toLinearMap) e.surjective⟩

/-- Let `M` occur in the block for `χ`. If the element `z` of `H` acts on `V` as the operator `ρ a`
and on `M` as the scalar `c`, then `c = χ a`. -/
theorem OccursAt.apply_eq [IsDomain R] [IsTorsionFree R V] (h : ρ.OccursAt χ M) {a : A} {z : H}
    {c : R} (hV : ∀ v : V, z • v = ρ a v) (hM : ∀ m : M, z • m = algebraMap R H c • m) :
    χ a = c := by
  obtain ⟨f, hf, hle⟩ := h
  obtain ⟨m, hm⟩ := DFunLike.ne_iff.mp hf
  refine ρ.apply_eq_of_mem_maxGenCharSubmodule (hle (LinearMap.mem_range_self f m)) hm ?_
  rw [← hV, ← map_smul, hM, map_smul, algebraMap_smul]

/-- `M` occurs in the block for `χ` if and only if the submodule of the maps to the block is
nonzero. -/
theorem occursAt_iff_multiplicitySubmodule_ne_bot :
    ρ.OccursAt χ M ↔ ρ.multiplicitySubmodule M χ ≠ ⊥ := by
  simp_rw [Submodule.ne_bot_iff, mem_multiplicitySubmodule, OccursAt, and_comm]

/-- `M` occurs in the block for `χ` if and only if there is a nonzero `H`-linear map from `M` to
the block. -/
theorem occursAt_iff_nontrivial :
    ρ.OccursAt χ M ↔ Nontrivial (M →ₗ[H] ρ.maxGenCharSubmodule χ) := by
  rw [occursAt_iff_multiplicitySubmodule_ne_bot, ← Submodule.nontrivial_iff_ne_bot,
    (ρ.multiplicitySubmoduleEquiv M χ).toEquiv.nontrivial_congr]

variable (ρ M) in
/-- If the multiplicity space is Noetherian, then `M` occurs in only finitely many blocks. This
applies if `M` is finitely generated over `H` and `V` is Noetherian over `R`, by
`TauCeti.isNoetherian_linearMap_of_finite`. -/
theorem finite_setOf_occursAt [IsDomain R] [IsTorsionFree R V] [IsNoetherian R (M →ₗ[H] V)] :
    {χ : A →ₐ[R] R | ρ.OccursAt χ M}.Finite := by
  simp only [occursAt_iff_multiplicitySubmodule_ne_bot]
  exact WellFoundedGT.finite_ne_bot_of_iSupIndep (ρ.iSupIndep_multiplicitySubmodule M)

/-- A module of multiplicity at most one in `V` occurs in the block of at most one character of
`A`. -/
theorem OccursAt.eq_of_rank_le_one [IsDomain R] [IsTorsionFree R V]
    (hM : Module.rank R (M →ₗ[H] V) ≤ 1) {χ ψ : A →ₐ[R] R} (hχ : ρ.OccursAt χ M)
    (hψ : ρ.OccursAt ψ M) : χ = ψ := by
  obtain ⟨f, hf, hfχ⟩ := hχ
  obtain ⟨g, hg, hgψ⟩ := hψ
  by_contra hne
  -- The maps `f` and `g` lie in independent submodules, so the multiplicity is at least two.
  have hli : LinearIndependent R ![f, g] :=
    ((ρ.iSupIndep_multiplicitySubmodule M).comp (f := ![χ, ψ])
      (Matrix.injective_pair_iff_ne.mpr hne)).linearIndependent _
      (by simpa [Fin.forall_fin_two] using ⟨hfχ, hgψ⟩)
      (by simpa [Fin.forall_fin_two] using ⟨hf, hg⟩)
  simpa using hli.cardinal_lift_le_rank.trans (Cardinal.lift_le.mpr hM)

/-! ### Quotients of blocks -/

/-- If the blocks for the characters of `A` span `V`, then a nonzero `H`-linear map from `V` is
nonzero on at least one block. -/
theorem exists_domRestrict_maxGenCharSubmodule_ne_zero
    (h : ⨆ χ : A →ₐ[R] R, ρ.maxGenCharSubmodule χ = ⊤) {g : V →ₗ[H] M} (hg : g ≠ 0) :
    ∃ χ : A →ₐ[R] R, g.domRestrict (ρ.maxGenCharSubmodule χ) ≠ 0 := by
  contrapose! hg
  exact Submodule.hom_ext_of_iSup_eq_top h fun χ v hv ↦ LinearMap.congr_fun (hg χ) ⟨v, hv⟩

/-- Let `R` be a domain and `M` torsion-free over `R`, and let `g : V →ₗ[H] M` be nonzero on the
block for `χ`. If the element `z` of `H` acts on `V` as the operator `ρ a` and on `M` as the scalar
`c`, then `c = χ a`. -/
theorem apply_eq_of_domRestrict_maxGenCharSubmodule_ne_zero [IsDomain R] [Module R M]
    [IsScalarTower R H M] [IsTorsionFree R M] {g : V →ₗ[H] M}
    (hg : g.domRestrict (ρ.maxGenCharSubmodule χ) ≠ 0) {a : A} {z : H} {c : R}
    (hV : ∀ v : V, z • v = ρ a v) (hM : ∀ m : M, z • m = c • m) : χ a = c := by
  obtain ⟨⟨v, hv⟩, hgv⟩ := DFunLike.ne_iff.mp hg
  have h := mapsTo_genEigenspace_of_comp (f := Algebra.lsmul R R V z)
    (g := Algebra.lsmul R R M z) (g.restrictScalars R) (LinearMap.ext fun v ↦ (map_smul g z v).symm)
    (χ a) ⊤ (ρ.maxGenCharSubmodule_le_maxGenEigenspace hV χ hv)
  exact eq_of_mem_genEigenspace_of_apply_eq_smul h hgv (hM (g v))

end Occurs

section Field

variable {K H A V M : Type*} [Field K] [Ring H] [Algebra K H] [Semiring A] [Algebra K A]
  [AddCommGroup V] [Module K V] [Module H V] [IsScalarTower K H V]
  [AddCommGroup M] [Module H M] {ρ : A →ₐ[K] Module.End H V}

variable (M) in
/-- If the operators `ρ a` commute with each other and act triangularizably on a multiplicity space
of finite dimension, then this space is the internal direct sum of the submodules of the maps to the
blocks. -/
theorem isInternal_multiplicitySubmodule [FiniteDimensional K (M →ₗ[H] V)]
    [DecidableEq (A →ₐ[K] K)] (hρ : ∀ a b, Commute (ρ a) (ρ b))
    (htri : ∀ a, ⨆ μ, (Algebra.lsmul K K (M →ₗ[H] V) (ρ a)).maxGenEigenspace μ = ⊤) :
    DirectSum.IsInternal fun χ : A →ₐ[K] K ↦ ρ.multiplicitySubmodule M χ := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨ρ.iSupIndep_multiplicitySubmodule M, eq_top_iff.mpr ?_⟩
  rw [← iSup_maxGenCharSpace_eq_top ((Algebra.lsmul K K (M →ₗ[H] V)).comp ρ)
    (fun a b ↦ (hρ a b).map (Algebra.lsmul K K (M →ₗ[H] V))) htri]
  exact iSup_mono fun χ _ hf ↦ ρ.mem_multiplicitySubmodule.mpr (ρ.range_le_maxGenCharSubmodule hf)

variable (M) in
/-- Over an algebraically closed field, a multiplicity space of finite dimension is the internal
direct sum of the submodules of the maps to the blocks. -/
theorem isInternal_multiplicitySubmodule_of_isAlgClosed [IsAlgClosed K]
    [FiniteDimensional K (M →ₗ[H] V)] [DecidableEq (A →ₐ[K] K)]
    (hρ : ∀ a b, Commute (ρ a) (ρ b)) :
    DirectSum.IsInternal fun χ : A →ₐ[K] K ↦ ρ.multiplicitySubmodule M χ :=
  isInternal_multiplicitySubmodule M hρ fun _ ↦ End.iSup_maxGenEigenspace_eq_top _

variable (M) in
/-- **The multiplicity is the sum of the multiplicities in the blocks**, if the operators `ρ a`
commute with each other and act triangularizably on a multiplicity space of finite dimension. -/
theorem finsum_finrank_linearMap_maxGenCharSubmodule [FiniteDimensional K (M →ₗ[H] V)]
    (hρ : ∀ a b, Commute (ρ a) (ρ b))
    (htri : ∀ a, ⨆ μ, (Algebra.lsmul K K (M →ₗ[H] V) (ρ a)).maxGenEigenspace μ = ⊤) :
    ∑ᶠ χ : A →ₐ[K] K, finrank K (M →ₗ[H] ρ.maxGenCharSubmodule χ) = finrank K (M →ₗ[H] V) := by
  classical
  simp only [(ρ.multiplicitySubmoduleEquiv M _).finrank_eq]
  exact TauCeti.finsum_finrank_eq_finrank_of_isInternal
    (isInternal_multiplicitySubmodule M hρ htri)

variable (M) in
/-- Over an algebraically closed field, the multiplicity is the sum of the multiplicities in the
blocks, for a multiplicity space of finite dimension. -/
theorem finsum_finrank_linearMap_maxGenCharSubmodule_of_isAlgClosed [IsAlgClosed K]
    [FiniteDimensional K (M →ₗ[H] V)] (hρ : ∀ a b, Commute (ρ a) (ρ b)) :
    ∑ᶠ χ : A →ₐ[K] K, finrank K (M →ₗ[H] ρ.maxGenCharSubmodule χ) = finrank K (M →ₗ[H] V) :=
  finsum_finrank_linearMap_maxGenCharSubmodule M hρ fun _ ↦ End.iSup_maxGenEigenspace_eq_top _

/-- If the operators `ρ a` commute with each other and act triangularizably on a nonzero
multiplicity space of finite dimension, then `M` occurs in the block of at least one character of
`A`. -/
theorem exists_occursAt [FiniteDimensional K (M →ₗ[H] V)] [Nontrivial (M →ₗ[H] V)]
    (hρ : ∀ a b, Commute (ρ a) (ρ b))
    (htri : ∀ a, ⨆ μ, (Algebra.lsmul K K (M →ₗ[H] V) (ρ a)).maxGenEigenspace μ = ⊤) :
    ∃ χ : A →ₐ[K] K, ρ.OccursAt χ M := by
  classical
  by_contra! h
  have htop := (isInternal_multiplicitySubmodule M hρ htri).submodule_iSup_eq_top
  simp only [occursAt_iff_multiplicitySubmodule_ne_bot, not_not] at h
  simp [h] at htop

variable (M) in
/-- Over an algebraically closed field, a module with a nonzero multiplicity space of finite
dimension occurs in the block of at least one character of `A`. -/
theorem exists_occursAt_of_isAlgClosed [IsAlgClosed K] [FiniteDimensional K (M →ₗ[H] V)]
    [Nontrivial (M →ₗ[H] V)] (hρ : ∀ a b, Commute (ρ a) (ρ b)) :
    ∃ χ : A →ₐ[K] K, ρ.OccursAt χ M :=
  exists_occursAt hρ fun _ ↦ End.iSup_maxGenEigenspace_eq_top _

/-- **A character is continuous if its operators are continuous on a vector of its block.** Let `v`
be a nonzero vector of the block for the character `χ`. If a family `ρ (s x)` of operators is
FG-continuous on `v`, then `χ (s x)` is FG-continuous in `x`. -/
theorem fgContinuous_apply_of_mem_maxGenCharSubmodule {R X : Type*} [CommSemiring R]
    [TopologicalSpace R] [TopologicalSpace X] [Algebra R K] [Module R V] [IsScalarTower R K V]
    {χ : A →ₐ[K] K} {v : V} (hv : v ∈ ρ.maxGenCharSubmodule χ) (hv₀ : v ≠ 0) {s : X → A}
    (hs : TauCeti.FGContinuous R fun x ↦ ρ (s x) v) :
    TauCeti.FGContinuous R fun x ↦ χ (s x) := by
  obtain ⟨l, hl⟩ := exists_dual_apply_eq_of_mem_maxGenCharSpace _
    (ρ.mem_maxGenCharSubmodule_iff_mem_maxGenCharSpace.mp hv) hv₀
  simp only [← hl]
  exact hs.map (l.restrictScalars R)

end Field

end AlgHom
