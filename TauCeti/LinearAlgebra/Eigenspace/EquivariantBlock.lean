/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.Character
public import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.Module.Submodule.RestrictScalars
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Modules occurring in the blocks of a commuting algebra of module endomorphisms

Let `H` be an algebra over a commutative ring `R`, let `V` be an `H`-module, and let
`ρ : A →ₐ[R] Module.End H V` be an action of an `R`-algebra `A` on `V` by `H`-linear endomorphisms.
The generalized character space of `A` for a function `χ : A → R` is an `H`-submodule of `V`, called
the *block* of `V` for `χ`. An `H`-module `M` *occurs* in this block if there is a nonzero
`H`-linear map from `M` to the block. If `M` is simple, then such a map is an embedding.

The algebra `A` also acts on the multiplicity space `M →ₗ[H] V`, by composition. If `M` is finitely
generated, then the maps from `M` to the block for `χ` form the generalized character space of the
multiplicity space for `χ`. The following results hold without this finiteness assumption.

* The multiplicity spaces of `M` in the blocks for different characters are independent. So a module
  of multiplicity one occurs in the block of at most one character. In general a module can occur in
  more than one block.
* If the operators `ρ a` commute with each other, then over an algebraically closed field, a
  multiplicity space of finite dimension is the direct sum of the multiplicity spaces in the blocks.
  So the multiplicities add up, and a module with a nonzero map to `V` occurs in at least one block.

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

* `AlgHom.isInternal_maxGenCharSubmodule_of_isAlgClosed`: the decomposition into blocks.
* `AlgHom.occursAt_iff_exists_injective`: a simple module occurs in a block if and only if it embeds
  in the block.
* `AlgHom.mem_maxGenCharSpace_linearMap_iff`: for finitely generated `M`, the maps to the block are
  the generalized character space of the multiplicity space.
* `AlgHom.OccursAt.apply_eq`: if an operator `ρ a` is the action of an element `z` of `H`, then `z`
  can act on a module that occurs in the block for `χ` only by the scalar `χ a`.
* `AlgHom.finsum_finrank_linearMap_maxGenCharSubmodule`: the multiplicities in the blocks add up.
* `AlgHom.exists_occursAt` and `AlgHom.OccursAt.eq_of_finrank_eq_one`: existence of a block, and its
  uniqueness for multiplicity one.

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

section Domain

variable [IsDomain R] [IsTorsionFree R V]

/-- If a nonzero vector of the block for `χ` is an eigenvector of `ρ a`, then its eigenvalue is
`χ a`. -/
theorem apply_eq_of_mem_maxGenCharSubmodule {χ : A → R} {v : V}
    (hv : v ∈ ρ.maxGenCharSubmodule χ) (hv₀ : v ≠ 0) {a : A} {c : R} (h : ρ a v = c • v) :
    χ a = c := by
  by_contra hne
  exact hv₀ <| Submodule.disjoint_def.mp
    (disjoint_genEigenspace (Algebra.lsmul R R V (ρ a)) (Ne.symm hne) 1 ⊤) v
    (mem_eigenspace_iff.mpr h) <| maxGenCharSpace_le ((Algebra.lsmul R R V).comp ρ) χ a <|
      ρ.mem_maxGenCharSubmodule_iff_mem_maxGenCharSpace.mp hv

/-- The blocks for the characters of `A` are independent. -/
theorem iSupIndep_maxGenCharSubmodule :
    iSupIndep fun χ : A →ₐ[R] R ↦ ρ.maxGenCharSubmodule χ :=
  (Submodule.iSupIndep_restrictScalars_iff R).mp <| iSupIndep_maxGenCharSpace _

end Domain

/-- Over an algebraically closed field, a finite-dimensional `H`-module is the internal direct sum
of its blocks for the characters of a commuting algebra of `H`-linear endomorphisms. -/
theorem isInternal_maxGenCharSubmodule_of_isAlgClosed {K H A V : Type*} [Field K] [IsAlgClosed K]
    [Ring H] [Algebra K H] [Semiring A] [Algebra K A] [AddCommGroup V] [Module K V] [Module H V]
    [IsScalarTower K H V] [FiniteDimensional K V] [DecidableEq (A →ₐ[K] K)]
    (ρ : A →ₐ[K] Module.End H V) (hρ : ∀ a b, Commute (ρ a) (ρ b)) :
    DirectSum.IsInternal fun χ : A →ₐ[K] K ↦ ρ.maxGenCharSubmodule χ := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨ρ.iSupIndep_maxGenCharSubmodule, Submodule.restrictScalars_injective K H V ?_⟩
  rw [Submodule.restrictScalars_iSup, Submodule.restrictScalars_top]
  exact (isInternal_maxGenCharSpace_of_isAlgClosed _
    fun a b ↦ (hρ a b).map (Algebra.lsmul K K V)).submodule_iSup_eq_top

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
    f ∈ ρ.multiplicitySubmodule M χ ↔ LinearMap.range f ≤ ρ.maxGenCharSubmodule χ := by
  refine ⟨?_, fun hf ↦ ⟨f.codRestrict _ fun m ↦ hf (LinearMap.mem_range_self f m), rfl⟩⟩
  rintro ⟨g, rfl⟩
  exact (LinearMap.range_comp_le_range g _).trans (Submodule.range_subtype _).le

variable (M) in
/-- The `H`-linear maps from `M` to the block of `V` for `χ` are the elements of
`multiplicitySubmodule`. -/
noncomputable def multiplicitySubmoduleEquiv (χ : A → R) :
    (M →ₗ[H] ρ.maxGenCharSubmodule χ) ≃ₗ[R] ρ.multiplicitySubmodule M χ :=
  LinearEquiv.ofInjective _ (Submodule.injective_subtype _).injective_linearMapComp_left

@[simp]
theorem coe_multiplicitySubmoduleEquiv_apply (χ : A → R) (f : M →ₗ[H] ρ.maxGenCharSubmodule χ) :
    (ρ.multiplicitySubmoduleEquiv M χ f : M →ₗ[H] V) =
      (ρ.maxGenCharSubmodule χ).subtype ∘ₗ f :=
  (rfl)

variable (M) in
/-- The submodules of the maps from `M` to the blocks for the characters of `A` are independent. -/
theorem iSupIndep_multiplicitySubmodule [IsDomain R] [IsTorsionFree R V] :
    iSupIndep fun χ : A →ₐ[R] R ↦ ρ.multiplicitySubmodule M χ := by
  refine iSupIndep_def.mpr fun χ ↦ Submodule.disjoint_def.mpr fun f hf hf' ↦ ?_
  ext m
  refine Submodule.disjoint_def.mp
    (iSupIndep_def.mp (iSupIndep_maxGenCharSpace ((Algebra.lsmul R R V).comp ρ)) χ) (f m)
    (ρ.mem_multiplicitySubmodule.mp hf (LinearMap.mem_range_self f m)) ?_
  -- Evaluation at `m` sends the maps to a block to the block.
  have hle : ⨆ ψ : A →ₐ[R] R, ⨆ _ : ψ ≠ χ, ρ.multiplicitySubmodule M ψ ≤
      (⨆ ψ : A →ₐ[R] R, ⨆ _ : ψ ≠ χ, ((Algebra.lsmul R R V).comp ρ).maxGenCharSpace ψ).comap
        (LinearMap.applyₗ' R m) :=
    iSup₂_le fun ψ hψ g hg ↦ Submodule.mem_iSup_of_mem ψ <| Submodule.mem_iSup_of_mem hψ <|
      ρ.mem_multiplicitySubmodule.mp hg (LinearMap.mem_range_self g m)
  exact hle hf'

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

/-- `M` occurs in the block for `χ` if and only if there is a nonzero `H`-linear map from `M` to
the block. -/
theorem occursAt_iff_nontrivial :
    ρ.OccursAt χ M ↔ Nontrivial (M →ₗ[H] ρ.maxGenCharSubmodule χ) := by
  rw [nontrivial_iff_exists_ne 0]
  refine ⟨fun ⟨f, hf, hle⟩ ↦ ⟨f.codRestrict _ fun m ↦ hle ⟨m, rfl⟩, fun h ↦ hf ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨Submodule.subtype _ ∘ₗ f, fun h ↦ hf ?_, ?_⟩⟩
  · rw [← LinearMap.subtype_comp_codRestrict f _ fun m ↦ hle ⟨m, rfl⟩, h, LinearMap.comp_zero]
  · exact LinearMap.cancel_left (Submodule.injective_subtype _) |>.mp
      (h.trans (LinearMap.comp_zero _).symm)
  · exact (LinearMap.range_comp_le_range _ _).trans (Submodule.range_subtype _).le

/-- A simple module occurs in the block for `χ` if and only if it embeds in the block. -/
theorem occursAt_iff_exists_injective [IsSimpleModule H M] :
    ρ.OccursAt χ M ↔
      ∃ f : M →ₗ[H] V, Function.Injective f ∧ LinearMap.range f ≤ ρ.maxGenCharSubmodule χ := by
  have := IsSimpleModule.nontrivial H M
  refine exists_congr fun f ↦ and_congr_left fun _ ↦
    ⟨LinearMap.injective_of_ne_zero, fun hf h ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm (hf (by simp [h]))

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
  · exact LinearMap.ext fun m ↦ hinj (by simpa using LinearMap.congr_fun h0 m)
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

/-- If the multiplicity space is Noetherian, then `M` occurs in only finitely many blocks. This
applies if `M` is finitely generated over `H` and `V` is Noetherian over `R`, by
`TauCeti.isNoetherian_linearMap_of_finite`. -/
theorem finite_setOf_occursAt [IsDomain R] [IsTorsionFree R V] [IsNoetherian R (M →ₗ[H] V)] :
    {χ : A →ₐ[R] R | ρ.OccursAt χ M}.Finite := by
  simp only [occursAt_iff_multiplicitySubmodule_ne_bot]
  exact WellFoundedGT.finite_ne_bot_of_iSupIndep (ρ.iSupIndep_multiplicitySubmodule M)

/-- A module of multiplicity one in `V` occurs in the block of at most one character of `A`. -/
theorem OccursAt.eq_of_finrank_eq_one [IsDomain R] [IsTorsionFree R V]
    (hM : finrank R (M →ₗ[H] V) = 1) {χ ψ : A →ₐ[R] R} (hχ : ρ.OccursAt χ M)
    (hψ : ρ.OccursAt ψ M) : χ = ψ := by
  obtain ⟨f, hf, hfχ⟩ := hχ
  obtain ⟨g, hg, hgψ⟩ := hψ
  by_contra hne
  -- The lines of `f` and `g` are independent, so the multiplicity is at least two.
  have hdisj := (ρ.iSupIndep_multiplicitySubmodule M).pairwiseDisjoint hne
  have hli : LinearIndependent R ![f, g] := LinearIndependent.pair_iff.mpr fun s t hst ↦ by
    have hs : s • f = 0 := Submodule.disjoint_def.mp hdisj _
      (Submodule.smul_mem _ s (ρ.mem_multiplicitySubmodule.mpr hfχ)) <| by
        rw [eq_neg_of_add_eq_zero_left hst]
        exact neg_mem (Submodule.smul_mem _ t (ρ.mem_multiplicitySubmodule.mpr hgψ))
    have ht : t • g = 0 := by rwa [hs, zero_add] at hst
    exact ⟨(smul_eq_zero.mp hs).resolve_right hf, (smul_eq_zero.mp ht).resolve_right hg⟩
  have hcard := hli.cardinal_lift_le_rank
  rw [rank_eq_one_iff_finrank_eq_one.mpr hM] at hcard
  simp at hcard

end Occurs

section Field

variable {K H A V M : Type*} [Field K] [Ring H] [Algebra K H] [Semiring A] [Algebra K A]
  [AddCommGroup V] [Module K V] [Module H V] [IsScalarTower K H V]
  [AddCommGroup M] [Module H M] {ρ : A →ₐ[K] Module.End H V}

variable (M) in
/-- Over an algebraically closed field, a multiplicity space of finite dimension is the internal
direct sum of the submodules of the maps to the blocks. -/
theorem isInternal_multiplicitySubmodule_of_isAlgClosed [IsAlgClosed K]
    [FiniteDimensional K (M →ₗ[H] V)] [DecidableEq (A →ₐ[K] K)]
    (hρ : ∀ a b, Commute (ρ a) (ρ b)) :
    DirectSum.IsInternal fun χ : A →ₐ[K] K ↦ ρ.multiplicitySubmodule M χ := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨ρ.iSupIndep_multiplicitySubmodule M, eq_top_iff.mpr ?_⟩
  rw [← (isInternal_maxGenCharSpace_of_isAlgClosed ((Algebra.lsmul K K (M →ₗ[H] V)).comp ρ)
    fun a b ↦ (hρ a b).map (Algebra.lsmul K K (M →ₗ[H] V))).submodule_iSup_eq_top]
  exact iSup_mono fun χ _ hf ↦ ρ.mem_multiplicitySubmodule.mpr (ρ.range_le_maxGenCharSubmodule hf)

variable (M) in
/-- **The multiplicity is the sum of the multiplicities in the blocks**, over an algebraically
closed field and for a multiplicity space of finite dimension. -/
theorem finsum_finrank_linearMap_maxGenCharSubmodule [IsAlgClosed K]
    [FiniteDimensional K (M →ₗ[H] V)] (hρ : ∀ a b, Commute (ρ a) (ρ b)) :
    ∑ᶠ χ : A →ₐ[K] K, finrank K (M →ₗ[H] ρ.maxGenCharSubmodule χ) = finrank K (M →ₗ[H] V) := by
  classical
  simp only [(ρ.multiplicitySubmoduleEquiv M _).finrank_eq]
  exact TauCeti.finsum_finrank_eq_finrank_of_isInternal
    (isInternal_multiplicitySubmodule_of_isAlgClosed M hρ)

/-- Over an algebraically closed field, a module with a nonzero multiplicity space of finite
dimension occurs in the block of at least one character of `A`. -/
theorem exists_occursAt [IsAlgClosed K] [FiniteDimensional K (M →ₗ[H] V)]
    [Nontrivial (M →ₗ[H] V)] (hρ : ∀ a b, Commute (ρ a) (ρ b)) :
    ∃ χ : A →ₐ[K] K, ρ.OccursAt χ M := by
  classical
  by_contra! h
  have htop := (isInternal_multiplicitySubmodule_of_isAlgClosed M hρ).submodule_iSup_eq_top
  simp only [occursAt_iff_multiplicitySubmodule_ne_bot, not_not] at h
  simp [h] at htop

end Field

end AlgHom
