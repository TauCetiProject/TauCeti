/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import Mathlib.Algebra.Module.LocalizedModule.Int
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Localization.Submodule
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.Algebra.Module.Lattice.Subspace
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Pi

/-!
# Full submodule lattices

This file provides generic results about full submodules over commutative algebras. It relates
bases and ranks of full submodules to their ambient spaces. It also extends integral linear
equivalences between full submodules to linear equivalences of their ambient modules, and proves
that surjective linear maps preserve full lattices over fraction fields, as do finite
products and translation by a group acting linearly over both scalar rings. Injective linear
maps pull back full lattices over localizations of Noetherian commutative rings. Over a ring
inside a field, the span of a vector spanning the ambient space is a full lattice. The image of a
finite module in a localization at `S` is a full lattice over any localization of the scalars at
`S`, with no field or domain hypothesis. Scalar extension of a free full lattice recovers its
ambient module. Over a discrete valuation ring
with maximal ideal `𝔪`, the maximal ideal and every nonzero scalar of the fraction field
translate submodules as powers of a uniformizer do, so no homothety moves a submodule between
`𝔪 N` and `N` to another
one strictly between them, and a homothety moving `N` strictly inside itself moves it into `𝔪 N`.
Over a principal ideal domain, a full lattice in a space of dimension at most two is spanned by two
vectors. Finally, the stabilizer of a free full lattice `L` in the ambient
automorphism group is the automorphism group of `L`, hence `GL_n` of the coefficients in a basis
of `L`.

## Main declarations

* `Module.Basis.span_range_extendOfIsFullLattice`: the span of an extended lattice basis is the
  lattice.
* `Module.Basis.extendOfIsFullLattice_repr_coe`: the ambient coordinates of a lattice vector are
  the images of its lattice coordinates.
* `Module.Basis.zpow_smul_coe_mem_iff`: for a nonzero nonunit `t` and a basis `b` of a submodule
  `N`, the vector `t ^ k • b i` lies in `N` exactly when `0 ≤ k`.
* `Module.Basis.toAddSubgroup_eq_closure_range_extendOfIsFullLattice`: the additive
  closure of an extended lattice basis is the lattice's underlying additive subgroup.
* `Submodule.IsFullLattice.isFiniteRelIndex`: a full `ℤ`-lattice has finite relative index in
  every `ℤ`-lattice.
* `Submodule.IsFullLattice.relIndex_span_eq_abs_det_mul`: the indices of a full `ℤ`-lattice
  in the `ℤ`-spans of two `ℚ`-bases differ by the determinant of the change of basis.
* `Submodule.toAddSubgroup_submoduleOf`: taking the underlying additive subgroup commutes
  with restricting a submodule to another submodule.
* `Submodule.natCard_quotient_submoduleOf`: the order of `N / (L ∩ N)` is `[N : L]`.
* `Submodule.natCard_quotient_comap_eq_index_range_restrict`: for `g` with `g L ⊆ L`,
  `ker g ⊆ L` and `L ⊆ range g`, `Nat.card (g⁻¹ L / L)` is the index of `g L` in `L` (both `0` if
  infinite); `Submodule.natCard_quotient_comap_eq_index_range_restrict_of_bijective` is the case
  of a bijective `g`.
* `Submodule.isFullLattice_span`: the span of a finite set spanning the ambient module is a full
  lattice; `Module.Basis.isFullLattice_span_range` specializes this to the span of a finite basis.
* `Submodule.isFullLattice_span_singleton`: over a ring inside a field `K`, the span of a vector
  spanning over `K` is a full lattice; `Submodule.isFullLattice_one` is the case of `R` in `K`.
* `Submodule.isFullLattice_comap_of_isLocalization`: pullback of a full lattice along an injective
  linear map over a localization of a Noetherian commutative ring.
* `Submodule.isFullLattice_comap`: the specialization to the total ring of fractions.
* `Submodule.isFullLattice_comap_single`, `Submodule.isFullLattice_map_proj`: a full lattice in
  `ι → A` meets each coordinate line, and projects onto each coordinate, in a full lattice.
* `Submodule.isFullLattice_map_mkQ`: a full lattice projects onto a full lattice in the quotient
  by a subspace.
* `Module.Finite.of_isFullLattice`: a module containing a full lattice is finite.
* `Submodule.finrank_eq_finrank`: a full lattice and its ambient space have the
  same finrank.
* `Submodule.IsLattice.pointwise_smul`, `Submodule.IsFullLattice.pointwise_smul`: a group acting by
  maps linear over both scalar rings moves (full) lattices to (full) lattices.
* `Submodule.IsFullLattice.pi`: the product of a finite family of full lattices is a full lattice.
* `Submodule.IsFullLattice.prod`: the product of two full lattices is a full lattice.
* `Submodule.IsFullLattice.mul`: in an algebra over the fraction field, the product `M N` of two
  full lattices is a full lattice; `Submodule.IsFullLattice.span_singleton_mul` and
  `Submodule.IsFullLattice.mul_span_singleton` multiply a full lattice by a unit on either side.
* `Submodule.IsFullLattice.map`: a linear equivalence sends a full lattice to a full lattice.
* `Submodule.IsFullLattice.inf_of_fg`: over a domain, the intersection of two full lattices is a
  full lattice once it is finitely generated.
* `LinearEquiv.extendOfIsFullLattice`: extension of an `R`-linear equivalence between
  full submodules to their ambient `K`-modules.
* `LinearEquiv.extendOfIsFullLattice_apply_mem`, `LinearEquiv.extendOfIsFullLattice_symm_apply_mem`,
  `LinearEquiv.extendOfIsFullLattice_trans`, `LinearEquiv.extendOfIsFullLattice_refl`: the
  extension maps the source lattice into the target and its inverse maps the target into the
  source; the extension is compatible with composition and identities.
* `Submodule.nonempty_linearEquiv_of_isFullLattice`: two free full lattices in the same module
  are isomorphic.
* `Submodule.isBaseChange_subtype`: the inclusion of a free full lattice
  submodule into its ambient module is a base change.
* `LinearMap.toMatrix_extendOfIsFullLattice`: the matrix of an endomorphism in an extended
  lattice basis is the coefficient map of its restriction matrix.
* `LinearMap.charpoly_eq_map_charpoly_of_isFullLattice`: the characteristic polynomial of an
  endomorphism preserving a free full lattice is the coefficient map of that of its restriction.
* `LinearMap.det_eq_algebraMap_det_of_isFullLattice`: an endomorphism of the ambient space which
  restricts to an endomorphism of a free full lattice has the determinant of that restriction.
* `LinearMap.det_one_sub_two_smul_ne_zero`: if a `ℚ`-linear `a` maps a full `ℤ`-lattice `L` into
  itself, then `det (1 - 2 a) ≠ 0`: on `L` it is `1 - 2 A` with `A` integral, whose determinant over
  `ℤ` is odd.
* `LinearEquiv.exists_det_eq_det_extendOfIsFullLattice_mul`: an endomorphism of the ambient space
  mapping a free full lattice `N` into a full lattice `M` has determinant `det ê · r`, with `ê` the
  extension of an equivalence `N ≃ M` and `r ∈ R`.
* `Submodule.rationalizationEquiv`: the canonical equivalence from the scalar extension
  of a free full lattice submodule to its ambient module.
* `IsLocalizedModule.isFullLattice_range`: the image of a finite module in a localization at `S`
  is a full lattice over the localization of the scalars at `S`.
* `Submodule.IsLattice.exists_ne_zero_smul_mem`: some nonzero multiple of every ambient vector
  lies in a submodule spanning the ambient space over the fraction field, such as a full lattice.
* `Submodule.exists_ne_zero_smul_mem_baseChange`: the same holds for every element of a scalar
  extension and the base change of such a submodule.
* `Submodule.linearMap_ext_of_span_eq_top`: an `R`-linear map from the ambient space to a
  torsion-free module is determined by its restriction to such a submodule.
* `Submodule.IsLattice.exists_ne_zero_forall_smul_mem`: a single nonzero scalar multiplies a
  finitely generated submodule into a submodule spanning the ambient space over `K`.
* `Submodule.IsFullLattice.exists_common_free_lattice`: a free full lattice and a spanning
  submodule contain a common free full lattice.
* `Submodule.exists_pow_smul_mem_of_span_eq_top`: if every scalar is moved into the coefficient
  ring by a power of `u`, then every vector is moved into a given spanning submodule by a power of
  `u`.
* `Submodule.exists_sub_eq_zpow_smul_of_span_eq_top`: if `F = A + uⁿ O` for all `n`, then
  `V = Q + uⁿ L` for all `n`, where `Q` is an `A`-submodule which spans `V` over `F`, and `L`
  is an `O`-submodule into which every vector is moved by a power of `u`.
* `Submodule.IsFullLattice.exists_maximalIdeal_pow_smul_le`: over a discrete valuation ring, a power
  of the maximal ideal multiplies a finitely generated submodule into a full lattice.
* `Submodule.IsFullLattice.exists_span_pair_eq`: over a principal ideal domain, a full lattice in a
  space of dimension at most two is spanned by two vectors.
* `Submodule.le_smul_or_smul_le_maximalIdeal_smul`: over a valuation ring, a translate of
  `N` by a homothety contains `N` or lies in `𝔪 N`.
* `Submodule.smul_le_maximalIdeal_smul_of_smul_lt`: over a valuation ring, a homothety moving
  a submodule `N` strictly inside itself moves it into `𝔪 N`.
* `Submodule.maximalIdeal_smul_eq_units_smul`: over a discrete valuation ring, the maximal ideal
  multiplies submodules as a uniformizer does.
* `Submodule.maximalIdeal_pow_smul_eq_units_pow_smul`: the same for the powers of the maximal
  ideal and of a uniformizer.
* `Submodule.exists_units_maximalIdeal_smul_eq`: over a discrete valuation ring, some uniformizer,
  viewed as a nonzero scalar of a faithful extension field, multiplies every submodule as `𝔪` does.
* `Submodule.exists_smul_eq_zpow_smul`: over a discrete valuation ring, every nonzero scalar of
  the fraction field translates submodules as a power of a uniformizer does.
* `Submodule.zpow_smul_eq_zpow_smul_of_irreducible`: over a discrete valuation ring, the integral
  powers of any two uniformizers translate submodules in the same way.
* `Submodule.smul_eq_self_of_maximalIdeal_smul_lt`: a homothety placing a submodule `M` between
  `𝔪 N` and `N` strictly between them fixes `M`.
* `Submodule.IsFullLattice.of_maximalIdeal_smul_le`: over a discrete valuation ring, a submodule
  between `𝔪 L` and a full lattice `L` is a full lattice.
* `Submodule.stabilizerMulEquiv`: the stabilizer of a free full lattice `L` in `V ≃ₗ[K] V` is
  isomorphic to `L ≃ₗ[R] L` by restriction.
* `Module.Basis.stabilizerMulEquivGL`: in an `R`-basis of `L`, that stabilizer is `GL ι R`, and
  `Module.Basis.map_stabilizerMulEquivGL_apply` reads its matrices in the extended `K`-basis.
* `Module.Basis.mem_stabilizer_iff_exists_map_eq_toMatrix`: an ambient automorphism stabilizes
  `L` exactly when its matrix in the extended basis comes from `GL ι R`.
* `Module.Basis.exists_mem_stabilizer_det_eq`: every unit of `R` is the determinant of an ambient
  automorphism stabilizing `L`.
* `TensorProduct.rationalizationEquiv_baseChange_unitTmulEquiv`: rationalizing that
  unit-tensor lattice returns the scalar extension one started from.

## References

* See N. Bourbaki, *Commutative Algebra*, Chapter VII, §4 for lattice theory over Dedekind domains.

## Provenance

`LinearMap.det_one_sub_two_smul_ne_zero` is adapted from the private lemma
`det_ne_zero_of_eq_one_add_neg_two_smul` in `src/Lib/Shimura/Transfer/Lefschetz.lean` of
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (lineage: grh-lean,
https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Module TensorProduct

namespace TauCeti

universe u v w

section

variable {R K V : Type*} [CommRing R] [CommRing K] [Algebra R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- The `R`-span of the ambient `K`-basis obtained from an `R`-basis of a lattice is the lattice
itself. -/
theorem _root_.Module.Basis.span_range_extendOfIsFullLattice {κ : Type*} {N : Submodule R V}
    [N.IsFullLattice K] (b : Basis κ R N) :
    Submodule.span R (Set.range (b.extendOfIsFullLattice K)) = N := by
  have hrange : Set.range (b.extendOfIsFullLattice K) = Set.range (N.subtype ∘ b) :=
    congrArg Set.range (funext fun i ↦ Basis.extendOfIsFullLattice_apply K b i)
  rw [hrange, Set.range_comp, ← Submodule.map_span, b.span_eq,
    Submodule.map_top, Submodule.range_subtype]

/-- A free full lattice is spanned by an ambient basis indexed like any given basis. -/
theorem _root_.Submodule.exists_basis_eq_span {ι : Type*}
    (L : Submodule R V) [L.IsFullLattice K] [Module.Free R L] (b : Basis ι K V) :
    ∃ c : Basis ι K V, L = Submodule.span R (Set.range c) := by
  cases subsingleton_or_nontrivial K
  · have := Module.subsingleton K V
    exact ⟨b, Subsingleton.elim _ _⟩
  let a := Free.chooseBasis R L
  let d := a.reindex ((a.extendOfIsFullLattice K).indexEquiv b)
  exact ⟨d.extendOfIsFullLattice K, (d.span_range_extendOfIsFullLattice (K := K)).symm⟩

variable (K) in
/-- The coordinates of a lattice vector in the ambient basis extended from a lattice basis are the
images of its lattice coordinates. -/
@[simp]
theorem _root_.Module.Basis.extendOfIsFullLattice_repr_coe {N : Submodule R V} [N.IsFullLattice K]
    {κ : Type*} (b : Basis κ R N) (x : N) (i : κ) :
    (b.extendOfIsFullLattice K).repr x i = algebraMap R K (b.repr x i) := by
  -- Both sides are `R`-linear in `x`, so it suffices to compare them on the basis `b`.
  let f₁ : N →ₗ[R] K := ((b.extendOfIsFullLattice K).coord i).restrictScalars R ∘ₗ N.subtype
  let f₂ : N →ₗ[R] K := Algebra.linearMap R K ∘ₗ b.coord i
  have h : f₁ = f₂ := b.ext fun j => by
    classical
    have hj : ((b j : N) : V) = b.extendOfIsFullLattice K j :=
      (Basis.extendOfIsFullLattice_apply K b j).symm
    simp only [f₁, f₂, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.restrictScalars_apply, hj, Basis.coord_apply, Basis.repr_self,
      Algebra.linearMap_apply, Finsupp.single_apply]
    split_ifs <;> simp
  exact LinearMap.congr_fun h x

/-- Let `b` be a basis of an `R`-submodule `N` of a `K`-vector space, and let `t : R` be nonzero and
not a unit, such as a uniformizer. Then the vector `t ^ k • b i` lies in `N` exactly when
`0 ≤ k`. -/
theorem _root_.Module.Basis.zpow_smul_coe_mem_iff {R K V ι : Type*} [CommSemiring R]
    [DivisionSemiring K] [Algebra R K] [AddCommMonoid V] [Module R V] [Module K V]
    [IsScalarTower R K V] {N : Submodule R V} (b : Basis ι R N) {i : ι} {t : R} (ht₀ : t ≠ 0)
    (ht : ¬ IsUnit t) {k : ℤ} : algebraMap R K t ^ k • (b i : V) ∈ N ↔ 0 ≤ k := by
  -- An equation `r • y = s • b i` in `N` can be compared in the coordinate at `i`.
  have coord {r s : R} {y : N} (h : r • y = s • b i) : r * b.repr y i = s := by
    simpa using congrArg (b.repr · i) h
  refine ⟨fun h ↦ ?_, fun hk ↦ ?_⟩
  · by_contra! hk
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    have htK : algebraMap R K t ≠ 0 := fun h₀ ↦ ht₀ <| by
      have : t • b i = 0 := Subtype.ext <| by simp [← algebraMap_smul K t, h₀]
      simpa using congrArg (b.repr · i) this
    -- Multiplying `t ^ (-m) • b i` by `t ^ m` gives `b i`, so `t ^ m` is a unit of `R`.
    refine ht ((isUnit_pow_iff (n := m) (by omega)).1 (.of_mul_eq_one _
      (coord (y := ⟨_, h⟩) (s := 1) (Subtype.ext ?_))))
    simp [← algebraMap_smul K (t ^ m), smul_smul, htK]
  · lift k to ℕ using hk
    rw [zpow_natCast, ← map_pow, algebraMap_smul]
    exact N.smul_mem _ (b i).property

/-- Extending two bases of the same full lattice applies the coefficient map to their
change-of-basis matrix. -/
@[simp]
theorem _root_.Module.Basis.toMatrix_extendOfIsFullLattice {ι : Type*} {L : Submodule R V}
    [L.IsFullLattice K] (b c : Basis ι R L) :
    (b.extendOfIsFullLattice K).toMatrix (c.extendOfIsFullLattice K) =
      (b.toMatrix c).map (algebraMap R K) := by
  ext i j
  simp [Basis.toMatrix_apply]

/-- In the ambient basis extended from a basis `b` of a full lattice `L`, a `K`-linear endomorphism
`f` of the ambient space which restricts to an endomorphism `g` of `L` has the matrix of `g` in
`b`, read in `K`. -/
theorem _root_.LinearMap.toMatrix_extendOfIsFullLattice {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Submodule R V} [L.IsFullLattice K] (f : V →ₗ[K] V) (b : Basis ι R L) (g : L →ₗ[R] L)
    (h : ∀ x : L, f x = g x) :
    LinearMap.toMatrix (b.extendOfIsFullLattice K) (b.extendOfIsFullLattice K) f =
      (LinearMap.toMatrix b b g).map (algebraMap R K) := by
  ext i j
  simp [LinearMap.toMatrix_apply, h]

/-- A `K`-linear endomorphism `f` of the ambient space which restricts to an endomorphism `g` of a
free full lattice `L` has the characteristic polynomial of `g`, read in `K`. -/
theorem _root_.LinearMap.charpoly_eq_map_charpoly_of_isFullLattice {L : Submodule R V}
    [L.IsFullLattice K] [Module.Free R L] [Module.Finite R L] [Module.Free K V] [Module.Finite K V]
    (f : V →ₗ[K] V)
    (g : L →ₗ[R] L) (h : ∀ x : L, f x = g x) :
    f.charpoly = g.charpoly.map (algebraMap R K) := by
  classical
  let b := Module.Free.chooseBasis R L
  rw [← f.charpoly_toMatrix (b.extendOfIsFullLattice K),
    LinearMap.toMatrix_extendOfIsFullLattice f b g h,
    Matrix.charpoly_map, g.charpoly_toMatrix b]

/-- The additive subgroup generated by an extended basis of a full `ℤ`-submodule is the submodule's
underlying additive subgroup. -/
theorem _root_.Module.Basis.toAddSubgroup_eq_closure_range_extendOfIsFullLattice
    {W : Type*} [AddCommGroup W] [Module ℚ W] {N : Submodule ℤ W} [N.IsFullLattice ℚ]
    {κ : Type*} (b : Basis κ ℤ N) :
    N.toAddSubgroup = AddSubgroup.closure (Set.range (b.extendOfIsFullLattice ℚ)) := by
  apply AddSubgroup.toIntSubmodule.injective
  rw [AddSubgroup.toIntSubmodule_closure, Module.Basis.span_range_extendOfIsFullLattice,
    Submodule.toIntSubmodule_toAddSubgroup, Submodule.restrictScalars_self]

end

section

variable {R A V : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]

/-- A module containing a full lattice is finite: the generators of the lattice span it. -/
theorem _root_.Module.Finite.of_isFullLattice (M : Submodule R V) [M.IsFullLattice A] :
    Module.Finite A V := by
  obtain ⟨s, hs⟩ := Submodule.IsLattice.fg (A := A) (M := M)
  exact ⟨⟨s, by rw [← Submodule.span_span_of_tower R, hs, Submodule.IsFullLattice.span_eq_top]⟩⟩

end

section

/-- Taking the underlying additive subgroup commutes with restricting a submodule to another
submodule. -/
theorem _root_.Submodule.toAddSubgroup_submoduleOf {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] (p q : Submodule R V) :
    (p.submoduleOf q).toAddSubgroup = p.toAddSubgroup.addSubgroupOf q.toAddSubgroup := rfl

/-- The order of the quotient `N / (L ∩ N)` is the relative index `[N : L]`. -/
theorem _root_.Submodule.natCard_quotient_submoduleOf {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (L N : Submodule R M) :
    Nat.card (N ⧸ (L.submoduleOf N).toAddSubgroup) = L.toAddSubgroup.relIndex N.toAddSubgroup :=
  -- `relIndex` is by definition the index of `L.toAddSubgroup.addSubgroupOf N.toAddSubgroup`,
  -- whose underlying subgroup of `N` is by definition that of `L.submoduleOf N`, the preimage of
  -- `L` under the inclusion of `N`.
  rfl

/-- **The index of a submodule in its preimage.** If `g` is a linear map with `g L ⊆ L`,
`ker g ⊆ L` and `L ⊆ range g`, then `Nat.card` of `g⁻¹ L / (L ∩ g⁻¹ L) = g⁻¹ L / L` is the index
in `L` of the range of the restriction of `g` to `L`, as a natural number (`AddSubgroup.index`):
`g` maps `g⁻¹ L` onto `L` and `L` onto `g L`, and its kernel lies in `L`. When the quotient is
infinite, both sides are `0`. -/
theorem _root_.Submodule.natCard_quotient_comap_eq_index_range_restrict {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (L : Submodule R M) {g : M →ₗ[R] M} (hg : ∀ l ∈ L, g l ∈ L)
    (hker : LinearMap.ker g ≤ L) (hrange : L ≤ LinearMap.range g) :
    Nat.card (L.comap g ⧸ L.submoduleOf (L.comap g)) =
      (LinearMap.range (g.restrict hg)).toAddSubgroup.index := by
  rw [← Submodule.toAddSubgroup_le, LinearMap.ker_toAddSubgroup] at hker
  rw [← Submodule.toAddSubgroup_le, LinearMap.range_toAddSubgroup] at hrange
  calc Nat.card (L.comap g ⧸ L.submoduleOf (L.comap g))
      = L.toAddSubgroup.relIndex (L.toAddSubgroup.comap g.toAddMonoidHom) :=
        Submodule.natCard_quotient_submoduleOf L _
    _ = ((L.toAddSubgroup.map g.toAddMonoidHom).comap g.toAddMonoidHom).relIndex
          (L.toAddSubgroup.comap g.toAddMonoidHom) := by
        rw [AddSubgroup.comap_map_eq_self hker]
    _ = (L.toAddSubgroup.map g.toAddMonoidHom).relIndex
          ((L.toAddSubgroup.comap g.toAddMonoidHom).map g.toAddMonoidHom) :=
        AddSubgroup.relIndex_comap _ _ _
    _ = (LinearMap.range (g.restrict hg)).toAddSubgroup.index := by
        -- The range of the restriction is `g L ∩ L`, as a subgroup of `L`.
        rw [AddSubgroup.map_comap_eq_self hrange, AddSubgroup.relIndex, LinearMap.range_restrict,
          ← Submodule.submoduleOf, Submodule.toAddSubgroup_submoduleOf, Submodule.map_toAddSubgroup]
        -- `g.toAddMonoidHom` and the coercion `(g : M →+ M)` are the same map by definition.
        rfl

/-- The case of a bijective `g` of
`Submodule.natCard_quotient_comap_eq_index_range_restrict`: if `g L ⊆ L`, then `Nat.card` of
`g⁻¹ L / L` is the index in `L` of the range of the restriction of `g` to `L` (both `0` when the
quotient is infinite). -/
theorem _root_.Submodule.natCard_quotient_comap_eq_index_range_restrict_of_bijective
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (L : Submodule R M) {g : M →ₗ[R] M}
    (hg : ∀ l ∈ L, g l ∈ L) (hbij : Function.Bijective g) :
    Nat.card (L.comap g ⧸ L.submoduleOf (L.comap g)) =
      (LinearMap.range (g.restrict hg)).toAddSubgroup.index :=
  L.natCard_quotient_comap_eq_index_range_restrict hg
    ((LinearMap.ker_eq_bot.mpr hbij.1).trans_le bot_le)
    (le_top.trans_eq (LinearMap.range_eq_top.mpr hbij.2).symm)

/-- The sum of a full lattice and a lattice of arbitrary rank is full. -/
instance (priority := low) _root_.Submodule.IsFullLattice.sup_left {R K V : Type*}
    [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup V]
    [Module R V] [Module K V] [IsScalarTower R K V] (L M : Submodule R V)
    [L.IsFullLattice K] [M.IsLattice K] : (L ⊔ M).IsFullLattice K :=
  Submodule.IsFullLattice.of_le K le_sup_left

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- A full integer lattice has finite relative index in any integer lattice, since the
sum of the two lattices is full. -/
instance _root_.Submodule.IsFullLattice.isFiniteRelIndex (L M : Submodule ℤ V)
    [L.IsFullLattice ℚ] [M.IsLattice ℚ] :
    L.toAddSubgroup.IsFiniteRelIndex M.toAddSubgroup where
  relIndex_ne_zero := by
    classical
    rw [← AddSubgroup.relIndex_sup_left, ← Submodule.sup_toAddSubgroup]
    have := _root_.Submodule.IsLattice.free ℚ (L ⊔ M)
    have := _root_.Submodule.IsLattice.finite ℚ (L ⊔ M)
    have := _root_.Submodule.IsLattice.free ℚ L
    let b := Module.Free.chooseBasis ℤ ↥(L ⊔ M)
    let e := b.extendOfIsFullLattice ℚ
    let bL := (Module.Free.chooseBasis ℤ L).reindex
      (((Module.Free.chooseBasis ℤ L).extendOfIsFullLattice ℚ).indexEquiv e)
    have hidx := AddSubgroup.relIndex_eq_abs_det _ _
      ((Submodule.toAddSubgroup_le L (L ⊔ M)).mpr le_sup_left)
      (bL.extendOfIsFullLattice ℚ) e bL.toAddSubgroup_eq_closure_range_extendOfIsFullLattice
      b.toAddSubgroup_eq_closure_range_extendOfIsFullLattice
    intro h
    rw [h, Nat.cast_zero, eq_comm, abs_eq_zero] at hidx
    exact (e.isUnit_det _).ne_zero hidx

/-- **Indices of a common full sublattice differ by a determinant.** If a full `ℤ`-submodule `N`
lies in the `ℤ`-spans of two `ℚ`-bases `b` and `c`, then its index in the span of `b` is
`|b.det c|` times its index in the span of `c`. -/
theorem _root_.Submodule.IsFullLattice.relIndex_span_eq_abs_det_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] {N : Submodule ℤ V} [N.IsFullLattice ℚ] (b c : Basis ι ℚ V)
    (hb : N ≤ Submodule.span ℤ (Set.range b)) (hc : N ≤ Submodule.span ℤ (Set.range c)) :
    (N.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range b)).toAddSubgroup : ℚ) =
      |b.det c| * N.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range c)).toAddSubgroup := by
  have := _root_.Submodule.IsLattice.free ℚ N
  have := _root_.Submodule.IsLattice.finite ℚ N
  let bN := (Module.Free.chooseBasis ℤ N).reindex
    (((Module.Free.chooseBasis ℤ N).extendOfIsFullLattice ℚ).indexEquiv b)
  have hN := bN.toAddSubgroup_eq_closure_range_extendOfIsFullLattice
  rw [AddSubgroup.relIndex_eq_abs_det _ _ ((Submodule.toAddSubgroup_le _ _).mpr hb) _ b hN
      (Submodule.span_int_eq_addSubgroupClosure _),
    AddSubgroup.relIndex_eq_abs_det _ _ ((Submodule.toAddSubgroup_le _ _).mpr hc) _ c hN
      (Submodule.span_int_eq_addSubgroupClosure _), ← abs_mul, Basis.det_mul_det]

end

section

variable {R : Type*} {K : Type*} {V : Type u} {W : Type v}
variable [CommRing R] [CommRing K] [Algebra R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
variable [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]

/-- Extend an `R`-linear equivalence between full submodules uniquely to their ambient
`K`-modules. -/
noncomputable def _root_.LinearEquiv.extendOfIsFullLattice {S : Submodule R V} {T : Submodule R W}
    [S.IsFullLattice K] [T.IsFullLattice K] [Module.Free R S] (e : S ≃ₗ[R] T) : V ≃ₗ[K] W :=
  let b := Module.Free.chooseBasis R S
  (b.extendOfIsFullLattice K).equiv ((b.map e).extendOfIsFullLattice K) (Equiv.refl _)

/-- The ambient extension of a full-submodule equivalence agrees with it on the submodule. -/
@[simp]
theorem _root_.LinearEquiv.extendOfIsFullLattice_apply {S : Submodule R V} {T : Submodule R W}
    [S.IsFullLattice K] [T.IsFullLattice K] [Module.Free R S] (e : S ≃ₗ[R] T) (x : S) :
    LinearEquiv.extendOfIsFullLattice (K := K) e (x : V) = (e x : W) := by
  let b := Module.Free.chooseBasis R S
  have h :
      (LinearEquiv.extendOfIsFullLattice (K := K) e).toLinearMap.restrictScalars R ∘ₗ S.subtype =
        T.subtype ∘ₗ e.toLinearMap := by
    apply b.ext
    intro i
    dsimp only [b]
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
      LinearEquiv.coe_toLinearMap]
    rw [← Basis.extendOfIsFullLattice_apply K (Module.Free.chooseBasis R S) i]
    -- Expose the constructed basis equivalence so `Basis.equiv_apply` can identify its values.
    unfold LinearEquiv.extendOfIsFullLattice
    rw [Basis.equiv_apply, Basis.extendOfIsFullLattice_apply, Basis.map_apply, Equiv.refl_apply]
  exact LinearMap.congr_fun h x

/-- A `K`-linear equivalence extending a given equivalence of full submodules is the
canonical extension. -/
theorem _root_.LinearEquiv.eq_extendOfIsFullLattice {S : Submodule R V} {T : Submodule R W}
    [S.IsFullLattice K] [T.IsFullLattice K] [Module.Free R S] (e : S ≃ₗ[R] T) (f : V ≃ₗ[K] W)
    (h : ∀ x : S, f (x : V) = (e x : W)) : f = LinearEquiv.extendOfIsFullLattice (K := K) e := by
  apply LinearEquiv.toLinearMap_injective
  apply (Module.Free.chooseBasis R S).extendOfIsFullLattice K |>.ext
  intro i
  rw [Basis.extendOfIsFullLattice_apply]
  exact (h (Module.Free.chooseBasis R S i)).trans
    (LinearEquiv.extendOfIsFullLattice_apply e (Module.Free.chooseBasis R S i)).symm

/-- The ambient extension maps the source full submodule onto the target full submodule. -/
theorem _root_.LinearEquiv.extendOfIsFullLattice_map {S : Submodule R V} {T : Submodule R W}
    [S.IsFullLattice K] [T.IsFullLattice K] [Module.Free R S] (e : S ≃ₗ[R] T) :
    S.map ((LinearEquiv.extendOfIsFullLattice (K := K) e).restrictScalars R).toLinearMap = T := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hmem : (e (⟨x, hx⟩ : S) : W) ∈ T := (e ⟨x, hx⟩).property
    rw [← LinearEquiv.extendOfIsFullLattice_apply (K := K)] at hmem
    simpa only [LinearEquiv.restrictScalars_apply, LinearEquiv.coe_toLinearMap] using hmem
  · intro y hy
    let yT : T := ⟨y, hy⟩
    let xS : S := e.symm yT
    refine ⟨(xS : V), xS.property, ?_⟩
    simpa only [LinearEquiv.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.extendOfIsFullLattice_apply] using congr_arg Subtype.val (e.apply_symm_apply yT)

/-- The extension of an equivalence `e : S ≃ T` of full lattices maps `S` into `T`. -/
theorem _root_.LinearEquiv.extendOfIsFullLattice_apply_mem {S : Submodule R V}
    {T : Submodule R W} [S.IsFullLattice K] [T.IsFullLattice K] [Module.Free R S]
    (e : S ≃ₗ[R] T) {x : V} (hx : x ∈ S) : e.extendOfIsFullLattice (K := K) x ∈ T := by
  have h := Submodule.mem_map_of_mem
    (f := ((e.extendOfIsFullLattice (K := K)).restrictScalars R).toLinearMap) hx
  rwa [e.extendOfIsFullLattice_map] at h

/-- The inverse of the extension of an equivalence `e : S ≃ T` of full lattices maps `T` into
`S`. -/
theorem _root_.LinearEquiv.extendOfIsFullLattice_symm_apply_mem {S : Submodule R V}
    {T : Submodule R W} [S.IsFullLattice K] [T.IsFullLattice K] [Module.Free R S]
    (e : S ≃ₗ[R] T) {y : W} (hy : y ∈ T) : (e.extendOfIsFullLattice (K := K)).symm y ∈ S := by
  rw [← e.extendOfIsFullLattice_map (K := K)] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  simpa using hx

/-- The extension of a composite of full-lattice equivalences is the composite of the
extensions. -/
theorem _root_.LinearEquiv.extendOfIsFullLattice_trans {U : Type*} [AddCommGroup U] [Module R U]
    [Module K U] [IsScalarTower R K U] {S : Submodule R V} {T : Submodule R W}
    {Q : Submodule R U} [S.IsFullLattice K] [T.IsFullLattice K] [Q.IsFullLattice K]
    [Module.Free R S] [Module.Free R T] (e₁ : S ≃ₗ[R] T) (e₂ : T ≃ₗ[R] Q) :
    (e₁.trans e₂).extendOfIsFullLattice (K := K) =
      (e₁.extendOfIsFullLattice (K := K)).trans (e₂.extendOfIsFullLattice (K := K)) :=
  (LinearEquiv.eq_extendOfIsFullLattice _ _ fun x ↦ by simp).symm

/-- The extension of the identity of a free full lattice is the identity. -/
@[simp]
theorem _root_.LinearEquiv.extendOfIsFullLattice_refl {S : Submodule R V} [S.IsFullLattice K]
    [Module.Free R S] : (LinearEquiv.refl R S).extendOfIsFullLattice (K := K) =
      LinearEquiv.refl K V :=
  (LinearEquiv.eq_extendOfIsFullLattice _ _ fun _ ↦ rfl).symm

variable (K) in
/-- Two free full lattices `S`, `T` in the same module are isomorphic as `R`-modules. -/
theorem _root_.Submodule.nonempty_linearEquiv_of_isFullLattice (S T : Submodule R V)
    [S.IsFullLattice K] [T.IsFullLattice K] [Module.Free R S] [Module.Free R T] :
    Nonempty (S ≃ₗ[R] T) := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · -- Over the zero ring, `V` and its submodules are zero.
    have := Module.subsingleton K V
    exact ⟨LinearEquiv.ofSubsingleton S T⟩
  -- Bases of `S` and `T` extend to `K`-bases of `V`, so their index types are equivalent.
  let bS := Module.Free.chooseBasis R S
  let bT := Module.Free.chooseBasis R T
  exact ⟨bS.equiv bT ((bS.extendOfIsFullLattice K).indexEquiv (bT.extendOfIsFullLattice K))⟩

end

end TauCeti

namespace Submodule

section Rationalization

variable {R : Type u} {K : Type v} {V' : Type w}
variable [CommRing R]
variable [CommRing K] [Algebra R K]
variable [AddCommGroup V'] [Module R V'] [Module K V'] [IsScalarTower R K V']

/-- The inclusion of a free full lattice submodule into its ambient module exhibits that module
as base change from `R` to `K`. -/
theorem isBaseChange_subtype (S : Submodule R V') [Module.Free R S] [S.IsFullLattice K] :
    IsBaseChange K S.subtype := by
  let b := Module.Free.chooseBasis R S
  let e : K ⊗[R] S ≃ₗ[K] V' :=
    (b.baseChange K).equiv (b.extendOfIsFullLattice K) (Equiv.refl _)
  have hmap : (e.toLinearMap.restrictScalars R).comp (TensorProduct.mk R K S 1) =
      S.subtype := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply,
      LinearEquiv.coe_toLinearMap, Submodule.subtype_apply]
    rw [← Module.Basis.baseChange_apply K b i, Basis.equiv_apply,
      Basis.extendOfIsFullLattice_apply, Equiv.refl_apply]
  exact IsBaseChange.of_equiv e fun x ↦ DFunLike.congr_fun hmap x

/-- The canonical equivalence from the scalar extension of a free full lattice submodule to its
ambient module. -/
noncomputable def rationalizationEquiv (S : Submodule R V') [Module.Free R S] [S.IsFullLattice K] :
    K ⊗[R] S ≃ₗ[K] V' :=
  (isBaseChange_subtype S).equiv

/-- The rationalization equivalence is the equivalence associated to the inclusion's base-change
property. -/
theorem rationalizationEquiv_eq (S : Submodule R V') [Module.Free R S] [S.IsFullLattice K] :
    rationalizationEquiv (K := K) S = (isBaseChange_subtype (K := K) S).equiv :=
  (rfl)

/-- The rationalization equivalence sends a pure tensor to scalar multiplication of the embedded
lattice vector. This equation characterizes the equivalence. -/
@[simp]
theorem rationalizationEquiv_tmul (S : Submodule R V') [Module.Free R S] [S.IsFullLattice K]
    (k : K) (x : S) : rationalizationEquiv S (k ⊗ₜ[R] x) = k • (x : V') :=
  (isBaseChange_subtype S).equiv_tmul k x

/-- The inverse rationalization equivalence sends an embedded lattice vector to the corresponding
unit pure tensor. -/
@[simp]
theorem rationalizationEquiv_symm_coe (S : Submodule R V') [Module.Free R S] [S.IsFullLattice K]
    (x : S) : (rationalizationEquiv (K := K) S).symm (x : V') = 1 ⊗ₜ[R] x :=
  (isBaseChange_subtype S).equiv_symm_apply x

/-- A `K`-linear endomorphism of the ambient space which restricts to an endomorphism `g` of a
free full lattice `S` has the determinant of `g`, read in `K`. -/
theorem _root_.LinearMap.det_eq_algebraMap_det_of_isFullLattice {S : Submodule R V'}
    [Module.Free R S] [S.IsFullLattice K] (f : V' →ₗ[K] V') (g : S →ₗ[R] S)
    (h : ∀ x : S, f x = g x) : LinearMap.det f = algebraMap R K (LinearMap.det g) := by
  -- Rationalization identifies `f` with the base change of `g`.
  have := IsLattice.finite K S
  have hconj : f = (rationalizationEquiv S).toLinearMap ∘ₗ g.baseChange K ∘ₗ
      (rationalizationEquiv (K := K) S).symm.toLinearMap := by
    rw [← LinearMap.comp_assoc, LinearEquiv.eq_comp_toLinearMap_symm]
    ext x
    simp [h]
  rw [hconj, LinearMap.det_conj, LinearMap.det_baseChange]

/-- If a `ℚ`-linear endomorphism `a` of `V` maps a full `ℤ`-lattice `L` into itself, then
`det (1 - 2 a) ≠ 0`. -/
theorem _root_.LinearMap.det_one_sub_two_smul_ne_zero {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : Submodule ℤ V) [L.IsFullLattice ℚ] {a : V →ₗ[ℚ] V} (ha : ∀ y ∈ L, a y ∈ L) :
    LinearMap.det (1 - (2 : ℚ) • a) ≠ 0 := by
  have := Submodule.IsLattice.free ℚ L
  have := Submodule.IsLattice.finite ℚ L
  -- `restrict` needs the hypothesis stated for `a.restrictScalars ℤ`
  have ha' : ∀ y ∈ L, a.restrictScalars ℤ y ∈ L := ha
  let A := (a.restrictScalars ℤ).restrict ha'
  -- on `L`, `1 - 2 a` is `1 - 2 A`, whose determinant over `ℤ` is odd
  rw [LinearMap.det_eq_algebraMap_det_of_isFullLattice _ (1 + (-2 : ℤ) • A) fun y ↦ ?_,
    ← LinearMap.det_toMatrix (Module.Free.chooseBasis ℤ L), map_add, LinearMap.toMatrix_one,
    map_smul, Matrix.det_one_add_smul, eq_intCast, Int.cast_ne_zero]
  · omega
  · simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
      LinearMap.add_apply, Submodule.coe_add, SetLike.val_smul_of_tower,
      LinearMap.coe_restrict_apply, LinearMap.restrictScalars_apply, A]
    module

/-- **Clearing denominators.** Let `e : N ≃ M` be an equivalence of full lattices, `N` free, with
extension `ê` to the ambient module. If a `K`-linear endomorphism `Λ` maps `N` into `M`, then
`det Λ = det ê · r` for some `r ∈ R`. -/
theorem _root_.LinearEquiv.exists_det_eq_det_extendOfIsFullLattice_mul {N M : Submodule R V'}
    [N.IsFullLattice K] [M.IsFullLattice K] [Module.Free R N] (e : N ≃ₗ[R] M)
    {Λ : V' →ₗ[K] V'} (hΛ : ∀ x ∈ N, Λ x ∈ M) :
    ∃ r : R, LinearMap.det Λ =
      LinearMap.det (e.extendOfIsFullLattice (K := K) : V' →ₗ[K] V') * algebraMap R K r := by
  set ê := e.extendOfIsFullLattice (K := K)
  -- `ê⁻¹ ∘ Λ` maps `N` into `N`, since `ê⁻¹` maps `M` into `N`.
  have hN : ∀ x ∈ N, ((ê.symm : V' →ₗ[K] V') ∘ₗ Λ).restrictScalars R x ∈ N := fun x hx ↦ by
    simpa using e.extendOfIsFullLattice_symm_apply_mem (K := K) (hΛ x hx)
  set g := (((ê.symm : V' →ₗ[K] V') ∘ₗ Λ).restrictScalars R).restrict hN
  refine ⟨LinearMap.det g, ?_⟩
  rw [← LinearMap.det_eq_algebraMap_det_of_isFullLattice ((ê.symm : V' →ₗ[K] V') ∘ₗ Λ) g
    fun _ ↦ rfl, ← LinearMap.det_comp]
  -- `ê ∘ ê⁻¹ ∘ Λ = Λ`.
  congr 1
  ext
  simp

end Rationalization

section MapEquiv

variable {R A : Type*} {V : Type u} {W : Type v}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
variable [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]

/-- A linear equivalence sends a full lattice to a full lattice. -/
instance IsFullLattice.map (S : Submodule R V) [S.IsFullLattice A] (e : V ≃ₗ[A] W) :
    (S.map ((e : V →ₗ[A] W).restrictScalars R)).IsFullLattice A where
  fg := (IsLattice.fg A S).map _
  linearIndepOn s hs hli := by
    have hS : e.symm '' s ⊆ (S : Set V) := by
      rintro _ ⟨_, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hs hy
      simpa using hx
    have hR : LinearIndepOn R id (e.symm '' s) :=
      LinearIndepOn.id_image (v := (e.symm : W →ₗ[A] V).restrictScalars R)
        (hli.map' ((e.symm : W →ₗ[A] V).restrictScalars R)
          (LinearMap.ker_eq_bot_of_injective e.symm.injective))
    have hA : LinearIndepOn A id (e.symm '' s) := IsLattice.linearIndepOn _ hS hR
    have him : (e : V →ₗ[A] W) '' (e.symm '' s) = s := by
      ext y
      simp
    rw [← him]
    exact LinearIndepOn.id_image (v := (e : V →ₗ[A] W))
      (hA.map' (e : V →ₗ[A] W) (LinearMap.ker_eq_bot_of_injective e.injective))
  span_eq_top := by
    simp [Submodule.map_coe, _root_.Submodule.IsFullLattice.span_eq_top,
      LinearMap.range_eq_top.mpr e.surjective]

end MapEquiv

section Map

variable {R A : Type*} {V : Type u} {W : Type v}
variable [CommRing R] [Field A] [Algebra R A] [IsFractionRing R A]
variable [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
variable [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]

/-- A surjective linear map over the fraction field sends a full lattice to a full lattice. -/
theorem isFullLattice_map (S : Submodule R V) [S.IsFullLattice A] (f : V →ₗ[A] W)
    (hf : Function.Surjective f) : (S.map (f.restrictScalars R)).IsFullLattice A where
  __ := IsLattice.of_fg A ((IsLattice.fg A S).map (f.restrictScalars R))
  span_eq_top := by
    simp [Submodule.map_coe, Submodule.span_image, _root_.Submodule.IsFullLattice.span_eq_top,
      LinearMap.range_eq_top.mpr hf]

/-- A linear equivalence over the fraction field preserves and reflects full lattices. -/
theorem isFullLattice_map_iff (S : Submodule R V) (f : V ≃ₗ[A] W) :
    (S.map (f.toLinearMap.restrictScalars R)).IsFullLattice A ↔ S.IsFullLattice A := by
  constructor
  · intro h
    let := h
    have hmap := isFullLattice_map (S.map (f.toLinearMap.restrictScalars R))
      f.symm.toLinearMap f.symm.surjective
    simpa only [← map_comp, ← LinearMap.restrictScalars_comp, LinearEquiv.symm_comp,
      LinearMap.restrictScalars_id, map_id] using hmap
  · intro h
    let := h
    exact isFullLattice_map S f.toLinearMap f.surjective

/-- Over a domain `R` with fraction field `A`, the intersection of two full lattices is a full
lattice as soon as it is finitely generated. Mathlib's `Submodule.IsFullLattice.inf` is the case of
a Noetherian `R`, whose rank count this reuses. -/
theorem IsFullLattice.inf_of_fg [IsDomain R] (S T : Submodule R V) [S.IsFullLattice A]
    [T.IsFullLattice A] (h : (S ⊓ T).FG) : (S ⊓ T).IsFullLattice A := by
  have := IsLattice.of_fg A h
  apply IsFullLattice.of_rank_le
  have := IsLattice.finite A S
  have h := rank_sup_add_rank_inf_eq S T
  rw [IsFullLattice.rank_eq A (S ⊔ T), ← IsFullLattice.rank_eq A S,
    IsFullLattice.rank_eq A T] at h
  exact (Cardinal.eq_of_add_eq_add_left h (rank_lt_aleph0 R S)).ge

/-- A full lattice in `ι → A` projects onto a full lattice in each coordinate. -/
instance isFullLattice_map_proj {ι : Type*} (L : Submodule R (ι → A)) [L.IsFullLattice A]
    (i : ι) : (L.map ((LinearMap.proj i : (ι → A) →ₗ[A] A).restrictScalars R)).IsFullLattice A :=
  isFullLattice_map L _ (LinearMap.proj_surjective i)

/-- A full lattice projects onto a full lattice in the quotient by a subspace. -/
instance isFullLattice_map_mkQ (L : Submodule R V) [L.IsFullLattice A] (W : Submodule A V) :
    (L.map (W.mkQ.restrictScalars R)).IsFullLattice A :=
  isFullLattice_map L _ W.mkQ_surjective

end Map

section Pointwise

open scoped Pointwise

variable {R A V G : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
variable [Group G] [DistribMulAction G V] [SMulCommClass G R V] [SMulCommClass G A V]

/-- A group acting on `V` by maps that are linear over both `R` and `A` moves lattices to
lattices. This generalizes `Submodule.IsLattice.smul`, the action of the units of `A`. -/
instance IsLattice.pointwise_smul (M : Submodule R V) [M.IsLattice A] (g : G) :
    (g • M).IsLattice A where
  fg := (IsLattice.fg A M).map _
  linearIndepOn s hsM hs := by
    rw [coe_pointwise_smul, Set.subset_smul_set_iff] at hsM
    rw [← linearIndepOn_id_smul_set_iff g⁻¹] at hs ⊢
    exact IsLattice.linearIndepOn _ hsM hs

/-- A group acting on `V` by maps that are linear over both `R` and `A` moves full lattices to
full lattices. This generalizes `Submodule.IsFullLattice.smul`, the action of the units of
`A`. -/
instance IsFullLattice.pointwise_smul (M : Submodule R V) [M.IsFullLattice A] (g : G) :
    (g • M).IsFullLattice A where
  span_eq_top := by
    rw [coe_pointwise_smul, span_smul, _root_.Submodule.IsFullLattice.span_eq_top, smul_top]

end Pointwise

section Subsingleton

variable {R A V : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]

/-- Every submodule of a subsingleton module is a full lattice. -/
theorem IsFullLattice.of_subsingleton (S : Submodule R V) [Subsingleton V] :
    S.IsFullLattice A where
  fg := by
    rw [eq_bot_of_subsingleton (p := S)]
    exact fg_bot
  linearIndepOn := by
    intro s _ hs
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact linearIndependent_of_subsingleton
    · have : Nontrivial R := (algebraMap R A).domain_nontrivial
      have : IsEmpty s := (linearIndependent_subsingleton_iff _).mp hs
      exact linearIndependent_empty_type
  span_eq_top := Subsingleton.elim _ _

end Subsingleton

section Comap

variable {R A : Type*} {V : Type u} {W : Type v}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
variable [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]

/-- Pulling back a full lattice along an injective linear map over a localization of a
Noetherian commutative ring gives a full lattice. -/
theorem isFullLattice_comap_of_isLocalization (M : Submonoid R) [IsLocalization M A]
    [IsNoetherianRing R] (S : Submodule R V) [S.IsFullLattice A] (f : W →ₗ[A] V)
    (hf : Function.Injective f) : (S.comap (f.restrictScalars R)).IsFullLattice A where
  toIsLattice := IsLattice.comap S f hf
  span_eq_top :=
    Submodule.span_comap_eq_top_of_isLocalization M f _root_.Submodule.IsFullLattice.span_eq_top

/-- Pulling back a full lattice along an injective linear map over the total ring of fractions
of a Noetherian commutative ring gives a full lattice. -/
theorem isFullLattice_comap [IsFractionRing R A] [IsNoetherianRing R]
    (S : Submodule R V) [S.IsFullLattice A] (f : W →ₗ[A] V) (hf : Function.Injective f) :
    (S.comap (f.restrictScalars R)).IsFullLattice A :=
  isFullLattice_comap_of_isLocalization (nonZeroDivisors R) S f hf

/-- A full lattice in `ι → A` meets each coordinate line in a full lattice. -/
instance isFullLattice_comap_single [IsFractionRing R A] [IsNoetherianRing R] {ι : Type*}
    [DecidableEq ι] (L : Submodule R (ι → A)) [L.IsFullLattice A] (i : ι) :
    (L.comap ((LinearMap.single A (fun _ : ι ↦ A) i).restrictScalars R)).IsFullLattice A :=
  isFullLattice_comap L _ (Pi.single_injective (M := fun _ : ι ↦ A) i)

end Comap

section Pi

variable {R A : Type*} [CommRing R] [Field A] [Algebra R A] [IsFractionRing R A]
variable {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  [∀ i, Module A (V i)] [∀ i, IsScalarTower R A (V i)]

/-- The families all of whose values lie in full lattices form a full lattice of the product. -/
instance IsFullLattice.pi (M : ∀ i, Submodule R (V i)) [∀ i, (M i).IsFullLattice A] :
    (Submodule.pi Set.univ M).IsFullLattice A where
  __ := IsLattice.of_fg A (Submodule.fg_pi fun i ↦ IsLattice.fg A (M i))
  span_eq_top := Submodule.span_pi_eq_top fun _ ↦ _root_.Submodule.IsFullLattice.span_eq_top

end Pi

section Prod

variable {R A V W : Type*} [CommRing R] [Field A] [Algebra R A] [IsFractionRing R A]
  [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
  [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]

/-- The product of two full lattices is a full lattice of the product. -/
instance IsFullLattice.prod (M : Submodule R V) (N : Submodule R W) [M.IsFullLattice A]
    [N.IsFullLattice A] : (M.prod N).IsFullLattice A where
  __ := IsLattice.of_fg A ((IsLattice.fg A M).prod (IsLattice.fg A N))
  span_eq_top := by
    rw [Submodule.prod_coe, Submodule.span_prod_eq (R := A) M.zero_mem N.zero_mem,
      _root_.Submodule.IsFullLattice.span_eq_top, _root_.Submodule.IsFullLattice.span_eq_top,
      Submodule.prod_top]

end Prod

section Mul

open scoped Pointwise

section Units

variable {R F E : Type*} [CommRing R] [CommRing F] [Ring E] [Algebra R F] [Algebra F E]
  [Algebra R E] [IsScalarTower R F E]

/-- Multiplying a full lattice on the left by a unit of `E` gives a full lattice. -/
instance IsFullLattice.span_singleton_mul (M : Submodule R E) [M.IsFullLattice F] (u : Eˣ) :
    (span R {(u : E)} * M).IsFullLattice F := by
  rw [Submodule.span_singleton_mul]
  exact IsFullLattice.pointwise_smul M u

/-- Multiplying a full lattice on the right by a unit of `E` gives a full lattice. -/
instance IsFullLattice.mul_span_singleton (M : Submodule R E) [M.IsFullLattice F] (u : Eˣ) :
    (M * span R {(u : E)}).IsFullLattice F := by
  have : M * span R {(u : E)} =
      M.map ((u.mulRightLinearEquiv F : E →ₗ[F] E).restrictScalars R) := by
    ext x
    simp [mem_mul_span_singleton]
  rw [this]
  infer_instance

end Units

section FractionRing

variable {R F E : Type*} [CommRing R] [Field F] [Ring E] [Algebra R F] [IsFractionRing R F]
  [Algebra F E] [Algebra R E] [IsScalarTower R F E]

/-- **Products of lattices are lattices.** Over a fraction field `F` of `R`, the product of two
full `R`-lattices in an `F`-algebra is a full `R`-lattice. -/
instance IsFullLattice.mul (M N : Submodule R E) [M.IsFullLattice F] [N.IsFullLattice F] :
    (M * N).IsFullLattice F where
  __ := IsLattice.of_fg F ((IsLattice.fg F M).mul (IsLattice.fg F N))
  span_eq_top := by
    -- `x = x * 1` lies in `span F M * span F N = span F (M * N)`
    refine eq_top_iff.2 fun x _ => span_mono (mul_subset_mul (M := M) (N := N)) ?_
    rw [← span_mul_span, IsFullLattice.span_eq_top, IsFullLattice.span_eq_top, ← mul_one x]
    exact mul_mem_mul mem_top mem_top

end FractionRing

end Mul

section Span

variable {R A V : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsFractionRing R A]
variable [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]

/-- The `R`-span of a finite set spanning `V` over `A` is a full lattice. In particular every
finite-dimensional vector space contains a lattice, the span of a basis. -/
theorem isFullLattice_span {s : Set V} (hs : s.Finite) (hspan : span A s = ⊤) :
    (span R s).IsFullLattice A where
  fg := ⟨hs.toFinset, by simp⟩
  linearIndepOn _ _ := (LinearIndependent.iff_fractionRing R A).mp
  span_eq_top := by rw [span_span_of_tower, hspan]

/-- The `R`-span of a finite `A`-basis `b` of `V` is a full `R`-lattice in `V` (over `A`). -/
instance _root_.Module.Basis.isFullLattice_span_range {ι : Type*} [Finite ι]
    (b : Module.Basis ι A V) :
    (span R (Set.range b)).IsFullLattice A :=
  isFullLattice_span (Set.finite_range b) b.span_eq

variable (R) in
/-- The `R`-span of a vector spanning a `K`-vector space is a full lattice, when `R → K` is
injective. -/
theorem isFullLattice_span_singleton {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K]
    [Module K V] [IsScalarTower R K V] {v : V} (hv : span K {v} = ⊤) :
    (span R {v}).IsFullLattice K := by
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [span_zero_singleton] at hv
    have : Subsingleton V := (subsingleton_iff K).mp (_root_.subsingleton_iff_bot_eq_top.mp hv)
    exact IsFullLattice.of_subsingleton _
  · let b : Basis Unit K V :=
      .mk (v := fun _ => v) (LinearIndependent.of_subsingleton () hv0) (by simp [hv])
    simpa only [b, Basis.coe_mk, Set.range_const] using IsFullLattice.span_range_basis (R := R) K b

/-- The image of `R` in a field `K` is a full lattice, when `R → K` is injective. -/
instance isFullLattice_one {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K] :
    (1 : Submodule R K).IsFullLattice K := by
  rw [one_eq_span]
  exact isFullLattice_span_singleton R (by simp)

end Span

section Squeeze

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

open scoped Pointwise in
/-- A submodule `M` of `V` squeezed between `D⁻¹ • N` and `D • N` for a nonzero integer `D` is a
full lattice when `N` is. -/
theorem IsFullLattice.of_nsmul_mem_of_nsmul_mem {N M : Submodule ℤ V} [N.IsFullLattice ℚ]
    {D : ℕ} (hD0 : D ≠ 0) (hNM : ∀ v ∈ N, D • v ∈ M) (hMN : ∀ v ∈ M, D • v ∈ N) :
    M.IsFullLattice ℚ := by
  have := IsLattice.finite ℚ N
  have hinj : Function.Injective (DistribSMul.toLinearMap ℤ V (D : ℤ)) := fun x y h ↦ by
    simp only [DistribSMul.toLinearMap_apply, natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℚ] at h
    exact smul_right_injective V (Nat.cast_ne_zero.mpr hD0) h
  have hfg : M.FG := fg_of_fg_map_injective _ hinj
    (FG.of_le_of_isNoetherian (T := N) (map_le_iff_le_comap.mpr fun v hv ↦ by
      simpa using hMN v hv))
  let a : ℚˣ := Units.mk0 (D : ℚ) (Nat.cast_ne_zero.mpr hD0)
  refine IsFullLattice.of_le_of_fg ℚ (M := a • N) (fun x hx ↦ ?_) hfg
  obtain ⟨v, hv, rfl⟩ := mem_smul_pointwise_iff_exists _ _ _ |>.mp hx
  simpa [a, Units.smul_def, Nat.cast_smul_eq_nsmul] using hNM v hv

end Squeeze

section Stabilizer

open scoped Pointwise

variable {R : Type*} (K : Type*) {V : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

section Free

variable (L : Submodule R V) [L.IsFullLattice K] [Module.Free R L]

/-- **The stabilizer of a free full lattice is its automorphism group.** A `K`-linear
automorphism of `V` with `g L = L` restricts to an `R`-linear automorphism of `L`, and every
`R`-linear automorphism of `L` extends uniquely to `V` (`LinearEquiv.extendOfIsFullLattice`). -/
noncomputable def stabilizerMulEquiv :
    MulAction.stabilizer (V ≃ₗ[K] V) (L : Set V) ≃* (L ≃ₗ[R] L) where
  toFun g := ((g : V ≃ₗ[K] V).restrictScalars R).ofSubmodules L L
    (SetLike.coe_injective (by
      -- The image of `L` under `g` is the pointwise translate `g • L`, which is `L`.
      have h := MulAction.mem_stabilizer_iff.mp g.property
      simp only [← Set.image_smul, LinearEquiv.smul_def] at h
      simpa only [Submodule.map_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply]
        using h))
  invFun e := ⟨LinearEquiv.extendOfIsFullLattice (K := K) e, by
    -- The extension maps `L` onto `L`, and its image of `L` is its pointwise translate of `L`.
    rw [MulAction.mem_stabilizer_iff, ← Set.image_smul]
    have h := congrArg SetLike.coe (LinearEquiv.extendOfIsFullLattice_map (K := K) e)
    simpa only [Submodule.map_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
      LinearEquiv.smul_def] using h⟩
  left_inv g := Subtype.ext (LinearEquiv.eq_extendOfIsFullLattice _ _ fun _ => rfl).symm
  right_inv e := LinearEquiv.ext fun x => Subtype.ext (LinearEquiv.extendOfIsFullLattice_apply e x)
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

/-- The restriction of a stabilizing automorphism acts on the lattice as the automorphism. -/
@[simp]
theorem coe_stabilizerMulEquiv_apply (g : MulAction.stabilizer (V ≃ₗ[K] V) (L : Set V)) (x : L) :
    (L.stabilizerMulEquiv K g x : V) = (g : V ≃ₗ[K] V) x :=
  (rfl)

/-- The extension of a lattice automorphism acts on the lattice as the automorphism. -/
@[simp]
theorem stabilizerMulEquiv_symm_apply_coe (e : L ≃ₗ[R] L) (x : L) :
    (((L.stabilizerMulEquiv K).symm e : V ≃ₗ[K] V) x) = (e x : V) :=
  LinearEquiv.extendOfIsFullLattice_apply e x

end Free

variable {L : Submodule R V} [L.IsFullLattice K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The stabilizer of a lattice is `GL_n` of the coefficients.** Given an `R`-basis `b` of a
full lattice `L ⊆ V`, sending a `K`-linear automorphism with `g L = L` to the matrix in `b` of its
restriction to `L` is an isomorphism onto `GL ι R`. Its matrix in the ambient `K`-basis
`b.extendOfIsFullLattice K` is the image of that matrix in `K`
(`Module.Basis.map_stabilizerMulEquivGL_apply`). -/
noncomputable def _root_.Module.Basis.stabilizerMulEquivGL (b : Basis ι R L) :
    MulAction.stabilizer (V ≃ₗ[K] V) (L : Set V) ≃* GL ι R :=
  haveI := Module.Free.of_basis b
  (L.stabilizerMulEquiv K).trans b.toGL

variable {K}

/-- The matrix `b.stabilizerMulEquivGL K g` is the matrix in `b` of the restriction of `g` to the
lattice. -/
@[simp]
theorem _root_.Module.Basis.coe_stabilizerMulEquivGL_apply (b : Basis ι R L)
    (g : MulAction.stabilizer (V ≃ₗ[K] V) (L : Set V)) :
    letI := Module.Free.of_basis b
    (b.stabilizerMulEquivGL K g : Matrix ι ι R) =
      LinearMap.toMatrix b b (L.stabilizerMulEquiv K g : L →ₗ[R] L) :=
  letI := Module.Free.of_basis b
  b.coe_toGL (L.stabilizerMulEquiv K g)

/-- The matrix of a lattice-stabilizing automorphism in the ambient basis extended from a lattice
basis `b` is the image in `K` of its integral matrix `b.stabilizerMulEquivGL K g`. -/
theorem _root_.Module.Basis.map_stabilizerMulEquivGL_apply (b : Basis ι R L)
    (g : MulAction.stabilizer (V ≃ₗ[K] V) (L : Set V)) :
    (b.stabilizerMulEquivGL K g : Matrix ι ι R).map (algebraMap R K) =
      LinearMap.toMatrix (b.extendOfIsFullLattice K) (b.extendOfIsFullLattice K)
        (g : V ≃ₗ[K] V) := by
  ext i j
  simp [LinearMap.toMatrix_apply, ← Basis.extendOfIsFullLattice_repr_coe K]

/-- The automorphism of `V` attached to `u ∈ GL ι R` is the linear map with matrix `u`, read in
`K`, in the ambient basis extended from the lattice basis `b`. -/
theorem _root_.Module.Basis.stabilizerMulEquivGL_symm_apply (b : Basis ι R L) (u : GL ι R) :
    (((b.stabilizerMulEquivGL K).symm u : V ≃ₗ[K] V) : V →ₗ[K] V) =
      Matrix.toLin (b.extendOfIsFullLattice K) (b.extendOfIsFullLattice K)
        ((u : Matrix ι ι R).map (algebraMap R K)) := by
  have h := b.map_stabilizerMulEquivGL_apply ((b.stabilizerMulEquivGL K).symm u)
  rw [MulEquiv.apply_symm_apply] at h
  rw [h, Matrix.toLin_toMatrix]

/-- **A `K`-linear automorphism stabilizes a lattice exactly when its matrix is integral and
invertible over `R`.** In the ambient basis extended from an `R`-basis `b` of `L`, the matrix of
`g` is the image in `K` of a matrix in `GL ι R` if and only if `g L = L`. -/
theorem _root_.Module.Basis.mem_stabilizer_iff_exists_map_eq_toMatrix (b : Basis ι R L)
    (g : V ≃ₗ[K] V) :
    g ∈ MulAction.stabilizer (V ≃ₗ[K] V) (L : Set V) ↔
      ∃ u : GL ι R, (u : Matrix ι ι R).map (algebraMap R K) =
        LinearMap.toMatrix (b.extendOfIsFullLattice K) (b.extendOfIsFullLattice K) g := by
  refine ⟨fun hg => ⟨b.stabilizerMulEquivGL K ⟨g, hg⟩,
    b.map_stabilizerMulEquivGL_apply ⟨g, hg⟩⟩, fun ⟨u, hu⟩ => ?_⟩
  have h : (((b.stabilizerMulEquivGL K).symm u : V ≃ₗ[K] V) : V →ₗ[K] V) = g := by
    rw [b.stabilizerMulEquivGL_symm_apply, hu, Matrix.toLin_toMatrix]
  rw [← LinearEquiv.toLinearMap_inj.mp h]
  exact ((b.stabilizerMulEquivGL K).symm u).property

omit [Fintype ι] [DecidableEq ι] in
/-- **Every unit is the determinant of a lattice automorphism.** For a full lattice `L` with a
nonempty `R`-basis `b` and a unit `u` of `R`, some `K`-linear automorphism of `V` with `g L = L`
has determinant `u`: the one whose matrix in `b` is an element of `GL ι R` of determinant `u`. -/
theorem _root_.Module.Basis.exists_mem_stabilizer_det_eq [Finite ι] [Nonempty ι] (b : Basis ι R L)
    (u : Rˣ) : ∃ g ∈ MulAction.stabilizer (V ≃ₗ[K] V) (L : Set V),
      LinearMap.det (g : V →ₗ[K] V) = algebraMap R K u := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨w, hw⟩ := Matrix.GeneralLinearGroup.det_surjective (n := ι) u
  refine ⟨_, ((b.stabilizerMulEquivGL K).symm w).property, ?_⟩
  rw [b.stabilizerMulEquivGL_symm_apply, LinearMap.det_toLin, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← Matrix.GeneralLinearGroup.val_det_apply, hw]

end Stabilizer

end Submodule

namespace IsLocalizedModule

variable {R : Type u} {K : Type v} {M : Type w} {V : Type*} [CommRing R] (S : Submonoid R)
  [CommRing K] [Algebra R K] [IsLocalization S K] [AddCommMonoid M] [Module R M]
  [Module.Finite R M] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- **The image of a finite module is a full lattice in its localization.** For a localization
`f : M → V` at `S` of a finite `R`-module, with `V` a module over a localization `K` of `R` at
`S`, the image of `f` is a full `R`-lattice in `V`: it is finitely generated, spans `V` over `K`,
and `R`-linear independence in `V` implies `K`-linear independence. -/
theorem isFullLattice_range (f : M →ₗ[R] V) [IsLocalizedModule S f] :
    (LinearMap.range f).IsFullLattice K where
  fg := by
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map f
  linearIndepOn _ _ h := h.localization K S
  span_eq_top := by
    rw [LinearMap.coe_range, ← Set.image_univ]
    exact span_eq_top_of_isLocalizedModule K S f Submodule.span_univ

end IsLocalizedModule

namespace TensorProduct

variable {R : Type u} {K : Type v} {M : Type w}

section CommRing

variable [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The unit pure tensors form a full lattice in the scalar extension of a finite module. -/
instance isFullLattice_range_mk_one [AddCommMonoid M] [Module R M] [Module.Finite R M] :
    (LinearMap.range (TensorProduct.mk R K M 1)).IsFullLattice K :=
  IsLocalizedModule.isFullLattice_range (nonZeroDivisors R) _

end CommRing

variable [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
variable [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

/-- Rationalizing the unit-tensor lattice recovers the scalar extension it sits in: base-changing
the unit-tensor equivalence and then rationalizing is the identity. -/
@[simp]
theorem rationalizationEquiv_baseChange_unitTmulEquiv (x : K ⊗[R] M) :
    Submodule.rationalizationEquiv (LinearMap.range (TensorProduct.mk R K M 1))
        (LinearEquiv.baseChange R K M _ (unitTmulEquiv R K M) x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul k m =>
    rw [LinearEquiv.baseChange_tmul, Submodule.rationalizationEquiv_tmul,
      coe_unitTmulEquiv_apply]
    exact (tmul_eq_smul_one_tmul k m).symm

/-- The bundled form of `rationalizationEquiv_baseChange_unitTmulEquiv`. -/
theorem unitTmulEquiv_baseChange_trans_rationalizationEquiv :
    (LinearEquiv.baseChange R K M _ (unitTmulEquiv R K M)).trans
        (Submodule.rationalizationEquiv (LinearMap.range (TensorProduct.mk R K M 1))) =
      LinearEquiv.refl K (K ⊗[R] M) :=
  LinearEquiv.ext rationalizationEquiv_baseChange_unitTmulEquiv

end TensorProduct

namespace Submodule.IsLattice

universe u v w

variable {R : Type u} {K : Type v} {V' : Type w}
variable [CommRing R] [IsDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [AddCommGroup V'] [Module R V'] [Module K V'] [IsScalarTower R K V']

variable (K) in
omit [IsDomain R] in
/-- Some nonzero multiple of every ambient vector lies in a submodule spanning the ambient space
over the fraction field `K`, in particular in a full lattice submodule. -/
theorem exists_ne_zero_smul_mem (S : Submodule R V') (hS : Submodule.span K (S : Set V') = ⊤)
    (v : V') : ∃ r : R, r ≠ 0 ∧ r • v ∈ S := by
  have := IsDomain.of_faithfulSMul R K
  have hv : v ∈ Submodule.span K (S : Set V') := by
    rw [hS]
    trivial
  obtain ⟨r, hr⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors R) K
    (S : Set V') v hv
  rw [Submodule.span_eq] at hr
  exact ⟨r, nonZeroDivisors.coe_ne_zero r, hr⟩

variable (K) in
omit [IsDomain R] in
/-- Two `R`-linear maps from the ambient space to a torsion-free `R`-module are equal if they agree
on a submodule spanning the ambient space over the fraction field `K`, in particular on a full
lattice. -/
theorem _root_.Submodule.linearMap_ext_of_span_eq_top {W : Type*} [AddCommMonoid W] [Module R W]
    [Module.IsTorsionFree R W] (S : Submodule R V') (hS : Submodule.span K (S : Set V') = ⊤)
    {f g : V' →ₗ[R] W} (h : ∀ v ∈ S, f v = g v) : f = g := by
  have := IsDomain.of_faithfulSMul R K
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨r, hr, hrv⟩ := exists_ne_zero_smul_mem K S hS v
  refine smul_right_injective W hr ?_
  simpa only [map_smul] using h _ hrv

variable (K) in
/-- Every element of a scalar extension `T ⊗[R] V'` has a nonzero multiple in the base change of a
submodule spanning `V'` over the fraction field `K`. -/
theorem _root_.Submodule.exists_ne_zero_smul_mem_baseChange {T : Type*} [CommSemiring T]
    [Algebra R T] (S : Submodule R V') (hS : Submodule.span K (S : Set V') = ⊤) (z : T ⊗[R] V') :
    ∃ r : R, r ≠ 0 ∧ r • z ∈ S.baseChange T := by
  induction z using TensorProduct.inductionOn with
  | tmul t x =>
    obtain ⟨r, hr, hrx⟩ := exists_ne_zero_smul_mem K S hS x
    refine ⟨r, hr, ?_⟩
    rw [← TensorProduct.tmul_smul]
    exact Submodule.tmul_mem_baseChange_of_mem t hrx
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨r₁, hr₁, h₁⟩ := h₁
    obtain ⟨r₂, hr₂, h₂⟩ := h₂
    refine ⟨r₂ * r₁, mul_ne_zero hr₂ hr₁, ?_⟩
    rw [smul_add, mul_smul, mul_comm, mul_smul]
    exact add_mem ((S.baseChange T).smul_of_tower_mem r₂ h₁)
      ((S.baseChange T).smul_of_tower_mem r₁ h₂)

variable (K) in
omit [IsDomain R] in
/-- The `R`-finrank of a submodule spanning the ambient space over the fraction field `K`, in
particular of a full lattice, equals the `K`-finrank of the ambient space. -/
theorem _root_.Submodule.finrank_eq_finrank (N : Submodule R V')
    (hN : Submodule.span K (N : Set V') = ⊤) :
    Module.finrank R N = Module.finrank K V' := by
  have := IsDomain.of_faithfulSMul R K
  have := N.isLocalizedModule_subtype_of_span_eq_top (nonZeroDivisors R) hN
  rw [IsFractionRing.finrank_right_eq (R := R) (S := K) (N := V'),
    IsLocalizedModule.finrank_eq (nonZeroDivisors R) N.subtype le_rfl]

variable (K) in
omit [IsDomain R] in
/-- **Clearing denominators.** A single nonzero scalar multiplies a finitely generated submodule
into a submodule spanning the ambient space over `K`, such as a full lattice. -/
theorem exists_ne_zero_forall_smul_mem (S : Submodule R V')
    (hS : Submodule.span K (S : Set V') = ⊤) {M : Submodule R V'} (hM : M.FG) :
    ∃ r : R, r ≠ 0 ∧ ∀ x ∈ M, r • x ∈ S := by
  have := IsDomain.of_faithfulSMul R K
  obtain ⟨r, hr, h⟩ := hM.exists_smul_mem_of_le_span (F := K) (nonZeroDivisors R) (M := S)
    (by rw [hS]; exact fun _ _ ↦ Submodule.mem_top)
  exact ⟨r, nonZeroDivisors.ne_zero hr, h⟩

variable (K) in
omit [IsDomain R] in
/-- A free full lattice and a spanning submodule contain a common free full lattice.
If the original lattice is already contained in the submodule, we can keep it unchanged. -/
theorem _root_.Submodule.IsFullLattice.exists_common_free_lattice (M N : Submodule R V')
    [M.IsFullLattice K] [Module.Free R M] (hN : Submodule.span K (N : Set V') = ⊤) :
    ∃ L : Submodule R V', Module.Free R L ∧ L.IsFullLattice K ∧ L ≤ M ∧ L ≤ N ∧
      (M ≤ N → L = M) := by
  by_cases h : M ≤ N
  · exact ⟨M, inferInstance, inferInstance, le_rfl, h, fun _ ↦ rfl⟩
  obtain ⟨r, hr, hrN⟩ := exists_ne_zero_forall_smul_mem K N hN (IsLattice.fg K M)
  let a := Units.mk0 (algebraMap R K r) ((map_ne_zero_iff _
    (IsFractionRing.injective R K)).mpr hr)
  let e := LinearEquiv.smulOfUnit (M := V') a
  have hle {P : Submodule R V'} (hP : ∀ w ∈ M, r • w ∈ P) :
      M.map (e.restrictScalars R).toLinearMap ≤ P := by
    rw [Submodule.map_le_iff_le_comap]
    intro w hw
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply]
    unfold e
    rw [LinearEquiv.smulOfUnit_apply, Units.val_mk0, IsScalarTower.algebraMap_smul]
    exact hP w hw
  refine ⟨M.map (e.restrictScalars R).toLinearMap, ?_, ?_,
    hle (fun _ hw ↦ M.smul_mem r hw), hle hrN, fun h' ↦ (h h').elim⟩
  · exact Module.Free.of_equiv (M.equivMapOfInjective _ (e.restrictScalars R).injective)
  · rw [LinearEquiv.restrictScalars_toLinearMap]
    exact IsFullLattice.map M e

variable (K) in
/-- **Commensurability over a discrete valuation ring.** A power of the maximal ideal multiplies a
finitely generated submodule into a full lattice. -/
theorem _root_.Submodule.IsFullLattice.exists_maximalIdeal_pow_smul_le [IsDiscreteValuationRing R]
    (S : Submodule R V') [S.IsFullLattice K] {M : Submodule R V'} (hM : M.FG) :
    ∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n • M ≤ S := by
  obtain ⟨r, hr0, hr⟩ :=
    exists_ne_zero_forall_smul_mem K S (IsFullLattice.span_eq_top (A := K) (M := S)) hM
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  -- The ideal `(r)` is a power `(ϖ ^ n) = 𝔪 ^ n` of the maximal ideal.
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (Ideal.span_singleton_eq_bot.not.mpr hr0) hϖ
  have hm : IsLocalRing.maximalIdeal R ^ n = Ideal.span {r} := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, hn]
  refine ⟨n, Submodule.smul_le.mpr fun s hs x hx ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (hm ▸ hs)
  rw [mul_smul]
  exact S.smul_mem c (hr x hx)

variable (K) in
/-- **Full lattices of a plane are spanned by two vectors.** Over a principal ideal domain, a full
lattice is free of rank the dimension of the ambient space, so in a space of dimension at most two
it is spanned by two vectors. -/
theorem _root_.Submodule.IsFullLattice.exists_span_pair_eq [IsPrincipalIdealRing R]
    (M : Submodule R V') [M.IsFullLattice K] (h : finrank K V' ≤ 2) :
    ∃ e f : V', span R {e, f} = M := by
  have := IsLattice.finite K M
  have := Module.IsTorsionFree.trans K (S := R) (M := V')
  obtain ⟨s, hs, rfl⟩ := (IsLattice.fg K M).exists_span_set_encard_eq_spanFinrank
  -- A free module of rank `n` needs exactly `n` generators.
  have h₂ : (span R s).spanFinrank ≤ 2 := by
    rwa [← spanFinrank_top, ← finrank_eq_spanFinrank_of_free, IsFullLattice.finrank_eq K]
  interval_cases hn : (span R s).spanFinrank
  · obtain rfl := Set.encard_eq_zero.1 (by simpa using hs)
    exact ⟨0, 0, by simp⟩
  · obtain ⟨e, rfl⟩ := Set.encard_eq_one.1 (by simpa using hs)
    exact ⟨e, e, by simp⟩
  · obtain ⟨e, f, -, rfl⟩ := Set.encard_eq_two.1 (by simpa using hs)
    exact ⟨e, f, rfl⟩

section Pointwise

open scoped Pointwise

/-- Over a valuation ring, a homothety either sends a submodule `N` to a submodule containing
`N` or sends it into the maximal-ideal multiple of `N`. -/
theorem _root_.Submodule.le_smul_or_smul_le_maximalIdeal_smul [ValuationRing R]
    (N : Submodule R V') (a : Kˣ) : N ≤ a • N ∨ a • N ≤ IsLocalRing.maximalIdeal R • N := by
  rcases ValuationRing.isInteger_or_isInteger R (a : K) with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [Submodule.units_smul_eq_smul_of_val_eq (a := a) hr.symm]
    by_cases hu : IsUnit r
    · exact Or.inl (Submodule.smul_eq_self_of_isUnit hu).symm.le
    · right
      rw [← Submodule.ideal_span_singleton_smul]
      apply Submodule.smul_mono_left
      rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hu
  · refine Or.inl ((Submodule.le_pointwise_smul_iff (g := a)).mpr ?_)
    exact (Submodule.units_smul_eq_smul_of_val_eq
      ((Units.val_inv_eq_inv_val a).trans hr.symm) N).trans_le
        (Submodule.smul_le_self_of_tower r N)

/-- Over a valuation ring, a homothety moving a submodule `N` strictly inside itself moves
it into the maximal-ideal multiple of `N`. -/
theorem _root_.Submodule.smul_le_maximalIdeal_smul_of_smul_lt [ValuationRing R]
    {a : Kˣ} {N : Submodule R V'} (h : a • N < N) : a • N ≤ IsLocalRing.maximalIdeal R • N :=
  (N.le_smul_or_smul_le_maximalIdeal_smul a).resolve_left h.not_ge

variable [IsDiscreteValuationRing R]

omit [IsFractionRing R K] in
/-- Over a discrete valuation ring, the maximal ideal multiplies a submodule as a uniformizer,
viewed as a nonzero scalar of `K`, does. -/
theorem _root_.Submodule.maximalIdeal_smul_eq_units_smul {ϖ : R} (hϖ : Irreducible ϖ) {π : Kˣ}
    (hπ : (π : K) = algebraMap R K ϖ) (N : Submodule R V') :
    IsLocalRing.maximalIdeal R • N = π • N := by
  rw [hϖ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul,
    Submodule.units_smul_eq_smul_of_val_eq hπ]

omit [IsFractionRing R K] in
/-- Over a discrete valuation ring, the `n`-th power of the maximal ideal multiplies a submodule
as the `n`-th power of a uniformizer, viewed as a nonzero scalar of `K`, does. -/
theorem _root_.Submodule.maximalIdeal_pow_smul_eq_units_pow_smul {ϖ : R} (hϖ : Irreducible ϖ)
    {π : Kˣ} (hπ : (π : K) = algebraMap R K ϖ) (n : ℕ) (N : Submodule R V') :
    IsLocalRing.maximalIdeal R ^ n • N = π ^ n • N := by
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.units_smul_eq_smul_of_val_eq (by rw [Units.val_pow_eq_pow_val, hπ, map_pow])]

variable (R K V') in
omit [IsFractionRing R K] in
/-- Over a discrete valuation ring, the maximal ideal multiplies every submodule as a uniformizer,
viewed as a nonzero scalar of a field that is a faithful algebra over the ring, does. -/
theorem _root_.Submodule.exists_units_maximalIdeal_smul_eq [FaithfulSMul R K] :
    ∃ (ϖ : R) (π : Kˣ), Irreducible ϖ ∧ (π : K) = algebraMap R K ϖ ∧
      ∀ N : Submodule R V', IsLocalRing.maximalIdeal R • N = π • N := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R K)).2 hϖ.ne_zero
  exact ⟨ϖ, Units.mk0 _ hϖ0, hϖ, rfl,
    Submodule.maximalIdeal_smul_eq_units_smul hϖ (Units.val_mk0 hϖ0)⟩

/-- On submodules over a discrete valuation ring, every nonzero scalar of its fraction field acts
as an integral power of a uniformizer, since it is a unit of the ring times such a power. -/
theorem _root_.Submodule.exists_smul_eq_zpow_smul {ϖ : R} (hϖ : Irreducible ϖ) {π : Kˣ}
    (hπ : (π : K) = algebraMap R K ϖ) (a : Kˣ) :
    ∃ n : ℤ, ∀ N : Submodule R V', a • N = π ^ n • N := by
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ a.ne_zero
  have hau : a = Units.map (algebraMap R K).toMonoidHom u * π ^ n := by
    ext
    rw [hu, Units.smul_def, Algebra.smul_def]
    simp [hπ]
  refine ⟨n, fun N => ?_⟩
  rw [hau, mul_smul]
  exact (Submodule.units_smul_eq_smul_of_val_eq (c := (u : R)) rfl _).trans
    (Submodule.smul_eq_self_of_isUnit u.isUnit)

omit [IsFractionRing R K] in
/-- On submodules over a discrete valuation ring, the integral powers of two uniformizers, viewed
as nonzero scalars of `K`, act in the same way, since the uniformizers differ by a unit. -/
theorem _root_.Submodule.zpow_smul_eq_zpow_smul_of_irreducible {ϖ ϖ' : R} (hϖ : Irreducible ϖ)
    (hϖ' : Irreducible ϖ') {π π' : Kˣ} (hπ : (π : K) = algebraMap R K ϖ)
    (hπ' : (π' : K) = algebraMap R K ϖ') (n : ℤ) (N : Submodule R V') :
    π' ^ n • N = π ^ n • N := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible R hϖ hϖ'
  have hπu : π' = Units.map (algebraMap R K).toMonoidHom u * π := by
    ext
    simp [hπ, hπ', ← hu, mul_comm]
  rw [hπu, mul_zpow, mul_smul, ← map_zpow]
  exact (Submodule.units_smul_eq_smul_of_val_eq (c := ((u ^ n : Rˣ) : R)) rfl _).trans
    (Submodule.smul_eq_self_of_isUnit (u ^ n).isUnit)

/-- **Rigidity of the submodules between `𝔪 N` and `N`.** Over a discrete valuation ring with
maximal ideal `𝔪`, if `M` lies between `𝔪 N` and `N`, a homothety which places `M` strictly
between them fixes `M`. -/
theorem _root_.Submodule.smul_eq_self_of_maximalIdeal_smul_lt {a : Kˣ} {N M : Submodule R V'}
    (hM : IsLocalRing.maximalIdeal R • N ≤ M) (hMN : M ≤ N)
    (h₁ : IsLocalRing.maximalIdeal R • N < a • M) (h₂ : a • M < N) : a • M = M := by
  obtain ⟨ϖ, π, hϖ, hπ, h𝔪⟩ := Submodule.exists_units_maximalIdeal_smul_eq R K V'
  obtain ⟨n, ha⟩ := Submodule.exists_smul_eq_zpow_smul (V' := V') hϖ hπ a
  rw [h𝔪] at hM h₁
  rw [ha] at h₁ h₂ ⊢
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · -- For `n < 0`, `ϖⁿ M` contains `ϖ⁻¹ M`, which contains `ϖ⁻¹ ϖ N = N`.
    refine absurd h₂ (not_lt_of_ge ?_)
    calc N = π ^ (-1 : ℤ) • π • N := by rw [zpow_neg_one, inv_smul_smul]
      _ ≤ π ^ (-1 : ℤ) • M := Submodule.pointwise_smul_le_pointwise_smul_iff.2 hM
      _ ≤ π ^ n • M := Submodule.zpow_smul_le_zpow_smul hπ (by omega) M
  · rw [zpow_zero, one_smul]
  · -- For `n > 0`, `ϖⁿ M` lies in `ϖ M`, which lies in `ϖ N`.
    refine absurd h₁ (not_lt_of_ge ?_)
    calc π ^ n • M ≤ π ^ (1 : ℤ) • M := Submodule.zpow_smul_le_zpow_smul hπ (by omega) M
      _ ≤ π • N := by
        rw [zpow_one]
        exact Submodule.pointwise_smul_le_pointwise_smul_iff.2 hMN

variable (K) in
/-- Over a discrete valuation ring with maximal ideal `𝔪`, every submodule between `𝔪 L` and a full
lattice `L` is a full lattice. -/
theorem _root_.Submodule.IsFullLattice.of_maximalIdeal_smul_le {L M : Submodule R V'}
    [L.IsFullLattice K] (h₁ : IsLocalRing.maximalIdeal R • L ≤ M) (h₂ : M ≤ L) :
    M.IsFullLattice K := by
  have : M.IsLattice K := IsLattice.mono K h₂
  obtain ⟨-, π, -, -, h𝔪⟩ := Submodule.exists_units_maximalIdeal_smul_eq R K V'
  -- `𝔪 L = ϖ L` is the translate of `L` by the unit `ϖ` of `K`, hence a full lattice.
  exact IsFullLattice.of_le K (M := π • L) ((h𝔪 L).symm.le.trans h₁)

end Pointwise

end Submodule.IsLattice

namespace Submodule

section PowSMul

variable {O F V : Type*} [CommRing O] [Field F] [Algebra O F] [AddCommGroup V] [Module F V]
  [Module O V] [IsScalarTower O F V] {u : F}

/-- If every scalar is moved into `O` by a power of `u`, then every vector is moved into a spanning
`O`-submodule by a power of `u`. -/
theorem exists_pow_smul_mem_of_span_eq_top [IsFractionRing O F]
    (hu : ∀ f : F, ∃ n : ℕ, ∃ r : O, u ^ n * f = algebraMap O F r) (L : Submodule O V)
    (hL : span F (L : Set V) = ⊤) (v : V) : ∃ n : ℕ, u ^ n • v ∈ L := by
  obtain ⟨c, hc, hcv⟩ := IsLattice.exists_ne_zero_smul_mem F L hL v
  have hc' : algebraMap O F c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).2 hc
  obtain ⟨n, r, hr⟩ := hu (algebraMap O F c)⁻¹
  refine ⟨n, ?_⟩
  have h : u ^ n • v = r • c • v := by
    rw [← algebraMap_smul F c v, ← algebraMap_smul F r, ← hr, smul_smul,
      inv_mul_cancel_right₀ hc']
  rw [h]
  exact L.smul_mem r hcv

/-- Let `Q` and `L` be submodules over algebras `A` and `O` in a field `F`, with `Q` spanning `V`.
If every scalar lies in `A + uⁿ O` for all `n`, and every vector is moved into `L` by a power of
`u`, then every vector lies in `Q + uⁿ L` for all `n`. -/
theorem exists_sub_eq_zpow_smul_of_span_eq_top {A : Type*} [CommRing A] [Algebra A F] [Module A V]
    [IsScalarTower A F V]
    (happrox : ∀ (f : F) (n : ℤ), ∃ a : A, ∃ r : O,
      f - algebraMap A F a = u ^ n * algebraMap O F r)
    (Q : Submodule A V) (L : Submodule O V) (hQ : span F (Q : Set V) = ⊤)
    (hL : ∀ v : V, ∃ m : ℤ, u ^ m • v ∈ L) (v : V) (n : ℤ) :
    ∃ a ∈ Q, ∃ w ∈ L, v - a = u ^ n • w := by
  rcases eq_or_ne u 0 with rfl | hu
  · -- For `u = 0` the case `n = 1` of `happrox` says that `A → F` is surjective, so `Q = V`.
    have hs : Function.Surjective (algebraMap A F) := fun f => by
      obtain ⟨a, r, h⟩ := happrox f 1
      exact ⟨a, by rwa [zpow_one, zero_mul, sub_eq_zero, eq_comm] at h⟩
    have hQ' := restrictScalars_span A F hs (Q : Set V)
    rw [hQ, span_eq, restrictScalars_top] at hQ'
    exact ⟨v, hQ' ▸ mem_top, 0, L.zero_mem, by rw [sub_self, smul_zero]⟩
  have hv : v ∈ span F (Q : Set V) := hQ ▸ mem_top
  -- Include an arbitrary coefficient in the induction motive so that scalar multiplication
  -- preserves the approximation property without requiring `Q` to be a vector subspace.
  have h : ∀ c : F, ∀ n : ℤ, ∃ a ∈ Q, ∃ w ∈ L, c • v - a = u ^ n • w := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      intro c n
      obtain ⟨m, hm⟩ := hL x
      obtain ⟨p, r, hp⟩ := happrox c (n + m)
      refine ⟨p • x, Q.smul_mem p hx, r • (u ^ m • x), L.smul_mem r hm, ?_⟩
      rw [← algebraMap_smul F p x, ← algebraMap_smul F r (u ^ m • x), ← sub_smul, hp, smul_smul,
        smul_smul, zpow_add₀ hu]
      congr 1
      ring
    | zero => intro c n; exact ⟨0, Q.zero_mem, 0, L.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      intro c n
      obtain ⟨a, ha, w, hw, hwa⟩ := hx c n
      obtain ⟨b, hb, z, hz, hzb⟩ := hy c n
      refine ⟨a + b, Q.add_mem ha hb, w + z, L.add_mem hw hz, ?_⟩
      rw [smul_add, smul_add, ← hwa, ← hzb]
      abel
    | smul d x _ hx =>
      intro c n
      simpa only [smul_smul] using hx (c * d) n
  simpa only [one_smul] using h 1 n

end PowSMul

end Submodule
