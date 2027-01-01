/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.Module.Lattice
import Mathlib.RingTheory.Finiteness.Cofinite
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.LinearAlgebra.Unimodular
import TauCeti.RingTheory.Valuation.FinsetDvd
import TauCeti.RingTheory.Valuation.ValuationRing.Free

/-!
# Full lattices over a valuation ring

Let `R` be a valuation ring with fraction field `K` and `V` a `K`-vector space. A valuation ring
need not be Noetherian (the ring of integers of `ℂ_p`, or of `ℂ` at a place above `p`, is not),
so a submodule of a finitely generated `R`-module need not be finitely generated, and
`Submodule.isFullLattice_comap`, stated for Noetherian rings, does not apply. The part `S ∩ Z` of
a full lattice `S` lying in a `K`-subspace `Z` is still a full lattice of `Z`: it is the kernel of
`S → V ⧸ Z`, whose image is finitely generated and torsion-free, hence free, so `S ∩ Z` is a
direct summand of `S`, hence finitely generated, and it spans `Z` because every vector has a
nonzero multiple in `S`. Every lattice over `R` is free, so these lattices are free of rank
`dim Z` (`Submodule.IsFullLattice.finrank_eq`).

## Main results

* `Submodule.IsLattice.free_of_valuationRing`: a lattice over a valuation ring is free.
* `Submodule.IsFullLattice.finrank_residueField_tensorProduct`: the reduction `κ ⊗[R] L` of a full
  lattice `L` in `V` over the residue field `κ` of a valuation ring has dimension `dim V`.
* `Submodule.isComplemented_comap_subtype_of_valuationRing`: for a finitely generated
  `R`-submodule `S` and a `K`-subspace `Z`, `S ∩ Z` is a direct summand of `S`, for any algebra
  map `R → K` (`R` acts on `V` through its image in `K`, again a valuation ring).
* `Submodule.fg_inf_restrictScalars_of_valuationRing`: `S ∩ Z` is finitely generated.
* `Submodule.IsFullLattice.inf_of_valuationRing`: the intersection of two full lattices is a full
  lattice.
* `Submodule.isFullLattice_comap_of_valuationRing`: the pullback of a full lattice along an
  injective `K`-linear map is a full lattice; the instance
  `Submodule.isFullLattice_comap_subtype_of_valuationRing` is the case of a subspace `Z`.
* `Submodule.isFullLattice_map_inf_of_valuationRing`: for a `K`-subspace `A` and a `K`-linear map
  `p` with `p A = U`, the image `p (S ∩ A)` is a full lattice of `U`; for subspaces `Z ≤ A` and
  `p : V → Z` restricting to the identity of `Z`, it contains `S ∩ Z`
  (`Submodule.comap_subtype_le_map_inf_of_le`, in `TauCeti.LinearAlgebra.Projection.LeftInverse`).
* `Submodule.smul_mem_of_notMem_maximalIdeal_smul`: if a submodule `M` contains a multiple of `v`
  outside `𝔪 N`, it contains all multiples of `v` in `N`.
* `Submodule.IsFullLattice.exists_smul_mem_notMem_maximalIdeal_smul`: a full lattice `L`
  contains a multiple of any nonzero vector outside `𝔪 L`.
* `Submodule.exists_units_maximalIdeal_smul_lt_and_smul_lt`: over a discrete valuation ring, if
  `𝔪 L ⊊ M ⊊ L`, then `M` and a multiple of `L` are in the opposite position.

## References

* [Stacks Project, Tag 0539](https://stacks.math.columbia.edu/tag/0539): finitely generated
  torsion-free modules over a valuation ring are free.
-/

public section

open IsLocalRing Module
open scoped Pointwise TensorProduct

namespace Submodule

variable {R K V W U : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]
  [AddCommGroup U] [Module R U] [Module K U] [IsScalarTower R K U]

variable (K) in
/-- A lattice `M` over a valuation ring `R`, in a module over a field `K` containing `R`, is a
free `R`-module. -/
theorem IsLattice.free_of_valuationRing [FaithfulSMul R K] (M : Submodule R V) [M.IsLattice K] :
    Module.Free R M :=
  have := Module.IsTorsionFree.trans_faithfulSMul R K V
  free_of_fg_of_valuationRing (IsLattice.fg K M)

variable (K) in
/-- **The reduction of a full lattice.** For a full lattice `L` in `V` over a valuation ring `R`
with residue field `κ`, the `κ`-vector space `κ ⊗[R] L ≅ L ⧸ 𝔪 L` has dimension `dim V`. -/
theorem IsFullLattice.finrank_residueField_tensorProduct [IsFractionRing R K] (L : Submodule R V)
    [L.IsFullLattice K] :
    finrank (ResidueField R) (ResidueField R ⊗[R] L) = finrank K V := by
  have := IsLattice.free_of_valuationRing K L
  rw [finrank_baseChange, IsFullLattice.finrank_eq K L]

/-- Over a valuation ring `R` with an algebra map to a field `K` (not necessarily injective), for a
finitely generated `R`-submodule `S` and a `K`-subspace `Z` of `V`, the part `S ∩ Z` of `S` lying
in `Z` is a direct summand of `S`. -/
theorem isComplemented_comap_subtype_of_valuationRing {S : Submodule R V} (hS : S.FG)
    (Z : Submodule K V) : IsComplemented ((Z.restrictScalars R).comap S.subtype) := by
  -- `R` acts on `V` through its image `R'` in `K`, a valuation ring acting faithfully on `K`.
  let R' := (algebraMap R K).range
  let : Algebra R R' := (algebraMap R K).rangeRestrict.toAlgebra
  have hR : Function.Surjective (algebraMap R R') := (algebraMap R K).rangeRestrict_surjective
  have : ValuationRing R' := hR.valuationRing
  have : IsScalarTower R R' V := .of_algebraMap_smul fun r v ↦ algebraMap_smul K r v
  obtain ⟨S, rfl⟩ : ∃ S' : Submodule R' V, S'.restrictScalars R = S :=
    ⟨span R' S, by rw [restrictScalars_span R R' hR, span_eq]⟩
  have : Module.Finite R' S := .of_fg (hS.of_restrictScalars R)
  have := Module.IsTorsionFree.trans_faithfulSMul R' K (V ⧸ Z)
  -- `S ∩ Z` is the kernel of `S → V ⧸ Z`, whose target is torsion-free over `R'`.
  obtain ⟨C, hC⟩ := ((Z.mkQ.restrictScalars R') ∘ₗ S.subtype).isComplemented_ker_of_valuationRing
  simp only [LinearMap.ker_comp, LinearMap.ker_restrictScalars, ker_mkQ] at hC
  -- The `R`-submodules of `S` and of `S.restrictScalars R` are the same.
  have hCR := (isCompl_restrictScalars_iff R).2 hC
  exact ⟨C.restrictScalars R, hCR⟩

/-- Over a valuation ring `R` with an algebra map to a field `K`, the part `S ∩ Z` of a finitely
generated `R`-submodule `S` lying in a `K`-subspace `Z` is finitely generated. -/
theorem fg_inf_restrictScalars_of_valuationRing {S : Submodule R V} (hS : S.FG)
    (Z : Submodule K V) : (S ⊓ Z.restrictScalars R).FG := by
  have : Module.Finite R S := .of_fg hS
  obtain ⟨_, h⟩ := isComplemented_comap_subtype_of_valuationRing hS Z
  rw [← map_comap_subtype]
  exact (CoFG.fg_of_isCompl h.symm CoFG.of_finite).map S.subtype

/-- Over a valuation ring `R` with fraction field `K`, the intersection of two full lattices is a
full lattice. -/
instance IsFullLattice.inf_of_valuationRing [IsFractionRing R K] (S T : Submodule R V)
    [S.IsFullLattice K] [T.IsFullLattice K] : (S ⊓ T).IsFullLattice K :=
  have := Module.IsTorsionFree.trans_faithfulSMul R K V
  IsFullLattice.inf_of_fg S T ((IsLattice.fg K S).inf_of_valuationRing (IsLattice.fg K T))

/-- Over a valuation ring `R` with fraction field `K`, the pullback of a full lattice `S` of `V`
along an injective `K`-linear map `f : W → V` is a full lattice of `W`. -/
theorem isFullLattice_comap_of_valuationRing [IsFractionRing R K] (S : Submodule R V)
    [S.IsFullLattice K] (f : W →ₗ[K] V) (hf : Function.Injective f) :
    (S.comap (f.restrictScalars R)).IsFullLattice K where
  __ := IsLattice.of_fg K <| fg_of_fg_map_injective (f.restrictScalars R) hf <| by
    rw [map_comap_eq, LinearMap.range_restrictScalars, inf_comm]
    exact fg_inf_restrictScalars_of_valuationRing (IsLattice.fg K S) _
  span_eq_top := by
    refine eq_top_iff.2 fun w _ ↦ ?_
    obtain ⟨r, hr, hrw⟩ :=
      IsLattice.exists_ne_zero_smul_mem K S IsFullLattice.span_eq_top (f w)
    have hu : IsUnit (algebraMap R K r) :=
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hr).isUnit
    rw [← smul_mem_iff_of_isUnit _ hu, algebraMap_smul]
    exact subset_span (by simpa using hrw)

/-- Over a valuation ring `R` with fraction field `K`, the part `S ∩ Z` of a full lattice `S` of
`V` lying in a `K`-subspace `Z` is a full lattice of `Z`. -/
instance isFullLattice_comap_subtype_of_valuationRing [IsFractionRing R K] (S : Submodule R V)
    [S.IsFullLattice K] (Z : Submodule K V) :
    (S.comap (Z.subtype.restrictScalars R)).IsFullLattice K :=
  isFullLattice_comap_of_valuationRing S Z.subtype Z.injective_subtype

/-- Over a valuation ring `R` with fraction field `K`, let `S` be a full lattice of `V`, `A` a
`K`-subspace of `V` and `p : V → U` a `K`-linear map with `p A = U`. Then the image `p (S ∩ A)`
is a full lattice of `U`. -/
theorem isFullLattice_map_inf_of_valuationRing [IsFractionRing R K] (S : Submodule R V)
    [S.IsFullLattice K] {A : Submodule K V} (p : V →ₗ[K] U) (hA : A.map p = ⊤) :
    ((S ⊓ A.restrictScalars R).map (p.restrictScalars R)).IsFullLattice K := by
  have hsurj : Function.Surjective (p ∘ₗ A.subtype) := by
    rwa [← LinearMap.range_eq_top, LinearMap.range_comp, range_subtype]
  have := isFullLattice_map (S.comap (A.subtype.restrictScalars R)) _ hsurj
  simpa [LinearMap.restrictScalars_comp, map_comp, map_comap_eq, LinearMap.range_restrictScalars,
    inf_comm] using this

/-- Let `M` and `N` be submodules over a valuation ring. If `M` contains a multiple of `v` outside
`𝔪 N`, it contains all multiples of `v` that lie in `N`. -/
theorem smul_mem_of_notMem_maximalIdeal_smul [IsFractionRing R K] {M N : Submodule R V} {v : V}
    {a b : K} (ha : a • v ∈ M) (ha' : a • v ∉ maximalIdeal R • N) (hb : b • v ∈ N) :
    b • v ∈ M := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha'
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  rcases ValuationRing.isInteger_or_isInteger R (b / a) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have : b • v = r • a • v := by
      rw [← algebraMap_smul K r, smul_smul, hr, div_mul_cancel₀ _ ha0]
    exact this ▸ M.smul_mem r ha
  · have hab : a • v = r • b • v := by
      rw [← algebraMap_smul K r, smul_smul, hr, inv_div, div_mul_cancel₀ _ hb0]
    by_cases hu : IsUnit r
    · rwa [hab, smul_mem_iff_of_isUnit _ hu] at ha
    · exact absurd (hab ▸ smul_mem_smul ((mem_maximalIdeal r).2 hu) hb) ha'

variable (K) in
/-- A full lattice `L` over a valuation ring contains a multiple of any nonzero vector outside
`𝔪 L`. -/
theorem IsFullLattice.exists_smul_mem_notMem_maximalIdeal_smul [IsFractionRing R K] {v : V}
    (hv : v ≠ 0) (L : Submodule R V) [L.IsFullLattice K] :
    ∃ a : K, a • v ∈ L ∧ a • v ∉ maximalIdeal R • L := by
  have := IsLattice.free_of_valuationRing K L
  have : Module.Finite R L := .of_fg (IsLattice.fg K L)
  let b := Module.Free.chooseBasis R L
  -- Divide `v` by a coordinate so that all coordinates become integral and one of them is `1`.
  obtain ⟨z, j, -, hz, hzv⟩ :=
    TauCeti.ValuationRing.exists_eq_one_and_algebraMap_comp_eq_smul (R := R)
      (x := (b.extendOfIsFullLattice K).repr v) (by simpa using hv)
  have hr (i) : b.repr (b.equivFun.symm z) i = z i := by
    rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]
  have hl : ((b.extendOfIsFullLattice K).repr v j)⁻¹ • v = (b.equivFun.symm z : L) :=
    (b.extendOfIsFullLattice K).ext_elem fun i ↦ by
      rw [b.extendOfIsFullLattice_repr_coe K, hr, map_smul]
      simpa using (congrFun hzv i).symm
  refine ⟨_, hl ▸ (b.equivFun.symm z).property, ?_⟩
  rw [hl, ← mem_smul_top_iff]
  have hu : IsUnimodular R (b.equivFun.symm z) :=
    isUnimodular_of_apply_eq_one (f := b.coord j) ((hr j).trans hz)
  exact hu.notMem_smul_top (maximalIdeal.isMaximal R).ne_top

omit [ValuationRing R] in
/-- Let `L` and `M` be submodules over a discrete valuation ring. If `𝔪 L ⊊ M ⊊ L`, then
`𝔪 M ⊊ π L ⊊ M` for a nonzero scalar `π` of the fraction field which acts on submodules as the
maximal ideal `𝔪` does. So `M` and the multiple `π L` of `L` are in the opposite position. -/
theorem exists_units_maximalIdeal_smul_lt_and_smul_lt [IsFractionRing R K]
    [IsDiscreteValuationRing R] {L M : Submodule R V} (h₁ : maximalIdeal R • L < M) (h₂ : M < L) :
    ∃ π : Kˣ, maximalIdeal R • M < π • L ∧ π • L < M ∧
      ∀ N : Submodule R V, maximalIdeal R • N = π • N := by
  obtain ⟨-, π, -, -, h𝔪⟩ := exists_units_maximalIdeal_smul_eq R K V
  exact ⟨π, h𝔪 M ▸ pointwise_smul_lt_pointwise_smul_iff.2 h₂, h𝔪 L ▸ h₁, h𝔪⟩

end Submodule
