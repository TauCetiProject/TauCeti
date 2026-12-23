/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.FixedPoint.Existence
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.MonoidAlgebra
public import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Hypersurface
import TauCeti.Topology.KrullDimension.Basic
import Mathlib.RingTheory.FiniteType

/-!
# Fixed points of a torus on a closed projective subset

A closed invariant subset of dimension at least `d` of a projective representation of a
split torus over an algebraically closed field contains at least `d + 1` distinct closed
fixed points.

The dual basis of a weight basis gives a cover by standard opens invariant under every rational
translation. If the weights are distinct, the closed points fixed by every rational translation
of the split torus are exactly the coordinate lines, so their cardinality is that of the basis
index type.

For the lower bound, apply the Borel fixed-point theorem to choose a fixed point and take a
coordinate hyperplane avoiding it.
A positive-dimensional closed subset meets this hyperplane in dimension at least one less.
Induction on the requested lower bound for the dimension therefore applies even to reducible
subsets.

## References

* J. S. Milne, *Algebraic Groups*, online notes v2.00, Proposition 21.20 and Corollary 21.21.
-/

public section

open AlgebraicGeometry WithConv TopologicalSpace

namespace TauCeti.Comodule

universe u

section Ring

variable {k X M : Type u} [CommRing k] [CommGroup X] [AddCommMonoid M] [Module k M]
  [Comodule k (MonoidAlgebra k X) M]

/-- The standard open defined by a dual coordinate of a weight basis is invariant under
every rational translation of the diagonalizable group. -/
theorem _root_.Module.Basis.projectivePointTranslation_preimage_basicOpen_coord
    {ι : Type*} (b : Module.Basis ι k M) (wt : ι → X)
    (hb : ∀ i, b i ∈ weightSpace k X M (wt i)) (i : ι)
    (g : WithConv (MonoidAlgebra k X →ₐ[k] k)) :
    (projectivePointTranslation (H := MonoidAlgebra k X) (M := M) g).hom ⁻¹ᵁ
      Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M))
        (_root_.SymmetricAlgebra.ι k (Module.Dual k M) (b.coord i)) =
      Proj.basicOpen _ (_root_.SymmetricAlgebra.ι k (Module.Dual k M) (b.coord i)) := by
  classical
  have haction (j : ι) : basePointsRepresentation (H := MonoidAlgebra k X) M g (b j) =
      g.ofConv (MonoidAlgebra.single (wt j) 1) • b j := by
    apply basePointsRepresentation_apply_of_mem_weightSpace g
      (c := ⟨MonoidAlgebra.single (wt j) 1, MonoidAlgebra.isGroupLikeElem_single_one _⟩)
    rw [groupLikeWeightSpace_single_one]
    exact hb j
  have hdual : (basePointsRepresentation (H := MonoidAlgebra k X) M g).dualMap (b.coord i) =
      g.ofConv (MonoidAlgebra.single (wt i) 1) • b.coord i := by
    apply b.ext
    intro j
    rw [LinearMap.dualMap_apply, haction, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  have hu : IsUnit (g.ofConv (MonoidAlgebra.single (wt i) 1)) :=
    (MonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) (wt i)).isUnit.map g.ofConv
  rw [projectivePointTranslation_preimage_basicOpen, _root_.SymmetricAlgebra.map_apply_ι,
    hdual, map_smul, Algebra.smul_def]
  ext x
  exact not_congr (x.asHomogeneousIdeal.toIdeal.unit_mul_mem_iff_mem (hu.map (algebraMap k _)))

end Ring

variable {k X M : Type u} [Field k] [CommGroup X] [AddCommGroup M] [Module k M]
  [Comodule k (MonoidAlgebra k X) M] [Module.Finite k M]

/-- Every projective point of a finite-dimensional representation of a diagonalizable group
belongs to an affine chart defined by a linear form, invariant under every rational translation. -/
theorem _root_.ProjectiveSpectrum.exists_mem_basicOpen_ι_and_projectivePointTranslation_preimage_eq
    (x : ProjectiveSpectrum (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)))
    (X : Type u) [CommGroup X] [Comodule k (MonoidAlgebra k X) M] :
    ∃ φ : Module.Dual k M,
      x ∈ Proj.basicOpen _ (_root_.SymmetricAlgebra.ι k (Module.Dual k M) φ) ∧
      ∀ g : WithConv (MonoidAlgebra k X →ₐ[k] k),
        (projectivePointTranslation (H := MonoidAlgebra k X) (M := M) g).hom ⁻¹ᵁ
          Proj.basicOpen _ (_root_.SymmetricAlgebra.ι k (Module.Dual k M) φ) =
          Proj.basicOpen _ (_root_.SymmetricAlgebra.ι k (Module.Dual k M) φ) := by
  classical
  obtain ⟨ι, _, b, wt, hb⟩ := exists_basis_mem_weightSpace k X M
  have hx : x ∈
      (⊤ : (Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M))).Opens) := by trivial
  rw [← SymmetricAlgebra.iSup_basicOpen_ι_eq_top k (Module.Dual k M) b.dualBasis
    b.dualBasis.span_eq] at hx
  obtain ⟨i, hi⟩ := (Opens.mem_iSup
    (X := Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)))).mp hx
  have hi' := (Proj.mem_basicOpen _ _ x).mp hi
  exact ⟨b.coord i, (Proj.mem_basicOpen _ _ x).mpr
    (by simpa only [Module.Basis.coe_dualBasis] using hi'),
    b.projectivePointTranslation_preimage_basicOpen_coord wt hb i⟩

/-- **Fixed-point bound for a split torus.** If a closed subset of projective space is stable under
the rational translations of the split torus with character lattice `X` and has dimension at
least `d`, its closed points fixed by every rational translation have cardinality at least
`d + 1`. The use of `Set.encard` includes infinite fixed-point sets. -/
theorem _root_.IsClosed.add_one_le_encard_fixed_of_le_topologicalKrullDim
    [IsAlgClosed k] [Group.FG X] [IsMulTorsionFree X]
    {Z : Set (Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)))}
    (hZ : IsClosed Z)
    (hinvariant : ∀ g : WithConv (MonoidAlgebra k X →ₐ[k] k),
      Set.MapsTo (projectivePointTranslation (H := MonoidAlgebra k X) (M := M) g).hom Z Z)
    (d : ℕ) (hd : (d : WithBot ℕ∞) ≤ topologicalKrullDim Z) :
    (d : ℕ∞) + 1 ≤ {x ∈ Z | x ∈ closedPoints _ ∧
      ∀ g : WithConv (MonoidAlgebra k X →ₐ[k] k),
        (projectivePointTranslation (H := MonoidAlgebra k X) (M := M) g).hom x = x}.encard := by
  induction d generalizing Z with
  | zero =>
    have hne : Z.Nonempty := Set.nonempty_coe_sort.mp
      (topologicalKrullDim_nonneg_iff.mp (by simpa using hd))
    obtain ⟨x, hx, hxc, hfix⟩ :=
      exists_fixed_mem_of_isClosed_of_isSolvable (H := MonoidAlgebra k X) hZ hne hinvariant
    rw [Nat.cast_zero, zero_add, Set.one_le_encard_iff_nonempty]
    exact ⟨x, hx, hxc, hfix⟩
  | succ d ih =>
    have hd1 : 1 ≤ topologicalKrullDim Z := le_trans (by exact_mod_cast Nat.succ_pos d) hd
    have hne : Z.Nonempty := Set.nonempty_coe_sort.mp
      (topologicalKrullDim_nonneg_iff.mp (zero_le_one.trans hd1))
    obtain ⟨x, hx, hxc, hfix⟩ :=
      exists_fixed_mem_of_isClosed_of_isSolvable (H := MonoidAlgebra k X) hZ hne hinvariant
    obtain ⟨φ, hxφ, hφ⟩ :=
      x.exists_mem_basicOpen_ι_and_projectivePointTranslation_preimage_eq X
    let f := _root_.SymmetricAlgebra.ι k (Module.Dual k M) φ
    let U := Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)) f
    let Y := Z ∩ (U : Set _)ᶜ
    have hY : IsClosed Y := hZ.inter U.isOpen.isClosed_compl
    have hYinv (g : WithConv (MonoidAlgebra k X →ₐ[k] k)) :
        Set.MapsTo (projectivePointTranslation (H := MonoidAlgebra k X) (M := M) g).hom Y Y := by
      intro y hy
      refine ⟨hinvariant g hy.1, ?_⟩
      intro h
      exact hy.2 ((hφ g).le h)
    have hdim : topologicalKrullDim Z ≤ topologicalKrullDim Y + 1 :=
      SymmetricAlgebra.topologicalKrullDim_le_topologicalKrullDim_inter_compl_basicOpen_add_one
        (SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Module.Dual k M) φ) one_pos hZ hd1
    have hdY : (d : WithBot ℕ∞) ≤ topologicalKrullDim Y := by
      apply (ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp
      simpa using hd.trans hdim
    let S := {y ∈ Y | y ∈ closedPoints _ ∧
      ∀ g : WithConv (MonoidAlgebra k X →ₐ[k] k),
        (projectivePointTranslation (H := MonoidAlgebra k X) (M := M) g).hom y = y}
    have hcard : (d : ℕ∞) + 1 ≤ S.encard := ih hY hYinv hdY
    have hxS : x ∉ S := fun h ↦ h.1.2 hxφ
    have hsub : insert x S ⊆ {y ∈ Z | y ∈ closedPoints _ ∧
        ∀ g : WithConv (MonoidAlgebra k X →ₐ[k] k),
          (projectivePointTranslation (H := MonoidAlgebra k X) (M := M) g).hom y = y} := by
      rintro y (rfl | hy)
      · exact ⟨hx, hxc, hfix⟩
      · exact ⟨hy.1.1, hy.2⟩
    rw [Nat.cast_succ]
    calc (d : ℕ∞) + 1 + 1 ≤ S.encard + 1 := by gcongr
      _ = (insert x S).encard := (Set.encard_insert_of_notMem hxS).symm
      _ ≤ _ := Set.encard_le_encard hsub

section DistinctWeights

variable [IsAlgClosed k] [Group.FG X] [IsMulTorsionFree X]

/-- A closed fixed point of the torus action lies on a coordinate line of
any weight basis with distinct weights. -/
private theorem fixed_mem_range {ι : Type*} (b : Module.Basis ι k M)
    (wt : ι → X) (hb : ∀ i, b i ∈ weightSpace k _ _ (wt i))
    (hwt : Function.Injective wt)
    (x : Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)))
    (hxc : x ∈ closedPoints _)
    (hfix : ∀ g : WithConv (MonoidAlgebra k X →ₐ[k] k),
      (projectivePointTranslation (H := MonoidAlgebra k X) (M := M) g).hom x = x) :
    x ∈ Set.range (fun i ↦ projectiveOrbitMap (H := MonoidAlgebra k X) (b i)
      (b.isUnimodular i) (AlgHom.kernelPoint (Bialgebra.counitAlgHom k (MonoidAlgebra k X)))) := by
  classical
  obtain ⟨m, hm, rfl⟩ :=
    (ProjectiveSpectrum.mem_closedPoints_iff_exists_projectiveOrbitMap_eq
      (H := MonoidAlgebra k X) x).mp hxc
  have hline (g : WithConv (MonoidAlgebra k X →ₐ[k] k)) :
      (k ∙ m).map (basePointsRepresentation (H := MonoidAlgebra k X) _ g) = k ∙ m := by
    apply (projectiveOrbitMap_kernelPoint_eq_one_iff m hm g).mp
    have h := projectivePointTranslation_projectiveOrbitMap_kernelPoint g 1 m hm
    rw [mul_one] at h
    simp only [AlgHom.convOne_def, Algebra.ofId_self, AlgHom.id_comp] at h
    exact h.symm.trans (hfix g)
  obtain ⟨c, hc⟩ := (k ∙ m).exists_mem_groupLikeWeightSpace_of_basePointsRepresentation_stable
    (H := MonoidAlgebra k X) m hm.ne_zero rfl fun g v hv ↦ hline g ▸ Submodule.mem_map_of_mem hv
  obtain ⟨χ, hχ⟩ :=
    MonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.mp c.isGroupLikeElem_val
  have hc' : c = ⟨MonoidAlgebra.single χ 1, MonoidAlgebra.isGroupLikeElem_single_one χ⟩ :=
    GroupLike.ext hχ.symm
  rw [hc', groupLikeWeightSpace_single_one, b.comoduleWeightSpace_eq_span wt hb] at hc
  have hne : {i | wt i = χ}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.image_empty, Submodule.span_empty,
      Submodule.mem_bot] at hc
    exact hm.ne_zero hc
  obtain ⟨i, hi⟩ := hne
  have hs : {j | wt j = χ} = {i} := by
    ext j
    exact ⟨fun hj ↦ hwt (hj.trans hi.symm), fun hj ↦ (Set.mem_singleton_iff.mp hj) ▸ hi⟩
  rw [hs, Set.image_singleton] at hc
  refine ⟨i, ?_⟩
  have heq : k ∙ b i = k ∙ m := eq_span_singleton_of_mem_of_finrank_eq_one
    (finrank_span_singleton (b.ne_zero i)) hc hm.ne_zero
  have he := (projectiveOrbitMap_kernelPoint_eq_iff_span_eq (H := MonoidAlgebra k X)
    (b i) (b.isUnimodular i) m hm 1 1).mpr (by simpa only [map_one, one_apply_eq_self] using heq)
  simpa only [AlgHom.convOne_def, Algebra.ofId_self, AlgHom.id_comp] using he

/-- For a weight basis with distinct weights, the closed points fixed by every rational torus
translation are exactly the lines spanned by the basis vectors. -/
theorem _root_.Module.Basis.closedPoints_fixed_eq_range_projectiveOrbitMap
    {ι : Type*} (b : Module.Basis ι k M) (wt : ι → X)
    (hb : ∀ i, b i ∈ weightSpace k X M (wt i)) (hwt : Function.Injective wt) :
    {x : Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)) |
      x ∈ closedPoints _ ∧ ∀ g : WithConv (MonoidAlgebra k X →ₐ[k] k),
        (projectivePointTranslation (H := MonoidAlgebra k X) (M := M) g).hom x = x} =
      Set.range (fun i ↦ projectiveOrbitMap (H := MonoidAlgebra k X) (b i)
        (b.isUnimodular i)
        (AlgHom.kernelPoint (Bialgebra.counitAlgHom k (MonoidAlgebra k X)))) := by
  classical
  ext x
  constructor
  · rintro ⟨hxc, hfix⟩
    exact fixed_mem_range b wt hb hwt x hxc hfix
  · rintro ⟨i, rfl⟩
    refine ⟨(ProjectiveSpectrum.mem_closedPoints_iff_exists_projectiveOrbitMap_eq
      (H := MonoidAlgebra k X) _).mpr ⟨b i, b.isUnimodular i, rfl⟩, fun g ↦ ?_⟩
    have hbi : b i ∈ GroupLike.weightSpace
        (⟨MonoidAlgebra.single (wt i) 1, MonoidAlgebra.isGroupLikeElem_single_one (wt i)⟩ :
          GroupLike k (MonoidAlgebra k X)) := by
      rw [groupLikeWeightSpace_single_one]
      exact hb i
    have h := projectivePointTranslation_projectiveOrbitMap_kernelPoint g 1 (b i)
      (b.isUnimodular i)
    rw [mul_one, projectiveOrbitMap_eq_of_mem_weightSpace hbi (b.isUnimodular i)
      (AlgHom.kernelPoint g.ofConv)
      (AlgHom.kernelPoint (Bialgebra.counitAlgHom k (MonoidAlgebra k X)))] at h
    simpa only [AlgHom.convOne_def, Algebra.ofId_self, AlgHom.id_comp] using h

/-- A weight basis with distinct weights indexes the closed points fixed by every rational
translation of the split torus, so their extended cardinality is that of the basis index type. -/
theorem _root_.Module.Basis.encard_closedPoints_fixed_eq
    {ι : Type*} (b : Module.Basis ι k M) (wt : ι → X)
    (hb : ∀ i, b i ∈ weightSpace k X M (wt i)) (hwt : Function.Injective wt) :
    {x : Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)) |
      x ∈ closedPoints _ ∧ ∀ g : WithConv (MonoidAlgebra k X →ₐ[k] k),
        (projectivePointTranslation (H := MonoidAlgebra k X) (M := M) g).hom x = x}.encard =
      ENat.card ι := by
  classical
  let p (i : ι) : Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)) :=
    projectiveOrbitMap (H := MonoidAlgebra k X) (b i) (b.isUnimodular i)
      (AlgHom.kernelPoint (Bialgebra.counitAlgHom k (MonoidAlgebra k X)))
  have hp : Function.Injective p := by
    intro i j hij
    have he := (projectiveOrbitMap_kernelPoint_eq_iff_span_eq (H := MonoidAlgebra k X)
      (b i) (b.isUnimodular i) (b j) (b.isUnimodular j) 1 1).mp
      (by simpa [p, AlgHom.convOne_def] using hij)
    simp only [map_one, one_apply_eq_self] at he
    have hmem : b i ∈ k ∙ b j := he ▸ Submodule.mem_span_singleton_self (b i)
    exact (b.self_mem_span_image (s := {j})).mp (by simpa only [Set.image_singleton] using hmem)
  rw [b.closedPoints_fixed_eq_range_projectiveOrbitMap wt hb hwt, hp.encard_range]

end DistinctWeights

end TauCeti.Comodule
