/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ComplexShape.Basic
public import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Action
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence

/-!
# Weak homotopy equivalences on the modules of cubical chains

A weak homotopy equivalence `f : Y → Y'` induces a quasi-isomorphism of normalized cubical chains
(`ContinuousMap.IsWeakHomotopyEquivalence.quasiIso_normalizedCubicalChainComplex_map`). This file
reads that quasi-isomorphism on the modules `TauCeti.cubicalChainModule` of all cubical chains, the
carriers of the DG modules of chains on spaces with a monoid action: every relative cycle of the
push-forward along `f` is a relative boundary (in the namespace
`ContinuousMap.IsWeakHomotopyEquivalence`,
`exists_cubicalChainModuleDifferential_eq_and_linearMap_add_eq`). This is the form in which the
quasi-isomorphism is used to compare twisted complexes and Brown models along maps that are only
weak homotopy equivalences, such as the Moore loop map of a CW approximation; for a homotopy
equivalence the same statement is
`ContinuousMap.HomotopyEquiv.exists_cubicalChainModuleDifferential_eq_and_linearMap_add_eq`.

The quasi-isomorphism is read in each dimension through
`HomologicalComplex.moduleCat_quasiIsoAt_iff`: injectivity on homology in dimension `m` and
surjectivity in dimension `m + 1` together bound the relative cycles of dimensions `m` and
`m + 1`, and the statement for all chains follows by splitting them into homogeneous components
(`TauCeti.exists_relative_boundary_of_forall_homogeneous`).

## Main results

* `exists_cubicalChainModuleDifferential_eq_and_linearMap_add_eq`, in the namespace
  `ContinuousMap.IsWeakHomotopyEquivalence`: pushing chains forward along a weak homotopy
  equivalence is a quasi-isomorphism, on elements.
* `exists_cubicalChainDifferential_eq_and_cubicalChainSumMap_add_eq`, in the same namespace: the
  same on the direct sums of chains.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Proposition 4.21.
-/

public section

open CategoryTheory TauCeti

universe u

namespace ContinuousMap.IsWeakHomotopyEquivalence

variable {Y Y' : Type u} [TopologicalSpace Y] [TopologicalSpace Y'] {G G' : Type*} {R : Type u}
  [CommRing R] {f : C(Y, Y')}

open NormalizedCubicalChain

/-- A chain of dimension `m` is a cycle of the normalized cubical chain complex exactly when it is
a cycle of the module of chains. -/
private theorem d_eq_zero_iff (Z : Type u) [TopologicalSpace Z] (H : Type*) {m : ℕ}
    (c : ((normalizedCubicalChainComplex R).obj (TopCat.of Z)).X m) :
    ((normalizedCubicalChainComplex R).obj (TopCat.of Z)).d m (m - 1) c = 0 ↔
      cubicalChainModuleDifferential Z H R
        (cubicalChainModuleLof Z H R m (normalizedCubicalChainComplexXEquiv _ m c)) = 0 := by
  cases m with
  | zero =>
    rw [HomologicalComplex.shape _ 0 (0 - 1) (by simp), cubicalChainModuleDifferential_lof_zero]
    exact iff_of_true rfl rfl
  | succ k =>
    rw [Nat.add_sub_cancel, ← (normalizedCubicalChainComplexXEquiv _ k).injective.eq_iff,
      normalizedCubicalChainComplexXEquiv_d_apply, map_zero,
      cubicalChainModuleDifferential_lof_succ, ← (cubicalChainModuleLof Z H R k).map_zero,
      (cubicalChainModuleLof_injective k).eq_iff]

variable (G G')

/-- **Injectivity on homology, on chains**: a cycle `x` of dimension `m` whose image is a boundary
is itself a boundary. -/
private theorem exists_boundary_eq (hf : f.IsWeakHomotopyEquivalence) {m : ℕ}
    (x : NormalizedCubicalChain Y R m)
    (hx : cubicalChainModuleDifferential Y G R (cubicalChainModuleLof Y G R m x) = 0)
    (y : NormalizedCubicalChain Y' R (m + 1)) (hxy : map R f m x = boundary Y' R m y) :
    ∃ a : NormalizedCubicalChain Y R (m + 1), boundary Y R m a = x := by
  have := hf.quasiIso_normalizedCubicalChainComplex_map R
  obtain ⟨-, hinj⟩ := (HomologicalComplex.moduleCat_quasiIsoAt_iff
    ((normalizedCubicalChainComplex R).map (TopCat.ofHom f)) (ChainComplex.prev ℕ m)
    (ChainComplex.next_nat m)).1 inferInstance
  obtain ⟨a, ha⟩ := hinj ((normalizedCubicalChainComplexXEquiv _ m).symm x)
    ((d_eq_zero_iff Y G _).2 (by rwa [LinearEquiv.apply_symm_apply]))
    ((normalizedCubicalChainComplexXEquiv _ (m + 1)).symm y)
    ((normalizedCubicalChainComplexXEquiv _ m).injective (by
      rw [normalizedCubicalChainComplexXEquiv_d_apply,
        normalizedCubicalChainComplexXEquiv_map_f_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, TopCat.hom_ofHom, hxy]))
  refine ⟨normalizedCubicalChainComplexXEquiv _ (m + 1) a, ?_⟩
  have ha := congrArg (normalizedCubicalChainComplexXEquiv _ m) ha
  rwa [normalizedCubicalChainComplexXEquiv_d_apply, LinearEquiv.apply_symm_apply] at ha

/-- **Surjectivity on homology, on chains**: every cycle `y` of dimension `m` is the image of a
cycle up to a boundary. -/
private theorem exists_boundary_eq_sub (hf : f.IsWeakHomotopyEquivalence) {m : ℕ}
    (y : NormalizedCubicalChain Y' R m)
    (hy : cubicalChainModuleDifferential Y' G' R (cubicalChainModuleLof Y' G' R m y) = 0) :
    ∃ x : NormalizedCubicalChain Y R m,
      cubicalChainModuleDifferential Y G R (cubicalChainModuleLof Y G R m x) = 0 ∧
        ∃ b : NormalizedCubicalChain Y' R (m + 1), boundary Y' R m b = y - map R f m x := by
  have := hf.quasiIso_normalizedCubicalChainComplex_map R
  obtain ⟨hsurj, -⟩ := (HomologicalComplex.moduleCat_quasiIsoAt_iff
    ((normalizedCubicalChainComplex R).map (TopCat.ofHom f)) (ChainComplex.prev ℕ m)
    (ChainComplex.next_nat m)).1 inferInstance
  obtain ⟨x, hx, b, hb⟩ := hsurj ((normalizedCubicalChainComplexXEquiv _ m).symm y)
    ((d_eq_zero_iff Y' G' _).2 (by rwa [LinearEquiv.apply_symm_apply]))
  refine ⟨normalizedCubicalChainComplexXEquiv _ m x, (d_eq_zero_iff Y G x).1 hx,
    normalizedCubicalChainComplexXEquiv _ (m + 1) b, ?_⟩
  have hb := congrArg (normalizedCubicalChainComplexXEquiv _ m) hb
  rw [normalizedCubicalChainComplexXEquiv_d_apply, map_sub, LinearEquiv.apply_symm_apply,
    normalizedCubicalChainComplexXEquiv_map_f_apply, TopCat.hom_ofHom] at hb
  exact hb

/-- **Relative cycles are relative boundaries, for chains of dimensions `m` and `m + 1`.** This
combines injectivity on homology in dimension `m` with surjectivity in dimension `m + 1`. -/
private theorem exists_of_lof (hf : f.IsWeakHomotopyEquivalence) {m : ℕ}
    (x : NormalizedCubicalChain Y R m) (y : NormalizedCubicalChain Y' R (m + 1))
    (hx : cubicalChainModuleDifferential Y G R (cubicalChainModuleLof Y G R m x) = 0)
    (hxy : cubicalChainModuleLinearMap R f (cubicalChainModuleLof Y G R m x) =
      cubicalChainModuleDifferential Y' G' R (cubicalChainModuleLof Y' G' R (m + 1) y)) :
    ∃ (u : cubicalChainModule Y G R) (v : cubicalChainModule Y' G' R),
      cubicalChainModuleDifferential Y G R u = cubicalChainModuleLof Y G R m x ∧
        cubicalChainModuleLinearMap R f u + cubicalChainModuleDifferential Y' G' R v =
          cubicalChainModuleLof Y' G' R (m + 1) y := by
  rw [cubicalChainModuleLinearMap_lof, cubicalChainModuleDifferential_lof_succ] at hxy
  have hxy := cubicalChainModuleLof_injective m hxy
  -- The cycle `x` bounds a chain `a`, and `y - f a` is a cycle, the image of a cycle `x₂` up to
  -- the boundary of a chain `b`.
  obtain ⟨a, ha⟩ := exists_boundary_eq G hf x hx y hxy
  obtain ⟨x₂, hx₂, b, hb⟩ := exists_boundary_eq_sub G G' hf (y - map R f (m + 1) a) (by
    rw [cubicalChainModuleDifferential_lof_succ, map_sub, ← map_boundary_apply, ha, hxy, sub_self,
      map_zero])
  rw [cubicalChainModuleDifferential_lof_succ, ← (cubicalChainModuleLof Y G R m).map_zero,
    (cubicalChainModuleLof_injective m).eq_iff] at hx₂
  refine ⟨cubicalChainModuleLof Y G R (m + 1) (a + x₂), cubicalChainModuleLof Y' G' R (m + 2) b,
    ?_, ?_⟩
  · rw [cubicalChainModuleDifferential_lof_succ, map_add, ha, hx₂, add_zero]
  · rw [cubicalChainModuleLinearMap_lof, cubicalChainModuleDifferential_lof_succ, hb, ← map_add]
    congr 1
    rw [map_add]
    abel

/-- **Every chain of dimension `0` is the image of a cycle up to a boundary**, by surjectivity on
homology in dimension `0`. -/
private theorem exists_of_lof_zero (hf : f.IsWeakHomotopyEquivalence)
    (y : NormalizedCubicalChain Y' R 0) :
    ∃ (u : cubicalChainModule Y G R) (v : cubicalChainModule Y' G' R),
      cubicalChainModuleDifferential Y G R u = 0 ∧
        cubicalChainModuleLinearMap R f u + cubicalChainModuleDifferential Y' G' R v =
          cubicalChainModuleLof Y' G' R 0 y := by
  obtain ⟨x₀, -, b, hb⟩ :=
    exists_boundary_eq_sub G G' hf y (cubicalChainModuleDifferential_lof_zero y)
  refine ⟨cubicalChainModuleLof Y G R 0 x₀, cubicalChainModuleLof Y' G' R 1 b,
    cubicalChainModuleDifferential_lof_zero x₀, ?_⟩
  rw [cubicalChainModuleLinearMap_lof, cubicalChainModuleDifferential_lof_succ, hb, ← map_add,
    add_sub_cancel]

variable {G G'}

/-- **Pushing chains forward along a weak homotopy equivalence is a quasi-isomorphism, on
elements**: every relative cycle `(x, w)` of the push-forward along `f`, with `d x = 0` and
`f x = d w`, is a relative boundary `(d x', f x' + d w')`. -/
theorem exists_cubicalChainModuleDifferential_eq_and_linearMap_add_eq
    (hf : f.IsWeakHomotopyEquivalence) {x : cubicalChainModule Y G R}
    {w : cubicalChainModule Y' G' R} (hx : cubicalChainModuleDifferential Y G R x = 0)
    (hw : cubicalChainModuleLinearMap R f x = cubicalChainModuleDifferential Y' G' R w) :
    ∃ x' w', cubicalChainModuleDifferential Y G R x' = x ∧
      cubicalChainModuleLinearMap R f x' + cubicalChainModuleDifferential Y' G' R w' = w := by
  -- Split into homogeneous components: a relative cycle of dimensions `m` and `m + 1`.
  have H : ∀ i, ∀ x ∈ cubicalChainModuleGrading Y G R i,
      ∀ y ∈ cubicalChainModuleGrading Y' G' R (i - 1),
      cubicalChainModuleDifferential Y G R x ∈ (⊥ : Submodule R (cubicalChainModule Y G R)) →
      y ∈ (⊤ : Submodule R (cubicalChainModule Y' G' R)) →
      cubicalChainModuleLinearMap R f x - cubicalChainModuleDifferential Y' G' R y ∈
        (⊥ : Submodule R (cubicalChainModule Y' G' R)) →
      ∃ u v, v ∈ (⊤ : Submodule R (cubicalChainModule Y' G' R)) ∧
        cubicalChainModuleDifferential Y G R u - x ∈ (⊥ : Submodule R (cubicalChainModule Y G R)) ∧
        cubicalChainModuleLinearMap R f u + cubicalChainModuleDifferential Y' G' R v - y ∈
          (⊥ : Submodule R (cubicalChainModule Y' G' R)) := by
    intro i x hx y hy hdx _ hxy
    rw [Submodule.mem_bot] at hdx hxy
    rw [sub_eq_zero] at hxy
    rcases le_or_gt i 0 with hi | hi
    · obtain ⟨x, rfl⟩ := exists_cubicalChainModuleLof_eq hx (-i).toNat (by omega)
      obtain ⟨y, rfl⟩ := exists_cubicalChainModuleLof_eq hy ((-i).toNat + 1) (by omega)
      obtain ⟨u, v, hu, huv⟩ := exists_of_lof G G' hf x y hdx hxy
      exact ⟨u, v, Submodule.mem_top, by simp [hu], by simp [huv]⟩
    · obtain rfl := eq_zero_of_mem_cubicalChainModuleGrading hx hi
      rcases eq_or_lt_of_le (show 1 ≤ i by omega) with rfl | hi₁
      · obtain ⟨y, rfl⟩ := exists_cubicalChainModuleLof_eq hy 0 (by omega)
        obtain ⟨u, v, hu, huv⟩ := exists_of_lof_zero G G' hf y
        exact ⟨u, v, Submodule.mem_top, by simp [hu], by simp [huv]⟩
      · obtain rfl := eq_zero_of_mem_cubicalChainModuleGrading hy (by omega)
        exact ⟨0, 0, Submodule.mem_top, by simp, by simp⟩
  obtain ⟨x', w', -, hx', hw'⟩ := exists_relative_boundary_of_forall_homogeneous
    (cubicalChainModuleDifferential_isHomogeneous Y G R)
    (cubicalChainModuleDifferential_isHomogeneous Y' G' R)
    (cubicalChainModuleLinearMap_isHomogeneous f) (fun i m hm ↦ by simp_all)
    (fun i m hm ↦ by simp_all) (fun _ _ _ ↦ Submodule.mem_top) H (x := x) (y := w) (by simp [hx])
    Submodule.mem_top (by simp [hw])
  exact ⟨x', w', sub_eq_zero.1 ((Submodule.mem_bot R).1 hx'),
    sub_eq_zero.1 ((Submodule.mem_bot R).1 hw')⟩

/-- **Pushing chains forward along a weak homotopy equivalence is a quasi-isomorphism of the direct
sums of chains, on elements**: every relative cycle `(x, w)` of `TauCeti.cubicalChainSumMap`, with
`d x = 0` and `f x = d w`, is a relative boundary `(d x', f x' + d w')`. This is the form used for
the morphism `C_*(Ωf)` of chain algebras of Moore loops. -/
theorem exists_cubicalChainDifferential_eq_and_cubicalChainSumMap_add_eq
    (hf : f.IsWeakHomotopyEquivalence) {x : normalizedCubicalChainAlgebra Y R}
    {w : normalizedCubicalChainAlgebra Y' R} (hx : cubicalChainDifferential Y R x = 0)
    (hw : cubicalChainSumMap R f x = cubicalChainDifferential Y' R w) :
    ∃ x' w', cubicalChainDifferential Y R x' = x ∧
      cubicalChainSumMap R f x' + cubicalChainDifferential Y' R w' = w := by
  set e := cubicalChainModuleEquiv Y PUnit.{1} R
  set e' := cubicalChainModuleEquiv Y' PUnit.{1} R
  obtain ⟨x', w', hx', hw'⟩ := hf.exists_cubicalChainModuleDifferential_eq_and_linearMap_add_eq
    (x := e.symm x) (w := e'.symm w)
    (e.injective (by rw [cubicalChainModuleEquiv_differential, LinearEquiv.apply_symm_apply, hx,
      map_zero]))
    (e'.injective (by rw [cubicalChainModuleEquiv_linearMap, cubicalChainModuleEquiv_differential,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hw]))
  refine ⟨e x', e' w', ?_, ?_⟩
  · rw [← cubicalChainModuleEquiv_differential, hx', LinearEquiv.apply_symm_apply]
  · rw [← cubicalChainModuleEquiv_linearMap, ← cubicalChainModuleEquiv_differential, ← map_add, hw',
      LinearEquiv.apply_symm_apply]

end ContinuousMap.IsWeakHomotopyEquivalence
