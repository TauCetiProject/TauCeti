/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.DirectMap
-- The direct map is the identification of the twisted complex of the pulled-back coefficients with
-- that of the image cocycle, followed by the continuation map of the lift; the homotopies and the
-- composite of this file are built on that description, whose source is only a restriction of
-- scalars after unfolding, so it stays hidden from consumers.
import all TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.DirectMap
-- The coefficient vectors of a pulled-back DG local system are read through the identification
-- `DGRightModuleCat.restrictScalarsEquiv` of a restricted module with the original one, which is
-- `DGRightModule.RestrictScalars.linearEquiv`; the continuation maps of restricted modules are
-- stated with the latter.
import all TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Functor

/-!
# Functoriality of the direct maps of Brown models

Let `M` and `N` be Brown models at `b ∈ B` and `b' ∈ B'` (`TauCeti.BrownModel`), and `φ : B → B'` a
map with `φ b = b'`. The direct map `φ_* : H(B; φ^* 𝓕) → H(B'; 𝓕)` of homology with coefficients in
a DG local system `𝓕` on `(B', b')` is computed by `TauCeti.RowFiniteContinuationCocycle.directMap`
along a **lift** of `φ`: a continuation cocycle `ν` from the image `C_*(Ωφ) ∘ m_M` of the cocycle of
`M` to the cocycle of `N`, together with a homotopy `k`, of degree `-1` and given on the
generators, from `g_N ∘ ν` to the push-forward `φ_* g_M` of the comparison of `M`. Lifts exist
(`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`) but are not unique. This
file shows that the direct map is well defined and functorial.

* **Independence of the lift.** Since `M` is semi-free and the comparison `g_N` is a
  quasi-isomorphism, two lifts of `φ` are joined by a parametrized cocycle
  (`TauCeti.BrownModel.nonempty_rowFiniteParametrizedCocycle_of_map_homotopy`), an instance of the
  uniqueness of lifts out of semi-free modules
  (`TauCeti.RowFiniteContinuationCocycle.nonempty_rowFiniteParametrizedCocycle_of_homotopy`). So
  their direct maps are chain homotopic for every DG local system `𝓕`
  (`TauCeti.BrownModel.nonempty_homotopy_directMap`), and equal in homology
  (`TauCeti.BrownModel.homologyMap_directMap_eq`).
* **Identity.** The identity continuation cocycle, with the homotopy `0`, lifts the identity of
  `B` from `M` to itself, and its direct map is the identity of the twisted complex of `𝓕`, read
  through the identification `id^* 𝓕 = 𝓕` of `TauCeti.DGLocalSystem.pullbackId`
  (`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy_id`). So the direct map
  along every lift of the identity is homotopic to the identity
  (`TauCeti.BrownModel.nonempty_homotopy_directMap_id`,
  `TauCeti.BrownModel.homologyMap_directMap_id`).
* **Composition.** For a second map `ψ : B' → B''` with `ψ b' = b''`, a lift `(ν_ψ, k_ψ)` of `ψ`
  from `N` to a Brown model `O` at `b''`, and a lift `(ν_φ, k_φ)` of `φ`, pushing `ν_φ` forward
  along `C_*(Ωψ)` and composing with `ν_ψ` lifts `ψ ∘ φ`. The homotopy is `ψ_* k_φ` plus `k_ψ`
  extended along the rows of `ν_φ`
  (`TauCeti.RowFiniteContinuationCocycle.differential_add_rowFiniteSignedMap_comp`), after pushing
  the lifting equation of `φ` forward along `ψ`
  (`TauCeti.cubicalChainModuleLinearMap_moorePathFromMap_rowFiniteSignedMap`). The direct map of
  this composite lift is exactly the composite of the direct maps, read through the identification
  `φ^* ψ^* 𝓕 = (ψ ∘ φ)^* 𝓕` of `TauCeti.DGLocalSystem.pullbackComp`
  (`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy_comp`). With the
  independence of the lift, for **every** lift `ν` of `ψ ∘ φ` from `M` to `O`, `(ψ ∘ φ)_*` is
  `ψ_* ∘ φ_*` up to chain homotopy (`TauCeti.BrownModel.nonempty_homotopy_directMap_comp`), and the
  two agree in homology (`TauCeti.BrownModel.homologyMap_directMap_comp`).

So homology with coefficients in DG local systems, computed by Brown models, is a functor of the
based space, independently of the lifts chosen to compute the direct maps; for instance the direct
map `i_{Q*}` of the constant loops `Q → 𝓛₀Q` and the direct map of `𝓛π : 𝓛 T^*Q → 𝓛Q` compose as
the underlying maps do. Direct maps along weak homotopy equivalences are quasi-isomorphisms
(`TauCeti.BrownModel.quasiIso_directMap`).

## Main results

* `TauCeti.BrownModel.nonempty_rowFiniteParametrizedCocycle_of_map_homotopy`: two lifts of a based
  map between Brown models are joined by a parametrized cocycle.
* `TauCeti.BrownModel.nonempty_homotopy_directMap`, `TauCeti.BrownModel.homologyMap_directMap_eq`:
  the direct map does not depend on the lift, up to homotopy.
* `TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy_id`,
  `TauCeti.BrownModel.nonempty_homotopy_directMap_id`,
  `TauCeti.BrownModel.homologyMap_directMap_id`: **the direct map of the identity is the identity**.
* `TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy_comp`: a lift of `ψ ∘ φ`
  whose direct map is the composite of the direct maps of given lifts of `φ` and `ψ`.
* `TauCeti.BrownModel.nonempty_homotopy_directMap_comp`,
  `TauCeti.BrownModel.homologyMap_directMap_comp`: **the direct map of a composite is the
  composite of the direct maps**.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (functoriality of direct
  maps).
-/

public section

noncomputable section

open Finsupp CategoryTheory HomologicalComplex

namespace TauCeti

universe u uM

variable {B B' B'' : Type u} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  {b : B} {b' : B'} {b'' : B''} {H : Type*} {R : Type u} [CommRing R]

namespace BrownModel

variable {P Q S : Type u} {ind : P → ℤ} {indQ : Q → ℤ} {indS : S → ℤ}

/-! ### Independence of the lift -/

/-- **Two lifts of a based map are joined by a parametrized cocycle.** Let `M` and `N` be Brown
models at `b` and `b'`, and `φ : B → B'` a map with `φ b = b'`. Two continuation cocycles `ν₀` and
`ν₁` from `C_*(Ωφ) ∘ m_M` to `m_N`, each lifting the push-forward `φ_* g_M` of the comparison of `M`
along the comparison `g_N` of `N` up to a homotopy `kᵢ`, as given by
`TauCeti.BrownModel.exists_rowFiniteContinuationCocycle_map_homotopy`, are joined by a
parametrized cocycle. -/
theorem nonempty_rowFiniteParametrizedCocycle_of_map_homotopy (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) {φ : C(B, B')} {hb : φ b = b'}
    (ν₀ ν₁ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    {k₀ k₁ : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk₀_mem : ∀ x, k₀ x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk₀ : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k₀ x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k₀
          ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
        linearCombination (loopChainAlgebra B' b' R) N.comparison (ν₀.ν x))
    (hk₁_mem : ∀ x, k₁ x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk₁ : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k₁ x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k₁
          ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
        linearCombination (loopChainAlgebra B' b' R) N.comparison (ν₁.ν x)) :
    Nonempty (RowFiniteParametrizedCocycle ν₀ ν₁) :=
  RowFiniteContinuationCocycle.nonempty_rowFiniteParametrizedCocycle_of_homotopy
    (Subrelation.wf (fun h ↦ M.cocycle.support_map_m_subset _ _ h) M.wellFounded)
    (pathFromChain_isDGLeftModule B' b' H R) N.comparison_mem
    N.exists_differential_eq_and_linearCombination_add_eq ν₀ ν₁ (k := k₀ - k₁)
    (fun x ↦ sub_mem (hk₀_mem x) (hk₁_mem x)) fun x ↦ by
      rw [Pi.sub_apply, map_sub, rowFiniteSignedMap_sub, LinearMap.sub_apply, sub_add_sub_comm,
        hk₀ x, hk₁ x]
      abel

/-- **The direct map does not depend on the lift.** For two lifts `(ν₀, k₀)` and `(ν₁, k₁)` of a
based map `φ` between Brown models `M` and `N`, the direct maps `φ_*` along `ν₀` and `ν₁` are chain
homotopic, for every DG local system `𝓕` on `(B', b')`. -/
theorem nonempty_homotopy_directMap (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) {φ : C(B, B')} {hb : φ b = b'}
    (ν₀ ν₁ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    {k₀ k₁ : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk₀_mem : ∀ x, k₀ x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk₀ : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k₀ x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k₀
          ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
        linearCombination (loopChainAlgebra B' b' R) N.comparison (ν₀.ν x))
    (hk₁_mem : ∀ x, k₁ x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk₁ : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k₁ x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k₁
          ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
        linearCombination (loopChainAlgebra B' b' R) N.comparison (ν₁.ν x))
    (𝓕 : DGLocalSystem.{uM} B' b' R) :
    Nonempty (Homotopy (ν₀.directMap 𝓕) (ν₁.directMap 𝓕)) := by
  obtain ⟨η⟩ := M.nonempty_rowFiniteParametrizedCocycle_of_map_homotopy N ν₀ ν₁ hk₀_mem hk₀
    hk₁_mem hk₁
  -- The direct maps are the continuation maps of `ν₀` and `ν₁` after a common isomorphism.
  exact ⟨((η.homotopy 𝓕.isDGRightModule).compLeft _).symm⟩

/-- **The direct map in homology does not depend on the lift.** For two lifts of a based map `φ`
between Brown models, the direct maps `φ_* : H(B; φ^* 𝓕) → H(B'; 𝓕)` agree in every degree. -/
theorem homologyMap_directMap_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) {φ : C(B, B')} {hb : φ b = b'}
    (ν₀ ν₁ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    {k₀ k₁ : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk₀_mem : ∀ x, k₀ x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk₀ : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k₀ x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k₀
          ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
        linearCombination (loopChainAlgebra B' b' R) N.comparison (ν₀.ν x))
    (hk₁_mem : ∀ x, k₁ x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hk₁ : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k₁ x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k₁
          ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
        linearCombination (loopChainAlgebra B' b' R) N.comparison (ν₁.ν x))
    (𝓕 : DGLocalSystem.{uM} B' b' R) (n : ℤ) :
    homologyMap (ν₀.directMap 𝓕) n = homologyMap (ν₁.directMap 𝓕) n := by
  obtain ⟨h⟩ := M.nonempty_homotopy_directMap N ν₀ ν₁ hk₀_mem hk₀ hk₁_mem hk₁ 𝓕
  exact h.homologyMap_eq n

/-! ### The identity -/

/-- The inverse of `TauCeti.DGLocalSystem.pullbackId` is the identity of the underlying elements. -/
private theorem restrictScalarsEquiv_pullbackId_inv_app_apply (𝓕 : DGLocalSystem.{uM} B b R)
    (x : 𝓕) :
    DGRightModuleCat.restrictScalarsEquiv (loopChainMap R (.id B) (ContinuousMap.id_apply b)) 𝓕
      ((DGLocalSystem.pullbackId R).inv.app 𝓕 x) = x := by
  rw [DGLocalSystem.pullbackId_inv_app, DGRightModuleCat.comp_apply,
    DGRightModuleCat.restrictScalarsEquiv_eqToHom_apply (loopChainMap_id R).symm,
    DGRightModuleCat.restrictScalarsIdApp_inv_apply]

/-- A continuation cocycle from the image of `m_M` along the identity to `m_M` with the rows of the
identity has the identity as direct map, read on `𝓕` through `TauCeti.DGLocalSystem.pullbackId`. -/
private theorem directMap_eq_id_of_ν_eq (M : BrownModel B b H R P ind)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))) M.cocycle)
    (hν : ν.ν = (RowFiniteContinuationCocycle.refl M.cocycle (loopChain_isDGAlgebra B b R)).ν)
    (𝓕 : DGLocalSystem.{uM} B b R) :
    M.cocycle.coefficientCochainComplexMap _ _ ((DGLocalSystem.pullbackId R).inv.app 𝓕) ≫
      ν.directMap 𝓕 = 𝟙 _ := by
  ext n x
  apply (M.cocycle.coefficientCochainComplexXEquiv _ n).injective
  apply Subtype.ext
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    RowFiniteContinuationCocycle.directMap_f_apply,
    RowFiniteTwistingCocycle.coefficientCochainComplexXEquiv_coefficientCochainComplexMap_f_apply,
    HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
  erw [ν.coefficientMap_eq_of_ν_eq _ hν, RowFiniteContinuationCocycle.coefficientMap_refl,
    LinearMap.id_apply]
  ext y
  simp only [mapRange.linearEquiv_apply, mapRange.linearMap_apply, mapRange_apply]
  exact restrictScalarsEquiv_pullbackId_inv_app_apply 𝓕 _

/-- **A lift of the identity.** A Brown model `M` at `b` carries a lift `(ν, 0)` of the identity of
`B` from `M` to itself, with the rows of the identity continuation cocycle, whose direct map is the
identity, read on `𝓕` through the identification `id^* 𝓕 = 𝓕`
(`TauCeti.DGLocalSystem.pullbackId`), for every DG local system `𝓕` on `(B, b)`. -/
theorem exists_rowFiniteContinuationCocycle_map_homotopy_id (M : BrownModel B b H R P ind) :
    ∃ (ν : RowFiniteContinuationCocycle
        (M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))) M.cocycle)
      (k : P → cubicalChainModule (MoorePathFrom B b) H R),
      (∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B b) H R (-ind x - 1)) ∧
      (∀ x, cubicalChainModuleDifferential (MoorePathFrom B b) H R (k x) +
          rowFiniteSignedMap (R := R) (A := loopChainAlgebra B b R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R) k
            ((M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))).m x) =
        cubicalChainModuleLinearMap R (MoorePathFrom.map (.id B) (ContinuousMap.id_apply b))
            (M.comparison x) -
          linearCombination (loopChainAlgebra B b R) M.comparison (ν.ν x)) ∧
      ∀ 𝓕 : DGLocalSystem.{uM} B b R,
        M.cocycle.coefficientCochainComplexMap _ _ ((DGLocalSystem.pullbackId R).inv.app 𝓕) ≫
          ν.directMap 𝓕 = 𝟙 _ := by
  -- The image of `m_M` along the identity is `m_M`.
  have hm (x : P) :
      (M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))).m x = M.cocycle.m x := by
    ext y
    simp [loopChainMap_id]
  set ι := RowFiniteContinuationCocycle.refl M.cocycle (loopChain_isDGAlgebra B b R) with hι
  refine ⟨.ofTotalGrading ι.ν ι.ν_mem_rowFiniteTotalGrading fun x ↦ by
      rw [hm x]
      exact (ι.continuation x).symm, 0, fun _ ↦ zero_mem _, fun x ↦ ?_, fun 𝓕 ↦ ?_⟩
  · -- Pushing forward along the identity of the based path space is the identity.
    have hid : MoorePathFrom.map (.id B) (ContinuousMap.id_apply b) = .id _ :=
      ContinuousMap.ext MoorePathFrom.map_id
    rw [hid, cubicalChainModuleLinearMap_id, RowFiniteContinuationCocycle.ofTotalGrading_ν, hι,
      RowFiniteContinuationCocycle.refl_ν, linearCombination_single, one_smul, LinearMap.id_apply,
      sub_self, Pi.zero_apply, map_zero, zero_add]
    simp [rowFiniteSignedMap_apply]
  · exact directMap_eq_id_of_ν_eq M _ (RowFiniteContinuationCocycle.ofTotalGrading_ν _ _ _) 𝓕

/-- **The direct map of the identity is the identity.** For a Brown model `M` at `b` and a lift
`(ν, k)` of the identity of `B` from `M` to itself, the direct map along `ν`, read on `𝓕` through
`TauCeti.DGLocalSystem.pullbackId`, is chain homotopic to the identity, for every DG local system
`𝓕` on `(B, b)`. -/
theorem nonempty_homotopy_directMap_id (M : BrownModel B b H R P ind)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))) M.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B b) H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B b) H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B b) H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B b R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R) k
          ((M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map (.id B) (ContinuousMap.id_apply b))
          (M.comparison x) -
        linearCombination (loopChainAlgebra B b R) M.comparison (ν.ν x))
    (𝓕 : DGLocalSystem.{uM} B b R) :
    Nonempty (Homotopy
      (M.cocycle.coefficientCochainComplexMap _ _ ((DGLocalSystem.pullbackId R).inv.app 𝓕) ≫
        ν.directMap 𝓕) (𝟙 _)) := by
  obtain ⟨ν', k', hk'_mem, hk', hdirect⟩ := M.exists_rowFiniteContinuationCocycle_map_homotopy_id
  obtain ⟨h⟩ := M.nonempty_homotopy_directMap M ν ν' hk_mem hk hk'_mem hk' 𝓕
  rw [← hdirect 𝓕]
  exact ⟨h.compLeft _⟩

/-- **The direct map of the identity is the identity, in homology.** For a lift of the identity of
`B` from a Brown model to itself, the direct map, read on `𝓕` through
`TauCeti.DGLocalSystem.pullbackId`, is the identity in every degree. -/
theorem homologyMap_directMap_id (M : BrownModel B b H R P ind)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))) M.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B b) H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B b) H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B b) H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B b R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R) k
          ((M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map (.id B) (ContinuousMap.id_apply b))
          (M.comparison x) -
        linearCombination (loopChainAlgebra B b R) M.comparison (ν.ν x))
    (𝓕 : DGLocalSystem.{uM} B b R) (n : ℤ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackId R).inv.app 𝓕)) n ≫ homologyMap (ν.directMap 𝓕) n = 𝟙 _ := by
  obtain ⟨h⟩ := M.nonempty_homotopy_directMap_id ν hk_mem hk 𝓕
  rw [← homologyMap_comp, ← homologyMap_id]
  exact h.homologyMap_eq n

/-! ### Composition -/

/-- **Pushing a lift forward along `ψ`.** If `(ν, k)` lifts `φ` from `M` to `N`, then pushing the
lifting equation forward along `P_{b'} B' → P_{b''} B''` shows that `C_*(Ωψ) ∘ ν` lifts
`ψ_* φ_* g_M` along `ψ_* g_N` up to the homotopy `ψ_* k`. -/
private theorem map_lift (M : BrownModel B b H R P ind) (N : BrownModel B' b' H R Q indQ)
    {φ : C(B, B')} {hb : φ b = b'} (ψ : C(B', B'')) (hb' : ψ b' = b'')
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
          ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
        linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x)) (x : P) :
    cubicalChainModuleDifferential (MoorePathFrom B'' b'') H R
        (cubicalChainModuleLinearMap R (MoorePathFrom.map ψ hb') (k x)) +
      rowFiniteSignedMap (R := R) (A := loopChainAlgebra B'' b'' R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B'' b'') R)
        (fun x ↦ cubicalChainModuleLinearMap R (MoorePathFrom.map ψ hb') (k x))
        (((M.cocycle.map (loopChainMap R φ hb)).map (loopChainMap R ψ hb')).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map ψ hb')
          (cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ hb) (M.comparison x)) -
        linearCombination (loopChainAlgebra B'' b'' R)
          (fun y ↦ cubicalChainModuleLinearMap R (MoorePathFrom.map ψ hb') (N.comparison y))
          ((ν.map (loopChainMap R ψ hb')).ν x) := by
  have h := congrArg (cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map ψ hb')) (hk x)
  rw [map_add, map_sub, ← cubicalChainModuleDifferential_linearMap,
    cubicalChainModuleLinearMap_moorePathFromMap_rowFiniteSignedMap,
    cubicalChainModuleLinearMap_moorePathFromMap_linearCombination] at h
  have hν : (ν.map (loopChainMap R ψ hb')).ν x = Finsupp.mapRange (loopChainMap R ψ hb')
      (map_zero _) (ν.ν x) := by
    ext y
    simp
  rwa [RowFiniteTwistingCocycle.map_m, hν]


/-- A continuation cocycle from the image of `m_M` along `ψ ∘ φ` to `m_O` with the rows of `ν_ψ`
composed with `C_*(Ωψ) ∘ ν_φ` has as direct map the composite of the direct maps along `ν_φ` and
`ν_ψ`, read on `φ^* ψ^* 𝓕` through `TauCeti.DGLocalSystem.pullbackComp`. -/
private theorem directMap_comp_eq_of_ν_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) (O : BrownModel B'' b'' H R S indS) {φ : C(B, B')}
    {hb : φ b = b'} {ψ : C(B', B'')} {hb' : ψ b' = b''}
    (νφ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (νψ : RowFiniteContinuationCocycle (N.cocycle.map (loopChainMap R ψ hb')) O.cocycle)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
      O.cocycle)
    (hν : ν.ν = ((νφ.map (loopChainMap R ψ hb')).comp νψ (loopChain_isDGAlgebra B'' b'' R)).ν)
    (𝓕 : DGLocalSystem.{uM} B'' b'' R) :
    M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackComp R ψ φ hb' hb).inv.app 𝓕) ≫ ν.directMap 𝓕 =
      νφ.directMap ((DGLocalSystem.pullback R ψ hb').obj 𝓕) ≫ νψ.directMap 𝓕 := by
  ext n x
  apply (O.cocycle.coefficientCochainComplexXEquiv _ n).injective
  apply Subtype.ext
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    RowFiniteContinuationCocycle.directMap_f_apply,
    RowFiniteTwistingCocycle.coefficientCochainComplexXEquiv_coefficientCochainComplexMap_f_apply]
  rw [RowFiniteContinuationCocycle.directMap_f_apply]
  erw [ν.coefficientMap_eq_of_ν_eq _ hν, RowFiniteContinuationCocycle.coefficientMap_comp,
    LinearMap.comp_apply]
  congr 1
  -- Read the restriction along `ψ` through `DGRightModule.RestrictScalars.linearEquiv`, the form
  -- in which the continuation maps of restricted modules are stated.
  refine Eq.trans ?_
    (νφ.mapRange_linearEquiv_coefficientMap_restrictScalars (loopChainMap R ψ hb') _).symm
  congr 1
  ext y
  simp only [mapRange.linearEquiv_apply, mapRange.linearMap_apply, mapRange_apply]
  exact DGLocalSystem.restrictScalarsEquiv_pullbackComp_inv_app_apply R ψ φ hb' hb 𝓕 _

/-- **A lift of a composite map.** Let `M`, `N` and `O` be Brown models at `b`, `b'` and `b''`, and
`φ : B → B'` and `ψ : B' → B''` maps with `φ b = b'` and `ψ b' = b''`. Given a lift `(ν_φ, k_φ)` of
`φ` from `M` to `N` and a lift `(ν_ψ, k_ψ)` of `ψ` from `N` to `O`, there is a lift `(ν, k)` of
`ψ ∘ φ` from `M` to `O`, namely `ν_ψ` composed with `C_*(Ωψ) ∘ ν_φ`, whose direct map is the
composite of the direct maps along `ν_φ` and `ν_ψ`: for every DG local system `𝓕` on `(B'', b'')`,
read through the identification `φ^* ψ^* 𝓕 = (ψ ∘ φ)^* 𝓕`
(`TauCeti.DGLocalSystem.pullbackComp`). -/
theorem exists_rowFiniteContinuationCocycle_map_homotopy_comp (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) (O : BrownModel B'' b'' H R S indS) {φ : C(B, B')}
    {hb : φ b = b'} {ψ : C(B', B'')} {hb' : ψ b' = b''}
    (νφ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    {kφ : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hkφ_mem : ∀ x, kφ x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hkφ : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (kφ x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) kφ
          ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
        linearCombination (loopChainAlgebra B' b' R) N.comparison (νφ.ν x))
    (νψ : RowFiniteContinuationCocycle (N.cocycle.map (loopChainMap R ψ hb')) O.cocycle)
    {kψ : Q → cubicalChainModule (MoorePathFrom B'' b'') H R}
    (hkψ_mem : ∀ y, kψ y ∈ cubicalChainModuleGrading (MoorePathFrom B'' b'') H R (-indQ y - 1))
    (hkψ : ∀ y, cubicalChainModuleDifferential (MoorePathFrom B'' b'') H R (kψ y) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B'' b'' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B'' b'') R) kψ
          ((N.cocycle.map (loopChainMap R ψ hb')).m y) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map ψ hb') (N.comparison y) -
        linearCombination (loopChainAlgebra B'' b'' R) O.comparison (νψ.ν y)) :
    ∃ (ν : RowFiniteContinuationCocycle
        (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
        O.cocycle) (k : P → cubicalChainModule (MoorePathFrom B'' b'') H R),
      (∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B'' b'') H R (-ind x - 1)) ∧
      (∀ x, cubicalChainModuleDifferential (MoorePathFrom B'' b'') H R (k x) +
          rowFiniteSignedMap (R := R) (A := loopChainAlgebra B'' b'' R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace B'' b'') R) k
            ((M.cocycle.map (loopChainMap R (ψ.comp φ)
              (by rw [ContinuousMap.comp_apply, hb, hb']))).m x) =
        cubicalChainModuleLinearMap R
            (MoorePathFrom.map (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb']))
            (M.comparison x) -
          linearCombination (loopChainAlgebra B'' b'' R) O.comparison (ν.ν x)) ∧
      ∀ 𝓕 : DGLocalSystem.{uM} B'' b'' R,
        M.cocycle.coefficientCochainComplexMap _ _
            ((DGLocalSystem.pullbackComp R ψ φ hb' hb).inv.app 𝓕) ≫ ν.directMap 𝓕 =
          νφ.directMap ((DGLocalSystem.pullback R ψ hb').obj 𝓕) ≫ νψ.directMap 𝓕 := by
  -- The image of `m_M` along `ψ ∘ φ` is its image along `φ`, then along `ψ`.
  have hm (x : P) : (M.cocycle.map (loopChainMap R (ψ.comp φ)
      (by rw [ContinuousMap.comp_apply, hb, hb']))).m x =
        ((M.cocycle.map (loopChainMap R φ hb)).map (loopChainMap R ψ hb')).m x := by
    ext y
    simp [loopChainMap_comp R ψ φ hb' hb]
  -- Pushing forward along `ψ ∘ φ` is pushing forward along `φ`, then along `ψ`.
  have hpush (c : cubicalChainModule (MoorePathFrom B b) H R) :
      cubicalChainModuleLinearMap (G' := H) R
          (MoorePathFrom.map (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])) c =
        cubicalChainModuleLinearMap R (MoorePathFrom.map ψ hb')
          (cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ hb) c) := by
    rw [← LinearMap.comp_apply, ← cubicalChainModuleLinearMap_comp]
    congr 2
    exact ContinuousMap.ext fun γ ↦ MoorePathFrom.map_comp ψ φ hb' hb γ
  set μ := (νφ.map (loopChainMap R ψ hb')).comp νψ (loopChain_isDGAlgebra B'' b'' R)
  refine ⟨.ofTotalGrading μ.ν μ.ν_mem_rowFiniteTotalGrading fun x ↦ by
      rw [hm x]
      exact (μ.continuation x).symm,
    fun x ↦ cubicalChainModuleLinearMap R (MoorePathFrom.map ψ hb') (kφ x) +
      rowFiniteSignedMap (R := R) (A := loopChainAlgebra B'' b'' R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B'' b'') R) kψ
        ((νφ.map (loopChainMap R ψ hb')).ν x), fun x ↦ ?_, fun x ↦ ?_, fun 𝓕 ↦ ?_⟩
  · refine add_mem (cubicalChainModuleLinearMap_mem _ (hkφ_mem x)) ?_
    convert rowFiniteSignedMap_mem_of_forall_mem_support (R := R) (A := loopChainAlgebra B'' b'' R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B'' b'') R)
      (ℳ := cubicalChainModuleGrading (MoorePathFrom B'' b'') H R) (j := -1)
      ((νφ.map (loopChainMap R ψ hb')).ν_mem_rowFiniteTotalGrading x) fun y _ ↦ by
        convert hkψ_mem y using 2
        ring
    ring
  · -- The homotopies of the two lifts compose along `C_*(Ωψ) ∘ ν_φ`.
    rw [hm x, RowFiniteContinuationCocycle.ofTotalGrading_ν, hpush,
      (νφ.map (loopChainMap R ψ hb')).differential_add_rowFiniteSignedMap_comp
        (pathFromChain_isDGLeftModule B'' b'' H R) νψ (M.map_lift N ψ hb' νφ hkφ) hkψ x]
  · exact directMap_comp_eq_of_ν_eq M N O νφ νψ _
      (RowFiniteContinuationCocycle.ofTotalGrading_ν _ _ _) 𝓕

/-- **The direct map of a composite is the composite of the direct maps.** Let `M`, `N` and `O` be
Brown models at `b`, `b'` and `b''`, `φ : B → B'` and `ψ : B' → B''` maps with `φ b = b'` and
`ψ b' = b''`, and `(ν_φ, k_φ)`, `(ν_ψ, k_ψ)` and `(ν, k)` lifts of `φ` from `M` to `N`, of `ψ` from
`N` to `O` and of `ψ ∘ φ` from `M` to `O`. Then for every DG local system `𝓕` on `(B'', b'')` the
direct map `(ψ ∘ φ)_*` along `ν`, read on `φ^* ψ^* 𝓕` through
`TauCeti.DGLocalSystem.pullbackComp`, is chain homotopic to the composite `ψ_* ∘ φ_*` of the direct
maps along `ν_φ` and `ν_ψ`. -/
theorem nonempty_homotopy_directMap_comp (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) (O : BrownModel B'' b'' H R S indS) {φ : C(B, B')}
    {hb : φ b = b'} {ψ : C(B', B'')} {hb' : ψ b' = b''}
    (νφ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    {kφ : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hkφ_mem : ∀ x, kφ x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hkφ : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (kφ x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) kφ
          ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
        linearCombination (loopChainAlgebra B' b' R) N.comparison (νφ.ν x))
    (νψ : RowFiniteContinuationCocycle (N.cocycle.map (loopChainMap R ψ hb')) O.cocycle)
    {kψ : Q → cubicalChainModule (MoorePathFrom B'' b'') H R}
    (hkψ_mem : ∀ y, kψ y ∈ cubicalChainModuleGrading (MoorePathFrom B'' b'') H R (-indQ y - 1))
    (hkψ : ∀ y, cubicalChainModuleDifferential (MoorePathFrom B'' b'') H R (kψ y) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B'' b'' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B'' b'') R) kψ
          ((N.cocycle.map (loopChainMap R ψ hb')).m y) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map ψ hb') (N.comparison y) -
        linearCombination (loopChainAlgebra B'' b'' R) O.comparison (νψ.ν y))
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
      O.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B'' b'') H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B'' b'') H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B'' b'') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B'' b'' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B'' b'') R) k
          ((M.cocycle.map (loopChainMap R (ψ.comp φ)
            (by rw [ContinuousMap.comp_apply, hb, hb']))).m x) =
      cubicalChainModuleLinearMap R
          (MoorePathFrom.map (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb']))
          (M.comparison x) -
        linearCombination (loopChainAlgebra B'' b'' R) O.comparison (ν.ν x))
    (𝓕 : DGLocalSystem.{uM} B'' b'' R) :
    Nonempty (Homotopy
      (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackComp R ψ φ hb' hb).inv.app 𝓕) ≫ ν.directMap 𝓕)
      (νφ.directMap ((DGLocalSystem.pullback R ψ hb').obj 𝓕) ≫ νψ.directMap 𝓕)) := by
  obtain ⟨ν', k', hk'_mem, hk', hdirect⟩ := M.exists_rowFiniteContinuationCocycle_map_homotopy_comp
    N O νφ hkφ_mem hkφ νψ hkψ_mem hkψ
  obtain ⟨h⟩ := M.nonempty_homotopy_directMap O ν ν' hk_mem hk hk'_mem hk' 𝓕
  rw [← hdirect 𝓕]
  exact ⟨h.compLeft _⟩

/-- **The direct map of a composite is the composite of the direct maps, in homology.** For lifts
of `φ : B → B'`, `ψ : B' → B''` and `ψ ∘ φ` between Brown models, and every DG local system `𝓕` on
`(B'', b'')`, the direct map `(ψ ∘ φ)_*`, read on `φ^* ψ^* 𝓕` through
`TauCeti.DGLocalSystem.pullbackComp`, is `ψ_* ∘ φ_*` in every degree. -/
theorem homologyMap_directMap_comp (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) (O : BrownModel B'' b'' H R S indS) {φ : C(B, B')}
    {hb : φ b = b'} {ψ : C(B', B'')} {hb' : ψ b' = b''}
    (νφ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    {kφ : P → cubicalChainModule (MoorePathFrom B' b') H R}
    (hkφ_mem : ∀ x, kφ x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1))
    (hkφ : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (kφ x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) kφ
          ((M.cocycle.map (loopChainMap R φ hb)).m x) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
        linearCombination (loopChainAlgebra B' b' R) N.comparison (νφ.ν x))
    (νψ : RowFiniteContinuationCocycle (N.cocycle.map (loopChainMap R ψ hb')) O.cocycle)
    {kψ : Q → cubicalChainModule (MoorePathFrom B'' b'') H R}
    (hkψ_mem : ∀ y, kψ y ∈ cubicalChainModuleGrading (MoorePathFrom B'' b'') H R (-indQ y - 1))
    (hkψ : ∀ y, cubicalChainModuleDifferential (MoorePathFrom B'' b'') H R (kψ y) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B'' b'' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B'' b'') R) kψ
          ((N.cocycle.map (loopChainMap R ψ hb')).m y) =
      cubicalChainModuleLinearMap R (MoorePathFrom.map ψ hb') (N.comparison y) -
        linearCombination (loopChainAlgebra B'' b'' R) O.comparison (νψ.ν y))
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
      O.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B'' b'') H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B'' b'') H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B'' b'') H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B'' b'' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B'' b'') R) k
          ((M.cocycle.map (loopChainMap R (ψ.comp φ)
            (by rw [ContinuousMap.comp_apply, hb, hb']))).m x) =
      cubicalChainModuleLinearMap R
          (MoorePathFrom.map (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb']))
          (M.comparison x) -
        linearCombination (loopChainAlgebra B'' b'' R) O.comparison (ν.ν x))
    (𝓕 : DGLocalSystem.{uM} B'' b'' R) (n : ℤ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackComp R ψ φ hb' hb).inv.app 𝓕)) n ≫
          homologyMap (ν.directMap 𝓕) n =
      homologyMap (νφ.directMap ((DGLocalSystem.pullback R ψ hb').obj 𝓕)) n ≫
        homologyMap (νψ.directMap 𝓕) n := by
  obtain ⟨h⟩ := M.nonempty_homotopy_directMap_comp N O νφ hkφ_mem hkφ νψ hkψ_mem hkψ ν hk_mem hk 𝓕
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact h.homologyMap_eq n

end BrownModel

end TauCeti
