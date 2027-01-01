/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Hom
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.HomologyZero
public import TauCeti.Topology.PathSpace.Moore
public import TauCeti.RingTheory.GradedAlgebra.Trivial
public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Cohomology
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# The augmented DG algebra of chains on the Moore loop space

For a pointed space `(B, b)`, the Moore loop space `Ω_b B = MooreLoopSpace B b` is a topological
monoid, strictly associative and strictly unital under concatenation.  Its normalized cubical
chains `C_*(Ω_b B; R)`, with the Pontryagin product, `C_n` in cohomological degree `-n` and the
boundary as differential, form an augmented differential graded algebra: the DG algebra over
which the DG local systems on `(B, b)` are right modules.

A based map `f : (B, b) → (B', b')` induces the continuous monoid homomorphism
`MooreLoopSpace.map f`, hence a morphism of augmented DG algebras
`C_*(Ωf) : C_*(Ω_b B; R) → C_*(Ω_{b'} B'; R)`, functorially in `f`.

## Main definitions

* `TauCeti.loopChainAlgebra B b R`: the algebra `C_*(Ω_b B; R)`.
* `TauCeti.loopChainAugmentation B b R`: its augmentation.
* `TauCeti.loopChainMap R f hf`: the DG algebra morphism `C_*(Ωf)` of a based map.
* `TauCeti.loopChainToGroupAlgebra B b R`: the algebra map to the group algebra `R[π₁(B, b)]`,
  the zeroth-homology projection `loopZeroChainToGroupAlgebra` in dimension zero and zero in
  positive dimension.
* `TauCeti.loopChainToGroupAlgebraDGAlgHom B b R`: the same map as a morphism of DG algebras to
  the trivially graded group algebra with the zero differential.
* `TauCeti.groupAlgebraToLoopChainCohomology B b R`: the algebra map
  `R[π₁(B, b)] → H(C_*(Ω_b B; R))`, the inverse of `loopZeroChainToGroupAlgebra` on classes of
  zero chains.

## Main results

* `TauCeti.loopChain_isDGAlgebra`: `C_*(Ω_b B; R)` is a differential graded algebra.
* `TauCeti.loopChainMap_lof`, `TauCeti.loopChainAugmentation_lof_zero`,
  `TauCeti.loopChainAugmentation_lof_succ`: the values on chains of a given dimension.
* `TauCeti.loopChainMap_cubicalChainPoint`, `TauCeti.loopChainAugmentation_cubicalChainPoint`:
  `C_*(Ωf)` sends the point chain of `γ` to that of `Ωf γ`, and the augmentation sends it to `1`.
* `TauCeti.loopChainMap_apply`: `C_*(Ωf)` is the push-forward of chains along `Ωf`.
* `TauCeti.loopChainMap_cubicalChainSumMap`: `C_*(Ωf)` of a push-forward along `φ` is the
  push-forward along `Ωf ∘ φ`.
* `TauCeti.loopChainMap_id`, `TauCeti.loopChainMap_comp`: functoriality.
* `TauCeti.loopChainAugmentation_comp_loopChainMap`: compatibility with the augmentations.
* `TauCeti.loopChainToGroupAlgebra_differential`,
  `TauCeti.loopChainToGroupAlgebra_eq_zero_of_mem`: it kills boundaries and elements of nonzero
  cohomological degree.
* `TauCeti.loopChainToGroupAlgebra_loopChainMap`: naturality in based maps.
* `TauCeti.loopChainToGroupAlgebra_cubicalChainPoint`: it sends the point chain of a loop to the
  basis element of its class.
* `TauCeti.loopChainToGroupAlgebra_cubicalChainSumMap`: on the push-forward of the chains of a
  space along a map into the Moore loops, it is the sum of the classes of the images of the points
  of the `0`-chain, weighted by their coefficients.
* `TauCeti.loopChainToGroupAlgebra_apply`, `TauCeti.loopChainToGroupAlgebra_surjective`: it only
  sees the component of dimension zero, and it is surjective.
* `TauCeti.exists_cubicalChainDifferential_eq_mul_sub_one_of_isUnit`: a chain of degree zero
  whose image in the group ring is a unit is invertible up to homotopy.
* `TauCeti.augmentation_loopChainToGroupAlgebra`: it is compatible with the augmentations.
* `TauCeti.loopChainToGroupAlgebra_koszulTwist`: it is invariant under the Koszul sign twists.
* `TauCeti.groupAlgebraToLoopChainCohomology_of_fundamentalGroupHom`: the basis element of the
  class of a Moore loop goes to the cohomology class of its point chain.
* `TauCeti.groupAlgebraToLoopChainCohomology_mem_cohomologyGrading_zero`: the group ring lands in
  cohomological degree zero.
* `TauCeti.cohomologyMap_loopChainToGroupAlgebraDGAlgHom_groupAlgebraToLoopChainCohomology`: the
  degree-zero truncation is a left inverse of the inclusion of zeroth homology, on cohomology.
* `TauCeti.groupAlgebraToLoopChainCohomology_injective`: the inclusion of zeroth homology is
  injective.
* `TauCeti.quotientMk_eq_groupAlgebraToLoopChainCohomology`: the class of a chain of degree zero,
  a cycle, is the class of its truncation in the group ring.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 2.
-/

public section

noncomputable section

namespace TauCeti

section Algebra

variable (B : Type*) [TopologicalSpace B] (b : B) (R : Type*) [CommRing R]

/-- The **chain algebra of the Moore loop space**: `C_*(Ω_b B; R)`, the normalized cubical chains
of the Moore loops at `b`, with the Pontryagin product. -/
abbrev loopChainAlgebra : Type _ := normalizedCubicalChainAlgebra (MooreLoopSpace B b) R

/-- **`C_*(Ω_b B; R)` is a differential graded algebra**, with the chains of dimension `n` in
cohomological degree `-n` and the boundary as differential. -/
theorem loopChain_isDGAlgebra :
    IsDGAlgebra (R := R) (A := loopChainAlgebra B b R) (cubicalChainGrading (MooreLoopSpace B b) R)
      (cubicalChainDifferential (MooreLoopSpace B b) R) :=
  cubicalChain_isDGAlgebra (MooreLoopSpace B b) R

/-- The **augmentation** of `C_*(Ω_b B; R)`, induced by the map to a point. -/
def loopChainAugmentation : DGAlgAugmentation (loopChain_isDGAlgebra B b R) :=
  cubicalChainAugmentation (MooreLoopSpace B b) R

/-- The augmentation of `C_*(Ω_b B; R)` is the augmentation of the chains of the monoid `Ω_b B`. -/
theorem loopChainAugmentation_def :
    loopChainAugmentation B b R = cubicalChainAugmentation (MooreLoopSpace B b) R :=
  (rfl)

variable {B b R}

/-- The augmentation of a `0`-chain of Moore loops. -/
@[simp]
theorem loopChainAugmentation_lof_zero (y : NormalizedCubicalChain (MooreLoopSpace B b) R 0) :
    loopChainAugmentation B b R (cubicalChainLof (MooreLoopSpace B b) R 0 y) =
      NormalizedCubicalChain.augment (MooreLoopSpace B b) R y := by
  rw [loopChainAugmentation, cubicalChainAugmentation_lof, cubicalChainAugmentLof_zero]

/-- The augmentation vanishes on chains of Moore loops of positive dimension. -/
@[simp]
theorem loopChainAugmentation_lof_succ (k : ℕ)
    (y : NormalizedCubicalChain (MooreLoopSpace B b) R (k + 1)) :
    loopChainAugmentation B b R (cubicalChainLof (MooreLoopSpace B b) R (k + 1) y) = 0 := by
  rw [loopChainAugmentation, cubicalChainAugmentation_lof,
    cubicalChainAugmentLof_of_ne_zero (Nat.succ_ne_zero k)]

/-- The augmentation of the point chain of a Moore loop is `1`. -/
@[simp]
theorem loopChainAugmentation_cubicalChainPoint (γ : MooreLoopSpace B b) :
    loopChainAugmentation B b R (cubicalChainPoint (MooreLoopSpace B b) R γ) = 1 :=
  cubicalChainAugmentation_cubicalChainPoint γ

end Algebra

section Map

variable {B B' B'' : Type*} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  {b : B} {b' : B'} {b'' : B''} (R : Type*) [CommRing R]

/-- The **morphism of DG algebras `C_*(Ωf)`** induced by a based map `f : (B, b) → (B', b')`. -/
def loopChainMap (f : C(B, B')) (hf : f b = b') :
    DGAlgHom (loopChain_isDGAlgebra B b R) (loopChain_isDGAlgebra B' b' R) :=
  cubicalChainDGAlgHom R (MooreLoopSpace.map f hf)

/-- `C_*(Ωf)` is the morphism of cubical chain algebras induced by the continuous monoid
homomorphism `Ωf`. -/
theorem loopChainMap_def (f : C(B, B')) (hf : f b = b') :
    loopChainMap R f hf = cubicalChainDGAlgHom R (MooreLoopSpace.map f hf) :=
  (rfl)

/-- `C_*(Ωf)` on a chain of dimension `n` is the push-forward along `Ωf`. -/
@[simp]
theorem loopChainMap_lof (f : C(B, B')) (hf : f b = b') (n : ℕ)
    (y : NormalizedCubicalChain (MooreLoopSpace B b) R n) :
    loopChainMap R f hf (cubicalChainLof (MooreLoopSpace B b) R n y) =
      cubicalChainLof (MooreLoopSpace B' b') R n
        (NormalizedCubicalChain.map R (MooreLoopSpace.map f hf).toContinuousMap n y) := by
  rw [loopChainMap, cubicalChainDGAlgHom_lof]

/-- `C_*(Ωf)` sends the point chain of a Moore loop `γ` to the point chain of `Ωf γ`. -/
@[simp]
theorem loopChainMap_cubicalChainPoint (f : C(B, B')) (hf : f b = b') (γ : MooreLoopSpace B b) :
    loopChainMap R f hf (cubicalChainPoint (MooreLoopSpace B b) R γ) =
      cubicalChainPoint (MooreLoopSpace B' b') R (MooreLoopSpace.map f hf γ) := by
  rw [loopChainMap_def, cubicalChainDGAlgHom_cubicalChainPoint]

/-- `C_*(Ωf)` is the push-forward of chains along `Ωf`. -/
theorem loopChainMap_apply (f : C(B, B')) (hf : f b = b') (a : loopChainAlgebra B b R) :
    loopChainMap R f hf a = cubicalChainSumMap R (MooreLoopSpace.map f hf).toContinuousMap a :=
  cubicalChainDGAlgHom_apply _ a

/-- `C_*(Ωf)` of the push-forward of a chain along `φ` into the Moore loops is the push-forward
along `Ωf ∘ φ`. -/
@[simp]
theorem loopChainMap_cubicalChainSumMap {X : Type*} [TopologicalSpace X] (f : C(B, B'))
    (hf : f b = b') (φ : C(X, MooreLoopSpace B b)) (a : normalizedCubicalChainAlgebra X R) :
    loopChainMap R f hf (cubicalChainSumMap R φ a) =
      cubicalChainSumMap R ((MooreLoopSpace.map f hf).toContinuousMap.comp φ) a := by
  rw [loopChainMap_apply, ← LinearMap.comp_apply, ← cubicalChainSumMap_comp]

/-- The identity map induces the identity. -/
@[simp]
theorem loopChainMap_id :
    loopChainMap R (.id B) (ContinuousMap.id_apply b) =
      DGAlgHom.id (loopChain_isDGAlgebra B b R) := by
  rw [loopChainMap, MooreLoopSpace.map_id, cubicalChainDGAlgHom_id]

/-- The morphism induced by a composite is the composite of the induced morphisms. -/
theorem loopChainMap_comp (g : C(B', B'')) (f : C(B, B')) (hg : g b' = b'') (hf : f b = b') :
    loopChainMap R (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) =
      (loopChainMap R g hg).comp (loopChainMap R f hf) := by
  rw [loopChainMap, MooreLoopSpace.map_comp g f hg hf, cubicalChainDGAlgHom_comp]
  rfl

/-- The morphisms induced by based maps are compatible with the augmentations. -/
theorem loopChainAugmentation_comp_loopChainMap (f : C(B, B')) (hf : f b = b') :
    (loopChainAugmentation B' b' R).comp (loopChainMap R f hf) = loopChainAugmentation B b R :=
  cubicalChainAugmentation_comp_dgAlgHom _

end Map

section DegreeZero

universe u

variable (B : Type u) [TopologicalSpace B] (b : B) (R : Type u) [CommRing R]

/-- The component of `loopChainToGroupAlgebra` in dimension `n`: the class map in dimension zero and
zero in positive dimensions. -/
private def loopChainToGroupAlgebraComponent :
    (n : ℕ) → NormalizedCubicalChain (MooreLoopSpace B b) R n →ₗ[R]
      MonoidAlgebra R (FundamentalGroup B b)
  | 0 => loopZeroChainToGroupAlgebra B b R
  | _ + 1 => 0

variable {B b R}

private theorem loopChainToGroupAlgebraComponent_zero :
    loopChainToGroupAlgebraComponent B b R 0 = loopZeroChainToGroupAlgebra B b R :=
  (rfl)

private theorem loopChainToGroupAlgebraComponent_eq_zero {n : ℕ} (h : n ≠ 0)
    (x : NormalizedCubicalChain (MooreLoopSpace B b) R n) :
    loopChainToGroupAlgebraComponent B b R n x = 0 := by
  cases n with
  | zero => exact absurd rfl h
  | succ n => rfl

variable (B b R)

/-- **The degree-zero ring map**: the algebra map from the chains on the Moore loop space to the
group ring of the fundamental group, which is `loopZeroChainToGroupAlgebra` on `0`-chains and zero
on chains of positive dimension. -/
def loopChainToGroupAlgebra : loopChainAlgebra B b R →ₐ[R] MonoidAlgebra R (FundamentalGroup B b) :=
  DirectSum.toAlgebra R _ (loopChainToGroupAlgebraComponent B b R)
    (by simp [loopChainToGroupAlgebraComponent])
    (fun {i j} x y ↦ by
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · subst hi hj
          simp [loopChainToGroupAlgebraComponent]
        · rw [loopChainToGroupAlgebraComponent_eq_zero (by omega),
            loopChainToGroupAlgebraComponent_eq_zero hj, mul_zero]
      · rw [loopChainToGroupAlgebraComponent_eq_zero (by omega),
          loopChainToGroupAlgebraComponent_eq_zero hi, zero_mul])

variable {B b R}

private theorem loopChainToGroupAlgebra_lof_component (n : ℕ)
    (y : NormalizedCubicalChain (MooreLoopSpace B b) R n) :
    loopChainToGroupAlgebra B b R (cubicalChainLof (MooreLoopSpace B b) R n y) =
      loopChainToGroupAlgebraComponent B b R n y := by
  rw [loopChainToGroupAlgebra, DirectSum.toAlgebra_apply, cubicalChainLof, DirectSum.lof_eq_of]
  exact DirectSum.toSemiring_of _ _ _ n y

/-- The degree-zero ring map on a `0`-chain is the projection to the group algebra. -/
@[simp]
theorem loopChainToGroupAlgebra_lof_zero (y : NormalizedCubicalChain (MooreLoopSpace B b) R 0) :
    loopChainToGroupAlgebra B b R (cubicalChainLof (MooreLoopSpace B b) R 0 y) =
      loopZeroChainToGroupAlgebra B b R y :=
  loopChainToGroupAlgebra_lof_component 0 y

/-- The degree-zero ring map kills the chains of positive dimension. -/
@[simp]
theorem loopChainToGroupAlgebra_lof_succ (k : ℕ)
    (y : NormalizedCubicalChain (MooreLoopSpace B b) R (k + 1)) :
    loopChainToGroupAlgebra B b R (cubicalChainLof (MooreLoopSpace B b) R (k + 1) y) = 0 :=
  (loopChainToGroupAlgebra_lof_component (k + 1) y).trans
    (loopChainToGroupAlgebraComponent_eq_zero k.succ_ne_zero y)

/-- The degree-zero ring map only sees the component of dimension zero. -/
theorem loopChainToGroupAlgebra_apply (a : loopChainAlgebra B b R) :
    loopChainToGroupAlgebra B b R a = loopZeroChainToGroupAlgebra B b R (a 0) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    cases n with
    | zero => rw [← DirectSum.lof_eq_of R, loopChainToGroupAlgebra_lof_zero, DirectSum.lof_eq_of,
        DirectSum.of_eq_same]
    | succ k => rw [← DirectSum.lof_eq_of R, loopChainToGroupAlgebra_lof_succ, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ (k.succ_ne_zero).symm, map_zero]
  | add x y hx hy => rw [map_add, hx, hy, DirectSum.add_apply, map_add]

/-- The degree-zero ring map is surjective: every element of the group ring is the class of a
`0`-chain. -/
theorem loopChainToGroupAlgebra_surjective :
    Function.Surjective (loopChainToGroupAlgebra B b R) := fun y ↦ by
  obtain ⟨c, rfl⟩ := loopZeroChainToGroupAlgebra_surjective (X := B) (x := b) (R := R) y
  exact ⟨_, loopChainToGroupAlgebra_lof_zero c⟩

/-- The degree-zero ring map is compatible with the augmentations: the coefficient sum of the
image of a chain in the group ring is its augmentation. -/
@[simp]
theorem augmentation_loopChainToGroupAlgebra (a : loopChainAlgebra B b R) :
    MonoidAlgebra.augmentation R (FundamentalGroup B b) (loopChainToGroupAlgebra B b R a) =
      loopChainAugmentation B b R a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    rw [← DirectSum.lof_eq_of R]
    cases n with
    | zero =>
      rw [loopChainToGroupAlgebra_lof_zero, loopChainAugmentation_lof_zero,
        ← _root_.MonoidAlgebra.augmentationLinearMap_apply, ← LinearMap.comp_apply]
      exact LinearMap.congr_fun (NormalizedCubicalChain.linearMap_ext fun c ↦ by simp) y
    | succ k => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The degree-zero ring map is invariant under the Koszul sign twists, which only change the
signs of chains of nonzero dimension. -/
@[simp]
theorem loopChainToGroupAlgebra_koszulTwist (q : ℤ) (a : loopChainAlgebra B b R) :
    loopChainToGroupAlgebra B b R
        ((InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace B b) R)).koszulTwist
          q a) =
      loopChainToGroupAlgebra B b R a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    rw [← DirectSum.lof_eq_of R, InternalGrading.koszulTwist_ofDecomposition_apply_of_mem _
      (cubicalChainLof_mem _ R y), map_smul]
    cases n with
    | zero => simp
    | succ k => rw [loopChainToGroupAlgebra_lof_succ, smul_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The degree-zero ring map kills boundaries. -/
@[simp]
theorem loopChainToGroupAlgebra_differential (a : loopChainAlgebra B b R) :
    loopChainToGroupAlgebra B b R (cubicalChainDifferential (MooreLoopSpace B b) R a) = 0 := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    cases n with
    | zero =>
      rw [← DirectSum.lof_eq_of R, cubicalChainDifferential_lof_zero, map_zero]
    | succ k =>
      rw [← DirectSum.lof_eq_of R, cubicalChainDifferential_lof_succ]
      cases k with
      | zero =>
        rw [loopChainToGroupAlgebra_lof_zero]
        exact loopZeroChainToGroupAlgebra_boundary y
      | succ k => simp
  | add x y hx hy => simp [hx, hy]

/-- The degree-zero ring map kills homogeneous elements of nonzero cohomological degree. -/
theorem loopChainToGroupAlgebra_eq_zero_of_mem {i : ℤ} (hi : i ≠ 0) {a : loopChainAlgebra B b R}
    (ha : a ∈ cubicalChainGrading (MooreLoopSpace B b) R i) :
    loopChainToGroupAlgebra B b R a = 0 := by
  rcases (mem_cubicalChainGrading_iff _ _).1 ha with rfl | ⟨n, y, hn, rfl⟩
  · exact map_zero _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact loopChainToGroupAlgebra_lof_succ k y

/-- The degree-zero ring map sends the point chain of a Moore loop to the basis element of its
class in `π₁(B, b)`. -/
@[simp]
theorem loopChainToGroupAlgebra_cubicalChainPoint (γ : MooreLoopSpace B b) :
    loopChainToGroupAlgebra B b R (cubicalChainPoint (MooreLoopSpace B b) R γ) =
      MonoidAlgebra.single (MooreLoopSpace.fundamentalGroupHom b γ) 1 := by
  rw [cubicalChainPoint_def, loopChainToGroupAlgebra_lof_zero, loopZeroChainToGroupAlgebra_ofCube,
    SingularCube.point_apply]

-- The component-wise form of `loopChainToGroupAlgebra_loopChainMap`.
private theorem loopChainToGroupAlgebraComponent_map {B' : Type u} [TopologicalSpace B']
    {b' : B'} (f : C(B, B')) (hf : f b = b') (n : ℕ)
    (y : NormalizedCubicalChain (MooreLoopSpace B b) R n) :
    loopChainToGroupAlgebraComponent B' b' R n
        (NormalizedCubicalChain.map R (ContinuousMap.ofClass (MooreLoopSpace.map f hf)) n y) =
      MonoidAlgebra.mapDomainRingHom R (FundamentalGroup.mapOfEq f hf)
        (loopChainToGroupAlgebraComponent B b R n y) := by
  cases n with
  | zero =>
    rw [loopChainToGroupAlgebraComponent_zero, loopChainToGroupAlgebraComponent_zero]
    exact loopZeroChainToGroupAlgebra_map f hf y
  | succ n =>
    rw [loopChainToGroupAlgebraComponent_eq_zero n.succ_ne_zero,
      loopChainToGroupAlgebraComponent_eq_zero n.succ_ne_zero, map_zero]

/-- **Naturality of the degree-zero ring map**: it intertwines `C_*(Ωf)` with the map of group
rings induced by `π₁(f)`. -/
@[simp]
theorem loopChainToGroupAlgebra_loopChainMap {B' : Type u} [TopologicalSpace B'] {b' : B'}
    (f : C(B, B')) (hf : f b = b') (a : loopChainAlgebra B b R) :
    loopChainToGroupAlgebra B' b' R (loopChainMap R f hf a) =
      MonoidAlgebra.mapDomainRingHom R (FundamentalGroup.mapOfEq f hf)
        (loopChainToGroupAlgebra B b R a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    rw [← DirectSum.lof_eq_of R, loopChainMap_lof, loopChainToGroupAlgebra_lof_component,
      loopChainToGroupAlgebra_lof_component]
    exact loopChainToGroupAlgebraComponent_map f hf n y
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The degree-zero ring map on a push-forward into the Moore loops.** Push chains of a space `Z`
forward along `e : Z → Ω_b B` and truncate: the `0`-chain `∑ r_z [z]` of `Z`, read as a finitely
supported function by `NormalizedCubicalChain.zeroEquiv`, goes to `∑ r_z [e z]`, the classes in
`π₁(B, b)` of the loops `e z` weighted by the coefficients; the chains of positive dimension of `Z`
do not contribute. -/
theorem loopChainToGroupAlgebra_cubicalChainSumMap {Z : Type*} [TopologicalSpace Z]
    (e : C(Z, MooreLoopSpace B b)) (a : normalizedCubicalChainAlgebra Z R) :
    loopChainToGroupAlgebra B b R (cubicalChainSumMap R e a) =
      (NormalizedCubicalChain.zeroEquiv Z R (a 0)).sum fun z r ↦
        MonoidAlgebra.single (MooreLoopSpace.fundamentalGroupHom b (e z)) r := by
  rw [loopChainToGroupAlgebra_apply, cubicalChainSumMap_apply]
  induction a 0 using NormalizedCubicalChain.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp [h₁, h₂, Finsupp.sum_add_index']
  | smul r a h => simp [h, Finsupp.sum_smul_index', Finsupp.smul_sum]
  | ofCube σ =>
    rw [SingularCube.eq_point σ]
    simp

variable (B b R) in
/-- **The degree-zero truncation as a morphism of DG algebras**: `loopChainToGroupAlgebra` from
`C_*(Ω_b B; R)` to the group ring `R[π₁(B, b)]`, trivially graded with the zero differential.  It
kills the chains of positive dimension and the boundaries. -/
def loopChainToGroupAlgebraDGAlgHom :
    DGAlgHom (loopChain_isDGAlgebra B b R)
      (isDGAlgebra_zero (trivialGrading R (MonoidAlgebra R (FundamentalGroup B b)))) where
  toAlgHom := loopChainToGroupAlgebra B b R
  map_mem {i a} ha := by
    by_cases hi : i = 0
    · rw [hi, trivialGrading_zero]
      exact Submodule.mem_top
    · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, loopChainToGroupAlgebra_eq_zero_of_mem hi ha]
      exact zero_mem _
  map_d' a := (LinearMap.zero_apply _).trans (loopChainToGroupAlgebra_differential a).symm

/-- The DG algebra morphism `loopChainToGroupAlgebraDGAlgHom` is `loopChainToGroupAlgebra`. -/
@[simp]
theorem loopChainToGroupAlgebraDGAlgHom_apply (a : loopChainAlgebra B b R) :
    loopChainToGroupAlgebraDGAlgHom B b R a = loopChainToGroupAlgebra B b R a :=
  (rfl)

/-- **A chain of degree zero whose image in the group ring is a unit is invertible up to
homotopy.** If `a ∈ C_0(Ω_b B; R)` goes to a unit of `R[π₁(B, b)]`, there is a cycle `μ` of degree
zero such that `a μ - 1` and `μ a - 1` are boundaries of elements of cohomological degree `-1`, the
chains of dimension one. The point chain of a single loop is an example; over a nontrivial ring `R`
it is not invertible in `C_*(Ω_b B; R)` itself when the loop has positive length, since lengths add
under the Pontryagin product and the unit is the constant loop of length zero. -/
theorem exists_cubicalChainDifferential_eq_mul_sub_one_of_isUnit {a : loopChainAlgebra B b R}
    (ha : a ∈ cubicalChainGrading (MooreLoopSpace B b) R 0)
    (hu : IsUnit (loopChainToGroupAlgebra B b R a)) :
    ∃ μ ∈ cubicalChainGrading (MooreLoopSpace B b) R 0,
      cubicalChainDifferential (MooreLoopSpace B b) R μ = 0 ∧
      (∃ k ∈ cubicalChainGrading (MooreLoopSpace B b) R (-1),
        cubicalChainDifferential (MooreLoopSpace B b) R k = a * μ - 1) ∧
      ∃ k ∈ cubicalChainGrading (MooreLoopSpace B b) R (-1),
        cubicalChainDifferential (MooreLoopSpace B b) R k = μ * a - 1 := by
  obtain ⟨y, rfl⟩ := exists_cubicalChainLof_eq ha 0 (by simp)
  rw [loopChainToGroupAlgebra_lof_zero] at hu
  obtain ⟨z, hz⟩ := loopZeroChainToGroupAlgebra_surjective (X := B) (x := b) (R := R)
    ↑hu.unit⁻¹
  -- A chain of dimension zero whose image in the group ring is `1` differs from `1` by a
  -- boundary.
  have hbd : ∀ w : NormalizedCubicalChain (MooreLoopSpace B b) R 0,
      loopZeroChainToGroupAlgebra B b R w = 1 →
      ∃ k ∈ cubicalChainGrading (MooreLoopSpace B b) R (-1),
        cubicalChainDifferential (MooreLoopSpace B b) R k =
          cubicalChainLof (MooreLoopSpace B b) R 0 w - 1 := fun w hw ↦ by
    obtain ⟨c, hc⟩ := (loopZeroChainToGroupAlgebra_eq_zero_iff
      (w - NormalizedCubicalChain.one (MooreLoopSpace B b) R)).1
        (by rw [map_sub, hw, loopZeroChainToGroupAlgebra_one, sub_self])
    refine ⟨cubicalChainLof (MooreLoopSpace B b) R 1 c,
      by simpa using cubicalChainLof_mem (MooreLoopSpace B b) R c, ?_⟩
    rw [cubicalChainDifferential_lof_succ, hc, map_sub, cubicalChainLof_one]
  refine ⟨cubicalChainLof (MooreLoopSpace B b) R 0 z,
    by simpa using cubicalChainLof_mem (MooreLoopSpace B b) R z,
    cubicalChainDifferential_lof_zero (MooreLoopSpace B b) R z, ?_, ?_⟩
  · rw [cubicalChainLof_mul]
    exact hbd _ (by rw [loopZeroChainToGroupAlgebra_mul, hz, IsUnit.mul_val_inv])
  · rw [cubicalChainLof_mul]
    exact hbd _ (by rw [loopZeroChainToGroupAlgebra_mul, hz, IsUnit.val_inv_mul])

end DegreeZero

section GroupAlgebra

universe u

variable (B : Type u) [TopologicalSpace B] (b : B) (R : Type u) [CommRing R]

/-- The class of a zero chain of Moore loops in the cohomology of the chain algebra. -/
private def zeroChainToCohomology :
    NormalizedCubicalChain (MooreLoopSpace B b) R 0 →ₗ[R]
      (loopChain_isDGAlgebra B b R).Cohomology where
  toFun a := Ideal.Quotient.mkₐ R _ ⟨cubicalChainLof (MooreLoopSpace B b) R 0 a,
    (loopChain_isDGAlgebra B b R).mem_cycles.mpr (cubicalChainDifferential_lof_zero _ _ a)⟩
  map_add' a a' := by rw [← map_add]; congr 1; ext; simp
  map_smul' r a := by rw [RingHom.id_apply, ← map_smul]; congr 1; ext; simp

private theorem zeroChainToCohomology_apply
    (a : NormalizedCubicalChain (MooreLoopSpace B b) R 0) :
    zeroChainToCohomology B b R a = Ideal.Quotient.mk _ ⟨cubicalChainLof (MooreLoopSpace B b) R 0 a,
      (loopChain_isDGAlgebra B b R).mem_cycles.mpr (cubicalChainDifferential_lof_zero _ _ a)⟩ :=
  (rfl)

/-- Boundaries of `1`-chains have zero class in the cohomology of the chain algebra. -/
private theorem ker_le_ker_zeroChainToCohomology :
    LinearMap.ker (loopZeroChainToGroupAlgebra B b R) ≤
      LinearMap.ker (zeroChainToCohomology B b R) := fun a ha ↦ by
  obtain ⟨c, rfl⟩ := (loopZeroChainToGroupAlgebra_eq_zero_iff a).1 ha
  rw [LinearMap.mem_ker, zeroChainToCohomology_apply]
  convert (loopChain_isDGAlgebra B b R).quotientMk_map_eq_zero
    (cubicalChainLof (MooreLoopSpace B b) R 1 c) using 3
  rw [cubicalChainDifferential_lof_succ]

/-- The linear map underlying `groupAlgebraToLoopChainCohomology`: the class of a zero chain,
descended along the surjection `loopZeroChainToGroupAlgebra`, whose kernel consists of
boundaries. -/
private def groupAlgebraToLoopChainCohomologyLinear :
    MonoidAlgebra R (FundamentalGroup B b) →ₗ[R] (loopChain_isDGAlgebra B b R).Cohomology :=
  (loopZeroChainToGroupAlgebra B b R).liftOfSurjective loopZeroChainToGroupAlgebra_surjective
    ⟨zeroChainToCohomology B b R, ker_le_ker_zeroChainToCohomology B b R⟩

private theorem groupAlgebraToLoopChainCohomologyLinear_apply
    (a : NormalizedCubicalChain (MooreLoopSpace B b) R 0) :
    groupAlgebraToLoopChainCohomologyLinear B b R (loopZeroChainToGroupAlgebra B b R a) =
      zeroChainToCohomology B b R a :=
  LinearMap.equivOfSurjective_apply _ _

/-- **The group ring in the cohomology of the loop chain algebra**: the algebra map
`R[π₁(B, b)] → H(C_*(Ω_b B; R))` sending the basis element
`MooreLoopSpace.fundamentalGroupHom b γ` of the class of a Moore loop `γ` to the cohomology class
of the point chain of `γ`. It is the inverse of the identification of `H₀(Ω_b B; R)` with
`R[π₁(B, b)]` by `loopZeroChainToGroupAlgebra`, followed by the inclusion of degree zero. -/
def groupAlgebraToLoopChainCohomology :
    MonoidAlgebra R (FundamentalGroup B b) →ₐ[R] (loopChain_isDGAlgebra B b R).Cohomology :=
  AlgHom.ofLinearMap (groupAlgebraToLoopChainCohomologyLinear B b R)
    (by
      rw [← loopZeroChainToGroupAlgebra_one, groupAlgebraToLoopChainCohomologyLinear_apply,
        zeroChainToCohomology_apply, ← map_one (Ideal.Quotient.mkₐ R _)]
      -- The unit of the chain algebra is the point chain of the unit loop in dimension zero.
      refine congrArg (Ideal.Quotient.mkₐ R _) (Subtype.ext ?_)
      simp only [OneMemClass.coe_one, DirectSum.lof_eq_of, ← NormalizedCubicalChain.gOne_one]
      exact DirectSum.of_zero_one _)
    (fun x y ↦ by
      obtain ⟨a, rfl⟩ := loopZeroChainToGroupAlgebra_surjective (R := R) (x := b) x
      obtain ⟨a', rfl⟩ := loopZeroChainToGroupAlgebra_surjective (R := R) (x := b) y
      rw [← loopZeroChainToGroupAlgebra_mul, groupAlgebraToLoopChainCohomologyLinear_apply,
        groupAlgebraToLoopChainCohomologyLinear_apply,
        groupAlgebraToLoopChainCohomologyLinear_apply, zeroChainToCohomology_apply,
        zeroChainToCohomology_apply, zeroChainToCohomology_apply, ← map_mul]
      exact congrArg _ (Subtype.ext (cubicalChainLof_mul _ R a a').symm))

/-- `groupAlgebraToLoopChainCohomology` sends the image of a zero chain in the group ring to the
cohomology class of the zero chain. -/
@[simp]
theorem groupAlgebraToLoopChainCohomology_loopZeroChainToGroupAlgebra
    (a : NormalizedCubicalChain (MooreLoopSpace B b) R 0) :
    groupAlgebraToLoopChainCohomology B b R (loopZeroChainToGroupAlgebra B b R a) =
      Ideal.Quotient.mk _ ⟨cubicalChainLof (MooreLoopSpace B b) R 0 a,
        (loopChain_isDGAlgebra B b R).mem_cycles.mpr (cubicalChainDifferential_lof_zero _ _ a)⟩ :=
  groupAlgebraToLoopChainCohomologyLinear_apply B b R a

variable {B b R} in
/-- `groupAlgebraToLoopChainCohomology` sends the basis element of the class of a Moore loop `γ`
to the cohomology class of the point chain of `γ`. -/
theorem groupAlgebraToLoopChainCohomology_of_fundamentalGroupHom (γ : MooreLoopSpace B b) :
    groupAlgebraToLoopChainCohomology B b R
        (MonoidAlgebra.of R _ (MooreLoopSpace.fundamentalGroupHom b γ)) =
      Ideal.Quotient.mk _ ⟨cubicalChainPoint (MooreLoopSpace B b) R γ,
        (loopChain_isDGAlgebra B b R).mem_cycles.mpr
          (cubicalChainDifferential_cubicalChainPoint γ)⟩ := by
  have h := groupAlgebraToLoopChainCohomology_loopZeroChainToGroupAlgebra B b R
    (NormalizedCubicalChain.ofCube (MooreLoopSpace B b) R (SingularCube.point γ))
  simpa only [loopZeroChainToGroupAlgebra_ofCube, SingularCube.point_apply,
    ← MonoidAlgebra.of_apply, ← cubicalChainPoint_def] using h

variable {B b R} in
/-- **The group ring in the cohomology of the loop chains is natural.** For a based map
`f : (B, b) → (B', b')`, the map that `C_*(Ωf)` induces on cohomology restricts on the group ring
`R[π₁(B, b)]` to the map of group rings induced by `f` on fundamental groups. -/
@[simp]
theorem cohomologyMap_loopChainMap_groupAlgebraToLoopChainCohomology {B' : Type u}
    [TopologicalSpace B'] {b' : B'} (f : C(B, B')) (hf : f b = b')
    (a : MonoidAlgebra R (FundamentalGroup B b)) :
    (loopChainMap R f hf).cohomologyMap (groupAlgebraToLoopChainCohomology B b R a) =
      groupAlgebraToLoopChainCohomology B' b' R
        (MonoidAlgebra.mapDomainAlgHom R R (FundamentalGroup.mapOfEq f hf) a) := by
  -- Both sides are algebra maps in `a`, so it suffices to compare them on the classes of loops.
  suffices h : (loopChainMap R f hf).cohomologyMap.toAlgHom.comp
      (groupAlgebraToLoopChainCohomology B b R) = (groupAlgebraToLoopChainCohomology B' b' R).comp
        (MonoidAlgebra.mapDomainAlgHom R R (FundamentalGroup.mapOfEq f hf)) from
    AlgHom.congr_fun h a
  ext g
  obtain ⟨γ, rfl⟩ := MooreLoopSpace.fundamentalGroupHom_surjective b g
  simp only [AlgHom.comp_apply, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single, ← MooreLoopSpace.fundamentalGroupHom_map]
  -- Fold both basis elements back into `of` to evaluate on the classes of loops.
  simp only [← MonoidAlgebra.of_apply, groupAlgebraToLoopChainCohomology_of_fundamentalGroupHom]
  -- On the class of the point chain of `γ`, `C_*(Ωf)` gives the point chain of `Ωf γ`.
  refine (DGAlgHom.cohomologyMap_mk _ _).trans (congrArg _ (Subtype.ext ?_))
  exact (DGAlgHom.cyclesMap_apply_coe _ _).trans (loopChainMap_cubicalChainPoint R f hf γ)

/-- `groupAlgebraToLoopChainCohomology` lands in degree zero: the group ring is `H₀(Ω_b B; R)`. -/
theorem groupAlgebraToLoopChainCohomology_mem_cohomologyGrading_zero
    (a : MonoidAlgebra R (FundamentalGroup B b)) :
    groupAlgebraToLoopChainCohomology B b R a ∈
      (loopChain_isDGAlgebra B b R).cohomologyGrading 0 := by
  obtain ⟨c, rfl⟩ := loopZeroChainToGroupAlgebra_surjective (R := R) (x := b) a
  rw [groupAlgebraToLoopChainCohomology_loopZeroChainToGroupAlgebra]
  exact (loopChain_isDGAlgebra B b R).mem_cohomologyGrading.mpr
    ⟨_, by simpa using cubicalChainLof_mem (MooreLoopSpace B b) R c, rfl⟩

/-- **The degree-zero truncation inverts the inclusion of zeroth homology.** On cohomology,
`C_*(Ω_b B; R) → R[π₁(B, b)]` sends the class of a group-ring element, included as a class of
zero chains, back to that element. -/
@[simp]
theorem cohomologyMap_loopChainToGroupAlgebraDGAlgHom_groupAlgebraToLoopChainCohomology
    (a : MonoidAlgebra R (FundamentalGroup B b)) :
    (loopChainToGroupAlgebraDGAlgHom B b R).cohomologyMap
        (groupAlgebraToLoopChainCohomology B b R a) =
      algEquivCohomologyOfZero (trivialGrading R (MonoidAlgebra R (FundamentalGroup B b))) a := by
  obtain ⟨c, rfl⟩ := loopZeroChainToGroupAlgebra_surjective (R := R) (x := b) a
  rw [groupAlgebraToLoopChainCohomology_loopZeroChainToGroupAlgebra, DGAlgHom.cohomologyMap_mk,
    algEquivCohomologyOfZero_apply]
  congr 1
  ext
  simp [DGAlgHom.cyclesMap_apply_coe]

/-- The inclusion `R[π₁(B, b)] → H(C_*(Ω_b B; R))` of zeroth homology is injective, for every
space: the degree-zero truncation is a left inverse on cohomology. -/
theorem groupAlgebraToLoopChainCohomology_injective :
    Function.Injective (groupAlgebraToLoopChainCohomology B b R) := fun a a' h ↦ by
  have := congrArg (loopChainToGroupAlgebraDGAlgHom B b R).cohomologyMap h
  rw [cohomologyMap_loopChainToGroupAlgebraDGAlgHom_groupAlgebraToLoopChainCohomology,
    cohomologyMap_loopChainToGroupAlgebraDGAlgHom_groupAlgebraToLoopChainCohomology] at this
  exact (algEquivCohomologyOfZero _).injective this

variable {B b R} in
/-- **The class of a chain of degree zero of the loop chain algebra is the class of its
truncation**: a chain `a` of degree zero of `C_*(Ω_b B; R)` is a cycle and a zero chain, and its
class in the cohomology of the chain algebra is the image under `groupAlgebraToLoopChainCohomology`
of its degree-zero truncation `loopChainToGroupAlgebra a` in the group ring. -/
theorem quotientMk_eq_groupAlgebraToLoopChainCohomology
    {a : loopChainAlgebra B b R} (ha : a ∈ cubicalChainGrading (MooreLoopSpace B b) R 0) :
    Ideal.Quotient.mk (loopChain_isDGAlgebra B b R).boundaries.asIdeal
        ⟨a, (loopChain_isDGAlgebra B b R).mem_cycles.mpr
          (cubicalChainDifferential_eq_zero_of_nonneg (MooreLoopSpace B b) R le_rfl ha)⟩ =
      groupAlgebraToLoopChainCohomology B b R (loopChainToGroupAlgebra B b R a) := by
  rcases (mem_cubicalChainGrading_iff _ R).1 ha with rfl | ⟨n, y, hn, rfl⟩
  · simp only [map_zero]
    exact map_zero _
  · obtain rfl : n = 0 := by omega
    rw [loopChainToGroupAlgebra_lof_zero,
      groupAlgebraToLoopChainCohomology_loopZeroChainToGroupAlgebra]

end GroupAlgebra

end TauCeti

end
