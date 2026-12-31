/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Reductive
public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.RingTheory.Ideal.SchematicClosure
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Faithful representations of smooth integral models

Let `O` be a Dedekind domain, for example a discrete valuation ring, and `K` a commutative
`O`-algebra with `O → K` injective, for example the fraction field. Every smooth affine `O`-model
`𝒢` of an affine `K`-group `G` is a closed subgroup of some `GL_{n,O}`, and it is then recovered
from the embedding `G ↪ GL_{n,K}` of its generic fibre: `𝒢` is the schematic closure of `G` in
`GL_{n,O}`. In coordinates, a closed immersion `𝒢 ↪ GL_{n,O}` is a surjection `O[GLₙ] → O[𝒢]` of
Hopf algebras, and its kernel is the set of `f ∈ O[GLₙ]` that vanish on `G`.

An embedding of `𝒢` describes its points by matrices. For an `O`-subalgebra `B` of a `K`-algebra
`L`, the subgroup `𝒢(B)` of `G(L)` is `G(L) ∩ GLₙ(B)`. In particular `𝒢(O) = G(K) ∩ GLₙ(O)`, the
stabilizer in `G(K)` of the standard lattice `Oⁿ` of `Kⁿ`. So every hyperspecial subgroup is the
stabilizer of the standard lattice for a suitable faithful representation of `G`.

## Main declarations

* `TauCeti.IntegralModel.SmoothModel.genericFiberClosedImmersion`: the closed immersion of the
  generic fibre `G` into `GL_{n,K}` given by a closed immersion of `𝒢` into `GL_{n,O}`.
* `TauCeti.IntegralModel.SmoothModel.onPoints_genericFiberClosedImmersion`: the matrix of a point of
  `G` is the matrix of the corresponding point of `𝒢`.
* `TauCeti.IntegralModel.SmoothModel.ker_eq_closureIdeal_ker`: `𝒢` is the schematic closure of
  `G` in `GL_{n,O}`.
* `TauCeti.IntegralModel.SmoothModel.exists_closedImmersion_generalLinear`: over a Dedekind
  domain, every smooth affine model is the schematic closure of its generic fibre in some
  `GL_{n,O}`.
* `TauCeti.IntegralModel.SmoothModel.mem_pointsIn_iff_onPoints_mem_range`: `𝒢(B) = G(L) ∩ GLₙ(B)`.
* `TauCeti.IntegralModel.SmoothModel.integralPoints_eq_comap_stabilizer_standard`: `𝒢(O)` is the
  stabilizer of the standard lattice.
* `TauCeti.IntegralModel.IsHyperspecialSubgroup.exists_closedImmersion_eq_comap_stabilizer`: a
  hyperspecial subgroup is the stabilizer of the standard lattice in some faithful representation.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.4.1, for faithful representations of smooth affine group schemes over a Dedekind
  domain.
* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60 (1984),
  1.2.6–1.2.7, for schematic closures.
-/

public section

noncomputable section

open Matrix TensorProduct WithConv

namespace TauCeti.IntegralModel

universe u

namespace SmoothModel

variable {O K : Type u} [CommRing O] [CommRing K] [Algebra O K]
  {H : FiniteTypeCommHopfAlgCat.{u, u} K} (𝒢 : SmoothModel O K H)

section GenericFiber

variable (e : GeneralLinear.ClosedImmersion O 𝒢.coord)

/-- The closed immersion of the generic fibre `G` of a model into `GL_{n,K}` given by a closed
immersion of the model into `GL_{n,O}`: its base change to `K`, restricted along the identification
of `G` with the generic fibre. The definition is exposed because the type of its matrices depends on
its dimension. -/
@[expose, simps! dim]
def genericFiberClosedImmersion : GeneralLinear.ClosedImmersion K H :=
  (e.baseChange K).compSurjective (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom)
    fun x ↦ ⟨_, FiniteTypeCommHopfAlgCat.toBialgHom_hom_inv_apply 𝒢.genericFiberIso x⟩

/-- The embedding of the generic fibre is compatible with the embedding of the model: on functions,
it is the scalar extension of the embedding of the model. -/
@[simp]
theorem genericFiberClosedImmersion_coord_tmul (s : K)
    (a : GeneralLinear.coordinateHopfAlgebra O e.dim) :
    (𝒢.genericFiberClosedImmersion e).coord
        (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv O K e.dim (s ⊗ₜ[O] a)) =
      FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (s ⊗ₜ[O] e.coord a) :=
  -- By definition the coordinate map on the left is that of `e.baseChange K` followed by the
  -- identification of the generic fibre.
  congrArg (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom)
    (e.baseChange_coord_coordinateHopfAlgebraBaseChangeBialgEquiv_tmul K s a)

/-- The matrix of a point of the generic fibre is the matrix of the corresponding point of the
model: over a `K`-algebra `L`, a point `g` of `G` restricts along `O[𝒢] → K ⊗ O[𝒢] ≃ K[G]` to a
point of `𝒢`. -/
@[simp]
theorem onPoints_genericFiberClosedImmersion {L : Type*} [CommRing L] [Algebra K L] [Algebra O L]
    [IsScalarTower O K L] (g : WithConv (H →ₐ[K] L)) :
    (𝒢.genericFiberClosedImmersion e).onPoints L g =
      e.onPoints L (AlgHom.baseChangePointsMulEquiv.symm
        (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom) g)) := by
  -- `genericFiberClosedImmersion` is a restriction of `e.baseChange K` by definition, and all three
  -- closed immersions have dimension `e.dim` by definition.
  refine ((e.baseChange K).onPoints_compSurjective L _ _ g).trans ?_
  rw [← e.onPoints_baseChange K L, MulEquiv.apply_symm_apply]

end GenericFiber

/-- **A smooth model embedded in `GL_{n,O}` is the schematic closure of its generic fibre.** Let
`f : O[GLₙ] → O[𝒢]` be a homomorphism `𝒢 → GL_{n,O}` and `φ : K[GLₙ] → K[G]` the homomorphism
`G → GL_{n,K}` which it induces on the generic fibre. Then `f` kills a function on `GL_{n,O}`
exactly when `φ` kills it, as a function on `GL_{n,K}`. If `f` is surjective, its kernel is the
ideal of `𝒢` in `GL_{n,O}`, and this says that `𝒢` is the closure of `G`. -/
theorem ker_eq_closureIdeal_ker [FaithfulSMul O K] {n : ℕ}
    (f : GeneralLinear.coordinateHopfAlgebra O n →ₐc[O] 𝒢.coord)
    (φ : GeneralLinear.coordinateHopfAlgebra K n →ₐc[K] H)
    (h : ∀ a : GeneralLinear.coordinateHopfAlgebra O n,
      φ (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv O K n (1 ⊗ₜ[O] a)) =
        FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] f a)) :
    RingHom.ker (f : GeneralLinear.coordinateHopfAlgebra O n →+* 𝒢.coord) =
      SchematicClosure.closureIdeal K
        ((RingHom.ker (φ : GeneralLinear.coordinateHopfAlgebra K n →+* H)).comap
          (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv O K n :
            K ⊗[O] GeneralLinear.coordinateHopfAlgebra O n →+*
              GeneralLinear.coordinateHopfAlgebra K n)) := by
  have hinj : Function.Injective (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom) :=
    Function.LeftInverse.injective
      (FiniteTypeCommHopfAlgCat.toBialgHom_inv_hom_apply 𝒢.genericFiberIso)
  refine (SchematicClosure.closureIdeal_ker_map K
    (f : GeneralLinear.coordinateHopfAlgebra O n →ₐ[O] 𝒢.coord)).symm.trans ?_
  ext a
  simp [h, map_eq_zero_iff _ hinj]

/-- **Faithful representations of integral models.** Every smooth affine model `𝒢` over a Dedekind
domain `O` is a closed subgroup of some `GL_{n,O}`, given by a surjection `f : O[GLₙ] → O[𝒢]` of
Hopf algebras. It is the schematic closure of its generic fibre `G` along the embedding
`φ : K[GLₙ] → K[G]` of `G` in `GL_{n,K}` that `f` induces. -/
theorem exists_closedImmersion_generalLinear [IsDedekindDomain O] [FaithfulSMul O K] :
    ∃ (n : ℕ) (f : GeneralLinear.coordinateHopfAlgebra O n →ₐc[O] 𝒢.coord)
      (φ : GeneralLinear.coordinateHopfAlgebra K n →ₐc[K] H),
      Function.Surjective f ∧ Function.Surjective φ ∧
      (∀ (s : K) (a : GeneralLinear.coordinateHopfAlgebra O n),
        φ (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv O K n (s ⊗ₜ[O] a)) =
          FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (s ⊗ₜ[O] f a)) ∧
      RingHom.ker (f : GeneralLinear.coordinateHopfAlgebra O n →+* 𝒢.coord) =
        SchematicClosure.closureIdeal K
          ((RingHom.ker (φ : GeneralLinear.coordinateHopfAlgebra K n →+* H)).comap
            (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv O K n :
              K ⊗[O] GeneralLinear.coordinateHopfAlgebra O n →+*
                GeneralLinear.coordinateHopfAlgebra K n)) := by
  obtain ⟨e⟩ : Nonempty (GeneralLinear.ClosedImmersion O 𝒢.coord) := inferInstance
  exact ⟨e.dim, e.coord, (𝒢.genericFiberClosedImmersion e).coord, e.surjective,
    (𝒢.genericFiberClosedImmersion e).surjective, 𝒢.genericFiberClosedImmersion_coord_tmul e,
    𝒢.ker_eq_closureIdeal_ker _ _ (𝒢.genericFiberClosedImmersion_coord_tmul e 1)⟩

section Points

variable (e : GeneralLinear.ClosedImmersion O 𝒢.coord)

/-- **The points of a model in matrices.** Let `𝒢` be embedded in `GL_{n,O}` and let `B` be an
`O`-subalgebra of a `K`-algebra `L`. A point of `G(L)` lies in `𝒢(B)` exactly when its matrix is the
image of an invertible matrix over `B`, that is, `𝒢(B) = G(L) ∩ GLₙ(B)`. -/
theorem mem_pointsIn_iff_onPoints_mem_range {L : Type*} [CommRing L] [Algebra K L] [Algebra O L]
    [IsScalarTower O K L] (B : Subalgebra O L) {g : WithConv (H →ₐ[K] L)} :
    g ∈ 𝒢.pointsIn B ↔ (𝒢.genericFiberClosedImmersion e).onPoints L g ∈
      (GeneralLinearGroup.map (B.val : B →+* L)).range := by
  rw [𝒢.onPoints_genericFiberClosedImmersion e, mem_pointsIn_iff]
  -- The goal still speaks of matrices of size `(𝒢.genericFiberClosedImmersion e).dim`. This is
  -- `e.dim` by definition (`genericFiberClosedImmersion_dim`), but it occurs in the types, so it
  -- cannot be rewritten, and the criterion for `e` is applied up to this equality.
  refine Iff.trans ?_ (e.onPoints_mem_range_map_iff Subtype.val_injective).symm
  rw [AlgHom.mem_mrange_mapValue_iff Subtype.val_injective]
  simp

/-- **The integral points of a model in matrices**: for `𝒢` embedded in `GL_{n,O}`, the group
`𝒢(O)` is `G(K) ∩ GLₙ(O)`. -/
theorem integralPoints_eq_comap_range [FaithfulSMul O K] :
    𝒢.integralPoints = (GeneralLinearGroup.map (algebraMap O K)).range.comap
      ((𝒢.genericFiberClosedImmersion e).onPoints K) := by
  ext g
  rw [integralPoints_eq_pointsIn_bot, 𝒢.mem_pointsIn_iff_onPoints_mem_range e, Subgroup.mem_comap,
    GeneralLinearGroup.mem_range_map_iff_of_injective (FaithfulSMul.algebraMap_injective O K),
    GeneralLinearGroup.mem_range_map_iff_of_injective Subtype.val_injective]
  simp [Algebra.mem_bot]

/-- **The integral points of a model stabilize a lattice**: for `𝒢` embedded in `GL_{n,O}`, the
group `𝒢(O)` is the stabilizer in `G(K)` of the standard lattice `Oⁿ` of `Kⁿ`. -/
theorem integralPoints_eq_comap_stabilizer_standard [FaithfulSMul O K] :
    𝒢.integralPoints = (MulAction.stabilizer (GL (Fin (𝒢.genericFiberClosedImmersion e).dim) K)
      (ProjectiveLattice.standard O K (Fin (𝒢.genericFiberClosedImmersion e).dim))).comap
        ((𝒢.genericFiberClosedImmersion e).onPoints K) := by
  rw [𝒢.integralPoints_eq_comap_range e, ProjectiveLattice.stabilizer_standard]

end Points

end SmoothModel

/-- **A hyperspecial subgroup is the stabilizer of a lattice in a faithful representation.** If `P`
is the group of integral points of a reductive model of `G` over a local Dedekind domain `O`, for
example a discrete valuation ring with fraction field `K`, there is a closed immersion of `G` into
some `GL_{n,K}` for which `P` is the stabilizer in `G(K)` of the standard lattice `Oⁿ`. -/
theorem IsHyperspecialSubgroup.exists_closedImmersion_eq_comap_stabilizer {O K : Type u}
    [CommRing O] [IsDedekindDomain O] [IsLocalRing O] [Field K] [Algebra O K] [FaithfulSMul O K]
    {H : FiniteTypeCommHopfAlgCat.{u, u} K} {P : Subgroup (WithConv (H →ₐ[K] K))}
    (hP : IsHyperspecialSubgroup O P) :
    ∃ e : GeneralLinear.ClosedImmersion K H,
      P = (MulAction.stabilizer (GL (Fin e.dim) K)
        (ProjectiveLattice.standard O K (Fin e.dim))).comap (e.onPoints K) := by
  obtain ⟨𝒢, -, rfl⟩ := (isHyperspecialSubgroup_iff O P).1 hP
  obtain ⟨e⟩ : Nonempty (GeneralLinear.ClosedImmersion O 𝒢.coord) := inferInstance
  exact ⟨𝒢.genericFiberClosedImmersion e, 𝒢.integralPoints_eq_comap_stabilizer_standard e⟩

end TauCeti.IntegralModel
