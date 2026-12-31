/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Intertwining.DirectSum
import TauCeti.RepresentationTheory.Finsupp

/-!
# Scalar extension and direct sums of representations

Let `K → L` be an algebra over a commutative semiring and `G i : V i → W` a family of `K`-linear
maps into an `L`-module `W` whose `K`- and `L`-actions form a scalar tower. The `L`-linear map
`(DirectSum.toModule K ι W G).liftBaseChange L : L ⊗[K] ⨁ i, V i → W` is surjective exactly when
the images of the `G i` span `W` over `L` (`TauCeti.liftBaseChange_toModule_surjective_iff`, from
`LinearMap.range_liftBaseChange`). If the `G i` are `Γ`-equivariant for representations `ρ i` and
an `L`-linear representation `σ`, it intertwines the scalar extension of the direct sum of the
`ρ i` with `σ` (`TauCeti.isIntertwiningMap_liftBaseChange_toModule`, from
`LinearMap.isIntertwiningMap_liftBaseChange_iff` and
`Representation.IntertwiningMap.directSumToModule`).

If `L` is free over `K`, not necessarily commutative, the scalar extension of a representation `ρ`
is itself a direct sum over `K`: a basis of `L` indexed by `ι` identifies `L ⊗[K] V` with the direct
sum `ρ.finsupp ι` of copies of `ρ`.

## Main results

* `TauCeti.liftBaseChange_toModule_surjective_iff`: surjectivity of the induced map is spanning.
* `TauCeti.isIntertwiningMap_liftBaseChange_toModule`: an equivariant family induces an
  equivariant map out of the scalar extension of the direct sum.
* `Representation.equivFinsuppOfBasisLeft_baseChange`: in a basis of `L` over `K`, the scalar
  extension of a representation is a direct sum of copies of it.
-/

public section

open TensorProduct DirectSum

namespace TauCeti

variable {K L Γ ι : Type*} {V : ι → Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]
  [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)] [DecidableEq ι]
  {W : Type*} [AddCommMonoid W] [Module L W] [Module K W] [IsScalarTower K L W]

/-- The `L`-linear map `L ⊗[K] ⨁ i, V i → W` induced by a family of `K`-linear maps
`G i : V i → W` is surjective exactly when the images of the `G i` span `W` over `L`. -/
theorem liftBaseChange_toModule_surjective_iff (G : ∀ i, V i →ₗ[K] W) :
    Function.Surjective ((toModule K ι W G).liftBaseChange L) ↔
      Submodule.span L (⋃ i, Set.range (G i)) = ⊤ := by
  have hrange : Submodule.span L (LinearMap.range (toModule K ι W G) : Set W) =
      Submodule.span L (⋃ i, Set.range (G i)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨m, rfl⟩
      induction m using DirectSum.induction_on with
      | zero => simp
      | of i x => exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, x, (toModule_lof K i x).symm⟩)
      | add m n hm hn => simpa using add_mem hm hn
    · rintro _ hy
      obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp hy
      exact ⟨lof K ι V i x, toModule_lof K i x⟩
  rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, hrange]

/-- A family of `Γ`-equivariant `K`-linear maps `G i : V i → W` into an `L`-linear representation
`σ`, on a module `W` whose `K`- and `L`-actions form a scalar tower, induces an `L`-linear map
`L ⊗[K] ⨁ i, V i → W` that intertwines the scalar extension of the direct sum of the `ρ i` with
`σ`. -/
theorem isIntertwiningMap_liftBaseChange_toModule [Monoid Γ] {ρ : ∀ i, Representation K Γ (V i)}
    {σ : Representation L Γ W} {G : ∀ i, V i →ₗ[K] W}
    (hG : ∀ i g x, G i (ρ i g x) = σ g (G i x)) :
    ((Representation.directSum ρ).baseChange L).IsIntertwiningMap σ
      ((toModule K ι W G).liftBaseChange L) := by
  let f (i : ι) : Representation.IntertwiningMap (ρ i) (σ.restrictScalars K) :=
    (G i).intertwiningMap_of_isIntertwiningMap _ _ fun g x => by
      rw [Representation.restrictScalars_apply]
      exact hG i g x
  have hd : (Representation.IntertwiningMap.directSumToModule f).toLinearMap =
      toModule K ι W G := by
    rw [Representation.IntertwiningMap.directSumToModule_toLinearMap]
    -- The underlying linear map of each `f i` is `G i` by construction.
    rfl
  refine (LinearMap.isIntertwiningMap_liftBaseChange_iff _ σ _).mpr fun g y => ?_
  have h1 := Representation.IntertwiningMap.isIntertwining _ _
    (Representation.IntertwiningMap.directSumToModule f) g y
  rw [Representation.restrictScalars_apply] at h1
  rw [← hd]
  exact h1

end TauCeti

/-- In a basis of `A` over `R` indexed by `ι`, the scalar extension `A ⊗[R] V` of a representation
`ρ` is the direct sum `ρ.finsupp ι` of copies of `ρ`. -/
theorem Representation.equivFinsuppOfBasisLeft_baseChange {R A G V ι : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Monoid G] [AddCommMonoid V] [Module R V] [DecidableEq ι]
    (b : Module.Basis ι R A) (ρ : Representation R G V) (g : G) (x : A ⊗[R] V) :
    equivFinsuppOfBasisLeft b (ρ.baseChange A g x) =
      ρ.finsupp ι g (equivFinsuppOfBasisLeft b x) := by
  ext i
  rw [baseChange_apply, LinearMap.baseChange_eq_lTensor,
    Module.Basis.equivFinsuppOfBasisLeft_lTensor_apply, finsupp_apply_apply]
