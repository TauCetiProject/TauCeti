/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Reverse

/-!
# Reversal of loops on the chain algebra of the Moore loop space

Reversing Moore loops, `γ ↦ γ.symm` (`TauCeti.MooreLoopSpace.symm`), reverses their concatenation,
`(γ * δ).symm = δ.symm * γ.symm`, so it is a continuous anti-automorphism of the Moore loop space
`Ω_b B` (`TauCeti.MooreLoopSpace.symmHom`). On the chain algebra `C_*(Ω_b B; R)` it induces, through
the signed reversal of the coordinates of the cubes, a morphism of differential graded algebras into
the Koszul-signed graded opposite

`C_*(Ω_b B; R) → C_*(Ω_b B; R)ᵒᵖ`,  `σ ↦ (-1) ^ (n choose 2) • op (γ ↦ γ.symm) ∘ σ ∘ rev`

for a cube `σ` of dimension `n`, where `rev` reverses the coordinates of `Iⁿ`
(`TauCeti.loopChainReversal`). It sends the point chain of a loop to the point chain of the reversed
loop, it is an involution, and it is natural in based maps. The same reversal read out of the
graded opposite, `op σ ↦ (-1) ^ (n choose 2) • (γ ↦ γ.symm) ∘ σ ∘ rev`, is a morphism of
differential graded algebras `C_*(Ω_b B; R)ᵒᵖ → C_*(Ω_b B; R)` (`TauCeti.loopChainOpReversal`),
inverse to the first: reversal identifies `C_*(Ω_b B; R)` with its graded opposite.

In Morse theory with differential graded coefficients, the trajectories of `-f` are those of `f` run
backwards, and their evaluations into the Moore loops are reversed. A twisting cocycle with values
in `C_*(Ω_b B; R)ᵒᵖ` is carried to one with values in `C_*(Ω_b B; R)` by
`TauCeti.loopChainOpReversal`. Reversing the coordinates of the cubes is what makes reversal
multiplicative on the nose: the plain push-forward along `γ ↦ γ.symm` reverses the Pontryagin
product only up to a permutation of the coordinates.

## Main definitions

* `TauCeti.loopChainReversal B b R`: the morphism of DG algebras
  `C_*(Ω_b B; R) → C_*(Ω_b B; R)ᵒᵖ` induced by the reversal of loops.
* `TauCeti.loopChainOpReversal B b R`: the inverse morphism `C_*(Ω_b B; R)ᵒᵖ → C_*(Ω_b B; R)`.

## Main results

* `TauCeti.loopChainReversal_lof`: the morphism on a chain of dimension `n`.
* `TauCeti.loopChainReversal_cubicalChainPoint`: it sends `[γ]` to `op [γ.symm]`.
* `TauCeti.unop_loopChainReversal_unop_loopChainReversal`: it is an involution.
* `TauCeti.loopChainReversal_loopChainMap`, `TauCeti.loopChainMap_loopChainOpReversal`: the two
  morphisms are natural in based maps.
* `TauCeti.loopChainOpReversal_loopChainReversal`, `TauCeti.loopChainReversal_loopChainOpReversal`:
  the two morphisms are mutually inverse.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 2 and 9.
-/

public section

noncomputable section

namespace TauCeti

open NormalizedCubicalChain

variable (B : Type*) [TopologicalSpace B] (b : B) (R : Type*) [CommRing R]

/-- **The reversal of loops** on the chain algebra of the Moore loop space: the morphism of DG
algebras `C_*(Ω_b B; R) → C_*(Ω_b B; R)ᵒᵖ` sending a cube `σ` of dimension `n` to
`(-1) ^ (n choose 2) • op (γ ↦ γ.symm) ∘ σ ∘ rev`, where `rev` reverses the coordinates. -/
def loopChainReversal :
    DGAlgHom (loopChain_isDGAlgebra B b R)
      (cubicalChainInternalGrading_isDGAlgebra (MooreLoopSpace B b) R).gradedOpposite :=
  cubicalChainReverseDGAlgHom R MooreLoopSpace.symmHom

variable {B b R}

/-- The reversal of loops on a chain of dimension `n`: the signed reversal of the coordinates,
followed by the push-forward along the reversal of loops. -/
@[simp]
theorem loopChainReversal_lof (n : ℕ) (y : NormalizedCubicalChain (MooreLoopSpace B b) R n) :
    loopChainReversal B b R (cubicalChainLof (MooreLoopSpace B b) R n y) =
      GradedOpposite.op (cubicalChainInternalGrading (MooreLoopSpace B b) R)
        (cubicalChainLof (MooreLoopSpace B b) R n
          (map R MooreLoopSpace.symmHom.unopContinuousMap n
            (reverse (MooreLoopSpace B b) R n y))) :=
  cubicalChainReverseDGAlgHom_lof _ n y

/-- The reversal of loops sends the point chain `[γ]` to `op [γ.symm]`. -/
@[simp]
theorem loopChainReversal_cubicalChainPoint (γ : MooreLoopSpace B b) :
    loopChainReversal B b R (cubicalChainPoint (MooreLoopSpace B b) R γ) =
      GradedOpposite.op (cubicalChainInternalGrading (MooreLoopSpace B b) R)
        (cubicalChainPoint (MooreLoopSpace B b) R γ.symm) := by
  rw [loopChainReversal, cubicalChainReverseDGAlgHom_cubicalChainPoint,
    MooreLoopSpace.symmHom_apply, MulOpposite.unop_op]

/-- **The reversal of loops is an involution** of `C_*(Ω_b B; R)`. -/
@[simp]
theorem unop_loopChainReversal_unop_loopChainReversal (a : loopChainAlgebra B b R) :
    GradedOpposite.unop (cubicalChainInternalGrading (MooreLoopSpace B b) R)
      (loopChainReversal B b R (GradedOpposite.unop
        (cubicalChainInternalGrading (MooreLoopSpace B b) R) (loopChainReversal B b R a))) = a :=
  unop_cubicalChainReverseDGAlgHom_unop_cubicalChainReverseDGAlgHom _
    (fun γ ↦ by simp) a

variable (B b R) in
/-- **The reversal of loops out of the graded opposite**: the morphism of DG algebras
`C_*(Ω_b B; R)ᵒᵖ → C_*(Ω_b B; R)` sending `op σ`, for a cube `σ` of dimension `n`, to
`(-1) ^ (n choose 2) • (γ ↦ γ.symm) ∘ σ ∘ rev`. It is the inverse of `TauCeti.loopChainReversal`,
and it carries twisting cocycles with values in `C_*(Ω_b B; R)ᵒᵖ` to twisting cocycles with values
in `C_*(Ω_b B; R)`. -/
def loopChainOpReversal :
    DGAlgHom (cubicalChainInternalGrading_isDGAlgebra (MooreLoopSpace B b) R).gradedOpposite
      (loopChain_isDGAlgebra B b R) :=
  cubicalChainOpReverseDGAlgHom R MooreLoopSpace.symmHom

/-- Unfold `TauCeti.loopChainOpReversal`: it is the morphism out of the graded opposite induced by
the reversal of Moore loops. -/
theorem loopChainOpReversal_def :
    loopChainOpReversal B b R = cubicalChainOpReverseDGAlgHom R MooreLoopSpace.symmHom :=
  (rfl)

/-- The reversal of loops out of the graded opposite on `op a`. -/
@[simp]
theorem loopChainOpReversal_op (a : loopChainAlgebra B b R) :
    loopChainOpReversal B b R
        (GradedOpposite.op (cubicalChainInternalGrading (MooreLoopSpace B b) R) a) =
      GradedOpposite.unop (cubicalChainInternalGrading (MooreLoopSpace B b) R)
        (loopChainReversal B b R a) :=
  cubicalChainOpReverseDGAlgHom_op _ a

/-- The reversal of loops out of the graded opposite is a left inverse of the reversal of loops. -/
@[simp]
theorem loopChainOpReversal_loopChainReversal (a : loopChainAlgebra B b R) :
    loopChainOpReversal B b R (loopChainReversal B b R a) = a :=
  cubicalChainOpReverseDGAlgHom_cubicalChainReverseDGAlgHom _ (fun γ ↦ by simp) a

/-- The reversal of loops out of the graded opposite is a right inverse of the reversal of loops.
-/
@[simp]
theorem loopChainReversal_loopChainOpReversal
    (x : GradedOpposite (cubicalChainInternalGrading (MooreLoopSpace B b) R)) :
    loopChainReversal B b R (loopChainOpReversal B b R x) = x :=
  cubicalChainReverseDGAlgHom_cubicalChainOpReverseDGAlgHom _ (fun γ ↦ by simp) x

/-- **The reversal of loops is natural** in based maps `f : (B, b) → (B', b')`: it commutes with
`C_*(Ωf)`. -/
theorem loopChainReversal_loopChainMap {B' : Type*} [TopologicalSpace B'] {b' : B'}
    (f : C(B, B')) (hf : f b = b') (a : loopChainAlgebra B b R) :
    loopChainReversal B' b' R (loopChainMap R f hf a) =
      GradedOpposite.op (cubicalChainInternalGrading (MooreLoopSpace B' b') R)
        (loopChainMap R f hf (GradedOpposite.unop
          (cubicalChainInternalGrading (MooreLoopSpace B b) R) (loopChainReversal B b R a))) := by
  rw [loopChainMap_def, loopChainReversal, loopChainReversal]
  exact cubicalChainReverseDGAlgHom_cubicalChainDGAlgHom (ContinuousMap.ext fun γ ↦ by simp) a

/-- **The reversal of loops out of the graded opposite is natural** in based maps
`f : (B, b) → (B', b')`: it commutes with `C_*(Ωf)`. -/
theorem loopChainMap_loopChainOpReversal {B' : Type*} [TopologicalSpace B'] {b' : B'}
    (f : C(B, B')) (hf : f b = b')
    (x : GradedOpposite (cubicalChainInternalGrading (MooreLoopSpace B b) R)) :
    loopChainMap R f hf (loopChainOpReversal B b R x) =
      loopChainOpReversal B' b' R (GradedOpposite.op _
        (loopChainMap R f hf (GradedOpposite.unop _ x))) := by
  obtain ⟨a, rfl⟩ : ∃ a, loopChainReversal B b R a = x :=
    ⟨loopChainOpReversal B b R x, loopChainReversal_loopChainOpReversal x⟩
  rw [loopChainOpReversal_loopChainReversal, loopChainOpReversal_op,
    loopChainReversal_loopChainMap, GradedOpposite.unop_op,
    unop_loopChainReversal_unop_loopChainReversal]

end TauCeti

end
