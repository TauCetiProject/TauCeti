/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Reverse
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.RingTheory.HopfAlgebra.Convolution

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

In degree zero, read in the group ring `R[π₁(B, b)] = H₀(Ω_b B; R)` through
`TauCeti.loopChainToGroupAlgebra`, reversal is the antipode of the group ring, which sends the class
of a loop to its inverse (`TauCeti.loopChainToGroupAlgebra_unop_loopChainReversal`). The antipode
reverses products, so a chain is a unit in the group ring exactly when its reversal is
(`TauCeti.isUnit_loopChainToGroupAlgebra_unop_loopChainReversal_iff`): the diagonal entries of a
continuation cocycle stay units of the group ring when the cocycle is transposed and carried back
along the reversal.

## Main definitions

* `TauCeti.loopChainReversal B b R`: the morphism of DG algebras
  `C_*(Ω_b B; R) → C_*(Ω_b B; R)ᵒᵖ` induced by the reversal of loops.
* `TauCeti.loopChainOpReversal B b R`: the inverse morphism `C_*(Ω_b B; R)ᵒᵖ → C_*(Ω_b B; R)`.

## Main results

* `TauCeti.loopChainReversal_lof`: the morphism on a chain of dimension `n`.
* `TauCeti.loopChainReversal_cubicalChainPoint`: it sends `[γ]` to `op [γ.symm]`.
* `TauCeti.unop_loopChainReversal_unop_loopChainReversal`: it is an involution.
* `TauCeti.loopChainReversal_loopChainMap`: it is natural in based maps.
* `TauCeti.loopChainOpReversal_loopChainReversal`, `TauCeti.loopChainReversal_loopChainOpReversal`:
  the two morphisms are mutually inverse.
* `TauCeti.loopChainToGroupAlgebra_unop_loopChainReversal`: in the group ring, reversal is the
  antipode.
* `TauCeti.isUnit_loopChainToGroupAlgebra_unop_loopChainReversal_iff`: a chain is a unit in the
  group ring exactly when its reversal is.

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

/-! ### Reversal in degree zero -/

section DegreeZero

universe u

variable {B : Type u} [TopologicalSpace B] {b : B} {R : Type u} [CommRing R]

/-- **Reversal of loops in degree zero is the antipode of the group ring.** Read in the group ring
`R[π₁(B, b)]`, the reversal of a chain is the image of the chain under the antipode, which sends the
class `g` of a loop to `g⁻¹`: a point chain `[γ]` reverses to `[γ.symm]`, whose class is the
inverse, and chains of positive dimension vanish in the group ring on both sides. -/
@[simp]
theorem loopChainToGroupAlgebra_unop_loopChainReversal (a : loopChainAlgebra B b R) :
    loopChainToGroupAlgebra B b R (GradedOpposite.unop
        (cubicalChainInternalGrading (MooreLoopSpace B b) R) (loopChainReversal B b R a)) =
      HopfAlgebra.antipode R (loopChainToGroupAlgebra B b R a) := by
  have ha : a ∈ Submodule.span R (Set.range fun p : Σ n, SingularCube (MooreLoopSpace B b) n ↦
      cubicalChainLof (MooreLoopSpace B b) R p.1 (ofCube (MooreLoopSpace B b) R p.2)) := by
    rw [span_cubicalChainLof_ofCube_eq_top]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨⟨n, σ⟩, rfl⟩ := hx
    dsimp only
    cases n with
    | zero =>
      rw [SingularCube.eq_point σ, ← cubicalChainPoint_def, loopChainReversal_cubicalChainPoint,
        GradedOpposite.unop_op, loopChainToGroupAlgebra_cubicalChainPoint,
        loopChainToGroupAlgebra_cubicalChainPoint, MonoidAlgebra.antipode_single,
        MooreLoopSpace.fundamentalGroupHom_symm, CommSemiring.antipode_eq_id, LinearMap.id_apply]
    | succ k =>
      rw [loopChainReversal_lof, GradedOpposite.unop_op, loopChainToGroupAlgebra_lof_succ,
        loopChainToGroupAlgebra_lof_succ, map_zero]
  | zero => simp only [map_zero, GradedOpposite.unop_zero]
  | add x y _ _ hx hy =>
    rw [map_add, GradedOpposite.unop_add, map_add, hx, hy, map_add, map_add]
  | smul r x _ hx =>
    rw [map_smul, GradedOpposite.unop_smul, map_smul, hx, map_smul, map_smul]

/-- **A chain is a unit in the group ring exactly when its reversal is**, since reversal is the
antipode there, which reverses products, and reversal is an involution. -/
theorem isUnit_loopChainToGroupAlgebra_unop_loopChainReversal_iff (a : loopChainAlgebra B b R) :
    IsUnit (loopChainToGroupAlgebra B b R (GradedOpposite.unop
        (cubicalChainInternalGrading (MooreLoopSpace B b) R) (loopChainReversal B b R a))) ↔
      IsUnit (loopChainToGroupAlgebra B b R a) := by
  -- The antipode is an algebra map into the opposite ring, so it carries units to units.
  have key : ∀ a : loopChainAlgebra B b R, IsUnit (loopChainToGroupAlgebra B b R a) →
      IsUnit (loopChainToGroupAlgebra B b R (GradedOpposite.unop
        (cubicalChainInternalGrading (MooreLoopSpace B b) R) (loopChainReversal B b R a))) :=
    fun a ha ↦ by
      rw [loopChainToGroupAlgebra_unop_loopChainReversal]
      simpa using IsUnit.unop (ha.map (HopfAlgebra.antipodeAlgHomOp R _))
  refine ⟨fun h ↦ ?_, key a⟩
  simpa using key _ h

end DegreeZero

end TauCeti

end
