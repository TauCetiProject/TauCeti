/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.CellResolution

/-!
# Brown's resolution criterion depends only on the class of the attaching cycle

Let `x` be an `n`-cycle of the chains `C_*(Ω_b B; R)` on the Moore loops, and
`TauCeti.cycleCellCocycle R n x` the cocycle of an `(n + 1)`-cell attached along it, with free
module `K = C_*(Ω_b B; R) e₀ ⊕ C_*(Ω_b B; R) e₁` and `D e₁ = x e₀`. Its augmentation is a
quasi-isomorphism onto `R` as soon as right multiplication by `x` is injective on homology and every
cycle of augmentation zero is a right multiple of `x` up to a boundary
(`TauCeti.exists_cycleCellCocycle_differential_eq_of_loopCellAugmentation_eq_zero`).

These two conditions only see the homology class of `x` up to a unit: they hold for every cycle
`x' = a x + d y` with `a` a unit of `R` as soon as they hold for `x`. The product of a cycle `β`
with the boundary `d y` is a boundary (`TauCeti.IsDGLeftModule.smul_mem_range_of_map_eq_zero`), so
`β x'` and `a β x` differ by a boundary. So the module of the cell attached along `x'` is again a
resolution of `R` (`TauCeti.exists_cycleCellCocycle_differential_eq_of_eq_smul_add`).

This is how a twisting cocycle on two generators whose entry is only known up to homology is
compared with Brown's cocycle. For the height function on the sphere `Sⁿ` the entry of the
Barraud–Cornea cocycle from the north to the south pole is the evaluation into loops of a
fundamental cycle of the trajectory space `Sⁿ⁻¹`, while Brown's cocycle of the sphere attaches its
top cell along the attaching cycle `TauCeti.sphereAttachingChain`.

## Main results

* `TauCeti.exists_cycleCellCocycle_differential_eq_of_eq_smul_add`: if the module of the cell
  attached along `x` satisfies the resolution criterion, every cycle of augmentation zero of the
  module of the cell attached along `a x + d y`, for a unit `a`, is a boundary.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3–4.
-/

public noncomputable section

namespace TauCeti

variable {B : Type*} [TopologicalSpace B] {b : B} {R : Type*} [CommRing R]

/-- **Brown's resolution criterion depends only on the class of the attaching cycle up to a
unit.** Suppose that right multiplication by the cycle `x` of augmentation zero is injective on
homology and that every cycle of augmentation zero is a right multiple of `x` by a cycle up to a
boundary, as for the attaching cycle of a sphere. Let `x' = a x + d y` be an `n`-cycle with `a` a
unit of `R`. Then every cycle of the free module of `TauCeti.cycleCellCocycle R n x'` whose
augmentation vanishes is a boundary: the cell attached along `x'` also gives a resolution of `R`. -/
theorem exists_cycleCellCocycle_differential_eq_of_eq_smul_add {x : loopChainAlgebra B b R}
    (hεx : loopChainAugmentation B b R x = 0)
    (hinj : ∀ β w : loopChainAlgebra B b R,
      cubicalChainDifferential (MooreLoopSpace B b) R β = 0 →
      cubicalChainDifferential (MooreLoopSpace B b) R w = β * x →
      ∃ γ, cubicalChainDifferential (MooreLoopSpace B b) R γ = β)
    (hsurj : ∀ α : loopChainAlgebra B b R,
      cubicalChainDifferential (MooreLoopSpace B b) R α = 0 →
      loopChainAugmentation B b R α = 0 → ∃ β w : loopChainAlgebra B b R,
        cubicalChainDifferential (MooreLoopSpace B b) R β = 0 ∧
        β * x + cubicalChainDifferential (MooreLoopSpace B b) R w = α)
    {a : R} (ha : IsUnit a) {y : loopChainAlgebra B b R} {n : ℕ} {x' : loopChainAlgebra B b R}
    (hx' : x' ∈ cubicalChainGrading (MooreLoopSpace B b) R (-(n : ℤ)))
    (hdx' : cubicalChainDifferential (MooreLoopSpace B b) R x' = 0)
    (hxy : x' = a • x + cubicalChainDifferential (MooreLoopSpace B b) R y)
    {u : Unit ⊕ Unit →₀ loopChainAlgebra B b R}
    (hu : rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
      (d := cubicalChainDifferential (MooreLoopSpace B b) R)
      (cycleCellCocycle R n x' hx' hdx').m u = 0)
    (hε : loopCellAugmentation B b R u = 0) :
    ∃ v, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
      (d := cubicalChainDifferential (MooreLoopSpace B b) R)
      (cycleCellCocycle R n x' hx' hdx').m v = u := by
  set d := cubicalChainDifferential (MooreLoopSpace B b) R
  obtain ⟨a, rfl⟩ := ha
  -- A cycle `β` times the boundary `d y` is a boundary `d c`.
  have hcyc {β : loopChainAlgebra B b R} (hβ : d β = 0) : ∃ c, d c = β * d y :=
    (loopChain_isDGAlgebra B b R).isDGLeftModule.smul_mem_range_of_map_eq_zero hβ
      (LinearMap.mem_range_self d y)
  -- `Algebra.mul_smul_comm` and `Algebra.smul_mul_assoc` hold for the module scalar action of the
  -- direct sum, which instance search does not identify with the algebra scalar action.
  have hmul (r : R) (p q : loopChainAlgebra B b R) : p * (r • q) = r • (p * q) :=
    Algebra.mul_smul_comm r p q
  have hsmul (r : R) (p q : loopChainAlgebra B b R) : (r • p) * q = r • (p * q) :=
    Algebra.smul_mul_assoc r p q
  have hinv (p : loopChainAlgebra B b R) : a⁻¹.val • a.val • p = p := inv_smul_smul a p
  refine exists_cycleCellCocycle_differential_eq_of_loopCellAugmentation_eq_zero hx' hdx'
    (by rw [hxy, map_add, map_smul, hεx, smul_zero, DGAlgAugmentation.map_d, add_zero])
    (fun β w hβ hw ↦ ?_) (fun α hα hεα ↦ ?_) hu hε
  · -- `β x' = a β x + d c`, so `β x` is the boundary of `a⁻¹ (w - c)`.
    obtain ⟨c, hc⟩ := hcyc hβ
    refine hinj β (a⁻¹.val • (w - c)) hβ ?_
    rw [map_smul, map_sub, hw, hc, ← mul_sub, hxy, add_sub_cancel_right, hmul, hinv]
  · -- `α = β x + d w = (a⁻¹ β) x' + d (w - a⁻¹ c)`.
    obtain ⟨β, w, hβ, hβw⟩ := hsurj α hα hεα
    obtain ⟨c, hc⟩ := hcyc hβ
    refine ⟨a⁻¹.val • β, w - a⁻¹.val • c, by
      rw [map_smul, hβ]; exact smul_zero (M := R) (A := loopChainAlgebra B b R) _, ?_⟩
    rw [map_sub, map_smul, hc, hxy, mul_add, hsmul, hsmul, hmul, hinv, ← hβw]
    abel

end TauCeti
