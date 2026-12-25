/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.RepresentationTheory.Smooth.UnitProOrder
import TauCeti.Algebra.Coalgebra.Comodule.Evaluation

/-!
# FG-continuous homomorphisms to the points of an affine group

Let `R` be a topological ring, `H` an `R`-bialgebra and `A` an `R`-algebra. A family of points
`g : S → (H →ₐ[R] A)` is continuous in the sense of Fargues and Scholze if the function
`s ↦ g s h` is FG-continuous (`TauCeti.FGContinuous`) for each `h : H`. Such a family acts
FG-continuously on the scalar extension `A ⊗[R] V` of every `H`-comodule `V`.

Now let `R` be a noetherian `I`-adic ring with `I` in the Jacobson radical, for example `ℤ_ℓ`, and
let `φ` be a homomorphism, continuous in this sense, from a group `P` with invertible pro-order in
`R` to the points `H →ₐ[R] A`. Then `P` acts smoothly on `A ⊗[R] V`. If `H` is a finitely generated
algebra, the action on the regular comodule `V = H` shows that `φ` has open kernel. This uses no
faithful representation of `H` on a finite free module, and no flatness.

Finite generation is needed. The infinite product of copies of `μ₂` over `ℤ_ℓ`, for `ℓ ≠ 2`, has the
profinite group `∏ ℤ/2` as a group of `ℤ_ℓ`-points, and the identity of this group is continuous.

## Main results

* `TauCeti.Comodule.fgContinuous_endOfPoint`: a continuous family of points acts FG-continuously on
  the scalar extension of a comodule.
* `TauCeti.Comodule.isSmooth_pointsRepresentation_comp`: a continuous homomorphism from a group with
  invertible pro-order to the points of `H` acts smoothly on the scalar extension of a comodule.
* `MonoidHom.isOpen_ker_of_forall_fgContinuous`: if `H` is of finite type, such a homomorphism has
  open kernel.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

open Coalgebra TauCeti TauCeti.Comodule WithConv
open scoped TensorProduct

namespace TauCeti.Comodule

section Family

variable {R S H V A : Type*} [CommSemiring R] [TopologicalSpace R] [TopologicalSpace S]
  [Semiring H] [Algebra R H] [AddCommMonoid V] [Module R V] [CommSemiring A] [Algebra R A]
  {g : S → H →ₐ[R] A}

/-- The values of a regular one-cochain at a continuous family of points depend FG-continuously on
the point. -/
theorem fgContinuous_pointCochain (hg : ∀ h, FGContinuous R fun s ↦ g s h) (b : V ⊗[R] H) :
    FGContinuous R fun s ↦ pointCochain V (g s) b := by
  induction b using TensorProduct.inductionOn with
  | tmul v h => simpa using (hg h).map ((TensorProduct.mk R A V).flip v)
  | add b₁ b₂ h₁ h₂ => simpa using h₁.add h₂

/-- A continuous family of points acts FG-continuously on the scalar extension of a comodule. -/
theorem fgContinuous_endOfPoint [Coalgebra R H] [Comodule R H V]
    (hg : ∀ h, FGContinuous R fun s ↦ g s h) (z : A ⊗[R] V) :
    FGContinuous R fun s ↦ endOfPoint V (g s) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    have h (s : S) : endOfPoint V (g s) (a ⊗ₜ v) = Algebra.lsmul R R (A ⊗[R] V) a
        (pointCochain V (g s) (coact v)) := by
      rw [endOfPoint_tmul, pointCochain_apply, Algebra.lsmul_coe]
    simpa only [h] using (fgContinuous_pointCochain hg (coact v)).map
      (Algebra.lsmul R R (A ⊗[R] V) a)
  | add z₁ z₂ h₁ h₂ => simpa using h₁.add h₂

end Family

variable {R P H V A : Type*} [CommRing R] [TopologicalSpace R] [IsNoetherianRing R] [Group P]
  [TopologicalSpace P] [Semiring H] [Bialgebra R H] [AddCommGroup V]
  [Module R V] [Comodule R H V] [CommRing A] [Algebra R A] {I : Ideal R}

/-- Let `R` be a noetherian `I`-adic ring with `I` in the Jacobson radical, let `H` be an
`R`-bialgebra, and let `P` be a group whose pro-order is invertible in `R`. A homomorphism `φ` from
`P` to the `A`-points of `H` such that `x ↦ φ x h` is FG-continuous for each `h : H` acts smoothly
on the scalar extension to `A` of every `H`-comodule. -/
theorem isSmooth_pointsRepresentation_comp (hI : IsAdic I) (hIj : I ≤ Ring.jacobson R)
    (hP : HasUnitProOrder R P) {φ : P →* WithConv (H →ₐ[R] A)}
    (hφ : ∀ h, FGContinuous R fun x ↦ (φ x).ofConv h) :
    Representation.IsSmooth ((pointsRepresentation V).comp φ : Representation A P (A ⊗[R] V)) :=
  Representation.isSmooth_of_forall_fgContinuous hI hIj hP fun z ↦ by
    simpa using fgContinuous_endOfPoint hφ z

end TauCeti.Comodule

namespace MonoidHom

variable {R P H A : Type*} [CommRing R] [TopologicalSpace R] [IsNoetherianRing R] [Group P]
  [TopologicalSpace P] [Ring H] [Bialgebra R H] [Algebra.FiniteType R H] [CommRing A]
  [Algebra R A] {I : Ideal R}
  {φ : P →* WithConv (H →ₐ[R] A)}

/-- Let `R` be a noetherian `I`-adic ring with `I` in the Jacobson radical, let `H` be an
`R`-bialgebra of finite type, and let `P` be a group whose pro-order is invertible in `R`. A
homomorphism `φ` from `P` to the `A`-points of `H` has open kernel if `x ↦ φ x h` is FG-continuous
for each `h : H`. -/
theorem isOpen_ker_of_forall_fgContinuous (hI : IsAdic I) (hIj : I ≤ Ring.jacobson R)
    (hP : HasUnitProOrder R P) (hφ : ∀ h, FGContinuous R fun x ↦ (φ x).ofConv h) :
    IsOpen (φ.ker : Set P) := by
  let ρ : Representation A P (A ⊗[R] H) := (pointsRepresentation H).comp φ
  have : ρ.IsSmooth := isSmooth_pointsRepresentation_comp hI hIj hP hφ
  -- An element that fixes `1 ⊗ h` in the regular representation takes the value `ε h` at `h`.
  have hρ (x : P) (h : H) (hx : ρ x (1 ⊗ₜ h) = 1 ⊗ₜ h) :
      (φ x).ofConv h = algebraMap R A (counit h) := by
    have hx' : endOfPoint H (φ x).ofConv (1 ⊗ₜ h) = 1 ⊗ₜ h := by
      simpa [ρ] using hx
    conv_lhs => rw [← matrixCoefficient_counit_self (R := R) h, ← baseChange_endOfPoint_one_tmul,
      hx']
    simp [Algebra.smul_def]
  -- So the kernel is the common stabilizer of `1 ⊗ h`, for `h` in a finite set of generators.
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := H)
  have hker : (φ.ker : Set P) = ⋂ h ∈ s, (ρ.stabilizer (1 ⊗ₜ h) : Set P) := by
    ext x
    simp only [Set.mem_iInter, SetLike.mem_coe, Representation.mem_stabilizer]
    refine ⟨fun hx h _ ↦ by simp [ρ, MonoidHom.mem_ker.1 hx], fun hx ↦ ?_⟩
    exact MonoidHom.mem_ker.2 (ofConv_injective (AlgHom.ext_of_adjoin_eq_top hs fun h hh ↦ by
      simp [hρ x h (hx h hh)]))
  rw [hker]
  exact isOpen_biInter_finset fun h _ ↦ Representation.IsSmooth.isOpen_stabilizer _

end MonoidHom
