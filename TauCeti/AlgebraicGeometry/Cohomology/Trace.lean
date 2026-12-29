/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Trace

/-!
# The trace on cohomology along a finite locally free morphism

Let `π : X ⟶ Y` be a finite locally free morphism of schemes (finite, flat and locally of finite
presentation), for instance a finite étale cover, and let `M` be a quasi-coherent `𝒪_Y`-module.
This file constructs the trace on cohomology

`π.cohomologyTrace M n : Hⁿ(X, π^* M) →+ Hⁿ(Y, M)`.

As `π` is affine and `π^* M` is quasi-coherent, the higher direct images of `π^* M` vanish and
`Hⁿ(X, π^* M) ≅ Hⁿ(Y, π_* π^* M)`
(`AlgebraicGeometry.Scheme.Hom.cohomologyPushforwardIsoOfIsAffineHom`). The trace is this
identification followed by the map induced by the trace with coefficients
`π_* π^* M ⟶ M` (`AlgebraicGeometry.Scheme.Hom.pushforwardPullbackTrace`), which over an affine
open `V` sends `b • π^* m` to `Tr(b) • m`. No hypothesis on the degree of `π` is needed: the trace
is defined even when that degree is zero in the residue fields, as for a Galois cover whose group
order is not invertible.

The trace is natural in `M`, semilinear for the action of global functions along `π`, and linear
over the base ring when `π` is a morphism over `Spec R`. For a finite étale `π`, applied to the
Serre-dual coefficient `F^∨ ⊗ ω`, its dual is the map under finite étale pullback on the coherent
homology of Calegari–Geraghty; that dualization is not treated here.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.cohomologyTrace`: the trace `Hⁿ(X, π^* M) →+ Hⁿ(Y, M)`;
* `AlgebraicGeometry.Scheme.Hom.cohomologyTrace_cohomologyMap`: naturality in `M`;
* `AlgebraicGeometry.Scheme.Hom.cohomologyTrace_smul`: semilinearity over global functions;
* `AlgebraicGeometry.Scheme.Hom.cohomologyTraceBaseLinear`: the trace as an `R`-linear map for a
  morphism over `Spec R`.

## References

* [F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018)], Section 7.2, pp. 395–396.
* [The Stacks Project, Section 49.3 (0BVH)], the trace of a finite locally free morphism.
-/

public section

open CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]

/-- **The trace `Hⁿ(X, π^* M) →+ Hⁿ(Y, M)` along a finite locally free morphism `π`**, for a
quasi-coherent `𝒪_Y`-module `M`: the identification `Hⁿ(X, π^* M) ≅ Hⁿ(Y, π_* π^* M)` for the affine
morphism `π`, followed by the map induced by the trace `π_* π^* M ⟶ M`. -/
def cohomologyTrace (M : Y.Modules) [M.IsQuasicoherent] (n : ℕ) :
    Cohomology ((Scheme.Modules.pullback π).obj M) n →+ Cohomology M n :=
  (cohomologyMap (π.pushforwardPullbackTrace M) n).comp
    (π.cohomologyPushforwardIsoOfIsAffineHom ((Scheme.Modules.pullback π).obj M) n
      ).addCommGroupIsoToAddEquiv.symm.toAddMonoidHom

/-- The trace on cohomology is the inverse of the affine comparison followed by the map induced
by the trace with coefficients. -/
lemma cohomologyTrace_apply (M : Y.Modules) [M.IsQuasicoherent] (n : ℕ)
    (x : Cohomology ((Scheme.Modules.pullback π).obj M) n) :
    π.cohomologyTrace M n x = cohomologyMap (π.pushforwardPullbackTrace M) n
      ((π.cohomologyPushforwardIsoOfIsAffineHom ((Scheme.Modules.pullback π).obj M) n).inv x) :=
  (rfl)

/-- **Naturality of the trace.** For a morphism `φ : M ⟶ N` of quasi-coherent modules, the trace
commutes with the maps induced by `π^* φ` and `φ`. -/
theorem cohomologyTrace_cohomologyMap {M N : Y.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (φ : M ⟶ N) (n : ℕ) (x : Cohomology ((Scheme.Modules.pullback π).obj M) n) :
    π.cohomologyTrace N n (cohomologyMap ((Scheme.Modules.pullback π).map φ) n x) =
      cohomologyMap φ n (π.cohomologyTrace M n x) := by
  set eM := π.cohomologyPushforwardIsoOfIsAffineHom ((Scheme.Modules.pullback π).obj M) n
  set eN := π.cohomologyPushforwardIsoOfIsAffineHom ((Scheme.Modules.pullback π).obj N) n
  -- The affine comparison is natural, so its inverse is natural.
  have h := ConcreteCategory.congr_hom
    (π.cohomologyPushforwardIsoOfIsAffineHom_naturality ((Scheme.Modules.pullback π).map φ) n)
    (eM.inv x)
  have h₀ : eN.hom ((cohomologyFunctor Y n).map ((Scheme.Modules.pushforward π).map
      ((Scheme.Modules.pullback π).map φ)) (eM.inv x)) =
      (cohomologyFunctor X n).map ((Scheme.Modules.pullback π).map φ) (eM.hom (eM.inv x)) := by
    -- The composites are formed in `AddCommGrpCat` over objects of `SheafOfModules`, which
    -- `rw` does not identify with `X.Modules`, so the evaluation lemma is applied with `erw`.
    dsimp only [Functor.comp_map] at h
    erw [AddCommGrpCat.comp_apply] at h
    exact h
  have h₁ : eN.hom (cohomologyMap ((Scheme.Modules.pushforward π).map
      ((Scheme.Modules.pullback π).map φ)) n (eM.inv x)) =
      cohomologyMap ((Scheme.Modules.pullback π).map φ) n (eM.hom (eM.inv x)) := by
    rw [cohomologyFunctor_map, cohomologyFunctor_map] at h₀
    exact h₀
  rw [Iso.inv_hom_id_apply] at h₁
  have h₂ : eN.inv (cohomologyMap ((Scheme.Modules.pullback π).map φ) n x) =
      cohomologyMap ((Scheme.Modules.pushforward π).map ((Scheme.Modules.pullback π).map φ)) n
        (eM.inv x) := by
    rw [← h₁, Iso.hom_inv_id_apply]
  rw [cohomologyTrace_apply, cohomologyTrace_apply, h₂]
  simp only [← coe_cohomologyMapLinear, ← LinearMap.comp_apply, ← cohomologyMapLinear_comp,
    π.pushforward_map_pullback_map_comp_pushforwardPullbackTrace]
  rfl

/-- The trace on cohomology is semilinear for the action of global functions along
`π^♯ : Γ(Y, 𝒪_Y) ⟶ Γ(X, 𝒪_X)`: `Tr(π^♯ r • x) = r • Tr(x)`. -/
theorem cohomologyTrace_smul (M : Y.Modules) [M.IsQuasicoherent] (n : ℕ) (r : Γ(Y, ⊤))
    (x : Cohomology ((Scheme.Modules.pullback π).obj M) n) :
    π.cohomologyTrace M n (π.appTop r • x) = r • π.cohomologyTrace M n x := by
  let e := π.cohomologyPushforwardIsoOfIsAffineHom ((Scheme.Modules.pullback π).obj M) n
  have he : e.inv (π.appTop r • x) = r • e.inv x := by
    apply e.addCommGroupIsoToAddEquiv.injective
    -- The additive equivalence of `e` evaluates as `e.hom`.
    change e.hom (e.inv (π.appTop r • x)) = e.hom (r • e.inv x)
    rw [π.cohomologyPushforwardIsoOfIsAffineHom_hom_smul, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply,
      ConcreteCategory.id_apply]
  rw [cohomologyTrace_apply, cohomologyTrace_apply, he, ← coe_cohomologyMapLinear,
    LinearMap.map_smul]

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [π.IsOver (Spec (.of R))]

/-- For a finite locally free morphism `π` over `Spec R`, the trace on cohomology as an `R`-linear
map `Hⁿ(X, π^* M) →ₗ[R] Hⁿ(Y, M)`. -/
def cohomologyTraceBaseLinear (M : Y.Modules) [M.IsQuasicoherent] (n : ℕ) :
    Cohomology ((Scheme.Modules.pullback π).obj M) n →ₗ[R] Cohomology M n where
  toFun := π.cohomologyTrace M n
  map_add' := map_add _
  map_smul' r x := by
    rw [base_smul_cohomology, base_smul_cohomology, RingHom.id_apply,
      ← π.cohomologyTrace_smul M n (baseRingToGlobalSections R Y r),
      appTop_baseRingToGlobalSections]

/-- The underlying map of `cohomologyTraceBaseLinear` is the trace on cohomology. -/
@[simp]
lemma cohomologyTraceBaseLinear_apply (M : Y.Modules) [M.IsQuasicoherent] (n : ℕ)
    (x : Cohomology ((Scheme.Modules.pullback π).obj M) n) :
    π.cohomologyTraceBaseLinear R M n x = π.cohomologyTrace M n x :=
  (rfl)

end AlgebraicGeometry.Scheme.Hom
