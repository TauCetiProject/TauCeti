/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Functor
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.TopColumn
public import TauCeti.Algebra.Homology.ModuleCat.Shift.Sequence

/-!
# The component at a generator of top index under a shifted cochain map

Let `f : A → B` be a morphism of DG algebras, `ℳ` a DG right module over `B`, `m` a twisting
cocycle over `B` on a finite set `P` of generators and `m'` one over `A` on a finite set `Q`. Let
`Φ : ℳ ⊗ ⟨P⟩ ⟶ (f^* ℳ ⊗ ⟨Q⟩)⟦e⟧` be a cochain map whose component at a generator `y` of top index
of `Q` reads only the coefficient of one generator `x` of top index of `P`: it is `s α_x · z`, for a
sign `s` and a cycle `z` of `B`. Then the map that `Φ` induces in cohomology multiplies the
component at the generator of top index (`TauCeti.TwistingCocycle.topComponentCohomology`) by the
class of `z`, up to the sign `s`
(`TauCeti.TwistingCocycle.restrictScalarsCohomologyEquiv_topComponentCohomology_shiftMap`).

The Umkehr maps of DG Morse complexes have this form, with `y` and `x` the maxima: they are
conjugates of cochain pullbacks by dualities which shift the degree, and only the entry of the
pullback between the maxima contributes. This holds for closed manifolds and for sublevels
relative to their boundaries, whose complexes are twisted complexes on different sets of
generators.
-/

public section

open CategoryTheory MulOpposite HomologicalComplex

universe uR uA uB uM uP

namespace TauCeti.TwistingCocycle

variable {R : Type uR} [CommRing R]
  {A : Type uA} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}
  {hA : IsDGAlgebra 𝒜 dA}
  {B : Type uB} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {dB : B →ₗ[R] B}
  {hB : IsDGAlgebra ℬ dB}
  {P Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]

/-- **The component at a generator of top index under a shifted cochain map.** Let `f : A → B` be a
morphism of DG algebras, `ℳ` a DG right module over `B`, and
`Φ : ℳ ⊗ ⟨P⟩ ⟶ (f^* ℳ ⊗ ⟨Q⟩)⟦e⟧` a cochain map of twisted complexes. Suppose that in degree `k` the
coefficient of `Φ a` at a generator `y` of top index is `s a_x · z`, for a generator `x` of top
index, a sign `s` and a cycle `z` of `B`. Then the map of `Φ` in cohomology, from degree `k` to
degree `k' = e + k`, multiplies the component at the generator of top index by the class of `z`, up
to the sign `s`, when the cohomology of `f^* ℳ` is read as that of `ℳ`. -/
theorem restrictScalarsCohomologyEquiv_topComponentCohomology_shiftMap
    (f : DGAlgHom hA hB) (ℳ : DGRightModuleCat.{uR, uB, uM} hB)
    (m : TwistingCocycle ℬ dB P ind) (m' : TwistingCocycle 𝒜 dA Q indQ) {q q' : ℤ}
    (hq : ∀ x, ind x ≤ q + 1) (hq' : ∀ y, indQ y ≤ q' + 1)
    (x : {x // ind x = q + 1}) (y : {y // indQ y = q' + 1}) {e k k' : ℤ} (hk : e + k = k')
    (Φ : m.twistedCochainComplex ℳ.differential ℳ.isDGRightModule ⟶
      (m'.twistedCochainComplex ((DGRightModuleCat.restrictScalars f).obj ℳ).differential
        ((DGRightModuleCat.restrictScalars f).obj ℳ).isDGRightModule)⟦e⟧)
    (s : ℤˣ) (z : hB.cycles)
    (hΦ : ∀ a : (m.twistedCochainComplex ℳ.differential ℳ.isDGRightModule).X k,
      DGRightModuleCat.restrictScalarsEquiv f ℳ
          ((twistedCochainComplexXEquiv m'.mem_graded m'.twisting
            ((DGRightModuleCat.restrictScalars f).obj ℳ).isDGRightModule (k + e)
              ((Φ.f k).hom a) : Q → (DGRightModuleCat.restrictScalars f).obj ℳ) y) =
        s • op (z : B) •
          (twistedCochainComplexXEquiv m.mem_graded m.twisting ℳ.isDGRightModule k a : P → ℳ) x)
    (α : (m.twistedCochainComplex ℳ.differential ℳ.isDGRightModule).homology k) :
    DGRightModuleCat.restrictScalarsCohomologyEquiv f ℳ
        (m'.topComponentCohomology _ ((DGRightModuleCat.restrictScalars f).obj ℳ).isDGRightModule
          hq' y k' (((homologyFunctor _ _ 0).shiftMap Φ k k' hk).hom α)) =
      s • (ℳ.isDGRightModule.cohomologyAction (Ideal.Quotient.mk hB.boundaries.asIdeal z)).unop
        (m.topComponentCohomology _ ℳ.isDGRightModule hq x k α) := by
  -- Represent `α` by a cycle `a`; `Φ` sends its class to the class of its image.
  obtain ⟨a, ha, rfl⟩ := exists_homologyπ_moduleCatCyclesMk_eq _ (k + 1) (by simp) α
  rw [CochainComplex.shiftMap_homologyπ_moduleCatCyclesMk _ k k' hk a ha _ rfl
    (CochainComplex.d_shiftFunctorObjXIso_hom_apply_eq_zero hk (by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.Hom.comm,
        ModuleCat.hom_comp, LinearMap.comp_apply, ha, map_zero])),
    topComponentCohomology_homologyπ, topComponentCohomology_homologyπ,
    DGRightModuleCat.restrictScalarsCohomologyEquiv_mk,
    IsDGRightModule.cohomologyAction_mk_quotientMk, IsDGRightModule.units_smul_quotientMk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  -- The identification of the terms of the shifted complex is `XIsoOfEq`, which does not change the
  -- family; `dsimp only` removes the cycle proofs that depend on it. The lemma is given as a term,
  -- because `(K⟦e⟧).X k` is `K.X (k + e)` only by definition, which `rw` does not unfold.
  unfold CochainComplex.shiftFunctorObjXIso
  dsimp only
  refine (congrArg (fun F : Q → (DGRightModuleCat.restrictScalars f).obj ℳ ↦
    DGRightModuleCat.restrictScalarsEquiv f ℳ (F y))
      (twistedCochainComplexXEquiv_XIsoOfEq_hom_apply _ _ _ _ _)).trans ((hΦ a).trans ?_)
  -- The action on cycles is the action on their underlying elements.
  simp only [Submodule.coe_smul, IsDGAlgebra.cycles_op_smul_def]

end TauCeti.TwistingCocycle
