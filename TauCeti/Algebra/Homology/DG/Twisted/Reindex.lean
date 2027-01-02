/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Functor
public import TauCeti.Algebra.Homology.DG.Twisted.Shift
import TauCeti.Algebra.Homology.DG.Twisted.Invertible

/-!
# Reindexing and regrading the generators of a twisted complex

Let `mP` and `mQ` be twisting cocycles on finite sets `P` and `Q` of generators over a differential
graded algebra, and let `e : P ≃ Q` be a bijection carrying the entries of `mP` to those of `mQ`.
If `e` carries the grading of `P` to that of `Q` moved by a constant `c`, that is
`ind x = indQ (e x) + c`, then the twisted complexes differ by a shift,

`M ⊗ ⟨P⟩ ≅ (M ⊗ ⟨Q⟩)[c]`, `α ⊗ x ↦ ± α ⊗ e x`,

naturally in the differential graded right module `M`
(`TauCeti.TwistingCocycle.twistedCochainComplexFunctorReindexIso`). This combines the relabelling
`TauCeti.TwistingCocycle.twistedCochainComplexIsoOfEquiv` of the generators by a bijection
preserving the grading and the isomorphism
`TauCeti.TwistingCocycle.twistedCochainComplexRegradeIso` for a grading moved by a constant; the
sign `(-1)^(c k)` in degree `k` is that of the second.

The situation arises when one set of generators carries two natural gradings. In the comparison of
Floer theory with Morse theory the contractible orbits of a small Hamiltonian are the critical
points of a Morse function on a symplectic manifold of dimension `2n`, and the Conley–Zehnder index
of an orbit is the Morse index of the critical point minus `n`.

## Main definitions

* `TauCeti.TwistingCocycle.twistedCochainComplexReindexIso`: the isomorphism
  `M ⊗ ⟨P⟩ ≅ (M ⊗ ⟨Q⟩)[c]` for a module `M`.
* `TauCeti.TwistingCocycle.twistedCochainComplexFunctorReindexIso`: the same, as a natural
  isomorphism of functors of `M`.

## Main results

* `TauCeti.TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_hom_f_apply`:
  the isomorphism relabels the coefficients, up to the sign `(-1)^(c k)` in degree `k`.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {P Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}

namespace TwistingCocycle

variable (e : P ≃ Q) (c : ℤ) (hind : ∀ x, ind x = indQ (e x) + c)
  (hm : ∀ x y, mQ.m (e x) (e y) = mP.m x y)

/-- **Reindexing and regrading the generators of a twisted complex.** If the bijection `e : P ≃ Q`
carries the entries of `mP` to those of `mQ`, and the grading of `P` to that of `Q` moved by the
constant `c`, the twisted complex of `mP` is that of `mQ` shifted by `c`, through
`α ⊗ x ↦ (-1)^(c k) α ⊗ e x` in degree `k`. -/
noncomputable def twistedCochainComplexReindexIso (M : DGRightModuleCat.{uR, uA, uM} h) :
    mP.twistedCochainComplex M.differential M.isDGRightModule ≅
      (mQ.twistedCochainComplex M.differential M.isDGRightModule)⟦c⟧ :=
  letI := Classical.decEq P
  letI := Classical.decEq Q
  twistedCochainComplexIsoOfEquiv (mQ := mQ.regrade c fun _ ↦ rfl) e (fun x ↦ (hind x).symm)
      (fun x y ↦ by rw [regrade_m, hm]) M.isDGRightModule ≪≫
    mQ.twistedCochainComplexRegradeIso M c fun _ ↦ rfl

/-- The reindexing isomorphism relabels the coefficients: in degree `k`, a family `g` on `P` is sent
to the family `(-1)^(c k) g ∘ e⁻¹` on `Q`. -/
theorem twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_hom_f_apply
    (M : DGRightModuleCat.{uR, uA, uM} h) (k : ℤ)
    (g : (mP.twistedCochainComplex M.differential M.isDGRightModule).X k) :
    (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting M.isDGRightModule (k + c)
        (((twistedCochainComplexReindexIso e c hind hm M).hom.f k).hom g) : Q → M) =
      (c * k).negOnePow • ((twistedCochainComplexXEquiv mP.mem_graded mP.twisting M.isDGRightModule
        k g : P → M) ∘ e.symm) := by
  classical
  rw [twistedCochainComplexReindexIso, Iso.trans_hom, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_hom_f_apply]
  congr 1
  convert twistedCochainComplexXEquiv_twistedCochainComplexIsoOfEquiv_hom_f_apply
    (mQ := mQ.regrade c fun _ ↦ rfl) e (fun x ↦ (hind x).symm)
    (fun x y ↦ by rw [regrade_m, hm]) M.isDGRightModule k g

/-- The inverse of the reindexing isomorphism relabels the coefficients back: in degree `k`, a
family `g` on `Q` is sent to the family `(-1)^(c k) g ∘ e` on `P`. -/
theorem twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_inv_f_apply
    (M : DGRightModuleCat.{uR, uA, uM} h) (k : ℤ)
    (g : ((mQ.twistedCochainComplex M.differential M.isDGRightModule)⟦c⟧).X k) :
    (twistedCochainComplexXEquiv mP.mem_graded mP.twisting M.isDGRightModule k
        (((twistedCochainComplexReindexIso e c hind hm M).inv.f k).hom g) : P → M) =
      (c * k).negOnePow • ((twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting M.isDGRightModule
        (k + c) g : Q → M) ∘ e) := by
  have hg := twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_hom_f_apply e c hind hm M k
    (((twistedCochainComplexReindexIso e c hind hm M).inv.f k).hom g)
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] at hg
  rw [hg]
  ext x
  simp [smul_smul]

/-- **The reindexing isomorphisms are natural in the module.** -/
@[reassoc]
theorem twistedCochainComplexReindexIso_hom_naturality {M N : DGRightModuleCat.{uR, uA, uM} h}
    (f : M ⟶ N) :
    mP.twistedCochainComplexMap M.isDGRightModule N.isDGRightModule f ≫
        (twistedCochainComplexReindexIso e c hind hm N).hom =
      (twistedCochainComplexReindexIso e c hind hm M).hom ≫
        (mQ.twistedCochainComplexMap M.isDGRightModule N.isDGRightModule f)⟦c⟧' := by
  refine mQ.twistedCochainComplex_shift_hom_ext N c fun k g ↦ funext fun y ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    CochainComplex.shiftFunctor_map_f']
  rw [twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_hom_f_apply,
    twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply_apply,
    twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_hom_f_apply]
  simp [Units.smul_def]

/-- **The reindexing isomorphisms as an isomorphism of functors**: if `e : P ≃ Q` carries the
entries of `mP` to those of `mQ`, and the grading of `P` to that of `Q` moved by `c`, then
`M ↦ M ⊗ ⟨P⟩` is `M ↦ (M ⊗ ⟨Q⟩)[c]`. -/
noncomputable def twistedCochainComplexFunctorReindexIso :
    mP.twistedCochainComplexFunctor.{uR, uA, uM} h ≅
      mQ.twistedCochainComplexFunctor h ⋙ shiftFunctor _ c :=
  NatIso.ofComponents (twistedCochainComplexReindexIso e c hind hm) fun f ↦
    twistedCochainComplexReindexIso_hom_naturality e c hind hm f

/-- The component of `twistedCochainComplexFunctorReindexIso` at `M` is
`twistedCochainComplexReindexIso`. -/
@[simp]
theorem twistedCochainComplexFunctorReindexIso_app (M : DGRightModuleCat.{uR, uA, uM} h) :
    (twistedCochainComplexFunctorReindexIso e c hind hm).app M =
      twistedCochainComplexReindexIso e c hind hm M :=
  (rfl)

end TwistingCocycle

end TauCeti
