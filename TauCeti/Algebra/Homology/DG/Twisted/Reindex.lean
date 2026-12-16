/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Complex

/-!
# Relabelling the generators of a twisting cocycle

Let `m` be a twisting cocycle on a finite set `P'` of generators graded by `ind'`, with values in a
differential graded algebra `(A, d)`, and let `e : P ≃ P'` be a bijection with
`ind' (e x) = ind x`. The matrix `(x, y) ↦ m (e x) (e y)` is a twisting cocycle on `P` graded by
`ind` (`TauCeti.TwistingCocycle.reindex`): its degrees and one-sidedness only see the indices, which
`e` preserves, and its twisting equation is that of `m`, with the sum over the intermediate
generators of `P'` read on `P` through `e`.

For a differential graded right module `(ℳ, dM)`, precomposition with `e` identifies the twisted
complex `ℳ ⊗ ⟨P'⟩` of `m` with the twisted complex `ℳ ⊗ ⟨P⟩` of the relabelled cocycle
(`TauCeti.TwistingCocycle.twistedCochainComplexReindexIso`): a family `g : P' → ℳ` of total degree
`n` is sent to `g ∘ e`. This is the relabelling used when two sets of generators are equal as sets
but not as types, such as the critical points of `f` and of `-f`.

## Main definitions

* `TauCeti.TwistingCocycle.reindex`: a twisting cocycle relabelled along a bijection of generators
  that preserves the grading.
* `TauCeti.TwistingCocycle.twistedCochainComplexReindexIso`: the isomorphism of twisted complexes
  given by precomposition with the bijection.

## Main results

* `TauCeti.TwistingCocycle.reindex_m`: the entries of the relabelled cocycle.
* `TauCeti.TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_hom_f`:
  the isomorphism is precomposition with the bijection.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

universe uR uA uM uP

namespace TwistingCocycle

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} {d : A →ₗ[R] A}
  {P P' : Type uP} [Fintype P] [Fintype P'] {ind : P → ℤ} {ind' : P' → ℤ}

/-- **Relabelling a twisting cocycle along a bijection of generators.** For a twisting cocycle `m`
on `P'` graded by `ind'` and a bijection `e : P ≃ P'` with `ind' (e x) = ind x`, the entries
`m (e x) (e y)` form a twisting cocycle on `P` graded by `ind`. -/
def reindex (m : TwistingCocycle 𝒜 d P' ind') (e : P ≃ P')
    (hind : ∀ x, ind' (e x) = ind x) :
    TwistingCocycle 𝒜 d P ind where
  m x y := m.m (e x) (e y)
  mem_graded x y := by
    simpa only [hind] using m.mem_graded (e x) (e y)
  twisting x y := by
    rw [m.twisting (e x) (e y), ← e.sum_comp]
    simp only [hind]
  one_sided x y hxy := m.one_sided (e x) (e y) (by rwa [hind, hind])

/-- The entry of the relabelled cocycle at `(x, y)` is the entry of `m` at `(e x, e y)`. -/
@[simp]
theorem reindex_m (m : TwistingCocycle 𝒜 d P' ind') (e : P ≃ P') (hind : ∀ x, ind' (e x) = ind x)
    (x y : P) : (m.reindex e hind).m x y = m.m (e x) (e y) :=
  (rfl)

variable [GradedAlgebra 𝒜] {h : IsDGAlgebra 𝒜 d}
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [SMulCommClass R Aᵐᵒᵖ M] {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ] {dM : M →ₗ[R] M}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  (m : TwistingCocycle 𝒜 d P' ind') (e : P ≃ P') (hind : ∀ x, ind' (e x) = ind x)
  (hM : IsDGRightModule h ℳ dM)

omit [Fintype P] [Fintype P'] [DirectSum.Decomposition ℳ] in
include hind in
/-- Precomposition with `e` carries the families of total degree `n` on `P'` to those on `P`. -/
theorem map_twistedTotalGrading_funCongrLeft (n : ℤ) :
    (twistedTotalGrading ℳ ind' n).map (LinearEquiv.funCongrLeft R M e : (P' → M) →ₗ[R] (P → M)) =
      twistedTotalGrading ℳ ind n := by
  ext g
  rw [Submodule.mem_map_equiv, mem_twistedTotalGrading_iff, mem_twistedTotalGrading_iff]
  constructor
  · intro hg x
    simpa only [hind, LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply, LinearEquiv.coe_toLinearMap, Equiv.symm_apply_apply] using hg (e x)
  · intro hg x'
    obtain ⟨x, rfl⟩ := e.surjective x'
    simpa only [hind, LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply, LinearEquiv.coe_toLinearMap, Equiv.symm_apply_apply] using hg x

omit [GradedAlgebra 𝒜] [IsScalarTower R Aᵐᵒᵖ M]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] in
/-- Precomposition with `e` carries the twisted differential of `m` to that of its relabelling. -/
theorem twistedDifferential_reindex_comp (g : P' → M) :
    twistedDifferential (m.reindex e hind).m ℳ dM (g ∘ e) = twistedDifferential m.m ℳ dM g ∘ e := by
  funext y
  rw [Function.comp_apply, twistedDifferential_apply, twistedDifferential_apply, ← e.sum_comp]
  simp only [reindex_m, Function.comp_apply]

/-- The degree-`n` part of `twistedCochainComplexReindexIso`. -/
def twistedCochainComplexReindexXEquiv (n : ℤ) :
    (m.twistedCochainComplex dM hM).X n ≃ₗ[R]
      ((m.reindex e hind).twistedCochainComplex dM hM).X n :=
  (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n).trans <|
    ((LinearEquiv.funCongrLeft R M e).ofSubmodules _ _
      (map_twistedTotalGrading_funCongrLeft e hind n)).trans
      (twistedCochainComplexXEquiv (m.reindex e hind).mem_graded (m.reindex e hind).twisting hM
        n).symm

/-- The degree-`n` part of `twistedCochainComplexReindexIso` is precomposition with `e`. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexReindexXEquiv (n : ℤ)
    (g : (m.twistedCochainComplex dM hM).X n) :
    (twistedCochainComplexXEquiv (m.reindex e hind).mem_graded (m.reindex e hind).twisting hM n
        (m.twistedCochainComplexReindexXEquiv e hind hM n g) : P → M) =
      (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n g : P' → M) ∘ e := by
  funext x
  simp [twistedCochainComplexReindexXEquiv, LinearEquiv.funCongrLeft_apply]

/-- **Relabelling the generators of a twisted complex.** For a bijection `e : P ≃ P'` preserving
the grading, the twisted complex `ℳ ⊗ ⟨P'⟩` of a twisting cocycle `m` on `P'` is isomorphic to the
twisted complex `ℳ ⊗ ⟨P⟩` of its relabelling `m.reindex e hind`, through precomposition with
`e`. -/
def twistedCochainComplexReindexIso :
    m.twistedCochainComplex dM hM ≅ (m.reindex e hind).twistedCochainComplex dM hM :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (m.twistedCochainComplexReindexXEquiv e hind hM n).toModuleIso) fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      ext g
      apply (twistedCochainComplexXEquiv (m.reindex e hind).mem_graded (m.reindex e hind).twisting
        hM (i + 1)).injective
      apply Subtype.ext
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
      rw [twistedCochainComplexXEquiv_twistedCochainComplexReindexXEquiv,
        twistedCochainComplexXEquiv_d, twistedCochainComplexXEquiv_d,
        twistedCochainComplexXEquiv_twistedCochainComplexReindexXEquiv,
        twistedDifferential_reindex_comp]

/-- The isomorphism of twisted complexes sends a family `g` on `P'` to `g ∘ e`. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_hom_f (n : ℤ)
    (g : (m.twistedCochainComplex dM hM).X n) :
    (twistedCochainComplexXEquiv (m.reindex e hind).mem_graded (m.reindex e hind).twisting hM n
        (((m.twistedCochainComplexReindexIso e hind hM).hom.f n).hom g) : P → M) =
      (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n g : P' → M) ∘ e := by
  simp only [twistedCochainComplexReindexIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
  exact twistedCochainComplexXEquiv_twistedCochainComplexReindexXEquiv m e hind hM n g

/-- The inverse isomorphism of twisted complexes sends a family `g` on `P` to `g ∘ e.symm`. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_inv_f (n : ℤ)
    (g : ((m.reindex e hind).twistedCochainComplex dM hM).X n) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n
        (((m.twistedCochainComplexReindexIso e hind hM).inv.f n).hom g) : P' → M) =
      (twistedCochainComplexXEquiv (m.reindex e hind).mem_graded (m.reindex e hind).twisting hM n
        g : P → M) ∘ e.symm := by
  have hg := m.twistedCochainComplexXEquiv_twistedCochainComplexReindexIso_hom_f e hind hM n
    (((m.twistedCochainComplexReindexIso e hind hM).inv.f n).hom g)
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] at hg
  rw [hg]
  funext x
  simp

end TwistingCocycle

end TauCeti
