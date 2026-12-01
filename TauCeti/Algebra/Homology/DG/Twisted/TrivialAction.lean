/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Augmentation.TrivialAction
public import TauCeti.Algebra.Homology.DG.Twisted.Map

/-!
# Twisted complexes with coefficients acted on trivially

The twisted differential `(D f) y = dM (f y) + Σ_x op (m x y) • koszulTwist 1 (f x)` of a matrix
`m`, where the Koszul sign `koszulTwist 1` multiplies the degree-`k` part by `(-1) ^ k`, sees the
entries of `m` only through their action on the coefficient module `M`. So two twisting cocycles
whose entries act in the same way on `M` have the same twisted differential
(`TauCeti.twistedDifferential_congr_of_op_smul_eq`), and the identity of `P → M` is an isomorphism
of their twisted complexes (`TauCeti.TwistingCocycle.twistedCochainComplexIsoOfOpSmulEq`).

The main case is a module on which the DG algebra `A` acts **trivially** through an augmentation
`ε : A → R`, `α · a = ε(a) α`, such as the chains on a space acted on trivially by a topological
monoid. Then `m` acts as its image `ε ∘ m` under the trivial action
`TauCeti.DGAlgAugmentation.trivialAction`, so the twisted complex of `m` is that of the cocycle
`ε ∘ m` with scalar entries (`TauCeti.TwistingCocycle.twistedCochainComplexTrivialActionIso`).
The entries of `ε ∘ m` vanish outside index difference one, where the entries of `m` have degree
zero (`TauCeti.TwistingCocycle.map_trivialAction_m_eq_zero`), so the differential is

`D (α ⊗ x) = dM α ⊗ x + (-1) ^ |α| Σ_{ind y = ind x - 1} ε(m x y) α ⊗ y`,

the differential of the tensor product of the coefficients with the complex of free `R`-modules on
`P` whose differential has the matrix `ε(m x y)`. For the Barraud–Cornea cocycle of a Morse
function and coefficients on which the loops act trivially, such as the DG local system of a
trivial fibration, the twisting is thus invisible beyond the augmented counts of trajectories.

## Main definitions

* `TauCeti.TwistingCocycle.twistedCochainComplexIsoOfOpSmulEq`: the identity of `P → M`, as an
  isomorphism between the twisted complexes of two cocycles whose entries act alike on `M`.
* `TauCeti.TwistingCocycle.twistedCochainComplexTrivialActionIso`: for coefficients acted on
  trivially through an augmentation `ε`, the twisted complex of `m` is that of `ε ∘ m`. Its `hom`
  and `inv` are the identity of the underlying functions.

## Main results

* `TauCeti.twistedDifferential_congr_of_op_smul_eq`: matrices acting alike have the same twisted
  differential.
* `TauCeti.TwistingCocycle.map_trivialAction_m_eq_zero`: the entries of `ε ∘ m` vanish outside index
  difference one.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {P : Type uP} {ind : P → ℤ} [Fintype P]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[R] M}

/-- **Matrices acting alike on the coefficients have the same twisted differential.** -/
theorem twistedDifferential_congr_of_op_smul_eq {m m' : P → P → A}
    (hmm' : ∀ x y (α : M), op (m x y) • α = op (m' x y) • α) :
    twistedDifferential m ℳ dM = twistedDifferential m' ℳ dM :=
  LinearMap.ext fun f ↦ funext fun y ↦ by
    simp only [twistedDifferential_apply, hmm']

namespace TwistingCocycle

variable (hM : IsDGRightModule h ℳ dM) {m m' : TwistingCocycle 𝒜 d P ind}

/-- The degree-`n` part of `twistedCochainComplexIsoOfOpSmulEq`: the identity of the
total-degree-`n` piece of `P → M`, which does not depend on the cocycle. -/
private noncomputable def twistedCochainComplexXEquivCocycle (n : ℤ) :
    (m.twistedCochainComplex dM hM).X n ≃ₗ[R] (m'.twistedCochainComplex dM hM).X n :=
  (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n).trans
    (twistedCochainComplexXEquiv m'.mem_graded m'.twisting hM n).symm

/-- The degree-`n` identification is the identity of the underlying functions. -/
private theorem twistedCochainComplexXEquiv_twistedCochainComplexXEquivCocycle (n : ℤ)
    (g : (m.twistedCochainComplex dM hM).X n) :
    twistedCochainComplexXEquiv m'.mem_graded m'.twisting hM n
        (twistedCochainComplexXEquivCocycle hM n g) =
      twistedCochainComplexXEquiv m.mem_graded m.twisting hM n g := by
  rw [twistedCochainComplexXEquivCocycle, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

/-- **Cocycles acting alike on the coefficients have isomorphic twisted complexes**: if the
entries of `m` and `m'` act in the same way on `M`, the identity of `P → M` is an isomorphism
`M ⊗_m ⟨P⟩ ≅ M ⊗_{m'} ⟨P⟩`. -/
noncomputable def twistedCochainComplexIsoOfOpSmulEq
    (hmm' : ∀ x y (α : M), op (m.m x y) • α = op (m'.m x y) • α) :
    m.twistedCochainComplex dM hM ≅ m'.twistedCochainComplex dM hM :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (twistedCochainComplexXEquivCocycle hM n).toModuleIso) fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      refine ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
      refine (twistedCochainComplexXEquiv m'.mem_graded m'.twisting hM (i + 1)).injective
        (Subtype.ext ?_)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, twistedCochainComplexXEquiv_d,
        twistedCochainComplexXEquiv_twistedCochainComplexXEquivCocycle]
      rw [twistedDifferential_congr_of_op_smul_eq hmm']

/-- The isomorphism `twistedCochainComplexIsoOfOpSmulEq` is the identity of the underlying
functions. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexIsoOfOpSmulEq_hom_f_apply
    (hmm' : ∀ x y (α : M), op (m.m x y) • α = op (m'.m x y) • α) (n : ℤ)
    (g : (m.twistedCochainComplex dM hM).X n) :
    twistedCochainComplexXEquiv m'.mem_graded m'.twisting hM n
        (((twistedCochainComplexIsoOfOpSmulEq hM hmm').hom.f n).hom g) =
      twistedCochainComplexXEquiv m.mem_graded m.twisting hM n g := by
  simp [twistedCochainComplexIsoOfOpSmulEq,
    twistedCochainComplexXEquiv_twistedCochainComplexXEquivCocycle]

/-- The inverse of `twistedCochainComplexIsoOfOpSmulEq` is the identity of the underlying
functions. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexIsoOfOpSmulEq_inv_f_apply
    (hmm' : ∀ x y (α : M), op (m.m x y) • α = op (m'.m x y) • α) (n : ℤ)
    (g : (m'.twistedCochainComplex dM hM).X n) :
    twistedCochainComplexXEquiv m.mem_graded m.twisting hM n
        (((twistedCochainComplexIsoOfOpSmulEq hM hmm').inv.f n).hom g) =
      twistedCochainComplexXEquiv m'.mem_graded m'.twisting hM n g := by
  simp [twistedCochainComplexIsoOfOpSmulEq, twistedCochainComplexXEquivCocycle]

/-! ### Coefficients acted on trivially through an augmentation -/

variable (e : DGAlgAugmentation h) (m)

/-- **The augmented cocycle vanishes outside index difference one**: the entry `m x y` has degree
`ind y - ind x + 1`, and the augmentation vanishes outside degree zero. -/
theorem map_trivialAction_m_eq_zero {x y : P} (hxy : ind y - ind x + 1 ≠ 0) :
    (m.map e.trivialAction).m x y = 0 := by
  rw [map_m, DGAlgAugmentation.trivialAction_apply,
    e.map_eq_zero_of_mem_ne_zero (m.mem_graded x y) hxy, map_zero]

/-- **The twisted complex with coefficients acted on trivially sees only the augmented cocycle**:
if every `a` acts on `M` by its augmentation, `α · a = ε(a) α`, the identity of `P → M` is an
isomorphism from the twisted complex of `m` to the twisted complex of its image `ε ∘ m` under the
trivial action. -/
noncomputable def twistedCochainComplexTrivialActionIso
    (hε : ∀ (a : A) (α : M), op a • α = e a • α) :
    m.twistedCochainComplex dM hM ≅ (m.map e.trivialAction).twistedCochainComplex dM hM :=
  twistedCochainComplexIsoOfOpSmulEq hM fun x y α ↦ by
    rw [hε, hε, map_m, DGAlgAugmentation.trivialAction_apply, e.map_algebraMap]

/-- The isomorphism `twistedCochainComplexTrivialActionIso` is the identity of the underlying
functions. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexTrivialActionIso_hom_f_apply
    (hε : ∀ (a : A) (α : M), op a • α = e a • α) (n : ℤ)
    (g : (m.twistedCochainComplex dM hM).X n) :
    twistedCochainComplexXEquiv (m.map e.trivialAction).mem_graded
        (m.map e.trivialAction).twisting hM n
        (((m.twistedCochainComplexTrivialActionIso hM e hε).hom.f n).hom g) =
      twistedCochainComplexXEquiv m.mem_graded m.twisting hM n g :=
  twistedCochainComplexXEquiv_twistedCochainComplexIsoOfOpSmulEq_hom_f_apply hM _ n g

/-- The inverse of `twistedCochainComplexTrivialActionIso` is the identity of the underlying
functions. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexTrivialActionIso_inv_f_apply
    (hε : ∀ (a : A) (α : M), op a • α = e a • α) (n : ℤ)
    (g : ((m.map e.trivialAction).twistedCochainComplex dM hM).X n) :
    twistedCochainComplexXEquiv m.mem_graded m.twisting hM n
        (((m.twistedCochainComplexTrivialActionIso hM e hε).inv.f n).hom g) =
      twistedCochainComplexXEquiv (m.map e.trivialAction).mem_graded
        (m.map e.trivialAction).twisting hM n g :=
  twistedCochainComplexXEquiv_twistedCochainComplexIsoOfOpSmulEq_inv_f_apply hM _ n g

end TwistingCocycle

end TauCeti
