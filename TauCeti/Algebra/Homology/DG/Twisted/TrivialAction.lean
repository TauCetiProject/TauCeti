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
`P` whose differential has the **augmented matrix** `ε(m x y)`
(`TauCeti.TwistingCocycle.augmentedMatrix`), which squares to zero by the twisting equation and
since `ε` annihilates differentials. For the Barraud–Cornea cocycle of a Morse
function and coefficients on which the loops act trivially, such as the DG local system of a
trivial fibration, the twisting is thus invisible beyond the augmented counts of trajectories.

## Main definitions

* `TauCeti.TwistingCocycle.twistedCochainComplexIsoOfOpSmulEq`: the identity of `P → M`, as an
  isomorphism between the twisted complexes of two cocycles whose entries act alike on `M`.
* `TauCeti.TwistingCocycle.twistedCochainComplexTrivialActionIso`: for coefficients acted on
  trivially through an augmentation `ε`, the twisted complex of `m` is that of `ε ∘ m`. Its `hom`
  and `inv` are the identity of the underlying functions.
* `TauCeti.TwistingCocycle.augmentedMatrix`: the matrix `ε(m x y)` of an augmented cocycle, read
  as scalars.

## Main results

* `TauCeti.twistedDifferential_congr_of_op_smul_eq`: matrices acting alike have the same twisted
  differential.
* `TauCeti.TwistingCocycle.map_trivialAction_m_eq_zero`: the entries of `ε ∘ m` vanish outside index
  difference one.
* `TauCeti.TwistingCocycle.augmentedMatrix_mul_self`: the augmented matrix squares to zero.
* `TauCeti.TwistingCocycle.sum_m_mul_m_of_trivialGrading`,
  `TauCeti.ContinuationCocycle.sum_m_mul_ν_of_trivialGrading`: over a trivially graded algebra a
  twisting cocycle squares to zero, and over the ground ring a continuation cocycle intertwines the
  two cocycles.
* `TauCeti.TwistingCocycle.d_twistedCochainComplexGenerator_eq_zero_iff`: over the ground ring, a
  generator `x` of the complex `R ⊗ ⟨P⟩` is a cycle exactly when every entry `m x y` vanishes.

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

/-- The **augmented matrix** of a twisting cocycle: the matrix of the augmentations `ε(m x y)` of
its entries, the entries of `ε ∘ m` read as scalars. -/
def augmentedMatrix : Matrix P P R :=
  Matrix.of fun x y ↦ e (m.m x y)

@[simp]
theorem augmentedMatrix_apply (x y : P) : m.augmentedMatrix e x y = e (m.m x y) :=
  (rfl)

/-- The augmented matrix vanishes outside index difference one, where the entries of `m` have
degree zero. -/
theorem augmentedMatrix_eq_zero {x y : P} (hxy : ind y + 1 ≠ ind x) :
    m.augmentedMatrix e x y = 0 :=
  e.map_eq_zero_of_mem_ne_zero (m.mem_graded x y) (by omega)

/-- The augmented matrix raises the degree `-ind` by one: this is the degree hypothesis of
`TauCeti.gradedMatrixComplex`. -/
theorem augmentedMatrix_degree {x y : P} (hxy : m.augmentedMatrix e x y ≠ 0) :
    -ind y = -ind x + 1 := by
  by_contra h
  exact hxy (m.augmentedMatrix_eq_zero e (by omega))

/-- **The augmented matrix squares to zero**: the augmentation of the twisting equation, in which
only the terms of index difference one survive, each with the sign `-1`. -/
theorem augmentedMatrix_mul_self : m.augmentedMatrix e * m.augmentedMatrix e = 0 := by
  ext x y
  have htw := congrArg e (m.twisting x y)
  rw [e.map_d, map_sum] at htw
  have hterm (z : P) : e ((ind x - ind z).negOnePow • (m.m x z * m.m z y)) =
      -(m.augmentedMatrix e x z * m.augmentedMatrix e z y) := by
    rw [Units.smul_def, map_zsmul, map_mul]
    by_cases hz : ind z + 1 = ind x
    · rw [show ind x - ind z = 1 by omega, Int.negOnePow_one]
      simp
    · have hz0 : e (m.m x z) = 0 := m.augmentedMatrix_eq_zero e hz
      simp [hz0]
  simp_rw [hterm, Finset.sum_neg_distrib] at htw
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact neg_eq_zero.1 htw.symm

/-- The entries of `ε ∘ m` act on every module by the entries of the augmented matrix. -/
theorem op_smul_map_trivialAction_m (x y : P) (α : M) :
    op ((m.map e.trivialAction).m x y) • α = m.augmentedMatrix e x y • α := by
  rw [map_m, DGAlgAugmentation.trivialAction_apply, ← MulOpposite.algebraMap_apply,
    algebraMap_smul, augmentedMatrix_apply]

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

/-! ### Cocycles with scalar entries

Over an algebra with its trivial grading and zero differential, such as the ground ring or a
group ring, a twisting cocycle has entries only from a generator to one of index one less, and
squares to zero. Over the ground ring a continuation cocycle has entries only between generators of
equal index, and intertwines the two cocycles. These are the cocycles of the classical complexes
`R ⊗ ⟨P⟩`. -/

namespace TwistingCocycle

section TrivialGrading

variable (m : TwistingCocycle (trivialGrading R A) (0 : A →ₗ[R] A) P ind)

/-- A twisting cocycle over a trivially graded algebra has entries only from a generator to one of
index one less, where they have degree zero. -/
theorem m_eq_zero_of_add_one_ne_of_trivialGrading {x y : P} (hxy : ind y + 1 ≠ ind x) :
    m.m x y = 0 :=
  ((mem_trivialGrading_iff R A).1 (m.mem_graded x y)).resolve_left (by omega)

/-- **A twisting cocycle over a trivially graded algebra with zero differential squares to zero**:
`∑ z, m x z * m z y = 0`. -/
theorem sum_m_mul_m_of_trivialGrading (x y : P) : ∑ z, m.m x z * m.m z y = 0 := by
  -- In the twisting equation, whose left side vanishes with the differential, only the terms of
  -- index difference one survive, each with the sign `-1`.
  have htw := m.twisting x y
  have hterm (z : P) :
      (ind x - ind z).negOnePow • (m.m x z * m.m z y) = -(m.m x z * m.m z y) := by
    by_cases hz : ind z + 1 = ind x
    · rw [show ind x - ind z = 1 by omega, Int.negOnePow_one, Units.neg_smul, one_smul]
    · rw [m.m_eq_zero_of_add_one_ne_of_trivialGrading hz]
      simp
  simp_rw [hterm, Finset.sum_neg_distrib, LinearMap.zero_apply] at htw
  exact neg_eq_zero.1 htw.symm

end TrivialGrading

variable (m : TwistingCocycle (trivialGrading R R) (0 : R →ₗ[R] R) P ind)

/-- **A generator of `R ⊗ ⟨P⟩` is a cycle exactly when its row vanishes.** For a twisting cocycle
with scalar entries, the differential of the generator `x` of its twisted complex
(`TauCeti.TwistingCocycle.twistedCochainComplexGenerator`) has `m x y` as its component at `y`, so
`x` is a cycle exactly when every entry `m x y` vanishes. -/
theorem d_twistedCochainComplexGenerator_eq_zero_iff (x : P) {n : ℤ} (hn : -ind x + 1 = n) :
    ((m.twistedCochainComplex (0 : R →ₗ[R] R) (isDGAlgebra_trivialGrading R).isDGRightModule).d
        (-ind x) n).hom (m.twistedCochainComplexGenerator x) = 0 ↔ ∀ y, m.m x y = 0 := by
  classical
  rw [twistedCochainComplex_d_eq_zero_iff _ _ _ hn,
    twistedCochainComplexXEquiv_twistedCochainComplexGenerator, funext_iff]
  refine forall_congr' fun y ↦ ?_
  rw [twistedDifferential_trivialGrading_apply, Finset.sum_eq_single x (fun z _ hz ↦ by
    simp [Pi.single_eq_of_ne hz]) (by simp)]
  simp

end TwistingCocycle

namespace ContinuationCocycle

variable {Q : Type*} [Fintype Q] {indQ : Q → ℤ}
  {mP : TwistingCocycle (trivialGrading R R) (0 : R →ₗ[R] R) P ind}
  {mQ : TwistingCocycle (trivialGrading R R) (0 : R →ₗ[R] R) Q indQ}
  (ν : ContinuationCocycle mP mQ)

/-- A continuation cocycle with scalar entries has entries only between generators of equal
index. -/
theorem ν_eq_zero_of_ne_of_trivialGrading {x : P} {y : Q} (hxy : indQ y ≠ ind x) :
    ν.ν x y = 0 :=
  ((mem_trivialGrading_iff R R).1 (ν.mem_graded x y)).resolve_left (by omega)

/-- **A continuation cocycle with scalar entries intertwines the two cocycles**, `mP ν = ν mQ`:
the continuation equation, whose nonzero terms on the right carry the sign `-1`. -/
theorem sum_m_mul_ν_of_trivialGrading (x : P) (y : Q) :
    ∑ z, mP.m x z * ν.ν z y = ∑ z, ν.ν x z * mQ.m z y := by
  have hc := ν.continuation x y
  have hterm (z : Q) :
      (ind x - indQ z - 1).negOnePow • (ν.ν x z * mQ.m z y) = -(ν.ν x z * mQ.m z y) := by
    by_cases hz : indQ z = ind x
    · rw [show ind x - indQ z - 1 = -1 by omega, Int.negOnePow_neg, Int.negOnePow_one,
        Units.neg_smul, one_smul]
    · rw [ν.ν_eq_zero_of_ne_of_trivialGrading hz]
      simp
  simp_rw [hterm, Finset.sum_neg_distrib, LinearMap.zero_apply] at hc
  exact add_neg_eq_zero.1 hc.symm

end ContinuationCocycle

end TauCeti
