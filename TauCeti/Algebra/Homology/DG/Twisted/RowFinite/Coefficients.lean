/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Basic
public import TauCeti.Algebra.Homology.DG.Module.TensorProduct.Complex
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Finsupp
public import TauCeti.Algebra.Homology.DG.Module.Right.Hom.Basic
public import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Row-finite twisted complexes with DG coefficients

A row-finite twisting cocycle on an arbitrary graded basis `P` gives a twisted complex
with coefficients in any DG right module `M`. Its underlying module is `P →₀ M`, not
the unrestricted product. The differential is transported from `M ⊗_A K_m`, using the
free left DG module `K_m` and the balanced tensor differential. Thus square-zero follows
from the tensor construction, rather than a second Maurer–Cartan sign calculation.
A morphism of DG right modules, applied to every coefficient, commutes with these differentials
and so gives a morphism of twisted complexes
(`TauCeti.RowFiniteTwistingCocycle.coefficientCochainComplexMap`); it is a quasi-isomorphism
exactly when every relative cycle of coefficient vectors is a relative boundary. When the
morphism is injective, so is its coefficient map
(`TauCeti.RowFiniteTwistingCocycle.injective_coefficientCochainComplexMap_f`), and its image
consists of the coefficient vectors whose coefficients all lie in the image of the morphism
(`TauCeti.RowFiniteTwistingCocycle.exists_coefficientCochainComplexMap_f_eq`).

The characteristic formula on a homogeneous elementary vector is
`D(single x α) = single x (dM α) + (-1)^|α| ∑_y single y (α · m x y)`,
where the sum is over the finite support of the row. The tensor identification preserves
total degree. For finite `P`, the finite-support/function equivalence recovers the existing
finite twisted differential with the same right action and Koszul sign. With the algebra itself
as coefficients, acting by right multiplication, the twisted complex is the free module `K_m`
(`TauCeti.RowFiniteTwistingCocycle.coefficientDifferential_isDGRightModule`).
Pushing coefficient vectors forward along a map of generators that carries rows to rows commutes
with the differentials (`TauCeti.RowFiniteTwistingCocycle.coefficientDifferential_mapDomain`).
When the rows at the generators of a set `s` are carried by `s`, the coefficient vectors carried
by `s` form a subcomplex
(`TauCeti.RowFiniteTwistingCocycle.coefficientDifferential_mem_supported`). When the rows at the
generators of `s` vanish outside a set `t`, the differential on the vectors carried by `s` is the
differential of the module, modulo the vectors carried by `t`
(`TauCeti.RowFiniteTwistingCocycle.coefficientDifferential_sub_mapRange_mem_supported`).

These are ordinary tensor products; no semi-free filtration, resolution or derived
comparison is asserted.

The coefficient complex is assembled by `gradedCochainComplex`. Its terms are identified with
the total-degree pieces by `RowFiniteTwistingCocycle.coefficientCochainComplexXEquiv`, and
degree-preserving maps and degree `-1` homotopies of coefficient vectors which are compatible
with the coefficient differentials induce morphisms and homotopies of coefficient complexes.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 1.4.
* B. Keller, *Deriving DG categories*, Section 6.1.
-/

public noncomputable section

open CategoryTheory DirectSum MulOpposite

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM} {P : Type uP}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {ind : P → ℤ}

namespace BalancedTensorProduct

local notation "coefficientGrading" => grading (𝒜 := 𝒜) (InternalGrading.ofDecomposition ℳ)
  (InternalGrading.ofDecomposition (rowFiniteTotalGrading 𝒜 ind))

/-- The free-module tensor identification preserves total degree. -/
theorem finsuppScalarRight_mem_rowFiniteTotalGrading {n : ℤ}
    {z : BalancedTensorProduct R A M (P →₀ A)} (hz : z ∈ (coefficientGrading).piece n) :
    finsuppScalarRight R A M P z ∈ rowFiniteTotalGrading ℳ ind n := by
  rw [grading_piece_eq_iSup (𝒜 := 𝒜)] at hz
  refine (iSup_le fun q ↦ Submodule.map₂_le.mpr fun α hα g hg ↦ ?_ :
    _ ≤ (rowFiniteTotalGrading ℳ ind n).comap (finsuppScalarRight R A M P).toLinearMap) hz
  rw [InternalGrading.ofDecomposition_piece] at hα hg
  rw [mem_rowFiniteTotalGrading_iff] at hg
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, mk_apply, mem_rowFiniteTotalGrading_iff]
  intro y
  rw [finsuppScalarRight_tmul_apply]
  have := op_smul_mem_of_mem_graded (hg y) hα
  convert this using 2
  ring

/-- The inverse tensor identification preserves total degree, even for an infinite basis. -/
theorem finsuppScalarRight_symm_mem_grading {n : ℤ} {f : P →₀ M}
    (hf : f ∈ rowFiniteTotalGrading ℳ ind n) :
    (finsuppScalarRight R A M P).symm f ∈ (coefficientGrading).piece n := by
  classical
  rw [mem_rowFiniteTotalGrading_iff] at hf
  rw [finsuppScalarRight_symm_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  have := tmul_mem_grading (𝒜 := 𝒜) (InternalGrading.ofDecomposition ℳ)
    (InternalGrading.ofDecomposition (rowFiniteTotalGrading 𝒜 ind))
    (by simpa only [InternalGrading.ofDecomposition_piece] using hf x)
    (by simpa only [InternalGrading.ofDecomposition_piece] using
      single_one_mem_rowFiniteTotalGrading 𝒜 ind x)
  simpa only [add_neg_cancel_right] using this

/-- The tensor grading is exactly the finite-support total grading under `finsuppScalarRight`. -/
theorem map_grading_piece_eq_rowFiniteTotalGrading (n : ℤ) :
    ((coefficientGrading).piece n).map (finsuppScalarRight R A M P).toLinearMap =
      rowFiniteTotalGrading ℳ ind n := by
  ext f
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact finsuppScalarRight_mem_rowFiniteTotalGrading hz
  · intro hf
    exact ⟨_, finsuppScalarRight_symm_mem_grading hf,
      (finsuppScalarRight R A M P).apply_symm_apply f⟩

end BalancedTensorProduct

namespace RowFiniteTwistingCocycle

open BalancedTensorProduct

variable {dA : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 dA} {dM : M →ₗ[R] M}
  (m : RowFiniteTwistingCocycle 𝒜 dA P ind) (hM : IsDGRightModule hA ℳ dM)

/-- The row-finite twisted differential with right-module coefficients, transported from
`M ⊗_A K_m` onto finite-support coefficient vectors. -/
def coefficientDifferential : (P →₀ M) →ₗ[R] (P →₀ M) :=
  (finsuppScalarRight R A M P).toLinearMap ∘ₗ
    differential hM (m.isDGLeftModule_rowFiniteTwistedDifferential hA) ∘ₗ
      (finsuppScalarRight R A M P).symm.toLinearMap

/-- The specified tensor identification intertwines the two differentials. -/
@[simp]
theorem coefficientDifferential_finsuppScalarRight (z : BalancedTensorProduct R A M (P →₀ A)) :
    m.coefficientDifferential hM (finsuppScalarRight R A M P z) =
      finsuppScalarRight R A M P
        (differential hM (m.isDGLeftModule_rowFiniteTwistedDifferential hA) z) := by
  simp [coefficientDifferential]

/-- On a homogeneous elementary vector the differential uses only its finite row, with the
right-module action and the Koszul sign of the coefficient. -/
theorem coefficientDifferential_single (x : P) {q : ℤ} {α : M} (hα : α ∈ ℳ q) :
    m.coefficientDifferential hM (Finsupp.single x α) =
      Finsupp.single x (dM α) + q.negOnePow •
        (m.m x).sum (fun y a ↦ Finsupp.single y (op a • α)) := by
  classical
  rw [single_eq_finsuppScalarRight_tmul R A M P x α,
    coefficientDifferential_finsuppScalarRight,
    differential_tmul_of_mem hM (m.isDGLeftModule_rowFiniteTwistedDifferential hA) hα,
    m.differential_single_one hA]
  rw [negOnePow_smul_eq_negOnePowCast_smul (R := R), negOnePowCast_eq_intCast]
  simp

/-- **With coefficients in the algebra itself, the twisted complex is the free module `K_m`.** For
`A` acting on itself by right multiplication (`TauCeti.IsDGAlgebra.isDGRightModule`), the
coefficient differential is the differential of the free left module `K_m = P →₀ A`,
`D(single x a) = single x (d a) + (-1)^|a| a • m x`. -/
theorem coefficientDifferential_isDGRightModule :
    m.coefficientDifferential hA.isDGRightModule =
      rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := dA) m.m := by
  classical
  refine Finsupp.lhom_ext fun x a ↦ ?_
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous q a =>
    rw [m.coefficientDifferential_single _ x a.property,
      rowFiniteTwistedDifferential_single _ x a.property]
    conv_rhs => rw [← Finsupp.sum_single (m.m x), Finsupp.smul_sum]
    simp [Finsupp.smul_single]
  | add a a' ha ha' => rw [Finsupp.single_add, map_add, map_add, ha, ha']

/-- On an elementary vector at `x`, the twisting part of the differential is carried by the
generators occurring in the row of `x`: it vanishes at every `z` with `m x z = 0`. -/
theorem coefficientDifferential_single_sub_apply_of_m_eq_zero (x : P) (α : M) {z : P}
    (hz : m.m x z = 0) :
    (m.coefficientDifferential hM (Finsupp.single x α) - Finsupp.single x (dM α)) z = 0 := by
  classical
  induction α using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous q α =>
    rw [m.coefficientDifferential_single hM x α.property, add_sub_cancel_left, Units.smul_def,
      _root_.smul_apply, Finsupp.sum_apply,
      Finsupp.sum_eq_single z (fun y _ hyz ↦ by simp [hyz]) (by simp)]
    simp [hz]
  | add α β hα hβ =>
    rw [Finsupp.single_add, map_add, map_add, Finsupp.single_add, add_sub_add_comm,
      _root_.add_apply, hα, hβ, add_zero]

/-- At a generator `x` whose row vanishes, the coefficient differential of an elementary vector at
`x` is the differential of the module applied to its coefficient. -/
theorem coefficientDifferential_single_of_forall_m_eq_zero (x : P) (α : M)
    (hx : ∀ z, m.m x z = 0) :
    m.coefficientDifferential hM (Finsupp.single x α) = Finsupp.single x (dM α) :=
  sub_eq_zero.1 <| Finsupp.ext fun z ↦
    m.coefficientDifferential_single_sub_apply_of_m_eq_zero hM x α (hx z)

/-- At a generator `x` occurring in the row of no generator that carries `f`, the coefficient
differential of `f` is the differential of the module applied to the coefficient of `x`. -/
theorem coefficientDifferential_apply_of_forall_m_eq_zero {f : P →₀ M} {x : P}
    (hx : ∀ y, f y ≠ 0 → m.m y x = 0) :
    m.coefficientDifferential hM f x = dM (f x) := by
  classical
  have hsingle (y : P) (hy : y ∈ f.support) :
      m.coefficientDifferential hM (Finsupp.single y (f y)) x = Finsupp.single y (dM (f y)) x := by
    rw [← sub_eq_zero, ← _root_.sub_apply]
    exact m.coefficientDifferential_single_sub_apply_of_m_eq_zero hM y (f y)
      (hx y (Finsupp.mem_support_iff.mp hy))
  conv_lhs => rw [← Finsupp.sum_single f]
  rw [map_finsuppSum, Finsupp.sum, _root_.sum_apply, Finset.sum_congr rfl hsingle]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, map_zero]

/-- **Push-forward of generators commutes with the coefficient differentials.** Let `j` be a map
from the generators of a cocycle `m'` to those of `m` which carries the row of `m'` at every `x` to
the row of `m` at `j x`. Then pushing coefficient vectors forward along `j` commutes with the
coefficient differentials of `m'` and `m`. -/
theorem coefficientDifferential_mapDomain {Q : Type*} {indQ : Q → ℤ}
    (m' : RowFiniteTwistingCocycle 𝒜 dA Q indQ) {j : Q → P}
    (hj : ∀ x, (m'.m x).mapDomain j = m.m (j x)) (f : Q →₀ M) :
    m.coefficientDifferential hM (f.mapDomain j) =
      (m'.coefficientDifferential hM f).mapDomain j := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, hf, hg, map_add, Finsupp.mapDomain_add]
  | single x α =>
    rw [Finsupp.mapDomain_single]
    induction α using DirectSum.Decomposition.inductionOn ℳ with
    | zero => simp
    | @homogeneous q α =>
      rw [m.coefficientDifferential_single hM _ α.property,
        m'.coefficientDifferential_single hM _ α.property, ← hj, Finsupp.mapDomain_add,
        Finsupp.mapDomain_single, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul]),
        Finsupp.mapDomain_smul]
      simp only [Finsupp.sum, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
    | add α β hα hβ =>
      rw [Finsupp.single_add, map_add, hα, hβ, Finsupp.single_add, map_add, Finsupp.mapDomain_add]

/-- If the rows at the generators of `s` vanish outside `t`, then on coefficient vectors carried by
`s` the coefficient differential is the differential of the module applied to every coefficient, up
to a coefficient vector carried by `t`. -/
theorem coefficientDifferential_sub_mapRange_mem_supported {s t : Set P}
    (hst : ∀ x ∈ s, ∀ y ∉ t, m.m x y = 0) {f : P →₀ M} (hf : f ∈ Finsupp.supported M R s) :
    m.coefficientDifferential hM f - Finsupp.mapRange.linearMap dM f ∈
      Finsupp.supported M R t := by
  refine (Finsupp.mem_supported' R _).2 fun y hy ↦ ?_
  rw [_root_.sub_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, sub_eq_zero]
  exact m.coefficientDifferential_apply_of_forall_m_eq_zero hM fun x hx ↦
    hst x ((Finsupp.mem_supported R f).1 hf (Finsupp.mem_support_iff.2 hx)) y hy

/-- If the rows at the generators of `s` are carried by `s`, the coefficient differential sends
coefficient vectors carried by `s` to coefficient vectors carried by `s`. So the coefficient
vectors carried by `s` form a subcomplex. -/
theorem coefficientDifferential_mem_supported {s : Set P}
    (hs : ∀ x ∈ s, m.m x ∈ Finsupp.supported A A s) {f : P →₀ M}
    (hf : f ∈ Finsupp.supported M R s) :
    m.coefficientDifferential hM f ∈ Finsupp.supported M R s := by
  classical
  rw [← Finsupp.sum_single f, map_finsuppSum]
  refine Submodule.sum_mem _ fun x hx ↦ ?_
  have hxs := (Finsupp.mem_supported R f).1 hf hx
  dsimp only
  induction f x using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous q α =>
    rw [m.coefficientDifferential_single hM x α.property, Units.smul_def]
    exact Submodule.add_mem _ (Finsupp.single_mem_supported R _ hxs) <| zsmul_mem
      (Submodule.sum_mem _ fun y hy ↦ Finsupp.single_mem_supported R _
        ((Finsupp.mem_supported A _).1 (hs x hxs) hy)) _
  | add α β hα hβ => rw [Finsupp.single_add, map_add]; exact Submodule.add_mem _ hα hβ

/-- The coefficient differential squares to zero by the balanced tensor differential law. -/
@[simp]
theorem coefficientDifferential_sq_zero (f : P →₀ M) :
    m.coefficientDifferential hM (m.coefficientDifferential hM f) = 0 := by
  simp [coefficientDifferential]

/-- The coefficient differential increases total degree by one. -/
theorem isHomogeneous_coefficientDifferential :
    LinearMap.IsHomogeneous (m.coefficientDifferential hM)
      (rowFiniteTotalGrading ℳ ind) (rowFiniteTotalGrading ℳ ind) 1 := by
  rw [LinearMap.isHomogeneous_def]
  intro n f hf
  rw [← (finsuppScalarRight R A M P).apply_symm_apply f,
    coefficientDifferential_finsuppScalarRight]
  exact finsuppScalarRight_mem_rowFiniteTotalGrading
    ((isHomogeneous_differential hM (m.isDGLeftModule_rowFiniteTwistedDifferential hA)).map_mem
      (finsuppScalarRight_symm_mem_grading hf))

/-- The row-finite twisted complex with coefficients in a DG right module, in total
cohomological degree. It has no finiteness restriction on its basis. -/
def coefficientCochainComplex : CochainComplex (ModuleCat.{max uP uM} R) ℤ :=
  gradedCochainComplex (rowFiniteTotalGrading ℳ ind) (m.coefficientDifferential hM)
    (m.isHomogeneous_coefficientDifferential hM) (fun _ f ↦ m.coefficientDifferential_sq_zero hM f)

/-- The terms of the coefficient complex are the finite-support total-degree pieces. -/
@[simp]
theorem coefficientCochainComplex_X (n : ℤ) :
    (m.coefficientCochainComplex hM).X n = ModuleCat.of R (rowFiniteTotalGrading ℳ ind n) := by
  rw [coefficientCochainComplex, gradedCochainComplex_X]

/-- The complex differential is the restriction of the coefficient differential to the
appropriate total-degree pieces. -/
@[simp]
theorem coefficientCochainComplex_d (n : ℤ) :
    (m.coefficientCochainComplex hM).d n (n + 1) =
      eqToHom (m.coefficientCochainComplex_X hM n) ≫
        ModuleCat.ofHom ((m.coefficientDifferential hM).restrict
          (fun _ hf ↦ (m.isHomogeneous_coefficientDifferential hM).map_mem hf)) ≫
        eqToHom (m.coefficientCochainComplex_X hM (n + 1)).symm := by
  unfold coefficientCochainComplex
  rw [gradedCochainComplex_d]

section CoefficientMap

variable {N : Type uM} [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
  {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒩]
  {dN : N →ₗ[R] N} (hN : IsDGRightModule hA 𝒩 dN)

/-- A morphism of DG right modules, applied to every coefficient, commutes with the coefficient
differentials. -/
theorem coefficientDifferential_mapRange (f : DGRightModuleHom hM hN) (g : P →₀ M) :
    m.coefficientDifferential hN
        (Finsupp.mapRange.linearMap (f.toLinearMap.restrictScalars R) g) =
      Finsupp.mapRange.linearMap (f.toLinearMap.restrictScalars R)
        (m.coefficientDifferential hM g) := by
  classical
  have hF (y : P) (β : M) : Finsupp.mapRange.linearMap (f.toLinearMap.restrictScalars R)
      (Finsupp.single y β) = Finsupp.single y (f β) := by
    simp
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g g' hg hg' => simp only [map_add, hg, hg']
  | single x α =>
    induction α using DirectSum.Decomposition.inductionOn ℳ with
    | zero => simp
    | @homogeneous q α =>
      have hfα : f α ∈ 𝒩 q := f.map_mem' α.property
      rw [hF, m.coefficientDifferential_single hN x hfα,
        m.coefficientDifferential_single hM x α.property, map_add, hF, Units.smul_def,
            Units.smul_def,
        map_zsmul, Finsupp.sum, Finsupp.sum, map_sum]
      simp only [hF, map_smul, DGRightModuleHom.map_d]
    | add α β hα hβ => simp only [Finsupp.single_add, map_add, hα, hβ]

variable {hM hN} in
/-- A morphism of DG right modules, applied to every coefficient, preserves total degree. -/
theorem _root_.TauCeti.DGRightModuleHom.mapRange_mem_rowFiniteTotalGrading
    (f : DGRightModuleHom hM hN) {n : ℤ} {g : P →₀ M}
    (hg : g ∈ rowFiniteTotalGrading ℳ ind n) :
    Finsupp.mapRange.linearMap (f.toLinearMap.restrictScalars R) g ∈
      rowFiniteTotalGrading 𝒩 ind n := by
  rw [mem_rowFiniteTotalGrading_iff] at hg ⊢
  intro x
  simpa using f.map_mem' (hg x)

variable {hM hN} in
/-- A morphism of DG right modules, applied to every coefficient, is homogeneous of degree zero
for the total gradings. -/
theorem _root_.TauCeti.DGRightModuleHom.isHomogeneous_mapRange (f : DGRightModuleHom hM hN) :
    LinearMap.IsHomogeneous (Finsupp.mapRange.linearMap (f.toLinearMap.restrictScalars R))
      (rowFiniteTotalGrading ℳ ind) (rowFiniteTotalGrading 𝒩 ind) 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hg ↦ by
    simpa only [add_zero] using f.mapRange_mem_rowFiniteTotalGrading hg

/-- A morphism of DG right modules, applied to every coefficient, as a morphism of the row-finite
twisted complexes with these coefficients. -/
def coefficientCochainComplexMap (f : DGRightModuleHom hM hN) :
    m.coefficientCochainComplex hM ⟶ m.coefficientCochainComplex hN :=
  gradedCochainComplexHom (Finsupp.mapRange.linearMap (f.toLinearMap.restrictScalars R))
    (f.isHomogeneous_mapRange (ind := ind))
    fun _ g ↦ m.coefficientDifferential_mapRange hM hN f g

/-- In the identifications of the complex terms with the total-degree pieces, the coefficient map
applies `f` to every coefficient. -/
@[simp]
theorem coefficientCochainComplexMap_f_apply (f : DGRightModuleHom hM hN) (n : ℤ)
    (g : rowFiniteTotalGrading ℳ ind n) :
    (eqToHom (m.coefficientCochainComplex_X hN n)
      ((m.coefficientCochainComplexMap hM hN f).f n
        (eqToHom (m.coefficientCochainComplex_X hM n).symm g)) : P →₀ N) =
      Finsupp.mapRange.linearMap (f.toLinearMap.restrictScalars R) g := by
  unfold coefficientCochainComplexMap coefficientCochainComplex
  exact gradedCochainComplexHom_f_apply _ _ _ n g

/-- The identity morphism of DG right modules gives the identity coefficient map. -/
@[simp]
theorem coefficientCochainComplexMap_id :
    m.coefficientCochainComplexMap hM hM (DGRightModuleHom.id hM) = 𝟙 _ := by
  unfold coefficientCochainComplexMap coefficientCochainComplex
  rw [← gradedCochainComplexHom_id]
  congr 1
  ext
  simp

/-- Coefficient maps preserve composition of morphisms of DG right modules.

The simp rule combines composites of coefficient maps into the coefficient map of the composite
morphism of DG right modules. -/
@[simp ←]
theorem coefficientCochainComplexMap_comp {Q : Type uM} [AddCommGroup Q] [Module R Q]
    [Module Aᵐᵒᵖ Q] [IsScalarTower R Aᵐᵒᵖ Q] {𝒬 : ℤ → Submodule R Q} [DirectSum.Decomposition 𝒬]
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒬]
    {dQ : Q →ₗ[R] Q} (hQ : IsDGRightModule hA 𝒬 dQ)
    (f : DGRightModuleHom hM hN) (g : DGRightModuleHom hN hQ) :
    m.coefficientCochainComplexMap hM hQ (g.comp f) =
      m.coefficientCochainComplexMap hM hN f ≫ m.coefficientCochainComplexMap hN hQ g := by
  unfold coefficientCochainComplexMap coefficientCochainComplex
  rw [← gradedCochainComplexHom_comp]
  congr 1
  ext
  simp

/-- Coefficient maps preserve composition of morphisms of DG right modules, in homology. -/
@[reassoc]
theorem homologyMap_coefficientCochainComplexMap_comp {Q : Type uM} [AddCommGroup Q] [Module R Q]
    [Module Aᵐᵒᵖ Q] [IsScalarTower R Aᵐᵒᵖ Q] {𝒬 : ℤ → Submodule R Q} [DirectSum.Decomposition 𝒬]
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒬]
    {dQ : Q →ₗ[R] Q} (hQ : IsDGRightModule hA 𝒬 dQ)
    (f : DGRightModuleHom hM hN) (g : DGRightModuleHom hN hQ) (i : ℤ) :
    HomologicalComplex.homologyMap (m.coefficientCochainComplexMap hM hQ (g.comp f)) i =
      HomologicalComplex.homologyMap (m.coefficientCochainComplexMap hM hN f) i ≫
        HomologicalComplex.homologyMap (m.coefficientCochainComplexMap hN hQ g) i := by
  rw [coefficientCochainComplexMap_comp, HomologicalComplex.homologyMap_comp]

/-- **Quasi-isomorphisms of coefficient maps, on elements.** The coefficient map of `f` is a
quasi-isomorphism exactly when every relative cycle `(g, k)` of coefficient vectors, with
`D g = 0` and `f g = D k`, is a relative boundary `(D u, f u + D v)` in the matching degrees. -/
theorem quasiIso_coefficientCochainComplexMap_iff (f : DGRightModuleHom hM hN) :
    QuasiIso (m.coefficientCochainComplexMap hM hN f) ↔
      ∀ n (g : P →₀ M) (k : P →₀ N), g ∈ rowFiniteTotalGrading ℳ ind (n + 1) →
        k ∈ rowFiniteTotalGrading 𝒩 ind n → m.coefficientDifferential hM g = 0 →
        Finsupp.mapRange.linearMap (f.toLinearMap.restrictScalars R) g =
          m.coefficientDifferential hN k →
        ∃ u ∈ rowFiniteTotalGrading ℳ ind n, ∃ v ∈ rowFiniteTotalGrading 𝒩 ind (n - 1),
          m.coefficientDifferential hM u = g ∧
            Finsupp.mapRange.linearMap (f.toLinearMap.restrictScalars R) u +
              m.coefficientDifferential hN v = k :=
  quasiIso_gradedCochainComplexHom_iff _ _ _

end CoefficientMap

/-- Identify a term of the coefficient complex with the finite-support vectors of total
degree `n`. -/
def coefficientCochainComplexXEquiv (n : ℤ) :
    (m.coefficientCochainComplex hM).X n ≃ₗ[R] rowFiniteTotalGrading ℳ ind n :=
  gradedCochainComplexXEquiv n

/-- Under `coefficientCochainComplexXEquiv`, the complex differential is the coefficient
differential. -/
theorem coefficientCochainComplexXEquiv_d (n : ℤ) (x : (m.coefficientCochainComplex hM).X n) :
    (m.coefficientCochainComplexXEquiv hM (n + 1)
        (((m.coefficientCochainComplex hM).d n (n + 1)).hom x) : P →₀ M) =
      m.coefficientDifferential hM (m.coefficientCochainComplexXEquiv hM n x) :=
  gradedCochainComplexXEquiv_d n x

/-- Under `coefficientCochainComplexXEquiv`, `x` is a cocycle of the coefficient complex exactly
when its coefficient vector is a cycle of the coefficient differential. -/
theorem coefficientCochainComplex_d_eq_zero_iff {p q : ℤ} (hpq : p + 1 = q)
    (x : (m.coefficientCochainComplex hM).X p) :
    ((m.coefficientCochainComplex hM).d p q).hom x = 0 ↔
      m.coefficientDifferential hM (m.coefficientCochainComplexXEquiv hM p x) = 0 :=
  gradedCochainComplex_d_eq_zero_iff hpq x

/-- The component of total degree `q + 1` of a coefficient boundary `D v` is the coefficient
boundary of the component of total degree `q` of `v`. -/
theorem coefficientDifferential_decompose (v : P →₀ M) (q : ℤ) :
    m.coefficientDifferential hM (decompose (rowFiniteTotalGrading ℳ ind) v q) =
      decompose (rowFiniteTotalGrading ℳ ind) (m.coefficientDifferential hM v) (q + 1) :=
  (m.isHomogeneous_coefficientDifferential hM).map_decompose q v

/-- A term `x` of degree `q` of the coefficient complex is a boundary as soon as its coefficient
vector is a coefficient boundary `D v` of any vector `v`, homogeneous or not. -/
theorem mem_range_coefficientCochainComplex_d_of_coefficientDifferential_eq {p q : ℤ}
    (hpq : p + 1 = q) (x : (m.coefficientCochainComplex hM).X q) {v : P →₀ M}
    (hv : m.coefficientDifferential hM v = m.coefficientCochainComplexXEquiv hM q x) :
    x ∈ LinearMap.range ((m.coefficientCochainComplex hM).d p q).hom :=
  mem_range_gradedCochainComplex_d_of_eq hpq x hv

section CoefficientMap

variable {N : Type uM} [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
  {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒩]
  {dN : N →ₗ[R] N} (hN : IsDGRightModule hA 𝒩 dN)

/-- Under `coefficientCochainComplexXEquiv`, the components of the coefficient map of a morphism of
DG right modules apply the morphism to every coefficient. -/
@[simp]
theorem coefficientCochainComplexXEquiv_coefficientCochainComplexMap_f_apply
    (f : DGRightModuleHom hM hN) (n : ℤ) (x : (m.coefficientCochainComplex hM).X n) :
    (m.coefficientCochainComplexXEquiv hN n
        (((m.coefficientCochainComplexMap hM hN f).f n).hom x) : P →₀ N) =
      Finsupp.mapRange.linearMap (f.toLinearMap.restrictScalars R)
        (m.coefficientCochainComplexXEquiv hM n x) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ n x

/-- The coefficient map of an injective morphism of DG right modules is injective in every
degree. -/
theorem injective_coefficientCochainComplexMap_f {f : DGRightModuleHom hM hN}
    (hf : Function.Injective f) (n : ℤ) :
    Function.Injective ((m.coefficientCochainComplexMap hM hN f).f n) := by
  intro x y hxy
  apply (m.coefficientCochainComplexXEquiv hM n).injective
  apply Subtype.ext
  apply Finsupp.mapRange_injective _ (map_zero f) hf
  simpa using congrArg (fun z ↦ (m.coefficientCochainComplexXEquiv hN n z : P →₀ N)) hxy

/-- **Lifting coefficient vectors along an injective morphism.** A coefficient vector whose
coefficients on its support lie in the image of an injective morphism `f` of DG right modules is
the image of a coefficient vector of the same total degree under the coefficient map of `f`. -/
theorem exists_coefficientCochainComplexMap_f_eq {f : DGRightModuleHom hM hN}
    (hf : Function.Injective f) {n : ℤ} (x : (m.coefficientCochainComplex hN).X n)
    (hx : ∀ z ∈ (m.coefficientCochainComplexXEquiv hN n x : P →₀ N).support,
      (m.coefficientCochainComplexXEquiv hN n x : P →₀ N) z ∈ Set.range f) :
    ∃ x', (m.coefficientCochainComplexMap hM hN f).f n x' = x := by
  obtain ⟨g, hg⟩ : (m.coefficientCochainComplexXEquiv hN n x : P →₀ N) ∈
      Set.range (Finsupp.mapRange f (map_zero f)) := by
    rw [Finsupp.range_mapRange]
    intro z
    by_cases hz : z ∈ (m.coefficientCochainComplexXEquiv hN n x : P →₀ N).support
    · exact hx z hz
    · exact ⟨0, by rw [map_zero, Finsupp.notMem_support_iff.1 hz]⟩
  -- The preimage `g` has the right total degree, since applying `f` to every coefficient
  -- reflects degrees.
  have hgdeg : g ∈ rowFiniteTotalGrading ℳ ind n :=
    f.isHomogeneous_mapRange.mem_of_injective (Finsupp.mapRange_injective _ (map_zero f) hf)
      (by rw [add_zero, Finsupp.mapRange.linearMap_apply]
          exact hg ▸ (m.coefficientCochainComplexXEquiv hN n x).property)
  refine ⟨(m.coefficientCochainComplexXEquiv hM n).symm ⟨g, hgdeg⟩,
    (m.coefficientCochainComplexXEquiv hN n).injective (Subtype.ext ?_)⟩
  simpa using hg

end CoefficientMap

/-- For finite `P`, the finite-support/function equivalence intertwines the coefficient
differential with the original finite twisted differential. -/
theorem linearEquivFunOnFinite_coefficientDifferential [Fintype P] (f : P →₀ M) :
    Finsupp.linearEquivFunOnFinite R M P (m.coefficientDifferential hM f) =
      twistedDifferential (fun x y ↦ m.m x y) ℳ dM
        (Finsupp.linearEquivFunOnFinite R M P f) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single x α =>
    induction α using DirectSum.Decomposition.inductionOn ℳ with
    | zero => simp
    | @homogeneous q α =>
      rw [m.coefficientDifferential_single hM x α.property, Finsupp.linearEquivFunOnFinite_single,
        twistedDifferential_single (fun x y ↦ m.m x y) dM x α.property]
      ext y
      simp [Finsupp.single_apply, Pi.single_apply, Finsupp.sum_fintype, eq_comm]
    | add α β hα hβ => simp only [Finsupp.single_add, map_add, hα, hβ]

/-! ### Morphisms and homotopies of coefficient complexes -/

variable {Q : Type uP} {indQ : Q → ℤ} {m} {mQ : RowFiniteTwistingCocycle 𝒜 dA Q indQ}

/-- A degree-preserving map of coefficient vectors which commutes with the coefficient
differentials, as a morphism of coefficient complexes. -/
def coefficientCochainComplexHom (Φ : (P →₀ M) →ₗ[R] (Q →₀ M))
    (hΦ : LinearMap.IsHomogeneous Φ (rowFiniteTotalGrading ℳ ind) (rowFiniteTotalGrading ℳ indQ) 0)
    (hcomm : mQ.coefficientDifferential hM ∘ₗ Φ = Φ ∘ₗ m.coefficientDifferential hM) :
    m.coefficientCochainComplex hM ⟶ mQ.coefficientCochainComplex hM :=
  gradedCochainComplexHom Φ hΦ fun _ x ↦ LinearMap.congr_fun hcomm x

/-- The components of the morphism of a linear map are that linear map. -/
@[simp]
theorem coefficientCochainComplexXEquiv_coefficientCochainComplexHom_f_apply
    (Φ : (P →₀ M) →ₗ[R] (Q →₀ M))
    (hΦ : LinearMap.IsHomogeneous Φ (rowFiniteTotalGrading ℳ ind) (rowFiniteTotalGrading ℳ indQ) 0)
    (hcomm : mQ.coefficientDifferential hM ∘ₗ Φ = Φ ∘ₗ m.coefficientDifferential hM) (n : ℤ)
    (x : (m.coefficientCochainComplex hM).X n) :
    (mQ.coefficientCochainComplexXEquiv hM n
        (((coefficientCochainComplexHom hM Φ hΦ hcomm).f n).hom x) : Q →₀ M) =
      Φ (m.coefficientCochainComplexXEquiv hM n x) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply Φ hΦ
    (fun _ x ↦ LinearMap.congr_fun hcomm x) n x

/-- Two morphisms of coefficient complexes agree when their components agree on coefficient
vectors. -/
theorem coefficientCochainComplex_hom_ext
    {φ ψ : m.coefficientCochainComplex hM ⟶ mQ.coefficientCochainComplex hM}
    (h : ∀ n (x : (m.coefficientCochainComplex hM).X n),
      (mQ.coefficientCochainComplexXEquiv hM n ((φ.f n).hom x) : Q →₀ M) =
        mQ.coefficientCochainComplexXEquiv hM n ((ψ.f n).hom x)) : φ = ψ :=
  gradedCochainComplex_hom_ext h

/-- A linear map `H` of degree `-1` with `Φ = D ∘ H + H ∘ D + Ψ` is a homotopy between the
morphisms of coefficient complexes of `Φ` and `Ψ`. -/
def coefficientCochainComplexHomotopy {Φ Ψ : (P →₀ M) →ₗ[R] (Q →₀ M)}
    (hΦ : LinearMap.IsHomogeneous Φ (rowFiniteTotalGrading ℳ ind) (rowFiniteTotalGrading ℳ indQ) 0)
    (hΨ : LinearMap.IsHomogeneous Ψ (rowFiniteTotalGrading ℳ ind) (rowFiniteTotalGrading ℳ indQ) 0)
    (hcommΦ : mQ.coefficientDifferential hM ∘ₗ Φ = Φ ∘ₗ m.coefficientDifferential hM)
    (hcommΨ : mQ.coefficientDifferential hM ∘ₗ Ψ = Ψ ∘ₗ m.coefficientDifferential hM)
    (H : (P →₀ M) →ₗ[R] (Q →₀ M))
    (hH : LinearMap.IsHomogeneous H (rowFiniteTotalGrading ℳ ind) (rowFiniteTotalGrading ℳ indQ)
      (-1))
    (hΦΨ : Φ = mQ.coefficientDifferential hM ∘ₗ H + H ∘ₗ m.coefficientDifferential hM + Ψ) :
    Homotopy (coefficientCochainComplexHom hM Φ hΦ hcommΦ)
      (coefficientCochainComplexHom hM Ψ hΨ hcommΨ) :=
  gradedCochainComplexHomotopy hΦ hΨ (fun _ x ↦ LinearMap.congr_fun hcommΦ x)
    (fun _ x ↦ LinearMap.congr_fun hcommΨ x) H hH fun _ x ↦ LinearMap.congr_fun hΦΨ x

/-- The components of the homotopy of a linear map `H` are `H`. -/
theorem coefficientCochainComplexXEquiv_coefficientCochainComplexHomotopy_hom_apply
    {Φ Ψ : (P →₀ M) →ₗ[R] (Q →₀ M)}
    (hΦ : LinearMap.IsHomogeneous Φ (rowFiniteTotalGrading ℳ ind) (rowFiniteTotalGrading ℳ indQ) 0)
    (hΨ : LinearMap.IsHomogeneous Ψ (rowFiniteTotalGrading ℳ ind) (rowFiniteTotalGrading ℳ indQ) 0)
    (hcommΦ : mQ.coefficientDifferential hM ∘ₗ Φ = Φ ∘ₗ m.coefficientDifferential hM)
    (hcommΨ : mQ.coefficientDifferential hM ∘ₗ Ψ = Ψ ∘ₗ m.coefficientDifferential hM)
    (H : (P →₀ M) →ₗ[R] (Q →₀ M))
    (hH : LinearMap.IsHomogeneous H (rowFiniteTotalGrading ℳ ind) (rowFiniteTotalGrading ℳ indQ)
      (-1))
    (hΦΨ : Φ = mQ.coefficientDifferential hM ∘ₗ H + H ∘ₗ m.coefficientDifferential hM + Ψ)
    (p q : ℤ) (hpq : p + -1 = q) (x : (m.coefficientCochainComplex hM).X p) :
    (mQ.coefficientCochainComplexXEquiv hM q
        (((coefficientCochainComplexHomotopy hM hΦ hΨ hcommΦ hcommΨ H hH hΦΨ).hom p q).hom x) :
        Q →₀ M) =
      H (m.coefficientCochainComplexXEquiv hM p x) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHomotopy_hom_apply hΦ hΨ
    (fun _ x ↦ LinearMap.congr_fun hcommΦ x) (fun _ x ↦ LinearMap.congr_fun hcommΨ x) H hH
    (fun _ x ↦ LinearMap.congr_fun hΦΨ x) p q hpq x

end RowFiniteTwistingCocycle

end TauCeti
