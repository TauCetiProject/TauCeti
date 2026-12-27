/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.TensorDerivation
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.TensorGrading.Cocharacter
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Product
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.RightRigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.Tensor.Generator
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
import TauCeti.Algebra.DirectSum.Component
import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.Eigenspace.IntCast
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Cocharacters from tensor derivations with integral eigenvalues

Let `H` be a bialgebra over a commutative semiring `R` and `D` a tensor derivation of scalar
extension `ω_A : M ↦ A ⊗[R] M` on the finite `H`-comodules, where `A` is a commutative
`R`-algebra containing `ℚ`. By naturality and the Leibniz rule, the eigenspaces of `D` for integral
eigenvalues are preserved by morphisms of comodules, and a tensor product of eigenvectors for `m`
and `n` is an eigenvector for `m + n`. When these eigenspaces span every `A ⊗[R] M`, they form a
tensor grading (`TauCeti.TensorGrading.ofTensorDerivation`).

For a flat Hopf algebra over a noetherian ring, a tensor grading is the same as a cocharacter, so
such a `D` integrates to a unique cocharacter `t ↦ t ^ D` of the base change of `Spec H` to `A`: its
weight space for `n` is the eigenspace of `D` for `n`
(`TauCeti.Tannaka.existsUnique_cocharacterWeightSpace_eq_eigenspace`).

Over a field `k`, the hypothesis on `D` need only be checked on one tensor generator
(`TauCeti.Tannaka.iSup_eigenspace_intCast_eq_top_of_isTensorGenerator`). More generally, for a
subgroup `Γ` of the additive group of `k`, the condition that `A ⊗[k] M` is spanned by eigenvectors
with eigenvalues in `Γ` passes to tensor products, duals, finite direct sums, subobjects and
quotients. On the dual, `D` is minus the transpose, because evaluation is a morphism to the tensor
unit, where `D` vanishes.

This is how the Hodge–Tate cocharacter arises from the Sen operator of a `p`-adic Galois
representation, which is natural in the representation and satisfies the Leibniz rule: it is
diagonalizable with integral eigenvalues when the representation is Hodge–Tate.

## Main declarations

* `TauCeti.TensorGrading.ofTensorDerivation`: the tensor grading by integral eigenspaces.
* `TauCeti.Tannaka.iSup_eigenspace_eq_top_of_isTensorGenerator` and
  `TauCeti.Tannaka.iSup_eigenspace_intCast_eq_top_of_isTensorGenerator`: that the eigenvalues lie in
  a subgroup `Γ`, or are integral, can be tested on a tensor generator.
* `TauCeti.Tannaka.existsUnique_cocharacterWeightSpace_eq_eigenspace`: the cocharacter `t ↦ t ^ D`.
* `TauCeti.Tannaka.existsUnique_cocharacterWeightSpace_eq_eigenspace_of_isTensorGenerator`: the
  cocharacter `t ↦ t ^ D` under the condition on one tensor generator.

## References

* S. Sen, *Continuous cohomology and `p`-adic Galois representations*, Invent. Math. 62 (1980),
  for the operator, and J.-P. Serre, *Groupes algébriques associés aux modules de Hodge–Tate*,
  Astérisque 65 (1979), for the resulting cocharacter.
* P. Deligne and J. S. Milne, *Tannakian categories*, Proposition 2.20 for tensor generators.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct LaurentPolynomial
open TensorProduct

namespace TauCeti

universe u v

section Leibniz

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Bialgebra R H]
  {A : Type u} [CommSemiring A] [Algebra R A] (D : Tannaka.tensorDerivations R H A)

private theorem apply_baseChange {M N : FGComoduleCat.{u, v, u} R H} (g : M ⟶ N) (x : A ⊗[R] M) :
    D.val N (g.hom.toLinearMap.baseChange A x) = g.hom.toLinearMap.baseChange A (D.val M x) :=
  (LinearMap.congr_fun ((Tannaka.mem_tensorDerivations_iff.1 D.property).1 g) x).symm

private theorem apply_distribBaseChange_symm {M N : FGComoduleCat.{u, v, u} R H}
    (x : A ⊗[R] M) (y : A ⊗[R] N) :
    D.val (M ⊗ N : FGComoduleCat R H)
        ((AlgebraTensorModule.distribBaseChange R A M N).symm (x ⊗ₜ[A] y)) =
      (AlgebraTensorModule.distribBaseChange R A M N).symm
        (D.val M x ⊗ₜ[A] y + x ⊗ₜ[A] D.val N y) :=
  (LinearMap.congr_fun ((Tannaka.mem_tensorDerivations_iff.1 D.property).2.1 M N) (x ⊗ₜ y)).symm

end Leibniz

section Grading

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Bialgebra R H]
  {A : Type u} [CommRing A] [Algebra R A] (D : Tannaka.tensorDerivations R H A)

private theorem baseChange_mem_eigenspace {M N : FGComoduleCat.{u, v, u} R H} (g : M ⟶ N)
    {a : A} {x : A ⊗[R] M} (hx : x ∈ (D.val M).eigenspace a) :
    g.hom.toLinearMap.baseChange A x ∈ (D.val N).eigenspace a := by
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  rw [apply_baseChange, hx, map_smul]

private theorem distribBaseChange_symm_mem_eigenspace {M N : FGComoduleCat.{u, v, u} R H}
    {a b : A} {x : A ⊗[R] M} {y : A ⊗[R] N} (hx : x ∈ (D.val M).eigenspace a)
    (hy : y ∈ (D.val N).eigenspace b) :
    (AlgebraTensorModule.distribBaseChange R A M N).symm (x ⊗ₜ[A] y) ∈
      Module.End.eigenspace (D.val (M ⊗ N : FGComoduleCat R H)) (a + b) := by
  rw [Module.End.mem_eigenspace_iff] at hx hy ⊢
  rw [apply_distribBaseChange_symm, hx, hy, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    ← add_smul, map_smul]

/-- The tensor grading of scalar extension to `A` by the eigenspaces of a tensor derivation `D` for
integral eigenvalues, when these span every scalar extension. The `ℚ`-algebra structure on `A` makes
the eigenspaces for distinct integers independent. -/
def TensorGrading.ofTensorDerivation [Algebra ℚ A]
    (h : ∀ M, ⨆ n : ℤ, (D.val M).eigenspace (n : A) = ⊤) : TensorGrading.{u, v} R H A where
  piece M n := (D.val M).eigenspace n
  isInternal M := by
    let _ := Module.compHom (A ⊗[R] M) (algebraMap ℚ A)
    have : HasUniqueDiv (A ⊗[R] M) := .of_module_rat _
    exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (D.val M).iSupIndep_eigenspace_intCast (h M)
  map_mem g _ _ hx := baseChange_mem_eigenspace D g hx
  tmul_mem hx hy := by
    rw [Int.cast_add]
    exact distribBaseChange_symm_mem_eigenspace D hx hy

/-- The piece of degree `n` of the tensor grading of `D` is the eigenspace of `D` for `n`. -/
@[simp]
theorem TensorGrading.piece_ofTensorDerivation [Algebra ℚ A]
    (h : ∀ M, ⨆ n : ℤ, (D.val M).eigenspace (n : A) = ⊤) (M : FGComoduleCat.{u, v, u} R H)
    (n : ℤ) : (ofTensorDerivation D h).piece M n = (D.val M).eigenspace (n : A) :=
  (rfl)

end Grading

section Generator

variable {k A : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] (D : Tannaka.tensorDerivations k H A) (Γ : AddSubgroup k)

omit [Ring H] [HopfAlgebra k H] in
/-- Eigenspaces for eigenvalues in a field contained in the scalars are independent: they are
eigenspaces over that field. -/
private theorem iSupIndep_eigenspace_algebraMap {V : Type*} [AddCommGroup V] [Module A V]
    (f : Module.End A V) : iSupIndep fun c : Γ ↦ f.eigenspace (algebraMap k A c) := by
  let := Module.compHom V (algebraMap k A)
  have : IsScalarTower k A V := .of_algebraMap_smul fun _ _ ↦ rfl
  have hE (c : Γ) : (f.eigenspace (algebraMap k A c)).restrictScalars k =
      Module.End.eigenspace (f.restrictScalars k) (c : k) := by
    ext v
    simp
  intro c
  simpa [← Submodule.disjoint_restrictScalars_iff k, hE] using
    (Module.End.eigenspaces_iSupIndep (f.restrictScalars k)).comp Subtype.val_injective c

/-- The eigenspaces of `D M` for eigenvalues in `Γ` span `A ⊗[k] M`. -/
private def IsSpanned (M : FGComoduleCat.{u, v, u} k H) : Prop :=
  ⨆ c : Γ, (D.val M).eigenspace (algebraMap k A c) = ⊤

variable {D Γ}

private theorem IsSpanned.tensorUnit : IsSpanned D Γ (𝟙_ (FGComoduleCat.{u, v, u} k H)) :=
  eq_top_iff.2 fun x _ ↦ Submodule.mem_iSup_of_mem 0 <| Module.End.mem_eigenspace_iff.2 <| by
    simp

private theorem IsSpanned.tensorObj {M N : FGComoduleCat.{u, v, u} k H} (hM : IsSpanned D Γ M)
    (hN : IsSpanned D Γ N) : IsSpanned D Γ (M ⊗ N) := by
  let e := AlgebraTensorModule.distribBaseChange k A M N
  have h : (⊤ : Submodule A ((A ⊗[k] M) ⊗[A] (A ⊗[k] N))) ≤
      (⨆ c : Γ, (D.val (M ⊗ N)).eigenspace (algebraMap k A c)).comap e.symm.toLinearMap := by
    rw [← TensorProduct.map₂_mk_top_top_eq_top, ← hM, ← hN, Submodule.map₂_iSup_left]
    simp only [Submodule.map₂_iSup_right]
    refine iSup_le fun i ↦ iSup_le fun j ↦ Submodule.map₂_le.2 fun x hx y hy ↦ ?_
    refine Submodule.mem_iSup_of_mem (i + j) ?_
    rw [AddSubgroup.coe_add, map_add]
    exact distribBaseChange_symm_mem_eigenspace D hx hy
  refine eq_top_iff.2 fun x _ ↦ ?_
  simpa using h (Submodule.mem_top (x := e x))

private theorem IsSpanned.tensorPow {M : FGComoduleCat.{u, v, u} k H} (hM : IsSpanned D Γ M) :
    ∀ n, IsSpanned D Γ (tensorPow M n)
  | 0 => .tensorUnit
  | n + 1 => hM.tensorObj (hM.tensorPow n)

private theorem IsSpanned.of_epi {M N : FGComoduleCat.{u, v, u} k H} (hM : IsSpanned D Γ M)
    (g : M ⟶ N) [Epi g] : IsSpanned D Γ N := by
  have hg : Function.Surjective (g.hom.toLinearMap.baseChange A) :=
    LinearMap.lTensor_surjective A (FGComoduleCat.surjective_of_epi g)
  rw [IsSpanned, eq_top_iff, ← LinearMap.range_eq_top.2 hg, LinearMap.range_eq_map, ← hM,
    Submodule.map_iSup]
  exact iSup_mono fun n ↦ Submodule.map_le_iff_le_comap.2 fun x hx ↦
    baseChange_mem_eigenspace D g hx

private theorem IsSpanned.biproduct {ι : Type} [Finite ι] {F : ι → FGComoduleCat.{u, v, u} k H}
    (hF : ∀ j, IsSpanned D Γ (F j)) : IsSpanned D Γ (⨁ F) := by
  have := Fintype.ofFinite ι
  refine eq_top_iff.2 fun x _ ↦ ?_
  have hx : x = ∑ j, (biproduct.ι F j).hom.toLinearMap.baseChange A
      ((biproduct.π F j).hom.toLinearMap.baseChange A x) := by
    have h : ∑ j, (biproduct.ι F j).hom.toLinearMap ∘ₗ (biproduct.π F j).hom.toLinearMap =
        LinearMap.id :=
      LinearMap.ext fun m ↦ by
        rw [LinearMap.sum_apply]
        exact (FGComoduleCat.sum_apply Finset.univ _ m).symm.trans
          (ConcreteCategory.congr_hom (biproduct.total (f := F)) m)
    simpa [LinearMap.baseChange_sum, LinearMap.baseChange_comp] using
      (LinearMap.congr_fun (congrArg (LinearMap.baseChange A) h) x).symm
  rw [hx]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hj : ⨆ c : Γ, (D.val (F j)).eigenspace (algebraMap k A c) ≤
      (⨆ c : Γ, (D.val (⨁ F)).eigenspace (algebraMap k A c)).comap
        ((biproduct.ι F j).hom.toLinearMap.baseChange A) :=
    iSup_le fun n y hy ↦ Submodule.mem_iSup_of_mem n (baseChange_mem_eigenspace D _ hy)
  exact hj (hF j ▸ Submodule.mem_top)

private theorem IsSpanned.of_mono {M N : FGComoduleCat.{u, v, u} k H}
    (hN : IsSpanned D Γ N) (g : M ⟶ N) [Mono g] : IsSpanned D Γ M := by
  let φ := g.hom.toLinearMap.baseChange A
  have hφ : Function.Injective φ :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (FGComoduleCat.injective_of_mono g)
  have hinv : Set.MapsTo (D.val N) (LinearMap.range φ) (LinearMap.range φ) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨D.val M x, (apply_baseChange D g x).symm⟩
  have hinf := (LinearMap.range φ).inf_iSup_eigenspace_algebraMap hinv fun c : Γ ↦ (c : k)
  rw [IsSpanned] at hN
  rw [hN, inf_top_eq] at hinf
  refine Submodule.map_injective_of_injective hφ ?_
  rw [Submodule.map_top, Submodule.map_iSup, hinf]
  refine iSup_congr fun c ↦ le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, baseChange_mem_eigenspace D g hx⟩
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    refine ⟨x, Module.End.mem_eigenspace_iff.2 (hφ ?_), rfl⟩
    rw [← apply_baseChange, Module.End.mem_eigenspace_iff.1 hx, map_smul]

/-- On the dual of `M`, a tensor derivation is minus the transpose of its component at `M`. -/
private theorem baseChangeEvaluation_apply (M : FGComoduleCat.{u, v, u} k H)
    (f : A ⊗[k] (Module.Dual k M)) (x : A ⊗[k] M) :
    Module.Dual.baseChangeEvaluation (D.val (FGComoduleCat.dual k H M) f) x =
      -Module.Dual.baseChangeEvaluation f (D.val M x) := by
  have h := apply_baseChange D (FGComoduleCat.dualEvaluation k H M)
    ((AlgebraTensorModule.distribBaseChange k A _ _).symm (f ⊗ₜ x))
  rw [Tannaka.tensorDerivations_apply_tensorUnit, apply_distribBaseChange_symm,
    FGComoduleCat.dualEvaluation_toLinearMap, map_add, map_add, LinearMap.zero_apply,
    ← AlgebraTensorModule.tmulBaseChange_apply, ← AlgebraTensorModule.tmulBaseChange_apply] at h
  have h' := (congrArg₂ (· + ·)
    (Module.Dual.baseChange_contractLeft_tmulBaseChange (D.val (FGComoduleCat.dual k H M) f) x)
    (Module.Dual.baseChange_contractLeft_tmulBaseChange f (D.val M x))).symm.trans h.symm
  rw [← TensorProduct.add_tmul] at h'
  exact eq_neg_of_add_eq_zero_left (by simpa using congrArg (TensorProduct.rid k A) h')

/-- A functional on `A ⊗[k] M` is a finite sum of its restrictions to the eigenspaces of `D M`,
which are eigenvectors for the opposite eigenvalues. -/
private theorem IsSpanned.rightDual {M : FGComoduleCat.{u, v, u} k H}
    (hM : IsSpanned D Γ M) : IsSpanned D Γ Mᘁ := by
  classical
  rw [FGComoduleCat.rightDual_eq_dual]
  let E (c : Γ) := (D.val M).eigenspace (algebraMap k A c)
  let _ : DirectSum.Decomposition E := (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_eigenspace_algebraMap Γ (D.val M)) hM).chooseDecomposition
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := A ⊗[k] M)
  let s := S.biUnion fun w ↦ (DirectSum.decompose E w).support
  have hs : ∑ c ∈ s, homogeneousComponent E c = LinearMap.id :=
    LinearMap.ext_on hS fun w hw ↦ by
      rw [LinearMap.sum_apply, LinearMap.id_apply]
      simp only [homogeneousComponent_apply]
      conv_rhs => rw [← DirectSum.sum_support_decompose E w]
      refine (Finset.sum_subset (Finset.subset_biUnion_of_mem _ hw) fun c _ hc ↦ ?_).symm
      rw [DFinsupp.notMem_support_iff.1 hc, Submodule.coe_zero]
  have hcomp (c : Γ) (x : A ⊗[k] M) :
      homogeneousComponent E c (D.val M x) = algebraMap k A c • homogeneousComponent E c x := by
    induction x using DirectSum.Decomposition.inductionOn E with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | @homogeneous m x =>
      rw [Module.End.mem_eigenspace_iff.1 x.property, map_smul]
      obtain rfl | h := eq_or_ne m c
      · rfl
      · rw [homogeneousComponent_apply_of_mem_ne E x.property h, smul_zero, smul_zero]
  let e := Module.Dual.baseChangeEvaluationEquiv (R := k) (A := A) (M := M)
  refine eq_top_iff.2 fun ξ _ ↦ ?_
  have hξ : ξ = ∑ c ∈ s, e.symm (e ξ ∘ₗ homogeneousComponent E c) := e.injective <| by
    refine LinearMap.ext fun x ↦ ?_
    simpa only [map_sum, e.apply_symm_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.id_apply] using (congrArg (e ξ) (LinearMap.congr_fun hs x)).symm
  rw [hξ]
  refine Submodule.sum_mem _ fun c _ ↦ Submodule.mem_iSup_of_mem (-c) <|
    Module.End.mem_eigenspace_iff.2 <| e.injective <| LinearMap.ext fun x ↦ ?_
  have h := baseChangeEvaluation_apply (D := D) M (e.symm (e ξ ∘ₗ homogeneousComponent E c)) x
  simp only [← Module.Dual.baseChangeEvaluationEquiv_apply] at h
  refine h.trans ?_
  rw [map_smul]
  simp [e, hcomp, Algebra.smul_def]

end Generator

namespace Tannaka

/-- **Eigenvalues can be tested on a tensor generator.** Let `D` be a tensor derivation of scalar
extension from a field `k` to a commutative `k`-algebra `A`, and let `Γ` be a subgroup of the
additive group of `k`. If the eigenspaces of `D X` for eigenvalues in `Γ` span `A ⊗[k] X` for a
tensor generator `X`, then those of `D M` span `A ⊗[k] M` for every finite comodule `M`. -/
theorem iSup_eigenspace_eq_top_of_isTensorGenerator {k A : Type u} [Field k] {H : Type v}
    [Ring H] [HopfAlgebra k H] [CommRing A] [Algebra k A] (D : tensorDerivations k H A)
    (Γ : AddSubgroup k) {X : FGComoduleCat.{u, v, u} k H} (hX : IsTensorGenerator X)
    (h : ⨆ c : Γ, (D.val X).eigenspace (algebraMap k A c) = ⊤)
    (M : FGComoduleCat.{u, v, u} k H) :
    ⨆ c : Γ, (D.val M).eigenspace (algebraMap k A c) = ⊤ := by
  obtain ⟨ι, _, a, b, Z, i, p, _, _⟩ := (isTensorGenerator_iff X).1 hX M
  have h : IsSpanned D Γ X := h
  exact ((IsSpanned.biproduct fun j ↦
    (h.tensorPow (a j)).tensorObj (h.rightDual.tensorPow (b j))).of_mono i).of_epi p

/-- **Integrality can be tested on a tensor generator.** If the eigenspaces of `D X` for integral
eigenvalues span `A ⊗[k] X` for a tensor generator `X`, then those of `D M` span `A ⊗[k] M` for
every finite comodule `M`. -/
theorem iSup_eigenspace_intCast_eq_top_of_isTensorGenerator {k A : Type u} [Field k] {H : Type v}
    [Ring H] [HopfAlgebra k H] [CommRing A] [Algebra k A] (D : tensorDerivations k H A)
    {X : FGComoduleCat.{u, v, u} k H} (hX : IsTensorGenerator X)
    (h : ⨆ n : ℤ, (D.val X).eigenspace (n : A) = ⊤) (M : FGComoduleCat.{u, v, u} k H) :
    ⨆ n : ℤ, (D.val M).eigenspace (n : A) = ⊤ := by
  -- The integral eigenvalues are those in the image of `ℤ` in `k`.
  have key (N : FGComoduleCat.{u, v, u} k H) :
      ⨆ n : ℤ, (D.val N).eigenspace (n : A) =
        ⨆ c : (Int.castAddHom k).range, (D.val N).eigenspace (algebraMap k A c) := by
    rw [← (Int.castAddHom k).rangeRestrict_surjective.iSup_comp]
    simp
  rw [key] at h ⊢
  exact iSup_eigenspace_eq_top_of_isTensorGenerator D _ hX h M

/-- **The cocharacter `t ↦ t ^ D`.** Let `H` be a flat Hopf algebra over a noetherian ring `k`, and
let `D` be a tensor derivation of scalar extension to a commutative `k`-algebra `A` containing `ℚ`.
If the eigenspaces of `D` for integral eigenvalues span the scalar extension of every finite
comodule, there is a unique cocharacter of the base change of `Spec H` to `A` whose weight space for
`n` on each `A ⊗[k] M` is the eigenspace of `D M` for `n`. -/
theorem existsUnique_cocharacterWeightSpace_eq_eigenspace {k H A : Type u} [CommRing k]
    [IsNoetherianRing k] [Semiring H] [HopfAlgebra k H] [Module.Flat k H] [CommRing A] [Algebra k A]
    [Algebra ℚ A] (D : tensorDerivations k H A)
    (h : ∀ M, ⨆ n : ℤ, (D.val M).eigenspace (n : A) = ⊤) :
    ∃! μ : A ⊗[k] H →ₐc[A] A[T;T⁻¹], ∀ (M : FGComoduleCat.{u, u, u} k H) (n : ℤ),
      letI := Comodule.baseChange (R := k) (H := H) (M := M) A
      μ.cocharacterWeightSpace (A ⊗[k] M) n = (D.val M).eigenspace (n : A) := by
  refine ⟨(TensorGrading.ofTensorDerivation D h).toCocharacter, fun M n ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [TensorGrading.cocharacterWeightSpace_toCocharacter, TensorGrading.piece_ofTensorDerivation]
  · rw [← TensorGrading.toCocharacter_ofCocharacter μ]
    congr 1
    refine TensorGrading.ext_of_le fun M n ↦ ?_
    rw [TensorGrading.piece_ofCocharacter, hμ, TensorGrading.piece_ofTensorDerivation]

/-- **The cocharacter `t ↦ t ^ D`, from one tensor generator.** Let `D` be a tensor derivation of
scalar extension from a field `k` of characteristic zero to a commutative `k`-algebra `A`, for a
Hopf algebra `H` over `k`. If the eigenspaces of `D X` for integral eigenvalues span `A ⊗[k] X` for
a tensor generator `X`, there is a unique cocharacter of the base change of `Spec H` to `A` whose
weight space for `n` on each `A ⊗[k] M` is the eigenspace of `D M` for `n`. -/
theorem existsUnique_cocharacterWeightSpace_eq_eigenspace_of_isTensorGenerator {k H A : Type u}
    [Field k] [CharZero k] [Ring H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
    (D : tensorDerivations k H A) {X : FGComoduleCat.{u, u, u} k H} (hX : IsTensorGenerator X)
    (h : ⨆ n : ℤ, (D.val X).eigenspace (n : A) = ⊤) :
    ∃! μ : A ⊗[k] H →ₐc[A] A[T;T⁻¹], ∀ (M : FGComoduleCat.{u, u, u} k H) (n : ℤ),
      letI := Comodule.baseChange (R := k) (H := H) (M := M) A
      μ.cocharacterWeightSpace (A ⊗[k] M) n = (D.val M).eigenspace (n : A) :=
  letI := Algebra.compHom A (algebraMap ℚ k)
  existsUnique_cocharacterWeightSpace_eq_eigenspace D
    (iSup_eigenspace_intCast_eq_top_of_isTensorGenerator D hX h)

end Tannaka

end TauCeti
