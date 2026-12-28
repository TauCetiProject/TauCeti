/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.TensorDerivation
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.TensorGrading.Cocharacter
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Product
public import TauCeti.CategoryTheory.Monoidal.Rigid.Tensor.Generator
import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.TensorDerivation.Dual
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Module.GradedModule.Dual.Basic
import TauCeti.LinearAlgebra.Eigenspace.IntCast
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# Cocharacters from tensor derivations with spanning integral eigenspaces

Let `H` be a bialgebra over a commutative semiring `R` and `D` a tensor derivation of scalar
extension `ω_A : M ↦ A ⊗[R] M` on the finite `H`-comodules, where `A` is a commutative
`R`-algebra containing `ℚ`. By naturality and the Leibniz rule, the eigenspaces of `D` for integral
eigenvalues are preserved by morphisms of comodules, and the tensor product of elements of the
eigenspaces for `m` and `n` lies in the eigenspace for `m + n`. When these eigenspaces span every
`A ⊗[R] M`, they form a tensor grading (`TauCeti.TensorGrading.ofTensorDerivation`).

For a flat Hopf algebra over a noetherian ring, a tensor grading is the same as a cocharacter, so
such a `D` integrates to a unique cocharacter `t ↦ t ^ D`, that is, a unique morphism of bialgebras
`A ⊗[R] H →ₐc[A] A[T;T⁻¹]` whose weight space for `n` is the eigenspace of `D` for `n`
(`TauCeti.Tannaka.existsUnique_cocharacterWeightSpace_eq_eigenspace`).

Over a field `k`, the hypothesis on `D` need only be checked on one tensor generator
(`TauCeti.Tannaka.iSup_eigenspace_intCast_eq_top_of_isTensorGenerator`). More generally, let `A` be
an algebra over a second field `L`, for example `L = A` when `A` is a field, and let `Γ` be a
subgroup of the additive group of `L`. The condition that `A ⊗[k] M` is spanned by eigenvectors with
eigenvalues in `Γ` passes to tensor products, duals, finite direct sums, subobjects and quotients.
On the dual, `D` is minus the transpose
(`TauCeti.Tannaka.baseChangeEvaluation_tensorDerivations_dual`).

This is how the Hodge–Tate cocharacter arises from the Sen operator of a `p`-adic Galois
representation, which is natural in the representation and satisfies the Leibniz rule: it is
diagonalizable with integral eigenvalues when the representation is Hodge–Tate.

## Main declarations

* `TauCeti.TensorGrading.ofTensorDerivation`: the tensor grading by integral eigenspaces.
* `TauCeti.Tannaka.iSup_eigenspace_eq_top_of_isTensorGenerator` and
  `TauCeti.Tannaka.iSup_eigenspace_intCast_eq_top_of_isTensorGenerator`: that the eigenspaces for
  eigenvalues in a subgroup `Γ`, or for integral eigenvalues, span can be tested on a tensor
  generator.
* `TauCeti.Tannaka.existsUnique_cocharacterWeightSpace_eq_eigenspace`: the cocharacter `t ↦ t ^ D`.
* `TauCeti.Tannaka.existsUnique_cocharacterWeightSpace_eq_eigenspace_of_isTensorGenerator`: the
  cocharacter `t ↦ t ^ D` under the condition on one tensor generator.

## References

* S. Sen, *Continuous cohomology and `p`-adic Galois representations*, Invent. Math. 62 (1980),
  for the operator, and J.-P. Serre, *Groupes algébriques associés aux modules de Hodge–Tate*,
  Astérisque 65 (1979), for the resulting cocharacter.
* B. Lawrence and W. Sawin, *The Shafarevich conjecture for hypersurfaces in abelian varieties*,
  arXiv:2004.09046v5, proof of Lemma 3.14, p. 26, for obtaining a cocharacter of the Zariski closure
  of the image of a Hodge–Tate representation from the Tannakian category that it generates.
* P. Deligne and J. S. Milne, *Tannakian categories*, Proposition 2.20 for tensor generators.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct LaurentPolynomial
open TensorProduct

namespace TauCeti

universe u v

section Grading

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Bialgebra R H]
  {A : Type u} [CommRing A] [Algebra R A] (D : Tannaka.tensorDerivations R H A)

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
  map_mem g _ _ hx := Tannaka.baseChange_mem_eigenspace_tensorDerivations D g hx
  tmul_mem hx hy := by
    rw [Int.cast_add]
    exact Tannaka.distribBaseChange_symm_tmul_mem_eigenspace_tensorDerivations D hx hy

/-- The piece of degree `n` of the tensor grading of `D` is the eigenspace of `D` for `n`. -/
@[simp]
theorem TensorGrading.piece_ofTensorDerivation [Algebra ℚ A]
    (h : ∀ M, ⨆ n : ℤ, (D.val M).eigenspace (n : A) = ⊤) (M : FGComoduleCat.{u, v, u} R H)
    (n : ℤ) : (ofTensorDerivation D h).piece M n = (D.val M).eigenspace (n : A) :=
  (rfl)

end Grading

section Generator

variable {k A : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] {L : Type*} [Field L] [Algebra L A]
  (D : Tannaka.tensorDerivations k H A) (Γ : AddSubgroup L)

/-- The eigenspaces of `D M` for eigenvalues in `Γ` span `A ⊗[k] M`. -/
private def IsSpanned (M : FGComoduleCat.{u, v, u} k H) : Prop :=
  ⨆ c : Γ, (D.val M).eigenspace (algebraMap L A c) = ⊤

variable {D Γ}

private theorem IsSpanned.tensorUnit : IsSpanned D Γ (𝟙_ (FGComoduleCat.{u, v, u} k H)) :=
  eq_top_iff.2 fun x _ ↦ Submodule.mem_iSup_of_mem 0 <| Module.End.mem_eigenspace_iff.2 <| by
    simp

private theorem IsSpanned.tensorObj {M N : FGComoduleCat.{u, v, u} k H} (hM : IsSpanned D Γ M)
    (hN : IsSpanned D Γ N) : IsSpanned D Γ (M ⊗ N) := by
  let e := AlgebraTensorModule.distribBaseChange k A M N
  have h : (⊤ : Submodule A ((A ⊗[k] M) ⊗[A] (A ⊗[k] N))) ≤
      (⨆ c : Γ, (D.val (M ⊗ N)).eigenspace (algebraMap L A c)).comap e.symm.toLinearMap := by
    rw [← TensorProduct.map₂_mk_top_top_eq_top, ← hM, ← hN, Submodule.map₂_iSup_left]
    simp only [Submodule.map₂_iSup_right]
    refine iSup_le fun i ↦ iSup_le fun j ↦ Submodule.map₂_le.2 fun x hx y hy ↦ ?_
    refine Submodule.mem_iSup_of_mem (i + j) ?_
    rw [AddSubgroup.coe_add, map_add]
    exact Tannaka.distribBaseChange_symm_tmul_mem_eigenspace_tensorDerivations D hx hy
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
  exact iSup_mono fun c ↦ Submodule.map_le_iff_le_comap.2 fun _ hx ↦
    Tannaka.baseChange_mem_eigenspace_tensorDerivations D g hx

private theorem IsSpanned.biproduct {ι : Type} [Finite ι] {F : ι → FGComoduleCat.{u, v, u} k H}
    (hF : ∀ j, IsSpanned D Γ (F j)) : IsSpanned D Γ (⨁ F) := by
  have := Fintype.ofFinite ι
  refine eq_top_iff.2 fun x _ ↦ ?_
  have hx : x = ∑ j, (biproduct.ι F j).hom.toLinearMap.baseChange A
      ((biproduct.π F j).hom.toLinearMap.baseChange A x) :=
    ((forget₂ (FGComoduleCat.{u, v, u} k H) (ModuleCat.{u} k) ⋙
      tensorLeft (ModuleCat.of k A)).sum_map_ι_map_π_apply F x).symm
  rw [hx]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hj : ⨆ c : Γ, (D.val (F j)).eigenspace (algebraMap L A c) ≤
      (⨆ c : Γ, (D.val (⨁ F)).eigenspace (algebraMap L A c)).comap
        ((biproduct.ι F j).hom.toLinearMap.baseChange A) :=
    iSup_le fun c _ hy ↦ Submodule.mem_iSup_of_mem c
      (Tannaka.baseChange_mem_eigenspace_tensorDerivations D _ hy)
  exact hj (hF j ▸ Submodule.mem_top)

private theorem IsSpanned.of_mono {M N : FGComoduleCat.{u, v, u} k H}
    (hN : IsSpanned D Γ N) (g : M ⟶ N) [Mono g] : IsSpanned D Γ M := by
  let φ := g.hom.toLinearMap.baseChange A
  have hφ : Function.Injective φ :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (FGComoduleCat.injective_of_mono g)
  have hinv : Set.MapsTo (D.val N) (LinearMap.range φ) (LinearMap.range φ) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨D.val M x, (Tannaka.tensorDerivations_apply_baseChange D g x).symm⟩
  have hinf := (LinearMap.range φ).inf_iSup_eigenspace_algebraMap hinv fun c : Γ ↦ (c : L)
  rw [IsSpanned] at hN
  rw [hN, inf_top_eq] at hinf
  refine Submodule.map_injective_of_injective hφ ?_
  rw [Submodule.map_top, Submodule.map_iSup, hinf]
  exact iSup_congr fun c ↦ map_genEigenspace_eq_of_intertwine hφ
    (fun x ↦ (Tannaka.tensorDerivations_apply_baseChange D g x).symm) (algebraMap L A c) 1

/-- The eigenspaces of `D M` grade `A ⊗[k] M`, and a functional of degree `c` for the dual grading
lies in the eigenspace for `c`, as it vanishes on the eigenspaces for eigenvalues other than
`-c`. -/
private theorem IsSpanned.rightDual {M : FGComoduleCat.{u, v, u} k H}
    (hM : IsSpanned D Γ M) : IsSpanned D Γ Mᘁ := by
  classical
  rw [FGComoduleCat.rightDual_eq_dual]
  let G : InternalGrading A (A ⊗[k] M) Γ :=
    ⟨fun c ↦ (D.val M).eigenspace (algebraMap L A c),
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (((D.val M).iSupIndep_eigenspace_algebraMap L).comp Subtype.val_injective) hM⟩
  let e := Module.Dual.baseChangeEvaluationEquiv (R := k) (A := A) (M := M)
  have hD := G.finite_dualPiece_ne_bot G.finite_piece_ne_bot
  have hG : ⨆ c, G.dualPiece c = ⊤ :=
    (iSup_congr (G.dual_piece hD)).symm.trans (G.dual hD).isInternal.submodule_iSup_eq_top
  rw [IsSpanned, eq_top_iff, ← e.symm.range, LinearMap.range_eq_map, ← hG, Submodule.map_iSup]
  refine iSup_mono fun c ↦ Submodule.map_le_iff_le_comap.2 fun φ hφ ↦
    Module.End.mem_eigenspace_iff.2 <| e.injective <| LinearMap.ext fun x ↦ ?_
  have hφD : -φ (D.val M x) = algebraMap L A c • φ x := by
    induction x using G.isInternal.induction with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, neg_add, hx, hy, map_add, smul_add]
    | mem q x hx =>
      rw [Module.End.mem_eigenspace_iff.1 hx, map_smul]
      obtain rfl | hq := eq_or_ne q (-c)
      · simp
      · rw [(G.mem_dualPiece_iff c φ).1 hφ q x hx hq, smul_zero, smul_zero, neg_zero]
  have h := Tannaka.baseChangeEvaluation_tensorDerivations_dual D M (e.symm φ) x
  simp only [← Module.Dual.baseChangeEvaluationEquiv_apply] at h
  refine h.trans ?_
  rw [map_smul, LinearMap.smul_apply]
  simpa only [e, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] using hφD

end Generator

namespace Tannaka

/-- **Spanning by eigenspaces can be tested on a tensor generator.** Let `D` be a tensor derivation
of scalar extension from a field `k` to a commutative `k`-algebra `A`, and let `Γ` be a subgroup of
the additive group of a field `L` over which `A` is also an algebra, for example `L = k`, or `L = A`
if `A` is a field. If the eigenspaces of `D X` for eigenvalues in `Γ` span `A ⊗[k] X` for a
tensor generator `X`, then those of `D M` span `A ⊗[k] M` for every finite comodule `M`. -/
theorem iSup_eigenspace_eq_top_of_isTensorGenerator {k A : Type u} [Field k] {H : Type v}
    [Ring H] [HopfAlgebra k H] [CommRing A] [Algebra k A] {L : Type*} [Field L] [Algebra L A]
    (D : tensorDerivations k H A) (Γ : AddSubgroup L) {X : FGComoduleCat.{u, v, u} k H}
    (hX : IsTensorGenerator X)
    (h : ⨆ c : Γ, (D.val X).eigenspace (algebraMap L A c) = ⊤)
    (M : FGComoduleCat.{u, v, u} k H) :
    ⨆ c : Γ, (D.val M).eigenspace (algebraMap L A c) = ⊤ := by
  obtain ⟨ι, _, a, b, Z, i, p, _, _⟩ := (isTensorGenerator_iff X).1 hX M
  have h : IsSpanned D Γ X := h
  exact ((IsSpanned.biproduct fun j ↦
    (h.tensorPow (a j)).tensorObj (h.rightDual.tensorPow (b j))).of_mono i).of_epi p

/-- **Spanning by integral eigenspaces can be tested on a tensor generator.** If the eigenspaces of
`D X` for integral eigenvalues span `A ⊗[k] X` for a tensor generator `X`, then those of `D M` span
`A ⊗[k] M` for every finite comodule `M`. -/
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
comodule, there is a unique cocharacter `A ⊗[k] H →ₐc[A] A[T;T⁻¹]` whose weight space for `n` on
each `A ⊗[k] M` is the eigenspace of `D M` for `n`. When `H` is commutative, it is a cocharacter of
the base change of `Spec H` to `A`. -/
theorem existsUnique_cocharacterWeightSpace_eq_eigenspace {k H A : Type u} [CommRing k]
    [IsNoetherianRing k] [Semiring H] [HopfAlgebra k H] [Module.Flat k H] [CommRing A] [Algebra k A]
    [Algebra ℚ A] (D : tensorDerivations k H A)
    (h : ∀ M, ⨆ n : ℤ, (D.val M).eigenspace (n : A) = ⊤) :
    ∃! μ : A ⊗[k] H →ₐc[A] A[T;T⁻¹], ∀ (M : FGComoduleCat.{u, u, u} k H) (n : ℤ),
      letI := Comodule.baseChange (R := k) (H := H) (M := M) A
      μ.cocharacterWeightSpace (A ⊗[k] M) n = (D.val M).eigenspace (n : A) := by
  refine ⟨(TensorGrading.ofTensorDerivation D h).toCocharacter, fun M n ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [TensorGrading.cocharacterWeightSpace_toCocharacter, TensorGrading.piece_ofTensorDerivation]
  · rw [← μ.toCocharacter_toTensorGrading]
    congr 1
    refine TensorGrading.ext_of_le fun M n ↦ ?_
    rw [BialgHom.piece_toTensorGrading, hμ, TensorGrading.piece_ofTensorDerivation]

/-- **The cocharacter `t ↦ t ^ D`, from one tensor generator.** Let `D` be a tensor derivation of
scalar extension from a field `k` of characteristic zero to a commutative `k`-algebra `A`, for a
Hopf algebra `H` over `k`. If the eigenspaces of `D X` for integral eigenvalues span `A ⊗[k] X` for
a tensor generator `X`, there is a unique cocharacter `A ⊗[k] H →ₐc[A] A[T;T⁻¹]` whose weight space
for `n` on each `A ⊗[k] M` is the eigenspace of `D M` for `n`. When `H` is commutative, it is a
cocharacter of the base change of `Spec H` to `A`. -/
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
