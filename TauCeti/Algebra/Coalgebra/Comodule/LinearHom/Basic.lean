/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
public import TauCeti.Algebra.Coalgebra.Comodule.Transport
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import TauCeti.LinearAlgebra.LinearMap.BaseChange
-- Non-public: `LinearMap.isBaseChange_baseChangeHom` and `IsBaseChange.liftBaseChange_injective`
-- make the scalar-extension comparison on linear Hom injective, inside a proof.
import TauCeti.LinearAlgebra.TensorProduct.Hom
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Linear Hom comodules

For comodules `M` and `N` over a Hopf algebra, with `M` finite projective,
`Hom_R(M,N)` is a comodule by transport from the diagonal tensor comodule `M* ⊗ N`.
On algebra-valued points its action is `f ↦ g_N ∘ f ∘ g_M⁻¹`. In particular, taking
`N = M` gives the conjugation representation on endomorphisms, used to construct
representations with prescribed normal kernels. For a commutative Hopf algebra, the fixed
vectors are exactly the comodule morphisms. Postcomposition and precomposition by a comodule
morphism are colinear on these Hom spaces. Surjectivity of postcomposition on invariant vectors
lifts the identity to an equivariant section, connecting exactness of invariants with splitting.

The order `M* ⊗ N` is part of this construction. Over a noncommutative Hopf algebra,
swapping it to `N ⊗ M*` need not be colinear, and the identity endomorphism need not be
fixed in the former. The fixed-morphism characterization below therefore retains
commutative coefficients.

The construction uses `Comodule.dual`, `Comodule.tensor`, `Comodule.Transport` and Mathlib's
`dualTensorHomEquiv`; the point formula uses the existing inverse-point evaluation identity.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
* J. S. Milne, *Algebraic Groups* (2017), §4.a and §5.c.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.Comodule

universe u v w x y

variable {R : Type u} {H : Type v} {M : Type w} {N : Type x}
variable [CommSemiring R]
variable [AddCommMonoid M] [Module R M]
variable [AddCommMonoid N] [Module R N]
variable [Module.Finite R M] [Module.Projective R M]

noncomputable section

attribute [local instance] dual tensor

section Hom

variable [Semiring H] [HopfAlgebra R H] [Comodule R H M] [Comodule R H N]

/-- The comodule of linear maps from a finite projective comodule to an arbitrary comodule,
with the contragredient action on the source. This is an explicit structure, not a global
instance, so different coactions on the same linear Hom space can coexist. -/
@[implicit_reducible]
def linearHom : Comodule R H (M →ₗ[R] N) :=
  Transport (C := H) (dualTensorHomEquiv R M N)

attribute [local instance] linearHom

/-- The Hom coaction is transported from the tensor product of the dual and the target. -/
@[simp↓]
theorem linearHom_coact (f : M →ₗ[R] N) :
    coact (R := R) (C := H) f =
      TensorProduct.map (dualTensorHom R M N) LinearMap.id
        (coact (R := R) (C := H) ((dualTensorHomEquiv R M N).symm f)) := by
  simp only [transport_coact_apply, toLinearMap_dualTensorHomEquiv]

/-- The canonical comodule morphism from the tensor product of the dual and the target
onto the linear Hom comodule. -/
def Hom.dualTensorToLinearHom : Hom R H (Module.Dual R M ⊗[R] N) (M →ₗ[R] N) :=
  transportToHom (C := H) (dualTensorHomEquiv R M N)

/-- The canonical morphism to the Hom comodule has underlying map `dualTensorHom`. -/
@[simp]
theorem Hom.dualTensorToLinearHom_toLinearMap :
    (Hom.dualTensorToLinearHom (R := R) (H := H) (M := M) (N := N)).toLinearMap =
      dualTensorHom R M N :=
  (transportToHom_toLinearMap _).trans (toLinearMap_dualTensorHomEquiv ..)

/-- The canonical morphism to the Hom comodule acts by `dualTensorHom`. -/
@[simp]
theorem Hom.dualTensorToLinearHom_apply (t : Module.Dual R M ⊗[R] N) :
    Hom.dualTensorToLinearHom (R := R) (H := H) t = dualTensorHom R M N t :=
  LinearMap.congr_fun Hom.dualTensorToLinearHom_toLinearMap t

/-- Every linear map from a finite projective comodule comes from a dual tensor. -/
theorem Hom.dualTensorToLinearHom_surjective :
    Function.Surjective (Hom.dualTensorToLinearHom (R := R) (H := H) (M := M) (N := N)) := by
  intro f
  obtain ⟨t, ht⟩ := (dualTensorHomEquiv R M N).surjective f
  exact ⟨t, (transportToHom_apply _ _).trans ht⟩

variable {A : Type y} [CommSemiring A] [Algebra R A]

/-- Under scalar extension of linear Hom, an algebra-valued point acts by conjugating
with its actions on the target and source. -/
@[simp↓]
theorem tensorProduct_endOfPoint_linearHom
    (g : WithConv (H →ₐ[R] A)) (f : A ⊗[R] (M →ₗ[R] N)) :
    LinearMap.tensorProduct R A M N
        (endOfPoint (M →ₗ[R] N) g.ofConv f) =
      endOfPoint N g.ofConv ∘ₗ LinearMap.tensorProduct R A M N f ∘ₗ
        endOfPoint M (g⁻¹).ofConv := by
  let e := dualTensorHomEquiv R M N
  have hsurj : Function.Surjective ((dualTensorHom R M N).baseChange A) := by
    simpa only [← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_baseChange, e,
      toLinearMap_dualTensorHomEquiv] using
      (e.baseChange R A _ _).surjective
  obtain ⟨t, rfl⟩ := hsurj f
  have hn := baseChange_comp_endOfPoint
    (Hom.dualTensorToLinearHom (R := R) (H := H) (M := M) (N := N)) g.ofConv
  simp only [Hom.dualTensorToLinearHom_toLinearMap] at hn
  have hn' := LinearMap.congr_fun hn t
  simp only [LinearMap.comp_apply] at hn'
  rw [← hn']
  clear hn'
  induction t using TensorProduct.inductionOn with
  | add t t' h h' =>
      simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, h, h']
  | tmul a t =>
      induction t using TensorProduct.inductionOn with
      | add t t' h h' =>
          simp only [TensorProduct.tmul_add, map_add, LinearMap.comp_add,
            LinearMap.add_comp, h, h']
      | tmul φ n =>
          rw [← one_mul a, ← endOfPoint_tensor_tmul]
          simp only [one_mul]
          apply LinearMap.ext
          intro z
          rw [LinearMap.tensorProduct_distribBaseChange_symm_tmul]
          simp only [LinearMap.comp_apply, baseChangeEvaluation_dual_endOfPoint]
          rw [LinearMap.baseChange_tmul, LinearMap.tensorProduct_tmul,
            LinearMap.smul_apply]
          have heval := LinearMap.tensorProduct_distribBaseChange_symm_tmul
            (1 ⊗ₜ[R] φ) (a ⊗ₜ[R] n) (endOfPoint M (g⁻¹).ofConv z)
          simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul,
            one_mul, LinearMap.baseChange_tmul, LinearMap.tensorProduct_tmul,
            LinearMap.smul_apply] at heval
          rw [heval, map_smul]

/-- A scalar-extended linear map is fixed by a point in the Hom comodule exactly when it
intertwines the point actions on its source and target. -/
theorem endOfPoint_linearHom_one_tmul_eq_iff
    (g : WithConv (H →ₐ[R] A)) (f : M →ₗ[R] N) :
    endOfPoint (M →ₗ[R] N) g.ofConv (1 ⊗ₜ[R] f) = 1 ⊗ₜ[R] f ↔
      f.baseChange A ∘ₗ endOfPoint M g.ofConv =
        endOfPoint N g.ofConv ∘ₗ f.baseChange A := by
  have hpoint := tensorProduct_endOfPoint_linearHom g (1 ⊗ₜ[R] f)
  simp only [LinearMap.tensorProduct_tmul, one_smul] at hpoint
  constructor
  · intro hf
    rw [hf, LinearMap.tensorProduct_tmul, one_smul] at hpoint
    have h := congrArg (fun q ↦ q ∘ₗ endOfPoint M g.ofConv) hpoint
    simpa only [LinearMap.comp_assoc, endOfPoint_inv_comp, LinearMap.comp_id] using h
  · intro hf
    have hinj : Function.Injective (LinearMap.tensorProduct R A M N) :=
      (LinearMap.isBaseChange_baseChangeHom R A M N).liftBaseChange_injective
    apply hinj
    simp only [LinearMap.tensorProduct_tmul, one_smul]
    rw [hpoint, ← LinearMap.comp_assoc, ← hf, LinearMap.comp_assoc,
      endOfPoint_comp_inv, LinearMap.comp_id]

variable {P : Type*} [AddCommMonoid P] [Module R P] [Comodule R H P]

/-- Postcomposition by a comodule morphism is a morphism of linear Hom comodules.
The source of the linear maps must be finite projective; their targets need not be. -/
def Hom.linearHomPostcomp (f : Hom R H N P) :
    Hom R H (M →ₗ[R] N) (M →ₗ[R] P) :=
  transportHom (dualTensorHomEquiv R M N) (dualTensorHomEquiv R M P)
    (Hom.tensorMap (Hom.id R H (Module.Dual R M)) f)

/-- The underlying map on linear Hom spaces is ordinary postcomposition. -/
@[simp]
theorem Hom.linearHomPostcomp_toLinearMap (f : Hom R H N P) :
    (f.linearHomPostcomp (M := M)).toLinearMap = f.toLinearMap.compRight R := by
  rw [Hom.linearHomPostcomp, transportHom_toLinearMap, Hom.tensorMap_toLinearMap,
    Hom.id_toLinearMap, toLinearMap_dualTensorHomEquiv,
    ← LinearMap.lTensor_def, ← LinearMap.comp_assoc, dualTensorHom_comp_lTensor]
  ext q m
  simp

/-- Postcomposition on the Hom comodule acts by composition of linear maps. -/
@[simp]
theorem Hom.linearHomPostcomp_apply (f : Hom R H N P) (q : M →ₗ[R] N) :
    f.linearHomPostcomp q = f.toLinearMap.comp q := by
  rw [← Hom.coe_toLinearMap, Hom.linearHomPostcomp_toLinearMap]
  rfl

/-- A surjective comodule morphism induces surjective postcomposition on linear Hom
comodules from a finite projective source. No projectivity of the targets is required. -/
theorem Hom.linearHomPostcomp_surjective (f : Hom R H N P)
    (hf : Function.Surjective f) :
    Function.Surjective (f.linearHomPostcomp (M := M)) := by
  intro q
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f.toLinearMap q hf
  exact ⟨g, (Hom.linearHomPostcomp_apply f g).trans hg⟩

/-- Postcomposition by the identity is the identity on the linear Hom comodule. -/
-- Keep this untagged, as for `Hom.tensorMap_id`: categorical simplification rewrites
-- the inner `Hom.id` before this identity can apply.
theorem Hom.linearHomPostcomp_id :
    (Hom.id R H N).linearHomPostcomp (M := M) = Hom.id R H (M →ₗ[R] N) := by
  ext q m
  simp only [Hom.linearHomPostcomp_apply, Hom.id_toLinearMap,
    LinearMap.id_comp, Hom.id_apply]

variable {P' : Type*} [AddCommMonoid P'] [Module R P'] [Comodule R H P']

/-- Postcomposition on Hom comodules respects composition. -/
@[simp]
theorem Hom.linearHomPostcomp_comp (f : Hom R H N P) (g : Hom R H P P') :
    (g.comp f).linearHomPostcomp (M := M) =
      (g.linearHomPostcomp (M := M)).comp (f.linearHomPostcomp (M := M)) := by
  ext q m
  simp only [Hom.linearHomPostcomp_apply, Hom.comp_apply, Hom.comp_toLinearMap,
    LinearMap.comp_assoc]

section Precomp

variable {M' : Type*} [AddCommMonoid M'] [Module R M'] [Comodule R H M']
  [Module.Finite R M'] [Module.Projective R M']

/-- Precomposition with a morphism `i : M → M'` of finite projective comodules is a morphism of
linear Hom comodules `Hom_R(M', N) → Hom_R(M, N)`. -/
def Hom.linearHomPrecomp (i : Hom R H M M') : Hom R H (M' →ₗ[R] N) (M →ₗ[R] N) :=
  transportHom (dualTensorHomEquiv R M' N) (dualTensorHomEquiv R M N)
    (Hom.tensorMap i.dualMap (Hom.id R H N))

/-- The underlying map on linear Hom spaces is ordinary precomposition. -/
@[simp]
theorem Hom.linearHomPrecomp_toLinearMap (i : Hom R H M M') :
    (i.linearHomPrecomp (N := N)).toLinearMap = LinearMap.lcomp R N i.toLinearMap := by
  rw [Hom.linearHomPrecomp, transportHom_toLinearMap, ← LinearMap.comp_assoc,
    LinearEquiv.comp_toLinearMap_symm_eq]
  simpa [LinearMap.rTensor_def] using dualTensorHom_comp_rTensor_dualMap (P := N) i.toLinearMap

/-- The precomposition morphism acts by ordinary composition. -/
@[simp]
theorem Hom.linearHomPrecomp_apply (i : Hom R H M M') (q : M' →ₗ[R] N) :
    i.linearHomPrecomp q = q ∘ₗ i.toLinearMap := by
  rw [← Hom.coe_toLinearMap, Hom.linearHomPrecomp_toLinearMap, LinearMap.lcomp_apply']

/-- Precomposition with the identity is the identity on the linear Hom comodule. -/
-- The rule applies before the subterms are simplified: categorical simplification rewrites the
-- inner `Hom.id`.
@[simp↓]
theorem Hom.linearHomPrecomp_id :
    (Hom.id R H M).linearHomPrecomp (N := N) = Hom.id R H (M →ₗ[R] N) := by
  ext q m
  simp only [Hom.linearHomPrecomp_apply, Hom.id_toLinearMap, LinearMap.comp_id, Hom.id_apply]

/-- Precomposition on linear Hom comodules reverses composition. -/
@[simp]
theorem Hom.linearHomPrecomp_comp {M'' : Type*} [AddCommMonoid M''] [Module R M'']
    [Comodule R H M''] [Module.Finite R M''] [Module.Projective R M'']
    (j : Hom R H M' M'') (i : Hom R H M M') :
    (j.comp i).linearHomPrecomp (N := N) = i.linearHomPrecomp.comp j.linearHomPrecomp := by
  ext q m
  simp only [Hom.linearHomPrecomp_apply, Hom.comp_apply, Hom.comp_toLinearMap,
    LinearMap.comp_assoc]

end Precomp
end Hom

section Fixed

attribute [local instance] linearHom

variable [CommSemiring H] [HopfAlgebra R H] [Comodule R H M] [Comodule R H N]

/-- The fixed vectors in the linear Hom comodule are exactly the colinear linear maps.
This criterion includes nonreduced Hopf algebras and needs no hypothesis on geometric points. -/
@[simp↓]
theorem mem_fixedSubcomodule_linearHom_iff (f : M →ₗ[R] N) :
    f ∈ fixedSubcomodule R H (M →ₗ[R] N) ↔
      TensorProduct.map f LinearMap.id ∘ₗ coact (R := R) (C := H) =
        coact (R := R) (C := H) ∘ₗ f := by
  -- The universal point detects coaction identities without reducedness assumptions.
  let g : WithConv (H →ₐ[R] H) := toConv (AlgHom.id R H)
  constructor
  · intro hf
    rw [mem_fixedSubcomodule] at hf
    have hfixed := endOfPoint_tmul_of_coact_eq_tmul_one hf g.ofConv 1
    have hintertwine := (endOfPoint_linearHom_one_tmul_eq_iff g f).mp hfixed
    apply LinearMap.ext
    intro m
    apply (TensorProduct.comm R N H).injective
    have h := LinearMap.congr_fun hintertwine (1 ⊗ₜ[R] m)
    simp only [LinearMap.comp_apply, endOfPoint_tmul, one_smul, g,
      AlgHom.toLinearMap_id, LinearMap.lTensor_id, LinearMap.id_apply,
      LinearMap.baseChange_tmul] at h
    rw [LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_comm, LinearMap.rTensor_def] at h
    exact h
  · intro hf
    -- Naturality of a comodule morphism makes its conjugation action trivial.
    let q : Hom R H M N := ⟨f, hf⟩
    have hintertwine : f.baseChange H ∘ₗ endOfPoint M g.ofConv =
        endOfPoint N g.ofConv ∘ₗ f.baseChange H := baseChange_comp_endOfPoint q g.ofConv
    have hfixed := (endOfPoint_linearHom_one_tmul_eq_iff g f).mpr hintertwine
    rw [mem_fixedSubcomodule]
    apply (TensorProduct.comm R (M →ₗ[R] N) H).injective
    simpa only [endOfPoint_tmul, one_smul, g, AlgHom.toLinearMap_id,
      LinearMap.lTensor_id, LinearMap.id_apply, TensorProduct.comm_tmul] using hfixed

/-- Comodule morphisms are the fixed vectors of the linear Hom comodule. -/
def fixedLinearHomEquiv :
    fixedSubcomodule R H (M →ₗ[R] N) ≃ₗ[R] Hom R H M N where
  toFun f := ⟨f.val, (mem_fixedSubcomodule_linearHom_iff f.val).mp f.property⟩
  invFun f := ⟨f.toLinearMap, (mem_fixedSubcomodule_linearHom_iff f.toLinearMap).mpr
    f.map_coact⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The fixed-Hom equivalence preserves the underlying linear map. -/
@[simp]
theorem fixedLinearHomEquiv_toLinearMap (f : fixedSubcomodule R H (M →ₗ[R] N)) :
    (fixedLinearHomEquiv f).toLinearMap = f.val :=
  (rfl)

/-- The inverse fixed-Hom equivalence preserves the underlying linear map. -/
@[simp]
theorem fixedLinearHomEquiv_symm_coe (f : Hom R H M N) :
    ((fixedLinearHomEquiv (R := R) (H := H)).symm f : M →ₗ[R] N) = f.toLinearMap :=
  (rfl)

/-- A comodule morphism lifts through `f` precisely when its invariant vector belongs to
the image of postcomposition on fixed vectors. -/
theorem Hom.mem_range_fixedMap_iff_exists_comp_eq {P : Type*} [AddCommMonoid P] [Module R P]
    [Comodule R H P] (f : Hom R H N P) (c : Hom R H M P) :
    (fixedLinearHomEquiv (R := R) (H := H)).symm c ∈
      Set.range (f.linearHomPostcomp (M := M)).fixedMap ↔ ∃ b : Hom R H M N, f.comp b = c := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fixedLinearHomEquiv y, Hom.toLinearMap_injective ?_⟩
    simpa only [Hom.fixedMap_apply, Hom.linearHomPostcomp_apply, Hom.comp_toLinearMap,
      fixedLinearHomEquiv_toLinearMap, fixedLinearHomEquiv_symm_coe] using congrArg Subtype.val hy
  · rintro ⟨b, rfl⟩
    refine ⟨(fixedLinearHomEquiv (R := R) (H := H)).symm b, Subtype.ext ?_⟩
    simp only [Hom.fixedMap_apply, Hom.linearHomPostcomp_apply, Hom.comp_toLinearMap,
      fixedLinearHomEquiv_symm_coe]

/-- Surjectivity on invariant vectors of postcomposition lifts the identity to an
equivariant section. The codomain must be finite projective; the source may be arbitrary. -/
theorem Hom.exists_rightInverse_of_linearHomPostcomp_fixedMap_surjective
    (f : Hom R H N M)
    (hfixed : Function.Surjective (f.linearHomPostcomp (M := M)).fixedMap) :
    ∃ s : Hom R H M N, f.comp s = Hom.id R H M := by
  exact (f.mem_range_fixedMap_iff_exists_comp_eq (Hom.id R H M)).mp (by
    rw [Set.mem_range]
    exact hfixed _)

end Fixed

end

end TauCeti.Comodule
