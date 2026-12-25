/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# Scalar extension and endomorphisms of determinant lines

The exterior-algebra comparison restricts to the determinant lines of finite projective
modules, even for nonflat scalar extensions. It intertwines the determinant maps of
linear maps between modules of equal local rank (`LinearMap.projectiveDeterminantMap_baseChange`).
In particular one can test the action on the line after localization. The scalar on the line
agrees with `LinearMap.projectiveDet`, defined via a free complement, even when the rank varies.
The comparison is compatible with base change along towers of algebras
(`TauCeti.projectiveDeterminantCongr_projectiveDeterminantBaseChangeEquiv_trans`) and along the
identity (`TauCeti.projectiveDeterminantCongr_projectiveDeterminantBaseChangeEquiv_self`). For
arbitrary models of the scalar extensions, it is natural in the module
(`TauCeti.projectiveDeterminantMap_projectiveDeterminantCongr_projectiveDeterminantBaseChangeEquiv`,
and `TauCeti.projectiveDeterminantCongr_projectiveDeterminantBaseChangeEquiv_congr` for
isomorphisms).

Base change to residue fields also shows which wedges generate the line: if the module has constant
rank `d`, the wedges of `d` vectors from a set span its determinant exactly when the set spans the
module (`TauCeti.span_image_projectiveDeterminantOfExteriorPower_ιMulti_eq_top_iff`).

The construction uses `ExteriorAlgebra.baseChangeEquiv` and the rank decomposition of
`TauCeti.projectiveDeterminant`. See also the Stacks Project, Tag 0FJ9.
-/

public section

open scoped Pointwise TensorProduct
open Module

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

section BaseChange

variable (A : Type*) [CommRing A] [Algebra R A]

/-- In the exterior algebra the determinant submodule commutes with arbitrary base change. -/
@[simp]
theorem _root_.ExteriorAlgebra.baseChangeEquiv_symm_map_projectiveDeterminant :
    (projectiveDeterminant A (A ⊗[R] M)).map
      (ExteriorAlgebra.baseChangeEquiv R M A).symm.toLinearMap =
      (projectiveDeterminant R M).baseChange A := by
  simp only [projectiveDeterminant_def, Submodule.map_iSup, Submodule.baseChange_iSup]
  refine iSup_congr fun n ↦ ?_
  rw [Submodule.map_pointwise_smul, ExteriorAlgebra.baseChangeEquiv_symm_map_exteriorPower]
  simp only [← algebraMap_rankIdempotent, Submodule.pointwise_smul_def, Submodule.baseChange_map]
  congr 1
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  simp [TensorProduct.tmul_smul, -algebraMap_rankIdempotent]

variable (R M) in
/-- **Base change of the determinant line**, induced by the base change of exterior algebras.
Neither constant rank nor a flat coefficient map is required. -/
noncomputable def projectiveDeterminantBaseChangeEquiv :
    A ⊗[R] projectiveDeterminant R M ≃ₗ[A] projectiveDeterminant A (A ⊗[R] M) :=
  let f := (ExteriorAlgebra.baseChangeEquiv R M A).toLinearMap ∘ₗ
    (projectiveDeterminant R M).subtype.baseChange A
  have h : f.range = projectiveDeterminant A (A ⊗[R] M) := by
    dsimp only [f]
    rw [LinearMap.range_comp, ← AlgEquiv.toLinearEquiv_toLinearMap]
    exact (Submodule.map_symm_eq_iff (ExteriorAlgebra.baseChangeEquiv R M A).toLinearEquiv).mp
      (ExteriorAlgebra.baseChangeEquiv_symm_map_projectiveDeterminant A)
  LinearEquiv.ofBijective (f.codRestrict _ fun x ↦ h ▸ f.mem_range_self x)
    (Module.Invertible.bijective_of_surjective (by
      rw [← LinearMap.range_eq_top, LinearMap.range_codRestrict, h, Submodule.comap_subtype_self]))

@[simp]
theorem coe_projectiveDeterminantBaseChangeEquiv_tmul (a : A) (x : projectiveDeterminant R M) :
    (projectiveDeterminantBaseChangeEquiv R M A (a ⊗ₜ[R] x) :
      ExteriorAlgebra A (A ⊗[R] M)) =
      ExteriorAlgebra.baseChangeEquiv R M A (a ⊗ₜ[R] (x : ExteriorAlgebra R M)) := by
  simp [projectiveDeterminantBaseChangeEquiv]

/-- On the image of `⋀ⁿ M` in the determinant, base change of determinants is base change of the
exterior power. -/
@[simp]
theorem projectiveDeterminantBaseChangeEquiv_tmul_ofExteriorPower (n : ℕ) (a : A) (x : ⋀[R]^n M) :
    projectiveDeterminantBaseChangeEquiv R M A (a ⊗ₜ projectiveDeterminantOfExteriorPower n x) =
      projectiveDeterminantOfExteriorPower n (exteriorPower.baseChangeEquiv R M A n (a ⊗ₜ x)) := by
  apply Subtype.ext
  rw [coe_projectiveDeterminantBaseChangeEquiv_tmul, coe_projectiveDeterminantOfExteriorPower,
    coe_projectiveDeterminantOfExteriorPower, TensorProduct.tmul_smul,
    ← algebraMap_smul A (rankIdempotent R M n), map_smul, algebraMap_rankIdempotent,
    exteriorPower.coe_baseChangeEquiv_tmul]

/-- Scalar extension carries the determinant map to that of the extended linear map. -/
@[simp]
theorem _root_.LinearMap.projectiveDeterminantMap_baseChange {N : Type*} [AddCommGroup N]
    [Module R N] [Module.Finite R N] [Module.Projective R N] (f : M →ₗ[R] N)
    (h : rankAtStalk (R := R) M = rankAtStalk N) (x : A ⊗[R] projectiveDeterminant R M) :
    projectiveDeterminantBaseChangeEquiv R N A ((f.projectiveDeterminantMap h).baseChange A x) =
      (f.baseChange A).projectiveDeterminantMap
        (by ext p; rw [rankAtStalk_baseChange, rankAtStalk_baseChange, h])
        (projectiveDeterminantBaseChangeEquiv R M A x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    apply Subtype.ext
    simp [ExteriorAlgebra.map_baseChange_baseChangeEquiv]

end BaseChange

section Tower

variable {A B N P : Type*} [CommRing A] [Algebra R A] [AddCommGroup N] [Module A N]
  [Module.Finite A N] [Module.Projective A N] [CommRing B] [Algebra R B] [Algebra A B]
  [IsScalarTower R A B] [AddCommGroup P] [Module B P] [Module.Finite B P] [Module.Projective B P]

/-- **Base change of determinant lines along a tower** `R → A → B`: if `f : A ⊗[R] M ≃ N`,
`g : B ⊗[A] N ≃ P` and `k : B ⊗[R] M ≃ P` satisfy `g (1 ⊗ f (1 ⊗ m)) = k (1 ⊗ m)`, the same holds
for the isomorphisms of determinants they induce. -/
theorem projectiveDeterminantCongr_projectiveDeterminantBaseChangeEquiv_trans
    (f : A ⊗[R] M ≃ₗ[A] N) (g : B ⊗[A] N ≃ₗ[B] P) (k : B ⊗[R] M ≃ₗ[B] P)
    (h : ∀ m, g (1 ⊗ₜ f (1 ⊗ₜ m)) = k (1 ⊗ₜ m)) (x : projectiveDeterminant R M) :
    g.projectiveDeterminantCongr (projectiveDeterminantBaseChangeEquiv A N B
        (1 ⊗ₜ f.projectiveDeterminantCongr (projectiveDeterminantBaseChangeEquiv R M A
          (1 ⊗ₜ x)))) =
      k.projectiveDeterminantCongr (projectiveDeterminantBaseChangeEquiv R M B (1 ⊗ₜ x)) := by
  refine Subtype.ext ?_
  simpa using ExteriorAlgebra.map_baseChangeEquiv_trans f.toLinearMap g.toLinearMap k.toLinearMap
    h x

end Tower

section Naturality

variable {A M₁ N N₁ : Type*} [CommRing A] [Algebra R A] [AddCommGroup M₁] [Module R M₁]
  [Module.Finite R M₁] [Module.Projective R M₁] [AddCommGroup N] [Module A N] [Module.Finite A N]
  [Module.Projective A N] [AddCommGroup N₁] [Module A N₁] [Module.Finite A N₁]
  [Module.Projective A N₁]

/-- **Base change of determinant lines is natural** for linear maps between modules of equal local
rank: if `e : A ⊗[R] M ≃ N` and `e₁ : A ⊗[R] M₁ ≃ N₁` carry `f : M → M₁` to `g : N → N₁`, that is,
`g (e (1 ⊗ m)) = e₁ (1 ⊗ f m)`, the same holds for the maps of determinants they induce. -/
theorem projectiveDeterminantMap_projectiveDeterminantCongr_projectiveDeterminantBaseChangeEquiv
    (e : A ⊗[R] M ≃ₗ[A] N) (e₁ : A ⊗[R] M₁ ≃ₗ[A] N₁) (f : M →ₗ[R] M₁) (g : N →ₗ[A] N₁)
    (hf : rankAtStalk (R := R) M = rankAtStalk M₁) (h : ∀ m, g (e (1 ⊗ₜ m)) = e₁ (1 ⊗ₜ f m))
    (x : projectiveDeterminant R M) :
    g.projectiveDeterminantMap
        (by rw [← rankAtStalk_eq_of_equiv e, ← rankAtStalk_eq_of_equiv e₁]
            ext p
            rw [rankAtStalk_baseChange, rankAtStalk_baseChange, hf])
        (e.projectiveDeterminantCongr (projectiveDeterminantBaseChangeEquiv R M A (1 ⊗ₜ x))) =
      e₁.projectiveDeterminantCongr
        (projectiveDeterminantBaseChangeEquiv R M₁ A (1 ⊗ₜ f.projectiveDeterminantMap hf x)) := by
  have hl : g ∘ₗ e.toLinearMap = e₁.toLinearMap ∘ₗ f.baseChange A :=
    LinearMap.ext_one_tmul fun m ↦ by simpa using h m
  have hx := LinearMap.projectiveDeterminantMap_baseChange A f hf (1 ⊗ₜ x)
  rw [LinearMap.baseChange_tmul] at hx
  refine Subtype.ext ?_
  simp only [hx, LinearMap.coe_projectiveDeterminantMap_apply,
    LinearEquiv.coe_projectiveDeterminantCongr_apply, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, hl]

/-- Base change of determinant lines is natural for isomorphisms. This is
`TauCeti.projectiveDeterminantMap_projectiveDeterminantCongr_projectiveDeterminantBaseChangeEquiv`
for isomorphisms `f : M ≃ M₁` and `g : N ≃ N₁`. -/
theorem projectiveDeterminantCongr_projectiveDeterminantBaseChangeEquiv_congr
    (e : A ⊗[R] M ≃ₗ[A] N) (e₁ : A ⊗[R] M₁ ≃ₗ[A] N₁) (f : M ≃ₗ[R] M₁) (g : N ≃ₗ[A] N₁)
    (h : ∀ m, g (e (1 ⊗ₜ m)) = e₁ (1 ⊗ₜ f m)) (x : projectiveDeterminant R M) :
    g.projectiveDeterminantCongr
        (e.projectiveDeterminantCongr (projectiveDeterminantBaseChangeEquiv R M A (1 ⊗ₜ x))) =
      e₁.projectiveDeterminantCongr
        (projectiveDeterminantBaseChangeEquiv R M₁ A (1 ⊗ₜ f.projectiveDeterminantCongr x)) := by
  simpa only [← LinearEquiv.projectiveDeterminantCongr_toLinearMap, LinearEquiv.coe_toLinearMap]
    using projectiveDeterminantMap_projectiveDeterminantCongr_projectiveDeterminantBaseChangeEquiv
      e e₁ f.toLinearMap g.toLinearMap (rankAtStalk_eq_of_equiv f) h x

end Naturality

/-- Base change of the determinant of a zero module carries the constant `r` to the constant `r`,
under the trivialisations `TauCeti.projectiveDeterminantEquivOfSubsingleton`. -/
@[simp]
theorem projectiveDeterminantCongr_projectiveDeterminantBaseChangeEquiv_of_subsingleton
    {A N : Type*} [CommRing A] [Algebra R A] [AddCommGroup N] [Module A N] [Subsingleton M]
    [Subsingleton N] (e : A ⊗[R] M ≃ₗ[A] N) (r : R) :
    e.projectiveDeterminantCongr (projectiveDeterminantBaseChangeEquiv R M A
        (1 ⊗ₜ (projectiveDeterminantEquivOfSubsingleton R M).symm r)) =
      (projectiveDeterminantEquivOfSubsingleton A N).symm (algebraMap R A r) := by
  refine Subtype.ext ?_
  simp

/-- **Base change of determinant lines along the identity**: if `f : R ⊗[R] M ≃ N` sends `1 ⊗ m` to
`g m`, the same holds for the isomorphisms of determinants they induce. -/
theorem projectiveDeterminantCongr_projectiveDeterminantBaseChangeEquiv_self {N : Type*}
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (f : R ⊗[R] M ≃ₗ[R] N) (g : M ≃ₗ[R] N) (h : ∀ m, f (1 ⊗ₜ m) = g m)
    (x : projectiveDeterminant R M) :
    f.projectiveDeterminantCongr (projectiveDeterminantBaseChangeEquiv R M R (1 ⊗ₜ x)) =
      g.projectiveDeterminantCongr x := by
  refine Subtype.ext ?_
  simpa using ExteriorAlgebra.map_baseChangeEquiv_self f.toLinearMap g.toLinearMap h x

/-- An endomorphism acts on the determinant submodule of the exterior algebra by its
projective determinant, including over disconnected rings. -/
theorem _root_.LinearMap.map_exteriorAlgebra_eq_projectiveDet_smul_of_mem
    (f : Module.End R M) {x : ExteriorAlgebra R M} (hx : x ∈ projectiveDeterminant R M) :
    ExteriorAlgebra.map f x = LinearMap.projectiveDet f • x := by
  refine Module.eq_of_localization_maximal
    (fun P _ ↦ Localization.AtPrime P ⊗[R] ExteriorAlgebra R M)
    (fun P _ ↦ TensorProduct.mk R (Localization.AtPrime P) _ 1) _ _ fun P _ ↦ ?_
  let A := Localization.AtPrime P
  have : Module.Free A (A ⊗[R] M) := Module.free_of_flat_of_isLocalRing
  let y := ExteriorAlgebra.baseChangeEquiv R M A (1 ⊗ₜ[R] x)
  have hy : y ∈ projectiveDeterminant A (A ⊗[R] M) := by
    simpa only [coe_projectiveDeterminantBaseChangeEquiv_tmul, Submodule.coe_mk] using
      (projectiveDeterminantBaseChangeEquiv R M A (1 ⊗ₜ[R] ⟨x, hx⟩)).property
  -- At this prime the determinant line is a single homogeneous component.
  rw [projectiveDeterminant_constantRank (r := finrank A (A ⊗[R] M))
    (fun p ↦ by simp [rankAtStalk_eq_finrank_of_free])] at hy
  have h := LinearMap.congr_fun
    (LinearMap.map_exteriorPower_finrank_eq_det_smul (f.baseChange A)) ⟨y, hy⟩
  apply (ExteriorAlgebra.baseChangeEquiv R M A).injective
  have h' := congrArg (Submodule.subtype _) h
  rw [← LinearMap.projectiveDet_eq_det, LinearMap.projectiveDet_baseChange] at h'
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, Submodule.coe_subtype,
    _root_.exteriorPower.coe_map] at h'
  simpa [y, TensorProduct.tmul_smul, ← algebraMap_smul A] using h'

/-- On the determinant line, an endomorphism acts by its scalar determinant. -/
@[simp]
theorem _root_.LinearMap.projectiveDeterminantMap_apply (f : Module.End R M)
    (x : projectiveDeterminant R M) :
    f.projectiveDeterminantMap rfl x = LinearMap.projectiveDet f • x := by
  apply Subtype.ext
  rw [LinearMap.coe_projectiveDeterminantMap_apply, Submodule.coe_smul_of_tower]
  exact f.map_exteriorAlgebra_eq_projectiveDet_smul_of_mem x.property

/-- The scalar formula as an equality of operators on the determinant line. -/
theorem _root_.LinearMap.projectiveDeterminantMap_eq_smul_id (f : Module.End R M) :
    f.projectiveDeterminantMap rfl = LinearMap.projectiveDet f • LinearMap.id :=
  LinearMap.ext fun x ↦ by simp

end TauCeti

namespace exteriorPower

open TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An endomorphism `f` of a finite projective module of constant rank `d` acts on the top exterior
power `⋀[R]^d M` by multiplication by its determinant `LinearMap.projectiveDet f`. -/
theorem map_eq_projectiveDet_smul_id [Module.Finite R M] [Module.Projective R M] {d : ℕ}
    (hd : ∀ p, rankAtStalk (R := R) M p = d) (f : Module.End R M) :
    map d f = LinearMap.projectiveDet f • LinearMap.id := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  rw [coe_map, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul_of_tower]
  exact f.map_exteriorAlgebra_eq_projectiveDet_smul_of_mem
    (by rw [projectiveDeterminant_constantRank hd]; exact x.property)

/-- **Wedges that generate the top exterior power.** Let `M` be a finite projective module of
constant rank `d`. The wedges `v₁ ∧ ⋯ ∧ v_d` of vectors from a set `s` span `⋀ᵈ M` exactly when `s`
spans `M`. -/
theorem span_image_ιMulti_eq_top_iff_of_rankAtStalk_eq [Module.Finite R M]
    [Module.Projective R M] {d : ℕ} (hd : ∀ p, rankAtStalk (R := R) M p = d) {s : Set M} :
    Submodule.span R (ιMulti R d '' {v | Set.range v ⊆ s}) = ⊤ ↔ Submodule.span R s = ⊤ := by
  refine ⟨fun h ↦ ?_, ιMulti_span_of_span R d M⟩
  rw [← (Submodule.span R s).range_subtype, LinearMap.range_eq_top,
    LinearMap.surjective_iff_forall_surjective_lTensor_residueField]
  intro p
  let K := p.asIdeal.ResidueField
  have hK : finrank K (K ⊗[R] M) = d := by rw [← hd p, rankAtStalk_eq]
  let W := Submodule.span K (TensorProduct.mk R K M 1 '' s)
  suffices hW : W = ⊤ by
    rw [← LinearMap.baseChange_eq_lTensor, ← LinearMap.range_eq_top]
    refine top_le_iff.1 (hW.symm.trans_le (Submodule.span_le.2 ?_))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨1 ⊗ₜ ⟨x, Submodule.subset_span hx⟩, by simp⟩
  by_contra hW
  -- Otherwise the wedges of vectors from `s` vanish in `⋀ᵈ (K ⊗ M)`, a line spanned by them.
  have hwedge (v : Fin d → M) (hv : Set.range v ⊆ s) : (1 : K) ⊗ₜ[R] ιMulti R d v = 0 := by
    rw [← baseChangeEquiv_symm_ιMulti_one_tmul, LinearEquiv.map_eq_zero_iff]
    by_contra hne
    refine hW (top_le_iff.1 ?_)
    rw [← ((ιMulti_ne_zero_iff _).1 hne).span_eq_top_of_card_eq_finrank' (by simp [hK])]
    refine Submodule.span_mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨v k, hv ⟨k, rfl⟩, rfl⟩
  have h0 : TensorProduct.mk R K (⋀[R]^d M) 1 = 0 :=
    LinearMap.ext_on h fun _ ⟨v, hv, hx⟩ ↦ hx ▸ hwedge v hv
  have h1 : finrank K (K ⊗[R] ⋀[R]^d M) = 1 := by
    rw [← rankAtStalk_eq, rankAtStalk_eq_choose, hd, Nat.choose_self]
  have : Subsingleton (K ⊗[R] ⋀[R]^d M) := by
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      simpa [TensorProduct.smul_tmul'] using congrArg (a • ·) (LinearMap.congr_fun h0 x)
    | add x y hx hy => rw [hx, hy, add_zero]
  simp [finrank_zero_of_subsingleton] at h1

end exteriorPower

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- **Wedges that generate the determinant.** Let `M` be a finite projective module of constant rank
`d`. The wedges `v₁ ∧ ⋯ ∧ v_d` of vectors from a set `s` span the determinant of `M` exactly when
`s` spans `M`. -/
theorem span_image_projectiveDeterminantOfExteriorPower_ιMulti_eq_top_iff {d : ℕ}
    (hd : ∀ p, rankAtStalk (R := R) M p = d) {s : Set M} :
    Submodule.span R
        ((fun v ↦ projectiveDeterminantOfExteriorPower d (exteriorPower.ιMulti R d v)) ''
          {v : Fin d → M | Set.range v ⊆ s}) = ⊤ ↔
      Submodule.span R s = ⊤ := by
  rw [← exteriorPower.span_image_ιMulti_eq_top_iff_of_rankAtStalk_eq hd, ← Set.image_image,
    ← LinearMap.map_span]
  exact Submodule.map_eq_top_iff
    (e := LinearEquiv.ofBijective _ (projectiveDeterminantOfExteriorPower_bijective hd))

end TauCeti
