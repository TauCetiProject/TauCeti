/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.AlgebraicGeometry.Modules.RingAction
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.LinearAlgebra.Basis.BaseChange.Algebra

/-!
# Sheaves that are locally free over `𝒪_S ⊗ R`

Let `M` be a quasi-coherent sheaf on a scheme `S` with an action `act : R →+* End M` of a ring `R`.
The sections of `M` over an affine open `U` form a module over `Γ(S, U) ⊗[ℤ] R`, and
`IsTensorFreeAt act r x` says that this module is free of rank `r` for some affine open `U ∋ x`.
If `R` is finite and free over `ℤ`, for example the ring of integers of a number field, then
`𝒪_S ⊗ R` is a finite locally free sheaf of algebras, and the condition says that `M` is isomorphic
to `(𝒪_S ⊗ R)^r` near `x`, compatibly with the actions of `R`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.IsTensorFreeAt act r x`: near `x`, the sheaf `M` is free of
  rank `r` over `𝒪_S ⊗ R`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isTensorFreeAt_iff_of_iso`: invariance under equivariant
  isomorphisms.
* `AlgebraicGeometry.Scheme.Modules.IsTensorFreeAt.pullbackAction`: stability under base change.
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_forall_exists_isTensorFreeAt`: if `R` is
  finite and free over `ℤ`, a sheaf that is locally free of finite rank over `𝒪_S ⊗ R` is finite
  locally free over `𝒪_S`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_of_isTensorFreeAt`: its rank over
  `𝒪_S` is then `r` times the rank of `R` over `ℤ`.
-/

public section

open CategoryTheory TauCeti
open scoped TensorProduct

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {M : S.Modules} {R : Type*} [Ring R]

/-- The sheaf `M`, with its action of `R`, is **free of rank `r` over `𝒪_S ⊗ R` near `x`**: for
some affine open neighbourhood `U` of `x`, the sections `Γ(M, U)` form a free module of rank `r`
over `Γ(S, U) ⊗[ℤ] R`. This is meant for quasi-coherent `M`, which are determined over `U` by
`Γ(M, U)`, and for `R` finite and free over `ℤ`. -/
def IsTensorFreeAt (act : R →+* End M) (r : ℕ) (x : S) : Prop :=
  ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U ∧
    letI := sectionsTensorModule act U
    Nonempty (Module.Basis (Fin r) (Γ(S, U) ⊗[ℤ] R) Γ(M, U))

theorem isTensorFreeAt_iff {act : R →+* End M} {r : ℕ} {x : S} :
    IsTensorFreeAt act r x ↔ ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U ∧
      letI := sectionsTensorModule act U
      Nonempty (Module.Basis (Fin r) (Γ(S, U) ⊗[ℤ] R) Γ(M, U)) :=
  Iff.rfl

/-- Local freeness over `𝒪_S ⊗ R` is invariant under `R`-equivariant isomorphisms. -/
theorem isTensorFreeAt_iff_of_iso {N : S.Modules} {act : R →+* End M} {actN : R →+* End N}
    (e : M ≅ N) (he : ∀ a, (act a).asHom ≫ e.hom = e.hom ≫ (actN a).asHom) {r : ℕ} {x : S} :
    IsTensorFreeAt act r x ↔ IsTensorFreeAt actN r x := by
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  let := sectionsTensorModule act U
  let := sectionsTensorModule actN U
  let E : Γ(M, U) ≃ₗ[Γ(S, U) ⊗[ℤ] R] Γ(N, U) :=
    { toFun := e.hom.app U
      map_add' := map_add _
      map_smul' t m := by
        rw [RingHom.id_apply, sectionsTensorModule_smul, sectionsTensorModule_smul]
        exact app_sectionsTensorAction_of_comm he U t m
      invFun := e.inv.app U
      left_inv := e.modules_hom_inv_id_app_apply U
      right_inv := e.modules_inv_hom_id_app_apply U }
  exact ⟨fun ⟨b⟩ ↦ ⟨b.map E⟩, fun ⟨b⟩ ↦ ⟨b.map E.symm⟩⟩

/-- **Base change of local freeness**: if the quasi-coherent sheaf `M` is free of rank `r` over
`𝒪_S ⊗ R` near `f t`, then `f^* M` is free of rank `r` over `𝒪_T ⊗ R` near `t`. -/
theorem IsTensorFreeAt.pullbackAction [M.IsQuasicoherent] {act : R →+* End M} {r : ℕ}
    {T : Scheme.{u}} {f : T ⟶ S} {t : T} (h : IsTensorFreeAt act r (f t)) :
    IsTensorFreeAt (pullbackAction act f) r t := by
  obtain ⟨U, hU, hxU, ⟨b⟩⟩ := h
  obtain ⟨V, hV, htV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := t) (U := f ⁻¹ᵁ U) hxU
  refine ⟨V, hV, htV, ?_⟩
  let := (f.appLE U V hVU).hom.toAlgebra
  let := Module.compHom Γ((pullback f).obj M, V) (f.appLE U V hVU).hom
  have := IsScalarTower.of_compHom Γ(S, U) Γ(T, V) Γ((pullback f).obj M, V)
  let := sectionsTensorModule act U
  let := sectionsTensorModule (Scheme.Modules.pullbackAction act f) V
  have := isScalarTower_sectionsTensorModule act U
  have := isScalarTower_sectionsTensorModule (Scheme.Modules.pullbackAction act f) V
  let φ : Γ(S, U) ⊗[ℤ] R →ₐ[Γ(S, U)] Γ(T, V) ⊗[ℤ] R :=
    Algebra.TensorProduct.map (Algebra.ofId Γ(S, U) Γ(T, V)) (.id ℤ R)
  have hφ_apply (a : Γ(S, U) ⊗[ℤ] R) :
      φ a = Algebra.TensorProduct.map (f.appLE U V hVU).hom.toIntAlgHom (.id ℤ R) a := by
    induction a using TensorProduct.inductionOn with
    | tmul s r =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Algebra.ofId_apply,
        RingHom.algebraMap_toAlgebra, RingHom.toIntAlgHom_apply]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have hφ : IsBaseChange Γ(T, V) φ.toLinearMap :=
    isBaseChange_tensorProduct_map (R := ℤ) (P := R) _ (IsBaseChange.linearMap Γ(S, U) Γ(T, V))
  refine ⟨hφ.basisOfAlgHom (f.isBaseChange_pullbackSectionsLE_appLE M hU hV hVU) (fun a m ↦ ?_) b⟩
  rw [LinearMap.coe_toLinearMapOfCompHom, sectionsTensorModule_smul, sectionsTensorModule_smul,
    hφ_apply]
  exact pullbackSectionsLE_sectionsTensorAction act f hVU a m

/-- A basis of `Γ(M, U)` over `Γ(S, U) ⊗[ℤ] R` and a basis of `R` over `ℤ` give a basis of
`Γ(M, U)` over `Γ(S, U)`, indexed by the pairs. -/
def basisSectionsOfTensor (act : R →+* End M) {U : S.Opens} {ι κ : Type*}
    (c : Module.Basis κ ℤ R)
    (b : letI := sectionsTensorModule act U; Module.Basis ι (Γ(S, U) ⊗[ℤ] R) Γ(M, U)) :
    Module.Basis (κ × ι) Γ(S, U) Γ(M, U) :=
  letI := sectionsTensorModule act U
  haveI := isScalarTower_sectionsTensorModule act U
  (Algebra.TensorProduct.basis Γ(S, U) c).smulTower b

@[simp]
theorem basisSectionsOfTensor_apply (act : R →+* End M) {U : S.Opens} {ι κ : Type*}
    (c : Module.Basis κ ℤ R)
    (b : letI := sectionsTensorModule act U; Module.Basis ι (Γ(S, U) ⊗[ℤ] R) Γ(M, U)) (k : κ)
    (i : ι) :
    letI := sectionsTensorModule act U
    basisSectionsOfTensor act c b (k, i) = (act (c k)).asHom.app U (b i) := by
  let := sectionsTensorModule act U
  have := isScalarTower_sectionsTensorModule act U
  rw [basisSectionsOfTensor, Module.Basis.smulTower_apply, Algebra.TensorProduct.basis_apply,
    sectionsTensorModule_smul, sectionsTensorAction_tmul_apply, one_smul]

/-- If `R` is finite and free over `ℤ`, a quasi-coherent sheaf that is free of finite rank over
`𝒪_S ⊗ R` near every point is finite locally free over `𝒪_S`. The rank may depend on the point. -/
theorem isFiniteLocallyFree_of_forall_exists_isTensorFreeAt [M.IsQuasicoherent] [Module.Free ℤ R]
    [Module.Finite ℤ R] {act : R →+* End M} (h : ∀ x, ∃ r, IsTensorFreeAt act r x) :
    isFiniteLocallyFree S M := by
  choose r U hU hxU hb using h
  refine M.isFiniteLocallyFree_of_finite_projective_sections U hU
    (top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxU x⟩) fun x ↦ ?_
  let B := basisSectionsOfTensor act (Module.Free.chooseBasis ℤ R) (hb x).some
  exact ⟨.of_basis B, .of_basis B⟩

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {R : Type*} [Ring R]

/-- If `E` is free of rank `r` over `𝒪_S ⊗ R` near `x`, then its rank at `x` over `𝒪_S` is `r`
times the rank of `R` over `ℤ`. -/
theorem rank_apply_of_isTensorFreeAt [Module.Free ℤ R]
    (E : FiniteLocallyFreeSheaf S) {act : R →+* End E.obj} {r : ℕ} {x : S}
    (h : IsTensorFreeAt act r x) : E.rank x = Module.finrank ℤ R * r := by
  obtain ⟨U, hU, hxU, ⟨b⟩⟩ := h
  rw [E.rank_apply_eq_natCard_of_basis_sections hU hxU
      (basisSectionsOfTensor act (Module.Free.chooseBasis ℤ R) b),
    Nat.card_prod, Nat.card_fin,
    Module.finrank_eq_nat_card_basis (Module.Free.chooseBasis ℤ R)]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
