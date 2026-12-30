/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import TauCeti.RepresentationTheory.Finsupp
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Descent of isomorphisms of representations along field extensions

Let `ρ` and `σ` be representations of a monoid over a field `K`, with `ρ` finite-dimensional. If
they become equivalent over a nonzero commutative `K`-algebra `L`, they are already equivalent over
`K` (`Representation.nonempty_equiv_of_nonempty_equiv_baseChange`). This is the Noether–Deuring
theorem; for instance `V ≅ W` over `K` if and only if
`AlgebraicClosure K ⊗ V ≅ AlgebraicClosure K ⊗ W`. The representations need not be semisimple, and
the field `K` may be finite. The version for continuous representations is
`TauCeti.ContinuousRep.nonempty_iso_of_nonempty_equiv_baseChange`, in
`TauCeti.RepresentationTheory.Continuous.NoetherDeuring`.

If `L` is finite over `K`, an equivalence over `L` is in particular one over `K` between
`L ⊗ V = V ^ n` and `L ⊗ W = W ^ n` for `n = [L : K]`, and the Krull–Schmidt theorem gives `V ≅ W`.
In general, in bases of `V` and `W` an equivalence over `L` is an invertible matrix. It has entries
in a `K`-subalgebra of finite type, and the residue field of a maximal ideal of this subalgebra is
finite over `K`.

## Main results

* `Representation.nonempty_equiv_of_nonempty_equiv_baseChange`: **the Noether–Deuring theorem.**
  Representations that are equivalent after scalar extension are equivalent.
* `Representation.nonempty_equiv_baseChange_iff`: the same as an equivalence of statements.
* `Representation.nonempty_equiv_baseChange_iff_exists_matrix`: in bases, an equivalence after
  scalar extension is an invertible matrix which intertwines the matrices of the representations.

## References

* C. W. Curtis and I. Reiner, *Representation theory of finite groups and associative algebras*,
  Theorem 29.7 (Noether–Deuring).
* H. Darmon, F. Diamond and R. Taylor, *Fermat's Last Theorem*, proof of Proposition 2.6.
-/

public section

open Module TensorProduct
open scoped MonoidAlgebra

namespace Representation

section Matrix

variable {K G V W : Type*} [CommRing K] [Monoid G] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W]

open Matrix in
/-- In bases of `V` and `W`, an equivalence over `A` is an invertible matrix `P` over `A` with
`P ρ(g) = σ(g) P` for the matrices of the representations over `K`. -/
theorem nonempty_equiv_baseChange_iff_exists_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K V) (c : Basis ι K W) (A : Type*) [CommRing A] [Algebra K A]
    (ρ : Representation K G V) (σ : Representation K G W) :
    Nonempty ((baseChange A ρ).Equiv (baseChange A σ)) ↔ ∃ P : GL ι A, ∀ g,
      P.val * (LinearMap.toMatrix b b (ρ g)).map (algebraMap K A) =
        (LinearMap.toMatrix c c (σ g)).map (algebraMap K A) * P.val := by
  let bA := Algebra.TensorProduct.basis A b
  let cA := Algebra.TensorProduct.basis A c
  have key (f : A ⊗[K] V →ₗ[A] A ⊗[K] W) (g : G) :
      f ∘ₗ baseChange A ρ g = baseChange A σ g ∘ₗ f ↔
        LinearMap.toMatrix bA cA f * (LinearMap.toMatrix b b (ρ g)).map (algebraMap K A) =
          (LinearMap.toMatrix c c (σ g)).map (algebraMap K A) * LinearMap.toMatrix bA cA f := by
    rw [← LinearMap.toMatrix_baseChange, ← LinearMap.toMatrix_baseChange, ← LinearMap.toMatrix_comp,
      ← LinearMap.toMatrix_comp, baseChange_apply, baseChange_apply]
    exact (LinearMap.toMatrix bA cA).injective.eq_iff.symm
  refine ⟨fun ⟨e⟩ ↦ ⟨⟨LinearMap.toMatrix bA cA e.toLinearMap,
    LinearMap.toMatrix cA bA e.symm.toLinearMap, ?_, ?_⟩,
      fun g ↦ (key _ g).1 (e.isIntertwining' g)⟩, fun ⟨P, hP⟩ ↦ ?_⟩
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id cA]
    exact congrArg _ (LinearMap.ext e.apply_symm_apply)
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id bA]
    exact congrArg _ (LinearMap.ext e.symm_apply_apply)
  · let e : A ⊗[K] V ≃ₗ[A] A ⊗[K] W :=
      .ofLinearMap (Matrix.toLin bA cA P.val) (Matrix.toLin cA bA P⁻¹.val)
      (by rw [← Matrix.toLin_mul, P.mul_inv, Matrix.toLin_one])
      (by rw [← Matrix.toLin_mul, P.inv_mul, Matrix.toLin_one])
    exact ⟨.mk e fun g ↦ (key _ g).2 (by simpa [e] using hP g)⟩

end Matrix

variable {K L G V W : Type*} [Field K] [CommRing L] [Algebra K L] [Monoid G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- In a basis of `L` over `K`, the representation `L ⊗ V` is a direct sum of copies of `V`. -/
private theorem equivFinsuppOfBasisLeft_baseChange {ι : Type*} [DecidableEq ι] (b : Basis ι K L)
    (ρ : Representation K G V) (g : G) (x : L ⊗[K] V) :
    equivFinsuppOfBasisLeft b (ρ.baseChange L g x) =
      ρ.finsupp ι g (equivFinsuppOfBasisLeft b x) := by
  ext i
  rw [baseChange_apply, LinearMap.baseChange_eq_lTensor,
    Basis.equivFinsuppOfBasisLeft_lTensor_apply, finsupp_apply_apply]

/-- The Noether–Deuring theorem for a finite algebra `L`, by the Krull–Schmidt theorem. -/
private theorem nonempty_equiv_of_equiv_baseChange_of_finite [FiniteDimensional K V]
    [Nontrivial L] [Module.Finite K L] {ρ : Representation K G V}
    {σ : Representation K G W} (e : (baseChange L ρ).Equiv (baseChange L σ)) :
    Nonempty (ρ.Equiv σ) := by
  classical
  let b := Module.finBasis K L
  have : Nonempty (Fin (finrank K L)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  let eV := equivFinsuppOfBasisLeft (N := V) b
  let eW := equivFinsuppOfBasisLeft (N := W) b
  let f : (ρ.finsupp (Fin (finrank K L))).Equiv (σ.finsupp (Fin (finrank K L))) :=
    .mk (eV.symm ≪≫ₗ e.toLinearEquiv.restrictScalars K ≪≫ₗ eW) fun g ↦ LinearMap.ext fun x ↦ by
      obtain ⟨y, rfl⟩ := eV.surjective x
      have h := IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g y
      simp only [Equiv.coe_toIntertwiningMap] at h
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, eV, eW,
        ← equivFinsuppOfBasisLeft_baseChange, LinearEquiv.symm_apply_apply]
      exact congrArg eW h
  have : Module.Finite K ρ.asModule := inferInstanceAs (Module.Finite K V)
  have : IsNoetherian K[G] ρ.asModule := isNoetherian_of_tower K inferInstance
  have : IsArtinian K[G] ρ.asModule := isArtinian_of_tower K inferInstance
  exact ((Finsupp.linearEquivFunOnFinite ..).symm ≪≫ₗ (ρ.finsuppAsModuleEquiv _).symm ≪≫ₗ
    TauCeti.Representation.asModuleLinearEquivOfEquiv f ≪≫ₗ σ.finsuppAsModuleEquiv _ ≪≫ₗ
      Finsupp.linearEquivFunOnFinite ..).nonempty_linearEquiv_of_fun_linearEquiv.map
        TauCeti.Representation.equivOfAsModuleLinearEquiv

open Matrix in
/-- **The Noether–Deuring theorem.** Two representations of a monoid over a field `K`, the first of
which is finite-dimensional, that become equivalent after extending scalars to a nonzero commutative
`K`-algebra `L` (for instance an algebraic closure of `K`) are already equivalent over `K`. -/
theorem nonempty_equiv_of_nonempty_equiv_baseChange [Nontrivial L] [FiniteDimensional K V]
    (ρ : Representation K G V) (σ : Representation K G W)
    (h : Nonempty ((baseChange L ρ).Equiv (baseChange L σ))) : Nonempty (ρ.Equiv σ) := by
  classical
  have ⟨e⟩ := h
  have : Module.Finite L (L ⊗[K] W) := .equiv e.toLinearEquiv
  have : FiniteDimensional K W := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat L
  have hd : finrank K W = finrank K V := by simpa using e.symm.toLinearEquiv.finrank_eq
  let b := Module.finBasis K V
  let c := Module.finBasisOfFinrankEq K W hd
  obtain ⟨P, hP⟩ := (nonempty_equiv_baseChange_iff_exists_matrix b c L ρ σ).1 h
  -- The matrix `P` is defined over a subalgebra `S` of finite type.
  obtain ⟨S, hS, hle⟩ := Matrix.GeneralLinearGroup.exists_fg_le_range_map_val (R := K)
    (inferInstance : (Subgroup.zpowers P).FG)
  have hval : (S.val : S →+* L) = algebraMap S L := by
    rw [Subalgebra.algebraMap_eq, Algebra.algebraMap_self, RingHom.id_comp]
  rw [hval] at hle
  obtain ⟨Q, rfl⟩ := hle (Subgroup.mem_zpowers P)
  have : Algebra.FiniteType K S := S.fg_iff_finiteType.mp hS
  -- Specialize at a maximal ideal of `S`.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let := Ideal.Quotient.field m
  have : Module.Finite K (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (S ⧸ m)
  obtain ⟨e⟩ := (nonempty_equiv_baseChange_iff_exists_matrix b c (S ⧸ m) ρ σ).2
    ⟨Q.map (algebraMap S (S ⧸ m)), fun g ↦ by
      have h : Q.val * (LinearMap.toMatrix b b (ρ g)).map (algebraMap K S) =
          (LinearMap.toMatrix c c (σ g)).map (algebraMap K S) * Q.val :=
        Matrix.map_injective (f := algebraMap S L) (FaithfulSMul.algebraMap_injective S L) <| by
          simpa [Matrix.map_mul, Function.comp_def, ← IsScalarTower.algebraMap_apply] using hP g
      simpa [Matrix.map_mul, Function.comp_def, ← IsScalarTower.algebraMap_apply] using
        congrArg (fun M : Matrix _ _ S ↦ M.map (algebraMap S (S ⧸ m))) h⟩
  exact nonempty_equiv_of_equiv_baseChange_of_finite e

/-- Representations of a monoid over a field `K`, the first of which is finite-dimensional, are
equivalent if and only if they are equivalent after extending scalars to a nonzero commutative
`K`-algebra. -/
theorem nonempty_equiv_baseChange_iff [Nontrivial L] [FiniteDimensional K V]
    (ρ : Representation K G V) (σ : Representation K G W) :
    Nonempty ((baseChange L ρ).Equiv (baseChange L σ)) ↔ Nonempty (ρ.Equiv σ) :=
  ⟨nonempty_equiv_of_nonempty_equiv_baseChange ρ σ, fun ⟨e⟩ ↦ ⟨e.baseChange L⟩⟩

end Representation
