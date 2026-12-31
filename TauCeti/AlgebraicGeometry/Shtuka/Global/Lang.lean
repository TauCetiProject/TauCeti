/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.Etale.PartialFrobenius.FixedFrame
import TauCeti.AlgebraicGeometry.Frobenius.Partial.GlobalSections
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.Shtuka.Global.FrobeniusMatrix
import TauCeti.RingTheory.Flat.FaithfullyFlat.FiniteCover

/-!
# Lang's theorem for a partial Frobenius

Let `k` be a finite field with `q` elements, `R` a commutative `k`-algebra, `B` a finite commutative
`k`-algebra and `A` an invertible matrix over `R ⊗[k] B`. Over a separably closed field `K` over `R`
there is an invertible matrix `h` over `K ⊗[k] B` with `A * φ(h) = h`, where `φ` is the partial
Frobenius `c ⊗ x ↦ c ^ q ⊗ x`. So the algebra of fixed frames of `A`, which represents these
matrices, has points over all separably closed fields over `R`. Since it is étale, it is faithfully
flat over `R`.

The proof of the first statement is geometric. The matrix `A` defines a shtuka without legs on
`Spec B` over `Spec K`, which is trivial by Lang's theorem, see
`TauCeti.AlgebraicGeometry.GlobalShtuka.nonempty_iso_trivial`.

## Main results

* `TauCeti.PartialFrobenius.exists_isUnit_partialFrobeniusMul_eq_self`: Lang's theorem for the
  partial Frobenius of `K ⊗[k] B`, for `K` separably closed;
* `TauCeti.PartialFrobenius.FixedFrameAlgebra.nonempty_algHom_of_isSepClosed`: the algebra of fixed
  frames of an invertible matrix has a point over every separably closed field over `R`;
* `TauCeti.PartialFrobenius.FixedFrameAlgebra.faithfullyFlat`: it is faithfully flat over `R`.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, Modular functions of one
  variable III, Lecture Notes in Math. 350 (1973), §4.1.
-/

public section

open CategoryTheory Limits Matrix
open scoped TensorProduct

universe u

namespace TauCeti.PartialFrobenius

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme TauCeti.AlgebraicGeometry
open Algebra.TensorProduct (lTensor)
open Matrix.GeneralLinearGroup (mapEquiv)

/-- Let `X` be finite over `k` and `K` separably closed. Over `K`, every shtuka on `X` without legs
is trivial, by Lang's theorem. So for every invertible matrix `A` over `R ⊗[k] Γ(X, 𝒪_X)` there is
an invertible `h` over `K ⊗[k] Γ(X, 𝒪_X)` with `A * φ(h) = h`. -/
private theorem exists_partialFrobeniusMul_eq_self_of_isFinite {k R : Type u} [Field k] [Fintype k]
    [CommRing R] [Algebra k R] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsFinite f] {n : ℕ}
    (K : Type u) [Field K] [IsSepClosed K] [Algebra k K] [Algebra R K] [IsScalarTower k R K] :
    letI : Algebra k Γ(X, ⊤) := ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
    ∀ A : GL (Fin n) (R ⊗[k] Γ(X, ⊤)),
      ∃ h : GL (Fin n) (K ⊗[k] Γ(X, ⊤)), A.val.partialFrobeniusMul h.val = h.val := by
  let : Algebra k Γ(X, ⊤) := ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  have hf : algebraMap k Γ(X, ⊤) = ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom :=
    RingHom.algebraMap_toAlgebra _
  intro A
  have : IsAffine X := isAffine_of_isAffineHom f
  obtain ⟨p, _⟩ := CharP.exists k
  obtain ⟨a, hp, ha⟩ := FiniteField.card k p
  have : Fact p.Prime := ⟨hp⟩
  rw [← Nat.card_eq_fintype_card] at ha
  have hU (j : Fin 0) : legsCompl (PEmpty.elim : PEmpty.{1} → Fin 0)
      (PEmpty.elim : PEmpty.{1} → (Over.mk (Spec.algebraMap k K) ⟶ Over.mk f)) j = ⊤ :=
    legsCompl_eq_top _ isEmptyElim
  obtain ⟨g, hg⟩ := (GlobalShtuka.nonempty_ofMatrix_iso_trivial_iff fun j ↦
    have := FiniteLocallyFreeSheaf.isEquivalence_pullback_ι_of_eq_top (hU j)
    inferInstance).mp <| GlobalShtuka.nonempty_iso_trivial hU <|
    GlobalShtuka.ofMatrix ha _ _ <| (mapEquiv _ (tensorGlobalSectionsEquiv hf R) A).map
      (baseChangeMap f (specOverMap (IsScalarTower.toAlgHom k R K))).appTop.hom
  obtain ⟨h, hh⟩ := (mapEquiv (Fin n) (tensorGlobalSectionsEquiv hf K)).surjective g⁻¹
  obtain rfl := inv_eq_iff_eq_inv.mp hh.symm
  exact ⟨h, (partialFrobeniusMul_eq_self_iff_inv_mul_eq hf A h).mpr hg⟩

variable {k R B : Type u} [Field k] [Fintype k] [CommRing R] [Algebra k R] [CommRing B]
  [Algebra k B] {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι (R ⊗[k] B)}

/-- **Lang's theorem for a partial Frobenius.** Let `B` be a finite algebra over the finite field
`k`, let `R` be a `k`-algebra and let `K` be a separably closed field over `R`. For every invertible
matrix `A` over `R ⊗[k] B` there is an invertible matrix `h` over `K ⊗[k] B` with `A * φ(h) = h`,
where `φ` is the partial Frobenius `c ⊗ x ↦ c ^ q ⊗ x`. -/
theorem exists_isUnit_partialFrobeniusMul_eq_self [Module.Finite k B] (hA : IsUnit A) (K : Type u)
    [Field K] [IsSepClosed K] [Algebra k K] [Algebra R K] [IsScalarTower k R K] :
    ∃ h : Matrix ι ι (K ⊗[k] B), IsUnit h ∧ A.partialFrobeniusMul h = h := by
  let f : Spec (.of B) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k B))
  have : IsFinite f := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  -- With this algebra structure, `B` is `Γ(Spec B, 𝒪)` as a `k`-algebra.
  let : Algebra k Γ(Spec (.of B), ⊤) := ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  let e : B ≃ₐ[k] Γ(Spec (.of B), ⊤) :=
    AlgEquiv.ofCommutes (ΓSpecRingEquiv B).symm fun c ↦ by
      rw [RingHom.algebraMap_toAlgebra, ΓSpecRingEquiv_symm_apply, CommRingCat.hom_comp,
        RingHom.comp_apply, Spec.map_appTop_ΓSpecIso_inv, CommRingCat.ofHom_apply]
  let σ := Fintype.equivFin ι
  let A₁ := A.submatrix σ.symm σ.symm
  have hσ : A₁.submatrix σ σ = A := by simp [A₁]
  obtain ⟨A₂, hA₂⟩ := ((isUnit_submatrix_equiv σ.symm σ.symm).mpr hA).map
    (lTensor (S := k) R e.toAlgHom).mapMatrix
  obtain ⟨h, hh⟩ := exists_partialFrobeniusMul_eq_self_of_isFinite f K A₂
  have hA₁ : A₂.val.map (lTensor (S := k) R e.symm.toAlgHom) = A₁ := by
    rw [hA₂, AlgHom.mapMatrix_apply, Matrix.map_map, ← AlgHom.coe_comp,
      ← Algebra.TensorProduct.map_comp]
    simp [A₁]
  have h₁ := partialFrobeniusMul_map_lTensor A₂.val e.symm.toAlgHom h.val
  rw [hh, hA₁] at h₁
  refine ⟨(h.val.map (lTensor (S := k) K e.symm.toAlgHom)).submatrix σ σ, ?_, ?_⟩
  · rw [isUnit_submatrix_equiv, ← AlgHom.mapMatrix_apply]
    exact h.isUnit.map _
  · conv_rhs => rw [← h₁]
    rw [partialFrobeniusMul_def, partialFrobeniusMul_def,
      ← submatrix_mul_equiv _ _ σ σ σ]
    simp only [submatrix_map, hσ]

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ k B)

/-- If `A` is invertible, the algebra of fixed frames has a point with values in every separably
closed field `K` over `R`. -/
theorem FixedFrameAlgebra.nonempty_algHom_of_isSepClosed (hA : IsUnit A) (K : Type u) [Field K]
    [IsSepClosed K] [Algebra R K] : Nonempty (FixedFrameAlgebra b A →ₐ[R] K) := by
  let : Algebra k K := Algebra.compHom K (algebraMap k R)
  have : IsScalarTower k R K := .of_algebraMap_eq' rfl
  have := Module.Finite.of_basis b
  obtain ⟨h, hu, hh⟩ := exists_isUnit_partialFrobeniusMul_eq_self hA K
  exact ⟨FixedFrameAlgebra.lift h hh hu⟩

/-- If `A` is invertible, the algebra of fixed frames is faithfully flat over `R`. -/
theorem FixedFrameAlgebra.faithfullyFlat (hA : IsUnit A) :
    Module.FaithfullyFlat R (FixedFrameAlgebra b A) :=
  .of_nonempty_algHom_algebraicClosure fun _ ↦
    FixedFrameAlgebra.nonempty_algHom_of_isSepClosed b hA _

end TauCeti.PartialFrobenius
