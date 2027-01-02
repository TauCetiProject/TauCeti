/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.QuantumGroups.UqSl2.TypeOne.Classification
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Basic

/-!
# Finite sums and positive Clebsch--Gordan decomposition

Finite products of positive representations realize the categorical finite biproducts.
The native Clebsch--Gordan map then gives its isomorphism inside the positive category.

## References

* J. C. Jantzen, Lectures on Quantum Groups, Sections 5.2--5.4.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace TauCeti.UqSl2.TypeOne

variable (q : ℂ) [Fact (q ≠ 0)] {ι : Type} [Fintype ι] (f : ι → TypeOne q)

/-- The native product carrier of finitely many positive representations. -/
@[expose]
def pi : TypeOne q := of q (Π i, (f i).obj)
  (IsWeightModule.pi (fun i => (f i).property))

/-- The coordinate projections form a fan in the positive full subcategory. -/
@[expose]
def piFan : Fan f := Fan.mk (pi q f) fun i =>
  ObjectProperty.homMk (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.proj i)))

/-- The native product has the actual categorical finite-product universal property. -/
def piFanIsLimit : IsLimit (piFan q f) where
  lift s := ObjectProperty.homMk (ObjectProperty.homMk (ModuleCat.ofHom
    (LinearMap.pi fun i => (s.π.app ⟨i⟩).hom.hom.hom)))
  fac s j := by ext x; rfl
  uniq s m hm := by
    ext x
    apply funext
    intro i
    exact congrArg (fun g => g.hom.hom.hom x) (hm ⟨i⟩)

/-- The finite product carrier is the chosen finite biproduct in the positive category. -/
def piIsoBiproduct : pi q f ≅ ⨁ f :=
  (piFanIsLimit q f).conePointUniqueUpToIso (biproduct.isLimit f)

variable {q}


/-- Every object of the positive category is a finite biproduct of positive ladder modules
at a generic parameter, using the actual chosen categorical biproduct. -/
theorem exists_iso_biproduct (hq : IsGenericQuantumParameter q) (X : TypeOne q) :
    ∃ (n : ℕ) (m : Fin n → ℕ), Nonempty (X ≅ ⨁ (fun i => ladderModule q (m i))) := by
  obtain ⟨n, m, ⟨e⟩⟩ := IsTypeOne.exists_linearEquiv_pi_ladderModule hq X.property
  let eP : X.obj ≃ₗ[UqSl2 q] (pi q (fun i => ladderModule q (m i))).obj := e
  exact ⟨n, m, ⟨(typeOne q).isoMk eP.toFiniteHopfModuleCatIso ≪≫ piIsoBiproduct q _⟩⟩

/-- The Clebsch--Gordan decomposition is an isomorphism in the positive full subcategory,
with the finite sum realized by its actual categorical biproduct. -/
def clebschGordanIso (hq : IsGenericQuantumParameter q) (m n : ℕ) :
    ladderModule q m ⊗ ladderModule q n ≅
      ⨁ (fun j : Fin (min m n + 1) => ladderModule q (m + n - 2 * j)) := by
  have comparison (M N : FiniteHopfModuleCat ℂ (UqSl2 q))
      (eM : M ≃ₗ[UqSl2 q] LadderModule q m 1)
      (eN : N ≃ₗ[UqSl2 q] LadderModule q n 1) :
      (M ⊗ N : FiniteHopfModuleCat ℂ (UqSl2 q)) ≃ₗ[UqSl2 q]
        BialgebraModule.Tensor ℂ (UqSl2 q) (LadderModule q m 1) (LadderModule q n 1) := by
    with_unfolding_all exact BialgebraModule.tensorCongr ℂ (UqSl2 q) eM eN
  let e : (Π j : Fin (min m n + 1), LadderModule q (m + n - 2 * j) 1) ≃ₗ[UqSl2 q]
      BialgebraModule.Tensor ℂ (UqSl2 q) (LadderModule q m 1) (LadderModule q n 1) := by
    exact Eq.mp (congrArg (fun ε : ℤˣ =>
      (Π j : Fin (min m n + 1), LadderModule q (m + n - 2 * j) ε) ≃ₗ[UqSl2 q]
        BialgebraModule.Tensor ℂ (UqSl2 q) (LadderModule q m 1) (LadderModule q n 1))
      (mul_one (1 : ℤˣ)))
      (clebschGordanEquiv (m := m) (n := n) (ε := (1 : ℤˣ)) (δ := (1 : ℤˣ)) hq)
  let c := comparison (ladderModule q m).obj (ladderModule q n).obj
    (LinearEquiv.refl _ _) (LinearEquiv.refl _ _)
  let eP : (pi q (fun j : Fin (min m n + 1) => ladderModule q (m + n - 2 * j))).obj ≃ₗ[UqSl2 q]
      (Π j : Fin (min m n + 1), LadderModule q (m + n - 2 * j) 1) := LinearEquiv.refl _ _
  let eC : pi q (fun j : Fin (min m n + 1) => ladderModule q (m + n - 2 * j)) ≅
      ladderModule q m ⊗ ladderModule q n :=
    (typeOne q).isoMk ((eP.trans (e.trans c.symm)).toFiniteHopfModuleCatIso)
  exact eC.symm ≪≫ piIsoBiproduct q _

end TauCeti.UqSl2.TypeOne
