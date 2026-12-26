/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
public import TauCeti.AlgebraicTopology.CosimplicialObject.BaseChangeIso
public import TauCeti.Algebra.MonoidAlgebra.Cech

/-!
# Frobenius base change of a monoid algebra Čech nerve

Coordinates on each monoid algebra tensor product form a cosimplicial isomorphism.
For the twist by the base Frobenius this gives a relative Frobenius comparison
with arbitrary modules over the twisted cosimplicial algebra.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology
open scoped TensorProduct AddMonoidAlgebra

universe u v

namespace AddMonoidAlgebra

variable (k : Type u) [CommRing k] (G : Type v) [AddCommMonoid G]

/-- Monoid algebra Čech nerves commute with extension of scalars. -/
@[expose] def cechBaseChangeIso (S : Type u) [CommRing S] [Algebra k S] :
    cech k G ⋙ CommAlgCat.extendScalars k S ≅ cech S G :=
  NatIso.ofComponents (fun i ↦
    CommAlgCat.isoMk (scalarTensorEquiv (M := Fin (i.len + 1) →₀ G) k S))
    (fun {i j} f ↦ by
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro x
      change S ⊗[k] k[Fin (i.len + 1) →₀ G] at x
      induction x using TensorProduct.inductionOn with
      | add _ _ ha hb => erw [map_add, map_add, ha, hb]
      | tmul a x =>
        let g := Finsupp.mapDomain.addMonoidHom (M := G) f.toOrderHom
        change scalarTensorEquiv k S
          (Algebra.TensorProduct.map (AlgHom.id S S) (mapDomainAlgHom k k g) (a ⊗ₜ[k] x)) =
            mapDomainAlgHom S S g (scalarTensorEquiv k S (a ⊗ₜ[k] x))
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, scalarTensorEquiv_tmul,
          scalarTensorEquiv_tmul, map_smul]
        exact congrArg (a • ·)
          (DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom (algebraMap k S) g) x))

variable (p : ℕ) [ExpChar k p]

/-- The monoid algebra Čech nerve after scalar extension along the base Frobenius. -/
abbrev cechTwist : CosimplicialObject (CommAlgCat.{max u v} k) :=
  cech k G ⋙ @CommAlgCat.extendScalars k k _ _ (frobenius k p).toAlgebra

/-- The relative Frobenius of the monoid algebra Čech nerve. -/
@[expose] def cechRelativeFrobenius : cechTwist k G p ⟶ cech k G :=
  (@cechBaseChangeIso k _ G _ k _ (frobenius k p).toAlgebra).hom ≫ cechPower k G p

theorem cechRelativeFrobenius_tmul (i : SimplexCategory) (a : k)
    (x : k[Fin (i.len + 1) →₀ G]) :
    ((cechRelativeFrobenius k G p).app i).hom
      (@TensorProduct.tmul k _ k _ _ _ (frobenius k p).toAlgebra.toModule _ a x) =
      a • x ^ p :=
  mapDomain_frobenius_tmul p a x

/-- Relative Frobenius descent when multiplication by `p` admits a pointed system
of remainders with unique division. -/
theorem quasiIso_cechRelativeFrobenius {S : Type*} [Zero S] (r : S → G)
    (h : Function.Bijective fun x : S × G ↦ p • x.2 + r x.1) (hr : r 0 = 0)
    {N : CosimplicialObject (ModuleCat.{max u v} k)}
    [∀ i, Module ((cechTwist k G p).obj i) (N.obj i)]
    [∀ i, IsScalarTower k ((cechTwist k G p).obj i) (N.obj i)]
    (hN : (cechTwist k G p).IsSemilinearOver N) :
    QuasiIso ((alternatingCofaceMapComplex _).map
      (hN.toBaseChange (cechRelativeFrobenius k G p))) :=
  quasiIso_cechPower_of_iso k p r h hr
    (@cechBaseChangeIso k _ G _ k _ (frobenius k p).toAlgebra) hN

/-- Relative Frobenius descent on the Laurent polynomial Čech nerve, for arbitrary
coefficients on the twisted nerve and any set of variables. -/
theorem quasiIso_laurentCechRelativeFrobenius (σ : Type v) [NeZero p]
    {N : CosimplicialObject (ModuleCat.{max u v} k)}
    [∀ i, Module ((cechTwist k (σ →₀ ℤ) p).obj i) (N.obj i)]
    [∀ i, IsScalarTower k ((cechTwist k (σ →₀ ℤ) p).obj i) (N.obj i)]
    (hN : (cechTwist k (σ →₀ ℤ) p).IsSemilinearOver N) :
    QuasiIso ((alternatingCofaceMapComplex _).map
      (hN.toBaseChange (cechRelativeFrobenius k (σ →₀ ℤ) p))) := by
  let rep (a : σ →₀ Fin p) := a.mapRange (fun i ↦ (i.val : ℤ)) (by simp)
  refine quasiIso_cechRelativeFrobenius k (σ →₀ ℤ) p rep ?_ (by simp [rep]) hN
  convert (Finsupp.intModDivEquiv (σ := σ) p).symm.bijective using 1
  funext x
  exact (Finsupp.intModDivEquiv_symm_apply p x).symm

end AddMonoidAlgebra
