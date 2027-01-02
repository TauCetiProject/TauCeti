/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
public import TauCeti.Algebra.MonoidAlgebra.LaurentBasis
public import TauCeti.AlgebraicTopology.CosimplicialObject.BaseChangeIso
public import TauCeti.Algebra.MonoidAlgebra.Frobenius

/-!
# Power maps on the Čech nerve of a monoid algebra

Let `G` be a commutative additive monoid in which every element can be written uniquely
as `p • g + r` for `r` in a fixed set of representatives containing zero. The endomorphism
of the Čech nerve of `k → k[G]` induced by multiplication by `p` on `G` gives, by extension
of scalars, a quasi-isomorphism on unnormalized cochains for any cosimplicial coefficients.

For the free abelian group on any set, we obtain the Laurent form of the relative Frobenius
lemma (Bhatt–Scholze, *Prisms and prismatic cohomology*, Lemma 5.4).
-/

public noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Simplicial TensorProduct AddMonoidAlgebra

universe u v

namespace AddMonoidAlgebra

variable (k : Type u) [CommRing k] (G : Type v) [AddCommMonoid G]

/-- The Čech nerve with exponent monoid the direct sum of one copy per vertex. -/
@[expose] def cech : CosimplicialObject (CommAlgCat.{max u v} k) where
  obj i := CommAlgCat.of k k[Fin (i.len + 1) →₀ G]
  map f := CommAlgCat.ofHom (mapDomainAlgHom k k (Finsupp.mapDomain.addMonoidHom f.toOrderHom))
  map_id i := by
    apply CommAlgCat.hom_ext
    change mapDomainAlgHom k k (Finsupp.mapDomain.addMonoidHom id) =
      AlgHom.id k k[Fin (i.len + 1) →₀ G]
    rw [Finsupp.mapDomain.addMonoidHom_id, mapDomainAlgHom_id]
  map_comp {i j l} f g := by
    apply CommAlgCat.hom_ext
    change mapDomainAlgHom k k (Finsupp.mapDomain.addMonoidHom
      (M := G) (g.toOrderHom ∘ f.toOrderHom)) = _
    rw [Finsupp.mapDomain.addMonoidHom_comp, mapDomainAlgHom_comp]
    rfl

variable (D : Type*) [CommRing D] [Algebra k D]

/-- An algebra homomorphism out of a Čech term is a tuple of algebra homomorphisms. -/
def cechHomEquiv (i : SimplexCategory) :
    (k[Fin (i.len + 1) →₀ G] →ₐ[k] D) ≃ (Fin (i.len + 1) → k[G] →ₐ[k] D) :=
  (lift k D _).symm.trans <| MonoidHom.toAdditiveRight.trans <|
    Finsupp.liftAddHom.toEquiv.symm.trans <|
      Equiv.arrowCongr (.refl _) (MonoidHom.toAdditiveRight.symm.trans (lift k D G))

lemma cechHomEquiv_apply (i : SimplexCategory) (φ : k[Fin (i.len + 1) →₀ G] →ₐ[k] D)
    (j : Fin (i.len + 1)) (g : G) :
    cechHomEquiv k G D i φ j (single g 1) = φ (single (Finsupp.single j g) 1) := by
  refine (lift_symm_apply (cechHomEquiv k G D i φ j) (Multiplicative.ofAdd g)).symm.trans ?_
  simp only [cechHomEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Equiv.symm_apply_apply, Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply]
  rfl

/-- Precomposition by a Čech map reindexes the tuple of algebra homomorphisms. -/
lemma cechHomEquiv_comp {i j : SimplexCategory} (f : i ⟶ j)
    (φ : k[Fin (j.len + 1) →₀ G] →ₐ[k] D) :
    cechHomEquiv k G D i (φ.comp ((cech k G).map f).hom) =
      cechHomEquiv k G D j φ ∘ f.toOrderHom := by
  funext l
  apply (lift k D G).symm.injective
  apply MonoidHom.ext
  intro g
  erw [lift_symm_apply, lift_symm_apply, Function.comp_apply, cechHomEquiv_apply,
    cechHomEquiv_apply]
  change φ (mapDomainAlgHom k k (Finsupp.mapDomain.addMonoidHom f.toOrderHom)
    (single (Finsupp.single l g.toAdd) 1)) = _
  rw [mapDomainAlgHom_apply, mapDomain_single, Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.mapDomain_single]

/-- The power endomorphism on the Čech nerve. -/
@[expose] def cechPower (p : ℕ) : cech k G ⟶ cech k G where
  app _ := CommAlgCat.ofHom (mapDomainAlgHom k k (nsmulAddMonoidHom p))
  naturality i j f := by
    let g := Finsupp.mapDomain.addMonoidHom (M := G) f.toOrderHom
    have h : (nsmulAddMonoidHom p).comp g = g.comp (nsmulAddMonoidHom p) :=
      AddMonoidHom.ext fun x ↦ (map_nsmul g p x).symm
    apply CommAlgCat.hom_ext
    exact (mapDomainAlgHom_comp (R := k) (A := k) g (nsmulAddMonoidHom p)).symm.trans
      ((congrArg (mapDomainAlgHom k k) h).trans (mapDomainAlgHom_comp (R := k) (A := k) _ _))

variable {k G}

/-- On the scalar extension by Frobenius, the power map in monomial coordinates is
the relative Frobenius. This formula does not require freeness of the exponent monoid. -/
lemma mapDomain_frobenius_tmul (p : ℕ) [ExpChar k p] (a : k) (x : k[G]) :
    mapDomainAlgHom k k (nsmulAddMonoidHom p)
      (@scalarTensorEquiv k G k _ _ (frobenius k p).toAlgebra _
        (@TensorProduct.tmul k _ k _ _ _ (frobenius k p).toAlgebra.toModule _ a x)) =
      a • x ^ p := by
  rw [@scalarTensorEquiv_tmul k G k _ _ (frobenius k p).toAlgebra, map_smul]
  congr 1
  change mapDomainRingHom k (nsmulAddMonoidHom p) (mapRingHom G (frobenius k p) x) = _
  exact (RingHom.congr_fun (mapRingHom_comp_mapDomainRingHom (frobenius k p)
    (nsmulAddMonoidHom p)) x).symm.trans
      (mapRingHom_frobenius_mapDomainRingHom_nsmulAddMonoidHom p x)

variable {S : Type*} (p : ℕ) (r : S → G)
  (h : Function.Bijective fun x : S × G ↦ p • x.2 + r x.1)

private def word (n : ℕ) (a : Fin n → S) : Fin n →₀ G :=
  Finsupp.equivFunOnFinite.symm (r ∘ a)

private lemma word_apply {n : ℕ} (a : Fin n → S) (i : Fin n) :
    word r n a i = r (a i) := by
  simp [word]

include h in
private lemma bijective_word (n : ℕ) :
    Function.Bijective fun x : (Fin n → S) × (Fin n →₀ G) ↦
      nsmulAddMonoidHom p x.2 + word r n x.1 := by
  let e : (Fin n → S) × (Fin n →₀ G) ≃ (Fin n →₀ G) :=
    (Equiv.prodCongr (.refl _) Finsupp.equivFunOnFinite).trans <|
      (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ S) (fun _ ↦ G)).symm.trans <|
        (Equiv.arrowCongr (.refl _) (Equiv.ofBijective _ h)).trans
          Finsupp.equivFunOnFinite.symm
  convert e.bijective using 1
  funext x
  ext i
  rw [add_apply, nsmulAddMonoidHom_apply, smul_apply, word_apply]
  change _ = Finsupp.equivFunOnFinite.symm (fun j ↦ p • x.2 j + r (x.1 j)) i
  rw [Finsupp.equivFunOnFinite_symm_apply_apply]

open CosimplicialObject

variable (k)

/-- Monomial basis over the power map in a Čech term. -/
private def cechBasis (n : ℕ) :
    @Module.Basis (Fin (n + 1) → S) ((cech k G).obj ⦋n⦌) ((cech k G).obj ⦋n⦌)
      _ _ (moduleVia (cechPower k G p) ⦋n⦌) :=
  basisOfDecomposition k (nsmulAddMonoidHom p) (word r (n + 1)) (bijective_word p r h _)

include h in
private lemma cechBasis_apply (n : ℕ) (a : Fin (n + 1) → S) :
    cechBasis k p r h n a = single (word r (n + 1) a) (1 : k) := by
  exact basisOfDecomposition_apply k (nsmulAddMonoidHom p) (word r (n + 1))
    (bijective_word p r h _) a

variable [Zero S] (hr : r 0 = 0)

include hr in
private lemma word_insert {n : ℕ} (i : Fin (n + 1)) (a : Fin n → S) :
    Finsupp.mapDomain i.succAbove (word r n a) = word r (n + 1) (i.insertNth 0 a) := by
  ext j
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨j, rfl⟩
  · rw [Finsupp.mapDomain_of_notMem_range, word_apply, Fin.insertNth_apply_same, hr]
    rintro ⟨j, hj⟩
    exact Fin.succAbove_ne _ _ hj
  · rw [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective, word_apply,
      word_apply, Fin.insertNth_apply_succAbove]

include h hr in
/-- Descent for any coordinate presentation of the source of the power map. -/
theorem quasiIso_cechPower_of_iso
    {T : CosimplicialObject (CommAlgCat.{max u v} k)} (e : T ≅ cech k G)
    {N : CosimplicialObject (ModuleCat.{max u v} k)}
    [∀ i, Module (T.obj i) (N.obj i)] [∀ i, IsScalarTower k (T.obj i) (N.obj i)]
    (hN : T.IsSemilinearOver N) :
    QuasiIso ((alternatingCofaceMapComplex _).map
      (hN.toBaseChange (e.hom ≫ cechPower k G p))) := by
  refine hN.quasiIso_toBaseChange_of_iso e _ (cechBasis k p r h) ?_ ?_
  · intro n i a
    rw [cechBasis_apply, cechBasis_apply]
    change mapDomainAlgHom k k (Finsupp.mapDomain.addMonoidHom i.succAbove)
      (single (word r _ a) 1) = _
    rw [mapDomainAlgHom_apply, mapDomain_single, Finsupp.mapDomain.addMonoidHom_apply,
      word_insert r hr]
  · intro n
    have hz : word r (n + 1) 0 = 0 := by ext; simp [word_apply, hr]
    rw [cechBasis_apply, hz]
    rfl

include h hr in
/-- A power map with a pointed system of representatives gives a quasi-isomorphism
on the Čech complex with arbitrary coefficients. -/
theorem quasiIso_cechPower {N : CosimplicialObject (ModuleCat.{max u v} k)}
    [∀ i, Module ((cech k G).obj i) (N.obj i)]
    [∀ i, IsScalarTower k ((cech k G).obj i) (N.obj i)]
    (hN : (cech k G).IsSemilinearOver N) :
    QuasiIso ((alternatingCofaceMapComplex _).map (hN.toBaseChange (cechPower k G p))) :=
  Eq.mp (congrArg (fun f ↦
    QuasiIso ((alternatingCofaceMapComplex _).map (hN.toBaseChange f))) (Category.id_comp _))
      (quasiIso_cechPower_of_iso k p r h hr (Iso.refl _) hN)

/-- **Laurent relative Frobenius invariance.** For the Laurent polynomial ring in any
set of variables, extension of scalars along the power map preserves the unnormalized
Čech complex up to quasi-isomorphism. The coefficients need not be flat. -/
theorem quasiIso_laurentCechPower (σ : Type v) [NeZero p]
    {N : CosimplicialObject (ModuleCat.{max u v} k)}
    [∀ i, Module ((cech k (σ →₀ ℤ)).obj i) (N.obj i)]
    [∀ i, IsScalarTower k ((cech k (σ →₀ ℤ)).obj i) (N.obj i)]
    (hN : (cech k (σ →₀ ℤ)).IsSemilinearOver N) :
    QuasiIso ((alternatingCofaceMapComplex _).map
      (hN.toBaseChange (cechPower k (σ →₀ ℤ) p))) := by
  let rep (a : σ →₀ Fin p) := a.mapRange (fun i ↦ (i.val : ℤ)) (by simp)
  have hrep : Function.Bijective fun x : (σ →₀ Fin p) × (σ →₀ ℤ) ↦ p • x.2 + rep x.1 := by
    convert (Finsupp.intModDivEquiv (σ := σ) p).symm.bijective using 1
    funext x
    exact (Finsupp.intModDivEquiv_symm_apply p x).symm
  exact quasiIso_cechPower k p rep hrep (by simp [rep]) hN

end AddMonoidAlgebra
