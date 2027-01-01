/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Involution
public import TauCeti.RepresentationTheory.BaseChange
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Cosets
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import Mathlib.RingTheory.Flat.IsBaseChange

/-!
# Flat base change for modular symbols

For a finite-index subgroup `Γ ≤ SL(2, ℤ)` and a flat `R`-algebra `A`, extending coefficients
identifies `A ⊗[R] Symb_Γ(V)` with `Symb_Γ(A ⊗[R] V)`. The divisors stay integral. No freeness
or finiteness of `V` is required. This lets one compare rational symbols with complex symbols.

* `TauCeti.ModularSymbol.mapCoeffs` postcomposes a symbol with an equivariant linear map.
* `TauCeti.ModularSymbol.isBaseChange_mapCoeffs` applies to any model of the extended
  coefficients. In the coordinates of `TauCeti.ModularSymbol.symbEquivCosetRelations`, the
  symbol module is the kernel of the two Manin relations on a finite product of copies of
  the coefficient module. Mathlib's `IsBaseChange.of_left_exact` compares these kernels.
* `TauCeti.ModularSymbol.symbBaseChangeEquiv` gives the comparison for the tensor product
  model of the representation. It intertwines double-coset operators, normalizer actions
  on restricted representations and the involution at infinity.
* `TauCeti.ModularSymbol.vkSymbBaseChangeEquiv` takes polynomial-valued symbols directly
  to polynomial-valued symbols over the larger ring. Both comparisons respect the Hecke
  operators at `Γ₀(N)` and `Γ₁(N)`, the diamonds and the involution at infinity.

## References

* R. Pollack and G. Stevens, *Overconvergent modular symbols and p-adic L-functions*,
  Ann. Sci. Éc. Norm. Supér. (4) **44** (2011), §2.2, for the coset presentation.
* G. Wiese, *Computational arithmetic of modular forms*, arXiv:1809.04645, Exercise 1.30,
  for the homological counterpart.
-/

public section

noncomputable section

open scoped MatrixGroups TensorProduct
open Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2

namespace TauCeti.ModularSymbol

open ModularSymbols

variable {Γ : Subgroup SL(2, ℤ)}

section Presentation

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (ρ : Representation R Γ V)
  {A W : Type*} [CommRing A] [Algebra R A] [AddCommGroup W] [Module R W] [Module A W]
  [IsScalarTower R A W] (σ : Representation A Γ W)
  (f : V →ₗ[R] W) (hf : ∀ γ v, f (ρ γ v) = σ γ (f v))

/-- **Flat base change for modular symbols.** If an equivariant map exhibits `W` as the
extension of `V` along a flat ring map, it does the same for modular symbols at finite index. -/
theorem isBaseChange_mapCoeffs [Γ.FiniteIndex] [Module.Flat R A] (h : IsBaseChange A f) :
    IsBaseChange A (mapCoeffs ρ σ f hf) := by
  obtain ⟨t, ht, -⟩ := Γ.exists_isComplement_right 1
  let : Finite t := ht.finite_right_iff.mpr inferInstance
  have hrep : Function.Bijective fun iγ : Σ _ : t, Γ ↦
      (iγ.2 : SL(2, ℤ)) * (iγ.1 : SL(2, ℤ)) :=
    ht.comp ((Equiv.sigmaEquivProd t Γ).trans (Equiv.prodComm t Γ)).bijective
  refine IsBaseChange.of_left_exact A _ (f.compLeft t) ((f.prodMap f).compLeft t)
    ?_ ?_ (h.finitePow t) ((IsBaseChange.prodMap f f h h).finitePow t)
    (exact_cosetEvaluation_cosetRelationMap ρ hrep) (cosetEvaluation_injective ρ hrep)
    (exact_cosetEvaluation_cosetRelationMap σ hrep) (cosetEvaluation_injective σ hrep)
  · ext φ i
    simp
  · ext v i <;> simp [map_cosetExtend ρ hrep σ f hf]

end Presentation

section Tensor

variable {R V : Type*} [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
  [AddCommGroup V] [Module R V] (ρ : Representation R Γ V)
  [Module.Flat R A]

/-- Scalar extension of modular symbols to a flat algebra, with the tensor product
representation on the coefficients. -/
def symbBaseChangeEquiv [Γ.FiniteIndex] : A ⊗[R] symb ρ ≃ₗ[A] symb (ρ.baseChange A) :=
  (isBaseChange_mapCoeffs ρ (ρ.baseChange A) (TensorProduct.mk R A V 1)
    (by intros; simp) (TensorProduct.isBaseChange R V A)).equiv

@[simp]
theorem symbBaseChangeEquiv_tmul_apply [Γ.FiniteIndex] (a : A) (φ : symb ρ)
    (D : degreeZero ℤ) :
    (symbBaseChangeEquiv A ρ (a ⊗ₜ[R] φ) : degreeZero ℤ →+ A ⊗[R] V) D =
      a ⊗ₜ[R] φ.val D := by
  simp only [symbBaseChangeEquiv, IsBaseChange.equiv_tmul, Submodule.coe_smul,
    AddMonoidHom.smul_apply]
  -- The equivariance proof identifies application of TensorProduct.mk with a pure tensor.
  erw [mapCoeffs_apply]
  simp [TensorProduct.smul_tmul']

variable {Γ' : Subgroup SL(2, ℤ)} [Γ'.FiniteIndex]

/-- Base change for a representation restricted to a subgroup. The target is written as a
restriction so operators defined using the larger group act directly on it. -/
def symbBaseChangeEquivCompInclusion (h : Γ' ≤ Γ) :
    A ⊗[R] symb (ρ.comp (Subgroup.inclusion h)) ≃ₗ[A]
      symb ((ρ.baseChange A).comp (Subgroup.inclusion h)) :=
  symbBaseChangeEquiv A _ ≪≫ₗ LinearEquiv.ofEq _ _ (by rw [Representation.baseChange_comp])

@[simp]
theorem coe_symbBaseChangeEquivCompInclusion_apply (h : Γ' ≤ Γ)
    (x : A ⊗[R] symb (ρ.comp (Subgroup.inclusion h))) :
    (symbBaseChangeEquivCompInclusion A ρ h x : degreeZero ℤ →+ A ⊗[R] V) =
      (symbBaseChangeEquiv A _ x : degreeZero ℤ →+ A ⊗[R] V) := by
  simp [symbBaseChangeEquivCompInclusion]

end Tensor

section Operators

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  {N : ℕ} {act : Representation R (Sigma0 N)ᵐᵒᵖ V} {ρ : Representation R Γ V}

/-- Extending coefficients preserves the inverse convention for a right slash action. -/
theorem IsSlashExtension.baseChange (hact : IsSlashExtension act ρ)
    (A : Type*) [CommSemiring A] [Algebra R A] :
    IsSlashExtension (act.baseChange A) (ρ.baseChange A) := by
  constructor
  intro γ hγ
  simp only [Representation.baseChange_apply, hact.apply_gamma0ToSigma0 γ hγ]

end Operators

section Equivariance

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (A : Type*) [CommRing A] [Algebra R A] [Module.Flat R A]
  {N : ℕ} {act : Representation R (Sigma0 N)ᵐᵒᵖ V}

/-- A finite sum of slashes commutes with extension of a symbol's values, even if the
sum does not preserve modular symbols. -/
@[simp]
theorem slashSum_symbBaseChangeEquiv_tmul_apply [Γ.FiniteIndex] {ρ : Representation R Γ V}
    {ι : Type*} [Fintype ι] (δ : ι → Sigma0 N) (a : A) (φ : symb ρ) (D : degreeZero ℤ) :
    slashSum (act.baseChange A) δ (symbBaseChangeEquiv A ρ (a ⊗ₜ[R] φ)) D =
      a ⊗ₜ[R] slashSum act δ φ D := by
  simp [slashSum_apply, sum_apply, TensorProduct.tmul_sum]

open scoped Pointwise in
open Matrix MulOpposite DoubleCoset in
/-- Scalar extension intertwines the Hecke operator of any double coset represented in
`Σ₀(N)` by a finite family of distinct right cosets. -/
theorem symbBaseChangeEquiv_slashSumSymb [Γ.FiniteIndex] {ρ : Representation R Γ V}
    (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    (symbBaseChangeEquiv A ρ).toLinearMap ∘ₗ (slashSumSymb hact hΓ hcover hinj).baseChange A =
      slashSumSymb (hact.baseChange A) hΓ hcover hinj ∘ₗ (symbBaseChangeEquiv A ρ).toLinearMap := by
  ext φ D
  simp

/-- Restriction followed by scalar extension respects the action of a normalizing group. -/
theorem symbBaseChangeEquivCompInclusion_symbNormalizerRep
    {Γ' : Subgroup SL(2, ℤ)} [Γ'.FiniteIndex] {ρ : Representation R Γ V}
    (h : Γ' ≤ Γ) (hn : Γ ≤ Subgroup.normalizer (Γ' : Set SL(2, ℤ))) (γ : Γ) :
    let e := symbBaseChangeEquivCompInclusion A ρ h
    e.toLinearMap ∘ₗ (symbNormalizerRep ρ h hn γ).baseChange A =
      symbNormalizerRep (ρ.baseChange A) h hn γ ∘ₗ e.toLinearMap := by
  ext φ D
  simp

/-- The comparison intertwines the involutions at infinity for every stable subgroup. -/
theorem symbBaseChangeEquiv_iotaSymb [Γ.FiniteIndex] {ρ : Representation R Γ V}
    (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N) (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) :
    (symbBaseChangeEquiv A ρ).toLinearMap ∘ₗ (iotaSymb hact hΓ hΓι).baseChange A =
      iotaSymb (hact.baseChange A) hΓ hΓι ∘ₗ (symbBaseChangeEquiv A ρ).toLinearMap := by
  ext φ D
  simp

variable [NeZero N] {ρ : Representation R (Gamma0 N) V}

/-- Scalar extension at level `Γ₁(N)` respects diamonds, even without a Hecke monoid action. -/
theorem symbBaseChangeEquiv_diamondSymb (d : (ZMod N)ˣ) :
    let e := symbBaseChangeEquivCompInclusion A ρ (Gamma1_le_Gamma0 N)
    e.toLinearMap ∘ₗ (diamondSymb ρ d).baseChange A =
      diamondSymb (ρ.baseChange A) d ∘ₗ e.toLinearMap := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  rw [diamondSymb_eq_symbNormalizerRep _ g hg, diamondSymb_eq_symbNormalizerRep _ g hg]
  exact symbBaseChangeEquivCompInclusion_symbNormalizerRep A _ _ _

/-- Scalar extension commutes with the Hecke operator `U_q` at level `Γ₀(N)`. -/
theorem symbBaseChangeEquiv_heckeUSymb (hact : IsSlashExtension act ρ)
    (q : ℕ) [Fact q.Prime] (hqN : q ∣ N) :
    (symbBaseChangeEquiv A ρ).toLinearMap ∘ₗ (heckeUSymb hact q hqN).baseChange A =
      heckeUSymb (hact.baseChange A) q hqN ∘ₗ (symbBaseChangeEquiv A ρ).toLinearMap := by
  ext φ D
  simp [heckeU_def]

/-- Scalar extension commutes with `T_p` at level `Γ₀(N)`, including at bad primes. -/
theorem symbBaseChangeEquiv_heckeTSymb (hact : IsSlashExtension act ρ)
    (p : ℕ) [Fact p.Prime] :
    (symbBaseChangeEquiv A ρ).toLinearMap ∘ₗ (heckeTSymb hact p).baseChange A =
      heckeTSymb (hact.baseChange A) p ∘ₗ (symbBaseChangeEquiv A ρ).toLinearMap := by
  ext φ D
  rcases Nat.coprime_or_dvd_of_prime (Fact.out : p.Prime) N with hp | hp
  · simp [heckeT_eq_slashSum_of_coprime hp]
  · simp [heckeT_of_dvd hp, heckeU_def]

/-- Scalar extension respects `U_q` at level `Γ₁(N)` for all supported indices. -/
theorem symbBaseChangeEquiv_heckeUGamma1Symb (hact : IsSlashExtension act ρ)
    {q : ℕ} (hq : 0 < q) (hqN : q.primeFactors ⊆ N.primeFactors) :
    let e := symbBaseChangeEquivCompInclusion A ρ (Gamma1_le_Gamma0 N)
    e.toLinearMap ∘ₗ (heckeUGamma1Symb hact hq hqN).baseChange A =
      heckeUGamma1Symb (hact.baseChange A) hq hqN ∘ₗ e.toLinearMap := by
  ext φ D
  simp [heckeU_def]

/-- Scalar extension commutes with the diamond-twisted `T_p` at level `Γ₁(N)`. -/
theorem symbBaseChangeEquiv_heckeTGamma1Symb (hact : IsSlashExtension act ρ)
    (p : ℕ) [Fact p.Prime] :
    let e := symbBaseChangeEquivCompInclusion A ρ (Gamma1_le_Gamma0 N)
    e.toLinearMap ∘ₗ (heckeTGamma1Symb hact p).baseChange A =
      heckeTGamma1Symb (hact.baseChange A) p ∘ₗ e.toLinearMap := by
  ext φ D
  rcases Nat.coprime_or_dvd_of_prime (Fact.out : p.Prime) N with hp | hp
  · simp [heckeTGamma1_eq_slashSum_of_coprime hp]
  · simp [heckeTGamma1_of_dvd hp, heckeU_def]

end Equivariance

section Polynomial

open _root_.MvPolynomial

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
  (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℕ)

/-- Flat base change for symbols valued in homogeneous binary forms of degree `k`.
In particular this identifies complexified number-field symbols with complex symbols. -/
def vkSymbBaseChangeEquiv : A ⊗[R] symb (vkRep R Γ k) ≃ₗ[A] symb (vkRep A Γ k) := by
  let f := (mapHomogeneousSubmodule (σ := Fin 2) (algebraMap R A) k).toLinearMapOfCompHom
    fun r v ↦ (IsScalarTower.algebraMap_smul A r v).symm
  have hf (γ : Γ) (v) : f (vkRep R Γ k γ v) = vkRep A Γ k γ (f v) := by
    simp only [f, LinearMap.coe_toLinearMapOfCompHom, vkRep_apply,
      mapHomogeneousSubmodule_vkSlashRep]
  have h : IsBaseChange A f :=
    (binaryFormMonomialBasis R k).isBaseChange_of_map_basis (binaryFormMonomialBasis A k) f
      (fun i ↦ by simp [f])
  exact (isBaseChange_mapCoeffs _ _ f hf h).equiv

@[simp]
theorem vkSymbBaseChangeEquiv_tmul_apply (a : A) (φ : symb (vkRep R Γ k)) (D : degreeZero ℤ) :
    (vkSymbBaseChangeEquiv R A Γ k (a ⊗ₜ[R] φ)).val D =
      a • mapHomogeneousSubmodule (algebraMap R A) k (φ.val D) := by
  simp [vkSymbBaseChangeEquiv, IsBaseChange.equiv_tmul]

/-- Finite sums of slashes commute with extending the coefficients of binary forms. -/
@[simp]
theorem slashSum_vkSymbBaseChangeEquiv_tmul_apply {N : ℕ} {ι : Type*} [Fintype ι]
    (δ : ι → Sigma0 N) (a : A) (φ : symb (vkRep R Γ k)) (D : degreeZero ℤ) :
    slashSum (vkSigma0Rep A N k) δ (vkSymbBaseChangeEquiv R A Γ k (a ⊗ₜ[R] φ)) D =
      a • mapHomogeneousSubmodule (algebraMap R A) k (slashSum (vkSigma0Rep R N k) δ φ D) := by
  simp [slashSum_apply, sum_apply, mapHomogeneousSubmodule_vkSlashRep, Finset.smul_sum]

variable {Γ} {N : ℕ}

/-- Extending polynomial coefficients preserves the involution at infinity. -/
theorem vkSymbBaseChangeEquiv_iotaSymb (hΓ : Γ ≤ Gamma0 N) (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) :
    let e := vkSymbBaseChangeEquiv R A Γ k
    e.toLinearMap ∘ₗ (iotaSymb (isSlashExtension_vkSigma0Rep Γ) hΓ hΓι).baseChange A =
      iotaSymb (isSlashExtension_vkSigma0Rep Γ) hΓ hΓι ∘ₗ e.toLinearMap := by
  ext φ D
  simp [mapHomogeneousSubmodule_vkSlashRep]

end Polynomial

section PolynomialOperators

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
  (k : ℕ) {N : ℕ} {Γ' : Subgroup SL(2, ℤ)} [Γ'.FiniteIndex]

/-- Polynomial base change written using the restricted representations on both sides,
so the normalizer and level `Γ₁(N)` operators act on the same spaces. -/
def vkSymbBaseChangeEquivCompInclusion (h : Γ' ≤ Γ) :
    A ⊗[R] symb ((vkRep R Γ k).comp (Subgroup.inclusion h)) ≃ₗ[A]
      symb ((vkRep A Γ k).comp (Subgroup.inclusion h)) :=
  (LinearEquiv.ofEq _ _ (congrArg symb (vkRep_comp_inclusion h))).baseChange R A _ _ ≪≫ₗ
    vkSymbBaseChangeEquiv R A Γ' k ≪≫ₗ LinearEquiv.ofEq _ _ (by rw [vkRep_comp_inclusion])

@[simp]
theorem coe_vkSymbBaseChangeEquivCompInclusion_apply (h : Γ' ≤ Γ)
    (x : A ⊗[R] symb ((vkRep R Γ k).comp (Subgroup.inclusion h))) :
    (vkSymbBaseChangeEquivCompInclusion R A k h x).val =
      (vkSymbBaseChangeEquiv R A Γ' k
        ((LinearEquiv.ofEq _ _ (congrArg symb (vkRep_comp_inclusion h))).baseChange
          R A _ _ x)).val := by
  simp [vkSymbBaseChangeEquivCompInclusion]

/-- The comparison for restricted polynomial representations preserves the involution
at infinity on the same space as the diamond operators when `Γ' = Γ₁(N)` and `Γ = Γ₀(N)`. -/
theorem vkSymbBaseChangeEquivCompInclusion_iotaSymb (h : Γ' ≤ Γ) (hΓ : Γ' ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ', conjJ γ ∈ Γ') :
    let e := vkSymbBaseChangeEquivCompInclusion R A k h
    e.toLinearMap ∘ₗ
        (iotaSymb ((isSlashExtension_vkSigma0Rep Γ).comp_inclusion h) hΓ hΓι).baseChange A =
      iotaSymb ((isSlashExtension_vkSigma0Rep Γ).comp_inclusion h) hΓ hΓι ∘ₗ e.toLinearMap := by
  ext φ D
  simp [mapHomogeneousSubmodule_vkSlashRep]

variable [NeZero N]

/-- Extending polynomial coefficients preserves diamonds at level `Γ₁(N)`. -/
theorem vkSymbBaseChangeEquiv_diamondSymb (d : (ZMod N)ˣ) :
    let e := vkSymbBaseChangeEquivCompInclusion R A k (Gamma1_le_Gamma0 N)
    e.toLinearMap ∘ₗ (diamondSymb (vkRep R (Gamma0 N) k) d).baseChange A =
      diamondSymb (vkRep A (Gamma0 N) k) d ∘ₗ e.toLinearMap := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  ext φ D
  simp [coe_diamondSymb_apply _ g hg, vkRep_apply, mapHomogeneousSubmodule_vkSlashRep]

/-- Polynomial base change commutes with `U_q` at level `Γ₀(N)`. -/
theorem vkSymbBaseChangeEquiv_heckeUSymb (q : ℕ) [Fact q.Prime] (hqN : q ∣ N) :
    let e := vkSymbBaseChangeEquiv R A (Gamma0 N) k
    e.toLinearMap ∘ₗ (heckeUSymb (isSlashExtension_vkSigma0Rep _) q hqN).baseChange A =
      heckeUSymb (isSlashExtension_vkSigma0Rep _) q hqN ∘ₗ e.toLinearMap := by
  ext φ D
  simp [heckeU_def]

/-- Polynomial base change commutes with `T_p` at level `Γ₀(N)`. -/
theorem vkSymbBaseChangeEquiv_heckeTSymb (p : ℕ) [Fact p.Prime] :
    let e := vkSymbBaseChangeEquiv R A (Gamma0 N) k
    e.toLinearMap ∘ₗ (heckeTSymb (isSlashExtension_vkSigma0Rep _) p).baseChange A =
      heckeTSymb (isSlashExtension_vkSigma0Rep _) p ∘ₗ e.toLinearMap := by
  ext φ D
  rcases Nat.coprime_or_dvd_of_prime (Fact.out : p.Prime) N with hp | hp
  · simp [heckeT_eq_slashSum_of_coprime hp]
  · simp [heckeT_of_dvd hp, heckeU_def]

/-- Polynomial base change commutes with `U_q` at level `Γ₁(N)`. -/
theorem vkSymbBaseChangeEquiv_heckeUGamma1Symb
    {q : ℕ} (hq : 0 < q) (hqN : q.primeFactors ⊆ N.primeFactors) :
    let e := vkSymbBaseChangeEquivCompInclusion R A k (Gamma1_le_Gamma0 N)
    e.toLinearMap ∘ₗ (heckeUGamma1Symb (isSlashExtension_vkSigma0Rep _) hq hqN).baseChange A =
      heckeUGamma1Symb (isSlashExtension_vkSigma0Rep _) hq hqN ∘ₗ e.toLinearMap := by
  ext φ D
  simp [heckeU_def]

/-- Polynomial base change commutes with the diamond-twisted `T_p` at level `Γ₁(N)`. -/
theorem vkSymbBaseChangeEquiv_heckeTGamma1Symb (p : ℕ) [Fact p.Prime] :
    let e := vkSymbBaseChangeEquivCompInclusion R A k (Gamma1_le_Gamma0 N)
    e.toLinearMap ∘ₗ (heckeTGamma1Symb (isSlashExtension_vkSigma0Rep _) p).baseChange A =
      heckeTGamma1Symb (isSlashExtension_vkSigma0Rep _) p ∘ₗ e.toLinearMap := by
  ext φ D
  rcases Nat.coprime_or_dvd_of_prime (Fact.out : p.Prime) N with hp | hp
  · simp [heckeTGamma1_eq_slashSum_of_coprime hp]
  · simp [heckeTGamma1_of_dvd hp, heckeU_def]

end PolynomialOperators

end TauCeti.ModularSymbol
