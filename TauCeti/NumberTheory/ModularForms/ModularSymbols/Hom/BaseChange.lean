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
import Mathlib.GroupTheory.Complement
import Mathlib.RingTheory.Flat.IsBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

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
  model of the representation. It intertwines the Hecke operators at both levels
  `Γ₀(N)` and `Γ₁(N)`, the diamonds and the involution at infinity.
* `TauCeti.ModularSymbol.vkSymbBaseChangeEquiv` takes polynomial-valued symbols directly
  to polynomial-valued symbols over the larger ring.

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

section Map

variable {R A V W : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [Module A W]
  [IsScalarTower R A W] (ρ : Representation R Γ V) (σ : Representation A Γ W)
  (f : V →ₗ[R] W) (hf : ∀ γ v, f (ρ γ v) = σ γ (f v))

/-- Apply an equivariant coefficient map to the values of a modular symbol. -/
def mapCoeffs : symb ρ →ₗ[R] symb σ where
  toFun φ := ⟨f.toAddMonoidHom.comp φ.val, mem_symb_iff.mpr fun γ D ↦ by
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      apply_degreeZeroRep φ.property, hf]⟩
  map_add' φ ψ := by ext D; simp
  map_smul' r φ := by ext D; simp

@[simp]
theorem mapCoeffs_apply (φ : symb ρ) (D : degreeZero ℤ) :
    (mapCoeffs ρ σ f hf φ : degreeZero ℤ →+ W) D = f (φ.val D) :=
  (rfl)

end Map

section Presentation

open _root_.ModularGroup TauCeti.ModularGroup

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (ρ : Representation R Γ V) {ι : Type*} {T : ι → SL(2, ℤ)}
  (hT : Function.Bijective fun iγ : Σ _ : ι, Γ ↦ (iγ.2 : SL(2, ℤ)) * T iγ.1)

private def cosetEvaluation : symb ρ →ₗ[R] (ι → V) :=
  (cosetRelations ρ hT).subtype ∘ₗ (symbEquivCosetRelations ρ hT).toLinearMap

private theorem cosetEvaluation_injective : Function.Injective (cosetEvaluation ρ hT) :=
  (cosetRelations ρ hT).injective_subtype.comp (symbEquivCosetRelations ρ hT).injective

-- The two components record the two-term and three-term relations at each representative.
private def cosetRelationMap : (ι → V) →ₗ[R] (ι → V × V) where
  toFun v i := (v i + cosetExtend ρ hT v (T i * S),
    v i + cosetExtend ρ hT v (T i * U) + cosetExtend ρ hT v (T i * U ^ 2))
  map_add' v w := by
    ext i <;> simp <;> abel
  map_smul' r v := by
    ext i <;> simp [smul_add]

private theorem exact_cosetEvaluation_cosetRelationMap :
    Function.Exact (cosetEvaluation ρ hT) (cosetRelationMap ρ hT) := by
  rw [LinearMap.exact_iff, cosetEvaluation, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  ext v
  simp [LinearMap.mem_ker, funext_iff, cosetRelationMap, mem_cosetRelations, Prod.ext_iff]

variable {A W : Type*} [CommRing A] [Algebra R A] [AddCommGroup W] [Module R W] [Module A W]
  [IsScalarTower R A W] (σ : Representation A Γ W)
  (f : V →ₗ[R] W) (hf : ∀ γ v, f (ρ γ v) = σ γ (f v))

omit [Algebra R A] [IsScalarTower R A W] in
include hf in
private theorem map_cosetExtend (v : ι → V) (g : SL(2, ℤ)) :
    f (cosetExtend ρ hT v g) = cosetExtend σ hT (f.compLeft ι v) g := by
  obtain ⟨⟨i, γ⟩, rfl⟩ := hT.surjective g
  simp [hf]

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
    simp [cosetEvaluation]
  · ext v i <;> simp [cosetRelationMap, map_cosetExtend ρ hrep σ f hf]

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
  simp [symbBaseChangeEquiv, IsBaseChange.equiv_tmul, mapCoeffs, TensorProduct.smul_tmul']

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
  ext φ D
  simp [coe_diamondSymb_apply _ g hg]

/-- Scalar extension commutes with the Hecke operator `U_q` at level `Γ₀(N)`. -/
theorem symbBaseChangeEquiv_heckeUSymb (hact : IsSlashExtension act ρ)
    (q : ℕ) [Fact q.Prime] (hqN : q ∣ N) :
    (symbBaseChangeEquiv A ρ).toLinearMap ∘ₗ (heckeUSymb hact q hqN).baseChange A =
      heckeUSymb (hact.baseChange A) q hqN ∘ₗ (symbBaseChangeEquiv A ρ).toLinearMap := by
  ext φ D
  simp [heckeU_def, slashSum_apply, sum_apply, TensorProduct.tmul_sum]

/-- Scalar extension commutes with `T_p` at level `Γ₀(N)`, including at bad primes. -/
theorem symbBaseChangeEquiv_heckeTSymb (hact : IsSlashExtension act ρ)
    (p : ℕ) [Fact p.Prime] :
    (symbBaseChangeEquiv A ρ).toLinearMap ∘ₗ (heckeTSymb hact p).baseChange A =
      heckeTSymb (hact.baseChange A) p ∘ₗ (symbBaseChangeEquiv A ρ).toLinearMap := by
  ext φ D
  rcases Nat.coprime_or_dvd_of_prime (Fact.out : p.Prime) N with hp | hp
  · simp [heckeT_of_coprime hp, heckeU_def, slashSum_apply, sum_apply,
      TensorProduct.tmul_sum, TensorProduct.tmul_add]
  · simp [heckeT_of_dvd hp, heckeU_def, slashSum_apply, sum_apply, TensorProduct.tmul_sum]

/-- Scalar extension respects `U_q` at level `Γ₁(N)` for all supported indices. -/
theorem symbBaseChangeEquiv_heckeUGamma1Symb (hact : IsSlashExtension act ρ)
    {q : ℕ} (hq : 0 < q) (hqN : q.primeFactors ⊆ N.primeFactors) :
    let e := symbBaseChangeEquivCompInclusion A ρ (Gamma1_le_Gamma0 N)
    e.toLinearMap ∘ₗ (heckeUGamma1Symb hact hq hqN).baseChange A =
      heckeUGamma1Symb (hact.baseChange A) hq hqN ∘ₗ e.toLinearMap := by
  ext φ D
  simp [heckeU_def, slashSum_apply, sum_apply, TensorProduct.tmul_sum]

/-- Scalar extension commutes with the diamond-twisted `T_p` at level `Γ₁(N)`. -/
theorem symbBaseChangeEquiv_heckeTGamma1Symb (hact : IsSlashExtension act ρ)
    (p : ℕ) [Fact p.Prime] :
    let e := symbBaseChangeEquivCompInclusion A ρ (Gamma1_le_Gamma0 N)
    e.toLinearMap ∘ₗ (heckeTGamma1Symb hact p).baseChange A =
      heckeTGamma1Symb (hact.baseChange A) p ∘ₗ e.toLinearMap := by
  ext φ D
  rcases Nat.coprime_or_dvd_of_prime (Fact.out : p.Prime) N with hp | hp
  · simp [heckeTGamma1_of_coprime hp, heckeU_def, slashSum_apply, sum_apply,
      TensorProduct.tmul_sum, TensorProduct.tmul_add]
  · simp [heckeTGamma1_of_dvd hp, heckeU_def, slashSum_apply, sum_apply, TensorProduct.tmul_sum]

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
  simp [vkSymbBaseChangeEquiv, IsBaseChange.equiv_tmul, mapCoeffs]

end Polynomial

end TauCeti.ModularSymbol
