/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.KisinModule.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.LinearAlgebra.Determinant.Injective

/-!
# Twisted duality for Kisin modules of bounded height

Let `S` be a commutative ring with an endomorphism `σ`, let `E ∈ S` be a non-zero-divisor, and let
`M` be a finite free `S`-module with a `σ`-semilinear endomorphism `φ` of `E`-height at most `h`.
Then `M^∨ = Hom_S(M, S)` carries a unique `σ`-semilinear endomorphism `φ'` with

`(φ' f) (φ m) = E ^ h * σ (f m)`,

the **twisted dual** of `φ` (`LinearMap.HasHeightLE.twistedDual`), and `φ'` again has `E`-height at
most `h`. In terms of the linearized Frobenius `F : φ^*M → M` the identity reads
`F^∨ ∘ φ' = E ^ h • φ^*(-)`, so that after inverting `E` the linearization of `φ'` is
`E ^ h • (F^∨)⁻¹` (`TauCeti.KisinModule.dualMap_linearization_twistedDual`). The endomorphism is
integral because `E ^ h • F⁻¹` is.

The construction is a contravariant functor on the Kisin modules of `E`-height at most `h`
(`TauCeti.KisinModule.twistedDualFunctor`). Evaluation `M → M^∨∨` commutes with the Frobenii, so
applying the construction twice recovers the original Frobenius
(`TauCeti.KisinModule.twistedBidualIso`), and the functor is an anti-equivalence
(`TauCeti.KisinModule.twistedDualEquivalence`). For `c * d = E ^ h`, the twisted dual of the
rank-one module with Frobenius `c • σ` is the one with Frobenius `d • σ`
(`TauCeti.KisinModule.twistedDualRankOneIso`): for `h = 1`, duality interchanges the unit object
`(S, σ)` with `(S, E • σ)`.

The case `h = 1` over `A_inf` with `E = ξ̃` is the duality `M ↦ M^∨ ⊗ (A_inf, ξ̃φ)` of minuscule
Breuil–Kisin–Fargues modules.

## References

* J. Anschütz and A.-C. Le Bras, *Prismatic Dieudonné theory*, arXiv:1907.10525v4, Remark 4.1.11
  and Proposition 4.1.12.
* B. Bhatt, M. Morrow and P. Scholze, *Integral p-adic Hodge theory*, arXiv:1602.03148v3,
  Definition 4.22.
-/

public section

noncomputable section

open CategoryTheory Module Opposite
open scoped ChangeOfRings nonZeroDivisors

universe u

/-! ### The twisted dual of a semilinear endomorphism -/

namespace LinearMap.HasHeightLE

variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M] {σ : S →+* S}
  {φ : M →ₛₗ[σ] M} {E : S} {h : ℕ}

/-- A linear form on a module with a semilinear endomorphism `φ` of finite `E`-height is
determined by its values on the image of `φ`, when `E` is a non-zero-divisor. -/
theorem dual_ext (hφ : φ.HasHeightLE E h) (hE : E ∈ S⁰) {f g : Dual S M}
    (hfg : ∀ m, f (φ m) = g (φ m)) : f = g := by
  have hspan : Set.EqOn f g (Submodule.span S (Set.range φ)) :=
    LinearMap.eqOn_span' (by rintro _ ⟨m, rfl⟩; exact hfg m)
  refine LinearMap.ext fun m ↦ (mul_cancel_left_mem_nonZeroDivisors (pow_mem hE h)).mp ?_
  simpa using hspan (hasHeightLE_iff.mp hφ m)

variable [Module.Free S M] [Module.Finite S M]

/-- Existence of the twisted dual: `φ m ↦ E ^ h * σ (f m)` extends to a linear form on `M`. -/
private theorem exists_dual_apply_eq (hφ : φ.HasHeightLE E h) (hE : E ∈ S⁰) (f : Dual S M) :
    ∃ g : Dual S M, ∀ m, g (φ m) = E ^ h * σ (f m) := by
  let b := Free.chooseBasis S M
  -- `Q` is the linearization of `φ` in the bases `1 ⊗ bᵢ` and `bᵢ`, and `s m = ∑ σ (mᵢ) bᵢ`.
  let Q : M →ₗ[S] M := b.constr S fun i ↦ φ (b i)
  let s (m : M) : M := ∑ i, σ (b.repr m i) • b i
  have hQ (m : M) : Q (s m) = φ m := by
    refine Eq.trans ?_ (congrArg φ (b.sum_repr m))
    simp [Q, s, -Basis.sum_repr]
  have hrange (m : M) : E ^ h • m ∈ range Q :=
    (Submodule.span_le.mpr (by rintro _ ⟨m, rfl⟩; exact ⟨s m, hQ m⟩)) (hasHeightLE_iff.mp hφ m)
  have hinj := injective_of_smul_mem_range (pow_mem hE h) hrange
  -- `T = E ^ h • Q⁻¹`.
  let T : M →ₗ[S] M := (LinearEquiv.ofInjective Q hinj).symm.toLinearMap ∘ₗ
    (E ^ h • LinearMap.id).codRestrict (range Q) hrange
  have hT (m : M) : T (Q m) = E ^ h • m := by
    refine hinj ?_
    simp [T]
  refine ⟨b.constr S (fun i ↦ σ (f (b i))) ∘ₗ T, fun m ↦ ?_⟩
  have hf : f m = ∑ i, b.repr m i * f (b i) := by
    refine (congrArg f (b.sum_repr m)).symm.trans ?_
    simp [-Basis.sum_repr]
  rw [LinearMap.comp_apply, ← hQ m, hT, map_smul, smul_eq_mul, hf]
  simp [s]

/-- The **twisted dual** of a semilinear endomorphism `φ` of `E`-height at most `h` of a finite free
module `M`: the semilinear endomorphism `φ'` of `M^∨` with `(φ' f) (φ m) = E ^ h * σ (f m)`. -/
def twistedDual (hφ : φ.HasHeightLE E h) (hE : E ∈ S⁰) : Dual S M →ₛₗ[σ] Dual S M where
  toFun f := (hφ.exists_dual_apply_eq hE f).choose
  map_add' f g := hφ.dual_ext hE fun m ↦ by
    refine ((hφ.exists_dual_apply_eq hE (f + g)).choose_spec m).trans ?_
    simp only [(hφ.exists_dual_apply_eq hE _).choose_spec, LinearMap.add_apply, map_add, mul_add]
  map_smul' c f := hφ.dual_ext hE fun m ↦ by
    refine ((hφ.exists_dual_apply_eq hE (c • f)).choose_spec m).trans ?_
    simp only [(hφ.exists_dual_apply_eq hE _).choose_spec, LinearMap.smul_apply, smul_eq_mul,
      map_mul, mul_left_comm]

/-- The defining property of the twisted dual. -/
@[simp]
theorem twistedDual_apply_apply (hφ : φ.HasHeightLE E h) (hE : E ∈ S⁰) (f : Dual S M) (m : M) :
    hφ.twistedDual hE f (φ m) = E ^ h * σ (f m) :=
  (hφ.exists_dual_apply_eq hE f).choose_spec m

/-- The twisted dual is characterised by `(φ' f) (φ m) = E ^ h * σ (f m)`. -/
theorem twistedDual_apply_eq_iff (hφ : φ.HasHeightLE E h) (hE : E ∈ S⁰) {f g : Dual S M} :
    hφ.twistedDual hE f = g ↔ ∀ m, g (φ m) = E ^ h * σ (f m) :=
  ⟨fun H m ↦ by rw [← H, twistedDual_apply_apply],
    fun H ↦ hφ.dual_ext hE fun m ↦ by rw [twistedDual_apply_apply, H]⟩

/-- For a basis `(bᵢ)` of `M` with dual basis `(bᵢ^∨)`, every linear form `g` satisfies
`E ^ h • g = ∑ᵢ g (φ bᵢ) • φ' bᵢ^∨`. -/
theorem pow_smul_eq_sum_smul_twistedDual (hφ : φ.HasHeightLE E h) (hE : E ∈ S⁰) {ι : Type*}
    [Fintype ι] (b : Basis ι S M) (g : Dual S M) :
    E ^ h • g = ∑ i, g (φ (b i)) • hφ.twistedDual hE (b.coord i) := by
  refine hφ.dual_ext hE fun m ↦ ?_
  have hm : g (φ m) = ∑ i, σ (b.repr m i) * g (φ (b i)) := by
    refine (congrArg (fun x ↦ g (φ x)) (b.sum_repr m)).symm.trans ?_
    simp [-Basis.sum_repr]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, twistedDual_apply_apply, hm, smul_eq_mul,
    Finset.mul_sum, Basis.coord_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The twisted dual again has `E`-height at most `h`. -/
theorem hasHeightLE_twistedDual (hφ : φ.HasHeightLE E h) (hE : E ∈ S⁰) :
    (hφ.twistedDual hE).HasHeightLE E h := hasHeightLE_iff.mpr fun g ↦ by
  rw [hφ.pow_smul_eq_sum_smul_twistedDual hE (Free.chooseBasis S M) g]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Evaluation `M → M^∨∨` carries `φ` to its twisted double dual. -/
@[simp]
theorem twistedDual_twistedDual_eval (hφ : φ.HasHeightLE E h) (hE : E ∈ S⁰) (m : M) :
    (hφ.hasHeightLE_twistedDual hE).twistedDual hE (Dual.eval S M m) = Dual.eval S M (φ m) := by
  rw [twistedDual_apply_eq_iff]
  simp

/-- The transpose of a linear map commuting with two semilinear endomorphisms commutes with their
twisted duals. -/
theorem dualMap_twistedDual {N : Type*} [AddCommGroup N] [Module S N] [Module.Free S N]
    [Module.Finite S N] {ψ : N →ₛₗ[σ] N} (hφ : φ.HasHeightLE E h) (hψ : ψ.HasHeightLE E h)
    (hE : E ∈ S⁰) (u : M →ₗ[S] N) (hu : ∀ m, u (φ m) = ψ (u m)) (f : Dual S N) :
    u.dualMap (hψ.twistedDual hE f) = hφ.twistedDual hE (u.dualMap f) := by
  refine ((twistedDual_apply_eq_iff hφ hE).mpr fun m ↦ ?_).symm
  simp [hu]

omit [AddCommGroup M] [Module S M] [Module.Free S M] [Module.Finite S M] in
/-- For `c * d = E ^ h`, the twisted dual `φ'` of `x ↦ c * σ x` satisfies
`(φ' f) 1 = d * σ (f 1)`. -/
theorem twistedDual_smul_toSemilinearMap_apply_one {c d : S}
    (hφ : (c • σ.toSemilinearMap).HasHeightLE E h) (hE : E ∈ S⁰) (hcd : c * d = E ^ h)
    (f : Dual S S) : hφ.twistedDual hE f 1 = d * σ (f 1) := by
  have hc : c ∈ S⁰ := (mul_mem_nonZeroDivisors.mp (hcd ▸ pow_mem hE h)).1
  have h1 := hφ.twistedDual_apply_apply hE f 1
  rw [LinearMap.smul_apply, map_smul, ← hcd, mul_assoc, smul_eq_mul] at h1
  simpa using (mul_cancel_left_mem_nonZeroDivisors hc).mp h1

end LinearMap.HasHeightLE

namespace TauCeti.KisinModule

variable {S : Type u} [CommRing S] {σ : S →+* S} {E : S} {h : ℕ}

/-! ### The duality functor -/

/-- The twisted dual of a Kisin module of `E`-height at most `h`: the dual module `M^∨` with the
Frobenius `φ'` such that `(φ' f) (φ m) = E ^ h * σ (f m)`. -/
-- Exposed so that the carrier is `Module.Dual S M` in the statements below.
@[expose] def twistedDual (hE : E ∈ S⁰) (M : (heightLE σ E h).FullSubcategory) :
    (heightLE σ E h).FullSubcategory where
  obj := of (Dual S M.obj) ((heightLE_iff.mp M.property).twistedDual hE)
    ⟨h, (heightLE_iff.mp M.property).hasHeightLE_twistedDual hE⟩
  property := heightLE_iff.mpr ((heightLE_iff.mp M.property).hasHeightLE_twistedDual hE)

/-- The Frobenius of the twisted dual is the twisted dual of the Frobenius. -/
theorem twistedDual_frobenius (hE : E ∈ S⁰) (M : (heightLE σ E h).FullSubcategory) :
    (twistedDual hE M).obj.frobenius = (heightLE_iff.mp M.property).twistedDual hE := (rfl)

/-- The formula `φ' = E ^ h • (F^∨)⁻¹`: the transpose of the linearized Frobenius
`F : S ⊗_{σ,S} M → M` carries `φ' f` to `E ^ h` times the scalar extension `s ⊗ m ↦ s * σ (f m)`
of `f` along `σ`. -/
theorem dualMap_linearization_twistedDual (hE : E ∈ S⁰) (M : KisinModule σ E)
    (hM : M.frobenius.HasHeightLE E h) (f : Dual S M) :
    M.linearization.hom.dualMap (hM.twistedDual hE f) =
      E ^ h • ((ModuleCat.extendScalarsHomEquivSemilinearMap σ M.toModuleCat
        (ModuleCat.of S S)).symm (σ.toSemilinearMap.comp f)).hom := by
  refine (ModuleCat.ExtendScalars.basis σ (Free.chooseBasis S M)).ext fun i ↦ ?_
  rw [ModuleCat.ExtendScalars.basis_apply, LinearMap.dualMap_apply, linearization_eq,
    LinearMap.smul_apply, ModuleCat.extendScalarsHomEquivSemilinearMap_symm_apply_oneTmul,
    ModuleCat.extendScalarsHomEquivSemilinearMap_symm_apply_oneTmul,
    LinearMap.HasHeightLE.twistedDual_apply_apply]
  rfl

/-- The contravariant functor `M ↦ M^∨`, with the twisted dual Frobenius, on Kisin modules of
`E`-height at most `h`. -/
@[expose, simps obj] def twistedDualFunctor (σ : S →+* S) (h : ℕ) (hE : E ∈ S⁰) :
    (heightLE σ E h).FullSubcategoryᵒᵖ ⥤ (heightLE σ E h).FullSubcategory where
  obj M := twistedDual hE M.unop
  map {M N} f := ObjectProperty.homMk <| ofHom (M := (twistedDual hE M.unop).obj)
    (N := (twistedDual hE N.unop).obj) f.unop.hom.hom.dualMap
    ((heightLE_iff.mp N.unop.property).dualMap_twistedDual (heightLE_iff.mp M.unop.property) hE _
      f.unop.hom.hom_frobenius)

@[simp]
theorem twistedDualFunctor_map_hom_hom (hE : E ∈ S⁰) {M N : (heightLE σ E h).FullSubcategoryᵒᵖ}
    (f : M ⟶ N) : ((twistedDualFunctor σ h hE).map f).hom.hom = f.unop.hom.hom.dualMap := (rfl)

/-- The double-dual isomorphism: evaluation `M ≃ M^∨∨` carries the Frobenius of `M` to that of its
twisted double dual. -/
def twistedBidualIso (hE : E ∈ S⁰) (M : (heightLE σ E h).FullSubcategory) :
    M ≅ twistedDual hE (twistedDual hE M) :=
  ObjectProperty.isoMk _ <| isoMk (N := (twistedDual hE (twistedDual hE M)).obj)
    (Module.evalEquiv S M.obj) fun m ↦
      ((heightLE_iff.mp M.property).twistedDual_twistedDual_eval hE m).symm

@[simp]
theorem twistedBidualIso_hom_hom_hom (hE : E ∈ S⁰) (M : (heightLE σ E h).FullSubcategory) :
    (twistedBidualIso hE M).hom.hom.hom = Dual.eval S M.obj :=
  isoMk_hom_hom _ _

/-- The double-dual isomorphism is natural. -/
def twistedBidualNatIso (σ : S →+* S) (h : ℕ) (hE : E ∈ S⁰) :
    𝟭 (heightLE σ E h).FullSubcategory ≅
      (twistedDualFunctor σ h hE).rightOp ⋙ twistedDualFunctor σ h hE :=
  NatIso.ofComponents (twistedBidualIso hE) fun {M N} f ↦ by
    refine ObjectProperty.hom_ext _ (hom_ext ?_)
    simp only [ObjectProperty.FullSubcategory.comp_hom, hom_comp, twistedBidualIso_hom_hom_hom]
    exact (Dual.eval_naturality f.hom.hom).symm

@[simp]
theorem twistedBidualNatIso_hom_app (hE : E ∈ S⁰) (M : (heightLE σ E h).FullSubcategory) :
    (twistedBidualNatIso σ h hE).hom.app M = (twistedBidualIso hE M).hom := (rfl)

/-- Twisted duality is an anti-equivalence of the category of Kisin modules of `E`-height at most
`h` with itself. -/
def twistedDualEquivalence (σ : S →+* S) (h : ℕ) (hE : E ∈ S⁰) :
    (heightLE σ E h).FullSubcategoryᵒᵖ ≌ (heightLE σ E h).FullSubcategory :=
  .mk (twistedDualFunctor σ h hE) (twistedDualFunctor σ h hE).rightOp
    (NatIso.op (twistedBidualNatIso σ h hE)).symm (twistedBidualNatIso σ h hE).symm

@[simp]
theorem twistedDualEquivalence_functor (hE : E ∈ S⁰) :
    (twistedDualEquivalence σ h hE).functor = twistedDualFunctor σ h hE := (rfl)

instance (hE : E ∈ S⁰) : (twistedDualFunctor σ h hE).IsEquivalence :=
  (twistedDualEquivalence σ h hE).isEquivalence_functor

/-! ### Duals of rank-one modules -/

/-- The rank-one Kisin module `S e` with `φ(e) = c • e`, for `c ∣ E ^ h`, as an object of the category
of Kisin modules of `E`-height at most `h`. -/
@[expose, simps] def rankOneOfDvd (σ : S →+* S) {c : S} (hc : c ∣ E ^ h) :
    (heightLE σ E h).FullSubcategory where
  obj := rankOne σ E c ⟨h, hc⟩
  property := heightLE_iff.mpr ((hasHeightLE_rankOne_frobenius_iff c _).mpr hc)

/-- For `c * d = E ^ h`, the twisted dual of the rank-one module with Frobenius `x ↦ c * σ x` is the
rank-one module with Frobenius `x ↦ d * σ x`, by `f ↦ f 1`. -/
def twistedDualRankOneIso (hE : E ∈ S⁰) {c d : S} (hcd : c * d = E ^ h) :
    twistedDual hE (rankOneOfDvd σ (Dvd.intro d hcd)) ≅
      rankOneOfDvd σ (Dvd.intro_left c hcd) :=
  ObjectProperty.isoMk _ <| isoMk (N := (rankOneOfDvd σ (Dvd.intro_left c hcd)).obj)
    (LinearMap.ringLmapEquivSelf S S S) fun f : Dual S S ↦
      (LinearMap.HasHeightLE.twistedDual_smul_toSemilinearMap_apply_one
        ((LinearMap.hasHeightLE_smul_toSemilinearMap_iff σ).mpr (Dvd.intro d hcd)) hE hcd f).trans
        (rankOne_frobenius_apply d ⟨h, Dvd.intro_left c hcd⟩ (f (1 : S))).symm

/-- The isomorphism `TauCeti.KisinModule.twistedDualRankOneIso` is evaluation at `1`. -/
@[simp]
theorem twistedDualRankOneIso_hom_hom_hom (hE : E ∈ S⁰) {c d : S} (hcd : c * d = E ^ h) :
    (twistedDualRankOneIso (σ := σ) hE hcd).hom.hom.hom =
      (LinearMap.ringLmapEquivSelf S S S).toLinearMap := by
  rw [twistedDualRankOneIso]
  exact isoMk_hom_hom _ _

end TauCeti.KisinModule
