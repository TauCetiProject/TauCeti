/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
public import TauCeti.RepresentationTheory.RestrictScalars
public import TauCeti.RingTheory.TotallySplit
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Restriction of scalars for Hodge–Tate maps and jumps

For `R₀ → R` with `[Algebra R₀ (PadicAlgCl p)]` and `PadicAlgCl p ⊗[R₀] R` totally split over
`PadicAlgCl p`, pulling back the orthogonal idempotents of
`TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi` decomposes `hodgeTateMaps` for
`ρ.restrictScalars R₀` over all `φ : R →ₐ[R₀] PadicAlgCl p`, summing `hodgeTateJump` and
`HasHodgeTateJumps` (`hodgeTateMaps.restrictScalarsEquiv`, `hodgeTateJump_restrictScalars`,
`hasHodgeTateJumps_restrictScalars`).

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean`
(`New.Period.IsPotentiallyCrystalline.sum_jump_eq_jump_overZp`).
-/

public section

open Topology Filter Module
open scoped TensorProduct

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {Γ R₀ R T : Type*} [Monoid Γ] [CommRing R₀] [CommRing R]
  [Algebra R₀ R] [Algebra R₀ (PadicAlgCl p)] [AddCommMonoid T] [Module R₀ T] [Module R T]
  [IsScalarTower R₀ R T] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {γ₀ : R₀ →+* ℂ_[p]}
  [Algebra.IsFiniteSplit (PadicAlgCl p) (PadicAlgCl p ⊗[R₀] R)]
  [RingHomCompTriple (algebraMap R₀ (PadicAlgCl p)) (algebraMap (PadicAlgCl p) ℂ_[p]) γ₀]
  [Fintype (R →ₐ[R₀] PadicAlgCl p)]

/-- Restriction of scalars for Hodge–Tate weight spaces: when `PadicAlgCl p ⊗[R₀] R` is totally
split over `PadicAlgCl p`, `hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u` decomposes
`PadicAlgCl p`-linearly as the product over all `φ : R →ₐ[R₀] PadicAlgCl p`. -/
noncomputable def hodgeTateMaps.restrictScalarsEquiv (u : ℤ) :
    hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u ≃ₗ[PadicAlgCl p]
      ∀ φ : R →ₐ[R₀] PadicAlgCl p,
        hodgeTateMaps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp φ.toRingHom) u := by
  classical
  let M := hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u
  let sumMap : (∀ φ : R →ₐ[R₀] PadicAlgCl p, hodgeTateMaps j ρ
      ((algebraMap (PadicAlgCl p) ℂ_[p]).comp φ.toRingHom) u) →ₗ[PadicAlgCl p] M :=
    { toFun := fun g ↦
        ⟨{ toFun := fun t ↦ ∑ φ, (g φ).val t
           map_add' := fun x y ↦ by simp only [map_add, Finset.sum_add_distrib]
           map_smul' := fun r₀ x ↦ by
             rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun φ _ ↦ ?_
             rw [← algebraMap_smul R r₀ x, (g φ).val.map_smulₛₗ]
             simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
               AlgHom.commutes, RingHomCompTriple.comp_apply] },
          mem_hodgeTateMaps.mpr fun x ↦
            (eventually_all.mpr fun φ ↦ mem_hodgeTateMaps.mp (g φ).property x).mono fun g' hg' ↦ by
              simp only [Representation.restrictScalars_apply, LinearMap.coe_mk, AddHom.coe_mk,
                hg', Finset.smul_sum, Finset.mul_sum]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Submodule.coe_add,
          LinearMap.add_apply, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Submodule.coe_smul_of_tower,
          LinearMap.smul_apply, RingHom.id_apply, Finset.smul_sum] }
  refine (LinearEquiv.ofBijective sumMap ⟨?_, ?_⟩).symm
  · rw [injective_iff_map_eq_zero]; intro g hg
    let emb : (R →ₐ[R₀] PadicAlgCl p) → (R →* ℂ_[p]) :=
      fun φ ↦ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp φ.toRingHom).toMonoidHom
    have hlin : LinearIndependent ℂ_[p] (fun φ ↦ (emb φ : R → ℂ_[p])) :=
      (linearIndependent_monoidHom R ℂ_[p]).comp emb fun _ _ h ↦ AlgHom.ext fun r ↦
        FaithfulSMul.algebraMap_injective (PadicAlgCl p) ℂ_[p] (DFunLike.congr_fun h r)
    ext φ t; refine Fintype.linearIndependent_iff.mp hlin (fun ψ ↦ (g ψ).val t) ?_ φ; ext r
    have h0 : ∑ ψ : R →ₐ[R₀] PadicAlgCl p, (g ψ).val (r • t) = 0 :=
      congrArg (fun f : M ↦ f.val (r • t)) hg
    rw [Pi.zero_apply, ← h0, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ψ _ ↦ by
      rw [(g ψ).val.map_smulₛₗ r t, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  · intro f
    let e := TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi R₀ (PadicAlgCl p) R
    let _ : Module R₀ M := Module.compHom M (algebraMap R₀ (PadicAlgCl p))
    let precomp (r : R) (h : M) : M :=
      ⟨{ toFun := fun t ↦ h.val (r • t), map_add' := fun x y ↦ by rw [smul_add, map_add]
         map_smul' := fun r₀ x ↦ by rw [smul_comm, h.val.map_smulₛₗ] },
        mem_hodgeTateMaps.mpr fun x ↦ (mem_hodgeTateMaps.mp h.property (r • x)).mono fun g hg ↦ by
          simpa only [Representation.restrictScalars_apply, LinearMap.coe_mk, AddHom.coe_mk,
            map_smul] using hg⟩
    let act : PadicAlgCl p ⊗[R₀] R →ₗ[R₀] M := TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun r ↦ a • precomp r f
            map_add' := fun _ _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by
              simp [precomp, add_smul, map_add, smul_add]
            map_smul' := fun r₀ r ↦ Subtype.ext <| LinearMap.ext fun t ↦ by
              have hγ : algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap R₀ (PadicAlgCl p) r₀) =
                  γ₀ r₀ := RingHomCompTriple.comp_apply
              have hL : (a • precomp (r₀ • r) f).val t = a • f.val ((r₀ • r) • t) := rfl
              have hR : ((RingHom.id R₀) r₀ • (a • precomp r f)).val t =
                  algebraMap R₀ (PadicAlgCl p) r₀ • (a • f.val (r • t)) := rfl
              rw [hL, hR, smul_assoc, f.val.map_smulₛₗ]
              simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply, hγ,
                mul_left_comm] }
        map_add' := fun a b ↦ LinearMap.ext fun r ↦ add_smul a b (precomp r f)
        map_smul' := fun r₀ a ↦ LinearMap.ext fun r ↦
          (congrArg (· • precomp r f) (Algebra.smul_def r₀ a)).trans (mul_smul _ _ _) }
    have hact_mul (a : PadicAlgCl p) (r : R) (x : PadicAlgCl p ⊗[R₀] R) :
        act ((a ⊗ₜ[R₀] r) * x) = a • precomp r (act x) := by
      induction x using TensorProduct.inductionOn with
      | tmul b s => rw [Algebra.TensorProduct.tmul_mul_tmul]; ext t; simp only [act,
          TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, precomp,
          Submodule.coe_smul_of_tower, LinearMap.smul_apply, Algebra.smul_def, mul_smul,
          smul_comm r s]
      | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]; ext t; simp [precomp, smul_add]
    let proj (φ : R →ₐ[R₀] PadicAlgCl p) : M :=
      act (e.symm (Pi.single (M := fun _ ↦ PadicAlgCl p) φ 1))
    have hproj (φ : R →ₐ[R₀] PadicAlgCl p) (r : R) : precomp r (proj φ) = φ r • proj φ := by
      have hmul : (1 ⊗ₜ[R₀] r) * e.symm (Pi.single (M := fun _ ↦ PadicAlgCl p) φ 1) =
          (φ r ⊗ₜ[R₀] (1 : R)) * e.symm (Pi.single (M := fun _ ↦ PadicAlgCl p) φ 1) :=
        e.injective <| by ext ψ; by_cases hψ : ψ = φ <;> simp [e, hψ]
      have h1 (h : M) : precomp 1 h = h := Subtype.ext <| LinearMap.ext fun t ↦ by simp [precomp]
      have h := congrArg act hmul; rw [hact_mul, hact_mul, one_smul, h1] at h; exact h
    refine ⟨fun φ ↦
      ⟨{ toFun := fun t ↦ (proj φ).val t, map_add' := fun x y ↦ map_add _ x y
         map_smul' := fun r x ↦ by
           simpa only [precomp, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul_of_tower,
             LinearMap.smul_apply, Algebra.smul_def, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
             RingHom.coe_coe, Algebra.algebraMap_self, RingHom.id_apply]
             using congrArg (fun h : M ↦ h.val x) (hproj φ r) },
       mem_hodgeTateMaps.mpr fun x ↦ by simpa only [Representation.restrictScalars_apply,
         LinearMap.coe_mk, AddHom.coe_mk] using mem_hodgeTateMaps.mp (proj φ).property x⟩, ?_⟩
    have hsum : ∑ φ : R →ₐ[R₀] PadicAlgCl p, proj φ = f := by
      have he1 : e.symm (fun _ ↦ 1) = 1 := map_one e.symm
      rw [← map_sum, ← map_sum, Finset.univ_sum_single, he1]
      exact Subtype.ext <| LinearMap.ext fun t ↦ by simp only [act, Algebra.TensorProduct.one_def,
        TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, one_smul, precomp]
    ext t; simpa only [sumMap, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum,
      LinearMap.sum_apply] using congrArg (fun h : M ↦ h.val t) hsum

/-- The inverse of `hodgeTateMaps.restrictScalarsEquiv` sums the component Hodge–Tate maps. -/
@[simp]
theorem hodgeTateMaps.restrictScalarsEquiv_symm_apply (u : ℤ)
    (g : ∀ φ : R →ₐ[R₀] PadicAlgCl p,
      hodgeTateMaps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp φ.toRingHom) u) (t : T) :
    (((hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u).symm g :
      hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u) : T →ₛₗ[γ₀] ℂ_[p]) t =
      ∑ φ : R →ₐ[R₀] PadicAlgCl p, (g φ).val t := by unfold hodgeTateMaps.restrictScalarsEquiv; rfl

/-- Restriction of scalars sums Hodge–Tate jumps over all `φ : R →ₐ[R₀] PadicAlgCl p`. -/
theorem hodgeTateJump_restrictScalars (u : ℤ)
    [∀ φ : R →ₐ[R₀] PadicAlgCl p, Module.Finite (PadicAlgCl p)
        (hodgeTateMaps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp φ.toRingHom) u)] :
    hodgeTateJump j (ρ.restrictScalars R₀) γ₀ u =
      ∑ φ : R →ₐ[R₀] PadicAlgCl p,
        hodgeTateJump j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp φ.toRingHom) u := by
  have (φ : R →ₐ[R₀] PadicAlgCl p) : Module.Free (PadicAlgCl p) _ := Module.Free.of_basis
    (Basis.ofVectorSpace (PadicAlgCl p)
      (hodgeTateMaps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp φ.toRingHom) u))
  simp only [hodgeTateJump_def]
  rw [(hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u).finrank_eq, Module.finrank_pi_fintype]

/-- Restriction of scalars sums the jump multisets over all `φ : R →ₐ[R₀] PadicAlgCl p`. -/
theorem hasHodgeTateJumps_restrictScalars
    [∀ (φ : R →ₐ[R₀] PadicAlgCl p) (u : ℤ), Module.Finite (PadicAlgCl p)
        (hodgeTateMaps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp φ.toRingHom) u)]
    {J : (R →ₐ[R₀] PadicAlgCl p) → Multiset ℤ} (hJ : ∀ φ : R →ₐ[R₀] PadicAlgCl p,
      HasHodgeTateJumps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp φ.toRingHom) (J φ)) :
    HasHodgeTateJumps j (ρ.restrictScalars R₀) γ₀ (∑ φ : R →ₐ[R₀] PadicAlgCl p, J φ) := by
  rw [hasHodgeTateJumps_iff]; intro u; rw [hodgeTateJump_restrictScalars u, Multiset.count_sum']
  exact Finset.sum_congr rfl fun φ _ ↦ (hasHodgeTateJumps_iff _ _ _ (J φ)).mp (hJ φ) u

end PadicComplex
