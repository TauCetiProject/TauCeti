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
`HasHodgeTateJumps` (`linearIndependent_algebraMap_comp_algHom`,
`hodgeTateMaps.restrictScalarsEquiv`, `hodgeTateJump_restrictScalars`,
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
  [Algebra R₀ R] [AddCommMonoid T] [Module R₀ T] [Module R T] [IsScalarTower R₀ R T]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ : Representation R Γ T} {γ₀ : R₀ →+* ℂ_[p]}

/-- Precomposing a weight-`u` Hodge–Tate map for `ρ.restrictScalars R₀` with scalar multiplication
by `r : R`. -/
private noncomputable def hodgeTateMaps.restrictScalarsPrecomp (u : ℤ) (r : R) :
    Module.End (PadicAlgCl p) (hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u) :=
  hodgeTateMaps.pull (φ := RingHom.id R₀) u
    { toFun := (r • ·), map_add' := smul_add r, map_smul' := fun _ _ ↦ smul_comm _ _ _ }
    fun x ↦ Eventually.of_forall fun g ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Representation.restrictScalars_apply] using
        (map_smul (ρ g) r x).symm

private theorem hodgeTateMaps.restrictScalarsPrecomp_apply (u : ℤ) (r : R)
    (f : hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u) (t : T) :
    (hodgeTateMaps.restrictScalarsPrecomp (R₀ := R₀) u r f).val t = f.val (r • t) := by
  rw [hodgeTateMaps.restrictScalarsPrecomp, hodgeTateMaps.pull_apply]; rfl

section TensorAction

variable [Algebra R₀ (PadicAlgCl p)]
  [RingHomCompTriple (algebraMap R₀ (PadicAlgCl p)) (algebraMap (PadicAlgCl p) ℂ_[p]) γ₀]

/-- The `PadicAlgCl p`-algebra action of `PadicAlgCl p ⊗[R₀] R` on
`hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u`, sending `a ⊗ₜ r` to `a • precomp r`. -/
private noncomputable def hodgeTateMaps.restrictScalarsTensorAction (u : ℤ) :
    PadicAlgCl p ⊗[R₀] R →ₐ[PadicAlgCl p]
      Module.End (PadicAlgCl p) (hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u) :=
  let _ : Algebra R₀ (Module.End (PadicAlgCl p) (hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u)) :=
    Algebra.compHom _ (algebraMap R₀ (PadicAlgCl p))
  let _ : IsScalarTower R₀ (PadicAlgCl p)
      (Module.End (PadicAlgCl p) (hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let toEnd : R →ₐ[R₀] Module.End (PadicAlgCl p) (hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u) :=
    { toFun := hodgeTateMaps.restrictScalarsPrecomp (R₀ := R₀) u
      map_one' := LinearMap.ext fun f ↦ Subtype.ext <| LinearMap.ext fun t ↦ by
        simp [hodgeTateMaps.restrictScalarsPrecomp_apply]
      map_mul' := fun r s ↦ LinearMap.ext fun f ↦ Subtype.ext <| LinearMap.ext fun t ↦ by
        simp [hodgeTateMaps.restrictScalarsPrecomp_apply, mul_comm r s, mul_smul]
      map_zero' := LinearMap.ext fun f ↦ Subtype.ext <| LinearMap.ext fun t ↦ by
        simp [hodgeTateMaps.restrictScalarsPrecomp_apply]
      map_add' := fun r s ↦ LinearMap.ext fun f ↦ Subtype.ext <| LinearMap.ext fun t ↦ by
        simp [hodgeTateMaps.restrictScalarsPrecomp_apply, add_smul]
      commutes' := fun r₀ ↦ LinearMap.ext fun f ↦ Subtype.ext <| LinearMap.ext fun t ↦ by
        rw [hodgeTateMaps.restrictScalarsPrecomp_apply, algebraMap_smul, f.val.map_smulₛₗ,
          Algebra.compHom_algebraMap_apply, Module.algebraMap_end_apply]
        simp only [Submodule.coe_smul_of_tower, LinearMap.smul_apply, Algebra.smul_def,
          Algebra.algebraMap_self, RingHomCompTriple.comp_apply] }
  AlgHom.liftEquiv R₀ (PadicAlgCl p) R _ toEnd

private theorem hodgeTateMaps.restrictScalarsTensorAction_tmul (u : ℤ) (a : PadicAlgCl p) (r : R) :
    hodgeTateMaps.restrictScalarsTensorAction (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u
      (a ⊗ₜ[R₀] r) = a • hodgeTateMaps.restrictScalarsPrecomp (R₀ := R₀) u r := by
  simp [hodgeTateMaps.restrictScalarsTensorAction, AlgHom.liftEquiv_tmul]

end TensorAction

section Projection

variable [Algebra R₀ (PadicAlgCl p)]
  [RingHomCompTriple (algebraMap R₀ (PadicAlgCl p)) (algebraMap (PadicAlgCl p) ℂ_[p]) γ₀]
  [Algebra.IsFiniteSplit (PadicAlgCl p) (PadicAlgCl p ⊗[R₀] R)]

/-- The `φ`-isotypic projection of a Hodge–Tate map `f`, obtained by acting with the orthogonal
idempotent of `PadicAlgCl p ⊗[R₀] R` corresponding to `φ : R →ₐ[R₀] PadicAlgCl p`. -/
private noncomputable def hodgeTateMaps.restrictScalarsProj (u : ℤ) (φ : R →ₐ[R₀] PadicAlgCl p)
    (f : hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u) :
    hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u := by
  classical
  exact hodgeTateMaps.restrictScalarsTensorAction (R₀ := R₀) u
    ((TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi R₀ (PadicAlgCl p) R).symm
      (Pi.single (M := fun _ ↦ PadicAlgCl p) φ 1)) f

/-- Scalar precomposition acts on `restrictScalarsProj u φ f` by the eigenvalue `φ r`. -/
private theorem hodgeTateMaps.restrictScalarsPrecomp_proj (u : ℤ) (φ : R →ₐ[R₀] PadicAlgCl p)
    (r : R) (f : hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u) :
    hodgeTateMaps.restrictScalarsPrecomp (R₀ := R₀) u r
      (hodgeTateMaps.restrictScalarsProj (R₀ := R₀) u φ f) =
      φ r • hodgeTateMaps.restrictScalarsProj (R₀ := R₀) u φ f := by
  classical
  let e := TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi R₀ (PadicAlgCl p) R
  have hmul : (1 ⊗ₜ[R₀] r) * e.symm (Pi.single (M := fun _ ↦ PadicAlgCl p) φ 1) =
      (φ r ⊗ₜ[R₀] (1 : R)) * e.symm (Pi.single (M := fun _ ↦ PadicAlgCl p) φ 1) :=
    e.injective <| by ext ψ; by_cases hψ : ψ = φ <;> simp [e, hψ]
  have h1 : hodgeTateMaps.restrictScalarsPrecomp (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u 1 = 1 :=
    LinearMap.ext fun h ↦ Subtype.ext <| LinearMap.ext fun t ↦ by
      simp [hodgeTateMaps.restrictScalarsPrecomp_apply]
  have h := congrArg (fun x ↦ hodgeTateMaps.restrictScalarsTensorAction (R₀ := R₀) u x f) hmul
  simpa only [map_mul, mul_apply_eq_comp, hodgeTateMaps.restrictScalarsTensorAction_tmul,
    one_smul, LinearMap.smul_apply, h1, one_apply_eq_self, hodgeTateMaps.restrictScalarsProj]
    using h

end Projection

section RestrictScalars

variable [Algebra R₀ (PadicAlgCl p)]
  [RingHomCompTriple (algebraMap R₀ (PadicAlgCl p)) (algebraMap (PadicAlgCl p) ℂ_[p]) γ₀]
  [Fintype (R →ₐ[R₀] PadicAlgCl p)]

/-- Summing Hodge–Tate maps over all `R₀`-algebra embeddings `φ : R →ₐ[R₀] PadicAlgCl p`. -/
private noncomputable def hodgeTateMaps.restrictScalarsSum (u : ℤ) :
    (∀ φ : R →ₐ[R₀] PadicAlgCl p,
      hodgeTateMaps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u)
      →ₗ[PadicAlgCl p]
      hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u where
  toFun g :=
    ⟨{ toFun := fun t ↦ ∑ φ, (g φ).val t
       map_add' := fun x y ↦ by simp only [map_add, Finset.sum_add_distrib]
       map_smul' := fun r₀ x ↦ by
         rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun φ _ ↦ ?_
         rw [← algebraMap_smul R r₀ x, (g φ).val.map_smulₛₗ]
         simp only [RingHom.comp_apply, RingHom.coe_coe,
           AlgHom.commutes, RingHomCompTriple.comp_apply] },
      mem_hodgeTateMaps.mpr fun x ↦
        (eventually_all.mpr fun φ ↦ mem_hodgeTateMaps.mp (g φ).property x).mono fun g' hg' ↦ by
          simp only [Representation.restrictScalars_apply, LinearMap.coe_mk, AddHom.coe_mk, hg']
          rw [← Finset.mul_sum]
          exact congrArg _ (map_sum (DistribSMul.toAddMonoidHom ℂ_[p] (j g')) _ _).symm⟩
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Submodule.coe_add,
      LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Submodule.coe_smul_of_tower,
      LinearMap.smul_apply, RingHom.id_apply, Finset.smul_sum]

/-- Distinct `R₀`-algebra homomorphisms `R →ₐ[R₀] PadicAlgCl p`, composed with the embedding
`PadicAlgCl p →+* ℂ_[p]`, are `ℂ_[p]`-linearly independent as functions `R → ℂ_[p]`. -/
theorem linearIndependent_algebraMap_comp_algHom {p : ℕ} [Fact p.Prime] {R₀ R : Type*}
    [CommRing R₀] [CommRing R] [Algebra R₀ R] [Algebra R₀ (PadicAlgCl p)] :
    LinearIndependent ℂ_[p]
      (fun φ : R →ₐ[R₀] PadicAlgCl p ↦ (algebraMap (PadicAlgCl p) ℂ_[p] ∘ φ : R → ℂ_[p])) := by
  let emb : (R →ₐ[R₀] PadicAlgCl p) → (R →* ℂ_[p]) :=
    fun φ ↦ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)).toMonoidHom
  have hlin : LinearIndependent ℂ_[p] (fun φ ↦ (emb φ : R → ℂ_[p])) :=
    (linearIndependent_monoidHom R ℂ_[p]).comp emb fun _ _ h ↦ AlgHom.ext fun r ↦
      FaithfulSMul.algebraMap_injective (PadicAlgCl p) ℂ_[p] (DFunLike.congr_fun h r)
  have heq : (fun φ ↦ (emb φ : R → ℂ_[p])) =
      fun φ : R →ₐ[R₀] PadicAlgCl p ↦ (algebraMap (PadicAlgCl p) ℂ_[p] ∘ φ : R → ℂ_[p]) := by
    ext φ r
    simp [emb]
  exact heq ▸ hlin

/-- Injectivity of `restrictScalarsSum`, by linear independence of distinct multiplicative
characters `R →* ℂ_[p]`. -/
private theorem hodgeTateMaps.restrictScalarsSum_injective (u : ℤ) :
    Function.Injective
      (hodgeTateMaps.restrictScalarsSum (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u) := by
  rw [injective_iff_map_eq_zero]; intro g hg
  ext φ t
  refine Fintype.linearIndependent_iff.mp
    (linearIndependent_algebraMap_comp_algHom (p := p) (R₀ := R₀) (R := R))
    (fun ψ ↦ (g ψ).val t) ?_ φ
  ext r
  have h0 : ∑ ψ : R →ₐ[R₀] PadicAlgCl p, (g ψ).val (r • t) = 0 :=
    congrArg (fun f : hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u ↦ f.val (r • t)) hg
  rw [Pi.zero_apply, ← h0, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  rw [(g ψ).val.map_smulₛₗ r t]
  simp [mul_comm]

variable [Algebra.IsFiniteSplit (PadicAlgCl p) (PadicAlgCl p ⊗[R₀] R)]

/-- The isotypic projections `restrictScalarsProj u φ f` sum to `f`. -/
private theorem hodgeTateMaps.sum_restrictScalarsProj (u : ℤ)
    (f : hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u) :
    ∑ φ : R →ₐ[R₀] PadicAlgCl p, hodgeTateMaps.restrictScalarsProj (R₀ := R₀) u φ f = f := by
  classical
  have he1 : (TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi R₀ (PadicAlgCl p) R).symm
      (fun _ ↦ 1) = 1 := map_one _
  simp only [hodgeTateMaps.restrictScalarsProj]
  rw [← LinearMap.sum_apply, ← map_sum, ← map_sum, Finset.univ_sum_single,
    he1, map_one, one_apply_eq_self]

/-- Surjectivity of `restrictScalarsSum`, decomposing `f` via `restrictScalarsProj`. -/
private theorem hodgeTateMaps.restrictScalarsSum_surjective (u : ℤ) :
    Function.Surjective
      (hodgeTateMaps.restrictScalarsSum (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u) := by
  intro f
  refine ⟨fun φ ↦
    ⟨{ toFun := fun t ↦ (hodgeTateMaps.restrictScalarsProj (R₀ := R₀) u φ f).val t
       map_add' := fun x y ↦ map_add _ x y
       map_smul' := fun r x ↦ by
         simpa only [hodgeTateMaps.restrictScalarsPrecomp_apply, Submodule.coe_smul_of_tower,
           LinearMap.smul_apply, Algebra.smul_def, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
           RingHom.coe_coe, Algebra.algebraMap_self, RingHom.id_apply] using
           congrArg (fun h : hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u ↦ h.val x)
             (hodgeTateMaps.restrictScalarsPrecomp_proj u φ r f) },
     mem_hodgeTateMaps.mpr fun x ↦ by
       simpa only [Representation.restrictScalars_apply, LinearMap.coe_mk, AddHom.coe_mk] using
         mem_hodgeTateMaps.mp (hodgeTateMaps.restrictScalarsProj (R₀ := R₀) u φ f).property x⟩, ?_⟩
  ext t
  simpa only [hodgeTateMaps.restrictScalarsSum, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum,
    LinearMap.sum_apply] using
    congrArg (fun h : hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u ↦ h.val t)
      (hodgeTateMaps.sum_restrictScalarsProj u f)

/-- Restriction of scalars for Hodge–Tate weight spaces: when `PadicAlgCl p ⊗[R₀] R` is totally
split over `PadicAlgCl p`, `hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u` decomposes
`PadicAlgCl p`-linearly as the product over all `φ : R →ₐ[R₀] PadicAlgCl p`. -/
noncomputable def hodgeTateMaps.restrictScalarsEquiv (u : ℤ) :
    hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u ≃ₗ[PadicAlgCl p]
      ∀ φ : R →ₐ[R₀] PadicAlgCl p,
        hodgeTateMaps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u :=
  (LinearEquiv.ofBijective (hodgeTateMaps.restrictScalarsSum u)
    ⟨hodgeTateMaps.restrictScalarsSum_injective u,
      hodgeTateMaps.restrictScalarsSum_surjective u⟩).symm

/-- The inverse of `hodgeTateMaps.restrictScalarsEquiv` sums the component Hodge–Tate maps. -/
@[simp]
theorem hodgeTateMaps.restrictScalarsEquiv_symm_apply (u : ℤ)
    (g : ∀ φ : R →ₐ[R₀] PadicAlgCl p,
      hodgeTateMaps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u)
    (t : T) :
    (((hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u).symm g :
      hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u) : T →ₛₗ[γ₀] ℂ_[p]) t =
      ∑ φ : R →ₐ[R₀] PadicAlgCl p, (g φ).val t := by
  unfold hodgeTateMaps.restrictScalarsEquiv; rfl

/-- Restriction of scalars sums Hodge–Tate jumps over all `φ : R →ₐ[R₀] PadicAlgCl p`. -/
theorem hodgeTateJump_restrictScalars (u : ℤ)
    [∀ φ : R →ₐ[R₀] PadicAlgCl p, Module.Finite (PadicAlgCl p)
        (hodgeTateMaps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u)] :
    hodgeTateJump j (ρ.restrictScalars R₀) γ₀ u =
      ∑ φ : R →ₐ[R₀] PadicAlgCl p,
        hodgeTateJump j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u := by
  have (φ : R →ₐ[R₀] PadicAlgCl p) : Module.Free (PadicAlgCl p) _ := Module.Free.of_basis
    (Basis.ofVectorSpace (PadicAlgCl p)
      (hodgeTateMaps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u))
  simp only [hodgeTateJump_def]
  rw [(hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u).finrank_eq, Module.finrank_pi_fintype]

/-- Restriction of scalars sums the jump multisets over all `φ : R →ₐ[R₀] PadicAlgCl p`. -/
theorem hasHodgeTateJumps_restrictScalars
    [∀ (φ : R →ₐ[R₀] PadicAlgCl p) (u : ℤ), Module.Finite (PadicAlgCl p)
        (hodgeTateMaps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u)]
    {J : (R →ₐ[R₀] PadicAlgCl p) → Multiset ℤ} (hJ : ∀ φ : R →ₐ[R₀] PadicAlgCl p,
      HasHodgeTateJumps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p))
        (J φ)) :
    HasHodgeTateJumps j (ρ.restrictScalars R₀) γ₀ (∑ φ : R →ₐ[R₀] PadicAlgCl p, J φ) := by
  rw [hasHodgeTateJumps_iff]; intro u; rw [hodgeTateJump_restrictScalars u, Multiset.count_sum']
  exact Finset.sum_congr rfl fun φ _ ↦ (hasHodgeTateJumps_iff _ _ _ (J φ)).mp (hJ φ) u

end RestrictScalars

end PadicComplex
