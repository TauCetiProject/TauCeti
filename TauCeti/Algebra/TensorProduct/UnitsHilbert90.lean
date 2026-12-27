/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
public import TauCeti.RingTheory.Jacobson.Semilocal
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.Module.Projective.Reduction.Cancellation
import TauCeti.RepresentationTheory.GaloisDescent.Finite

/-!
# Hilbert 90 for the units of a noncommutative scalar extension

Let `L/K` be a finite Galois extension of fields and let `A` be a semilocal `K`-algebra, which can
be noncommutative: for instance a finite-dimensional one. The group `Gal(L/K)` acts on `L ⊗[K] A`
through the first factor, and the nonabelian cohomology `H¹(Gal(L/K), (L ⊗[K] A)ˣ)` is trivial.

For `A` the algebra of `n × n` matrices over `K` this is Hilbert 90 for `GL n L`. For a central
simple algebra `A` it is the same statement for the inner form `Aˣ` of a general linear group.

A cocycle `c` twists the action of `Gal(L/K)` on `L ⊗[K] A` to `σ, x ↦ σ • x * (c σ)⁻¹`. This
action is semilinear, and it commutes with the left multiplication by `A`. By Galois descent its
fixed points are an `A`-module `N` with `L ⊗[K] N ≃ L ⊗[K] A`. So `N` and `A` have isomorphic
powers as `A`-modules, hence `N ≃ A`, and the image of `1` in `N` is a unit that splits `c`.

## Main results

* `TauCeti.ScalarAut.exists_eq_inv_mul_smul_of_units_cocycle`: each cocycle `c` of `Gal(L/K)` with
  values in `(L ⊗[K] A)ˣ` has the form `c σ = u⁻¹ * σ • u`, for `L/K` finite Galois and `A`
  semilocal.
* `TauCeti.ScalarAut.subsingleton_nonabelianH1_units`: the same for `TauCeti.NonabelianH1`.

## References

* J.-P. Serre, *Local Fields*, Chapter X, §1.
* J.-P. Serre, *Galois Cohomology*, Chapter III, §1.
-/

public section

open scoped TensorProduct

namespace TauCeti.ScalarAut

/-- Let `F : N → W` be an `A`-linear map whose `L`-linear extension `L ⊗[K] N → W` is bijective.
A basis `b` of `L/K` gives an `A`-linear equivalence `(ι → N) ≃ W`. -/
private theorem exists_linearEquiv_sum_smul {K L A N W ι : Type*} [Field K] [Field L] [Algebra K L]
    [Ring A] [AddCommGroup N] [Module K N] [Module A N] [AddCommGroup W] [Module K W] [Module L W]
    [IsScalarTower K L W] [Module A W] [SMulCommClass A L W] [Fintype ι]
    (b : Module.Basis ι K L) (F : N →ₗ[A] W) (f : N →ₗ[K] W) (hf : ∀ n, f n = F n)
    (hbij : Function.Bijective (f.liftBaseChange L)) :
    ∃ e : (ι → N) ≃ₗ[A] W, ∀ m, e m = ∑ i, b i • F (m i) := by
  classical
  let T : (ι → N) →ₗ[A] W :=
    { toFun m := ∑ i, b i • F (m i)
      map_add' m m' := by simp [Finset.sum_add_distrib]
      map_smul' a m := by simp [Finset.smul_sum, smul_comm a] }
  have hT : (T : (ι → N) → W) = f.liftBaseChange L ∘
      (TensorProduct.equivFinsuppOfBasisLeft b).symm ∘
        (Finsupp.linearEquivFunOnFinite K N ι).symm := by
    funext m
    simp [T, Finsupp.sum_fintype, hf]
  refine ⟨LinearEquiv.ofBijective T ?_, fun m ↦ rfl⟩
  rw [hT]
  exact hbij.comp ((LinearEquiv.bijective _).comp (LinearEquiv.bijective _))

variable {K L A : Type*} [Field K] [Field L] [Algebra K L] [Ring A] [Algebra K A]

/- An automorphism acts on the units of `L ⊗[K] A` through Mathlib's
`Units.mulDistribMulActionRight`, which is not a global instance. -/
attribute [local instance low] Units.mulDistribMulActionRight

/-- The fixed points of the action twisted by a cocycle `c` span the scalar extension: a
`K`-subspace `N` of `L ⊗[K] A` with `x ∈ N ↔ ∀ σ, σ • x = x * c σ` satisfies
`L ⊗[K] N ≃ L ⊗[K] A`. -/
private theorem bijective_liftBaseChange_of_mem_iff [FiniteDimensional K L] [IsGalois K L]
    {c : Gal(L/K) → (L ⊗[K] A)ˣ} (hc : ∀ σ τ, c (σ * τ) = c σ * σ • c τ)
    {N : Submodule K (L ⊗[K] A)} (hN : ∀ x, x ∈ N ↔ ∀ σ, σ • x = x * c σ) :
    Function.Bijective (N.subtype.liftBaseChange L) := by
  have hone : c 1 = 1 := by simpa using hc 1 1
  have hact (σ : Gal(L/K)) (x : L ⊗[K] A) : toAlgAut (A := A) σ x = σ • x := rfl
  let ρ : Representation K Gal(L/K) (L ⊗[K] A) :=
    { toFun σ := LinearMap.mulRight K (↑(c σ)⁻¹ : L ⊗[K] A) ∘ₗ
        (toAlgAut (A := A) σ).toLinearMap
      map_one' := by
        ext x
        simp [hone]
      map_mul' σ τ := by
        refine LinearMap.ext fun x ↦ ?_
        have hcoe : (↑(σ • c τ)⁻¹ : L ⊗[K] A) = σ • (↑(c τ)⁻¹ : L ⊗[K] A) := by
          rw [← smul_inv']
          exact Units.coe_smul _ _
        have hinv : (↑(c (σ * τ))⁻¹ : L ⊗[K] A) =
            toAlgAut (A := A) σ (↑(c τ)⁻¹ : L ⊗[K] A) * (↑(c σ)⁻¹ : L ⊗[K] A) := by
          rw [hc, mul_inv_rev, Units.val_mul, hcoe, hact]
        simp [hinv, mul_assoc] }
  have hρ (σ : Gal(L/K)) (x : L ⊗[K] A) : ρ σ x = σ • x * (↑(c σ)⁻¹ : L ⊗[K] A) := by
    simp [ρ, hact]
  have hNρ : N = ρ.invariants := by
    ext x
    simp only [hN, Representation.mem_invariants, hρ, Units.mul_inv_eq_iff_eq_mul]
  rw [hNρ]
  exact GaloisDescent.liftBaseChange_invariants_bijective_of_isGaloisGroup fun σ a x ↦ by
    rw [hρ, hρ, smul_smulₛₗ, smul_mul_assoc, AlgEquiv.smul_def]

/-- **Hilbert 90 for the units of a scalar extension.** Let `L/K` be a finite Galois extension and
let `A` be a semilocal `K`-algebra, for instance a finite-dimensional one. Each `1`-cocycle `c` of
`Gal(L/K)` with values in `(L ⊗[K] A)ˣ` is a coboundary: there is a unit `u` with
`c σ = u⁻¹ * σ • u` for all `σ`. -/
theorem exists_eq_inv_mul_smul_of_units_cocycle [FiniteDimensional K L] [IsGalois K L]
    [IsSemilocalRing A] (c : Gal(L/K) → (L ⊗[K] A)ˣ)
    (hc : ∀ σ τ, c (σ * τ) = c σ * σ • c τ) :
    ∃ u : (L ⊗[K] A)ˣ, ∀ σ, c σ = u⁻¹ * σ • u := by
  let j : A →ₐ[K] L ⊗[K] A := Algebra.TensorProduct.includeRight
  -- `A` acts on `L ⊗[K] A` by left multiplication.
  let : Module A (L ⊗[K] A) := Module.compHom _ j.toRingHom
  have hsmul (a : A) (x : L ⊗[K] A) : a • x = j a * x := rfl
  have : IsScalarTower K A (L ⊗[K] A) := ⟨fun k a x ↦ by simp [hsmul]⟩
  have : SMulCommClass A L (L ⊗[K] A) := ⟨fun a l x ↦ by simp [hsmul]⟩
  -- The fixed points of the twisted action.
  let N : Submodule A (L ⊗[K] A) :=
    { carrier := {x | ∀ σ : Gal(L/K), σ • x = x * c σ}
      add_mem' hx hy σ := by rw [smul_add_tensor, hx, hy, add_mul]
      zero_mem' σ := (smul_zero σ).trans (zero_mul _).symm
      smul_mem' a x hx σ := by
        have ha : σ • j a = j a := by simp [j]
        have hmul : σ • (j a * x) = σ • j a * σ • x := smul_mul' _ _ _
        rw [hsmul, hmul, ha, hx σ, mul_assoc] }
  let b := Module.finBasis K L
  have : Nonempty (Fin (Module.finrank K L)) := Fin.pos_iff_nonempty.1 Module.finrank_pos
  obtain ⟨eN, heN⟩ := exists_linearEquiv_sum_smul b N.subtype (N.restrictScalars K).subtype
    (fun _ ↦ rfl) (bijective_liftBaseChange_of_mem_iff hc fun _ ↦ Iff.rfl)
  obtain ⟨eA, heA⟩ := exists_linearEquiv_sum_smul b (LinearMap.toSpanSingleton A (L ⊗[K] A) 1)
    j.toLinearMap (fun a ↦ by simp [hsmul]) (by
      have : j.toLinearMap.liftBaseChange L = LinearMap.id := by ext; simp [j]
      rw [this]
      exact Function.bijective_id)
  obtain ⟨φ⟩ := (eA.trans eN.symm).nonempty_linearEquiv_of_fun_linearEquiv_of_projective
  let u : L ⊗[K] A := φ 1
  have hφ (a : A) : (φ a : L ⊗[K] A) = j a * u := by
    rw [← hsmul, ← Submodule.coe_smul, ← map_smul, smul_eq_mul, mul_one]
  -- The right multiplication by `u` is bijective, because `φ` is.
  have hu : Function.Bijective (· * u) := by
    let ψ := eA.symm.trans ((LinearEquiv.piCongrRight fun _ ↦ φ).trans eN)
    have h : (· * u) = ψ := by
      refine funext fun x ↦ ?_
      obtain ⟨m, rfl⟩ := eA.surjective x
      simp only [ψ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      simp only [heN, heA, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearEquiv.piCongrRight_apply, Submodule.subtype_apply, hφ,
        LinearMap.toSpanSingleton_apply, hsmul, mul_one]
      exact smul_mul_assoc (b i) (j (m i)) u
    rw [h]
    exact ψ.bijective
  obtain ⟨v, hv⟩ := hu.2 1
  have hv' : u * v = 1 := hu.1 (by simpa [mul_assoc] using congrArg (u * ·) hv)
  refine ⟨⟨u, v, hv', hv⟩, fun σ ↦ eq_inv_mul_iff_mul_eq.2 (Units.ext ?_)⟩
  exact ((φ 1).property σ).symm

/-- **`H¹(Gal(L/K), (L ⊗[K] A)ˣ)` is trivial** for a finite Galois extension `L/K` and a semilocal
`K`-algebra `A`, for all topologies on the two groups. -/
instance subsingleton_nonabelianH1_units [FiniteDimensional K L] [IsGalois K L]
    [IsSemilocalRing A] [TopologicalSpace Gal(L/K)] [TopologicalSpace (L ⊗[K] A)ˣ] :
    Subsingleton (NonabelianH1 Gal(L/K) (L ⊗[K] A)ˣ) := by
  suffices h : ∀ f : NonabelianH1.Cocycle Gal(L/K) (L ⊗[K] A)ˣ, NonabelianH1.mk f = 1 from
    ⟨fun x y ↦ x.induction_on fun f ↦ y.induction_on fun f' ↦ by rw [h, h]⟩
  exact fun f ↦ NonabelianH1.mk_eq_one_iff.2 <|
    exists_eq_inv_mul_smul_of_units_cocycle f f.apply_mul

end TauCeti.ScalarAut
