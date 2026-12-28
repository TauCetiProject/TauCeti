/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.RingTheory.Invariant.Defs
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
public import TauCeti.RingTheory.Jacobson.Semilocal
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.Module.Projective.Reduction.Cancellation
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.Algebra.TensorProduct.Module
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.RepresentationTheory.GaloisDescent.Finite
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Hilbert 90 for the units of a scalar extension

Let `L/K` be a finite Galois extension of fields and let `A` be a semilocal `K`-algebra, which can
be noncommutative: for instance a finite-dimensional one. The group `Gal(L/K)` acts on `L ⊗[K] A`
through the first factor, and the nonabelian cohomology `H¹(Gal(L/K), (L ⊗[K] A)ˣ)` is trivial.

For `A` the algebra of `n × n` matrices over `K` this is Hilbert 90 for `GL n L`. For a central
simple algebra `A` it is the same statement for the inner form `Aˣ` of a general linear group.

A cocycle `c` twists the action of `Gal(L/K)` on `L ⊗[K] A` to `σ, x ↦ σ • x * (c σ)⁻¹`. This
action is semilinear, and it commutes with the left multiplication by `A`. By Galois descent its
fixed points are an `A`-module `N` with `L ⊗[K] N ≃ L ⊗[K] A`. So `N` and `A` have isomorphic
powers as `A`-modules, hence `N ≃ A`, and the image of `1` in `N` is a unit that splits `c`.

In the commutative case, let `L/K` be a finite Galois extension of fields and let `A` be a
commutative `K`-algebra with
finitely many maximal ideals. The group `Gal(L/K)` acts on `L ⊗[K] A` through the first factor, and

```text
H¹(Gal(L/K), (L ⊗[K] A)ˣ) = 0.
```

For `A = K` this is Noether's form of Hilbert's Theorem 90. For `A = ∏ᵢ Kᵢ`, a finite product of
finite separable field extensions of `K`, the group `(L ⊗[K] A)ˣ` is the group of `L`-points of
the torus `∏ᵢ Res_{Kᵢ/K} 𝔾ₘ`, and the usual proof combines Shapiro's lemma with Hilbert's
Theorem 90 for the factors of `L ⊗[K] Kᵢ`. The statement here needs no embedding of `Kᵢ` in `L`,
and `A` can be infinite-dimensional or nonreduced. It is the commutative case of
`TauCeti.ScalarAut.exists_eq_inv_mul_smul_of_units_cocycle`, where `A` is a semilocal algebra that
can be noncommutative.

The file also has two results on the action on `L ⊗[K] A` that Noether's splitting sums use:
independence of the automorphisms, and a criterion for units.

## Main results

* `TauCeti.ScalarAut.exists_eq_inv_mul_smul_of_units_cocycle`: each cocycle `c` of `Gal(L/K)` with
  values in `(L ⊗[K] A)ˣ` has the form `c σ = u⁻¹ * σ • u`, for `L/K` finite Galois and `A`
  semilocal.
* `TauCeti.ScalarAut.subsingleton_nonabelianH1_units`: the same for `TauCeti.NonabelianH1`.

* `TauCeti.ScalarAut.eq_zero_of_forall_sum_smul_eq_zero`: independence of the automorphisms of `L`
  with coefficients in `L ⊗[K] M`.
* `TauCeti.ScalarAut.isUnit_of_forall_dvd_smul`: an element of `L ⊗[K] A` that divides its
  conjugates and is not zero modulo any maximal ideal of `A` is a unit.
* `TauCeti.ScalarAut.isMulCoboundary₁_of_isMulCocycle₁`: each cocycle with values in
  `(L ⊗[K] A)ˣ` is a coboundary.
* `TauCeti.ScalarAut.subsingleton_H1_units`: the same in Mathlib's group cohomology.

For `A = K` the results on cocycles are Mathlib's
`groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units` and
`groupCohomology.H1ofAutOnUnitsUnique` (R. Brasca, A. Livingston). The independence result here
generalizes the independence of characters that Mathlib's proof uses.

## References

* J.-P. Serre, *Local Fields*, Chapter X, §1.
* J.-P. Serre, *Galois Cohomology*, Chapter III, §1.
* `Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90`.
-/

public section

open groupCohomology
open scoped TensorProduct

namespace TauCeti.ScalarAut

section Semilocal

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
  let := TauCeti.Algebra.TensorProduct.moduleRight
    (k := K) (A := L) (B := A) (M := L ⊗[K] A)
  have hsmul (a : A) (x : L ⊗[K] A) : a • x = j a * x := rfl
  have := TauCeti.Algebra.TensorProduct.moduleRightIsScalarTower
    (k := K) (A := L) (B := A) (M := L ⊗[K] A)
  have : SMulCommClass A L (L ⊗[K] A) := SMul.comp.smulCommClass j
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
  have hN : IsBaseChange L (N.restrictScalars K).subtype :=
    IsBaseChange.iff_liftBaseChange_bijective.mpr
      (bijective_liftBaseChange_of_mem_iff hc fun _ ↦ Iff.rfl)
  obtain ⟨eN, _⟩ := b.exists_linearEquiv_sum_smul N.subtype (N.restrictScalars K).subtype
    (fun _ ↦ rfl) hN.liftBaseChange_bijective
  have hA : IsBaseChange L j.toLinearMap := TensorProduct.isBaseChange K A L
  obtain ⟨eA, _⟩ := b.exists_linearEquiv_sum_smul (LinearMap.toSpanSingleton A (L ⊗[K] A) 1)
    j.toLinearMap (fun a ↦ by simp [hsmul]) hA.liftBaseChange_bijective
  obtain ⟨φ⟩ := (eA.trans eN.symm).nonempty_linearEquiv_of_fun_linearEquiv_of_projective
  let u : L ⊗[K] A := φ 1
  have hφ (a : A) : (φ a : L ⊗[K] A) = j a * u := by
    rw [← hsmul, ← Submodule.coe_smul, ← map_smul, smul_eq_mul, mul_one]
  -- Right multiplication identifies the two base changes via the equivalence on fixed points.
  have hcomp := IsBaseChange.comp_equiv (φ.restrictScalars K) _ hN
  have hu : IsUnit u := IsUnit.isUnit_iff_mulRight_bijective.mpr
    ((hA.bijective_iff_of_comp_eq (g := (N.restrictScalars K).subtype.comp
      (φ.restrictScalars K).toLinearMap) (LinearMap.mulRight L u) fun a ↦ (hφ a).symm).mpr hcomp)
  refine ⟨hu.unit, fun σ ↦ eq_inv_mul_iff_mul_eq.2 (Units.ext ?_)⟩
  rw [Units.val_mul, Units.coe_smul, IsUnit.unit_spec]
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

end Semilocal

attribute [local instance low] Units.mulDistribMulActionRight

section Independence

variable {K L M : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup M] [Module K M]

/-- **Independence of automorphisms with tensor coefficients.** If `∑ σ, σ c • r σ = 0` in
`L ⊗[K] M` for every `c : L`, then all coefficients `r σ` are zero. -/
theorem eq_zero_of_forall_sum_smul_eq_zero [Fintype Gal(L/K)] {r : Gal(L/K) → L ⊗[K] M}
    (h : ∀ c : L, ∑ σ, σ c • r σ = 0) : r = 0 := by
  let b := (Module.Free.chooseBasis K M).baseChange L
  have hli : LinearIndependent L (fun σ : Gal(L/K) ↦ (σ : L → L)) :=
    (linearIndependent_monoidHom L L).comp (fun σ : Gal(L/K) ↦ (σ : L →* L))
      fun _ _ h ↦ AlgEquiv.ext fun c ↦ DFunLike.congr_fun h c
  funext σ
  refine b.repr.injective (Finsupp.ext fun i ↦ ?_)
  suffices b.repr (r σ) i = 0 by simpa using this
  refine Fintype.linearIndependent_iff.1 hli (fun τ ↦ b.repr (r τ) i) (funext fun c ↦ ?_) σ
  have hc := congrArg (fun z ↦ b.repr z i) (h c)
  simpa [sum_apply, mul_comm] using hc

end Independence

variable {K L A : Type*} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]

/-- Let `K` be the fixed field of `Gal(L/K)`. If an element of `L ⊗[K] A` divides all its
conjugates and has a nonzero image in `L ⊗[K] (A ⧸ m)` for each maximal ideal `m` of `A`, then it
is a unit. -/
theorem isUnit_of_forall_dvd_smul [Algebra.IsInvariant K L Gal(L/K)] {x : L ⊗[K] A}
    (hdvd : ∀ σ : Gal(L/K), x ∣ σ • x)
    (hx : ∀ m : Ideal A, m.IsMaximal →
      Algebra.TensorProduct.map (AlgHom.id K L) (Ideal.Quotient.mkₐ K m) x ≠ 0) :
    IsUnit x := by
  -- The ideal of `x` is stable, so it is generated by its intersection `I` with `A`.
  have hW := Submodule.baseChange_comap_eq_of_forall_map_mem
    ((Ideal.span {x}).restrictScalars L) fun σ y hy ↦ by
      rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hy ⊢
      obtain ⟨z, rfl⟩ := hy
      rw [tensorProductMap_eq_smul]
      exact ((hdvd σ).mul_right (σ • z)).trans (smul_mul' σ x z).symm.dvd
  let I : Ideal A := (Ideal.span {x}).comap (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A)
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
    refine hx m hm ?_
    have hmem : x ∈ (Ideal.span {x}).restrictScalars L := Ideal.mem_span_singleton_self x
    rw [← hW] at hmem
    rw [AlgHom.coe_tensorProduct_map_id]
    refine LinearMap.mem_ker.1 (Submodule.baseChange_le_iff_le_comap.2 (fun a ha ↦ ?_) hmem)
    have haI : a ∈ I := by simpa [I, Ideal.mem_comap] using ha
    have ham : Ideal.Quotient.mk m a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hIm haI)
    simp [ham]
  have hone : (1 : A) ∈ I := hI ▸ Submodule.mem_top
  rw [Ideal.mem_comap, map_one, Ideal.mem_span_singleton] at hone
  exact isUnit_of_dvd_one hone

/-- **Hilbert 90 for the units of a scalar extension.** Let `L/K` be a finite Galois extension and
`A` a commutative `K`-algebra with finitely many maximal ideals. Every multiplicative `1`-cocycle
of `Gal(L/K)` with values in `(L ⊗[K] A)ˣ` is a coboundary. -/
theorem isMulCoboundary₁_of_isMulCocycle₁ [FiniteDimensional K L] [IsGalois K L]
    [Finite (MaximalSpectrum A)] {f : Gal(L/K) → (L ⊗[K] A)ˣ} (hf : IsMulCocycle₁ f) :
    IsMulCoboundary₁ f := by
  have : IsSemilocalRing A := (isSemilocalRing_iff_finite_maximalSpectrum A).2 inferInstance
  obtain ⟨u, hu⟩ := exists_eq_inv_mul_smul_of_units_cocycle f fun σ τ ↦ by rw [hf, mul_comm]
  exact ⟨u, fun σ ↦ by rw [hu, div_eq_inv_mul]⟩

/-- **`H¹(Gal(L/K), (L ⊗[K] A)ˣ) = 0`** for a finite Galois extension `L/K` and a commutative
`K`-algebra `A` with finitely many maximal ideals. -/
theorem subsingleton_H1_units (K L A : Type) [Field K] [Field L] [Algebra K L] [CommRing A]
    [Algebra K A] [FiniteDimensional K L] [IsGalois K L] [Finite (MaximalSpectrum A)] :
    Subsingleton (H1 (Rep.ofMulDistribMulAction Gal(L/K) (L ⊗[K] A)ˣ)) := by
  refine subsingleton_of_forall_eq 0 fun z ↦ H1_induction_on z fun x ↦ (H1π_eq_zero_iff _).2 ?_
  exact (coboundariesOfIsMulCoboundary₁ (isMulCoboundary₁_of_isMulCocycle₁
    (isMulCocycle₁_of_mem_cocycles₁ _ x.property))).property

end TauCeti.ScalarAut
