/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.PointLimit
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
import TauCeti.Algebra.MonoidAlgebra.Adjoin
import TauCeti.Geometry.Convex.Cone.Alternative
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The Hilbert–Mumford criterion for stable closed subschemes

Let an affine group `G` act on an affine scheme `X`, both of finite type over an algebraically
closed field `k`. Let `Z` be a stable closed subscheme of `X`, and let `x` be a rational point of
`X`. If the closure of the orbit of `x` meets `Z`, then there is a cocharacter `λ` of `G` such that
`λ(t)` moves `x` into `Z` as `t → 0`. This is the theorem of Hilbert, Mumford and Kempf. The
converse is clear, because the limit is in the closure of the orbit.

Here the group `G` is not assumed to be reductive. The input is a homomorphism `D(X) → G` from a
torus for which `G` has a Cartan decomposition over each valuation ring that contains `k`. The
cocharacter that the theorem gives is a conjugate of a cocharacter of this torus.

The scheme `X` is `Spec A`, the action is a comodule algebra structure on `A`, and `Z` is the zero
locus of a stable ideal `J`. The closure of the orbit of `x` is the zero locus of the kernel of the
orbit map `A → H`. So the closure meets `Z` exactly when `J` and this kernel generate a proper
ideal.

## Outline of the proof

* A point of `Z` in the closure of the orbit is the specialization of a point `x · g` of the orbit,
  with `g ∈ G(K)`, along a valuation ring `V` of `K`. The valuation can have any rank.
* Let `g = a d b` be the Cartan decomposition. Because `Z` is stable, `x · a d` has a specialization
  in `Z` also. Let `χ` be a weight of a function that does not vanish at the reduction of `x · a`.
  Then `χ(d)` is in `V`, and it is in the maximal ideal if the function vanishes on `Z`.
* By the Nullstellensatz, there is a rational point `a₀` of `G` such that each function that
  vanishes at the reduction of `a` vanishes at `a₀`. So the condition on the weights is true for `x
  · a₀`.
* The weights that occur are in a finitely generated monoid. By Tucker's theorem of the alternative
  there is an integral cocharacter that has the same signs on this monoid as `χ ↦ -log |χ(d)|`.

## Main results

* `TauCeti.ComoduleAlgebra.exists_valuationSubring_pointAct`: specializations in the closure of an
  orbit come from valuation rings and points of `G`.
* `TauCeti.ComoduleAlgebra.exists_isCocharacterLimit_iff_sup_ker_ne_top`: the Hilbert–Mumford
  criterion.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 2, §1.
* G. R. Kempf, *Instability in invariant theory*, Annals of Mathematics 108 (1978), 299–316,
  Theorem 1.4.
-/

public section

open TauCeti.Cocharacter WithConv
open scoped TensorProduct

universe u v w x

namespace TauCeti.ComoduleAlgebra

section Bialgebra

variable {k : Type u} {H : Type v} {A : Type w} [Field k] [CommRing H] [Bialgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]

/-- **Specializations in the closure of an orbit.** Let the closed subscheme `V(J)` meet the closure
of the orbit of the rational point `x`. Then there are a valuation ring `V` with fraction field `K`
and a point `g` of `G` with values in `K` such that `x · g` extends to a point `p` with values in
`V`, and the reduction of `p` is in `V(J)`. -/
theorem exists_valuationSubring_pointAct (x : A →ₐ[k] k) {J : Ideal A}
    (hJ : J ⊔ RingHom.ker (orbitAlgHom H x : A →+* H) ≠ ⊤) :
    ∃ (K : Type v) (_ : Field K) (_ : Algebra k K) (V : ValuationSubring K) (_ : Algebra k V)
      (_ : IsScalarTower k V K) (g : WithConv (H →ₐ[k] K)) (p : A →ₐ[k] V),
      (IsScalarTower.toAlgHom k V K).comp p = ((Algebra.ofId k K).comp x).pointAct g ∧
        ∀ a ∈ J, p a ∈ IsLocalRing.maximalIdeal V := by
  obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ hJ
  have := hP.isPrime
  -- A component of the closure of the orbit that contains the point `P` comes from a prime of `H`.
  obtain ⟨P₀, hP₀, hP₀P⟩ := Ideal.exists_minimalPrimes_le (le_sup_right.trans hJP)
  obtain ⟨q, hq, -, hqP⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes (I := ⊥)
    (orbitAlgHom H x : A →+* H) P₀ hP₀
  let g : H →ₐ[k] q.ResidueField := IsScalarTower.toAlgHom k H q.ResidueField
  let φ : A →ₐ[k] q.ResidueField := g.comp (orbitAlgHom H x)
  have hφ : RingHom.ker (φ : A →+* q.ResidueField) ≤ P := by
    refine le_trans (fun a ha ↦ ?_) hP₀P
    rw [← hqP, Ideal.mem_comap, ← Ideal.ker_algebraMap_residueField q]
    -- The kernel of `φ` is the preimage of the kernel of `H → κ(q)`.
    exact ha
  obtain ⟨V, hV, hVP⟩ :=
    RingHom.exists_valuationSubring_mem_and_mem_nonunits_iff (φ : A →+* q.ResidueField) P hφ
  let p : A →+* V := (φ : A →+* q.ResidueField).codRestrict V hV
  let : Algebra k V := (p.comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k V q.ResidueField := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  refine ⟨q.ResidueField, inferInstance, inferInstance, V, inferInstance, inferInstance, toConv g,
    { p with commutes' := fun _ ↦ rfl }, ?_, fun a ha ↦ ?_⟩
  · -- Both sides are `φ`: the point `p` is `φ` with values restricted to `V`.
    rw [← comp_orbitAlgHom]
    rfl
  · exact ValuationSubring.coe_mem_nonunits_iff.mp ((hVP a).mpr (hJP (Ideal.mem_sup_left ha)))

/-- Restriction to a subgroup preserves the stable ideals. -/
private theorem weightProj_mem_of_coact_mem {X : Type*} [CommGroup X]
    {π : H →ₐc[k] MonoidAlgebra k X} {J : Ideal A}
    (hJ : ∀ a ∈ J, Comodule.coact (R := k) (C := H) a ∈
      J.map (S := A ⊗[k] H) (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H))
    (χ : X) {a : A} (ha : a ∈ J) :
    letI := Corestrict (A := A) π
    Comodule.weightProj k X A χ a ∈ J := by
  let := Corestrict (A := A) π
  refine Comodule.weightProj_mem_subcomodule (idealSubcomodule (R := k) J fun e he ↦ ?_) χ ha
  rw [corestrict_coact_apply]
  let f : A ⊗[k] H →+* A ⊗[k] MonoidAlgebra k X :=
    Algebra.TensorProduct.map (AlgHom.id k A) π.toAlgHom
  have hf : f.comp ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H) : A →+* A ⊗[k] H) =
      ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] MonoidAlgebra k X) : A →+* _) :=
    RingHom.ext fun b ↦ by simp [f]
  have h := Ideal.mem_map_of_mem f (hJ e he)
  rwa [Ideal.map_map, hf] at h

end Bialgebra

variable {k : Type u} {H : Type v} {A : Type w} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]
  {X : Type x} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X}

/-- The part of the criterion that uses valuations: after a translation by a rational point, a
homomorphism `f` to an ordered group is nonnegative on the weights of the functions that do not
vanish at `x`, and positive on the weights of those in `J`. -/
private theorem exists_addMonoidHom_forall_weightProj [IsAlgClosed k] [Algebra.FiniteType k H]
    (hπ : π.HasCartanDecomposition) {J : Ideal A}
    (hJs : ∀ a ∈ J, Comodule.coact (R := k) (C := H) a ∈
      J.map (S := A ⊗[k] H) (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H))
    (x : A →ₐ[k] k) (hJ : J ⊔ RingHom.ker (orbitAlgHom H x : A →+* H) ≠ ⊤) :
    letI := Corestrict (A := A) π
    ∃ (g : H →ₐ[k] k) (G : Type v) (_ : AddCommGroup G) (_ : PartialOrder G)
      (_ : IsOrderedAddMonoid G) (f : Additive X →+ G),
      ∀ a χ, g (orbitAlgHom H x (Comodule.weightProj k X A χ a)) ≠ 0 →
        0 ≤ f (.ofMul χ) ∧ (a ∈ J → 0 < f (.ofMul χ)) := by
  let := Corestrict (A := A) π
  obtain ⟨K, _, _, V, _, _, g, p, hp, hpJ⟩ := exists_valuationSubring_pointAct x hJ
  obtain ⟨a, b, d, rfl⟩ := BialgHom.hasCartanDecomposition_iff.mp hπ K V g
  let i := IsScalarTower.toAlgHom k V K
  -- `r = x · a` and `p' = x · a d` are points with values in `V`.
  let r : A →ₐ[k] V := ((Algebra.ofId k V).comp x).pointAct a
  let p' : A →ₐ[k] V := p.pointAct b⁻¹
  have hp' : i.comp p' = (i.comp r).pointAct (BialgHom.mapDomain π d) := by
    rw [AlgHom.comp_pointAct, hp, ← AlgHom.pointAct_mul, map_inv, mul_inv_cancel_right,
      AlgHom.pointAct_mul, AlgHom.comp_pointAct, ← AlgHom.comp_assoc, Algebra.comp_ofId]
  let δ : X →* Kˣ := DiagonalizableGroup.pointsMulEquiv d
  have hr (χ : X) (e : A) : (p' (Comodule.weightProj k X A χ e) : K) =
      r (Comodule.weightProj k X A χ e) * δ χ := by
    have h := DFunLike.congr_fun hp' (Comodule.weightProj k X A χ e)
    rw [← pointAct_corestrict, AlgHom.pointAct_apply_of_mem_weightSpace
      (Comodule.weightProj_mem_weightSpace (R := k) χ e)] at h
    simpa [δ, i] using h
  -- By the Nullstellensatz, a rational point `a₀` vanishes where the reduction of `a` vanishes.
  obtain ⟨a₀, ha₀, -⟩ := exists_algHom_apply_ne_zero_of_notMem_radical (k := k) (K := k)
    ((IsLocalRing.maximalIdeal V).comap a.ofConv) (x := (1 : H))
      (by rw [Ideal.IsPrime.radical inferInstance]; exact Ideal.one_notMem _)
  have hunit (e : A) (he : a₀ (orbitAlgHom H x e) ≠ 0) : IsUnit (r e) := by
    rw [show r e = a.ofConv (orbitAlgHom H x e) from
      (DFunLike.congr_fun (comp_orbitAlgHom a.ofConv x) e).symm]
    exact by_contra fun h ↦ he (ha₀ ((IsLocalRing.mem_maximalIdeal _).mpr h))
  let f : X →* V.ValueGroupˣ := ((Units.map V.valuation.toMonoidHom).comp δ)⁻¹
  refine ⟨a₀, Additive V.ValueGroupˣ, inferInstance, inferInstance,
    inferInstance, f.toAdditive, fun e χ hχ ↦ ?_⟩
  obtain ⟨u, hu⟩ := hunit _ hχ
  -- The value `χ(d)` is the quotient of the value at `x · a d` by the unit value at `x · a`.
  have hδ : (δ χ : K) = (↑u⁻¹ * p' (Comodule.weightProj k X A χ e) : V) := by
    have hu' : ((↑u⁻¹ : V) : K) * (r (Comodule.weightProj k X A χ e) : K) = 1 := by
      rw [← hu, ← MulMemClass.coe_mul, Units.inv_mul, OneMemClass.coe_one]
    rw [MulMemClass.coe_mul, hr, ← mul_assoc, hu', one_mul]
  have hf : ((f χ)⁻¹ : V.ValueGroupˣ) = V.valuation (δ χ) := by simp [f]
  have h₀ : 1 ≤ f χ := by
    rw [← inv_le_one, ← Units.val_le_val, hf, Units.val_one, hδ]
    exact V.valuation_le_one _
  refine ⟨h₀, fun he ↦ ?_⟩
  have h₁ : 1 < f χ := by
    rw [← inv_lt_one, ← Units.val_lt_val, hf, Units.val_one, hδ,
      ← ValuationSubring.mem_nonunits_iff, ValuationSubring.coe_mem_nonunits_iff]
    exact Ideal.mul_mem_left _ _
      (p.pointAct_mem_of_coact_mem (hJs _ (weightProj_mem_of_coact_mem hJs χ he)) _ hpJ)
  -- The order on `Additive V.ValueGroupˣ` is the order on `V.ValueGroupˣ`.
  exact h₁

variable [IsAlgClosed k] [Algebra.FiniteType k H] [Algebra.FiniteType k A]
  [Module.Free ℤ (Additive X)]

/-- **The Hilbert–Mumford criterion.** Let `G = Spec H` act on `Spec A`, both of finite type over an
algebraically closed field, and let the torus `D(X) → G` have a Cartan decomposition. Let `J` be a
stable ideal of `A` and let `x` be a rational point. The closure of the orbit of `x` meets the
stable closed subscheme `V(J)` if and only if the limit of `x` along a conjugate of a cocharacter of
the torus exists and lies in `V(J)`. -/
theorem exists_isCocharacterLimit_iff_sup_ker_ne_top (hπ : π.HasCartanDecomposition) {J : Ideal A}
    (hJs : ∀ a ∈ J, Comodule.coact (R := k) (C := H) a ∈
      J.map (S := A ⊗[k] H) (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H))
    (x : A →ₐ[k] k) :
    (∃ (ψ : X →* Multiplicative ℤ) (g : WithConv (H →ₐ[k] k)) (y : A →ₐ[k] k),
      IsCocharacterLimit ((π.cocharacter ψ).conjCocharacter g) x y ∧
        J ≤ RingHom.ker (y : A →+* k)) ↔
      J ⊔ RingHom.ker (orbitAlgHom H x : A →+* H) ≠ ⊤ := by
  refine ⟨fun ⟨ψ, g, y, hy, hJy⟩ h ↦ ?_, fun hJ ↦ ?_⟩
  · exact RingHom.ker_ne_top (y : A →+* k) (top_le_iff.mp (h ▸ sup_le hJy hy.ker_orbitAlgHom_le))
  let := Corestrict (A := A) π
  obtain ⟨a₀, G, _, _, _, f, hf⟩ := exists_addMonoidHom_forall_weightProj hπ hJs x hJ
  let x₀ : A →ₐ[k] k := a₀.comp (orbitAlgHom H x)
  -- The weights that occur are in a finitely generated monoid.
  obtain ⟨s, hs, hsω⟩ := MonoidAlgebra.exists_finset_forall_support_subset_closure
    (orbitAlgHom (MonoidAlgebra k X) x₀)
  obtain ⟨m, hm⟩ := exists_addMonoidHom_int_forall_mem_closure f
    (S := Additive.toMul ⁻¹' (s : Set X)) s.finite_toSet fun χ hχ ↦ by
      obtain ⟨e, he⟩ := hs χ.toMul hχ
      rw [Finsupp.mem_support_iff, coeff_orbitAlgHom] at he
      exact (hf e χ.toMul he).1
  obtain ⟨y, hy, hyJ⟩ := exists_isCocharacterLimit_cocharacter (π := π) (x := x₀) (J := J)
    (ψ := AddMonoidHom.toMultiplicativeRight m) fun a χ h ↦ by
      have hχ : .ofMul χ ∈ AddSubmonoid.closure (Additive.toMul ⁻¹' (s : Set X)) := by
        rw [← Submonoid.toAddSubmonoid_closure]
        have hχ' : χ ∈ (orbitAlgHom (MonoidAlgebra k X) x₀ a).coeff.support := by simpa using h
        exact hsω a hχ'
      exact ⟨(hm _ hχ).1, fun ha ↦ (hm _ hχ).2 ((hf a χ h).2 ha)⟩
  have hx₀ : x.pointAct (AlgHom.mapValue (Algebra.ofId k k) (toConv a₀)) = x₀ := by
    have h := comp_orbitAlgHom a₀ x
    simpa using h.symm
  exact ⟨_, toConv a₀, _, .conjCocharacter (hx₀.symm ▸ hy), fun e he ↦
    y.pointAct_mem_of_coact_mem (I := ⊥) (hJs e he) _ fun b hb ↦ hyJ b hb⟩

end TauCeti.ComoduleAlgebra
