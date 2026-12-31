/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FiniteBesselFunction
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Pi
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Data.Matrix.Basic

/-!
# Bessel subgroups and finite Bessel functions over a product of rings

Let `e : R ≃+* ∀ i, S i` be a ring isomorphism of commutative rings with involution whose
components commute with `star`, `T` a middle block over `R` and `T' i` its image over `S i`. The
block `T` need not be invertible. Under the decomposition `Matrix.unitaryGroupOf.piEquiv` of the
unitary group of the split form of `T`, the congruence subgroups, the Bessel unipotent group and,
for a finite index type, the finite Bessel function over `R` are the products of those over the
rings `S i`.

## Main results

* `TauCeti.mem_besselCongruenceSubgroup_iff_forall_piEquiv`: `x ∈ K(g)` exactly when each component
  of `x` lies in `K(gᵢ)`, for subrings `𝒪` and `𝒪' i` with `r ∈ 𝒪` exactly when every component of
  `r` lies in `𝒪' i`.
* `TauCeti.mem_besselU_iff_forall_piEquiv`: the same for the Bessel unipotent group.
* `TauCeti.mem_partialUnitriangularSubgroup_iff_forall_piEquiv`: the same for the partial
  unitriangular subgroups (in particular `besselS`).
* `TauCeti.finiteBesselFunction_eq_prod_piEquiv`: if the character `ψ` of `R` is the product of
  characters of the `S i`, each trivial on `𝒪' i`, then the finite Bessel function over `R` is the
  product of those over the `S i`.

## Provenance

Adapted from `mem_unitaryLevel_iff_toFibers`, `mem_besselU_iff_toFibers` and
`extendedBesselChar_eq_prod_toFibers` in `src/New/Spanning/Frames/FixedLines.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There
the rings are completions of a number field at finite sets of places; here they are arbitrary.
-/

public section

open Matrix

namespace TauCeti

variable {ι R : Type*} [CommRing R] [StarRing R] {S : ι → Type*} [∀ i, CommRing (S i)]
  [∀ i, StarRing (S i)] {e : R ≃+* ∀ i, S i} {ϱ : ℕ}

omit [StarRing R] [∀ i, StarRing (S i)] in
/-- If the components of the middle block `T` are the `T' i`, then the components of the split form
of `T` are the split forms of the `T' i`. -/
theorem map_splitGram_pi {μ : Type*} {T : Matrix μ μ R} {T' : ∀ i, Matrix μ μ (S i)}
    (hT : ∀ i, T.map (fun r ↦ e r i) = T' i) (i : ι) :
    (splitGram ϱ T).map (fun r ↦ e r i) = splitGram ϱ (T' i) := by
  simpa [Function.comp_def, hT] using map_splitGram ((Pi.evalRingHom S i).comp e.toRingHom) ϱ T

omit [StarRing R] [∀ i, StarRing (S i)] in
/-- The components of the entries of the identity matrix are the entries of the identity matrix. -/
private theorem apply_one_apply {n : Type*} [DecidableEq n] (a b : n) (i : ι) :
    e ((1 : Matrix n n R) a b) i = (1 : Matrix n n (S i)) a b :=
  congrFun₂ (Matrix.map_one (fun r ↦ e r i) (by simp) (by simp)) a b

omit [StarRing R] [∀ i, StarRing (S i)] in
/-- If the components of a unit are the units `g' i`, the components of its inverse are their
inverses. -/
private theorem apply_units_inv {g : Rˣ} {g' : ∀ i, (S i)ˣ} (hg : ∀ i, e (g : R) i = g' i)
    (i : ι) : e ((g⁻¹ : Rˣ) : R) i = (((g' i)⁻¹ : (S i)ˣ) : S i) :=
  Units.eq_inv_of_mul_eq_one_left <| by
    rw [← hg, ← Pi.mul_apply, ← map_mul, Units.mul_inv, map_one, Pi.one_apply]

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}
  {T' : ∀ i, Matrix (κ ⊕ Unit) (κ ⊕ Unit) (S i)} (he : ∀ r i, e (star r) i = star (e r i))
  (hT : ∀ i, T.map (fun r ↦ e r i) = T' i)

/-- **Congruence subgroups over a product of rings.** Let `𝒪` consist of the elements of `R` all of
whose components lie in the subrings `𝒪' i`, and let `g' i` be the components of the unit `g`. Then
`x ∈ K(g)` over `𝒪` exactly when each component of `x` lies in `K(g' i)` over `𝒪' i`. -/
theorem mem_besselCongruenceSubgroup_iff_forall_piEquiv {𝒪 : Subring R} {𝒪' : ∀ i, Subring (S i)}
    (h𝒪 : ∀ r, r ∈ 𝒪 ↔ ∀ i, e r i ∈ 𝒪' i) {g : Rˣ} {g' : ∀ i, (S i)ˣ}
    (hg : ∀ i, e (g : R) i = g' i) (x : unitaryGroupOf (splitGram ϱ T)) :
    x ∈ besselCongruenceSubgroup ϱ T 𝒪 g ↔
      ∀ i, unitaryGroupOf.piEquiv e he (map_splitGram_pi hT) x i ∈
        besselCongruenceSubgroup ϱ (T' i) (𝒪' i) (g' i) := by
  have h_inv (i : ι) : (unitaryGroupOf.piEquiv e he (map_splitGram_pi hT) x i)⁻¹ =
      unitaryGroupOf.piEquiv e he (map_splitGram_pi hT) x⁻¹ i := by
    rw [map_inv, Pi.inv_apply]
  simp only [mem_besselCongruenceSubgroup, mem_subringCongruenceSubgroup, ← Subgroup.coe_inv,
    h_inv, Subring.mem_matrix, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    unitaryGroupOf.coe_piEquiv_apply, h𝒪, map_mul, map_sub, Pi.mul_apply, Pi.sub_apply,
    apply_one_apply, apply_units_inv hg]
  exact ⟨fun h i ↦ ⟨fun a b ↦ h.1 a b i, fun a b ↦ h.2.1 a b i, fun a b ↦ h.2.2 a b i⟩,
    fun h ↦ ⟨fun a b i ↦ (h i).1 a b, fun a b i ↦ (h i).2.1 a b, fun a b i ↦ (h i).2.2 a b⟩⟩

/-- **The Bessel unipotent group over a product of rings.** An isometry lies in the Bessel unipotent
group over `R` exactly when each of its components lies in the one over `S i`. -/
theorem mem_besselU_iff_forall_piEquiv (x : unitaryGroupOf (splitGram ϱ T)) :
    x ∈ besselU ϱ T ↔
      ∀ i, unitaryGroupOf.piEquiv e he (map_splitGram_pi hT) x i ∈ besselU ϱ (T' i) := by
  simp only [mem_besselU_iff_forall_le, unitaryGroupOf.coe_piEquiv_apply,
    ← apply_one_apply (e := e)]
  exact ⟨fun h i a b hab ↦ by rw [h a b hab],
    fun h a b hab ↦ e.injective (funext fun i ↦ h i a b hab)⟩

/-- **The partial unitriangular subgroups over a product of rings.** An isometry lies in
`partialUnitriangularSubgroup ϱ T l` (in particular, for `l = ϱ + 1`, in `besselS ϱ T`) over `R`
exactly when each of its components lies in the one over `S i`. -/
theorem mem_partialUnitriangularSubgroup_iff_forall_piEquiv {l : ℕ}
    (x : unitaryGroupOf (splitGram ϱ T)) :
    x ∈ partialUnitriangularSubgroup ϱ T l ↔
      ∀ i, unitaryGroupOf.piEquiv e he (map_splitGram_pi hT) x i ∈
        partialUnitriangularSubgroup ϱ (T' i) l := by
  simp only [mem_partialUnitriangularSubgroup, unitaryGroupOf.coe_piEquiv_apply,
    ← apply_one_apply (e := e)]
  exact ⟨fun h i a b hab hb ↦ by rw [h a b hab hb],
    fun h a b hab hb ↦ e.injective (funext fun i ↦ h i a b hab hb)⟩

/-- The simple-root sum of a component is the component of the simple-root sum. -/
theorem besselSimpleRootSum_piEquiv (x : unitaryGroupOf (splitGram ϱ T)) (i : ι) :
    besselSimpleRootSum (unitaryGroupOf.piEquiv e he (map_splitGram_pi hT) x i) =
      e (besselSimpleRootSum x) i := by
  refine besselSimpleRootSum_eq_of_coe_eq_map (f := (Pi.evalRingHom S i).comp e.toRingHom) ?_
  ext a b
  simp

/-- **The finite Bessel function over a product of rings.** Let the character `ψ` of `R` be the
product of characters `ψ' i` of the finitely many rings `S i`, each trivial on `𝒪' i`, where `𝒪`
consists of the elements all of whose components lie in the `𝒪' i`. Then the finite Bessel function
of level `g` over `R` is the product of those of level `g' i` over the `S i`, at the components. -/
theorem finiteBesselFunction_eq_prod_piEquiv [Fintype ι] {𝒪 : Subring R}
    {𝒪' : ∀ i, Subring (S i)} (h𝒪 : ∀ r, r ∈ 𝒪 ↔ ∀ i, e r i ∈ 𝒪' i) {g : Rˣ} {g' : ∀ i, (S i)ˣ}
    (hg : ∀ i, e (g : R) i = g' i) {ψ : AddChar R Circle}
    {ψ' : ∀ i, AddChar (S i) Circle} (hψ : ∀ r, ψ r = ∏ i, ψ' i (e r i))
    (hψ' : ∀ i, ∀ y ∈ 𝒪' i, ψ' i y = 1) (x : unitaryGroupOf (splitGram ϱ T)) :
    finiteBesselFunction ϱ T ψ 𝒪 g x =
      ∏ i, finiteBesselFunction ϱ (T' i) (ψ' i) (𝒪' i) (g' i)
        (unitaryGroupOf.piEquiv e he (map_splitGram_pi hT) x i) := by
  let E := unitaryGroupOf.piEquiv e he (map_splitGram_pi (ϱ := ϱ) hT)
  have hK (u : unitaryGroupOf (splitGram ϱ T)) : u⁻¹ * x ∈ besselCongruenceSubgroup ϱ T 𝒪 g ↔
      ∀ i, (E u i)⁻¹ * E x i ∈ besselCongruenceSubgroup ϱ (T' i) (𝒪' i) (g' i) := by
    simpa only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply] using
      mem_besselCongruenceSubgroup_iff_forall_piEquiv he hT h𝒪 hg (u⁻¹ * x)
  by_cases hx : ∃ u ∈ besselU ϱ T, u⁻¹ * x ∈ besselCongruenceSubgroup ϱ T 𝒪 g
  · -- On `U K(g)` both sides are values of the character, which is a product.
    obtain ⟨u, hu, hux⟩ := hx
    have hψ𝒪 (r : R) (hr : r ∈ 𝒪) : ψ r = 1 := by
      rw [hψ]
      exact Finset.prod_eq_one fun i _ ↦ hψ' i _ ((h𝒪 r).1 hr i)
    rw [finiteBesselFunction_eq hψ𝒪 hu hux, hψ, Circle.coe_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [finiteBesselFunction_eq (hψ' i) ((mem_besselU_iff_forall_piEquiv he hT u).1 hu i)
      ((hK u).1 hux i), besselSimpleRootSum_piEquiv he hT, map_mul, Pi.mul_apply,
      apply_units_inv hg]
  · -- Off `U K(g)` some factor vanishes: otherwise the points of the factors would glue.
    rw [finiteBesselFunction_eq_zero hx, eq_comm, Finset.prod_eq_zero_iff]
    by_contra! hne
    choose u hu hux using fun i ↦
      exists_mem_besselU_of_finiteBesselFunction_ne_zero (hne i (Finset.mem_univ i))
    refine hx ⟨E.symm u, (mem_besselU_iff_forall_piEquiv he hT _).2 fun i ↦ ?_,
      (hK _).2 fun i ↦ ?_⟩
    · rw [MulEquiv.apply_symm_apply]
      exact hu i
    · rw [MulEquiv.apply_symm_apply]
      exact hux i

end TauCeti
