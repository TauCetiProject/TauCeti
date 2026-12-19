/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.LinearAlgebra.BilinearForm.OrderedForm
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization
import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.LinearAlgebra.Basis.Diagonal
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Kernel integral lattices for ordered bilinear forms

Given a finite linearly ordered sequence `v : ι → N` of vectors in a `ℤ`-module `N` equipped
with an alternating bilinear form `ω`, the ordered form `ω.orderedForm v` restricts to a
symmetric integral bilinear form on `ker V`, where `V = Fintype.linearCombination ℤ v`. Its
rationalization `ω.orderedFormLattice hω v` is an integral lattice in `ℚ ⊗[ℤ] ker V`.

This file characterizes the ambient rational form, carrier, and carrier equivalence of
`ω.orderedFormLattice hω v` and shows that its `ℤ`-rank equals that of `ker V`. Combining this
equality with `Fintype.finrank_ker_linearCombination_of_span_baseChange` in
`TauCeti.LinearAlgebra.Finsupp.LinearCombination.Ker` gives rank `#ι - 2` when `N` has rank two
and the image of `v` spans `ℚ ⊗[ℤ] N` over `ℚ`.

Order-compatible index equivalences and cyclic rotations (`finRotate`) induce lattice isometries.
The lattice is even whenever `N` has rank two, `ω` takes an odd value on a basis pair, and no
`v i` is divisible by `2`.

## Main definitions

* `LinearMap.BilinForm.orderedFormLattice`: the integral lattice on `ker V` equipped with the
  restricted ordered form.
* `LinearMap.BilinForm.orderedFormLatticeCarrierEquiv`: the canonical identification of `ker V`
  with the carrier of `orderedFormLattice`.
* `LinearMap.BilinForm.orderedFormLatticeIsometryOfEquiv` and
  `LinearMap.BilinForm.orderedFormLatticeIsometryOfFinRotate`: lattice isometries induced by
  order-compatible index equivalences and cyclic rotations.

## Main results

* `LinearMap.BilinForm.orderedFormLattice_form`, `LinearMap.BilinForm.orderedFormLattice_carrier`,
  and `LinearMap.BilinForm.mem_orderedFormLattice_carrier_iff`: ambient rational form and carrier
  characterization of `orderedFormLattice`.
* `LinearMap.BilinForm.finrank_orderedFormLattice`: `ℤ`-rank of `orderedFormLattice`.
* `LinearMap.BilinForm.even_orderedForm_self_of_mem_ker` and
  `LinearMap.BilinForm.isEven_orderedFormLattice`: evenness of `orderedFormLattice` in rank two
  for non-2-divisible rays.

## References

* Y. Mizuno, *q-Painlevé equations on cluster Poisson varieties via toric geometry*, Selecta Math.
  (N.S.) 30 (2024), article 19, Proposition 3.8.
-/

public section

open Matrix Module TensorProduct TauCeti.IntegralLattice

namespace LinearMap.BilinForm

variable {N : Type*} [AddCommGroup N] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The integral lattice on `ker (Fintype.linearCombination ℤ v)` equipped with the restricted
ordered form, living in `ℚ ⊗[ℤ] ker V`. -/
noncomputable def orderedFormLattice (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt)
    (v : ι → N) :
    TauCeti.IntegralLattice (ℚ ⊗[ℤ] LinearMap.ker (Fintype.linearCombination ℤ v)) :=
  ofIntegralForm ((ω.orderedForm v).restrict (LinearMap.ker (Fintype.linearCombination ℤ v)))
    (isSymm_orderedForm_restrict_ker hω v)

/-- The ambient rational form of `orderedFormLattice` is the base change to `ℚ` of the
restricted ordered form. -/
@[simp]
theorem orderedFormLattice_form (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : ι → N) :
    (ω.orderedFormLattice hω v).form =
      ((ω.orderedForm v).restrict (LinearMap.ker (Fintype.linearCombination ℤ v))).baseChange ℚ :=
  ofIntegralForm_form _ _

/-- The carrier of `orderedFormLattice` is the range of the unit pure tensor map. -/
-- Leave membership normalization to the simp lemma `mem_orderedFormLattice_carrier_iff`.
theorem orderedFormLattice_carrier (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : ι → N) :
    (ω.orderedFormLattice hω v).carrier =
      LinearMap.range (TensorProduct.mk ℤ ℚ (LinearMap.ker (Fintype.linearCombination ℤ v)) 1) :=
  ofIntegralForm_carrier _ _

/-- The carrier of `orderedFormLattice` consists exactly of the unit pure tensors of `ker V`. -/
@[simp]
theorem mem_orderedFormLattice_carrier_iff (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt)
    (v : ι → N) (x : ℚ ⊗[ℤ] LinearMap.ker (Fintype.linearCombination ℤ v)) :
    x ∈ (ω.orderedFormLattice hω v).carrier ↔
      ∃ m : LinearMap.ker (Fintype.linearCombination ℤ v), 1 ⊗ₜ[ℤ] m = x :=
  mem_ofIntegralForm_carrier_iff _ _ x

/-- Canonical `ℤ`-linear equivalence identifying `ker V` with the carrier of
`orderedFormLattice`. -/
noncomputable def orderedFormLatticeCarrierEquiv (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt)
    (v : ι → N) :
    LinearMap.ker (Fintype.linearCombination ℤ v) ≃ₗ[ℤ] ω.orderedFormLattice hω v :=
  ofIntegralForm.carrierEquiv _ _

@[simp]
theorem coe_orderedFormLatticeCarrierEquiv_apply (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt)
    (v : ι → N) (x : LinearMap.ker (Fintype.linearCombination ℤ v)) :
    (ω.orderedFormLatticeCarrierEquiv hω v x :
        ℚ ⊗[ℤ] LinearMap.ker (Fintype.linearCombination ℤ v)) =
      1 ⊗ₜ[ℤ] x :=
  ofIntegralForm.coe_carrierEquiv_apply _ _ x

/-- The inverse carrier equivalence recovers a kernel vector from its unit pure tensor. -/
@[simp]
theorem orderedFormLatticeCarrierEquiv_symm_tmul (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt)
    (v : ι → N) (x : LinearMap.ker (Fintype.linearCombination ℤ v))
    (h : (1 : ℚ) ⊗ₜ[ℤ] x ∈ (ω.orderedFormLattice hω v).carrier) :
    (ω.orderedFormLatticeCarrierEquiv hω v).symm ⟨1 ⊗ₜ[ℤ] x, h⟩ = x :=
  ofIntegralForm.carrierEquiv_symm_tmul _ _ x h

@[simp]
theorem integralForm_orderedFormLatticeCarrierEquiv (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt)
    (v : ι → N) (x y : LinearMap.ker (Fintype.linearCombination ℤ v)) :
    (ω.orderedFormLattice hω v).integralForm (ω.orderedFormLatticeCarrierEquiv hω v x)
        (ω.orderedFormLatticeCarrierEquiv hω v y) =
      ω.orderedForm v x.val y.val :=
  ofIntegralForm.integralForm_carrierEquiv _ _ x y

@[simp]
theorem integralNorm_orderedFormLatticeCarrierEquiv (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt)
    (v : ι → N) (x : LinearMap.ker (Fintype.linearCombination ℤ v)) :
    (ω.orderedFormLattice hω v).integralNorm (ω.orderedFormLatticeCarrierEquiv hω v x) =
      ω.orderedForm v x.val x.val := by
  rw [integralNorm_apply, integralForm_orderedFormLatticeCarrierEquiv]

/-- The `ℤ`-rank of `ω.orderedFormLattice hω v` equals the rank of `ker V`. -/
theorem finrank_orderedFormLattice (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : ι → N) :
    Module.finrank ℤ (ω.orderedFormLattice hω v) =
      Module.finrank ℤ (LinearMap.ker (Fintype.linearCombination ℤ v)) :=
  (ω.orderedFormLatticeCarrierEquiv hω v).symm.finrank_eq

private noncomputable def orderedFormLatticeIsometryAux {κ : Type*} [Fintype κ] [LinearOrder κ]
    (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : ι → N) (e : κ ≃ ι)
    (hform : ∀ x y : ι → ℤ,
      x ∈ LinearMap.ker (Fintype.linearCombination ℤ v) →
      y ∈ LinearMap.ker (Fintype.linearCombination ℤ v) →
      ω.orderedForm (v ∘ e) (x ∘ e) (y ∘ e) = ω.orderedForm v x y) :
    TauCeti.IntegralLattice.Isometry (ω.orderedFormLattice hω (v ∘ e))
      (ω.orderedFormLattice hω v) :=
  TauCeti.IntegralLattice.Isometry.ofCarrierEquiv
    (((ω.orderedFormLatticeCarrierEquiv hω (v ∘ e)).symm.trans
      (Fintype.kerLinearCombinationCompEquiv ℤ e v)).trans
        (ω.orderedFormLatticeCarrierEquiv hω v))
    fun x y ↦ by
      let x' := (ω.orderedFormLatticeCarrierEquiv hω (v ∘ e)).symm x
      let y' := (ω.orderedFormLatticeCarrierEquiv hω (v ∘ e)).symm y
      have hx : ω.orderedFormLatticeCarrierEquiv hω (v ∘ e) x' = x :=
        LinearEquiv.apply_symm_apply _ x
      have hy : ω.orderedFormLatticeCarrierEquiv hω (v ∘ e) y' = y :=
        LinearEquiv.apply_symm_apply _ y
      simp only [LinearEquiv.trans_apply]
      rw [integralForm_orderedFormLatticeCarrierEquiv]
      conv_rhs => rw [← hx, ← hy, integralForm_orderedFormLatticeCarrierEquiv]
      let z_x := Fintype.kerLinearCombinationCompEquiv ℤ e v x'
      let z_y := Fintype.kerLinearCombinationCompEquiv ℤ e v y'
      have h := (hform z_x.val z_y.val z_x.property z_y.property).symm
      simpa [z_x, z_y, Function.comp_assoc] using h

private theorem orderedFormLatticeIsometryAux_apply {κ : Type*} [Fintype κ] [LinearOrder κ]
    (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : ι → N) (e : κ ≃ ι)
    (hform : ∀ x y : ι → ℤ,
      x ∈ LinearMap.ker (Fintype.linearCombination ℤ v) →
      y ∈ LinearMap.ker (Fintype.linearCombination ℤ v) →
      ω.orderedForm (v ∘ e) (x ∘ e) (y ∘ e) = ω.orderedForm v x y)
    (z : ℚ ⊗[ℤ] LinearMap.ker (Fintype.linearCombination ℤ (v ∘ e))) :
    orderedFormLatticeIsometryAux ω hω v e hform z =
      LinearEquiv.baseChange ℤ ℚ _ _ (Fintype.kerLinearCombinationCompEquiv ℤ e v) z := by
  rw [orderedFormLatticeIsometryAux, Isometry.ofCarrierEquiv_apply]
  symm
  refine LinearEquiv.congr_fun (LinearEquiv.eq_extendOfIsFullLattice _ _ fun t ↦ ?_) z
  obtain ⟨x, rfl⟩ := (ω.orderedFormLatticeCarrierEquiv hω (v ∘ e)).surjective t
  simp

private theorem orderedFormLatticeIsometryAux_symm_apply {κ : Type*} [Fintype κ] [LinearOrder κ]
    (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : ι → N) (e : κ ≃ ι)
    (hform : ∀ x y : ι → ℤ,
      x ∈ LinearMap.ker (Fintype.linearCombination ℤ v) →
      y ∈ LinearMap.ker (Fintype.linearCombination ℤ v) →
      ω.orderedForm (v ∘ e) (x ∘ e) (y ∘ e) = ω.orderedForm v x y)
    (z : ℚ ⊗[ℤ] LinearMap.ker (Fintype.linearCombination ℤ v)) :
    (orderedFormLatticeIsometryAux ω hω v e hform).symm z =
      (LinearEquiv.baseChange ℤ ℚ _ _ (Fintype.kerLinearCombinationCompEquiv ℤ e v)).symm z := by
  apply EquivLike.injective (orderedFormLatticeIsometryAux ω hω v e hform)
  rw [Isometry.apply_symm_apply, orderedFormLatticeIsometryAux_apply, LinearEquiv.apply_symm_apply]

/-- An index equivalence preserving the order of pairs with nonzero `ω`-pairing induces a
lattice isometry between the corresponding ordered-form lattices. -/
noncomputable def orderedFormLatticeIsometryOfEquiv {κ : Type*} [Fintype κ] [LinearOrder κ]
    (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : ι → N) (e : κ ≃ ι)
    (he : ∀ i l, ω (v (e i)) (v (e l)) ≠ 0 → (i < l ↔ e i < e l)) :
    TauCeti.IntegralLattice.Isometry (ω.orderedFormLattice hω (v ∘ e))
      (ω.orderedFormLattice hω v) :=
  orderedFormLatticeIsometryAux ω hω v e
    fun x y _ _ ↦ ω.orderedForm_comp_equiv v e he x y

/-- A cyclic rotation `finRotate m ^ k` induces a lattice isometry between the ordered-form
lattices on `Fin m`. -/
noncomputable def orderedFormLatticeIsometryOfFinRotate {m : ℕ} (ω : LinearMap.BilinForm ℤ N)
    (hω : ω.IsAlt) (v : Fin m → N) (k : ℕ) :
    TauCeti.IntegralLattice.Isometry (ω.orderedFormLattice hω (v ∘ ⇑(finRotate m ^ k)))
      (ω.orderedFormLattice hω v) :=
  orderedFormLatticeIsometryAux ω hω v (finRotate m ^ k)
    fun _ _ hx hy ↦ orderedForm_comp_finRotate_pow_of_mem_ker ω v k hx hy

/-- The ambient action of the lattice isometry induced by an index equivalence is the
rational base change of the kernel reindexing equivalence. -/
@[simp]
theorem orderedFormLatticeIsometryOfEquiv_apply {κ : Type*} [Fintype κ] [LinearOrder κ]
    (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : ι → N) (e : κ ≃ ι)
    (he : ∀ i l, ω (v (e i)) (v (e l)) ≠ 0 → (i < l ↔ e i < e l))
    (z : ℚ ⊗[ℤ] LinearMap.ker (Fintype.linearCombination ℤ (v ∘ e))) :
    ω.orderedFormLatticeIsometryOfEquiv hω v e he z =
      LinearEquiv.baseChange ℤ ℚ _ _ (Fintype.kerLinearCombinationCompEquiv ℤ e v) z :=
  orderedFormLatticeIsometryAux_apply ω hω v e _ z

/-- The ambient action of the lattice isometry induced by a cyclic rotation is the rational
base change of the corresponding kernel reindexing equivalence. -/
@[simp]
theorem orderedFormLatticeIsometryOfFinRotate_apply {m : ℕ} (ω : LinearMap.BilinForm ℤ N)
    (hω : ω.IsAlt) (v : Fin m → N) (k : ℕ)
    (z : ℚ ⊗[ℤ] LinearMap.ker (Fintype.linearCombination ℤ (v ∘ ⇑(finRotate m ^ k)))) :
    ω.orderedFormLatticeIsometryOfFinRotate hω v k z =
      LinearEquiv.baseChange ℤ ℚ _ _
        (Fintype.kerLinearCombinationCompEquiv ℤ (finRotate m ^ k) v) z :=
  orderedFormLatticeIsometryAux_apply ω hω v (finRotate m ^ k) _ z

/-- The inverse of the lattice isometry induced by an index equivalence acts as the inverse
rational base change of the kernel reindexing equivalence. -/
@[simp]
theorem orderedFormLatticeIsometryOfEquiv_symm_apply {κ : Type*} [Fintype κ] [LinearOrder κ]
    (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : ι → N) (e : κ ≃ ι)
    (he : ∀ i l, ω (v (e i)) (v (e l)) ≠ 0 → (i < l ↔ e i < e l))
    (z : ℚ ⊗[ℤ] LinearMap.ker (Fintype.linearCombination ℤ v)) :
    (ω.orderedFormLatticeIsometryOfEquiv hω v e he).symm z =
      (LinearEquiv.baseChange ℤ ℚ _ _ (Fintype.kerLinearCombinationCompEquiv ℤ e v)).symm z :=
  orderedFormLatticeIsometryAux_symm_apply ω hω v e _ z

/-- The inverse of the lattice isometry induced by a cyclic rotation acts as the inverse rational
base change of the corresponding kernel reindexing equivalence. -/
@[simp]
theorem orderedFormLatticeIsometryOfFinRotate_symm_apply {m : ℕ} (ω : LinearMap.BilinForm ℤ N)
    (hω : ω.IsAlt) (v : Fin m → N) (k : ℕ)
    (z : ℚ ⊗[ℤ] LinearMap.ker (Fintype.linearCombination ℤ v)) :
    (ω.orderedFormLatticeIsometryOfFinRotate hω v k).symm z =
      (LinearEquiv.baseChange ℤ ℚ _ _
        (Fintype.kerLinearCombinationCompEquiv ℤ (finRotate m ^ k) v)).symm z :=
  orderedFormLatticeIsometryAux_symm_apply ω hω v (finRotate m ^ k) _ z

@[simp]
theorem orderedFormLatticeCarrierEquiv_symm_orderedFormLatticeIsometryOfEquiv
    {κ : Type*} [Fintype κ] [LinearOrder κ]
    (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : ι → N) (e : κ ≃ ι)
    (he : ∀ i l, ω (v (e i)) (v (e l)) ≠ 0 → (i < l ↔ e i < e l))
    (x : LinearMap.ker (Fintype.linearCombination ℤ (v ∘ e))) :
    ((ω.orderedFormLatticeCarrierEquiv hω v).symm
      ((ω.orderedFormLatticeIsometryOfEquiv hω v e he).carrierEquiv
        (ω.orderedFormLatticeCarrierEquiv hω (v ∘ e) x))).val = x.val ∘ ⇑e.symm := by
  simp [orderedFormLatticeIsometryOfEquiv, orderedFormLatticeIsometryAux]

@[simp]
theorem orderedFormLatticeCarrierEquiv_symm_orderedFormLatticeIsometryOfFinRotate
    {m : ℕ} (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : Fin m → N) (k : ℕ)
    (x : LinearMap.ker (Fintype.linearCombination ℤ (v ∘ ⇑(finRotate m ^ k)))) :
    ((ω.orderedFormLatticeCarrierEquiv hω v).symm
      ((ω.orderedFormLatticeIsometryOfFinRotate hω v k).carrierEquiv
        (ω.orderedFormLatticeCarrierEquiv hω (v ∘ ⇑(finRotate m ^ k)) x))).val =
      x.val ∘ ⇑(finRotate m ^ k).symm := by
  simp [orderedFormLatticeIsometryOfFinRotate, orderedFormLatticeIsometryAux]

/-- On a rank-2 lattice `N` with an alternating form `ω` taking an odd value on a basis pair,
if no `v i` is divisible by `2`, then `ω.orderedForm v x x` is even for every `x ∈ ker V`. -/
theorem even_orderedForm_self_of_mem_ker (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt)
    (e : Basis (Fin 2) ℤ N) (hodd : Odd (ω (e 0) (e 1))) {v : ι → N}
    (hv : ∀ i, ¬ ∃ w : N, 2 • w = v i) {x : ι → ℤ}
    (hx : x ∈ LinearMap.ker (Fintype.linearCombination ℤ v)) :
    Even (ω.orderedForm v x x) := by
  let a₀ (i : ι) : ZMod 2 := (e.repr (v i) 0 : ZMod 2)
  let a₁ (i : ι) : ZMod 2 := (e.repr (v i) 1 : ZMod 2)
  have hsum0 : (∑ i, (x i : ZMod 2) * a₀ i) = 0 := by
    simpa [Fintype.linearCombination_apply, a₀, mul_comm] using
      congrArg (fun z : N ↦ ((e.repr z 0 : ℤ) : ZMod 2)) (LinearMap.mem_ker.mp hx)
  have hsum1 : (∑ i, (x i : ZMod 2) * a₁ i) = 0 := by
    simpa [Fintype.linearCombination_apply, a₁, mul_comm] using
      congrArg (fun z : N ↦ ((e.repr z 1 : ℤ) : ZMod 2)) (LinearMap.mem_ker.mp hx)
  have hω_mod : (ω (e 0) (e 1) : ZMod 2) = 1 :=
    (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _
      ((ZMod.intCast_eq_zero_iff_even).not.mpr (Int.not_even_iff_odd.mpr hodd))
  have hpair (i l : ι) : (ω (v i) (v l) : ZMod 2) = a₀ i * a₁ l + a₁ i * a₀ l := by
    have hz : ∀ a : ZMod 2, -a = a := by decide
    simpa [a₀, a₁, hω_mod, hz, sub_eq_add_neg] using
      congrArg (Int.cast (R := ZMod 2)) (LinearMap.IsAlt.apply_eq_det_smul_basis hω e (v i) (v l))
  have hcoord (i : ι) : a₀ i + a₁ i + a₀ i * a₁ i = 1 := by
    refine (by decide : ∀ a b : ZMod 2, ¬ (a = 0 ∧ b = 0) → a + b + a * b = 1) (a₀ i) (a₁ i) ?_
    rintro ⟨h0, h1⟩
    obtain ⟨w, hw⟩ := (e.mem_range_iff_of_apply_eq_smul e (g := (2 : ℤ) • LinearMap.id)
      (w := fun _ ↦ (2 : ℤ)) (fun _ ↦ by simp) (v i)).mpr
      (Fin.forall_fin_two.mpr ⟨even_iff_two_dvd.mp (ZMod.intCast_eq_zero_iff_even.mp h0),
        even_iff_two_dvd.mp (ZMod.intCast_eq_zero_iff_even.mp h1)⟩)
    exact hv i ⟨w, by simpa [two_smul] using hw⟩
  have hx2 : ∀ a : ZMod 2, a * a = a := by decide
  rw [← ZMod.intCast_eq_zero_iff_even, orderedForm_apply]
  push_cast
  simp_rw [hpair]
  have hdiag : (∑ i, (x i : ZMod 2) * (x i : ZMod 2)) =
      ∑ i, (x i : ZMod 2) * a₀ i * ((x i : ZMod 2) * a₁ i) := by
    have hsum : (∑ i, (x i : ZMod 2) * (x i : ZMod 2)) =
        ∑ i, ((x i : ZMod 2) * a₀ i + (x i : ZMod 2) * a₁ i +
          (x i : ZMod 2) * a₀ i * ((x i : ZMod 2) * a₁ i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← mul_one ((x i : ZMod 2) * (x i : ZMod 2)), ← hcoord i]
      calc (x i : ZMod 2) * (x i : ZMod 2) * (a₀ i + a₁ i + a₀ i * a₁ i)
          = (x i : ZMod 2) * (x i : ZMod 2) * a₀ i + (x i : ZMod 2) * (x i : ZMod 2) * a₁ i +
              (x i : ZMod 2) * a₀ i * ((x i : ZMod 2) * a₁ i) := by ring
        _ = _ := by rw [hx2]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum0, hsum1, zero_add, zero_add]
  have hsplit := Finset.sum_mul_sum_eq_sum_add_sum_filter_lt (Finset.univ : Finset ι)
    (fun i ↦ (x i : ZMod 2) * a₀ i) (fun i ↦ (x i : ZMod 2) * a₁ i)
  rw [hsum0, zero_mul] at hsplit
  rw [hdiag]
  refine (congrArg _ ?_).trans hsplit.symm
  simp_rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring

/-- Under the hypotheses of `even_orderedForm_self_of_mem_ker`, `ω.orderedFormLattice hω v` is
an even integral lattice. -/
theorem isEven_orderedFormLattice (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt)
    (e : Basis (Fin 2) ℤ N) (hodd : Odd (ω (e 0) (e 1))) {v : ι → N}
    (hv : ∀ i, ¬ ∃ w : N, 2 • w = v i) :
    (ω.orderedFormLattice hω v).IsEven := by
  rw [(ω.orderedFormLattice hω v).isEven_iff_of_integralForm_equiv
    ((ω.orderedForm v).restrict (LinearMap.ker (Fintype.linearCombination ℤ v)))
    (ω.orderedFormLatticeCarrierEquiv hω v)
    (fun x ↦ integralForm_orderedFormLatticeCarrierEquiv ω hω v x x)]
  exact fun x ↦ even_orderedForm_self_of_mem_ker ω hω e hodd hv x.property

end LinearMap.BilinForm
