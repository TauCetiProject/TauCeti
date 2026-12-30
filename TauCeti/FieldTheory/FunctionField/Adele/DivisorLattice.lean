/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Adele.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Uniqueness
public import TauCeti.Topology.Algebra.RestrictedProduct.Box

import TauCeti.Algebra.Module.Lattice
import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField
import TauCeti.FieldTheory.FunctionField.Repartition.IndexOfSpecialty
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Divisor lattices in the adele ring of a function field

A divisor `D` of an algebraic function field `F / k` cuts out the **divisor lattice**

`A(D) = {a ∈ 𝔸_F | v_P(a_P) ≤ exp (D P) for every place P}`

of adeles whose pole at every place `P` is bounded by `D P`. The divisor lattices are open
`k`-subspaces of the adele ring, compact when the residue fields are finite, and they form a basis
of neighbourhoods of `0`. They are the completed versions of the steps `A_F(D)`
(`TauCeti.adeleFiltration D`) of the divisor filtration of the repartition space, and they make
Riemann–Roch visible in the adele ring:

* the principal adeles in `A(D)` are the functions of the Riemann–Roch space `L(D)`;
* completing the entries of a repartition induces an isomorphism
  `A_F / (A_F(D) + F) ≃ 𝔸_F / (A(D) + F)`, so when the constant field `k` is exact in `F` the
  right-hand side has dimension `i(D)`, the index of specialty of `D`;
* it also induces `A_F(E) / A_F(D) ≃ A(E) / A(D)`, so over a field with `q` elements the index of
  `A(D)` in `A(E)` is `q ^ (deg E - deg D)` for `D ≤ E`.

The comparison rests on approximation: since `F` is dense in each completion, every adele differs
from a repartition by an element of `A(D)`, for any given `D`.

## Main definitions

* `TauCeti.AdeleRing.divisorLattice D`: the divisor lattice `A(D)`, as a `k`-subspace of `𝔸_F`.
* `TauCeti.AdeleRing.quotientAdeleFiltrationEquivQuotientDivisorLattice`:
  `A_F(E) / A_F(D) ≃ₗ[k] A(E) / A(D)`.
* `TauCeti.AdeleRing.quotientRepartitionSpaceEquivQuotientDivisorLatticeSupPrincipalAdeles`:
  `A_F / (A_F(D) + F) ≃ₗ[k] 𝔸_F / (A(D) + F)`.

## Main results

* `TauCeti.AdeleRing.isOpen_divisorLattice`, `TauCeti.AdeleRing.isCompact_divisorLattice` and
  `TauCeti.AdeleRing.hasBasis_nhds_zero_divisorLattice`: the topology through divisor lattices.
* `TauCeti.AdeleRing.exists_subset_divisorLattice_of_isCompact`: every compact set of adeles lies
  in a divisor lattice.
* `TauCeti.AdeleRing.divisorLattice_inf` and `TauCeti.AdeleRing.divisorLattice_sup`:
  `A(D ⊓ E) = A(D) ∩ A(E)` and `A(D ⊔ E) = A(D) + A(E)`.
* `TauCeti.AdeleRing.denseRange_ofRepartition`: repartitions are dense in the adeles.
* `TauCeti.AdeleRing.divisorLattice_inf_principalAdeles`: `A(D) ∩ F = L(D)`.
* `TauCeti.AdeleRing.map_mulLeft_divisorLattice`: `z · A(D) = A(D - div z)`.
* `TauCeti.AdeleRing.finrank_quotient_divisorLattice_sup_principalAdeles`:
  `dim_k (𝔸_F / (A(D) + F)) = i(D)` when the constant field `k` is exact in `F`.
* `TauCeti.AdeleRing.finrank_quotient_divisorLattice_sup_principalAdeles_eq_dim`:
  `dim_k (𝔸_F / (A(D) + F)) = ℓ(W - D)` for a Riemann–Roch divisor `W`, such as a canonical divisor
  when `k` is exact in `F`.
* `TauCeti.AdeleRing.exists_le_divisorLattice_sup_principalAdeles_eq_top`: `A(E) + F = 𝔸_F` for
  some `E` above any given divisor.
* `TauCeti.AdeleRing.relIndex_divisorLattice`: `[A(E) : A(D)] = q ^ (deg E - deg D)` for `D ≤ E`.

## References

* A. N. Parshin, *Notes on the Poisson formula*, §2.1 and §2.2.
* A. Weil, *Basic Number Theory*, Chapter VI.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Section I.5 (the repartition
  side).
-/

public section
noncomputable section

namespace TauCeti.AdeleRing

open AlgebraicGeometry Filter Topology

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The divisor lattice** `A(D)` of a divisor `D`: the adeles whose pole at every place `P` is
bounded by `D P`, that is, whose entry at `P` lies in the step `𝔪_P^(-D P)` of the order filtration
of the completion. -/
def divisorLattice (D : Divisor k F) : Submodule k (AdeleRing k F) where
  carrier := {a | ∀ P, a P ∈ P.completionPlace.filtration (-D.coeff P)}
  add_mem' ha hb P := add_mem (ha P) (hb P)
  zero_mem' _ := zero_mem _
  smul_mem' c _ ha P := Submodule.smul_mem _ c (ha P)

variable {D E : Divisor k F}

/-- Entrywise, `A(D)` is cut out by steps of the order filtrations of the completions. -/
theorem mem_divisorLattice_iff_forall_mem_filtration {a : AdeleRing k F} :
    a ∈ divisorLattice D ↔ ∀ P, a P ∈ P.completionPlace.filtration (-D.coeff P) := Iff.rfl

/-- The set underlying `A(D)` is a coordinate box of the restricted product. -/
theorem coe_divisorLattice_eq_box (D : Divisor k F) :
    (divisorLattice D : Set (AdeleRing k F)) =
      RestrictedProduct.box fun P ↦ (P.completionPlace.filtration (-D.coeff P) : Set _) := by
  ext a
  simp only [SetLike.mem_coe, mem_divisorLattice_iff_forall_mem_filtration,
    RestrictedProduct.mem_box]

/-- An adele lies in `A(D)` when its valuation at every place `P` is at most `exp (D P)`. The
condition is multiplicative, so a zero entry satisfies it whatever the sign of `D P`. -/
@[simp]
theorem mem_divisorLattice_iff {a : AdeleRing k F} :
    a ∈ divisorLattice D ↔ ∀ P : Place k F, Valued.v (a P) ≤ WithZero.exp (D.coeff P) := by
  simp [mem_divisorLattice_iff_forall_mem_filtration, Place.mem_filtration_iff]

/-- `A(0)` consists of the everywhere integral adeles. -/
theorem mem_divisorLattice_zero_iff {a : AdeleRing k F} :
    a ∈ divisorLattice (0 : Divisor k F) ↔ ∀ P : Place k F, a P ∈ P.completionPlace.integers := by
  simp [Place.mem_integers_iff]

/-- Enlarging the divisor enlarges the lattice. -/
theorem divisorLattice_mono (h : D ≤ E) : divisorLattice D ≤ divisorLattice E := fun _ ha ↦
  mem_divisorLattice_iff.mpr fun P ↦ (mem_divisorLattice_iff.mp ha P).trans
    (WithZero.exp_le_exp.mpr (WeilDivisor.coeff_le_coeff h P))

/-- The lattice of the placewise minimum of two divisors is the intersection of their lattices. -/
@[simp]
theorem divisorLattice_inf (D E : Divisor k F) :
    divisorLattice (D ⊓ E) = divisorLattice D ⊓ divisorLattice E := by
  ext a
  simp only [Submodule.mem_inf, mem_divisorLattice_iff, WeilDivisor.coeff_inf, ← forall_and]
  refine forall_congr' fun P ↦ ?_
  rcases le_total (D.coeff P) (E.coeff P) with h | h
  · rw [inf_eq_left.mpr h, iff_self_and]
    exact fun ha ↦ ha.trans (WithZero.exp_le_exp.mpr h)
  · rw [inf_eq_right.mpr h, iff_and_self]
    exact fun ha ↦ ha.trans (WithZero.exp_le_exp.mpr h)

/-- Any two divisor lattices are contained in a third. -/
theorem directed_divisorLattice :
    Directed (· ≤ ·) (divisorLattice : Divisor k F → Submodule k (AdeleRing k F)) :=
  fun D E ↦ ⟨D ⊔ E, divisorLattice_mono le_sup_left, divisorLattice_mono le_sup_right⟩

/-- Outside the support of `D`, the step of the filtration defining `A(D)` is the valuation ring. -/
private theorem eventually_coe_filtration_eq_integers (D : Divisor k F) :
    ∀ᶠ P : Place k F in cofinite, (P.completionPlace.filtration (-D.coeff P) : Set P.Completion) =
      P.completionPlace.integers := by
  filter_upwards [D.support.finite_toSet.compl_mem_cofinite] with P hP
  have hD : D.coeff P = 0 := by
    simpa only [Set.mem_compl_iff, Finset.mem_coe, WeilDivisor.mem_support_iff, not_not] using hP
  ext x
  rw [hD, neg_zero, SetLike.mem_coe, P.completionPlace.mem_filtration_zero_iff, SetLike.mem_coe]

/-! ### Comparison with repartitions -/

/-- The adele of a repartition lies in `A(D)` exactly when the repartition lies in `A_F(D)`. -/
theorem ofRepartition_mem_divisorLattice_iff {b : repartitionSpace k F} :
    ofRepartition k F b ∈ divisorLattice D ↔ b.val ∈ adeleFiltration D := by
  simp

/-- **Approximation of adeles by repartitions**: every adele differs from the adele of a
repartition by an element of any prescribed divisor lattice. -/
theorem exists_sub_ofRepartition_mem_divisorLattice (a : AdeleRing k F) (D : Divisor k F) :
    ∃ b : repartitionSpace k F, a - ofRepartition k F b ∈ divisorLattice D := by
  choose y hy using fun P : Place k F ↦
    P.exists_sub_completionEmbedding_mem_filtration (a P) (-D.coeff P)
  -- Away from the support of `D`, an approximation of an integral entry is integral.
  have hyint : y ∈ repartitionSpace k F := by
    rw [mem_repartitionSpace_iff_integers]
    filter_upwards [RestrictedProduct.eventually _ _ a, eventually_coe_filtration_eq_integers D]
      with P haP hDP
    have h := sub_mem haP (hDP.subset (hy P))
    rwa [sub_sub_cancel, ← P.completionPlace.mem_filtration_zero_iff,
      P.completionEmbedding_mem_filtration_iff, P.mem_filtration_zero_iff] at h
  exact ⟨⟨y, hyint⟩,
    mem_divisorLattice_iff_forall_mem_filtration.mpr fun P ↦ by simpa using hy P⟩

/-- The lattice of the placewise maximum of two divisors is the sum of their lattices. -/
@[simp]
theorem divisorLattice_sup (D E : Divisor k F) :
    divisorLattice (D ⊔ E) = divisorLattice D ⊔ divisorLattice E := by
  refine le_antisymm (fun a ha ↦ ?_)
    (sup_le (divisorLattice_mono le_sup_left) (divisorLattice_mono le_sup_right))
  -- Modulo `A(D)` replace `a` by a repartition, and split that one.
  obtain ⟨b, hb⟩ := exists_sub_ofRepartition_mem_divisorLattice a D
  have hbDE : b.val ∈ adeleFiltration (D ⊔ E) := ofRepartition_mem_divisorLattice_iff.mp <| by
    simpa only [sub_sub_cancel] using sub_mem ha (divisorLattice_mono le_sup_left hb)
  rw [adeleFiltration_sup] at hbDE
  obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.mp hbDE
  have hcd' : ofRepartition k F ⟨c, adeleFiltration_le_repartitionSpace D hc⟩ +
      ofRepartition k F ⟨d, adeleFiltration_le_repartitionSpace E hd⟩ = ofRepartition k F b := by
    rw [← map_add, AddMemClass.mk_add_mk]
    exact congrArg _ (Subtype.ext hcd)
  rw [← sub_add_cancel a (ofRepartition k F b), ← hcd', ← add_assoc]
  exact add_mem (Submodule.mem_sup_left (add_mem (hcd' ▸ hb)
    (ofRepartition_mem_divisorLattice_iff.mpr hc)))
    (Submodule.mem_sup_right (ofRepartition_mem_divisorLattice_iff.mpr hd))

/-- Every adele lies in some divisor lattice. -/
theorem exists_mem_divisorLattice (a : AdeleRing k F) :
    ∃ D : Divisor k F, a ∈ divisorLattice D := by
  obtain ⟨b, hb⟩ := exists_sub_ofRepartition_mem_divisorLattice a 0
  obtain ⟨E, hE⟩ := exists_mem_adeleFiltration b.property
  refine ⟨0 ⊔ E, ?_⟩
  simpa using add_mem (divisorLattice_mono le_sup_left hb)
    (divisorLattice_mono (le_sup_right : E ≤ 0 ⊔ E) (ofRepartition_mem_divisorLattice_iff.mpr hE))

/-! ### Topology -/

/-- Divisor lattices are open. -/
theorem isOpen_divisorLattice (D : Divisor k F) :
    IsOpen (divisorLattice D : Set (AdeleRing k F)) := by
  rw [coe_divisorLattice_eq_box]
  exact RestrictedProduct.isOpen_box
    (fun P : Place k F ↦ P.isOpen_completionPlace_filtration _)
    ((eventually_coe_filtration_eq_integers D).mono fun _ h ↦ h.superset)

/-- Divisor lattices are closed. -/
theorem isClosed_divisorLattice (D : Divisor k F) :
    IsClosed (divisorLattice D : Set (AdeleRing k F)) :=
  coe_divisorLattice_eq_box D ▸ RestrictedProduct.isClosed_box
    fun P : Place k F ↦ P.isClosed_completionPlace_filtration _

/-- **Divisor lattices are compact** when the residue fields are finite, for instance for a
function field over a finite field. -/
theorem isCompact_divisorLattice [∀ P : Place k F, Finite P.ResidueField] (D : Divisor k F) :
    IsCompact (divisorLattice D : Set (AdeleRing k F)) := by
  rw [coe_divisorLattice_eq_box]
  exact RestrictedProduct.isCompact_box
    (fun P : Place k F ↦ P.isCompact_completionPlace_filtration _)
    ((eventually_coe_filtration_eq_integers D).mono fun _ h ↦ h.subset)

/-- **The divisor lattices form a basis of neighbourhoods of `0`** in the adele ring. -/
theorem hasBasis_nhds_zero_divisorLattice :
    (𝓝 (0 : AdeleRing k F)).HasBasis (fun _ : Divisor k F ↦ True)
      fun D ↦ (divisorLattice D : Set (AdeleRing k F)) := by
  classical
  refine (RestrictedProduct.hasBasis_nhds_open_box
    (.of_forall fun P : Place k F ↦ P.isOpen_completionPlace_integers) 0).to_hasBasis ?_
      fun D _ ↦ (RestrictedProduct.hasBasis_nhds_open_box
        (.of_forall fun P : Place k F ↦ P.isOpen_completionPlace_integers) 0).mem_iff.mp
        ((isOpen_divisorLattice D).mem_nhds (zero_mem _))
  rintro C ⟨h0, hopen, hC⟩
  choose b hb using fun P : Place k F ↦
    P.exists_forall_sub_mem_completionPlace_filtration_mem ((hopen P).mem_nhds (h0 P))
  have hfin : {P : Place k F | C P ≠ P.completionPlace.integers}.Finite := eventually_cofinite.mp hC
  refine ⟨Finsupp.indicator hfin.toFinset fun P _ ↦ -b P, trivial, fun a ha ↦
    RestrictedProduct.mem_box.mpr fun P ↦ ?_⟩
  have haP := mem_divisorLattice_iff_forall_mem_filtration.mp ha P
  by_cases hP : C P = P.completionPlace.integers
  · rw [hP]
    simpa [WeilDivisor.coeff_eq_apply, Finsupp.indicator_apply, hP,
      P.completionPlace.mem_filtration_zero_iff] using haP
  · exact hb P _ <| by
      simpa [WeilDivisor.coeff_eq_apply, Finsupp.indicator_apply, hP] using haP

/-- **Repartitions are dense in the adele ring.** -/
theorem denseRange_ofRepartition : DenseRange (ofRepartition k F) := fun a ↦ by
  refine mem_closure_iff_nhds_zero.mpr fun U hU ↦ ?_
  obtain ⟨D, -, hD⟩ := hasBasis_nhds_zero_divisorLattice.mem_iff.mp hU
  obtain ⟨b, hb⟩ := exists_sub_ofRepartition_mem_divisorLattice a D
  exact ⟨_, ⟨b, rfl⟩, hD (by simpa using neg_mem hb)⟩

/-- Every compact set of adeles is contained in a divisor lattice. -/
theorem exists_subset_divisorLattice_of_isCompact {K : Set (AdeleRing k F)} (hK : IsCompact K) :
    ∃ D : Divisor k F, K ⊆ divisorLattice D :=
  hK.elim_directed_cover _ isOpen_divisorLattice
    (fun a _ ↦ Set.mem_iUnion.mpr (exists_mem_divisorLattice a)) directed_divisorLattice

/-! ### The quotient of two divisor lattices -/

/-- The adele of a repartition bounded by `E`, as an element of `A(E)`. -/
def ofAdeleFiltration (E : Divisor k F) : adeleFiltration E →ₗ[k] divisorLattice E :=
  ((ofRepartition k F).comp
    (Submodule.inclusion (adeleFiltration_le_repartitionSpace E))).codRestrict _ fun b ↦
      ofRepartition_mem_divisorLattice_iff.mpr b.property

/-- The adele underlying `ofAdeleFiltration E b` is the adele of the repartition `b`. -/
theorem coe_ofAdeleFiltration (b : adeleFiltration E) :
    (ofAdeleFiltration E b : AdeleRing k F) =
      ofRepartition k F ⟨b.val, adeleFiltration_le_repartitionSpace E b.property⟩ := by
  rw [ofAdeleFiltration, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    Submodule.inclusion_apply]

@[simp]
theorem ofAdeleFiltration_apply (b : adeleFiltration E) (P : Place k F) :
    (ofAdeleFiltration E b : AdeleRing k F) P = P.completionEmbedding (b.val P) := by
  rw [coe_ofAdeleFiltration, ofRepartition_apply]

/-- Pulling `A(D)` back to `A_F(E)` gives `A_F(D)`. -/
theorem comap_ofAdeleFiltration_submoduleOf_divisorLattice (D E : Divisor k F) :
    ((divisorLattice D).submoduleOf (divisorLattice E)).comap (ofAdeleFiltration E) =
      (adeleFiltration D).submoduleOf (adeleFiltration E) := by
  ext b
  simp [Submodule.submoduleOf]

/-- Modulo `A(D)`, every element of `A(E)` is the adele of a repartition in `A_F(E)`. -/
theorem range_ofAdeleFiltration_sup_submoduleOf_divisorLattice_eq_top (D E : Divisor k F) :
    LinearMap.range (ofAdeleFiltration E) ⊔ (divisorLattice D).submoduleOf (divisorLattice E) =
      ⊤ := by
  refine eq_top_iff.mpr fun a _ ↦ ?_
  obtain ⟨b, hb⟩ := exists_sub_ofRepartition_mem_divisorLattice a.val (D ⊓ E)
  have hbE : b.val ∈ adeleFiltration E := ofRepartition_mem_divisorLattice_iff.mp <| by
    simpa using sub_mem a.property (divisorLattice_mono inf_le_right hb)
  refine Submodule.mem_sup.mpr ⟨_, ⟨⟨b.val, hbE⟩, rfl⟩, a - ofAdeleFiltration E ⟨b.val, hbE⟩, ?_,
    add_sub_cancel _ _⟩
  rw [Submodule.mem_submoduleOf, Submodule.coe_sub, coe_ofAdeleFiltration]
  exact divisorLattice_mono inf_le_left hb

/-- Completing the entries of a repartition identifies `A_F(E) / A_F(D)` with `A(E) / A(D)`. -/
def quotientAdeleFiltrationEquivQuotientDivisorLattice (D E : Divisor k F) :
    (adeleFiltration E ⧸ (adeleFiltration D).submoduleOf (adeleFiltration E)) ≃ₗ[k]
      divisorLattice E ⧸ (divisorLattice D).submoduleOf (divisorLattice E) :=
  (Submodule.quotEquivOfEq _ _
    (comap_ofAdeleFiltration_submoduleOf_divisorLattice D E).symm).trans <|
    (ofAdeleFiltration E).quotientComapEquivOfSupEqTop _
      (range_ofAdeleFiltration_sup_submoduleOf_divisorLattice_eq_top D E)

@[simp]
theorem quotientAdeleFiltrationEquivQuotientDivisorLattice_mk (D E : Divisor k F)
    (b : adeleFiltration E) :
    quotientAdeleFiltrationEquivQuotientDivisorLattice D E (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (ofAdeleFiltration E b) := by
  simp [quotientAdeleFiltrationEquivQuotientDivisorLattice]

section FunctionField

variable (hF : IsFunctionField k F)
include hF

/-- The quotient `A(E) / (A(D) ∩ A(E))` is finite-dimensional. -/
theorem finiteDimensional_quotient_divisorLattice (D E : Divisor k F) :
    FiniteDimensional k
      (divisorLattice E ⧸ (divisorLattice D).submoduleOf (divisorLattice E)) := by
  have := finiteDimensional_quotient_adeleFiltration hF (inf_le_right : D ⊓ E ≤ E)
  have h : (divisorLattice (D ⊓ E)).submoduleOf (divisorLattice E) =
      (divisorLattice D).submoduleOf (divisorLattice E) := by
    rw [divisorLattice_inf, Submodule.submoduleOf, Submodule.comap_inf,
      Submodule.comap_subtype_self, inf_top_eq, Submodule.submoduleOf]
  exact h ▸ (quotientAdeleFiltrationEquivQuotientDivisorLattice (D ⊓ E) E).finiteDimensional

/-- For `D ≤ E`, `dim_k (A(E) / A(D)) = deg E - deg D`. -/
theorem finrank_quotient_divisorLattice (h : D ≤ E) :
    (Module.finrank k
        (divisorLattice E ⧸ (divisorLattice D).submoduleOf (divisorLattice E)) : ℤ) =
      Divisor.degree E - Divisor.degree D := by
  rw [← (quotientAdeleFiltrationEquivQuotientDivisorLattice D E).finrank_eq,
    finrank_quotient_adeleFiltration hF h]

/-- **The index of divisor lattices**: over a field with `q` elements,
`[A(E) : A(D)] = q ^ (deg E - deg D)` for `D ≤ E`. -/
theorem relIndex_divisorLattice (h : D ≤ E) :
    (divisorLattice D).toAddSubgroup.relIndex (divisorLattice E).toAddSubgroup =
      Nat.card k ^ (Divisor.degree E - Divisor.degree D).toNat := by
  have := finiteDimensional_quotient_divisorLattice hF D E
  rw [← finrank_quotient_divisorLattice hF h, Int.toNat_natCast,
    ← Module.natCard_eq_pow_finrank]
  -- The quotient by a submodule is by definition the quotient by its additive subgroup.
  exact (Submodule.natCard_quotient_submoduleOf _ _).symm

/-! ### Principal adeles -/

/-- The principal adele of `f` lies in `A(D)` exactly when `f ∈ L(D)`. -/
theorem diagonal_mem_divisorLattice_iff {f : F} :
    diagonal hF f ∈ divisorLattice D ↔ f ∈ riemannRochSpace D := by
  simp [mem_riemannRochSpace_iff]

/-- **`A(D) ∩ F = L(D)`** in the adele ring. -/
theorem divisorLattice_inf_principalAdeles (D : Divisor k F) :
    divisorLattice D ⊓ principalAdeles hF =
      (riemannRochSpace D).map (diagonal hF).toLinearMap := by
  ext a
  simp only [Submodule.mem_inf, mem_principalAdeles_iff, Submodule.mem_map]
  constructor
  · rintro ⟨ha, f, rfl⟩
    exact ⟨f, (diagonal_mem_divisorLattice_iff hF).mp ha, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨(diagonal_mem_divisorLattice_iff hF).mpr hf, f, rfl⟩

/-- Multiplication by the principal adele of a nonzero function `z` translates the divisor lattices
by `div z`. -/
theorem diagonal_mul_mem_divisorLattice_iff (z : Fˣ) {a : AdeleRing k F} :
    diagonal hF z * a ∈ divisorLattice D ↔
      a ∈ divisorLattice (D + Divisor.principal hF z) := by
  simp only [mem_divisorLattice_iff_forall_mem_filtration]
  refine forall_congr' fun P ↦ ?_
  have hz : P.completionEmbedding (z : F) ≠ 0 := by simp
  have hord : -D.coeff P =
      -(D + Divisor.principal hF z).coeff P + P.completionPlace.ord (P.completionEmbedding z) := by
    simp
  rw [RestrictedProduct.mul_apply, diagonal_apply, hord,
    P.completionPlace.mul_mem_filtration_add_ord_iff hz]

/-- `z · A(D) = A(D - div z)` for a nonzero function `z`. -/
theorem map_mulLeft_divisorLattice (z : Fˣ) (D : Divisor k F) :
    (divisorLattice D).map (LinearMap.mulLeft k (diagonal hF z)) =
      divisorLattice (D - Divisor.principal hF z) := by
  have hz : diagonal hF z * diagonal hF ↑z⁻¹ = 1 := by rw [← map_mul, z.mul_inv, map_one]
  ext a
  simp only [Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rwa [diagonal_mul_mem_divisorLattice_iff, sub_add_cancel]
  · intro ha
    refine ⟨diagonal hF ↑z⁻¹ * a, ?_, by rw [← mul_assoc, hz, one_mul]⟩
    rwa [diagonal_mul_mem_divisorLattice_iff, Divisor.principal_inv, ← sub_eq_add_neg]

/-! ### The quotient of the adele ring by a divisor lattice and the principal adeles -/

/-- Pulling `A(D) + F` back to the repartitions gives `A_F(D) + F`. -/
theorem comap_ofRepartition_divisorLattice_sup_principalAdeles (D : Divisor k F) :
    (divisorLattice D ⊔ principalAdeles hF).comap (ofRepartition k F) =
      (adeleFiltration D ⊔ diagonalRepartitions k F).submoduleOf (repartitionSpace k F) := by
  ext b
  simp only [Submodule.mem_comap, Submodule.submoduleOf, Submodule.subtype_apply]
  constructor
  · intro hb
    obtain ⟨a, ha, c, hc, hab⟩ := Submodule.mem_sup.mp hb
    obtain ⟨f, rfl⟩ := (mem_principalAdeles_iff hF).mp hc
    refine mem_adeleFiltration_sup_diagonalRepartitions_iff.mpr ⟨f, ?_⟩
    have h : ofRepartition k F (b - ⟨_, const_mem_repartitionSpace hF f⟩) ∈ divisorLattice D := by
      rwa [map_sub, ofRepartition_const, ← hab, add_sub_cancel_right]
    simpa only [Submodule.coe_sub, Pi.sub_def, Function.const_apply] using
      ofRepartition_mem_divisorLattice_iff.mp h
  · intro hb
    obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.mp hb
    refine Submodule.mem_sup.mpr
      ⟨ofRepartition k F ⟨c, adeleFiltration_le_repartitionSpace D hc⟩,
        ofRepartition_mem_divisorLattice_iff.mpr hc,
        ofRepartition k F ⟨d, diagonalRepartitions_le_repartitionSpace hF hd⟩,
        (ofRepartition_mem_principalAdeles_iff hF).mpr hd, ?_⟩
    rw [← map_add, AddMemClass.mk_add_mk]
    exact congrArg _ (Subtype.ext hcd)

omit hF in
/-- Repartitions and any divisor lattice span the adele ring. -/
theorem range_ofRepartition_sup_divisorLattice_eq_top (D : Divisor k F) :
    LinearMap.range (ofRepartition k F) ⊔ divisorLattice D = ⊤ :=
  eq_top_iff.mpr fun a _ ↦
    have ⟨b, hb⟩ := exists_sub_ofRepartition_mem_divisorLattice a D
    Submodule.mem_sup.mpr ⟨_, ⟨b, rfl⟩, _, hb, add_sub_cancel _ _⟩

/-- **The adelic form of the repartition quotient**: completing the entries of a repartition
identifies `A_F / (A_F(D) + F)` with `𝔸_F / (A(D) + F)`. -/
def quotientRepartitionSpaceEquivQuotientDivisorLatticeSupPrincipalAdeles (D : Divisor k F) :
    (repartitionSpace k F ⧸
        (adeleFiltration D ⊔ diagonalRepartitions k F).submoduleOf (repartitionSpace k F)) ≃ₗ[k]
      AdeleRing k F ⧸ (divisorLattice D ⊔ principalAdeles hF) :=
  (Submodule.quotEquivOfEq _ _
    (comap_ofRepartition_divisorLattice_sup_principalAdeles hF D).symm).trans <|
    (ofRepartition k F).quotientComapEquivOfSupEqTop _ <| by
      rw [← sup_assoc, range_ofRepartition_sup_divisorLattice_eq_top, top_sup_eq]

@[simp]
theorem quotientRepartitionSpaceEquivQuotientDivisorLatticeSupPrincipalAdeles_mk (D : Divisor k F)
    (b : repartitionSpace k F) :
    quotientRepartitionSpaceEquivQuotientDivisorLatticeSupPrincipalAdeles hF D
        (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (ofRepartition k F b) := by
  simp [quotientRepartitionSpaceEquivQuotientDivisorLatticeSupPrincipalAdeles]

/-- The quotient `𝔸_F / (A(D) + F)` is finite-dimensional over the constants. -/
theorem finiteDimensional_quotient_divisorLattice_sup_principalAdeles (D : Divisor k F) :
    FiniteDimensional k (AdeleRing k F ⧸ (divisorLattice D ⊔ principalAdeles hF)) :=
  have := finiteDimensional_quotient_repartitionSpace hF D
  (quotientRepartitionSpaceEquivQuotientDivisorLatticeSupPrincipalAdeles hF D).finiteDimensional

/-- **The index of specialty in the adele ring**: `dim_k (𝔸_F / (A(D) + F)) = i(D)`, when the
constant field is exact. -/
theorem finrank_quotient_divisorLattice_sup_principalAdeles (hex : IsIntegrallyClosedIn k F)
    (D : Divisor k F) :
    (Module.finrank k (AdeleRing k F ⧸ (divisorLattice D ⊔ principalAdeles hF)) : ℤ) =
      Divisor.indexOfSpecialty D := by
  rw [← (quotientRepartitionSpaceEquivQuotientDivisorLatticeSupPrincipalAdeles hF D).finrank_eq,
    finrank_quotient_repartitionSpace hF hex]

/-- **Every divisor `D` is dominated by some `E` with `A(E) + F = 𝔸_F`**: every adele is the sum of
a principal adele and one whose poles are bounded by `E`. Neither finiteness nor exactness of the
constant field is needed. -/
theorem exists_le_divisorLattice_sup_principalAdeles_eq_top (D : Divisor k F) :
    ∃ E : Divisor k F, D ≤ E ∧ divisorLattice E ⊔ principalAdeles hF = ⊤ := by
  obtain ⟨E, hDE, -, hE⟩ :=
    exists_le_le_degree_and_adeleFiltration_sup_diagonalRepartitions_eq_repartitionSpace hF D 0
  refine ⟨E, hDE, eq_top_iff.mpr ?_⟩
  -- Repartitions and `A(E)` span the adele ring, and `A_F(E) + F` contains every repartition.
  rw [← range_ofRepartition_sup_divisorLattice_eq_top E]
  refine sup_le (LinearMap.range_le_iff_comap.mpr ?_) le_sup_left
  rw [comap_ofRepartition_divisorLattice_sup_principalAdeles hF, hE, Submodule.submoduleOf_self]

/-- For a Riemann–Roch divisor `W`, that is, one satisfying `W.IsRiemannRochDivisor g`,
`dim_k (𝔸_F / (A(D) + F)) = ℓ(W - D)`. When the constant field is exact, such a divisor exists
(`TauCeti.exists_isRiemannRochDivisor`), for instance a canonical divisor; exactness itself is not
assumed here. -/
theorem finrank_quotient_divisorLattice_sup_principalAdeles_eq_dim {W : Divisor k F} {g : ℕ}
    (hW : W.IsRiemannRochDivisor g) (D : Divisor k F) :
    Module.finrank k (AdeleRing k F ⧸ (divisorLattice D ⊔ principalAdeles hF)) =
      Divisor.dim (W - D) := by
  -- Compare `D` with some `E ≥ D` for which `A_F(E) + F = A_F` and `ℓ(W - E) = 0`.
  obtain ⟨E, hDE, hdeg, hrep⟩ :=
    exists_le_le_degree_and_adeleFiltration_sup_diagonalRepartitions_eq_repartitionSpace hF D
      (Divisor.degree W + 1)
  have hWE : Divisor.dim (W - E) = 0 := Divisor.dim_eq_zero_of_degree_neg hF <| by
    rw [Divisor.degree_sub]
    omega
  have h := finrank_quotient_adeleFiltration_sup_diagonalRepartitions hF hDE
  rw [hrep, (quotientRepartitionSpaceEquivQuotientDivisorLatticeSupPrincipalAdeles hF D).finrank_eq,
    Divisor.indexOfSpecialty_def, Divisor.indexOfSpecialty_def] at h
  have hD := Divisor.isRiemannRochDivisor_iff.mp hW D
  have hE := Divisor.isRiemannRochDivisor_iff.mp hW E
  omega

end FunctionField

end TauCeti.AdeleRing
