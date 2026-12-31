/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
public import TauCeti.NumberTheory.WeilNumber.IotaWeight
public import TauCeti.NumberTheory.WeilNumber.Pure
public import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.EigenvalueGroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Smul

/-!
# Purity of a parameter from its irreducible constituents

Let `G` be an affine group over an algebraically closed field `k`, let `V` be a faithful
representation of `G`, and let `σ : Γ → G(k)` be a homomorphism such that `V ∘ σ` is semisimple. In
the motivating example `Γ` is the Weil group of a curve over a finite field with `q` elements, `σ`
is a semisimple parameter, and the elements `Φ x ∈ Γ` are Frobenius elements at the closed points
`x`, of degree `d x`.

Suppose that each irreducible constituent of `V ∘ σ` is a twist, by some character of `Γ`, of a
representation that is pure of weight `0` at every `Φ x`. For the monodromy representation of a
lisse sheaf on a curve this is a theorem of L. Lafforgue; here it is a hypothesis. The twisting
characters are arbitrary and may depend on the constituent; `V ∘ σ` is not assumed to be mixed. **If
the image of `σ` lies in no Levi subgroup of a nontrivial cocharacter, then `M ∘ σ` is pure of
weight `0` at every `Φ x`, for every finite-dimensional representation `M` of `G`.** For `G`
semisimple it is enough that the image lies in no proper Levi subgroup, and in particular that it
lies in no proper parabolic subgroup.

There is a similar result for the real weights `2 log_q |ι μ|` with respect to an embedding
`ι : k → ℂ`: it is enough that each constituent is `ι`-pure at the given element, of a weight that
may depend on the constituent. If the image of `σ` lies in no proper Levi subgroup, but `G` is not
semisimple, then the eigenvalues on a simple representation of `G` still have a common weight, or
become pure of weight `0` after multiplication by a common scalar.

The theorems of `TauCeti.Algebra.AlgebraicGroup.Dynamic.Purity` have the same conclusions under
different hypotheses: there the image of `σ` preserves a weight filtration on `V`, which need not
split, and lies in no proper parabolic subgroup.

The hypothesis on the image cannot be omitted. The homomorphism `ℤ → SL₂` with `1 ↦ diag(q, q⁻¹)` is
semisimple, and its constituents are twists of the trivial representation, but the standard
representation has weights `2` and `-2`.

## Main results

* `TauCeti.HopfAlgebra.isIotaPure_zero_of_forall_range_le_levi_imp_eq_trivialCocharacter` and
  `TauCeti.HopfAlgebra.isPure_zero_of_forall_range_le_levi_imp_eq_trivialCocharacter`: weight zero
  at one element.
* `TauCeti.HopfAlgebra.exists_isIotaPure_of_forall_range_le_levi_imp_eq_bot` and
  `TauCeti.HopfAlgebra.exists_isPure_zero_smul_of_forall_range_le_levi_imp_eq_bot`: the statements
  for a simple representation.
* `TauCeti.HopfAlgebra.isPure_zero_of_forall_isPure_zero_charTwist`: weight zero for a family of
  elements, from the constituents up to twist.
* `TauCeti.semisimpleCommHopfAlgProperty.isIotaPure_zero_of_forall_exists_isIotaPure` and
  `TauCeti.semisimpleCommHopfAlgProperty.isPure_zero_of_forall_isPure_zero_charTwist`: the case of a
  semisimple group.

## References

* W. Sawin, N. Templier, *On the Ramanujan conjecture for automorphic forms over function fields I.
  Geometry*, J. Amer. Math. Soc. 34 (2021), arXiv:1805.12231v4, §11, Lemma 11.4.
* W. T. Gan, M. Harris, W. Sawin, R. Beuzart-Plessis, *Local parameters of supercuspidal
  representations*, Forum Math. Pi (2024), §3.2, Lemma 3.6 and Remark 3.7.
* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147 (2002),
  Théorème VII.6, for the hypothesis on the constituents.
-/

public section

open WithConv BialgHom TauCeti.Cocharacter Module

namespace TauCeti

namespace HopfAlgebra

universe u

variable {k H V : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [AddCommGroup V] [Module k V] [Comodule k H V] {Γ : Type*} [Group Γ]
  {σ : Γ →* WithConv (H →ₐ[k] k)} {g : Γ}

section Iota

variable {ι : k →+* ℂ} {q : ℝ}

omit [IsAlgClosed k] in
/-- The units of `ι`-weight zero form a saturated subgroup. -/
private theorem exists_powSaturated_mem_iff_iotaWeight_eq_zero (ι : k →+* ℂ) (q : ℝ) :
    ∃ U : Subgroup kˣ, U.PowSaturated ∧ ∀ z : kˣ, z ∈ U ↔ iotaWeight ι q z = 0 := by
  let w : kˣ →* Multiplicative ℝ := AddMonoidHom.toMultiplicativeRight <|
    .mk' (fun z ↦ iotaWeight ι q (z.toMul : k)) fun z z' ↦ by
      rw [toMul_add, Units.val_mul, iotaWeight_mul (Units.ne_zero _) (Units.ne_zero _)]
  have hw (z : kˣ) : z ∈ w.ker ↔ iotaWeight ι q z = 0 := by
    simp [w, MonoidHom.mem_ker]
  refine ⟨w.ker, fun n z hz ↦ ?_, hw⟩
  rw [Subgroup.mem_toSubmonoid, hw, Units.val_pow_eq_pow_val, iotaWeight_pow, mul_eq_zero,
    Nat.cast_eq_zero] at hz
  exact hz.imp_right (hw z).mpr

omit [IsAlgClosed k] in
/-- Two `ι`-pure units of the same weight have ratio of `ι`-weight zero. -/
private theorem iotaWeight_div_eq_zero {β : ℝ} {z z' : kˣ} (hz : IsIotaPure ι q β (z : k))
    (hz' : IsIotaPure ι q β (z' : k)) : iotaWeight ι q ((z / z' : kˣ) : k) = 0 := by
  rw [Units.val_div_eq_div_val, iotaWeight_div z.ne_zero z'.ne_zero, (isIotaPure_iff.mp hz).2,
    (isIotaPure_iff.mp hz').2, sub_self]

/-- **`ι`-purity of weight zero.** Let `V` be a faithful representation of `G` with `V ∘ σ`
semisimple, and let `g` be `ι`-pure of some weight on each irreducible subrepresentation of `V ∘ σ`.
If the image of `σ` lies in no Levi subgroup of a nontrivial cocharacter, then `σ g` is `ι`-pure of
weight zero on every representation of `G`. -/
theorem isIotaPure_zero_of_forall_range_le_levi_imp_eq_trivialCocharacter
    (hσ : ∀ l : H →ₐc[k] LaurentPolynomial k, σ.range ≤ levi k l → l = trivialCocharacter k H)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hss : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    (hg : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      Representation.IsIrreducible τ.toRepresentation → ∃ β : ℝ, ∀ μ : k,
        End.HasEigenvalue (τ.toRepresentation g) μ → IsIotaPure ι q β μ)
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] {μ : k}
    (hμ : (Comodule.basePointsRepresentation (R := k) (H := H) M (σ g)).HasEigenvalue μ) :
    IsIotaPure ι q 0 μ := by
  obtain ⟨U, hU, hmem⟩ := exists_powSaturated_mem_iff_iotaWeight_eq_zero ι q
  obtain ⟨z, rfl⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue hμ
  refine isIotaPure_iff.mpr ⟨(z : kˣ).ne_zero, (hmem z).mp ?_⟩
  refine eigenvalueSubgroup_le_of_forall_range_le_levi_imp_eq_trivialCocharacter hσ hV hss hU
    (fun τ hτ x x' hx hx' ↦ ?_) z.property
  obtain ⟨β, hβ⟩ := hg τ hτ
  exact (hmem _).mpr (iotaWeight_div_eq_zero (hβ _ hx) (hβ _ hx'))

/-- **A common `ι`-weight on a simple representation.** Let `V` be a faithful representation of `G`
with `V ∘ σ` semisimple, and let `g` be `ι`-pure of some weight on each irreducible
subrepresentation of `V ∘ σ`. If every cocharacter whose Levi subgroup contains the image of `σ` has
all of `G` as its dynamic parabolic, then `σ g` is `ι`-pure of some weight on each simple
representation of `G`. -/
theorem exists_isIotaPure_of_forall_range_le_levi_imp_eq_bot
    (hσ : ∀ l : H →ₐc[k] LaurentPolynomial k, σ.range ≤ levi k l →
      parabolicDefiningHopfIdeal l = ⊥)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hss : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    (hg : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      Representation.IsIrreducible τ.toRepresentation → ∃ β : ℝ, ∀ μ : k,
        End.HasEigenvalue (τ.toRepresentation g) μ → IsIotaPure ι q β μ)
    (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M]
    [IsSimpleOrder (Subcomodule k H M)] :
    ∃ β : ℝ, ∀ μ : k,
      (Comodule.basePointsRepresentation (R := k) (H := H) M (σ g)).HasEigenvalue μ →
        IsIotaPure ι q β μ := by
  obtain ⟨U, hU, hmem⟩ := exists_powSaturated_mem_iff_iotaWeight_eq_zero ι q
  by_cases h : ∃ μ, (Comodule.basePointsRepresentation (R := k) (H := H) M (σ g)).HasEigenvalue μ
  · obtain ⟨μ₀, hμ₀⟩ := h
    refine ⟨iotaWeight ι q μ₀, fun μ hμ ↦ ?_⟩
    obtain ⟨z₀, rfl⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue hμ₀
    obtain ⟨z, rfl⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue hμ
    refine isIotaPure_iff.mpr ⟨(z : kˣ).ne_zero, ?_⟩
    have h := (hmem _).mp <| div_mem_of_forall_range_le_levi_imp_eq_bot hσ hV hss hU
      (fun τ hτ x x' hx hx' ↦ (hmem _).mpr <| (hg τ hτ).elim fun β hβ ↦
        iotaWeight_div_eq_zero (hβ _ hx) (hβ _ hx')) hμ hμ₀
    rwa [Units.val_div_eq_div_val, iotaWeight_div (Units.ne_zero _) (Units.ne_zero _),
      sub_eq_zero] at h
  · exact ⟨0, fun μ hμ ↦ (h ⟨μ, hμ⟩).elim⟩

end Iota

section WeilNumber

variable [Algebra ℚ k] {q : ℝ}

omit [IsAlgClosed k] in
/-- For `q > 1` the Weil `q`-numbers of weight zero form a saturated subgroup. -/
private theorem exists_powSaturated_mem_iff_isWeilNumber_zero (hq : 1 < q) :
    ∃ U : Subgroup kˣ, U.PowSaturated ∧ ∀ z : kˣ, z ∈ U ↔ IsWeilNumber q 0 (z : k) := by
  refine ⟨{ carrier := {z | IsWeilNumber q 0 (z : k)}
            one_mem' := by simpa using isWeilNumber_one hq
            mul_mem' := fun hz hz' ↦ by simpa using hz.mul hz'
            inv_mem' := fun hz ↦ by simpa using hz.inv }, fun n z hz ↦ ?_, fun z ↦ Iff.rfl⟩
  refine or_iff_not_imp_left.mpr fun hn ↦ (isWeilNumber_zero_pow_iff hn).mp ?_
  simpa using hz

omit [IsAlgClosed k] in
/-- If a scalar multiple of an endomorphism is pure of weight zero, then the ratio of any two of its
eigenvalues is a Weil number of weight zero. -/
private theorem isWeilNumber_zero_div {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {F : End k W} {c : kˣ} (hF : IsPure q 0 ((c : k) • F)) {z z' : kˣ}
    (hz : F.HasEigenvalue (z : k)) (hz' : F.HasEigenvalue (z' : k)) :
    IsWeilNumber q 0 ((z / z' : kˣ) : k) := by
  have h {x : kˣ} (hx : F.HasEigenvalue (x : k)) : IsWeilNumber q 0 ((c : k) * x) :=
    hF.isWeilNumber_of_hasEigenvalue
      ((End.hasEigenvalue_smul_iff F (.of_ne_zero c.ne_zero) _).mpr hx)
  have h' := (h hz).mul (h hz').inv
  rwa [neg_zero, add_zero, ← div_eq_mul_inv, mul_div_mul_left _ _ c.ne_zero,
    ← Units.val_div_eq_div_val] at h'

/-- **Purity of weight zero.** Let `V` be a faithful representation of `G` with `V ∘ σ` semisimple,
and suppose that on each irreducible subrepresentation of `V ∘ σ` a scalar multiple of the action of
`g` is pure of weight zero. If the image of `σ` lies in no Levi subgroup of a nontrivial
cocharacter, then `σ g` is pure of weight zero on every finite-dimensional representation of `G`. -/
theorem isPure_zero_of_forall_range_le_levi_imp_eq_trivialCocharacter [FiniteDimensional k V]
    (hq : 1 < q)
    (hσ : ∀ l : H →ₐc[k] LaurentPolynomial k, σ.range ≤ levi k l → l = trivialCocharacter k H)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hss : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    (hg : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      Representation.IsIrreducible τ.toRepresentation →
        ∃ c : kˣ, IsPure q 0 ((c : k) • τ.toRepresentation g))
    (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] :
    IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) M (σ g)) := by
  obtain ⟨U, hU, hmem⟩ := exists_powSaturated_mem_iff_isWeilNumber_zero (k := k) hq
  refine isPure_iff_forall_hasEigenvalue.mpr fun μ hμ ↦ ?_
  obtain ⟨z, rfl⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue hμ
  exact (hmem z).mp <| eigenvalueSubgroup_le_of_forall_range_le_levi_imp_eq_trivialCocharacter hσ hV
    hss hU (fun τ hτ x x' hx hx' ↦ (hmem _).mpr <|
      (hg τ hτ).elim fun c hc ↦ isWeilNumber_zero_div hc hx hx') z.property

/-- **Purity up to a scalar on a simple representation.** Let `V` be a faithful representation of
`G` with `V ∘ σ` semisimple, and suppose that on each irreducible subrepresentation of `V ∘ σ` a
scalar multiple of the action of `g` is pure of weight zero. If every cocharacter whose Levi
subgroup contains the image of `σ` has all of `G` as its dynamic parabolic, then on each
finite-dimensional simple representation of `G` a scalar multiple of the action of `σ g` is pure of
weight zero. -/
theorem exists_isPure_zero_smul_of_forall_range_le_levi_imp_eq_bot [FiniteDimensional k V]
    (hq : 1 < q)
    (hσ : ∀ l : H →ₐc[k] LaurentPolynomial k, σ.range ≤ levi k l →
      parabolicDefiningHopfIdeal l = ⊥)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hss : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    (hg : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      Representation.IsIrreducible τ.toRepresentation →
        ∃ c : kˣ, IsPure q 0 ((c : k) • τ.toRepresentation g))
    (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M]
    [IsSimpleOrder (Subcomodule k H M)] :
    ∃ c : kˣ, IsPure q 0
      ((c : k) • Comodule.basePointsRepresentation (R := k) (H := H) M (σ g)) := by
  obtain ⟨U, hU, hmem⟩ := exists_powSaturated_mem_iff_isWeilNumber_zero (k := k) hq
  have := Comodule.nontrivial_of_isSimpleOrder k H M
  obtain ⟨μ₀, hμ₀⟩ := End.exists_eigenvalue
    (Comodule.basePointsRepresentation (R := k) (H := H) M (σ g))
  obtain ⟨z₀, rfl⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue hμ₀
  refine ⟨(z₀ : kˣ)⁻¹, isPure_iff_forall_hasEigenvalue.mpr fun μ hμ ↦ ?_⟩
  rw [End.hasEigenvalue_smul_iff_div _ (Units.ne_zero _)] at hμ
  obtain ⟨z, hz⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue hμ
  rw [← hz] at hμ
  have h := (hmem _).mp <| div_mem_of_forall_range_le_levi_imp_eq_bot hσ hV hss hU
    (fun τ hτ x x' hx hx' ↦ (hmem _).mpr <|
      (hg τ hτ).elim fun c hc ↦ isWeilNumber_zero_div hc hx hx') hμ hμ₀
  rw [Units.val_div_eq_div_val, hz] at h
  simpa using h

/-- **Purity of weight zero at a family of elements.** Let `V` be a faithful representation of `G`
with `V ∘ σ` semisimple, such that each irreducible subrepresentation of `V ∘ σ` is the twist by a
character of a representation that is pure of weight zero at every `Φ x`, relative to `q ^ d x`. If
the image of `σ` lies in no Levi subgroup of a nontrivial cocharacter, then every finite-dimensional
representation of `G` is pure of weight zero at every `σ (Φ x)`. -/
theorem isPure_zero_of_forall_isPure_zero_charTwist [FiniteDimensional k V]
    (hq : 1 < q)
    (hσ : ∀ l : H →ₐc[k] LaurentPolynomial k, σ.range ≤ levi k l → l = trivialCocharacter k H)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hss : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    {X : Type*} {Φ : X → Γ} {d : X → ℕ+}
    (hΦ : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      Representation.IsIrreducible τ.toRepresentation → ∃ χ : Γ →* kˣ,
        ∀ x, IsPure (q ^ (d x : ℕ)) 0 (Representation.charTwist χ⁻¹ τ.toRepresentation (Φ x)))
    (x : X) (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] :
    IsPure (q ^ (d x : ℕ)) 0 (Comodule.basePointsRepresentation (R := k) (H := H) M (σ (Φ x))) :=
  isPure_zero_of_forall_range_le_levi_imp_eq_trivialCocharacter (one_lt_pow₀ hq (d x).ne_zero) hσ
    hV hss (fun τ hτ ↦ (hΦ τ hτ).elim fun χ hχ ↦ ⟨χ⁻¹ (Φ x), by
      simpa only [Representation.charTwist_apply] using hχ x⟩) M

end WeilNumber

end HopfAlgebra

namespace semisimpleCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {V : Type u}
  [AddCommGroup V] [Module k V] [Comodule k H V] {Γ : Type*} [Group Γ]
  {σ : Γ →* WithConv (H →ₐ[k] k)}

/-- **`ι`-purity of weight zero for a semisimple group.** Let `G` be semisimple, let `V` be a
faithful representation of `G` with `V ∘ σ` semisimple, and let `g` be `ι`-pure of some weight on
each irreducible subrepresentation of `V ∘ σ`. If the image of `σ` lies in no proper Levi subgroup,
then `σ g` is `ι`-pure of weight zero on every representation of `G`. -/
theorem isIotaPure_zero_of_forall_exists_isIotaPure (hH : semisimpleCommHopfAlgProperty k H)
    {ι : k →+* ℂ} {q : ℝ} {g : Γ}
    (hσ : ∀ l : H →ₐc[k] LaurentPolynomial k, σ.range ≤ levi k l →
      parabolicDefiningHopfIdeal l = ⊥)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hss : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    (hg : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      Representation.IsIrreducible τ.toRepresentation → ∃ β : ℝ, ∀ μ : k,
        End.HasEigenvalue (τ.toRepresentation g) μ → IsIotaPure ι q β μ)
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] {μ : k}
    (hμ : (Comodule.basePointsRepresentation (R := k) (H := H) M (σ g)).HasEigenvalue μ) :
    IsIotaPure ι q 0 μ :=
  HopfAlgebra.isIotaPure_zero_of_forall_range_le_levi_imp_eq_trivialCocharacter
    (fun l hl ↦ hH.eq_trivialCocharacter_of_parabolicDefiningHopfIdeal_eq_bot (hσ l hl)) hV hss hg
    hμ

/-- **Purity of weight zero for a semisimple group.** Let `G` be semisimple, let `V` be a faithful
representation of `G` with `V ∘ σ` semisimple, and suppose that each irreducible subrepresentation
of `V ∘ σ` is the twist by a character of a representation that is pure of weight zero at every
`Φ x`, relative to `q ^ d x`. If the image of `σ` lies in no proper Levi subgroup, then every
finite-dimensional representation of `G` is pure of weight zero at every `σ (Φ x)`. -/
theorem isPure_zero_of_forall_isPure_zero_charTwist (hH : semisimpleCommHopfAlgProperty k H)
    [Algebra ℚ k] [FiniteDimensional k V] {q : ℝ} (hq : 1 < q)
    (hσ : ∀ l : H →ₐc[k] LaurentPolynomial k, σ.range ≤ levi k l →
      parabolicDefiningHopfIdeal l = ⊥)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (hss : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ))
    {X : Type*} {Φ : X → Γ} {d : X → ℕ+}
    (hΦ : ∀ τ : Subrepresentation ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp σ),
      Representation.IsIrreducible τ.toRepresentation → ∃ χ : Γ →* kˣ,
        ∀ x, IsPure (q ^ (d x : ℕ)) 0 (Representation.charTwist χ⁻¹ τ.toRepresentation (Φ x)))
    (x : X) (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] :
    IsPure (q ^ (d x : ℕ)) 0 (Comodule.basePointsRepresentation (R := k) (H := H) M (σ (Φ x))) :=
  HopfAlgebra.isPure_zero_of_forall_isPure_zero_charTwist hq
    (fun l hl ↦ hH.eq_trivialCocharacter_of_parabolicDefiningHopfIdeal_eq_bot (hσ l hl)) hV hss hΦ
    x M

end semisimpleCommHopfAlgProperty

end TauCeti
