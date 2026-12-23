/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Basic
public import TauCeti.NumberTheory.HeckeRing.Product.Factor
public import TauCeti.NumberTheory.HeckeRing.Product.Pi
public import TauCeti.NumberTheory.LocalField.Padic

import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Commutativity
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.NumberTheory.Padics.UnitFiltration

/-!
# Spherical Hecke rings of unitary similitude groups at a split prime

Let `q` be a prime at which a unitary similitude group `G`, with similitude character `c` and
unitary group `G⁰ = ker c`, splits completely. In split coordinates, for a finite set `W` of places
and the rank `m`,

* `G(ℚ_q) = ∏_{w ∈ W} GL_m(ℚ_q) × ℚ_qˣ`, with `c` the last coordinate,
* `G⁰(ℚ_q) = ∏_{w ∈ W} GL_m(ℚ_q)`,

and the hyperspecial subgroups are `G(ℤ_q) = ∏_w GL_m(ℤ_q) × ℤ_qˣ` and
`G⁰(ℤ_q) = ∏_w GL_m(ℤ_q)`. This file describes the Hecke rings of these pairs, with coefficients in
a commutative semiring `R`.

* Both are commutative, and that of `G⁰` is the tensor product over `W` of the spherical Hecke
  rings of `GL_m(ℚ_q)`.
* The functions on `G(ℚ_q)` supported on elements of unit similitude form a subalgebra, and
  restriction of functions to `G⁰(ℚ_q)` is an isomorphism from it to the Hecke ring of `G⁰`.
* The double coset `U_q` of `(1, q)` is a unit, and the Hecke ring of `G` is the Laurent polynomial
  algebra in `U_q` over that of `G⁰`.
* Inversion `g ↦ g⁻¹` preserves the subalgebra of unit similitude, commutes with restriction to
  `G⁰`, and sends `U_q` to `U_q⁻¹`.

Restriction of functions to `G⁰(ℚ_q)` sends `U_q` and `U_q⁻¹` to `0`
(`similitudeUnit_apply_mk_one`, `similitudeUnit_inv_apply_mk_one`), and their product `1` to `1`. So
it is not multiplicative on the whole Hecke ring of `G` when `R` is nontrivial.

For `W` empty or `m = 0` the group `G⁰(ℚ_q)` is trivial, its Hecke ring is `R`
(`HeckeCosetModule.algEquivOfSubsingleton`), and the Hecke ring of `G` is the Laurent polynomial
algebra over `R`.

## Main definitions

* `HeckeRing.UnitarySimilitude.unitaryInt`, `HeckeRing.UnitarySimilitude.similitudeInt`: the
  hyperspecial subgroups `G⁰(ℤ_q)` and `G(ℤ_q)`.
* `HeckeRing.UnitarySimilitude.piUnitaryAlgEquiv`: the Hecke ring of `G⁰` as a tensor product.
* `HeckeRing.UnitarySimilitude.unitSimilitude`: the functions supported on unit similitudes.
* `HeckeRing.UnitarySimilitude.restrictAlgEquiv`: restriction to `G⁰`.
* `HeckeRing.UnitarySimilitude.similitudeUnit`: the unit `U_q`.
* `HeckeRing.UnitarySimilitude.laurentAlgEquiv`: the Laurent presentation.

## Main results

* `HeckeRing.UnitarySimilitude.mul_comm_unitary`,
  `HeckeRing.UnitarySimilitude.mul_comm_similitude`: both Hecke rings are commutative.
* `HeckeRing.UnitarySimilitude.mem_unitSimilitude_iff`: the subalgebra is characterized by support.
* `HeckeRing.UnitarySimilitude.laurentAlgEquiv_coe_unitSimilitude`,
  `HeckeRing.UnitarySimilitude.laurentAlgEquiv_similitudeUnit`: the Laurent presentation on the
  subalgebra and on `U_q`.
* `HeckeRing.UnitarySimilitude.inv_similitudeUnit`: inversion sends `U_q` to `U_q⁻¹`.

## References

* A. Caraiani, P. Scholze, *On the generic part of the cohomology of non-compact unitary Shimura
  varieties*, arXiv:1909.01898v2, §2.1 and §5.1.
-/

public section

open Matrix Subgroup TauCeti
open scoped HeckeCosetModule LaurentPolynomial TensorProduct

namespace HeckeRing.UnitarySimilitude

variable (W : Type*) (m q : ℕ) [Fact q.Prime]

/-- The unitary group `G⁰(ℚ_q) = ∏_{w ∈ W} GL_m(ℚ_q)` at a split prime. -/
abbrev Unitary := W → GL (Fin m) ℚ_[q]

/-- The similitude group `G(ℚ_q) = ∏_{w ∈ W} GL_m(ℚ_q) × ℚ_qˣ` at a split prime. The last
coordinate is the similitude character. -/
abbrev Similitude := Unitary W m q × ℚ_[q]ˣ

/-- The integral points `G⁰(ℤ_q) = ∏_{w ∈ W} GL_m(ℤ_q)`. -/
noncomputable abbrev unitaryInt : Subgroup (Unitary W m q) :=
  Subgroup.pi Set.univ fun _ ↦ GLPadicInt (Fin m) q

/-- The subgroup `ℤ_qˣ` of `ℚ_qˣ`. -/
noncomputable abbrev padicIntUnits : Subgroup ℚ_[q]ˣ :=
  (Units.map (algebraMap ℤ_[q] ℚ_[q]).toMonoidHom).range

/-- The integral points `G(ℤ_q) = ∏_{w ∈ W} GL_m(ℤ_q) × ℤ_qˣ`. -/
noncomputable abbrev similitudeInt : Subgroup (Similitude W m q) :=
  (unitaryInt W m q).prod (padicIntUnits q)

variable {q} in
/-- An element of `ℚ_qˣ` lies in `ℤ_qˣ` exactly when its norm is `1`. -/
theorem mem_padicIntUnits_iff {x : ℚ_[q]ˣ} : x ∈ padicIntUnits q ↔ ‖(x : ℚ_[q])‖ = 1 := by
  refine ⟨?_, fun hx ↦ ⟨PadicInt.mkUnits hx, Units.ext (PadicInt.mkUnits_eq hx)⟩⟩
  rintro ⟨u, rfl⟩
  exact PadicInt.norm_units u

/-- The prime `q` is not in `ℤ_qˣ`. -/
theorem padicPrimeUnit_notMem_padicIntUnits : padicPrimeUnit q ∉ padicIntUnits q := by
  rw [mem_padicIntUnits_iff, coe_padicPrimeUnit, Padic.norm_p]
  exact inv_ne_one.mpr (Nat.cast_ne_one.mpr (Fact.out : q.Prime).ne_one)

/-- `ℤ_qˣ` is the kernel of the normalized valuation of `ℚ_q`. -/
theorem ker_normalizedValuation_eq_padicIntUnits :
    (normalizedValuation ℚ_[q]).ker = padicIntUnits q := by
  ext x
  rw [ker_normalizedValuation, Padic.mem_unitFiltration_zero_iff_norm_eq_one,
    mem_padicIntUnits_iff]

variable {W m q} in
/-- An element of `G(ℚ_q)` is integral exactly when every `GL_m`-coordinate is integral and the
similitude is a unit. For `W` empty or `m = 0` the first condition holds vacuously. -/
theorem mem_similitudeInt_iff {g : Similitude W m q} :
    g ∈ similitudeInt W m q ↔ (∀ w, g.1 w ∈ GLPadicInt (Fin m) q) ∧ ‖(g.2 : ℚ_[q])‖ = 1 := by
  rw [mem_prod, mem_padicIntUnits_iff, mem_pi]
  simp

variable [Finite W] (R : Type*) [CommSemiring R]

/-- The spherical Hecke ring of `G⁰(ℚ_q)`. -/
abbrev UnitaryHeckeRing := 𝕋 (⊤ : Submonoid (Unitary W m q)) (unitaryInt W m q) R

/-- The spherical Hecke ring of `G(ℚ_q)`. -/
abbrev SimilitudeHeckeRing := 𝕋 (⊤ : Submonoid (Similitude W m q)) (similitudeInt W m q) R

/-- **The spherical Hecke ring of the unitary group at a split prime is commutative.** -/
theorem mul_comm_unitary (f g : UnitaryHeckeRing W m q R) : f * g = g * f :=
  HeckeCosetModule.mul_comm_top_pi R (fun _ ↦ GLn.mul_comm_padicRationalHeckeRing m q R) f g

/-- **The spherical Hecke ring of the similitude group at a split prime is commutative.** -/
theorem mul_comm_similitude (f g : SimilitudeHeckeRing W m q R) : f * g = g * f :=
  HeckeCosetModule.mul_comm_top_prod R (mul_comm_unitary W m q R)
    (HeckeCosetModule.mul_comm_of_commGroup R (padicIntUnits q)) f g

/-- **The spherical Hecke ring of the unitary group at a split prime is the tensor product over
`W` of the spherical Hecke rings of `GL_m(ℚ_q)`.** -/
noncomputable def piUnitaryAlgEquiv [Fintype W] :
    (⨂[R] _ : W, 𝕋 (⊤ : Submonoid (GL (Fin m) ℚ_[q])) (GLPadicInt (Fin m) q) R) ≃ₐ[R]
      UnitaryHeckeRing W m q R :=
  HeckeCosetModule.piTensorTopAlgEquiv R

/-- `piUnitaryAlgEquiv` sends the tensor of the double cosets of the `g w` to the double coset of
`g`. -/
@[simp]
theorem piUnitaryAlgEquiv_tprod_single_mk [Fintype W]
    (g : W → (⊤ : Submonoid (GL (Fin m) ℚ_[q]))) (a : W → R) :
    piUnitaryAlgEquiv W m q R (⨂ₜ[R] w, HeckeCosetModule.single R
        (HeckeCoset.mk (GLPadicInt (Fin m) q) (GLPadicInt (Fin m) q) (g w)) (a w)) =
      HeckeCosetModule.single R (HeckeCoset.mk (unitaryInt W m q) (unitaryInt W m q)
        ⟨fun w ↦ g w, Submonoid.mem_top _⟩) (∏ w, a w) :=
  HeckeCosetModule.piTensorTopAlgEquiv_tprod_single_mk R g a

/-! ### The subalgebra of functions supported on unit similitudes -/

/-- **The functions on `G(ℚ_q)` supported on elements of unit similitude**, as a subalgebra of the
spherical Hecke ring; see `mem_unitSimilitude_iff`. -/
noncomputable abbrev unitSimilitude : Subalgebra R (SimilitudeHeckeRing W m q R) :=
  HeckeCosetModule.leftFactor (unitaryInt W m q) (padicIntUnits q) R

variable {W m q R} in
/-- `unitSimilitude` consists of the functions that vanish at every element whose similitude is not
a unit. -/
theorem mem_unitSimilitude_iff {F : SimilitudeHeckeRing W m q R} :
    F ∈ unitSimilitude W m q R ↔ ∀ g : (⊤ : Submonoid (Similitude W m q)),
      ‖(g.val.2 : ℚ_[q])‖ ≠ 1 →
        F (HeckeCoset.mk (similitudeInt W m q) (similitudeInt W m q) g) = 0 := by
  simp only [HeckeCosetModule.mem_leftFactor_iff, mem_padicIntUnits_iff, ne_eq]

/-- **Restriction of functions to `G⁰(ℚ_q)` is an isomorphism** from the functions supported on
unit similitudes to the spherical Hecke ring of `G⁰`. -/
noncomputable def restrictAlgEquiv : unitSimilitude W m q R ≃ₐ[R] UnitaryHeckeRing W m q R :=
  HeckeCosetModule.leftFactorAlgEquiv (unitaryInt W m q) (padicIntUnits q) R

/-- `restrictAlgEquiv` restricts functions to `G⁰(ℚ_q)`. -/
@[simp]
theorem restrictAlgEquiv_apply_mk (F : unitSimilitude W m q R)
    (g : (⊤ : Submonoid (Unitary W m q))) :
    restrictAlgEquiv W m q R F (HeckeCoset.mk (unitaryInt W m q) (unitaryInt W m q) g) =
      (F : SimilitudeHeckeRing W m q R)
        (HeckeCoset.mk (similitudeInt W m q) (similitudeInt W m q)
          ⟨(g, 1), Submonoid.mem_top _⟩) :=
  HeckeCosetModule.leftFactorAlgEquiv_apply_mk R F g

/-- **Restriction to `G⁰(ℚ_q)` commutes with the involutions induced by inversion.** -/
theorem restrictAlgEquiv_inv (F : unitSimilitude W m q R) :
    restrictAlgEquiv W m q R
        ⟨(HeckeAntiInvolution.inv (similitudeInt W m q)).heckeLinearEquiv R F,
          (HeckeCosetModule.inv_mem_leftFactor_iff R).mpr F.property⟩ =
      (HeckeAntiInvolution.inv (unitaryInt W m q)).heckeLinearEquiv R
        (restrictAlgEquiv W m q R F) :=
  HeckeCosetModule.leftFactorAlgEquiv_inv R F

/-! ### The unit `U_q` and the Laurent presentation -/

omit [Finite W] in
/-- The element `(1, q)` of `G(ℚ_q)`, of similitude `q`, is central. -/
theorem one_padicPrimeUnit_mem_normalizer :
    ((1, padicPrimeUnit q) : Similitude W m q) ∈
      normalizer (similitudeInt W m q : Set (Similitude W m q)) := by
  refine mem_normalizer_iff.mpr fun h ↦ ?_
  rw [show (1, padicPrimeUnit q) * h * (1, padicPrimeUnit q)⁻¹ = h from
    Prod.ext (by simp) (by simp [mul_comm (padicPrimeUnit q)])]

/-- **The unit `U_q`** of the spherical Hecke ring of the similitude group: the double coset of
`(1, q)`, of similitude `q`. -/
noncomputable def similitudeUnit : (SimilitudeHeckeRing W m q R)ˣ :=
  HeckeCosetModule.unitOfMemNormalizer R (Submonoid.mem_top (1, padicPrimeUnit q))
    (Submonoid.mem_top _) (one_padicPrimeUnit_mem_normalizer W m q)

/-- The underlying element of `U_q` is the double coset of `(1, q)`. -/
theorem val_similitudeUnit :
    (similitudeUnit W m q R : SimilitudeHeckeRing W m q R) =
      HeckeCosetModule.single R (HeckeCoset.mk (similitudeInt W m q) (similitudeInt W m q)
        ⟨(1, padicPrimeUnit q), Submonoid.mem_top _⟩) 1 :=
  HeckeCosetModule.val_unitOfMemNormalizer R _ _ _

/-- The underlying element of `U_q⁻¹` is the double coset of `(1, q⁻¹)`. -/
theorem val_inv_similitudeUnit :
    (↑(similitudeUnit W m q R)⁻¹ : SimilitudeHeckeRing W m q R) =
      HeckeCosetModule.single R (HeckeCoset.mk (similitudeInt W m q) (similitudeInt W m q)
        ⟨(1, (padicPrimeUnit q)⁻¹), Submonoid.mem_top _⟩) 1 := by
  rw [similitudeUnit, HeckeCosetModule.val_inv_unitOfMemNormalizer]
  exact congrArg (HeckeCosetModule.single R · 1)
    (HeckeCoset.mk_congr_val (Prod.ext inv_one rfl))

/-- **The involution induced by inversion sends `U_q` to `U_q⁻¹`.** -/
@[simp]
theorem inv_similitudeUnit :
    (HeckeAntiInvolution.inv (similitudeInt W m q)).heckeLinearEquiv R
        (similitudeUnit W m q R : SimilitudeHeckeRing W m q R) =
      ↑(similitudeUnit W m q R)⁻¹ := by
  rw [val_similitudeUnit, HeckeAntiInvolution.heckeLinearEquiv_single,
    HeckeAntiInvolution.onHeckeCoset_mk, similitudeUnit,
    HeckeCosetModule.val_inv_unitOfMemNormalizer]
  exact congrArg (HeckeCosetModule.single R · 1)
    (HeckeCoset.mk_congr_val (HeckeAntiInvolution.inv_bar _ _))

/-- **The Laurent presentation**: the spherical Hecke ring of the similitude group at a split prime
is the Laurent polynomial algebra over that of the unitary group. The variable is `U_q`
(`laurentAlgEquiv_similitudeUnit`), and the constants are the functions supported on unit
similitudes (`laurentAlgEquiv_coe_unitSimilitude`). -/
noncomputable def laurentAlgEquiv :
    SimilitudeHeckeRing W m q R ≃ₐ[R] (UnitaryHeckeRing W m q R)[T;T⁻¹] :=
  HeckeCosetModule.prodLaurentAlgEquiv R (normalizedValuation_surjective (K := ℚ_[q]))
    (ker_normalizedValuation_eq_padicIntUnits q)

/-- `laurentAlgEquiv` sends the double coset of `(g, x)` to that of `g` times `T ^ v(x)`, for `v`
the `q`-adic valuation. -/
@[simp]
theorem laurentAlgEquiv_single_mk (g : (⊤ : Submonoid (Similitude W m q))) (a : R) :
    laurentAlgEquiv W m q R (HeckeCosetModule.single R
        (HeckeCoset.mk (similitudeInt W m q) (similitudeInt W m q) g) a) =
      LaurentPolynomial.C (HeckeCosetModule.single R
        (HeckeCoset.mk (unitaryInt W m q) (unitaryInt W m q)
          ⟨g.val.1, Submonoid.mem_top _⟩) a) *
        LaurentPolynomial.T (g.val.2 : ℚ_[q]).valuation := by
  rw [← Padic.toAdd_normalizedValuation_eq_valuation]
  exact HeckeCosetModule.prodLaurentAlgEquiv_single_mk R _ _ g a

/-- **`laurentAlgEquiv` sends `U_q` to the variable `T`.** -/
@[simp]
theorem laurentAlgEquiv_similitudeUnit :
    laurentAlgEquiv W m q R (similitudeUnit W m q R : SimilitudeHeckeRing W m q R) =
      LaurentPolynomial.T 1 := by
  rw [val_similitudeUnit, laurentAlgEquiv_single_mk, coe_padicPrimeUnit, Padic.valuation_p]
  exact (congrArg (· * _) (map_one LaurentPolynomial.C)).trans (one_mul _)

/-- **`laurentAlgEquiv` sends a function supported on unit similitudes to the constant given by its
restriction to `G⁰(ℚ_q)`.** -/
@[simp]
theorem laurentAlgEquiv_coe_unitSimilitude (F : unitSimilitude W m q R) :
    laurentAlgEquiv W m q R F = LaurentPolynomial.C (restrictAlgEquiv W m q R F) := by
  conv_lhs => rw [← HeckeCosetModule.inlAlgHom_leftFactorAlgEquiv R F]
  exact HeckeCosetModule.prodLaurentAlgEquiv_inlAlgHom R _ _ _

/-! ### Restriction of `U_q` and `U_q⁻¹` to the unitary group -/

/-- **`U_q` restricts to `0` on `G⁰(ℚ_q)`**, although it is a unit. -/
theorem similitudeUnit_apply_mk_one (g : (⊤ : Submonoid (Unitary W m q))) :
    (similitudeUnit W m q R : SimilitudeHeckeRing W m q R)
      (HeckeCoset.mk (similitudeInt W m q) (similitudeInt W m q)
        ⟨(g, 1), Submonoid.mem_top _⟩) = 0 := by
  rw [val_similitudeUnit]
  exact HeckeCosetModule.single_mk_apply_mk_one_of_notMem R (padicPrimeUnit_notMem_padicIntUnits q)
    1 g

/-- **`U_q⁻¹` restricts to `0` on `G⁰(ℚ_q)`.** So restriction of functions sends `U_q` and `U_q⁻¹`
to `0` but their product `1` to `1`: when `R` is nontrivial, it is not multiplicative on the whole
Hecke ring. -/
theorem similitudeUnit_inv_apply_mk_one (g : (⊤ : Submonoid (Unitary W m q))) :
    (↑(similitudeUnit W m q R)⁻¹ : SimilitudeHeckeRing W m q R)
      (HeckeCoset.mk (similitudeInt W m q) (similitudeInt W m q)
        ⟨(g, 1), Submonoid.mem_top _⟩) = 0 := by
  rw [val_inv_similitudeUnit]
  exact HeckeCosetModule.single_mk_apply_mk_one_of_notMem R
    (fun h ↦ padicPrimeUnit_notMem_padicIntUnits q (inv_mem_iff.mp h)) 1 g

/-- `U_q` is not supported on unit similitudes. -/
theorem similitudeUnit_notMem_unitSimilitude [Nontrivial R] :
    (similitudeUnit W m q R : SimilitudeHeckeRing W m q R) ∉ unitSimilitude W m q R := by
  rw [val_similitudeUnit, HeckeCosetModule.single_mk_mem_leftFactor_iff R one_ne_zero]
  exact padicPrimeUnit_notMem_padicIntUnits q

end HeckeRing.UnitarySimilitude
