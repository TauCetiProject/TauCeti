/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Field.Equiv
import TauCeti.Algebra.QuadraticAlgebra.Basic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.Quotient.EquivOfEqKer
import TauCeti.RingTheory.Ideal.Quotient.KerEquiv

/-!
# Ideals of a quadratic algebra extended from the coefficients

Let `R` be a commutative semiring and `I` an ideal of `R`. The extension of `I` to
`QuadraticAlgebra R a b` consists of the elements whose two coordinates lie in `I`: as an
`R`-submodule it is `I • ⊤` (`Ideal.smul_top_eq_map`), whose members are read off coordinatewise
in the basis `1, ω` (`Module.Basis.mem_smul_top_iff`). Consequently the kernel of a change of
coefficients `mapRingHom f a b` is the extension of the kernel of `f`.

Over a commutative ring `R`, this yields the quotient identification
`QuadraticAlgebra R a b ⧸ I R[ω] ≃+* QuadraticAlgebra (R ⧸ I) a b`
(`Ideal.quotientMapQuadraticAlgebraEquiv`) and the Dedekind–Kummer description of ideals
above an ideal `I` of `R`:

* `I R[ω]` is maximal exactly when `I` is maximal and `X² - b X - a` has no root modulo `I`
  (`QuadraticAlgebra.isMaximal_map_algebraMap_iff`);
* if `r ∈ R` is a root of `X² - b X - a` modulo `I`, then `I R[ω] + (ω - r)` is the kernel of the
  evaluation `R[ω] → R ⧸ I` sending `ω ↦ r` (`QuadraticAlgebra.ker_lift_algebraMap_eq`, stated for
  any `R`-algebra `B` in place of `R ⧸ I`), with quotient `R ⧸ I`
  (`QuadraticAlgebra.quotientMapSupSpanOmegaSubEquiv`) and membership criterion
  `x ∈ I R[ω] + (ω - r) ↔ x.re + x.im * r ∈ I` (`QuadraticAlgebra.mem_map_sup_span_omega_sub_iff`);
* for `r² - b r - a = p m`, the product `(p, ω - r)(p, ω - (b - r))` equals
  `(p) * ((p, 2r - b, m) R[ω] + (ω - r))`
  (`QuadraticAlgebra.span_pair_omega_sub_mul_span_pair_omega_sub`),
  so for a regular element `p` it equals `(p)` exactly when `(p, 2r - b, m) = ⊤`
  (`IsRegular.span_pair_omega_sub_mul_span_pair_omega_sub_eq_iff`);
* for a maximal ideal `M` of `R`, the prime ideals of `R[ω]` above `M` are `M R[ω]` (when
  `X² - b X - a` has no root modulo `M`) and `M R[ω] + (ω - r)` for roots `r` modulo `M`
  (`QuadraticAlgebra.isPrime_and_map_le_iff`).

`QuadraticAlgebra.mem_map_algebraMap_iff` and `QuadraticAlgebra.ker_mapRingHom` follow Mathlib's
polynomial analogues `Polynomial.mem_map_C_iff` and `Polynomial.ker_mapRingHom`, with the basis
`1, ω` of `QuadraticAlgebra R a b` in place of the monomial basis of `R[X]`.

The case `R = ℤ`, `I = (N)` is in `TauCeti.NumberTheory.QuadraticOrder.Reduction` (the quotient by
`N`), `TauCeti.NumberTheory.QuadraticOrder.CyclicQuotient` (the root ideals `(N, ω - r)`) and
`TauCeti.NumberTheory.QuadraticOrder.PrimeIdeal` (Dedekind's criterion and the primes above `N`).
The results here generalize those statements: the quotient and the root ideals, the coincidence of
conjugate root ideals, Dedekind's criterion, and the classification of primes. The two quotient
isomorphisms are stated for a surjective map out of `R`
(`QuadraticAlgebra.quotientEquivOfEqMapKer`, `QuadraticAlgebra.quotientAlgEquivOfEqMapKerSup`), so
that the versions for `R → R ⧸ I` and for `ℤ → ZMod N` are both special cases.

## Main results

* `QuadraticAlgebra.mem_map_algebraMap_iff`: the extension of an ideal `I` of `R` to
  `QuadraticAlgebra R a b` consists of the elements with both coordinates in `I`.
* `QuadraticAlgebra.ker_mapRingHom`: the kernel of `mapRingHom f a b` is the extension of the
  kernel of `f`.
* `QuadraticAlgebra.quotientEquivOfEqMapKer`: for a surjective `f : R →+* S` with kernel `I`,
  `QuadraticAlgebra R a b ⧸ I R[ω] ≃+* QuadraticAlgebra S (f a) (f b)`;
  `Ideal.quotientMapQuadraticAlgebraEquiv` is the case `S = R ⧸ I`.
* `QuadraticAlgebra.isMaximal_map_algebraMap_iff`: `I R[ω]` is maximal iff `I` is maximal and
  `X² - b X - a` has no root modulo `I`.
* `QuadraticAlgebra.ker_lift_algebraMap_eq`, `QuadraticAlgebra.quotientAlgEquivOfEqMapKerSup`: for
  an `R`-algebra `B` in which `r` is a root of `X² - b X - a`, the kernel of the evaluation `ω ↦ r`
  is `I R[ω] + (ω - r)`, where `I` is the kernel of `R → B`, and the quotient by it is `B` if
  `R → B` is surjective.
* `QuadraticAlgebra.quotientMapSupSpanOmegaSubEquiv` (the case `B = R ⧸ I`),
  `QuadraticAlgebra.mem_map_sup_span_omega_sub_iff`,
  `QuadraticAlgebra.map_sup_span_omega_sub_eq_iff`:
  characterization of the root ideal `I R[ω] + (ω - r)`.
* `Ideal.IsRadical.map_sup_span_omega_sub_eq_map_sup_span_omega_sub_iff`: coincidence of conjugate
  root ideals modulo a radical ideal.
* `IsRegular.span_pair_omega_sub_mul_span_pair_omega_sub_eq_iff`: Dedekind's criterion for
  a regular element `p` of `R`.
* `QuadraticAlgebra.map_sup_span_omega_sub_eq_top_iff`,
  `QuadraticAlgebra.isMaximal_map_sup_span_omega_sub_iff`,
  `QuadraticAlgebra.isPrime_map_sup_span_omega_sub_iff`: for every ideal `I` and every `r`,
  `I R[ω] + (ω - r)` is the unit ideal, maximal or prime exactly when `I + (r² - b r - a)` is.
* `QuadraticAlgebra.map_sup_span_omega_sub_eq_top_iff_notMem`,
  `QuadraticAlgebra.isMaximal_map_sup_span_omega_sub_iff_mem`,
  `QuadraticAlgebra.eq_or_eq_of_map_le`, `QuadraticAlgebra.isPrime_and_map_le_iff`: classification
  of prime ideals above a maximal ideal `M` of `R`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §5.B and §7.D.
* J. Neukirch, *Algebraic Number Theory*, Chapter I, Proposition 8.3.
-/

public section

namespace QuadraticAlgebra

section CommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {a b : R}

/-- **Extension of an ideal of the coefficients.** An element of `QuadraticAlgebra R a b` lies
in the ideal generated by an ideal `I` of `R` exactly when both of its coordinates lie in `I`. -/
theorem mem_map_algebraMap_iff {I : Ideal R} {z : QuadraticAlgebra R a b} :
    z ∈ I.map (algebraMap R (QuadraticAlgebra R a b)) ↔ z.re ∈ I ∧ z.im ∈ I := by
  rw [← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map, (basis a b).mem_smul_top_iff]
  simp [Fin.forall_fin_two]

/-- **The kernel of a change of coefficients.** The kernel of the coefficientwise map
`mapRingHom f a b` is the extension of the kernel of `f`. -/
theorem ker_mapRingHom (f : R →+* S) (a b : R) :
    RingHom.ker (mapRingHom f a b) =
      (RingHom.ker f).map (algebraMap R (QuadraticAlgebra R a b)) := by
  ext z
  rw [mem_map_algebraMap_iff, RingHom.mem_ker, QuadraticAlgebra.ext_iff]
  simp

/-- **Evaluation at a root coming from the coefficients.** Let `B` be an `R`-algebra in which the
image of `r : R` satisfies the defining relation of `QuadraticAlgebra R a b`. The evaluation
`ω ↦ r` sends `x` to the image of `x.re + x.im * r`. Not a simp lemma: its left-hand side is not in
simp normal form, since the generated simp lemma `lift_apply_apply` rewrites it first. -/
theorem lift_algebraMap_apply {B : Type*} [Ring B] [Algebra R B] {r : R}
    (hu : algebraMap R B r * algebraMap R B r = a • (1 : B) + b • algebraMap R B r)
    (x : QuadraticAlgebra R a b) :
    lift ⟨algebraMap R B r, hu⟩ x = algebraMap R B (x.re + x.im * r) := by
  simp [Algebra.smul_def]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {a b : R}

/-- **The quotient by the kernel of a change of coefficients.** For a surjective ring homomorphism
`f : R →+* S` and the ideal `J` of `QuadraticAlgebra R a b` extended from the kernel of `f`, the
coefficientwise map `mapRingHom f a b` induces a ring isomorphism
`QuadraticAlgebra R a b ⧸ J ≃+* QuadraticAlgebra S (f a) (f b)`. -/
noncomputable def quotientEquivOfEqMapKer {S : Type*} [CommSemiring S] {f : R →+* S}
    (hf : Function.Surjective f) {J : Ideal (QuadraticAlgebra R a b)}
    (hJ : J = (RingHom.ker f).map (algebraMap R (QuadraticAlgebra R a b))) :
    QuadraticAlgebra R a b ⧸ J ≃+* QuadraticAlgebra S (f a) (f b) :=
  RingHom.quotientEquivOfEqKer (mapRingHom_surjective f a b hf)
    (hJ.trans (ker_mapRingHom f a b).symm)

/-- `quotientEquivOfEqMapKer` sends the class of `z` to its image under `mapRingHom f a b`. -/
@[simp]
theorem quotientEquivOfEqMapKer_mk {S : Type*} [CommSemiring S] {f : R →+* S}
    (hf : Function.Surjective f) {J : Ideal (QuadraticAlgebra R a b)}
    (hJ : J = (RingHom.ker f).map (algebraMap R (QuadraticAlgebra R a b)))
    (z : QuadraticAlgebra R a b) :
    quotientEquivOfEqMapKer hf hJ (Ideal.Quotient.mk J z) = mapRingHom f a b z :=
  RingHom.quotientEquivOfEqKer_mk ..

/-- The inverse of `quotientEquivOfEqMapKer` sends an element with coordinates `f x` and `f y` to
the class of the element with coordinates `x` and `y`. -/
@[simp]
theorem quotientEquivOfEqMapKer_symm_mk {S : Type*} [CommSemiring S] {f : R →+* S}
    (hf : Function.Surjective f) {J : Ideal (QuadraticAlgebra R a b)}
    (hJ : J = (RingHom.ker f).map (algebraMap R (QuadraticAlgebra R a b))) (x y : R) :
    (quotientEquivOfEqMapKer hf hJ).symm ⟨f x, f y⟩ = Ideal.Quotient.mk J ⟨x, y⟩ := by
  rw [RingEquiv.symm_apply_eq, quotientEquivOfEqMapKer_mk]
  ext <;> simp

/-- **The quotient by an extended ideal.** Coefficientwise reduction modulo `I` induces a ring
isomorphism `QuadraticAlgebra R a b ⧸ I R[ω] ≃+* QuadraticAlgebra (R ⧸ I) a b`. -/
noncomputable def _root_.Ideal.quotientMapQuadraticAlgebraEquiv (I : Ideal R) :
    QuadraticAlgebra R a b ⧸ I.map (algebraMap R (QuadraticAlgebra R a b)) ≃+*
      QuadraticAlgebra (R ⧸ I) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) :=
  quotientEquivOfEqMapKer Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker])

/-- `Ideal.quotientMapQuadraticAlgebraEquiv` sends the class of `z` to its coordinatewise reduction
modulo `I`. -/
@[simp]
theorem _root_.Ideal.quotientMapQuadraticAlgebraEquiv_mk (I : Ideal R)
    (z : QuadraticAlgebra R a b) :
    I.quotientMapQuadraticAlgebraEquiv (Ideal.Quotient.mk _ z) =
      mapRingHom (Ideal.Quotient.mk I) a b z :=
  quotientEquivOfEqMapKer_mk ..

/-- The inverse of `Ideal.quotientMapQuadraticAlgebraEquiv` lifts a reduced pair of coordinates back
to `QuadraticAlgebra R a b ⧸ I R[ω]`. -/
@[simp]
theorem _root_.Ideal.quotientMapQuadraticAlgebraEquiv_symm_mk (I : Ideal R) (x y : R) :
    (I.quotientMapQuadraticAlgebraEquiv (a := a) (b := b)).symm
        ⟨Ideal.Quotient.mk I x, Ideal.Quotient.mk I y⟩ =
      Ideal.Quotient.mk _ ⟨x, y⟩ :=
  quotientEquivOfEqMapKer_symm_mk ..

/-- The image of `r : R` in an `R`-algebra `B` satisfies the defining relation of
`QuadraticAlgebra R a b` exactly when `r² - b r - a` lies in the kernel of `R → B`. -/
theorem algebraMap_mul_self_eq_iff {B : Type*} [Ring B] [Algebra R B] {r : R} :
    algebraMap R B r * algebraMap R B r = a • (1 : B) + b • algebraMap R B r ↔
      r ^ 2 - b * r - a ∈ RingHom.ker (algebraMap R B) := by
  simp only [RingHom.mem_ker, Algebra.smul_def, mul_one, map_sub, map_mul, sq, sub_eq_iff_eq_add,
    zero_add]

/-- **The inert case.** The extended ideal `I R[ω]` is maximal if and only if `I` is maximal in
`R` and `X² - b X - a` has no root modulo `I`. -/
theorem isMaximal_map_algebraMap_iff {I : Ideal R} :
    (I.map (algebraMap R (QuadraticAlgebra R a b))).IsMaximal ↔
      I.IsMaximal ∧ ∀ r : R, r ^ 2 - b * r - a ∉ I := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient,
    I.quotientMapQuadraticAlgebraEquiv.toMulEquiv.isField_congr, isField_iff,
    ← Ideal.Quotient.maximal_ideal_iff_isField_quotient, Ideal.Quotient.mk_surjective.forall]
  refine and_congr_right fun _ ↦ forall_congr' fun r ↦ ?_
  have h := algebraMap_mul_self_eq_iff (B := R ⧸ I) (a := a) (b := b) (r := r)
  rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] at h
  rw [← h, sq]
  simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]

/-- **The kernel of evaluation at a root.** Let `B` be an `R`-algebra in which the image of `r : R`
satisfies the defining relation of `QuadraticAlgebra R a b`. The kernel of the evaluation `ω ↦ r` is
`I R[ω] + (ω - r)`, where `I` is the kernel of `R → B`. -/
theorem ker_lift_algebraMap_eq {B : Type*} [Ring B] [Algebra R B] {r : R}
    (hu : algebraMap R B r * algebraMap R B r = a • (1 : B) + b • algebraMap R B r) :
    RingHom.ker (lift ⟨algebraMap R B r, hu⟩ : QuadraticAlgebra R a b →+* B) =
      (RingHom.ker (algebraMap R B)).map (algebraMap R (QuadraticAlgebra R a b)) ⊔
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker, RingHom.coe_coe, lift_algebraMap_apply] at hx
    have hdecomp : x = algebraMap R (QuadraticAlgebra R a b) (x.re + x.im * r) +
        algebraMap R (QuadraticAlgebra R a b) x.im *
          (ω - algebraMap R (QuadraticAlgebra R a b) r) := by
      ext <;> simp
    rw [hdecomp]
    exact Submodule.add_mem_sup (Ideal.mem_map_of_mem _ hx)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  · refine sup_le (Ideal.map_le_iff_le_comap.mpr fun k hk ↦ ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · rwa [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe, AlgHom.commutes]
    · rw [RingHom.mem_ker, RingHom.coe_coe, lift_algebraMap_apply]
      simp

/-- **The quotient by the kernel of evaluation at a root.** Let `B` be an `R`-algebra with `R → B`
surjective of kernel `I`, and let `r` be a root of `X² - b X - a` modulo `I`. For
`J = I R[ω] + (ω - r)`, the evaluation `ω ↦ r` induces an isomorphism
`QuadraticAlgebra R a b ⧸ J ≃ₐ[R] B`. Its inverse sends the image of `x : R` to the class of `x`, by
`AlgEquiv.commutes`. -/
noncomputable def quotientAlgEquivOfEqMapKerSup {B : Type*} [Ring B] [Algebra R B]
    (hB : Function.Surjective (algebraMap R B)) {r : R}
    (hr : r ^ 2 - b * r - a ∈ RingHom.ker (algebraMap R B)) {J : Ideal (QuadraticAlgebra R a b)}
    (hJ : J = (RingHom.ker (algebraMap R B)).map (algebraMap R (QuadraticAlgebra R a b)) ⊔
      Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r}) :
    (QuadraticAlgebra R a b ⧸ J) ≃ₐ[R] B :=
  TauCeti.Ideal.quotientAlgEquivOfKerEq
    (f := lift ⟨algebraMap R B r, algebraMap_mul_self_eq_iff.mpr hr⟩)
    (.of_comp (g := algebraMap R (QuadraticAlgebra R a b)) (by
      rwa [← AlgHom.coe_toRingHom, ← RingHom.coe_comp, AlgHom.comp_algebraMap]))
    ((ker_lift_algebraMap_eq (algebraMap_mul_self_eq_iff.mpr hr)).trans hJ.symm)

/-- `quotientAlgEquivOfEqMapKerSup` sends the class of `x` to the image of `x.re + x.im * r`. -/
@[simp]
theorem quotientAlgEquivOfEqMapKerSup_mk {B : Type*} [Ring B] [Algebra R B]
    (hB : Function.Surjective (algebraMap R B)) {r : R}
    (hr : r ^ 2 - b * r - a ∈ RingHom.ker (algebraMap R B)) {J : Ideal (QuadraticAlgebra R a b)}
    (hJ : J = (RingHom.ker (algebraMap R B)).map (algebraMap R (QuadraticAlgebra R a b)) ⊔
      Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r}) (x : QuadraticAlgebra R a b) :
    quotientAlgEquivOfEqMapKerSup hB hr hJ (Ideal.Quotient.mk J x) =
      algebraMap R B (x.re + x.im * r) := by
  rw [quotientAlgEquivOfEqMapKerSup, TauCeti.Ideal.quotientAlgEquivOfKerEq_mk,
    lift_algebraMap_apply]

/-- **The quotient by `I R[ω] + (ω - r)` is `R ⧸ I`**, for a root `r` of `X² - b X - a` modulo
`I`: the class of `x` goes to `x.re + x.im * r (mod I)`. -/
noncomputable def quotientMapSupSpanOmegaSubEquiv {I : Ideal R} {r : R}
    (hr : r ^ 2 - b * r - a ∈ I) :
    (QuadraticAlgebra R a b ⧸
        (I.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
          Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r})) ≃ₐ[R]
      (R ⧸ I) :=
  quotientAlgEquivOfEqMapKerSup Ideal.Quotient.mk_surjective
    (by rwa [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker])
    (by rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker])

/-- `quotientMapSupSpanOmegaSubEquiv` sends the class of `x` to `x.re + x.im * r (mod I)`. -/
@[simp]
theorem quotientMapSupSpanOmegaSubEquiv_mk {I : Ideal R} {r : R} (hr : r ^ 2 - b * r - a ∈ I)
    (x : QuadraticAlgebra R a b) :
    quotientMapSupSpanOmegaSubEquiv hr (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk I (x.re + x.im * r) :=
  quotientAlgEquivOfEqMapKerSup_mk ..

/-- The inverse of `quotientMapSupSpanOmegaSubEquiv` sends the class of `x` in `R ⧸ I` to the
class of `algebraMap R _ x`. -/
@[simp]
theorem quotientMapSupSpanOmegaSubEquiv_symm_mk {I : Ideal R} {r : R} (hr : r ^ 2 - b * r - a ∈ I)
    (x : R) :
    (quotientMapSupSpanOmegaSubEquiv (a := a) (b := b) hr).symm (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk
        (I.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
          Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r})
        (algebraMap R (QuadraticAlgebra R a b) x) := by
  rw [AlgEquiv.symm_apply_eq, quotientMapSupSpanOmegaSubEquiv_mk]
  simp

/-- **Membership in `I R[ω] + (ω - r)`.** For a root `r` of `X² - b X - a` modulo `I`, an element
`x` lies in `I R[ω] + (ω - r)` exactly when `x.re + x.im * r ∈ I`. -/
@[simp]
theorem mem_map_sup_span_omega_sub_iff {I : Ideal R} {r : R} (hr : r ^ 2 - b * r - a ∈ I)
    {x : QuadraticAlgebra R a b} :
    x ∈ I.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} ↔
      x.re + x.im * r ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_eq_zero_iff _
    (quotientMapSupSpanOmegaSubEquiv hr).injective, quotientMapSupSpanOmegaSubEquiv_mk,
    Ideal.Quotient.eq_zero_iff_mem]

/-- **Two roots give the same ideal iff they agree modulo `I`.** For a root `r` of
`X² - b X - a` modulo `I`, `I R[ω] + (ω - s) = I R[ω] + (ω - r)` iff `r - s ∈ I`. -/
theorem map_sup_span_omega_sub_eq_iff {I : Ideal R} {r : R} (hr : r ^ 2 - b * r - a ∈ I) {s : R} :
    I.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) s} =
      I.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} ↔
      r - s ∈ I := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hs : ω - algebraMap R (QuadraticAlgebra R a b) s ∈
        I.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
          Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} :=
      h ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)
    rw [mem_map_sup_span_omega_sub_iff hr] at hs
    simpa [sub_eq_add_neg, add_comm] using hs
  · refine Submodule.sup_span_singleton_eq_of_sub_mem ?_
    rw [sub_sub_sub_cancel_left, ← map_sub]
    exact Ideal.mem_map_of_mem _ h

/-- The ideal `I R[ω] + (ω - r)` does not change when the value `r² - b r - a` is added to `I`. The
root `r` of `X² - b X - a` modulo the larger ideal makes the results on root ideals available for
every `I` and `r`. -/
theorem map_sup_span_sup_span_omega_sub {I : Ideal R} {r : R} :
    (I ⊔ Ideal.span {r ^ 2 - b * r - a}).map (algebraMap R (QuadraticAlgebra R a b)) ⊔
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} =
      I.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} := by
  have hle : Ideal.span {algebraMap R (QuadraticAlgebra R a b) (r ^ 2 - b * r - a)} ≤
      Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} := by
    rw [Ideal.span_singleton_le_span_singleton, ← dvd_neg,
      ← omega_sub_algebraMap_mul_omega_sub_algebraMap]
    exact dvd_mul_right _ _
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, sup_assoc, sup_eq_right.mpr hle]

/-- For every ideal `I` of `R` and every `r`, `I R[ω] + (ω - r)` is the unit ideal iff
`I + (r² - b r - a)` is. For a root `r` of `X² - b X - a` modulo `I` the latter ideal is `I`. -/
theorem map_sup_span_omega_sub_eq_top_iff {I : Ideal R} {r : R} :
    I.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} = ⊤ ↔
      I ⊔ Ideal.span {r ^ 2 - b * r - a} = ⊤ := by
  rw [← map_sup_span_sup_span_omega_sub, Ideal.eq_top_iff_one,
    mem_map_sup_span_omega_sub_iff (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)),
    re_one, im_one, zero_mul, add_zero, Ideal.eq_top_iff_one]

/-- For every ideal `I` of `R` and every `r`, `I R[ω] + (ω - r)` is maximal iff
`I + (r² - b r - a)` is. For a root `r` of `X² - b X - a` modulo `I` the latter ideal is `I`. -/
theorem isMaximal_map_sup_span_omega_sub_iff {I : Ideal R} {r : R} :
    (I.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r}).IsMaximal ↔
      (I ⊔ Ideal.span {r ^ 2 - b * r - a}).IsMaximal := by
  rw [← map_sup_span_sup_span_omega_sub, Ideal.Quotient.maximal_ideal_iff_isField_quotient,
    (quotientMapSupSpanOmegaSubEquiv
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))).toMulEquiv.isField_congr,
    ← Ideal.Quotient.maximal_ideal_iff_isField_quotient]

/-- For every ideal `I` of `R` and every `r`, `I R[ω] + (ω - r)` is prime iff
`I + (r² - b r - a)` is. For a root `r` of `X² - b X - a` modulo `I` the latter ideal is `I`. -/
theorem isPrime_map_sup_span_omega_sub_iff {I : Ideal R} {r : R} :
    (I.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r}).IsPrime ↔
      (I ⊔ Ideal.span {r ^ 2 - b * r - a}).IsPrime := by
  rw [← map_sup_span_sup_span_omega_sub, ← Ideal.Quotient.isDomain_iff_prime,
    (quotientMapSupSpanOmegaSubEquiv
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))).toMulEquiv.isDomain_iff,
    Ideal.Quotient.isDomain_iff_prime]

/-- **When the two root ideals coincide.** For a radical ideal `I` of `R` and a root `r` of
`X² - b X - a` modulo `I`, `I R[ω] + (ω - r)` and `I R[ω] + (ω - (b - r))` coincide iff the
discriminant `b² + 4a` lies in `I`. -/
theorem _root_.Ideal.IsRadical.map_sup_span_omega_sub_eq_map_sup_span_omega_sub_iff {I : Ideal R}
    (hI : I.IsRadical) {r : R} (hr : r ^ 2 - b * r - a ∈ I) :
    I.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} =
      I.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) (b - r)} ↔
      b ^ 2 + 4 * a ∈ I := by
  rw [eq_comm, map_sup_span_omega_sub_eq_iff hr]
  have hsq : (r - (b - r)) ^ 2 - (b ^ 2 + 4 * a) = 4 * (r ^ 2 - b * r - a) := by ring
  have hmem : (r - (b - r)) ^ 2 - (b ^ 2 + 4 * a) ∈ I := hsq ▸ I.mul_mem_left 4 hr
  refine ⟨fun h ↦ ?_, fun h ↦ hI ⟨2, ?_⟩⟩
  · simpa using I.sub_mem (I.pow_mem_of_mem h 2 two_pos) hmem
  · simpa using I.add_mem hmem h

/-- **Factorization of the product of the two root ideals.** If `r² - b r - a = p m`, then
`(p, ω - r)(p, ω - (b - r)) = (p) * ((p, 2r - b, m) R[ω] + (ω - r))`. -/
theorem span_pair_omega_sub_mul_span_pair_omega_sub {p r m : R}
    (hm : r ^ 2 - b * r - a = p * m) :
    Ideal.span {algebraMap R (QuadraticAlgebra R a b) p,
        ω - algebraMap R (QuadraticAlgebra R a b) r} *
      Ideal.span {algebraMap R (QuadraticAlgebra R a b) p,
        ω - algebraMap R (QuadraticAlgebra R a b) (b - r)} =
      Ideal.span {algebraMap R (QuadraticAlgebra R a b) p} *
        ((Ideal.span {p, 2 * r - b, m}).map (algebraMap R (QuadraticAlgebra R a b)) ⊔
          Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r}) := by
  set φ := algebraMap R (QuadraticAlgebra R a b)
  have hkey : (ω - φ r) * (ω - φ (b - r)) = -(φ p * φ m) := by
    rw [omega_sub_algebraMap_mul_omega_sub_algebraMap, hm, map_mul]
  have hdiff : φ p * (ω - φ (b - r)) = (ω - φ r) * φ p + φ p * φ (2 * r - b) := by
    simp only [map_sub, map_mul, map_ofNat]
    ring
  have hmid : Ideal.span {φ p * (ω - φ (b - r)), (ω - φ r) * φ p} =
      Ideal.span {φ p * φ (2 * r - b), φ p * (ω - φ r)} := by
    rw [hdiff, Ideal.span_pair_right_add, mul_comm (ω - φ r)]
  simp only [Ideal.span_insert] at hmid
  rw [Ideal.span_pair_mul_span_pair, hkey, Ideal.map_span]
  simp only [Set.image_insert_eq, Set.image_singleton, Ideal.span_insert,
    Ideal.span_singleton_neg, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton]
  rw [← sup_assoc (Ideal.span {φ p * (ω - φ (b - r))}), hmid]
  simp only [sup_assoc, sup_comm]

/-- **Dedekind's criterion for a quadratic algebra.** For a regular element `p ∈ R` and
`r² - b r - a = p m`, the product `(p, ω - r)(p, ω - (b - r))` equals `(p)` if and only if
`p`, `2r - b`, and `m` generate the unit ideal of `R`. -/
theorem _root_.IsRegular.span_pair_omega_sub_mul_span_pair_omega_sub_eq_iff {p r m : R}
    (hp : IsRegular p) (hm : r ^ 2 - b * r - a = p * m) :
    Ideal.span {algebraMap R (QuadraticAlgebra R a b) p,
        ω - algebraMap R (QuadraticAlgebra R a b) r} *
      Ideal.span {algebraMap R (QuadraticAlgebra R a b) p,
        ω - algebraMap R (QuadraticAlgebra R a b) (b - r)} =
      Ideal.span {algebraMap R (QuadraticAlgebra R a b) p} ↔
      Ideal.span {p, 2 * r - b, m} = ⊤ := by
  rw [span_pair_omega_sub_mul_span_pair_omega_sub hm]
  have hreg : IsSMulRegular (QuadraticAlgebra R a b) (algebraMap R (QuadraticAlgebra R a b) p) :=
    (isSMulRegular_algebraMap_iff _).mpr hp.isSMulRegular
  have hiff := hreg.span_singleton_mul_right_inj
    (I := (Ideal.span {p, 2 * r - b, m}).map (algebraMap R (QuadraticAlgebra R a b)) ⊔
      Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r}) (J := ⊤)
  conv at hiff => lhs; rhs; rw [Ideal.mul_top]
  rw [hiff, map_sup_span_omega_sub_eq_top_iff, sup_eq_left.mpr]
  rw [Ideal.span_singleton_le_iff_mem, hm]
  exact Ideal.mul_mem_right m _ (Ideal.subset_span (by simp))

/-- For a maximal ideal `M` of `R`, `M R[ω] + (ω - r)` is the unit ideal if and only if `r` is
not a root of `X² - b X - a` modulo `M`. -/
theorem map_sup_span_omega_sub_eq_top_iff_notMem {M : Ideal R} [M.IsMaximal] {r : R} :
    M.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} = ⊤ ↔
      r ^ 2 - b * r - a ∉ M := by
  rw [map_sup_span_omega_sub_eq_top_iff, ← codisjoint_iff,
    ← (‹M.IsMaximal›.out).not_le_iff_codisjoint, Ideal.span_singleton_le_iff_mem]

/-- **Maximality of `M R[ω] + (ω - r)` above a maximal ideal `M`.** For a maximal ideal `M` of
`R`, the ideal `M R[ω] + (ω - r)` is maximal if and only if `r` is a root of `X² - b X - a`
modulo `M`. -/
theorem isMaximal_map_sup_span_omega_sub_iff_mem {M : Ideal R} [M.IsMaximal] {r : R} :
    (M.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r}).IsMaximal ↔
      r ^ 2 - b * r - a ∈ M :=
  ⟨fun hmax ↦ by_contra fun hnot ↦
      hmax.ne_top (map_sup_span_omega_sub_eq_top_iff_notMem.mpr hnot),
    fun hr ↦ by
      rwa [isMaximal_map_sup_span_omega_sub_iff,
        sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hr)]⟩

/-- **The primes above a split or ramified maximal ideal.** If `M` is maximal in `R` and `r` is a
root of `X² - b X - a` modulo `M`, every prime ideal of `R[ω]` containing `M R[ω]` is
`M R[ω] + (ω - r)` or `M R[ω] + (ω - (b - r))`. -/
theorem eq_or_eq_of_map_le {M : Ideal R} [M.IsMaximal] {r : R} (hr : r ^ 2 - b * r - a ∈ M)
    {P : Ideal (QuadraticAlgebra R a b)} [P.IsPrime]
    (hM : M.map (algebraMap R (QuadraticAlgebra R a b)) ≤ P) :
    P = M.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} ∨
      P = M.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
        Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) (b - r)} := by
  have hr' : (b - r) ^ 2 - b * (b - r) - a ∈ M := by
    convert hr using 1
    ring
  have hprod : (ω - algebraMap R (QuadraticAlgebra R a b) r) *
      (ω - algebraMap R (QuadraticAlgebra R a b) (b - r)) ∈ P := by
    rw [omega_sub_algebraMap_mul_omega_sub_algebraMap]
    exact neg_mem (hM (Ideal.mem_map_of_mem _ hr))
  rcases Ideal.IsPrime.mem_or_mem inferInstance hprod with h | h
  · exact Or.inl ((isMaximal_map_sup_span_omega_sub_iff_mem.mpr hr).eq_of_le
      Ideal.IsPrime.ne_top' (sup_le hM ((Ideal.span_singleton_le_iff_mem _).mpr h))).symm
  · exact Or.inr ((isMaximal_map_sup_span_omega_sub_iff_mem.mpr hr').eq_of_le
      Ideal.IsPrime.ne_top' (sup_le hM ((Ideal.span_singleton_le_iff_mem _).mpr h))).symm

/-- **The primes above a maximal ideal `M`.** A prime ideal `P` of `R[ω]` lies above `M` exactly
when either `X² - b X - a` has no root modulo `M` and `P = M R[ω]`, or `P = M R[ω] + (ω - r)` for
a root `r` of `X² - b X - a` modulo `M`. -/
theorem isPrime_and_map_le_iff {M : Ideal R} [M.IsMaximal]
    {P : Ideal (QuadraticAlgebra R a b)} :
    P.IsPrime ∧ M.map (algebraMap R (QuadraticAlgebra R a b)) ≤ P ↔
      (P = M.map (algebraMap R (QuadraticAlgebra R a b)) ∧
          ∀ r : R, r ^ 2 - b * r - a ∉ M) ∨
        ∃ r : R, r ^ 2 - b * r - a ∈ M ∧
          P = M.map (algebraMap R (QuadraticAlgebra R a b)) ⊔
            Ideal.span {ω - algebraMap R (QuadraticAlgebra R a b) r} := by
  constructor
  · rintro ⟨hP, hM⟩
    by_cases h : ∃ r : R, r ^ 2 - b * r - a ∈ M
    · obtain ⟨r, hr⟩ := h
      refine Or.inr ?_
      rcases eq_or_eq_of_map_le hr hM with h | h
      · exact ⟨r, hr, h⟩
      · exact ⟨b - r, by convert hr using 1; ring, h⟩
    · rw [not_exists] at h
      exact Or.inl
        ⟨((isMaximal_map_algebraMap_iff.mpr ⟨inferInstance, h⟩).eq_of_le hP.ne_top hM).symm, h⟩
  · rintro (⟨rfl, h⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨(isMaximal_map_algebraMap_iff.mpr ⟨inferInstance, h⟩).isPrime, le_rfl⟩
    · exact ⟨(isMaximal_map_sup_span_omega_sub_iff_mem.mpr hr).isPrime, le_sup_left⟩

end CommRing

end QuadraticAlgebra
