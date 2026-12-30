/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.MonoidAlgebra.Basic
public import TauCeti.LinearAlgebra.Trace.GroupRing.ConjClasses
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.MonoidAlgebra.CosetBasis
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Data.Finsupp.ConjClasses
import TauCeti.RepresentationTheory.OfModule

/-!
# Characters of projective modules and the Hattori–Stallings rank

Let `R` be a commutative ring, `G` a group, `P` a finitely generated projective left `R[G]`-module
and `r_P` its Hattori–Stallings rank, a function on the conjugacy classes of `G`. Let `g` be an
element of `G` with centralizer `C`. Left multiplication by `g` is `R[C]`-linear on `P`. If `P` is
finitely generated and projective over `R[C]`, as it is when `C` has finite index, then the rank
over all of `G` is computed by a trace over the smaller group ring:

`r_P([g⁻¹])` is the coefficient of `1` in the trace over `R[C]` of multiplication by `g`.

No order is inverted. Forgetting the action of `C` multiplies the trace by `|C|`, so for a finite
group the character `χ_P` of `P` over `R` satisfies `χ_P(g) = |C| * r_P([g⁻¹])`. The first statement
is finer: for `R` of characteristic `p`, `G` of order `p` and `P = R[G]`, the character of `P`
vanishes at `1`, but `r_P([1]) = 1`. When `|G|` is invertible, applying the second statement to the
trivial module `R` gives `r_R([g]) = 1 / |C|`.

`P` need not be free over `R`, so its character is taken with `LinearMap.projectiveTrace`; when `P`
is free over `R` it is the usual character. All statements are proved for the composite of `g` with
an arbitrary `R[G]`-linear endomorphism of `P`.

## Main results

* `Module.conjClassesTrace_apply_one_eq_hattoriStallingsRank_mk_inv`: the value of `r_P` at the
  class of `g⁻¹` is the identity coefficient of the trace of `g` over the group ring of the
  centralizer.
* `Module.projectiveTrace_singleOneSMulLinearMap`: `χ_P(g) = |C_G(g)| * r_P([g⁻¹])`.
* `Module.trace_ofModule'_eq_natCard_centralizer_mul`: the same formula for the trace of the
  representation of `G` on a module `P` that is free over `R`.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter IX, Section 2.
* H. Bass, *Euler characteristics and characters of discrete groups*, Inventiones Mathematicae 35
  (1976), 155–196.
-/

public section

noncomputable section

open MonoidAlgebra
open Subgroup (centralizer)
open TauCeti.MonoidAlgebra (singleOneSMulLinearMap singleOneSMulLinearMap_apply)

variable {R G P : Type*} [CommRing R] [Group G] [AddCommGroup P] [Module R[G] P]

namespace LinearMap

variable [Module.Finite R[G] P] [Module.Projective R[G] P]

/-- **Conjugacy-class values of the trace as traces over centralizers.** Let `C` be the centralizer
of `g : G`, and let the finite projective `R[G]`-module `P` be finite and projective over `R[C]`.
For an `R[G]`-linear endomorphism `u` of `P`, the value of the trace of `u` at the class of `g⁻¹`
is the identity coefficient of the trace over `R[C]` of `g ∘ u`. -/
theorem conjClassesTrace_centralizer_apply_one_eq_apply_mk_inv (g : G) [Module R[centralizer {g}] P]
    [Module.Finite R[centralizer {g}] P] [Module.Projective R[centralizer {g}] P]
    (hP : ∀ (r : R[centralizer {g}]) (p : P),
      r • p = mapDomainRingHom R (centralizer {g}).subtype r • p)
    (u : Module.End R[G] P) (u_C : Module.End R[centralizer {g}] P)
    (hu : ∀ p, u_C p = MonoidAlgebra.single g (1 : R) • u p) :
    conjClassesTrace R (centralizer {g}) P u_C 1 =
      conjClassesTrace R G P u (ConjClasses.mk g⁻¹) := by
  rcases finite_or_infinite (G ⧸ centralizer {g}) with _ | _
  · classical
    have : Finite (G ⧸ (centralizer {g}).subtype.range) := by
      rw [Subgroup.range_subtype]; infer_instance
    let _ : Fintype (G ⧸ (centralizer {g}).subtype.range) := Fintype.ofFinite _
    obtain ⟨n, π, i, -, -, hπi⟩ := Module.Finite.exists_comp_eq_id_of_projective R[G] P
    rw [conjClassesTrace_apply_one,
      hattoriStallingsGroupTrace_eq_mkQ_sum_of_retract _ hP π i hπi u_C, Submodule.mkQ_apply,
      TauCeti.cyclicQuotientEquivOfComm_mk,
      conjClassesTrace_eq_sum_of_retract (Pi.basisFun R[G] (Fin n)) i π hπi u,
      sum_apply]
    have hC : (centralizer {g}).subtype.range = centralizer {g⁻¹} := by
      ext x
      simp [Subgroup.mem_centralizer_singleton_iff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.basisFun_repr, Pi.basisFun_apply, ← Finsupp.sum_out_conj_eq_mapDomain_mk hC]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [hu, ← mul_smul, single_mul_single, smul_eq_mul, mul_assoc]
  · have := (centralizer {g}).subsingleton_of_infinite_quotient P hP
    simp

variable [Module R P] [IsScalarTower R R[G] P] [Module.Finite R P] [Module.Projective R P]

/-- **Twisted characters of projective modules.** For an `R[G]`-linear endomorphism `u` of a finite
projective `R[G]`-module `P` and `g : G`, the trace of `g ∘ u` over `R` is the order of the
centralizer of `g` times the value of the trace of `u` at the class of `g⁻¹`. -/
theorem projectiveTrace_singleOneSMulLinearMap_comp (g : G) (u : Module.End R[G] P) :
    projectiveTrace R P (singleOneSMulLinearMap R P g ∘ₗ u.restrictScalars R) =
      Nat.card (centralizer {g}) * conjClassesTrace R G P u (ConjClasses.mk g⁻¹) := by
  rcases finite_or_infinite G with _ | _
  · let _ : Module R[centralizer {g}] P :=
      Module.compHom P (mapDomainRingHom R (centralizer {g}).subtype)
    let _ : Module R[centralizer {g}] R[G] :=
      (mapDomainRingHom R (centralizer {g}).subtype).toModule
    obtain ⟨_, _, _, _⟩ :=
      Subgroup.restrictSubgroup_compHom_finite_projective (R := R) (centralizer {g}) P
    have hP (r : R[centralizer {g}]) (p : P) :
        r • p = mapDomainRingHom R (centralizer {g}).subtype r • p := rfl
    let v : Module.End R[centralizer {g}] P :=
      (centralizer {g}).subtype.singleSMulLinearMap
        (fun c ↦ Subgroup.mem_centralizer_singleton_iff.1 c.property) P hP
    let u_C : Module.End R[centralizer {g}] P :=
      { toFun p := v (u p)
        map_add' := by simp
        map_smul' r p := by
          rw [hP, map_smul, ← hP, map_smul, RingHom.id_apply] }
    have hu (p : P) : u_C p = MonoidAlgebra.single g (1 : R) • u p :=
      MonoidHom.singleSMulLinearMap_apply _ _ _ _ _
    have hC : centralizer {g} = (MulAut.conj g).toMonoidHom.eqLocus (.id G) := by
      ext x
      rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, MonoidHom.mem_eqLocus,
        MulEquiv.coe_toMonoidHom, MonoidHom.id_apply, MulAut.conj_apply, mul_inv_eq_iff_eq_mul,
        eq_comm]
    have h := hattoriStallingsTrace_eq_card_nsmul_hattoriStallingsGroupTrace_of_eqLocus hC
      hP (singleOneSMulLinearMap R P g ∘ₗ u.restrictScalars R) u_C
      (fun x p ↦ by simp [← mul_smul, single_mul_single]) (fun p ↦ by simp [hu])
    rw [← conjClassesTrace_centralizer_apply_one_eq_apply_mk_inv g hP u u_C hu,
      conjClassesTrace_apply_one, ← nsmul_eq_mul, ← map_nsmul, ← h,
      hattoriStallingsTrace_eq_projectiveTrace, Submodule.mkQ_apply,
      TauCeti.cyclicQuotientEquivOfComm_mk]
  · have := TauCeti.MonoidAlgebra.subsingleton_of_infinite_group R G P
    simp

end LinearMap

namespace Module

variable [Module.Finite R[G] P] [Module.Projective R[G] P]

/-- **The Hattori–Stallings rank through centralizers.** Let `C` be the centralizer of `g : G`, and
let the finite projective `R[G]`-module `P` be finite and projective over `R[C]`. Then the value of
the rank of `P` over `R[G]` at the class of `g⁻¹` is the identity coefficient of the trace over
`R[C]` of multiplication by `g`. -/
theorem conjClassesTrace_apply_one_eq_hattoriStallingsRank_mk_inv (g : G)
    [Module R[centralizer {g}] P]
    [Module.Finite R[centralizer {g}] P] [Module.Projective R[centralizer {g}] P]
    (hP : ∀ (r : R[centralizer {g}]) (p : P),
      r • p = mapDomainRingHom R (centralizer {g}).subtype r • p)
    (u_C : Module.End R[centralizer {g}] P) (hu : ∀ p, u_C p = single g (1 : R) • p) :
    LinearMap.conjClassesTrace R (centralizer {g}) P u_C 1 =
      hattoriStallingsRank R G P (ConjClasses.mk g⁻¹) := by
  simpa using LinearMap.conjClassesTrace_centralizer_apply_one_eq_apply_mk_inv g hP
    (LinearMap.id : Module.End R[G] P) u_C (by simpa using hu)

variable [Module R P] [IsScalarTower R R[G] P]

/-- **The character of a projective module.** The trace over `R` of `g : G` on a finite projective
`R[G]`-module `P` is the order of the centralizer of `g` times the value of the Hattori–Stallings
rank of `P` at the class of `g⁻¹`. -/
theorem projectiveTrace_singleOneSMulLinearMap [Module.Finite R P] [Module.Projective R P] (g : G) :
    LinearMap.projectiveTrace R P (singleOneSMulLinearMap R P g) =
      Nat.card (centralizer {g}) * hattoriStallingsRank R G P (ConjClasses.mk g⁻¹) := by
  simpa using
    LinearMap.projectiveTrace_singleOneSMulLinearMap_comp g (LinearMap.id : Module.End R[G] P)

/-- The trace over `R` of the identity of a finite projective `R[G]`-module `P` is the order of `G`
times the value of the Hattori–Stallings rank of `P` at the class of `1`. -/
theorem projectiveTrace_id_eq_natCard_mul_hattoriStallingsRank_apply_one [Module.Finite R P]
    [Module.Projective R P] :
    LinearMap.projectiveTrace R P .id = Nat.card G * hattoriStallingsRank R G P 1 := by
  rw [← LinearMap.conjClassesTrace_id, LinearMap.conjClassesTrace_apply_one_eq_projectiveGroupTrace,
    ← LinearMap.projectiveTrace_restrictScalars_eq_card_mul_projectiveGroupTrace,
    LinearMap.restrictScalars_id]

/-- For a finite projective `R[G]`-module `P` that is finite and free over `R`, for instance when
`R` is a local ring or `ℤ`, the character of the representation of `G` on `P` at `g` is the order of
the centralizer of `g` times the value of the Hattori–Stallings rank of `P` at the class of
`g⁻¹`. -/
theorem trace_ofModule'_eq_natCard_centralizer_mul [Module.Finite R P] [Module.Free R P] (g : G) :
    LinearMap.trace R P (Representation.ofModule' P g) =
      Nat.card (centralizer {g}) * hattoriStallingsRank R G P (ConjClasses.mk g⁻¹) := by
  have h : Representation.ofModule' P g = singleOneSMulLinearMap R P g := by
    ext p
    rw [TauCeti.Representation.ofModule'_apply, singleOneSMulLinearMap_apply]
  rw [h, ← LinearMap.projectiveTrace_eq_trace, projectiveTrace_singleOneSMulLinearMap]

end Module

end
