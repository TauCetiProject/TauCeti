/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.ConjClasses
public import TauCeti.LinearAlgebra.Trace.GroupRing.Basic

/-!
# The Hattori–Stallings rank of a projective module over a group ring

Let `R` be a commutative ring, `G` a group and `P` a finitely generated projective left
`R[G]`-module. The Hattori–Stallings trace of an endomorphism `u` of `P` lives in
`R[G] / [R[G], R[G]]`, which is the module of finitely supported `R`-valued functions on the
conjugacy classes of `G`. We read the trace in these coordinates, as
`LinearMap.conjClassesTrace R G P u`, and define the *Hattori–Stallings rank* `r_P` of `P` as the
trace of the identity.

If `P` is the image of an idempotent matrix `e` over `R[G]`, then `r_P([g])` is the sum over the
class of `g` of the coefficients of `∑ i, e i i`. The value at the class of `1` is the group-ring
trace `LinearMap.hattoriStallingsGroupTrace` of the identity; the other values determine the
character of `P`, see `TauCeti.LinearAlgebra.Trace.GroupRing.Character`. The rank is transported by
base change, and by induction along any group homomorphism. In particular its values add up to the
rank of `R ⊗_{R[G]} P`, the module induced to the trivial group.

## Main definitions

* `LinearMap.conjClassesTrace`: the trace of an endomorphism of `P` as a function on conjugacy
  classes.
* `Module.hattoriStallingsRank`: the rank `r_P`, the trace of the identity.

## Main results

* `Module.hattoriStallingsRank_of_basis`: a free module of rank `n` has rank `n` at `[1]` and `0`
  elsewhere.
* `Module.hattoriStallingsRank_balancedExtension_mapRingHom`: base change along `R →+* S`.
* `Module.hattoriStallingsRank_balancedExtension_mapDomainRingHom`: induction along `H →* G`.
* `Module.hattoriStallingsRank_apply_one_eq_index_mul`: restriction to a subgroup `H` multiplies the
  value at `[1]` by the index of `H`.
* `Module.sum_hattoriStallingsRank`: the values of `r_P` add up to the trace of the identity of
  `R ⊗_{R[G]} P`, which is its rank when it is free (`Module.sum_hattoriStallingsRank_eq_finrank`).

## References

* K. S. Brown, *Cohomology of Groups*, Chapter IX, Section 2.
* H. Bass, *Euler characteristics and characters of discrete groups*, Inventiones Mathematicae 35
  (1976), 155–196.
-/

public section

noncomputable section

open MonoidAlgebra
open TauCeti (BalancedExtension)
open TauCeti.MonoidAlgebra (cyclicQuotientEquivConjClassesOfComm
  cyclicQuotientEquivConjClassesOfComm_mk cyclicQuotientEquivConjClassesOfComm_apply_one
  sum_cyclicQuotientEquivConjClassesOfComm)

namespace LinearMap

section Defs

variable (R G P : Type*) [CommRing R] [Group G] [AddCommGroup P] [Module R[G] P]
  [Module.Finite R[G] P] [Module.Projective R[G] P]

/-- **The Hattori–Stallings trace over a group ring as a function on conjugacy classes.** The value
at `C` of the trace of an endomorphism `u` of a finite projective `R[G]`-module is the sum over `C`
of the coefficients of any element of `R[G]` representing the trace of `u` in
`R[G] / [R[G], R[G]]`. -/
def conjClassesTrace : Module.End R[G] P →+ (ConjClasses G →₀ R) :=
  (cyclicQuotientEquivConjClassesOfComm ℤ R G).toLinearMap.toAddMonoidHom.comp
    (hattoriStallingsTrace R[G] P)

theorem conjClassesTrace_apply (u : Module.End R[G] P) :
    conjClassesTrace R G P u =
      cyclicQuotientEquivConjClassesOfComm ℤ R G (hattoriStallingsTrace R[G] P u) := by rfl

end Defs

variable {R G P : Type*} [CommRing R] [Group G] [AddCommGroup P] [Module R[G] P]
  [Module.Finite R[G] P] [Module.Projective R[G] P]

/-- Compute `conjClassesTrace` in any finite free retract: add up the diagonal coefficients over
each conjugacy class. -/
theorem conjClassesTrace_eq_sum_of_retract {F ι : Type*} [AddCommGroup F] [Module R[G] F]
    [Fintype ι] (b : Module.Basis ι R[G] F) (i : P →ₗ[R[G]] F) (r : F →ₗ[R[G]] P)
    (hr : r ∘ₗ i = .id) (u : Module.End R[G] P) :
    conjClassesTrace R G P u =
      ∑ j, Finsupp.mapDomain ConjClasses.mk (b.repr (i (u (r (b j)))) j).coeff := by
  rw [conjClassesTrace_apply, hattoriStallingsTrace_eq_of_retract b i r hr,
    Module.Basis.hattoriStallingsTrace_apply, map_sum, map_sum]
  simp

/-- On the regular module, the trace of `u` adds up the coefficients of `u 1` over each conjugacy
class. -/
@[simp]
theorem conjClassesTrace_regular (u : Module.End R[G] R[G]) :
    conjClassesTrace R G R[G] u = Finsupp.mapDomain ConjClasses.mk (u 1).coeff := by
  simp [conjClassesTrace_eq_sum_of_retract (Module.Basis.singleton Unit R[G]) .id .id (by simp)]

/-- `conjClassesTrace` commutes with scalars from `R`. -/
@[simp]
theorem conjClassesTrace_smul [Module R P] [IsScalarTower R R[G] P] [SMulCommClass R[G] R P]
    (a : R) (u : Module.End R[G] P) :
    conjClassesTrace R G P (a • u) = a • conjClassesTrace R G P u := by
  obtain ⟨n, π, i, -, -, hπi⟩ := Module.Finite.exists_comp_eq_id_of_projective R[G] P
  simp only [conjClassesTrace_eq_sum_of_retract (Pi.basisFun R[G] (Fin n)) i π hπi,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.smul_apply, i.map_smul_of_tower]
  simp [Finsupp.mapDomain_smul]

/-- On the zero module `conjClassesTrace` vanishes. -/
@[simp]
theorem conjClassesTrace_eq_zero_of_subsingleton [Subsingleton P] (u : Module.End R[G] P) :
    conjClassesTrace R G P u = 0 := by
  simp [conjClassesTrace_apply]

section TwoModules

variable {Q : Type*} [AddCommGroup Q] [Module R[G] Q] [Module.Finite R[G] Q]
  [Module.Projective R[G] Q]

/-- Cyclicity of `conjClassesTrace` across finite projective modules. -/
theorem conjClassesTrace_comp_comm (u : P →ₗ[R[G]] Q) (v : Q →ₗ[R[G]] P) :
    conjClassesTrace R G P (v ∘ₗ u) = conjClassesTrace R G Q (u ∘ₗ v) := by
  rw [conjClassesTrace_apply, conjClassesTrace_apply, hattoriStallingsTrace_comp_comm]

/-- Conjugation invariance of `conjClassesTrace`. -/
@[simp]
theorem conjClassesTrace_conj (u : Module.End R[G] P) (e : P ≃ₗ[R[G]] Q) :
    conjClassesTrace R G Q (e.conjRingEquiv u) = conjClassesTrace R G P u := by
  simp [conjClassesTrace_apply]

/-- Additivity of `conjClassesTrace` on products. -/
@[simp]
theorem conjClassesTrace_prodMap (u : Module.End R[G] P) (v : Module.End R[G] Q) :
    conjClassesTrace R G (P × Q) (u.prodMap v) =
      conjClassesTrace R G P u + conjClassesTrace R G Q v := by
  simp [conjClassesTrace_apply]

end TwoModules

/-- **Base change** along `φ : R →+* S` applies `φ` to the values of `conjClassesTrace`. -/
@[simp]
theorem conjClassesTrace_balancedExtension_mapRingHom {S : Type*} [CommRing S] (φ : R →+* S)
    (u : Module.End R[G] P) :
    conjClassesTrace S G (BalancedExtension (mapRingHom G φ) P)
        (BalancedExtension.map (mapRingHom G φ) u) =
      (conjClassesTrace R G P u).mapRange φ (map_zero φ) := by
  simp [conjClassesTrace_apply]

/-- **Induction** along a group homomorphism `p : H →* G` adds up the values of `conjClassesTrace`
over the conjugacy classes of `H` with the same image in `G`. No injectivity is needed. -/
@[simp]
theorem conjClassesTrace_balancedExtension_mapDomainRingHom {H Q : Type*} [Group H]
    [AddCommGroup Q] [Module R[H] Q] [Module.Finite R[H] Q] [Module.Projective R[H] Q]
    (p : H →* G) (u : Module.End R[H] Q) :
    conjClassesTrace R G (BalancedExtension (mapDomainRingHom R p) Q)
        (BalancedExtension.map (mapDomainRingHom R p) u) =
      Finsupp.mapDomain (ConjClasses.map p) (conjClassesTrace R H Q u) := by
  simp [conjClassesTrace_apply]

/-- The value of `conjClassesTrace` at the class of `1` is the group-ring trace. -/
theorem conjClassesTrace_apply_one (u : Module.End R[G] P) :
    conjClassesTrace R G P u 1 =
      TauCeti.cyclicQuotientEquivOfComm ℤ R (hattoriStallingsGroupTrace R G P u) := by
  rw [conjClassesTrace_apply, cyclicQuotientEquivConjClassesOfComm_apply_one,
    hattoriStallingsGroupTrace_apply]

/-- The value of `conjClassesTrace` at the class of `1` is the `R`-valued group-ring trace. -/
theorem conjClassesTrace_apply_one_eq_projectiveGroupTrace [Module R P] [IsScalarTower R R[G] P]
    [SMulCommClass R[G] R P] (u : Module.End R[G] P) :
    conjClassesTrace R G P u 1 = projectiveGroupTrace R G P u := by
  rw [conjClassesTrace_apply_one, projectiveGroupTrace_apply]

/-- **Restriction to a subgroup** `H` multiplies the value of `conjClassesTrace` at the class of `1`
by the index of `H`. -/
theorem conjClassesTrace_apply_one_eq_index_mul (H : Subgroup G) [Module R[H] P]
    [Module.Finite R[H] P] [Module.Projective R[H] P]
    (hP : ∀ (r : R[H]) (p : P), r • p = mapDomainRingHom R H.subtype r • p)
    (u : Module.End R[G] P) (u_H : Module.End R[H] P) (hu : ∀ p, u_H p = u p) :
    conjClassesTrace R H P u_H 1 = H.index * conjClassesTrace R G P u 1 := by
  rw [conjClassesTrace_apply_one, conjClassesTrace_apply_one,
    hattoriStallingsGroupTrace_eq_index_nsmul H hP u u_H hu, map_nsmul, nsmul_eq_mul]

/-- The values of `conjClassesTrace` add up to the trace of the endomorphism induced on
`R ⊗_{R[G]} P`. -/
theorem sum_conjClassesTrace (u : Module.End R[G] P) :
    (conjClassesTrace R G P u).sum (fun _ r ↦ r) =
      projectiveTrace R (BalancedExtension (augmentation R G) P)
        (BalancedExtension.map (augmentation R G) u) := by
  rw [conjClassesTrace_apply, sum_cyclicQuotientEquivConjClassesOfComm,
    ← hattoriStallingsTrace_balancedExtension_map, hattoriStallingsTrace_eq_projectiveTrace,
    Submodule.mkQ_apply, TauCeti.cyclicQuotientEquivOfComm_mk]

end LinearMap

namespace Module

open LinearMap (conjClassesTrace)

/-- **The Hattori–Stallings rank** `r_P` of a finite projective `R[G]`-module `P`: the
Hattori–Stallings trace of the identity of `P`, as a finitely supported function on the conjugacy
classes of `G`. -/
def hattoriStallingsRank (R G P : Type*) [CommRing R] [Group G] [AddCommGroup P] [Module R[G] P]
    [Module.Finite R[G] P] [Module.Projective R[G] P] : ConjClasses G →₀ R :=
  conjClassesTrace R G P LinearMap.id

variable {R G P : Type*} [CommRing R] [Group G] [AddCommGroup P] [Module R[G] P]
  [Module.Finite R[G] P] [Module.Projective R[G] P]

/-- The trace of the identity, as a function on conjugacy classes, is the rank. -/
@[simp]
theorem _root_.LinearMap.conjClassesTrace_id :
    conjClassesTrace R G P LinearMap.id = hattoriStallingsRank R G P := by rfl

/-- Compute the Hattori–Stallings rank in any finite free retract. For `P` the image of an
idempotent matrix `e` this adds up the coefficients of the trace of `e` over each conjugacy
class. -/
theorem hattoriStallingsRank_eq_sum_of_retract {F ι : Type*} [AddCommGroup F] [Module R[G] F]
    [Fintype ι] (b : Basis ι R[G] F) (i : P →ₗ[R[G]] F) (r : F →ₗ[R[G]] P)
    (hr : r ∘ₗ i = .id) :
    hattoriStallingsRank R G P =
      ∑ j, Finsupp.mapDomain ConjClasses.mk (b.repr (i (r (b j))) j).coeff := by
  simpa using
    LinearMap.conjClassesTrace_eq_sum_of_retract b i r hr (LinearMap.id : Module.End R[G] P)

/-- Isomorphic modules have the same Hattori–Stallings rank. -/
theorem _root_.LinearEquiv.hattoriStallingsRank_eq {Q : Type*} [AddCommGroup Q] [Module R[G] Q]
    [Module.Finite R[G] Q] [Module.Projective R[G] Q] (e : P ≃ₗ[R[G]] Q) :
    hattoriStallingsRank R G P = hattoriStallingsRank R G Q := by
  simpa using LinearMap.conjClassesTrace_comp_comm e.toLinearMap e.symm.toLinearMap

/-- The Hattori–Stallings rank is additive on products. -/
@[simp]
theorem hattoriStallingsRank_prod {Q : Type*} [AddCommGroup Q] [Module R[G] Q]
    [Module.Finite R[G] Q] [Module.Projective R[G] Q] :
    hattoriStallingsRank R G (P × Q) =
      hattoriStallingsRank R G P + hattoriStallingsRank R G Q := by
  simpa using LinearMap.conjClassesTrace_prodMap (LinearMap.id : Module.End R[G] P)
    (LinearMap.id : Module.End R[G] Q)

/-- The zero module has Hattori–Stallings rank zero. -/
@[simp]
theorem hattoriStallingsRank_eq_zero_of_subsingleton [Subsingleton P] :
    hattoriStallingsRank R G P = 0 := by
  rw [← LinearMap.conjClassesTrace_id, LinearMap.conjClassesTrace_eq_zero_of_subsingleton]

/-- A free module with a basis of `n` elements has Hattori–Stallings rank `n` at the class of `1`
and `0` at every other class. -/
theorem hattoriStallingsRank_of_basis {ι : Type*} [Fintype ι] (b : Basis ι R[G] P) :
    hattoriStallingsRank R G P = Finsupp.single 1 (Fintype.card ι : R) := by
  rw [hattoriStallingsRank_eq_sum_of_retract b .id .id (by simp)]
  simp [one_def, Finsupp.mapDomain_single, ConjClasses.one_eq_mk_one]

variable (R G) in
/-- The Hattori–Stallings rank of the regular module is concentrated at the class of `1`. -/
@[simp]
theorem hattoriStallingsRank_self :
    hattoriStallingsRank R G R[G] = Finsupp.single 1 1 := by
  simp [hattoriStallingsRank_of_basis (Basis.singleton Unit R[G])]

/-- **Base change** along `φ : R →+* S` applies `φ` to the values of the Hattori–Stallings rank. -/
@[simp]
theorem hattoriStallingsRank_balancedExtension_mapRingHom {S : Type*} [CommRing S]
    (φ : R →+* S) :
    hattoriStallingsRank S G (BalancedExtension (mapRingHom G φ) P) =
      (hattoriStallingsRank R G P).mapRange φ (map_zero φ) := by
  simpa using LinearMap.conjClassesTrace_balancedExtension_mapRingHom φ
    (LinearMap.id : Module.End R[G] P)

/-- **Induction** along a group homomorphism `p : H →* G`: the value of the Hattori–Stallings rank
of the induced module at a class `C` of `G` is the sum of the values at the classes of `H` which
map into `C`. -/
@[simp]
theorem hattoriStallingsRank_balancedExtension_mapDomainRingHom {H Q : Type*} [Group H]
    [AddCommGroup Q] [Module R[H] Q] [Module.Finite R[H] Q] [Module.Projective R[H] Q]
    (p : H →* G) :
    hattoriStallingsRank R G (BalancedExtension (mapDomainRingHom R p) Q) =
      Finsupp.mapDomain (ConjClasses.map p) (hattoriStallingsRank R H Q) := by
  simpa using LinearMap.conjClassesTrace_balancedExtension_mapDomainRingHom p
    (LinearMap.id : Module.End R[H] Q)

/-- **Restriction to a subgroup** `H` multiplies the value of the Hattori–Stallings rank at the
class of `1` by the index of `H`. -/
theorem hattoriStallingsRank_apply_one_eq_index_mul (H : Subgroup G) [Module R[H] P]
    [Module.Finite R[H] P] [Module.Projective R[H] P]
    (hP : ∀ (r : R[H]) (p : P), r • p = mapDomainRingHom R H.subtype r • p) :
    hattoriStallingsRank R H P 1 = H.index * hattoriStallingsRank R G P 1 := by
  simpa using LinearMap.conjClassesTrace_apply_one_eq_index_mul H hP
    (LinearMap.id : Module.End R[G] P) (LinearMap.id : Module.End R[H] P) (by simp)

/-- The values of the Hattori–Stallings rank add up to the trace of the identity of
`R ⊗_{R[G]} P`. -/
theorem sum_hattoriStallingsRank :
    (hattoriStallingsRank R G P).sum (fun _ r ↦ r) =
      LinearMap.projectiveTrace R (BalancedExtension (augmentation R G) P) .id := by
  simpa using LinearMap.sum_conjClassesTrace (LinearMap.id : Module.End R[G] P)

/-- If `R ⊗_{R[G]} P` is free, for instance if `R` is a field or `ℤ`, then the values of the
Hattori–Stallings rank of `P` add up to its rank. -/
theorem sum_hattoriStallingsRank_eq_finrank
    [Module.Free R (BalancedExtension (augmentation R G) P)] :
    (hattoriStallingsRank R G P).sum (fun _ r ↦ r) =
      (finrank R (BalancedExtension (augmentation R G) P) : R) := by
  rw [sum_hattoriStallingsRank, LinearMap.projectiveTrace_eq_trace, LinearMap.trace_id]

end Module

end
