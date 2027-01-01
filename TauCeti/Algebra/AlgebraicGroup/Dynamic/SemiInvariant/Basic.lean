/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Over
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.ExteriorStabilizer.PrincipalIdealRing
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Cocharacter
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Span

/-!
# Semi-invariant functions for a dynamic parabolic subgroup

Let `λ` be a cocharacter of an affine group `G` over a commutative ring `R`, with dynamic parabolic
`P(λ)` and opposite unipotent subgroup `U(-λ)`. A function `f` on `G` is a *parabolic
semi-invariant* for `λ` (`TauCeti.Cocharacter.IsParabolicSemiInvariant`) if `f(1) = 1`, and if
`f(g p) = f(g) f(p)` for `p` in `P(λ)` and `f(λ(s) g) = f(λ(s)) f(g)`. A function `f` is
*separating* over an `R`-algebra `k` (`TauCeti.Cocharacter.IsSeparatingOver`) if the only element of
`U(-λ)(k)` that fixes `f` under right translation by points over `k` is `1`. A parabolic
semi-invariant is *separating* (`TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant`) if it is
so over every algebraically closed field.

The model is the upper left entry of a matrix in `SL₂`, for the group `P(λ)` of upper triangular
matrices. In the existence theorem `f` is the matrix coefficient `g ↦ φ(g v)` of a vector `v`
spanning a line with stabilizer `P(λ)`, for a functional `φ` of the same weight as `v` with
`φ(v) = 1`.

Such a function exists when `R` is a principal ideal domain and `G` is smooth, and it is separating
over every algebraically closed field over which `P(λ)` is a parabolic subgroup
(`TauCeti.Cocharacter.exists_isParabolicSemiInvariant_and_forall_isSeparatingOver`). Chevalley's
theorem over `R` provides `v`. The separation property uses that `G/P(λ)` is proper over such a
field: if `u ∈ U(-λ)` moves `v` but not the values `φ(g v)`, then the component `w` of `u v - v` of
highest weight for `-λ` (lowest weight for `λ`) spans a line in the closure of the orbit of the line
of `v`, so in the orbit. But `φ` vanishes on the orbit of `w`, and not on `v`.

## Main definitions and results

* `TauCeti.Cocharacter.IsParabolicSemiInvariant`: parabolic semi-invariant functions.
* `TauCeti.Cocharacter.IsSeparatingOver`: functions that are separating over an `R`-algebra.
* `TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant`: parabolic semi-invariant functions that
  are separating over every algebraically closed field.
* `TauCeti.Cocharacter.IsParabolicSemiInvariant.isUnit_apply` and
  `TauCeti.Cocharacter.IsParabolicSemiInvariant.apply_eq_one_of_mem_unipotent`: they are
  invertible on `P(λ)` and equal to `1` on `U(λ)`.
* `TauCeti.Cocharacter.IsParabolicSemiInvariant.apply_limit_oppositeCocharacter` and
  `TauCeti.Cocharacter.IsParabolicSemiInvariant.apply_mul_of_mem_parabolic_oppositeCocharacter`:
  on `P(-λ)` they are multiplicative and depend only on the component in `Z(λ)`.
* `TauCeti.Cocharacter.IsParabolicSemiInvariant.exists_mem_cocharacterWeightSpace`: over a domain,
  they are weight vectors for `λ`.
* `TauCeti.Cocharacter.IsParabolicSemiInvariant.baseChange`,
  `TauCeti.Cocharacter.isSeparatingOver_baseChange_iff` and
  `TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant.baseChange`: behaviour under base change.
* `TauCeti.Comodule.basePointsRepresentation_eq_of_matrixCoefficient_eq`: the separation property
  for a matrix coefficient on a projective orbit with parabolic stabilizer.
* `TauCeti.Cocharacter.isParabolicSemiInvariant_matrixCoefficient`: the matrix coefficient of a
  weight vector whose line is stable under `P(λ)`, for a functional of the same weight, is a
  parabolic semi-invariant.
* `TauCeti.Cocharacter.isSeparatingOver_matrixCoefficient`: it is separating over the algebraically
  closed fields over which `P(λ)` is parabolic, if `P(λ)` is the stabilizer of the line.
* `TauCeti.Cocharacter.exists_isParabolicSemiInvariant_and_forall_isSeparatingOver` and
  `TauCeti.Cocharacter.exists_isSeparatingParabolicSemiInvariant`: existence over a principal ideal
  domain.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 4, 13 and 17.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open scoped TensorProduct
open CategoryTheory WithConv TauCeti TauCeti.Cocharacter AlgebraicGeometry

universe u

namespace TauCeti.Comodule

variable {k : Type u} [Field k] [IsAlgClosed k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  [IsReduced G] {V : Type u} [AddCommGroup V] [Module k V] [Comodule k G V] [Module.Finite k V]

/-- **Matrix coefficients separate a unipotent orbit.** Let `v` be a weight vector for the
cocharacter `μ` of a reduced group `G` over an algebraically closed field, such that the stabilizer
of the line of `v` contains a Borel subgroup, and let `φ` be a functional with `φ(v) ≠ 0`. If
`u ∈ U(μ)` and `φ(g u v) = φ(g v)` for all `g`, then `u v = v`. -/
theorem basePointsRepresentation_eq_of_matrixCoefficient_eq (μ : G →ₐc[k] LaurentPolynomial k)
    {v : V} {a : ℤ} (hv : v ∈ μ.cocharacterWeightSpace V a) {B : HopfIdeal k G}
    (hB : HopfIdeal.IsBorelOverAlgClosed k G B) (hstab : (k ∙ v).stabilizerHopfIdeal G ≤ B)
    {φ : Module.Dual k V} (hφ : φ v ≠ 0) {u : WithConv (G →ₐ[k] k)} (hu : u ∈ unipotent k μ)
    (h : matrixCoefficient (C := G) φ (basePointsRepresentation V u v) =
      matrixCoefficient (C := G) φ v) :
    basePointsRepresentation V u v = v := by
  have hun {w : V} (hw : w ≠ 0) : Module.IsUnimodular k w :=
    Module.isUnimodular_iff.mpr (Module.Projective.exists_dual_eq_one k hw)
  have hv0 : v ≠ 0 := fun h ↦ hφ (by simp [h])
  have hm := (isUnimodular_basePointsRepresentation_iff u v).mpr (hun hv0)
  obtain ⟨huP, hu1⟩ := mem_unipotent_iff.mp hu
  have hvF := μ.cocharacterWeightSpace_le_weightFiltration V le_rfl hv
  set m := basePointsRepresentation V u v
  -- Suppose that `u v - v`, whose weights are all larger than `a`, has a highest weight `n`.
  have hd : m - v ∈ μ.weightFiltration V (a + 1) :=
    (μ.basePointsRepresentation_sub_mem_weightFiltration_iff ⟨u, huP⟩ hvF).mpr (by simp [hu1])
  by_contra hne
  obtain ⟨n, hn, hmax⟩ :=
    μ.exists_cocharacterWeightProj_ne_zero_and_forall_gt (sub_ne_zero.mpr hne)
  have han : a < n := by
    by_contra! h
    exact hn (μ.mem_weightFiltration_iff.mp hd n (by lia))
  have hproj (i : ℤ) (hi : a < i) :
      μ.cocharacterWeightProj V i (m - v) = μ.cocharacterWeightProj V i m := by
    rw [map_sub, μ.cocharacterWeightProj_of_mem_of_ne hi.ne' hv, sub_zero]
  -- The component `w` of highest weight is killed by the matrix coefficients of `φ`.
  have hw : matrixCoefficient (C := G) φ (μ.cocharacterWeightProj V n (m - v)) = 0 := by
    have h1 := μ.map_cocharacterWeightProj (matrixCoefficientHom (C := G) φ) n (m - v)
    rwa [map_sub (matrixCoefficientHom φ), matrixCoefficientHom_apply, matrixCoefficientHom_apply,
      matrixCoefficientHom_apply, h, sub_self, map_zero] at h1
  rw [hproj n han] at hw hn
  set w := μ.cocharacterWeightProj V n m
  -- The line through `w` is a limit of the orbit of `[v]`, which is closed, so it is `g [v]`.
  have := hB.isProper_projectiveOrbitToSpec_of_le hstab
    (fppfHomogeneousQuotientIsoLineOrbitPoints (H := G.obj) v (hun hv0))
  have hcl := μ.projectiveOrbitMap_cocharacterWeightProj_mem_closure (H := G) hm
    (fun i hi ↦ hproj i (han.trans hi) ▸ hmax i hi) (hun hn)
  rw [← range_projectiveOrbitMap_eq_of_span_basePointsRepresentation_eq (hun hv0) hm rfl,
    (isClosed_range_projectiveOrbitMap_of_isProper v (hun hv0)).closure_eq] at hcl
  obtain ⟨g, hg⟩ := exists_span_basePointsRepresentation_eq_of_mem_range v (hun hv0) w (hun hn) hcl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hg ▸ Submodule.mem_span_singleton_self w)
  -- Hence `φ` vanishes at `g⁻¹ w = c v`, although `φ v ≠ 0`.
  have hgw : basePointsRepresentation V g⁻¹ w = c • v := by
    rw [← hc, map_smul, Representation.inv_self_apply]
  have h0 := apply_matrixCoefficient (g⁻¹) φ w
  rw [hw, map_zero, hgw, map_smul, smul_eq_mul, eq_comm, mul_eq_zero, or_iff_left hφ] at h0
  exact hn (by rw [← hc, h0, zero_smul])

end TauCeti.Comodule

namespace TauCeti.Cocharacter

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [HopfAlgebra R H]

/-- A function `f` on an affine group `G` over `R` is a **parabolic semi-invariant** for the
cocharacter `λ` if `f(1) = 1`, and it transforms by the character `f|_{P(λ)}` under right
translation by the dynamic parabolic and by the character `f ∘ λ` under left translation by `λ`. -/
structure IsParabolicSemiInvariant (l : H →ₐc[R] LaurentPolynomial R) (f : H) : Prop where
  /-- The function is normalized by `f(1) = 1`. -/
  counit_eq_one : Coalgebra.counit (R := R) f = 1
  /-- Right translation by a point `p` of `P(λ)` multiplies `f` by `f(p)`. -/
  apply_mul_of_mem_parabolic : ∀ {A : Type u} [CommRing A] [Algebra R A]
    (g : WithConv (H →ₐ[R] A)) {p : WithConv (H →ₐ[R] A)}, p ∈ parabolic A l →
      (g * p).ofConv f = g.ofConv f * p.ofConv f
  /-- Left translation by `λ(s)` multiplies `f` by `f(λ(s))`. -/
  apply_pointsHom_mul : ∀ {A : Type u} [CommRing A] [Algebra R A] (s : Aˣ)
    (g : WithConv (H →ₐ[R] A)),
      (pointsHom A l s * g).ofConv f = (pointsHom A l s).ofConv f * g.ofConv f

/-- A function `f` on an affine group `G` over `R` is **separating over** the `R`-algebra `k`, for
the cocharacter `λ`, if only the trivial element of `U(-λ)(k)` fixes the values of `f` on `G(k)`
under right translation. -/
@[mk_iff]
structure IsSeparatingOver (k : Type*) [CommRing k] [Algebra R k]
    (l : H →ₐc[R] LaurentPolynomial R) (f : H) : Prop where
  /-- An element of `U(-λ)(k)` that fixes `f` under right translation is trivial. -/
  eq_one_of_forall_apply_mul_eq : ∀ {u : WithConv (H →ₐ[R] k)},
    u ∈ unipotent k l.oppositeCocharacter →
      (∀ x : WithConv (H →ₐ[R] k), (x * u).ofConv f = x.ofConv f) → u = 1

/-- A parabolic semi-invariant `f` for the cocharacter `λ` of an affine group over `R` is
**separating** if it is separating over every algebraically closed field over `R`. -/
structure IsSeparatingParabolicSemiInvariant (l : H →ₐc[R] LaurentPolynomial R) (f : H) : Prop
    extends IsParabolicSemiInvariant l f where
  /-- Over an algebraically closed field, only the trivial element of `U(-λ)` fixes `f`. -/
  isSeparatingOver : ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k], IsSeparatingOver k l f

namespace IsParabolicSemiInvariant

variable {l : H →ₐc[R] LaurentPolynomial R} {f : H}

/-- A semi-invariant function takes the value `1` at the unit of the group. -/
theorem apply_one (hf : IsParabolicSemiInvariant l f) {A : Type*} [CommRing A]
    [Algebra R A] :
    (1 : WithConv (H →ₐ[R] A)).ofConv f = 1 := by
  rw [AlgHom.convOne_apply, hf.counit_eq_one, map_one]

/-- The values of a semi-invariant function at a point of `P(λ)` and at its inverse are inverse to
each other. -/
theorem apply_mul_apply_inv (hf : IsParabolicSemiInvariant l f) {A : Type u} [CommRing A]
    [Algebra R A] {p : WithConv (H →ₐ[R] A)} (hp : p ∈ parabolic A l) :
    p.ofConv f * p⁻¹.ofConv f = 1 := by
  rw [← hf.apply_mul_of_mem_parabolic _ (inv_mem hp), mul_inv_cancel, hf.apply_one]

/-- A semi-invariant function is invertible on `P(λ)`. -/
theorem isUnit_apply (hf : IsParabolicSemiInvariant l f) {A : Type u} [CommRing A]
    [Algebra R A] {p : WithConv (H →ₐ[R] A)} (hp : p ∈ parabolic A l) : IsUnit (p.ofConv f) :=
  .of_mul_eq_one _ (hf.apply_mul_apply_inv hp)

/-- A semi-invariant function is constant along the family `λ(T) g λ(T)⁻¹`, for every point `g` of
`G`. -/
theorem apply_conjugate (hf : IsParabolicSemiInvariant l f) {A : Type u} [CommRing A]
    [Algebra R A] (g : WithConv (H →ₐ[R] A)) :
    (conjugate A l g).ofConv f = LaurentPolynomial.C (g.ofConv f) := by
  have hs : genericPoint A l ∈ parabolic _ l := levi_le_parabolic (genericPoint_mem_levi l)
  calc (conjugate A l g).ofConv f
    _ = (genericPoint A l).ofConv f * (genericPoint A l)⁻¹.ofConv f *
        (constPoint A g).ofConv f := by
      rw [conjugate_apply, hf.apply_mul_of_mem_parabolic _ (inv_mem hs),
        genericPoint_eq_pointsHom, hf.apply_pointsHom_mul]
      ring
    _ = LaurentPolynomial.C (g.ofConv f) := by
      rw [hf.apply_mul_apply_inv hs, one_mul, constPoint_ofConv_apply]

/-- A semi-invariant function takes the same value at a point of `P(λ)` and at its limit in
`Z(λ)`. -/
theorem apply_limit (hf : IsParabolicSemiInvariant l f) {A : Type u} [CommRing A]
    [Algebra R A] (p : parabolic A l) : (limit A l p).ofConv f = p.val.ofConv f := by
  rw [limit_apply_eq_coeff_conjugate, hf.apply_conjugate, LaurentPolynomial.C_apply,
    ite_eq_left rfl]

/-- A semi-invariant function takes the same value at a point of `P(-λ)` and at its limit in
`Z(λ)`. -/
theorem apply_limit_oppositeCocharacter (hf : IsParabolicSemiInvariant l f) {A : Type u}
    [CommRing A] [Algebra R A] (q : parabolic A l.oppositeCocharacter) :
    (limit A l.oppositeCocharacter q).ofConv f = q.val.ofConv f := by
  rw [limit_apply_eq_coeff_conjugate, coeff_conjugate_oppositeCocharacter, hf.apply_conjugate,
    LaurentPolynomial.C_apply, ite_eq_left neg_zero]

/-- A semi-invariant function takes the value `1` on the unipotent subgroup `U(λ)`. -/
theorem apply_eq_one_of_mem_unipotent (hf : IsParabolicSemiInvariant l f) {A : Type u}
    [CommRing A] [Algebra R A] {u : WithConv (H →ₐ[R] A)} (hu : u ∈ unipotent A l) :
    u.ofConv f = 1 := by
  obtain ⟨hP, h⟩ := mem_unipotent_iff.mp hu
  rw [← hf.apply_limit ⟨u, hP⟩, h, hf.apply_one]

/-- A semi-invariant function takes the value `1` on the opposite unipotent subgroup `U(-λ)`. -/
theorem apply_eq_one_of_mem_unipotent_oppositeCocharacter
    (hf : IsParabolicSemiInvariant l f) {A : Type u} [CommRing A] [Algebra R A]
    {u : WithConv (H →ₐ[R] A)} (hu : u ∈ unipotent A l.oppositeCocharacter) : u.ofConv f = 1 := by
  obtain ⟨hP, h⟩ := mem_unipotent_iff.mp hu
  rw [← hf.apply_limit_oppositeCocharacter ⟨u, hP⟩, h, hf.apply_one]

/-- A semi-invariant function is multiplicative on `P(-λ)`. -/
theorem apply_mul_of_mem_parabolic_oppositeCocharacter
    (hf : IsParabolicSemiInvariant l f) {A : Type u} [CommRing A] [Algebra R A]
    {p q : WithConv (H →ₐ[R] A)} (hp : p ∈ parabolic A l.oppositeCocharacter)
    (hq : q ∈ parabolic A l.oppositeCocharacter) :
    (p * q).ofConv f = p.ofConv f * q.ofConv f := by
  have hz : limit A l.oppositeCocharacter ⟨q, hq⟩ ∈ parabolic A l :=
    levi_le_parabolic (by simpa using limit_mem_levi (l := l.oppositeCocharacter) ⟨q, hq⟩)
  rw [← hf.apply_limit_oppositeCocharacter ⟨p, hp⟩, ← hf.apply_limit_oppositeCocharacter ⟨q, hq⟩,
    ← hf.apply_mul_of_mem_parabolic _ hz, ← map_mul, hf.apply_limit_oppositeCocharacter,
    Subgroup.coe_mul]

/-- Right translation by a point `p` of `P(λ)` multiplies a parabolic semi-invariant function `f`
by `f(p)`. -/
theorem rightTranslationAlgHom_apply_eq_smul (hf : IsParabolicSemiInvariant l f)
    {p : WithConv (H →ₐ[R] R)} (hp : p ∈ parabolic R l) :
    HopfAlgebra.rightTranslationAlgHom p f = p.ofConv f • f := by
  have h := hf.apply_mul_of_mem_parabolic (toConv (AlgHom.id R H))
    (parabolic_le_comap (Algebra.ofId R H) hp)
  rw [← HopfAlgebra.toConv_rightTranslationAlgHom] at h
  simpa [Algebra.smul_def, mul_comm] using h

/-- Over a domain, a parabolic semi-invariant function for the cocharacter `λ` is a weight vector
for `λ` in the regular representation. -/
theorem exists_mem_cocharacterWeightSpace [IsDomain R] (hf : IsParabolicSemiInvariant l f) :
    ∃ n, f ∈ l.cocharacterWeightSpace H n := by
  let j : LaurentPolynomial R →ₐ[R] LaurentPolynomial R ⊗[R] H := Algebra.TensorProduct.includeLeft
  let i : H →ₐ[R] LaurentPolynomial R ⊗[R] H := Algebra.TensorProduct.includeRight
  have hp : AlgHom.mapValue j (genericPoint R l) ∈ parabolic (LaurentPolynomial R ⊗[R] H) l :=
    parabolic_le_comap j (levi_le_parabolic (genericPoint_mem_levi l))
  have h := hf.apply_mul_of_mem_parabolic (toConv i) hp
  refine l.exists_mem_cocharacterWeightSpace_of_endOfPoint_genericPoint_eq
    (φ := Coalgebra.counit) (c := (genericPoint R l).ofConv f) (by simp [hf.counit_eq_one]) ?_
  have h1 : (genericPoint R l).ofConv f ⊗ₜ[R] f =
      (toConv i * AlgHom.mapValue j (genericPoint R l)).ofConv f := by
    rw [h]
    simp [i, j]
  rw [h1, Comodule.endOfPoint_tmul, one_smul, Comodule.instSelf_coact, AlgHom.convMul_apply]
  induction Coalgebra.comul (R := R) f using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul z w => simp [i, j]

/-- The base change of a parabolic semi-invariant function is a parabolic semi-invariant. -/
theorem baseChange (hf : IsParabolicSemiInvariant l f) (S : Type u) [CommRing S] [Algebra R S] :
    IsParabolicSemiInvariant (l.baseChangeCocharacter S) (1 ⊗ₜ[R] f : S ⊗[R] H) := by
  refine ⟨by simp [hf.counit_eq_one], fun {A} _ _ g p hp ↦ ?_, fun {A} _ _ s g ↦ ?_⟩
  all_goals
    let _ : Algebra R A := ((algebraMap S A).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower R S A := .of_algebraMap_eq' (RingHom.algebraMap_toAlgebra _)
    obtain ⟨g, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).surjective g
  · obtain ⟨p, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).surjective p
    rw [baseChangePointsMulEquiv_mem_parabolic_iff] at hp
    simpa only [← map_mul, AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul]
      using hf.apply_mul_of_mem_parabolic g hp
  · simpa only [← baseChangePointsMulEquiv_pointsHom, ← map_mul,
      AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul] using hf.apply_pointsHom_mul s g

end IsParabolicSemiInvariant

/-- For an algebra `k` over `S`, a function on an affine group over `R` is separating over `k` if
and only if its base change to `S` is. -/
@[simp]
theorem isSeparatingOver_baseChange_iff {l : H →ₐc[R] LaurentPolynomial R} {f : H} {S : Type u}
    [CommRing S] [Algebra R S] {k : Type*} [CommRing k] [Algebra R k] [Algebra S k]
    [IsScalarTower R S k] :
    IsSeparatingOver k (l.baseChangeCocharacter S) (1 ⊗ₜ[R] f : S ⊗[R] H) ↔
      IsSeparatingOver k l f := by
  simp [isSeparatingOver_iff, (AlgHom.baseChangePointsMulEquiv (k := R) (K := S)).surjective.forall,
    ← map_mul]

/-- The base change of a separating parabolic semi-invariant function is a separating parabolic
semi-invariant. -/
theorem IsSeparatingParabolicSemiInvariant.baseChange {l : H →ₐc[R] LaurentPolynomial R} {f : H}
    (hf : IsSeparatingParabolicSemiInvariant l f) (S : Type u) [CommRing S] [Algebra R S] :
    IsSeparatingParabolicSemiInvariant (l.baseChangeCocharacter S) (1 ⊗ₜ[R] f : S ⊗[R] H) := by
  refine ⟨hf.toIsParabolicSemiInvariant.baseChange S, fun k _ _ _ ↦ ?_⟩
  let _ : Algebra R k := ((algebraMap S k).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S k := .of_algebraMap_eq' (RingHom.algebraMap_toAlgebra _)
  exact isSeparatingOver_baseChange_iff.mpr (hf.isSeparatingOver k)

/-- **Matrix coefficients that are separating.** Let `v` be a weight vector for the cocharacter `λ`
in a representation of `G`, such that the stabilizer of the line of `v` is `P(λ)`. Let `k` be an
algebraically closed field over which `G` is reduced and `P(λ)` is a parabolic subgroup. If `φ` is a
functional such that `φ(v)` is not zero in `k`, then the matrix coefficient `g ↦ φ(g v)` is
separating over `k`. -/
theorem isSeparatingOver_matrixCoefficient [Algebra.FiniteType R H]
    (l : H →ₐc[R] LaurentPolynomial R) {V : Type u} [AddCommGroup V] [Module R V]
    [Comodule R H V] [Module.Finite R V] {v : V}
    (hstab : ∀ (A : Type u) [CommRing A] [Algebra R A] (p : WithConv (H →ₐ[R] A)),
      p ∈ parabolic A l ↔ ((R ∙ v).baseChange A).map (Comodule.endOfPoint V p.ofConv) =
        (R ∙ v).baseChange A)
    {n : ℤ} (hv : v ∈ l.cocharacterWeightSpace V n) {φ : Module.Dual R V}
    {k : Type u} [Field k] [Algebra R k] [IsAlgClosed k] [IsReduced (k ⊗[R] H)]
    (hφ : algebraMap R k (φ v) ≠ 0)
    (hk : HopfIdeal.IsParabolicOverAlgClosed k (.of k (k ⊗[R] H))
      (parabolicDefiningHopfIdeal (l.baseChangeCocharacter k))) :
    IsSeparatingOver k l (Comodule.matrixCoefficient φ v) := by
  refine ⟨fun {u} hu h ↦ ?_⟩
  obtain ⟨B, hB, hle⟩ := hk.exists_le_isBorelOverAlgClosed
  let G : FiniteTypeCommHopfAlgCat.{u, u} k := .of k (k ⊗[R] H)
  have : IsReduced G := ‹IsReduced (k ⊗[R] H)›
  let _ : Comodule k G (k ⊗[R] V) := Comodule.baseChange (R := R) (H := H) (M := V) k
  let μ := (l.baseChangeCocharacter k).oppositeCocharacter
  have hvμ : (1 ⊗ₜ v : k ⊗[R] V) ∈ μ.cocharacterWeightSpace (k ⊗[R] V) (-n) := by
    rw [BialgHom.cocharacterWeightSpace_oppositeCocharacter, neg_neg,
      l.cocharacterWeightSpace_baseChange]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hv
  have huμ : AlgHom.baseChangePointsMulEquiv (K := k) u ∈ unipotent k μ := by simpa [μ] using hu
  -- The geometric fibre of `P(λ)` stabilizes the line, so the stabilizer contains `B`.
  have hstabB : (k ∙ (1 ⊗ₜ v : k ⊗[R] V)).stabilizerHopfIdeal G ≤ B := by
    refine le_trans ((Submodule.stabilizerHopfIdeal_le_iff_forall_mapsTo _ _).mpr
      fun A p hp ↦ ?_) hle
    rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal] at hp
    let _ : Algebra R A := ((algebraMap k A).comp (algebraMap R k)).toAlgebra
    have : IsScalarTower R k A := .of_algebraMap_eq' (RingHom.algebraMap_toAlgebra _)
    obtain ⟨p, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := k)).surjective p
    rw [baseChangePointsMulEquiv_mem_parabolic_iff] at hp
    obtain ⟨c, hc⟩ := Submodule.map_baseChange_span_singleton_le_iff.mp ((hstab A p).mp hp).le
    refine Set.mapsTo_iff_image_subset.mpr
      (Submodule.map_baseChange_span_singleton_le_iff.mpr ⟨c, ?_⟩)
    rw [AlgHom.baseChangePointsMulEquiv_apply_ofConv]
    exact (Comodule.endOfPoint_liftEquiv_one_tmul_eq_tmul_iff (K := k) p.ofConv c
      (1 ⊗ₜ v : k ⊗[R] V)).mpr (by simpa [TensorProduct.smul_tmul'] using hc)
  have key := Comodule.basePointsRepresentation_eq_of_matrixCoefficient_eq (G := G) μ hvμ hB
    hstabB (φ := φ.baseChange k) (by simpa [Algebra.smul_def] using hφ) huμ <| by
      refine eq_of_forall_algHom_apply_eq (k := k) (K := k) fun x ↦ ?_
      obtain ⟨y, hy⟩ := (AlgHom.baseChangePointsMulEquiv (k := R) (K := k)).surjective (toConv x)
      have hx (w : k ⊗[R] V) : x (Comodule.matrixCoefficient (C := G) (φ.baseChange k) w) =
          φ.baseChange k (Comodule.endOfPoint V y.ofConv w) := by
        rw [← Comodule.basePointsRepresentation_baseChangePointsMulEquiv, hy]
        exact Comodule.apply_matrixCoefficient (toConv x) _ w
      rw [hx, hx, Comodule.basePointsRepresentation_baseChangePointsMulEquiv,
        ← LinearMap.comp_apply (Comodule.endOfPoint V y.ofConv), ← Comodule.endOfPoint_convMul]
      simpa only [Comodule.baseChange_endOfPoint_one_tmul] using h y
  rw [Comodule.basePointsRepresentation_baseChangePointsMulEquiv] at key
  have hP : u ∈ parabolic k l := (hstab k u).mpr <| by
    rw [Submodule.baseChange_span, Set.image_singleton, TensorProduct.mk_apply,
      Submodule.map_span, Set.image_singleton, key]
  exact Subgroup.disjoint_def.mp
    (disjoint_unipotent_parabolic_oppositeCocharacter l.oppositeCocharacter) hu (by simpa using hP)

/-- **Matrix coefficients that are parabolic semi-invariants.** Let `V` be a representation of an
affine group `G`, let `λ` be a cocharacter, and let `v ∈ V` be a vector of weight `n` such that
`P(λ)` stabilizes the line of `v`. If `φ` is a functional with `φ(v) = 1` and `πₙ` is the projection
onto weight `n`, then the matrix coefficient `g ↦ φ(πₙ(g v))` is a parabolic semi-invariant for
`λ`. -/
theorem isParabolicSemiInvariant_matrixCoefficient {l : H →ₐc[R] LaurentPolynomial R}
    {V : Type*} [AddCommGroup V] [Module R V] [Comodule R H V] {v : V}
    (hstab : ∀ (A : Type u) [CommRing A] [Algebra R A] (p : WithConv (H →ₐ[R] A)),
      p ∈ parabolic A l → ((R ∙ v).baseChange A).map (Comodule.endOfPoint V p.ofConv) ≤
        (R ∙ v).baseChange A)
    {n : ℤ} (hv : v ∈ l.cocharacterWeightSpace V n) {φ : Module.Dual R V} (hφ : φ v = 1) :
    IsParabolicSemiInvariant l
      (Comodule.matrixCoefficient (C := H) (φ ∘ₗ l.cocharacterWeightProj V n) v) := by
  let ℓ : Module.Dual R V := φ ∘ₗ l.cocharacterWeightProj V n
  have hℓ : ℓ v = 1 := by simp [ℓ, l.cocharacterWeightProj_of_mem hv, hφ]
  -- The value of the matrix coefficient at a point, and at a product.
  have hval {A : Type u} [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] A)) :
      g.ofConv (Comodule.matrixCoefficient ℓ v) =
        Module.Dual.baseChange A ℓ (Comodule.endOfPoint V g.ofConv (1 ⊗ₜ v)) :=
    (Comodule.baseChange_endOfPoint_one_tmul g.ofConv ℓ v).symm
  have hmul {A : Type u} [CommRing A] [Algebra R A] (g h : WithConv (H →ₐ[R] A)) :
      (g * h).ofConv (Comodule.matrixCoefficient ℓ v) = Module.Dual.baseChange A ℓ
        (Comodule.endOfPoint V g.ofConv (Comodule.endOfPoint V h.ofConv (1 ⊗ₜ v))) := by
    rw [hval, Comodule.endOfPoint_convMul, LinearMap.comp_apply]
  refine ⟨by simpa [ℓ] using hℓ, fun {A} _ _ g p hp ↦ ?_, fun s g ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Submodule.map_baseChange_span_singleton_le_iff.mp (hstab A p hp)
    have h1 : (c ⊗ₜ[R] v : A ⊗[R] V) = c • (1 ⊗ₜ v) := by simp [TensorProduct.smul_tmul']
    have h2 : Module.Dual.baseChange A ℓ (1 ⊗ₜ v) = 1 := by simp [hℓ]
    rw [hmul, hval, hval, hc, h1]
    simp only [map_smul, h2, smul_eq_mul, mul_one, mul_comm]
  · rw [hmul, hval, hval, l.baseChange_comp_cocharacterWeightProj_endOfPoint_pointsHom,
      l.baseChange_comp_cocharacterWeightProj_endOfPoint_pointsHom]
    simp [ℓ, l.cocharacterWeightProj_of_mem hv, hφ]

/-- **Existence of parabolic semi-invariants.** Let `G` be a smooth affine group over a principal
ideal domain and `λ` a cocharacter. There is a parabolic semi-invariant function for `λ` that is
separating over every algebraically closed field over which `P(λ)` is a parabolic subgroup. -/
theorem exists_isParabolicSemiInvariant_and_forall_isSeparatingOver [IsDomain R]
    [IsPrincipalIdealRing R] [Algebra.Smooth R H] (l : H →ₐc[R] LaurentPolynomial R) :
    ∃ f : H, IsParabolicSemiInvariant l f ∧ ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k],
      HopfIdeal.IsParabolicOverAlgClosed k (.of k (k ⊗[R] H))
        (parabolicDefiningHopfIdeal (l.baseChangeCocharacter k)) → IsSeparatingOver k l f := by
  have := Algebra.FiniteType.isNoetherianRing R H
  have : Module.Flat R H := inferInstance
  have : Algebra.Smooth R (CommHopfAlgCat.quotient (.of R H) (parabolicDefiningHopfIdeal l)) :=
    l.smooth_quotient_parabolicDefiningHopfIdeal
  have : Module.Flat R (CommHopfAlgCat.quotient (.of R H) (parabolicDefiningHopfIdeal l)) :=
    inferInstance
  obtain ⟨V, _, _, _, _, _, v, hv, hstab⟩ :=
    (parabolicDefiningHopfIdeal l).exists_comodule_mem_quotientPointsSubgroup_iff.{u, u, u}
      (H := .of R H) (IsNoetherian.noetherian _)
  have hP (A : Type u) [CommRing A] [Algebra R A] (p : WithConv (H →ₐ[R] A)) :
      p ∈ parabolic A l ↔ ((R ∙ v).baseChange A).map (Comodule.endOfPoint V p.ofConv) =
        (R ∙ v).baseChange A := by
    rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal]
    exact hstab (.of R A) p
  obtain ⟨c, hcl⟩ := Submodule.map_baseChange_span_singleton_le_iff.mp
    ((hP _ _).mp (levi_le_parabolic (genericPoint_mem_levi (A := R) l))).le
  obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.mp hv
  obtain ⟨n, hvn⟩ :=
    l.exists_mem_cocharacterWeightSpace_of_endOfPoint_genericPoint_eq (φ := φ) (by simp [hφ]) hcl
  refine ⟨_, isParabolicSemiInvariant_matrixCoefficient (fun A _ _ p hp ↦ ((hP A p).mp hp).le)
    hvn hφ, fun k _ _ _ hk ↦ ?_⟩
  have := isReduced_of_smooth k (k ⊗[R] H)
  exact isSeparatingOver_matrixCoefficient l hP hvn
    (by simp [l.cocharacterWeightProj_of_mem hvn, hφ]) hk

/-- **Existence of separating parabolic semi-invariants.** Let `G` be a smooth affine group over a
principal ideal domain and `λ` a cocharacter such that `P(λ)` is a parabolic subgroup. There is a
separating parabolic semi-invariant function for `λ`. -/
theorem exists_isSeparatingParabolicSemiInvariant [IsDomain R] [IsPrincipalIdealRing R]
    [Algebra.Smooth R H] (l : H →ₐc[R] LaurentPolynomial R)
    (hl : HopfIdeal.IsParabolicOver R (.of R H) (parabolicDefiningHopfIdeal l)) :
    ∃ f : H, IsSeparatingParabolicSemiInvariant l f := by
  obtain ⟨f, hf, hsep⟩ := exists_isParabolicSemiInvariant_and_forall_isSeparatingOver l
  refine ⟨f, hf, fun k _ _ _ ↦ hsep k ?_⟩
  rw [← baseChangeHopfIdeal_parabolicDefiningHopfIdeal]
  exact hl.geometricFiber k

end TauCeti.Cocharacter
