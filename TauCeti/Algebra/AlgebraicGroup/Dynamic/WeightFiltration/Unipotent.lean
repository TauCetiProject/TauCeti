/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Bounds
import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
import TauCeti.Algebra.Module.Filtration.Unipotent

/-!
# The dynamic unipotent subgroup and the graded pieces of the weight filtration

Let `l` be a cocharacter of an affine group `G = Spec H` over a commutative semiring `R`, and let
`A` be a commutative `R`-algebra. A representation `V` of `G` has weight spaces `Vₙ` and a
decreasing filtration `Fᵃ V`, the sum of the `Vₙ` with `n ≥ a`. Points of the dynamic parabolic
`P(l)(A)` preserve the scalar extension of every `Fᵃ V`.

* A point `g` of `P(l)(A)` acts on the quotients of consecutive steps through its limit in the
  dynamic Levi. In terms of the projection `pₐ` onto weight `a`, `pₐ(g · x) = limit(g) · pₐ(x)` for
  `x` in the scalar extension of `Fᵃ V`. When `A` is a ring, `g · x - x` therefore lies in the
  scalar extension of `Fᵃ⁺¹ V` exactly when the limit of `g` fixes `pₐ(x)`.
* Let `A` be a ring. A point `g` of the dynamic unipotent subgroup `U(l)(A)`, the kernel of the
  limit, acts as the identity on these quotients: `g · x - x` lies in the scalar extension of
  `Fᵃ⁺¹ V` for every `x` in that of `Fᵃ V`. This holds for every representation.
* The converse also holds, and it is enough to test the regular representation `H`. If `H` is
  projective over `R`, for instance if `R` is a field, it is also enough to test the finite
  representations. More generally this holds if `H` is flat and each of its elements lies in a
  finite subcomodule.

For the converse let `v` have weight `n`. If `g` acts as the identity on the quotients, then the
component of `g · v` of weight `n` is `v`. This component is the constant coefficient of
`l(t) g l(t)⁻¹ · v`, so on matrix coefficients the constant coefficient of the conjugate agrees with
the counit.

## Main results

* `BialgHom.baseChange_cocharacterWeightProj_endOfPoint`: the parabolic acts on the graded pieces
  through the limit.
* `BialgHom.endOfPoint_sub_mem_baseChange_weightFiltration_iff` and, for points over the base ring,
  `BialgHom.basePointsRepresentation_sub_mem_weightFiltration_iff`: a point of the parabolic moves a
  vector of one step by an element of the next step exactly when its limit fixes the leading
  component of the vector.
* `BialgHom.endOfPoint_sub_mem_baseChange_weightFiltration_of_mem_unipotent`: the unipotent
  subgroup acts as the identity on the graded pieces of every representation.
* `BialgHom.map_endOfPoint_baseChange_weightFiltration_of_sub_mem`: on any representation, a point
  acting as the identity on the graded pieces maps every step onto itself.
* `BialgHom.coeff_zero_conjugate_matrixCoefficient_of_sub_mem_baseChange_weightFiltration`:
  what this condition on a single representation says about its matrix coefficients.
* `BialgHom.mem_unipotent_iff_endOfPoint_sub_mem_baseChange_weightFiltration_self`: detection on
  the regular representation.
* `BialgHom.mem_unipotent_iff_endOfPoint_sub_mem_baseChange_weightFiltration`: detection on finite
  representations. The version with the suffix `_of_exists_mem` assumes that `H` is flat and that
  each of its elements lies in a finite subcomodule.

## References

* J. S. Milne, *Algebraic Groups*, corrected printing (2022), Theorem 25.12(b)(ii), pp. 550–551,
  for the unipotent radical in the reductive case over a field.
* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*,
  [arXiv:1111.1981v4](https://arxiv.org/abs/1111.1981v4), Definitions 4.7–4.8.
* B. Conrad, *Reductive group schemes* (Luminy notes), Theorem 4.1.7 for the dynamic subgroups
  over a ring and Corollary 5.2.5, with its proof, for `U(l)` as a unipotent radical.
* C. Cornut, *Filtrations and Buildings*, [arXiv:1411.5567v4](https://arxiv.org/abs/1411.5567v4),
  for reductive groups over an arbitrary base.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter
open scoped TensorProduct

namespace BialgHom

universe u v w

variable {R : Type u} {H : Type v} {A : Type w} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

section Limit

variable [CommSemiring A] [Algebra R A] (l : H →ₐc[R] LaurentPolynomial R)
  {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- For a point `g` of the parabolic and a vector `v` of weight `n`, the component of `g · v` of
weight `n` is the action of the limit of `g` on `v`. -/
private theorem baseChange_cocharacterWeightProj_endOfPoint_one_tmul (g : parabolic A l) {n : ℤ}
    {v : V} (hv : v ∈ l.cocharacterWeightSpace V n) :
    (l.cocharacterWeightProj V n).baseChange A (Comodule.endOfPoint V g.val.ofConv (1 ⊗ₜ[R] v)) =
      Comodule.endOfPoint V (limit A l g).ofConv (1 ⊗ₜ[R] v) := by
  have h := l.baseChange_cocharacterWeightProj_endOfPoint_of_coeff_conjugate_eq (j := 0)
    (f := (limit A l g).ofConv.toLinearMap) (fun h ↦ (limit_apply_eq_coeff_conjugate g h).symm) hv
  rwa [add_zero, ← one_smul A (TensorProduct.comm R V A _), ← Comodule.endOfPoint_tmul] at h

/-- **The dynamic parabolic acts on the graded pieces through its limit.** On the filtration step at
`a`, the component of weight `a` of `g · x` is the action of the limit of `g` on the component of
`x` of weight `a`. -/
theorem baseChange_cocharacterWeightProj_endOfPoint (g : parabolic A l) {a : ℤ}
    {x : A ⊗[R] V} (hx : x ∈ (l.weightFiltration V a).baseChange A) :
    (l.cocharacterWeightProj V a).baseChange A (Comodule.endOfPoint V g.val.ofConv x) =
      Comodule.endOfPoint V (limit A l g).ofConv
        ((l.cocharacterWeightProj V a).baseChange A x) := by
  suffices h : (l.weightFiltration V a).baseChange A ≤ LinearMap.eqLocus
      ((l.cocharacterWeightProj V a).baseChange A ∘ₗ Comodule.endOfPoint V g.val.ofConv)
      (Comodule.endOfPoint V (limit A l g).ofConv ∘ₗ (l.cocharacterWeightProj V a).baseChange A)
    from h hx
  rw [Submodule.baseChange_le_iff_le_comap, weightFiltration_def]
  refine iSup₂_le fun n hn v hv ↦ ?_
  simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply,
    LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.baseChange_tmul]
  rcases hn.eq_or_lt with rfl | hn
  · rw [l.cocharacterWeightProj_of_mem hv,
      l.baseChange_cocharacterWeightProj_endOfPoint_one_tmul g hv]
  · -- The component of weight `a` is a coefficient of negative degree of the conjugate.
    have h := l.baseChange_cocharacterWeightProj_endOfPoint_eq_zero_of_coeff_conjugate_eq_zero
      (fun h ↦ mem_parabolic_iff_forall_coeff_conjugate_eq_zero.mp g.property h (a - n)
        (sub_neg.mpr hn)) hv
    rw [add_sub_cancel] at h
    rw [h, l.cocharacterWeightProj_of_mem_of_ne hn.ne hv, TensorProduct.tmul_zero, map_zero]

end Limit

section Graded

variable [CommRing A] [Algebra R A] (l : H →ₐc[R] LaurentPolynomial R)
  {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- A point `g` of the dynamic parabolic moves an element `x` of the filtration step at `a` by an
element of the next step exactly when the limit of `g` fixes the component of `x` of weight `a`. -/
theorem endOfPoint_sub_mem_baseChange_weightFiltration_iff (g : parabolic A l) {a : ℤ}
    {x : A ⊗[R] V} (hx : x ∈ (l.weightFiltration V a).baseChange A) :
    Comodule.endOfPoint V g.val.ofConv x - x ∈ (l.weightFiltration V (a + 1)).baseChange A ↔
      Comodule.endOfPoint V (limit A l g).ofConv ((l.cocharacterWeightProj V a).baseChange A x) =
        (l.cocharacterWeightProj V a).baseChange A x := by
  rw [l.sub_mem_baseChange_weightFiltration_iff
    (l.mapsTo_baseChange_weightFiltration_of_mem_parabolic V g.property a hx) hx,
    l.baseChange_cocharacterWeightProj_endOfPoint g hx]

/-- Every point of the dynamic unipotent subgroup acts as the identity on the quotient of the
filtration step at `a` by the next one, after extension to its value algebra. -/
theorem endOfPoint_sub_mem_baseChange_weightFiltration_of_mem_unipotent
    {g : WithConv (H →ₐ[R] A)} (hg : g ∈ unipotent A l) {a : ℤ} {x : A ⊗[R] V}
    (hx : x ∈ (l.weightFiltration V a).baseChange A) :
    Comodule.endOfPoint V g.ofConv x - x ∈ (l.weightFiltration V (a + 1)).baseChange A := by
  obtain ⟨hp, hlim⟩ := mem_unipotent_iff.mp hg
  rw [l.endOfPoint_sub_mem_baseChange_weightFiltration_iff ⟨g, hp⟩ hx, hlim,
    Comodule.endOfPoint_convOne, LinearMap.id_apply]

variable {g : WithConv (H →ₐ[R] A)}

/-- A point that moves each element of the filtration step at `a` by an element of the next step
preserves the step at `a`. -/
private theorem mapsTo_baseChange_weightFiltration_of_sub_mem {a : ℤ}
    (hg : ∀ x ∈ (l.weightFiltration V a).baseChange A,
      Comodule.endOfPoint V g.ofConv x - x ∈ (l.weightFiltration V (a + 1)).baseChange A) :
    Set.MapsTo (Comodule.endOfPoint V g.ofConv)
      ((l.weightFiltration V a).baseChange A) ((l.weightFiltration V a).baseChange A) :=
  fun x hx ↦ (Submodule.sub_mem_iff_left _ hx).mp <|
    Submodule.baseChange_mono A (l.weightFiltration_antitone V (Int.le_add_one le_rfl)) (hg x hx)

/-- A point that moves each element of every step of the weight filtration by an element of the
next step maps every step onto itself, after extension to its value algebra. The representation
need not be finite. -/
theorem map_endOfPoint_baseChange_weightFiltration_of_sub_mem
    (hg : ∀ (a : ℤ), ∀ x ∈ (l.weightFiltration V a).baseChange A,
      Comodule.endOfPoint V g.ofConv x - x ∈ (l.weightFiltration V (a + 1)).baseChange A) (a : ℤ) :
    ((l.weightFiltration V a).baseChange A).map (Comodule.endOfPoint V g.ofConv) =
      (l.weightFiltration V a).baseChange A := by
  refine Module.End.map_eq_of_sub_mem_filtration
    (fun _ _ h ↦ Submodule.baseChange_mono A (l.weightFiltration_antitone V h)) ?_
    (LinearMap.surjective_of_comp_eq_id _ _ (Comodule.endOfPoint_comp_inv V g)) hg a
  rw [← Submodule.baseChange_iSup, l.iSup_weightFiltration_eq_top, Submodule.baseChange_top]

/-- If `g` acts as the identity on the quotients of consecutive steps of the weight filtration of a
comodule, then the constant coefficient of the conjugation family of `g` agrees with the counit on
the matrix coefficients of that comodule. -/
theorem coeff_zero_conjugate_matrixCoefficient_of_sub_mem_baseChange_weightFiltration
    (hg : ∀ (a : ℤ), ∀ x ∈ (l.weightFiltration V a).baseChange A,
      Comodule.endOfPoint V g.ofConv x - x ∈ (l.weightFiltration V (a + 1)).baseChange A)
    (φ : Module.Dual R V) (v : V) :
    ((conjugate A l g).ofConv (Comodule.matrixCoefficient φ v)).coeff 0 =
      algebraMap R A (Coalgebra.counit (Comodule.matrixCoefficient (C := H) φ v)) := by
  have hv : v ∈ ⨆ n, l.cocharacterWeightSpace V n :=
    l.iSup_cocharacterWeightSpace_eq_top V ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem n m hm =>
    have hx := Submodule.tmul_mem_baseChange_of_mem (1 : A)
      (l.cocharacterWeightSpace_le_weightFiltration V le_rfl hm)
    have h := (l.sub_mem_baseChange_weightFiltration_iff
      (l.mapsTo_baseChange_weightFiltration_of_sub_mem (hg n) hx) hx).mp (hg n _ hx)
    rw [l.coeff_conjugate_matrixCoefficient_of_mem_cocharacterWeightSpace g φ hm, add_zero, h,
      LinearMap.baseChange_tmul, l.cocharacterWeightProj_of_mem hm]
    simp [Algebra.algebraMap_eq_smul_one]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Comodule.matrixCoefficient_add, map_add, AddMonoidAlgebra.coeff_add, add_apply, hx, hy,
      map_add, map_add]

/-- **The dynamic unipotent subgroup acts as the identity on the graded pieces of the regular
representation, and is characterized by this.** A point lies in `U(l)(A)` exactly when it acts as
the identity on the quotients of consecutive steps of the weight filtration of `A ⊗[R] H`. -/
theorem mem_unipotent_iff_endOfPoint_sub_mem_baseChange_weightFiltration_self :
    g ∈ unipotent A l ↔ ∀ a : ℤ, ∀ x ∈ (l.weightFiltration H a).baseChange A,
      Comodule.endOfPoint H g.ofConv x - x ∈ (l.weightFiltration H (a + 1)).baseChange A := by
  refine ⟨fun hg _ _ ↦ l.endOfPoint_sub_mem_baseChange_weightFiltration_of_mem_unipotent hg,
    fun hg ↦ mem_unipotent_iff.mpr
      ⟨l.mem_parabolic_iff_mapsTo_baseChange_weightFiltration_self.mpr fun a ↦
        l.mapsTo_baseChange_weightFiltration_of_sub_mem (hg a),
        limit_eq_one_iff_coeff_conjugate.mpr fun h ↦ ?_⟩⟩
  simpa using
    l.coeff_zero_conjugate_matrixCoefficient_of_sub_mem_baseChange_weightFiltration hg
      Coalgebra.counit h

/-- Suppose that `H` is flat over `R` and that each of its elements lies in a finite subcomodule.
Then a point lies in `U(l)(A)` exactly when it acts as the identity on the quotients of consecutive
steps of the weight filtration of every finite comodule, after extension to `A`. -/
theorem mem_unipotent_iff_endOfPoint_sub_mem_baseChange_weightFiltration_of_exists_mem
    [Module.Flat R H]
    (hH : ∀ h : H, ∃ N : Subcomodule R H H, Module.Finite R N.toSubmodule ∧ h ∈ N) :
    g ∈ unipotent A l ↔ ∀ (M : FGComoduleCat.{u, v, v} R H) (a : ℤ),
      ∀ x ∈ (l.weightFiltration M a).baseChange A,
        Comodule.endOfPoint M g.ofConv x - x ∈ (l.weightFiltration M (a + 1)).baseChange A := by
  refine ⟨fun hg _ _ _ ↦ l.endOfPoint_sub_mem_baseChange_weightFiltration_of_mem_unipotent hg,
    fun hg ↦ mem_unipotent_iff.mpr
      ⟨(l.mem_parabolic_iff_mapsTo_baseChange_weightFiltration_of_exists_mem hH).mpr fun M a ↦
        l.mapsTo_baseChange_weightFiltration_of_sub_mem (hg M a),
        limit_eq_one_iff_coeff_conjugate.mpr fun h ↦ ?_⟩⟩
  obtain ⟨M, φ, m, rfl⟩ := FGComoduleCat.exists_matrixCoefficient_eq_of_exists_mem (hH h)
  exact l.coeff_zero_conjugate_matrixCoefficient_of_sub_mem_baseChange_weightFiltration
    (hg M) φ m

/-- **The dynamic unipotent subgroup is characterized by its action on graded pieces.** Suppose `H`
is projective over `R`. A point lies in `U(l)(A)` exactly when it acts as the identity on the
quotients of consecutive steps of the weight filtration of every finite comodule, after extension to
`A`. -/
theorem mem_unipotent_iff_endOfPoint_sub_mem_baseChange_weightFiltration [Module.Projective R H] :
    g ∈ unipotent A l ↔ ∀ (M : FGComoduleCat.{u, v, v} R H) (a : ℤ),
      ∀ x ∈ (l.weightFiltration M a).baseChange A,
        Comodule.endOfPoint M g.ofConv x - x ∈ (l.weightFiltration M (a + 1)).baseChange A :=
  l.mem_unipotent_iff_endOfPoint_sub_mem_baseChange_weightFiltration_of_exists_mem
    Subcomodule.exists_finite_subcomodule_mem

end Graded

/-- **The dynamic parabolic on the graded pieces, for points over the base ring.** A point `g` of
the dynamic parabolic moves a vector `v` of the filtration step at `a` by an element of the next
step exactly when the limit of `g` fixes the component of `v` of weight `a`. -/
theorem basePointsRepresentation_sub_mem_weightFiltration_iff {R H V : Type*} [CommRing R]
    [CommRing H] [HopfAlgebra R H] [AddCommGroup V] [Module R V] [Comodule R H V]
    (l : H →ₐc[R] LaurentPolynomial R) (g : parabolic R l) {a : ℤ} {v : V}
    (hv : v ∈ l.weightFiltration V a) :
    Comodule.basePointsRepresentation V g.val v - v ∈ l.weightFiltration V (a + 1) ↔
      Comodule.basePointsRepresentation V (limit R l g) (l.cocharacterWeightProj V a v) =
        l.cocharacterWeightProj V a v := by
  have hgv : Comodule.basePointsRepresentation V g.val v ∈ l.weightFiltration V a :=
    (Comodule.mapsTo_endOfPoint_baseChange_iff_basePointsRepresentation _ _).mp
      (l.mapsTo_baseChange_weightFiltration_of_mem_parabolic V g.property a) hv
  have hlid (x : R ⊗[R] V) :
      TensorProduct.lid R V ((l.cocharacterWeightProj V a).baseChange R x) =
        l.cocharacterWeightProj V a (TensorProduct.lid R V x) := by
    induction x using TensorProduct.inductionOn with
    | tmul r v => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := congrArg (TensorProduct.lid R V)
    (l.baseChange_cocharacterWeightProj_endOfPoint g (Submodule.tmul_mem_baseChange_of_mem 1 hv))
  rw [hlid, LinearMap.baseChange_tmul, ← Comodule.basePointsRepresentation_apply,
    ← Comodule.basePointsRepresentation_apply] at h
  rw [← l.cocharacterWeightProj_eq_zero_iff_of_mem_weightFiltration (Submodule.sub_mem _ hgv hv),
    map_sub, sub_eq_zero, h]

end BialgHom
